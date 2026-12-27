import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s40168 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391859) (lf 7453250294686092181516) (lf 57349)) (node (lf 1333091880732508196) (lf 15033172008) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 112713566560397) (lf 123158187999296) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742765) (lf 1130494776270176282) (lf 7315742765) (lf 7315742765))) (node (node (lf 106507) (lf 109955995041803) (lf 101166478606368) (lf 106507)) (node (lf 3691405347) (lf 8043600165833586163756) (lf 3691405347) (lf 3691405347)) (node (lf 9003002018649834406036) (lf 8265096213702441074752) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023607) (lf 1130511269750145062) (lf 2023607) (lf 2023607))) (node (node (lf 10182836929063844724740) (lf 981868287690604568) (lf 8191264187117543702566) (lf 10182836929063844724740)) (node (lf 9371810785588483047582) (lf 9150638997438796218412) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 9224371956933029675210) (lf 8412724216084984234060) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178773) (lf 1103489673596534846) (lf 3178773) (lf 3178773))) (node (node (lf 12819095707) (lf 8633995044390051610648) (lf 12819095707) (lf 12819095707)) (node (lf 12027736546106338197510) (lf 1117018059967332404) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15504023779) (lf 1130493675550572552) (lf 15504023779) (lf 15504023779)) (node (lf 3195205) (lf 909801896485978120) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1204363) (lf 3441021) (lf 8191264172823892541452) (lf 1204363)) (node (lf 1053937981793255562) (lf 954873077803057192) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14966972619) (lf 119860458373196) (lf 14966972619) (lf 14966972619)) (node (lf 974931) (lf 134701314785312) (lf 974931) (lf 974931))) (node (node (lf 13758472325) (lf 13691347020) (lf 999917870841004064) (lf 13758472325)) (node (lf 1396180759362289702) (lf 136350985551916) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1108007568621060294) (lf 8634103152771341254720) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 893021) (lf 1103489672254357546) (lf 893021) (lf 893021))) (node (node (lf 1499295) (lf 819738698689445912) (lf 107764488110128) (lf 1499295)) (node (lf 5570617411) (lf 14227767348) (lf 5570617411) (lf 5570617411)) (node (lf 15101305045) (lf 9371927890719907987540) (lf 15101305045) (lf 15101305045)) (node (lf 3227941) (lf 1130525565414785092) (lf 3227941) (lf 3227941))) (node (node (lf 2886000675) (lf 9371972893730832941080) (lf 2886000675) (lf 2886000675)) (node (lf 13490512009) (lf 136351656640566) (lf 13490512009) (lf 13490512009)) (node (lf 107598678076771388835266596) (lf 1130514566271811592) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490125) (lf 7969885227341442498568) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630683653) (lf 1026904284635267083) (lf 891813891221798932) (lf 4630683653)) (node (lf 95119165653132) (lf 1008926169741606952) (lf 95119165653132) (lf 95119165653132)) (node (lf 1008919579920498832) (lf 126458467762266) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2023635) (lf 1103473179177041956) (lf 2023635) (lf 2023635))) (node (node (lf 1695883) (lf 981890277923356679) (lf 972878685588357156) (lf 1695883)) (node (lf 106115288719513) (lf 8633977040986658373676) (lf 106115288719513) (lf 106115288719513)) (node (lf 14564368537) (lf 8634031099575349706824) (lf 14564368537) (lf 14564368537)) (node (lf 1148555360443547838) (lf 138001460478000) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 119307280490633) (lf 8412535036313332006936) (lf 891817192172601406) (lf 119307280490633)) (node (lf 55530505183301) (lf 918844280247222324) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101321435) (lf 8634103167064992415834) (lf 15101321435) (lf 15101321435)) (node (lf 3326251) (lf 138003205701720) (lf 3326251) (lf 3326251))) (node (node (lf 55528894308389) (lf 1116987273641295912) (lf 55528894308389) (lf 55528894308389)) (node (lf 58829979607107) (lf 8265060179407863906358) (lf 58829979607107) (lf 58829979607107)) (node (lf 15504007335) (lf 1130496974353940492) (lf 15504007335) (lf 15504007335)) (node (lf 3162463) (lf 7453151215494289850380) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1122313) (lf 11543863340) (lf 7453250302382673575962) (lf 1122313)) (node (lf 12819226795) (lf 11543150636) (lf 12819226795) (lf 12819226795)) (node (lf 51132995624981) (lf 139653681234026) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023543) (lf 1130514568150859812) (lf 2023543) (lf 2023543))) (node (node (lf 1812111379) (lf 1144026463994478603) (lf 91266847473702) (lf 1812111379)) (node (lf 69823350956063) (lf 9371900847131911159852) (lf 69823350956063) (lf 69823350956063)) (node (lf 52233044189259) (lf 9150639012831959007304) (lf 52233044189259) (lf 52233044189259)) (node (lf 3211529) (lf 16845226032) (lf 3211529) (lf 3211529))) (node (node (lf 12684796045) (lf 8265006119719660945432) (lf 118759604731992) (lf 12684796045)) (node (lf 125908377247941) (lf 1008922871206674484) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332690051105) (lf 9150639028225121796196) (lf 53332690051105) (lf 53332690051105)) (node (lf 3359031) (lf 7453223270889304653832) (lf 3359031) (lf 3359031))) (node (node (lf 56628540203047) (lf 864791188308672552) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058123378647646346) (lf 8412724203990356328502) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 61030211084331) (lf 1103472078591655956) (lf 61030211084331) (lf 61030211084331)) (node (lf 3539301) (lf 765688905285763084) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 155655) (lf 3375481) (lf 909804095509233676) (lf 155655)) (node (lf 10994466657705893576714) (lf 16643981352) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 990904631520952460) (lf 136352327729216) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69826438324327) (lf 137999044444186) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1155211) (lf 123154631229492) (lf 107764488110112) (lf 1155211)) (node (lf 100067571941522) (lf 8633895976193365557292) (lf 100067571941522) (lf 100067571941522)) (node (lf 14967054547) (lf 9150539929242110165056) (lf 14967054547) (lf 14967054547)) (node (lf 1693419988264583256) (lf 909818392448942118) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14295408787) (lf 774702702281457688) (lf 891813892698193962) (lf 14295408787)) (node (lf 175926223028272) (lf 864791188308672564) (lf 175926223028272) (lf 175926223028272)) (node (lf 9224371956382669815962) (lf 8634103159368411021388) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3408153) (lf 1103492972131467326) (lf 3408153) (lf 3408153))) (node (node (lf 14966841503) (lf 8412670144302153367576) (lf 14966841503) (lf 14966841503)) (node (lf 1035941177416278210) (lf 1117021358502264884) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 15772475619) (lf 1130496974085505032) (lf 15772475619) (lf 15772475619)) (node (lf 3211591) (lf 891813890416492552) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597587) (lf 3359103) (lf 999876090472939532) (lf 1597587)) (node (lf 59926672416811) (lf 954875276826345512) (lf 59926672416811) (lf 59926672416811)) (node (lf 15101190345) (lf 128656551526476) (lf 15101190345) (lf 15101190345)) (node (lf 1007667) (lf 16844718112) (lf 1007667) (lf 1007667))) (node (node (lf 253969) (lf 14630871130) (lf 7969741127546529169444) (lf 253969)) (node (lf 12416639155) (lf 7822284272944942678060) (lf 12416639155) (lf 12416639155)) (node (lf 53332287332377) (lf 9371981922920320254016) (lf 53332287332377) (lf 53332287332377)) (node (lf 2007261) (lf 1130514568553513002) (lf 2007261) (lf 2007261))) (node (node (lf 48930482233365) (lf 954846689523826712) (lf 122058139484208) (lf 48930482233365)) (node (lf 14161584323) (lf 15435874356) (lf 14161584323) (lf 14161584323)) (node (lf 1810645) (lf 9371954912317672259668) (lf 1810645) (lf 1810645)) (node (lf 3260711) (lf 1103500669249847366) (lf 3260711) (lf 3260711))) (node (node (lf 15235063971) (lf 94561490010152) (lf 15235063971) (lf 15235063971)) (node (lf 1646789) (lf 8412580088802280210486) (lf 1646789) (lf 1646789)) (node (lf 15369543845) (lf 1130525561388253192) (lf 15369543845) (lf 15369543845)) (node (lf 3424597) (lf 8191327221019652587528) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074084997) (lf 100064886702120) (lf 101165002768404) (lf 11074084997)) (node (lf 1433647) (lf 1026943867054456872) (lf 1433647) (lf 1433647)) (node (lf 1745107) (lf 125359358771296) (lf 1745107) (lf 1745107)) (node (lf 2056371) (lf 134701180649508) (lf 2056371) (lf 2056371))) (node (node (lf 927837191354318986) (lf 1144019866924613643) (lf 7305793448880598712356) (lf 927837191354318986)) (node (lf 105565532897432) (lf 8043699245025388494892) (lf 105565532897432) (lf 105565532897432)) (node (lf 16711885001) (lf 9150566955237920948296) (lf 16711885001) (lf 16711885001)) (node (lf 3195139) (lf 138001997414448) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 112160387203096) (lf 104465953570878) (lf 1269787)) (node (lf 97926090784102505085681668) (lf 1035937872303685684) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17114603743) (lf 9371981937213971415130) (lf 17114603743) (lf 17114603743)) (node (lf 3522861) (lf 7453115184498247565320) (lf 3522861) (lf 3522861))) (node (node (lf 88255274378863047984037892) (lf 105557411659816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291233317385788735498) (lf 9150503894947532996662) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1892581) (lf 1130507969470382092) (lf 1892581) (lf 1892581)) (node (lf 3342687) (lf 693631310576697356) (lf 3342687) (lf 3342687)))) (node (node (node (lf 40134926016521) (lf 981879286095626284) (lf 909828290133966874) (lf 40134926016521)) (node (lf 35737416622121) (lf 954857684640104492) (lf 35737416622121) (lf 35737416622121)) (node (lf 48933972254741) (lf 8265042170506912530496) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800679) (lf 1130525563267301412) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094675) (lf 1008926172627337306) (lf 909828290939273254) (lf 10403094675)) (node (lf 11732696719070564040734) (lf 8634058105779951190060) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 52232909905947) (lf 8265096220299510841420) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326217) (lf 134703463465030) (lf 3326217) (lf 3326217))) (node (node (lf 120958896783508) (lf 7822320290746845429784) (lf 7969876249829001691198) (lf 120958896783508)) (node (lf 8412670172896167502018) (lf 1144030862041055284) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 12986944728738600517664) (lf 9372063010803357253738) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522871) (lf 7231871349203642138632) (lf 3522871) (lf 3522871))) (node (node (lf 88859811120685952352403462) (lf 981884780365135912) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 9371954895824997842998) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288176133265261609034) (lf 1130496974890811412) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3457383) (lf 76973196181516) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 286739) (lf 3473785) (lf 909828289194442764) (lf 286739)) (node (lf 96218878664867) (lf 954868679756480552) (lf 96218878664867) (lf 96218878664867)) (node (lf 7449731147) (lf 119860189937736) (lf 7449731147) (lf 7449731147)) (node (lf 69826438291503) (lf 1130512368456482842) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1155085) (lf 139646432870411) (lf 122058139484192) (lf 1155085)) (node (lf 11363716796102272647188) (lf 109962706092076) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1777863) (lf 8486484164185122619456) (lf 1777863) (lf 1777863)) (node (lf 2056315) (lf 1130525563401519142) (lf 2056315) (lf 2056315))) (node (node (lf 954846693886673028) (lf 7527046284777389129752) (lf 7305793452179133595690) (lf 954846693886673028)) (node (lf 106115624304824) (lf 1008906378532012084) (lf 106115624304824) (lf 106115624304824)) (node (lf 6241869901) (lf 9150639015030982262860) (lf 6241869901) (lf 6241869901)) (node (lf 3244315) (lf 1130525565012131902) (lf 3244315) (lf 3244315))) (node (node (lf 10625612834976808763408) (lf 9371900836136794882072) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 48933166964745) (lf 109963377180726) (lf 48933166964745) (lf 48933166964745)) (node (lf 15772442787) (lf 138001058430984) (lf 15772442787) (lf 15772442787)) (node (lf 3342663) (lf 101164197462024) (lf 3342663) (lf 3342663)))) (node (node (node (lf 872488965) (lf 3473791) (lf 7305649324896429572116) (lf 872488965)) (node (lf 59926672416805) (lf 1053954470104891432) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679561) (lf 123159530176596) (lf 1679561) (lf 1679561)) (node (lf 111830139851395718072385586) (lf 134703328296992) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 647215) (lf 15435874315) (lf 101166076002340) (lf 647215)) (node (lf 12416639143) (lf 8486367059599694495788) (lf 12416639143) (lf 12416639143)) (node (lf 66526963769417) (lf 7822338331533634011208) (lf 66526963769417) (lf 66526963769417)) (node (lf 2089087) (lf 134701583810602) (lf 2089087) (lf 2089087))) (node (node (lf 10330573015638421438472) (lf 1035911484024455192) (lf 972885277557686320) (lf 10330573015638421438472)) (node (lf 15235342531) (lf 900825483422728244) (lf 15235342531) (lf 15235342531)) (node (lf 69825498701915) (lf 9371981933915436531796) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424553) (lf 138001997742150) (lf 3424553) (lf 3424553))) (node (node (lf 12013887651) (lf 900814488306286632) (lf 12013887651) (lf 12013887651)) (node (lf 13490495625) (lf 7822320307239519846454) (lf 13490495625) (lf 13490495625)) (node (lf 65428391780391) (lf 1103463281961631756) (lf 65428391780391) (lf 65428391780391)) (node (lf 3178841) (lf 6051198665889813790732) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13221601413) (lf 126450682626059) (lf 7969903248337021779988) (lf 13221601413)) (node (lf 7449485359) (lf 1144037459110920232) (lf 7449485359) (lf 7449485359)) (node (lf 1794259) (lf 139653010145376) (lf 1794259) (lf 1794259)) (node (lf 9224480056518695862450) (lf 138001058660388) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288473613) (lf 1008916277022687304) (lf 972867686848200740) (lf 3288473613)) (node (lf 1116998273120780440) (lf 9150503889449974857772) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 136904298930389) (lf 9150593976835685220424) (lf 136904298930389) (lf 136904298930389)) (node (lf 3285391) (lf 138002265882672) (lf 3285391) (lf 3285391))) (node (node (lf 10404368998033136959498) (lf 125354526933016) (lf 999906881764573252) (lf 10404368998033136959498)) (node (lf 117111478853827) (lf 981896874993221684) (lf 117111478853827) (lf 117111478853827)) (node (lf 14967070879) (lf 8634103170363527299168) (lf 14967070879) (lf 14967070879)) (node (lf 3260721) (lf 101164196823048) (lf 3260721) (lf 3260721))) (node (node (lf 94569074278532) (lf 119852807651368) (lf 94569074278532) (lf 94569074278532)) (node (lf 129206375243971) (lf 8412670160794827784246) (lf 129206375243971) (lf 129206375243971)) (node (lf 1892553) (lf 1103492968776024076) (lf 1892553) (lf 1892553)) (node (lf 3490145) (lf 7010456379322219577356) (lf 3490145) (lf 3490145)))) (node (node (node (lf 79791760605864921497911300) (lf 1026915282369413164) (lf 7453376403172240179226) (lf 79791760605864921497911300)) (node (lf 91880723694654925561987088) (lf 1035922479140732972) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 102762974726246480931749908) (lf 8043699256020504772672) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114800375) (lf 134701314867238) (lf 17114800375) (lf 17114800375))) (node (node (lf 1466515) (lf 1053967664244621323) (lf 7231979452087373643814) (lf 1466515)) (node (lf 140200686117039) (lf 8634085127377715462188) (lf 140200686117039) (lf 140200686117039)) (node (lf 104576584825608357357961242) (lf 9150539935839179931724) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260685) (lf 134704671424600) (lf 3260685) (lf 3260685))) (node (node (lf 1302559) (lf 8633977029991542095896) (lf 8191264200311683235902) (lf 1302559)) (node (lf 8412670172895966150788) (lf 1053962166686400564) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101305049) (lf 1103458883646619656) (lf 15101305049) (lf 15101305049)) (node (lf 3309887) (lf 828755799051681800) (lf 3309887) (lf 3309887))) (node (node (lf 126455515504802) (lf 1053942375476805672) (lf 126455515504802) (lf 126455515504802)) (node (lf 12249124496039062568972) (lf 8634112154473037873206) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 109412288176132714901618730) (lf 1103486372243030036) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3441003) (lf 7969732107153134878732) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 7305793435686459179020) (lf 1138821)) (node (lf 783720904639398026) (lf 1035933474257109032) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695947) (lf 128656283091016) (lf 1695947) (lf 1695947)) (node (lf 110621361574202983892762670) (lf 1130525562596212762) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 9887797121270329483274) (lf 12885426187) (lf 909835981346619424) (lf 9887797121270329483274)) (node (lf 65425170161703) (lf 123156845821996) (lf 65425170161703) (lf 65425170161703)) (node (lf 1728711) (lf 8486511185782886891584) (lf 1728711) (lf 1728711)) (node (lf 2089211) (lf 138000118186026) (lf 2089211) (lf 2089211))) (node (node (lf 1302681) (lf 8412490000317058220056) (lf 7969885246033140170794) (lf 1302681)) (node (lf 4765294659) (lf 1144014369366392884) (lf 4765294659) (lf 4765294659)) (node (lf 15101305051) (lf 8412697198885266473044) (lf 15101305051) (lf 15101305051)) (node (lf 3211553) (lf 1103492972534120516) (lf 3211553) (lf 3211553))) (node (node (lf 87046201075363972919787536) (lf 8412724187497681911832) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13490512069) (lf 123157516910646) (lf 13490512069) (lf 13490512069)) (node (lf 59930162274341) (lf 1130511267736879112) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195211) (lf 7969849198544423469064) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409392645) (lf 10200743947) (lf 7453250299084138692628) (lf 1409392645)) (node (lf 11068532859376786243596) (lf 1026937269984591912) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1843401) (lf 136353669906516) (lf 1843401) (lf 1843401)) (node (lf 2007251) (lf 138002265882656) (lf 2007251) (lf 2007251))) (node (node (lf 1433745) (lf 16643981323) (lf 972867685371478052) (lf 1433745)) (node (lf 12282388647) (lf 7527172396562072010796) (lf 12282388647) (lf 12282388647)) (node (lf 12691792317210304249880) (lf 8633995070778330677320) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 14093884496544902398014) (lf 12349038640) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12416393353) (lf 7527091320773662916632) (lf 999910174259494960) (lf 12416393353)) (node (lf 1613893) (lf 1008911876090232884) (lf 1613893) (lf 1613893)) (node (lf 12913153249393756454942) (lf 8486511200076538052698) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195179) (lf 134703731294282) (lf 3195179) (lf 3195179))) (node (node (lf 29140078338083) (lf 1008900880973791272) (lf 29140078338083) (lf 29140078338083)) (node (lf 14564270217) (lf 9150485880549023481910) (lf 14564270217) (lf 14564270217)) (node (lf 13208364209366475784230) (lf 1103472078054785036) (lf 13208364209366475784230) (lf 13208364209366475784230)) (node (lf 3391835) (lf 828743704692031500) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7231862348606289805445) (lf 94561490010123) (lf 909811792090497050) (lf 7231862348606289805445)) (node (lf 4228243495) (lf 1144039658134208552) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 139653278580836) (lf 14698569875) (lf 14698569875)) (node (lf 958517) (lf 1103489671851704356) (lf 958517) (lf 958517))) (node (node (lf 9731940489) (lf 981896878281670732) (lf 101166210220070) (lf 9731940489)) (node (lf 1548461) (lf 8412670155297269645356) (lf 1548461) (lf 1548461)) (node (lf 136904298930377) (lf 9371972920119112007752) (lf 136904298930377) (lf 136904298930377)) (node (lf 3514795) (lf 134705073340464) (lf 3514795) (lf 3514795))) (node (node (lf 10403094669) (lf 139648178307096) (lf 108864000081990) (lf 10403094669)) (node (lf 117111747322053) (lf 1053954470104891444) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587295) (lf 9371981940512506298464) (lf 17114587295) (lf 17114587295)) (node (lf 3424565) (lf 738665108900970504) (lf 3424565) (lf 3424565))) (node (node (lf 1026915284114751620) (lf 128649974415400) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129207314768067) (lf 9371900852629469298742) (lf 129207314768067) (lf 129207314768067)) (node (lf 2040009) (lf 1130525561656688652) (lf 2040009) (lf 2040009)) (node (lf 3391845) (lf 7969687071156861091852) (lf 3391845) (lf 3391845)))) (node (node (node (lf 109960827576452) (lf 1144008871808172043) (lf 909817289648668704) (lf 109960827576452)) (node (lf 1466419) (lf 100067101294636) (lf 1466419) (lf 1466419)) (node (lf 121510599237829) (lf 8633995066380284166208) (lf 121510599237829) (lf 121510599237829)) (node (lf 2089207) (lf 138001058676774) (lf 2089207) (lf 2089207))) (node (node (lf 1220629) (lf 83566373699608) (lf 7969876236634862157862) (lf 1220629)) (node (lf 864796144030826654) (lf 9150611975841031946284) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122610245066955) (lf 8486484170782192386124) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244303) (lf 138003608961118) (lf 3244303) (lf 3244303))) (node (node (lf 4228112411) (lf 8043699234030272217112) (lf 4228112411) (lf 4228112411)) (node (lf 12027628456416746422278) (lf 1035951066443415604) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7181475939) (lf 1130488177992351752) (lf 7181475939) (lf 7181475939)) (node (lf 3440961) (lf 7969759126551875895304) (lf 3440961) (lf 3440961))) (node (node (lf 26940786663461) (lf 13422362664) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758980293) (lf 109964048269376) (lf 13758980293) (lf 13758980293)) (node (lf 137454725709994) (lf 137998642298900) (lf 137454725709994) (lf 137454725709994)) (node (lf 3309935) (lf 7453232280287582666764) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 155653) (lf 3506547) (lf 7969759128750899150860) (lf 155653)) (node (lf 1333088032240467976) (lf 15301640232) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14832738501) (lf 125357211287616) (lf 14832738501) (lf 14832738501)) (node (lf 7315693645) (lf 765696607303057434) (lf 7315693645) (lf 7315693645))) (node (node (lf 221195) (lf 112155286732811) (lf 909820588183601184) (lf 221195)) (node (lf 3691405331) (lf 8264961094718503436332) (lf 3691405331) (lf 3691405331)) (node (lf 9002984002601856041108) (lf 8412670166292385923136) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2039929) (lf 1130512369261789222) (lf 2039929) (lf 2039929))) (node (node (lf 10182981044251920580612) (lf 1008889885857480728) (lf 101166478655530) (lf 10182981044251920580612)) (node (lf 1144019320927797406) (lf 9371999926323713490988) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 9224371956933029675162) (lf 8634085144969901506636) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195157) (lf 1130511271360757822) (lf 3195157) (lf 3195157))) (node (node (lf 14966579355) (lf 9150503878454858579992) (lf 14966579355) (lf 14966579355)) (node (lf 13490512067) (lf 1144039658134208564) (lf 13490512067) (lf 13490512067)) (node (lf 15772459235) (lf 1103473177297993736) (lf 15772459235) (lf 15772459235)) (node (lf 3227973) (lf 972852292208689160) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335435) (lf 3473789) (lf 909804097925365772) (lf 1335435)) (node (lf 1417261) (lf 1026930672914726952) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 123158993305676) (lf 14966972615) (lf 14966972615)) (node (lf 974899) (lf 137999849668640) (lf 974899) (lf 974899))) (node (node (lf 13758734477) (lf 14227767307) (lf 828753601907441700) (lf 13758734477)) (node (lf 1396180759832092710) (lf 139649520484396) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 1777753) (lf 9371972915721065496640) (lf 1777753) (lf 1777753)) (node (lf 1711434936395595868) (lf 1130511270018580522) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 100066162573458) (lf 10200973336) (lf 108863999754288) (lf 100066162573458)) (node (lf 6644359235) (lf 14630469684) (lf 6644359235) (lf 6644359235)) (node (lf 15101305037) (lf 8412724220483030745172) (lf 15101305037) (lf 15101305037)) (node (lf 3162407) (lf 134703328641092) (lf 3162407) (lf 3162407))) (node (node (lf 11208532131) (lf 9150620972045170425880) (lf 11208532131) (lf 11208532131)) (node (lf 14564270279) (lf 139650191573046) (lf 14564270279) (lf 14564270279)) (node (lf 13134604257418382180388) (lf 1103500665089097736) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3277139) (lf 7969903241739952013320) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4630814725) (lf 1143997876691730443) (lf 909828289731313684) (lf 4630814725)) (node (lf 103365704237196) (lf 1026940568519524392) (lf 103365704237196) (lf 103365704237196)) (node (lf 1728595) (lf 128657491050586) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 1130494776941264932) (lf 2023603) (lf 2023603))) (node (node (lf 1433759) (lf 981890281211904064) (lf 999900283352629284) (lf 1433759)) (node (lf 136902151184567) (lf 9150485875051465343020) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101272265) (lf 9150539933640156676168) (lf 15101272265) (lf 15101272265)) (node (lf 140204511576254) (lf 134703328297008) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 119309428007061) (lf 8633895965198249279512) (lf 909831590682116158) (lf 119309428007061)) (node (lf 55531042054213) (lf 954873077803057204) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025195727) (lf 9371972930014716657754) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391789) (lf 138003608354910) (lf 3391789) (lf 3391789))) (node (node (lf 55528088969221) (lf 1144008871808172072) (lf 55528088969221) (lf 55528088969221)) (node (lf 99739700883462732043010058) (lf 8412634131997808754742) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577781959) (lf 134699570036748) (lf 16577781959) (lf 16577781959)) (node (lf 3211615) (lf 7969660049559096819724) (lf 3211615) (lf 3211615)))) (node (node (node (lf 22541666164741) (lf 900814488306286603) (lf 909811792090628122) (lf 22541666164741)) (node (lf 12819226791) (lf 864785690750517292) (lf 12819226791) (lf 12819226791)) (node (lf 46734814781461) (lf 139654620758136) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523817079) (lf 1103500666968145956) (lf 8523817079) (lf 8523817079))) (node (node (lf 3422724115) (lf 1026937269984591883) (lf 855785095410728998) (lf 3422724115)) (node (lf 11732417495893667069982) (lf 8265123224305089069100) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 52233044189211) (lf 9371999941716876279880) (lf 52233044189211) (lf 52233044189211)) (node (lf 3227913) (lf 134702926594110) (lf 3227913) (lf 3227913))) (node (node (lf 14832279693) (lf 8412580072309605793816) (lf 122058139615326) (lf 14832279693)) (node (lf 117111747289221) (lf 1026937269984591924) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332690018337) (lf 9371999957110039068772) (lf 53332690018337) (lf 53332690018337)) (node (lf 3408183) (lf 7969732104954111623176) (lf 3408183) (lf 3408183))) (node (node (lf 88858040197222780681601030) (lf 900819985864507432) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8634058124478159274122) (lf 8486511180285328752694) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 59930565173323) (lf 1130493676355878932) (lf 59930565173323) (lf 59930565173323)) (node (lf 3359079) (lf 101164465258508) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 286727) (lf 3408249) (lf 855785093665898508) (lf 286727)) (node (lf 90068884478223274941366282) (lf 17046683688) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 139650862661696) (lf 1695823) (lf 1695823)) (node (lf 61030076833871) (lf 138001058578458) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1269899) (lf 125351036878859) (lf 108863999754272) (lf 1269899)) (node (lf 29140480991253) (lf 9150404810258172526636) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777875) (lf 9371900858127027437632) (lf 1777875) (lf 1777875)) (node (lf 206716307144792) (lf 1130514568285077542) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 10268876933) (lf 94568200896536) (lf 909828291207708714) (lf 10268876933)) (node (lf 175926223028256) (lf 900819985864507444) (lf 175926223028256) (lf 175926223028256)) (node (lf 1810525) (lf 9150611993433217990732) (lf 1810525) (lf 1810525)) (node (lf 3490073) (lf 1130514569895690302) (lf 3490073) (lf 3490073))) (node (node (lf 35736342700049) (lf 8486457120597125791768) (lf 35736342700049) (lf 35736342700049)) (node (lf 1646665) (lf 1144042956669141044) (lf 1646665) (lf 1646665)) (node (lf 15504007363) (lf 134699301601288) (lf 15504007363) (lf 15504007363)) (node (lf 3227975) (lf 909828288926007304) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597603) (lf 3383707) (lf 7453178241490100633620) (lf 1597603)) (node (lf 24741897609229) (lf 981896874993221672) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695945) (lf 136353133035596) (lf 1695945) (lf 1695945)) (node (lf 811091) (lf 16443179040) (lf 811091) (lf 811091))) (node (node (lf 647185) (lf 15033524320) (lf 828755800930730020) (lf 647185)) (node (lf 105015777091751) (lf 8043645201829859950636) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426865737) (lf 9150639008433912496192) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007229) (lf 972870986255499306) (lf 2007229) (lf 2007229))) (node (node (lf 48929945329673) (lf 981868287690702872) (lf 12348932144) (lf 48929945329673)) (node (lf 15235326147) (lf 15704342580) (lf 15235326147) (lf 15235326147)) (node (lf 1810637) (lf 8634103163766457532500) (lf 1810637) (lf 1810637)) (node (lf 3309863) (lf 1103503967784779846) (lf 3309863) (lf 3309863))) (node (node (lf 11476983971) (lf 819749693805658152) (lf 11476983971) (lf 11476983971)) (node (lf 13490495625) (lf 9150449851752004452406) (lf 13490495625) (lf 13490495625)) (node (lf 1099004218327990436) (lf 134699302109192) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3473749) (lf 972852293685411848) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221568645) (lf 327691) (lf 7453340371076686266388) (lf 13221568645)) (node (lf 3288719403) (lf 1035951066443415592) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 126458870415456) (lf 14698586323) (lf 14698586323)) (node (lf 1859795) (lf 137999715532836) (lf 1859795) (lf 1859795))) (node (node (lf 1187857) (lf 954873077803057159) (lf 7969876235535350530084) (lf 1187857)) (node (lf 136352328261814) (lf 8265060173910305767468) (lf 136352328261814) (lf 136352328261814)) (node (lf 14564270233) (lf 9371927884122838220872) (lf 14564270233) (lf 14564270233)) (node (lf 3227907) (lf 111058526748720) (lf 3227907) (lf 3227907))) (node (node (lf 1270031589404983306) (lf 116558433779736) (lf 891820490707484740) (lf 1270031589404983306)) (node (lf 97926681079912863791333380) (lf 1117002666804314164) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321375) (lf 9150639022727563657306) (lf 15101321375) (lf 15101321375)) (node (lf 3178801) (lf 828743704423596040) (lf 3178801) (lf 3178801))) (node (node (lf 88255274414891845003001860) (lf 109955995041832) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 120410416455883) (lf 9371864823832450269238) (lf 120410416455883) (lf 120410416455883)) (node (lf 16711999717) (lf 1130511268005314572) (lf 16711999717) (lf 16711999717)) (node (lf 3375457) (lf 6125012663782550487052) (lf 3375457) (lf 3375457)))) (node (node (node (lf 40134926082057) (lf 1008900880973791243) (lf 972878684917268506) (lf 40134926082057)) (node (lf 35737416605737) (lf 981879282806980652) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726248130400632900) (lf 8412616123096857378880) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523800631) (lf 137999716040740) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013707411) (lf 1144034160575987723) (lf 972878685722574886) (lf 12013707411)) (node (lf 106115691372719) (lf 9371927868729675431980) (lf 106115691372719) (lf 106115691372719)) (node (lf 52232909840411) (lf 8412670172889455689804) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 138001998348358) (lf 3178765) (lf 3178765))) (node (node (lf 120958896783500) (lf 8043681219631762702360) (lf 7453376422963449479230) (lf 120958896783500)) (node (lf 7822338331541218279556) (lf 1008926169741606964) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1585320401323098144) (lf 138002266234954) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3162431) (lf 7305658325498614562824) (lf 3162431) (lf 3162431))) (node (node (lf 127005338427555) (lf 1008906378532012072) (lf 127005338427555) (lf 127005338427555)) (node (lf 51132458688525) (lf 8486529194683838267446) (lf 51132458688525) (lf 51132458688525)) (node (lf 109412288176133265261609002) (lf 134700106907668) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539303) (lf 6125057699778824273932) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 548883) (lf 3506553) (lf 101164465897484) (lf 548883)) (node (lf 129204361732267) (lf 981890277923356712) (lf 129204361732267) (lf 129204361732267)) (node (lf 6375989319) (lf 123158724870216) (lf 6375989319) (lf 6375989319)) (node (lf 13503516619794991923246) (lf 1103492969715548186) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9887652990688889487364) (lf 12214255627) (lf 12348932128) (lf 9887652990688889487364)) (node (lf 1387172460461588500) (lf 112161729380396) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 2023641) (lf 9150566950839874437184) (lf 2023641) (lf 2023641)) (node (lf 1040507) (lf 134701315375142) (lf 1040507) (lf 1040507))) (node (node (lf 12282175635) (lf 7822194189957278826520) (lf 7453367404769078444074) (lf 12282175635)) (node (lf 12953567420) (lf 1026920777309929524) (lf 12953567420) (lf 12953567420)) (node (lf 6510321749) (lf 9371999943915899535436) (lf 6510321749) (lf 6510321749)) (node (lf 3277083) (lf 104461859930174) (lf 3277083) (lf 3277083))) (node (node (lf 10625756950164884619280) (lf 8412697165899917639704) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 48933166948361) (lf 112162400469046) (lf 48933166948361) (lf 48933166948361)) (node (lf 8634112179769926238370) (lf 1103486371437723656) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3457353) (lf 7231979435594699227144) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1409359877) (lf 3506559) (lf 7453223277486374420500) (lf 1409359877)) (node (lf 11068262641749675245580) (lf 1144026463994478632) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 13758963857) (lf 125358553464916) (lf 13758963857) (lf 13758963857)) (node (lf 2023669) (lf 138001863180320) (lf 2023669) (lf 2023669))) (node (node (lf 81605370723245044590002182) (lf 15436177510) (lf 882795691481890852) (lf 81605370723245044590002182)) (node (lf 16577405111) (lf 8633941012189639344172) (lf 16577405111) (lf 16577405111)) (node (lf 53332287234073) (lf 8043699260418551283784) (lf 53332287234073) (lf 53332287234073)) (node (lf 69826438225983) (lf 138000118693930) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10268876937) (lf 1143997876691959832) (lf 909835981346619440) (lf 10268876937)) (node (lf 14161633475) (lf 918839882200645684) (lf 14161633475) (lf 14161633475)) (node (lf 69825498701903) (lf 9371999948313946046548) (lf 69825498701903) (lf 69825498701903)) (node (lf 3457321) (lf 1103500669518282826) (lf 3457321) (lf 3457321))) (node (node (lf 15235113123) (lf 918828887084204072) (lf 15235113123) (lf 15235113123)) (node (lf 1777865) (lf 8265042165009354391606) (lf 1777865) (lf 1777865)) (node (lf 61029808136231) (lf 666609718919331852) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227993) (lf 6124985642184786214924) (lf 3227993) (lf 3227993)))) (node (node (node (lf 11074183301) (lf 128652189450280) (lf 8191264177221939052564) (lf 11074183301)) (node (lf 3154468903) (lf 1035953265466703912) (lf 3154468903) (lf 3154468903)) (node (lf 1728707) (lf 126459138850916) (lf 1728707) (lf 1728707)) (node (lf 991349) (lf 1103486373316771876) (lf 991349) (lf 991349))) (node (node (lf 2214731785) (lf 1144024264971190283) (lf 828755801064947750) (lf 2214731785)) (node (lf 136352328261784) (lf 9371864818334892130348) (lf 136352328261784) (lf 136352328261784)) (node (lf 123709622493337) (lf 9371954905720602493000) (lf 123709622493337) (lf 123709622493337)) (node (lf 3293443) (lf 134704670638128) (lf 3293443) (lf 3293443))) (node (node (lf 14698143899) (lf 126454038577176) (lf 107764488454212) (lf 14698143899)) (node (lf 117111747289283) (lf 1008918473160097844) (lf 117111747289283) (lf 117111747289283)) (node (lf 140202699612367) (lf 9150612004428334268512) (lf 140202699612367) (lf 140202699612367)) (node (lf 3309873) (lf 909801896485847048) (lf 3309873) (lf 3309873))) (node (node (lf 125355869642914) (lf 123151745187880) (lf 125355869642914) (lf 125355869642914)) (node (lf 129207314784459) (lf 8486457137089800208438) (lf 129207314784459) (lf 129207314784459)) (node (lf 2040037) (lf 1130514566540247052) (lf 2040037) (lf 2040037)) (node (lf 3514795) (lf 7231817308207136849932) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605869320014209030) (lf 1035922481624170540) (lf 7969903251635556663322) (lf 79791760605869320014209030)) (node (lf 11215841098488869093392) (lf 1053936877918650412) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974726248130400518164) (lf 8265060184905422045248) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2040055) (lf 137999849750566) (lf 2040055) (lf 2040055))) (node (node (lf 1728659) (lf 1117018061242564708) (lf 7453340380972290916390) (lf 1728659)) (node (lf 140200686117023) (lf 9150593961442522431532) (lf 140200686117023) (lf 140200686117023)) (node (lf 104576584825608357357895706) (lf 9371900864724097204300) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293453) (lf 118759604838488) (lf 3293453) (lf 3293453))) (node (node (lf 2214846491) (lf 9150485864056349065240) (lf 8191327250706466537534) (lf 2214846491)) (node (lf 8412670172896167501956) (lf 1117012562409111604) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 123709958095064) (lf 1130480481410842632) (lf 123709958095064) (lf 123709958095064)) (node (lf 3350935) (lf 7231889363602151653384) (lf 3350935) (lf 3350935))) (node (node (lf 126456052375714) (lf 1116992771199516712) (lf 126456052375714) (lf 126456052375714)) (node (lf 12249124504285601153036) (lf 9371981917422762115126) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 129207851638955) (lf 1103489670777962516) (lf 129207851638955) (lf 129207851638955)) (node (lf 3457387) (lf 747674507178983436) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 7453376395475658784780) (lf 1204357)) (node (lf 8633859947400709554314) (lf 1053947873035026472) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1695943) (lf 136352864600136) (lf 1695943) (lf 1695943)) (node (lf 958547) (lf 137999044952090) (lf 958547) (lf 958547))) (node (node (lf 11611021453) (lf 12886040640) (lf 972886377069330464) (lf 11611021453)) (node (lf 1396149973036711974) (lf 125355869110316) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 1827015) (lf 8634085138372831739968) (lf 1827015) (lf 1827015)) (node (lf 2056427) (lf 138001058709546) (lf 2056427) (lf 2056427))) (node (node (lf 1499289) (lf 8486276976612030644248) (lf 7969903260431649685546) (lf 1499289)) (node (lf 5033730115) (lf 12885426228) (lf 5033730115) (lf 5033730115)) (node (lf 14832853205) (lf 8486484175180238897236) (lf 14832853205) (lf 14832853205)) (node (lf 3244321) (lf 1103500669115629636) (lf 3244321) (lf 3244321))) (node (node (lf 1335331) (lf 8486511163792654336024) (lf 1335331) (lf 1335331)) (node (lf 13490512069) (lf 125356540198966) (lf 13490512069) (lf 13490512069)) (node (lf 13134604257418382426180) (lf 1103490769484300296) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3342667) (lf 7305793433487435923464) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483134469) (lf 10201686040) (lf 909808493555744788) (lf 2483134469)) (node (lf 103915460059301) (lf 1053958868151468072) (lf 103915460059301) (lf 103915460059301)) (node (lf 15101141137) (lf 139652204838996) (lf 15101141137) (lf 15101141137)) (node (lf 2007219) (lf 134704670638112) (lf 2007219) (lf 2007219))) (node (node (lf 1695889) (lf 16644137080) (lf 855785095276511268) (lf 1695889)) (node (lf 12819292327) (lf 7822320301741961707564) (lf 12819292327) (lf 12819292327)) (node (lf 15101272277) (lf 9150503904843137646664) (lf 15101272277) (lf 15101272277)) (node (lf 14093884496544365527102) (lf 16845832240) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14563877001) (lf 7822239225953552613400) (lf 999917870841004080) (lf 14563877001)) (node (lf 46734143692867) (lf 1026926274868150324) (lf 46734143692867) (lf 46734143692867)) (node (lf 105785658228184424664121374) (lf 8634085152666482901082) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244331) (lf 138002266177610) (lf 3244331) (lf 3244331))) (node (node (lf 55528894275619) (lf 1026915279751708712) (lf 55528894275619) (lf 55528894275619)) (node (lf 1663051) (lf 9371846809433940754486) (lf 1663051) (lf 1663051)) (node (lf 13208400238163494748198) (lf 1130493675819008012) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3440987) (lf 7010429357724455305228) (lf 3440987) (lf 3440987)))) (node (node (node (lf 73735) (lf 94567328546860) (lf 7453223280784909303834) (lf 73735)) (node (lf 7449468967) (lf 1144042956669141032) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 136354877866086) (lf 1744981) (lf 1744981)) (node (lf 2040053) (lf 1103490771363348516) (lf 2040053) (lf 2040053))) (node (node (lf 1187981) (lf 1008918476045942860) (lf 891803990382477350) (lf 1187981)) (node (lf 1564735) (lf 8486457131592242069548) (lf 1564735) (lf 1564735)) (node (lf 136904298930329) (lf 8634112164368642523208) (lf 136904298930329) (lf 136904298930329)) (node (lf 3547567) (lf 138003608223792) (lf 3547567) (lf 3547567))) (node (node (lf 12684845205) (lf 7379562404179991855128) (lf 972888582535184458) (lf 12684845205)) (node (lf 125907840344261) (lf 1117004865827602484) (lf 125907840344261) (lf 125907840344261)) (node (lf 9371954918371161129118) (lf 9150639026026098540640) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3473717) (lf 828752500516749320) (lf 3473717) (lf 3473717))) (node (node (lf 125355869642884) (lf 136347495333928) (lf 125355869642884) (lf 125355869642884)) (node (lf 8043708269824413548682) (lf 8265123229802647207990) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136354878750920) (lf 137998105427980) (lf 136354878750920) (lf 136354878750920)) (node (lf 3424613) (lf 8191048000041778364428) (lf 3424613) (lf 3424613)))) (node (node (node (lf 109961364447364) (lf 425995) (lf 972867685371379744) (lf 109961364447364)) (node (lf 3691421747) (lf 7379517379178834346028) (lf 3691421747) (lf 3691421747)) (node (lf 119311307415701) (lf 9150503900445091135552) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114783927) (lf 1103486373450989606) (lf 17114783927) (lf 17114783927))) (node (node (lf 46732801122323) (lf 10200875032) (lf 7453376409769309945894) (lf 46732801122323)) (node (lf 1144019871287656622) (lf 9371972904725949218860) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 122610245066907) (lf 8634058123372137234508) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260687) (lf 16443179118) (lf 3260687) (lf 3260687))) (node (node (lf 6375596059) (lf 8265060162915189489688) (lf 6375596059) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 1053965465221333044) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778806339) (lf 134699301470216) (lf 6778806339) (lf 6778806339)) (node (lf 3522881) (lf 101164196954120) (lf 3522881) (lf 3522881))) (node (node (lf 22542605918217) (lf 13690830888) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832738507) (lf 112163071557696) (lf 14832738507) (lf 14832738507)) (node (lf 1126029114627145898) (lf 137999044313114) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3342703) (lf 8191102043237306908684) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 286725) (lf 3162487) (lf 101164465389580) (lf 286725)) (node (lf 1333091880732491784) (lf 15435874344) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 13758931085) (lf 126456722931776) (lf 13758931085) (lf 13758931085)) (node (lf 7315693613) (lf 1130496975293464602) (lf 7315693613) (lf 7315693613))) (node (node (lf 352267) (lf 112159514787892) (lf 111055640854560) (lf 352267)) (node (lf 12282388643) (lf 8412535047308448284716) (lf 12282388643) (lf 12282388643)) (node (lf 9003002017000365523092) (lf 8486457142587358347328) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1693419988264583256) (lf 909818392046288934) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10182981059645284720644) (lf 1026904284635398168) (lf 909820588183650346) (lf 10182981059645284720644)) (node (lf 1581121) (lf 9372062976718496792620) (lf 1581121) (lf 1581121)) (node (lf 9224371956933029609626) (lf 9150593979034708475980) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227925) (lf 1130512370872401982) (lf 3227925) (lf 3227925))) (node (node (lf 1564831) (lf 8043735262827291246616) (lf 1564831) (lf 1564831)) (node (lf 15503794375) (lf 1117019159478976564) (lf 15503794375) (lf 15503794375)) (node (lf 15369789635) (lf 1130494775062216712) (lf 15369789635) (lf 15369789635)) (node (lf 3342661) (lf 855785093397463048) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597579) (lf 3506557) (lf 8191327223218675843084) (lf 1597579)) (node (lf 26941055131685) (lf 1053952271081603112) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893214409) (lf 125358016593996) (lf 13893214409) (lf 13893214409)) (node (lf 1007715) (lf 138000118136864) (lf 1007715) (lf 1007715))) (node (node (lf 7527046280383705464964) (lf 14228217940) (lf 7305658340891777351716) (lf 7527046280383705464964)) (node (lf 105015777091763) (lf 7379562415175108132908) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332287332425) (lf 8634112159970596012096) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056413) (lf 1130512369530224682) (lf 2056413) (lf 2056413))) (node (node (lf 1253401) (lf 900803493190074392) (lf 111063023042608) (lf 1253401)) (node (lf 13356277955) (lf 15033172020) (lf 13356277955) (lf 13356277955)) (node (lf 1843421) (lf 8634085149367948017748) (lf 1843421) (lf 1843421)) (node (lf 3211559) (lf 138001863524420) (lf 3211559) (lf 3211559))) (node (node (lf 11476967587) (lf 9371981900930087698456) (lf 11476967587) (lf 11476967587)) (node (lf 13490512009) (lf 7822284278442500816950) (lf 13490512009) (lf 13490512009)) (node (lf 15369789637) (lf 1130522262853320712) (lf 15369789637) (lf 15369789637)) (node (lf 3375445) (lf 8191264170624869285896) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9463472261) (lf 94567328481320) (lf 972878684514615316) (lf 9463472261)) (node (lf 846771849111306380) (lf 1035947767908483112) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6107603027) (lf 136354072559706) (lf 6107603027) (lf 6107603027)) (node (lf 2056419) (lf 1103475378200330276) (lf 2056419) (lf 2056419))) (node (node (lf 1695903) (lf 1026926274868150283) (lf 101166076510244) (lf 1695903)) (node (lf 136901614297241) (lf 9371846803936382615596) (lf 136901614297241) (lf 136901614297241)) (node (lf 16711950553) (lf 9371900862525073948744) (lf 16711950553) (lf 16711950553)) (node (lf 3162371) (lf 138001863180336) (lf 3162371) (lf 3162371))) (node (node (lf 119309428007049) (lf 105563317338136) (lf 972881985465417790) (lf 119309428007049)) (node (lf 55530236715013) (lf 981894675969933364) (lf 55530236715013) (lf 55530236715013)) (node (lf 140202833862875) (lf 8634112174264247173210) (lf 140202833862875) (lf 140202833862875)) (node (lf 3440941) (lf 5460866824533992112136) (lf 3440941) (lf 3440941))) (node (node (lf 55528894341157) (lf 100059182432296) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291179273090748661770) (lf 8486421108292781178934) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15503777959) (lf 137998104920076) (lf 15503777959) (lf 15503777959)) (node (lf 3277151) (lf 8191020978444014092300) (lf 3277151) (lf 3277151)))) (node (node (node (lf 40133852209157) (lf 918828891312324652) (lf 84669777707034) (lf 40133852209157)) (node (lf 104465350082726) (lf 900814488306352172) (lf 104465350082726) (lf 104465350082726)) (node (lf 51133264076869) (lf 7527172407557188288576) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147495) (lf 972867687720615972) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570207763) (lf 1035944471856726100) (lf 882806693175001126) (lf 5570207763)) (node (lf 11732696719620923834398) (lf 8412697176895033917484) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 51133398278219) (lf 9372062992111659581512) (lf 51133398278219) (lf 51133398278219)) (node (lf 3260681) (lf 138001461477438) (lf 3260681) (lf 3260681))) (node (node (lf 103364428988556) (lf 9150449835259330035736) (lf 7305793463174249873470) (lf 103364428988556)) (node (lf 125907840311429) (lf 1035944469373550644) (lf 125907840311429) (lf 125907840311429)) (node (lf 53332555800609) (lf 9150639029324633423974) (lf 53332555800609) (lf 53332555800609)) (node (lf 3424567) (lf 828753600028393480) (lf 3424567) (lf 3424567))) (node (node (lf 88859811084653856798556166) (lf 918834384642424872) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 8634085132875273601078) (lf 1679437) (lf 1679437)) (node (lf 61030076801067) (lf 1103473178103300116) (lf 61030076801067) (lf 61030076801067)) (node (lf 3408231) (lf 891789696731185164) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 286731) (lf 3424633) (lf 882806691430170636) (lf 286731)) (node (lf 10994736874783114616842) (lf 900825483422728232) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 5302214727) (lf 112163608428616) (lf 5302214727) (lf 5302214727)) (node (lf 69826438324303) (lf 1130507970409906202) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1400971) (lf 128652189450292) (lf 111063023042592) (lf 1400971)) (node (lf 1387172460461703204) (lf 9371765739143089799212) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16577716441) (lf 8265123235300205346880) (lf 16577716441) (lf 16577716441)) (node (lf 16711884985) (lf 1103500667102363686) (lf 16711884985) (lf 16711884985))) (node (node (lf 14295441557) (lf 7084324427007554584600) (lf 972878685991010346) (lf 14295441557)) (node (lf 175926222913568) (lf 918834384642424884) (lf 175926222913568) (lf 175926222913568)) (node (lf 6510321755) (lf 9371972922318135263308) (lf 6510321755) (lf 6510321755)) (node (lf 3162395) (lf 1103500668712976446) (lf 3162395) (lf 3162395))) (node (node (lf 53330676293657) (lf 8634031073187070640152) (lf 53330676293657) (lf 53330676293657)) (node (lf 48933166964805) (lf 1144050653250650164) (lf 48933166964805) (lf 48933166964805)) (node (lf 15504007331) (lf 137997836484616) (lf 15504007331) (lf 15504007331)) (node (lf 3260743) (lf 972878683709308936) (lf 3260743) (lf 3260743)))) (node (node (node (lf 873787397950750852) (lf 3408255) (lf 909808493555613716) (lf 873787397950750852)) (node (lf 59926403964941) (lf 1008918473160097832) (lf 59926403964941) (lf 59926403964941)) (node (lf 1843407) (lf 139651667968076) (lf 1843407) (lf 1843407)) (node (lf 811059) (lf 16845832224) (lf 811059) (lf 811059))) (node (node (lf 385055) (lf 15301640203) (lf 7453250307880231714852) (lf 385055)) (node (lf 12819308727) (lf 8265006130714777223212) (lf 12819308727) (lf 12819308727)) (node (lf 48933972287513) (lf 9371999937318829768768) (lf 48933972287513) (lf 48933972287513)) (node (lf 1810621) (lf 1130522265135022122) (lf 1810621) (lf 1810621))) (node (node (lf 48930482233353) (lf 1008889885857579032) (lf 909831583300042800) (lf 48930482233353)) (node (lf 13624729795) (lf 16643981364) (lf 13624729795) (lf 13624729795)) (node (lf 1826911) (lf 9150611997831264501844) (lf 1826911) (lf 1826911)) (node (lf 3326247) (lf 1130525565549002822) (lf 3326247) (lf 3326247))) (node (node (lf 12013854883) (lf 11543085096) (lf 12013854883) (lf 12013854883)) (node (lf 14564270277) (lf 9371810780636921724982) (lf 14564270277) (lf 14564270277)) (node (lf 1892455) (lf 137997836992520) (lf 1892455) (lf 1892455)) (node (lf 3490133) (lf 5682263784414951669772) (lf 3490133) (lf 3490133)))) (node (node (node (lf 10000375941) (lf 1138728) (lf 7453367392674450538516) (lf 10000375941)) (node (lf 3288719399) (lf 1053965465221333032) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 128657893703776) (lf 14295916739) (lf 14295916739)) (node (lf 1859763) (lf 134702523777060) (lf 1859763) (lf 1859763))) (node (node (lf 1140957193) (lf 954873077803057163) (lf 7969885242734605287460) (lf 1140957193)) (node (lf 1116998273120780440) (lf 8412634126500250615852) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16711884953) (lf 8412724213885960978504) (lf 16711884953) (lf 16711884953)) (node (lf 3252619) (lf 134703730999344) (lf 3252619) (lf 3252619))) (node (node (lf 10404368998033136959498) (lf 119856968712216) (lf 909834889216999492) (lf 10404368998033136959498)) (node (lf 97926681115941660810297348) (lf 1144024264971190324) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14967070927) (lf 9371999951612480929882) (lf 14967070927) (lf 14967070927)) (node (lf 3211569) (lf 7453151213295266594824) (lf 3211569) (lf 3211569))) (node (node (lf 125905692565667) (lf 112155286732840) (lf 125905692565667) (lf 125905692565667)) (node (lf 129206509478091) (lf 8043735279319965663286) (lf 129206509478091) (lf 129206509478091)) (node (lf 15504023753) (lf 1103490769752735756) (lf 15504023753) (lf 15504023753)) (node (lf 3408225) (lf 6272586616372495335436) (lf 3408225) (lf 3408225)))) (node (node (node (lf 79790579942186610048679940) (lf 1008900883859898412) (lf 999900282681540634) (lf 79790579942186610048679940)) (node (lf 26941055115281) (lf 1008900880973856812) (lf 26941055115281) (lf 26941055115281)) (node (lf 102762974726248130400632852) (lf 9150485886046581620800) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986798647) (lf 1103475378334548006) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161191059) (lf 1026943867054456843) (lf 999900283486847014) (lf 14161191059)) (node (lf 106115691372703) (lf 8412724198492798189612) (lf 106115691372703) (lf 106115691372703)) (node (lf 50033349713947) (lf 8486457149184428113996) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195149) (lf 134703731900490) (lf 3195149) (lf 3195149))) (node (node (lf 990895282450497676) (lf 8265042148516679974936) (lf 7969885257028256448574) (lf 990895282450497676)) (node (lf 8412634141899923931268) (lf 1026940568519524404) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101321437) (lf 138003608412254) (lf 15101321437) (lf 15101321437)) (node (lf 3211583) (lf 7453232278088559411208) (lf 3211583) (lf 3211583))) (node (node (lf 127005875298467) (lf 1026920777309929512) (lf 127005875298467) (lf 127005875298467)) (node (lf 51132458639373) (lf 8634103147273783115830) (lf 51132458639373) (lf 51132458639373)) (node (lf 109412288176133265261412394) (lf 134702523645972) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3359083) (lf 738667307924226060) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548899) (lf 3539321) (lf 7305766414088694906892) (lf 548899)) (node (lf 129204227498147) (lf 1008911876090232872) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449731143) (lf 125357748158536) (lf 7449731143) (lf 7449731143)) (node (lf 13503584176538449985582) (lf 1130514567479771162) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 9887797105876965343236) (lf 12214951990) (lf 909831583300042784) (lf 9887797105876965343236)) (node (lf 1499191) (lf 116559775957036) (lf 1499191) (lf 1499191)) (node (lf 14967005383) (lf 9371927879724791709760) (lf 14967005383) (lf 14967005383)) (node (lf 1007723) (lf 137999850258470) (lf 1007723) (lf 1007723))) (node (node (lf 1253523) (lf 8043555118842196099096) (lf 7969876238833885413418) (lf 1253523)) (node (lf 12953551032) (lf 1035927976698888244) (lf 12953551032) (lf 12953551032)) (node (lf 6510321741) (lf 9372062994310682837068) (lf 6510321741) (lf 6510321741)) (node (lf 3293467) (lf 138001460871230) (lf 3293467) (lf 3293467))) (node (node (lf 10625756967207516225560) (lf 8486484142194890063896) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1477229061188665412) (lf 116560447045686) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 1876069) (lf 1130507969201946632) (lf 1876069) (lf 1876069)) (node (lf 3490121) (lf 7305766411889671651336) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2483101701) (lf 3539327) (lf 828753600833699860) (lf 2483101701)) (node (lf 11068532859376786292772) (lf 981901273039798312) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1843405) (lf 126458065109076) (lf 1843405) (lf 1843405)) (node (lf 2056437) (lf 134703462531104) (lf 2056437) (lf 2056437))) (node (node (lf 1187979) (lf 15704342539) (lf 891802890870849572) (lf 1187979)) (node (lf 105015642841255) (lf 9150449846254446313516) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769369) (lf 8265060189303468556360) (lf 66526963769369) (lf 66526963769369)) (node (lf 14093884496544902529118) (lf 12348989488) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12416393365) (lf 100065759117336) (lf 972886377069330480) (lf 12416393365)) (node (lf 15235375299) (lf 954868679756480564) (lf 15235375299) (lf 15235375299)) (node (lf 69825498701855) (lf 9372062998708729348180) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522857) (lf 1130522267282505802) (lf 3522857) (lf 3522857))) (node (node (lf 8338730055520019054755) (lf 954857684640038952) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270217) (lf 8412616117599299239990) (lf 14564270217) (lf 14564270217)) (node (lf 13208400242012121219142) (lf 1130484879725854732) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3277145) (lf 6272559594774731063308) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221666949) (lf 136348770959400) (lf 909808495971876884) (lf 13221666949)) (node (lf 4228243499) (lf 1053967664244621352) (lf 4228243499) (lf 4228243499)) (node (lf 1728659) (lf 128658162139236) (lf 1728659) (lf 1728659)) (node (lf 958565) (lf 855774097408770084) (lf 958565) (lf 958565))) (node (node (lf 3288473609) (lf 981896874993221639) (lf 7453250308979743342630) (lf 3288473609)) (node (lf 12953559213) (lf 8043735273822407524396) (lf 12953559213) (lf 12953559213)) (node (lf 119311307448473) (lf 8634103157169387765832) (lf 119311307448473) (lf 119311307448473)) (node (lf 3318163) (lf 118755510911024) (lf 3318163) (lf 3318163))) (node (node (lf 14698111123) (lf 128653061865496) (lf 972886383511928902) (lf 14698111123)) (node (lf 125907840311491) (lf 1026932871938015284) (lf 125907840311491) (lf 125907840311491)) (node (lf 140202699612319) (lf 9371972933313251541088) (lf 140202699612319) (lf 140202699612319)) (node (lf 3375413) (lf 972852292208558088) (lf 3375413) (lf 3375413))) (node (node (lf 1026915284114751620) (lf 125351036878888) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129206509461699) (lf 8634031089679745056822) (lf 129206509461699) (lf 129206509461699)) (node (lf 1876169) (lf 1103500665357533196) (lf 1876169) (lf 1876169)) (node (lf 3162467) (lf 7305604284502109274124) (lf 3162467) (lf 3162467)))) (node (node (node (lf 83572548509828) (lf 1053936880133685292) (lf 8191264180520473935898) (lf 83572548509828)) (node (lf 11215908654132681342992) (lf 1116987273641361452) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311307530389) (lf 8412634137495366893632) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130743) (lf 134702523793446) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013756563) (lf 1144039658134208523) (lf 7305793449980110340134) (lf 12013756563)) (node (lf 140200551833775) (lf 9371954890327439704108) (lf 140200551833775) (lf 140200551833775)) (node (lf 104576584816600607743361050) (lf 8265123241897275113548) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162383) (lf 138003206307928) (lf 3162383) (lf 3162383))) (node (node (lf 4228128799) (lf 9371846792941266337816) (lf 4228128799) (lf 4228128799)) (node (lf 1630279) (lf 1144034160575987764) (lf 1630279) (lf 1630279)) (node (lf 1859683) (lf 1103463281693196296) (lf 1859683) (lf 1859683)) (node (lf 3375425) (lf 7305676339897124077576) (lf 3375425) (lf 3375425))) (node (node (lf 126456052433063) (lf 1144014369366392872) (lf 126456052433063) (lf 126456052433063)) (node (lf 100344827939107644646129676) (lf 9371999931821271629878) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 137454725906634) (lf 1103490770289606676) (lf 137454725906634) (lf 137454725906634)) (node (lf 3506539) (lf 828753600296828940) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 8191246158425383026700) (lf 1335429)) (node (lf 1053937981860438154) (lf 1116998268757737512) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1827023) (lf 139651399532616) (lf 1827023) (lf 1827023)) (node (lf 1007735) (lf 134701180551200) (lf 1007735) (lf 1007735))) (node (node (lf 13758505101) (lf 13690830855) (lf 972888576092618784) (lf 13758505101)) (node (lf 11437512784544503578662) (lf 126455380754476) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2023647) (lf 9150593972437638709312) (lf 2023647) (lf 2023647)) (node (lf 2056411) (lf 855777395943653418) (lf 2056411) (lf 2056411))) (node (node (lf 1302675) (lf 9150359763266782461976) (lf 8191264189316566958122) (lf 1302675)) (node (lf 5570601027) (lf 13422362676) (lf 5570601027) (lf 5570601027)) (node (lf 14832853197) (lf 8634058127770183745620) (lf 14832853197) (lf 14832853197)) (node (lf 3277089) (lf 1130522266879852612) (lf 3277089) (lf 3277089))) (node (node (lf 2617548835) (lf 8634085116382599184408) (lf 2617548835) (lf 2617548835)) (node (lf 14564270279) (lf 126456051843126) (lf 14564270279) (lf 14564270279)) (node (lf 13134604257418382426148) (lf 1130512367248523272) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3391821) (lf 7969876220142187741192) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630618117) (lf 900803497686532120) (lf 855785094202769428) (lf 4630618117)) (node (lf 95119232770189) (lf 1117009263874179112) (lf 95119232770189) (lf 95119232770189)) (node (lf 1646737) (lf 123159932829786) (lf 1646737) (lf 1646737)) (node (lf 2056439) (lf 138003608223776) (lf 2056439) (lf 2056439))) (node (node (lf 1302667) (lf 17046683659) (lf 882806693040783396) (lf 1302667)) (node (lf 16577454263) (lf 8043681230626878980140) (lf 16577454263) (lf 16577454263)) (node (lf 14564368585) (lf 9371864833728054919240) (lf 14564368585) (lf 14564368585)) (node (lf 140204511772894) (lf 134702925594672) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 14564139161) (lf 8043600154838469885976) (lf 118754638495792) (lf 14564139161)) (node (lf 46734412128323) (lf 1035933474257109044) (lf 46734412128323) (lf 46734412128323)) (node (lf 12913288357932668928030) (lf 9150593986731289870426) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3260715) (lf 1103503968992739416) (lf 3260715) (lf 3260715))) (node (node (lf 29140078370853) (lf 1035922479140667432) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829979623499) (lf 7822338321638029361206) (lf 58829979623499) (lf 58829979623499)) (node (lf 13208400242012120989734) (lf 1130494775330652172) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3473755) (lf 7231790286609372577804) (lf 3473755) (lf 3473755)))) (node (node (node (lf 319495) (lf 819749699509993516) (lf 828753601236353050) (lf 319495)) (node (lf 7449600047) (lf 1144050653250650152) (lf 7449600047) (lf 7449600047)) (node (lf 48933972369429) (lf 139653412798566) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007269) (lf 1130512369127571492) (lf 2007269) (lf 2007269))) (node (node (lf 1187977) (lf 1026932874555457612) (lf 909818389160394790) (lf 1187977)) (node (lf 69823350956087) (lf 8634031084182186917932) (lf 69823350956087) (lf 69823350956087)) (node (lf 9150593986187708924056) (lf 9150620998433449492552) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3383707) (lf 16442572848) (lf 3383707) (lf 3383707))) (node (node (lf 12684845197) (lf 7822284261949826400280) (lf 999910180299456586) (lf 12684845197)) (node (lf 125908377215173) (lf 1144026463994478644) (lf 125908377215173) (lf 125908377215173)) (node (lf 1843297) (lf 9372063005305799114848) (lf 1843297) (lf 1843297)) (node (lf 3506485) (lf 7231862342004387381256) (lf 3506485) (lf 3506485))) (node (node (lf 1368103) (lf 139646432870440) (lf 1368103) (lf 1368103)) (node (lf 8634004080183119200394) (lf 8412697182392592056374) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 1130488178797658132) (lf 1925227) (lf 1925227)) (node (lf 3457381) (lf 693631315811188748) (lf 3457381) (lf 3457381)))) (node (node (node (lf 109961364504713) (lf 1138740) (lf 101166210138144) (lf 109961364504713)) (node (lf 3557187619) (lf 7527091331768779194412) (lf 3557187619) (lf 3557187619)) (node (lf 121510330671253) (lf 9371864829330008408128) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023655) (lf 1130507971215212582) (lf 2023655) (lf 2023655))) (node (node (lf 46732801155093) (lf 864774695634141208) (lf 7969885243834116915238) (lf 46732801155093)) (node (lf 1144019871287656606) (lf 8634112148975479734316) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 122610245001371) (lf 9150566957436944203852) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293455) (lf 12349038702) (lf 3293455) (lf 3293455))) (node (node (lf 6375858207) (lf 8412634115505134338072) (lf 6375858207) (lf 6375858207)) (node (lf 12027736542807803314182) (lf 1117015860944044084) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7181492323) (lf 137997836353544) (lf 7181492323) (lf 7181492323)) (node (lf 3547567) (lf 882780298319101960) (lf 3547567) (lf 3547567))) (node (node (lf 26940786663433) (lf 14227767336) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758980237) (lf 116561118134336) (lf 13758980237) (lf 13758980237)) (node (lf 7315742821) (lf 738675009538785306) (lf 7315742821) (lf 7315742821)) (node (lf 3482023) (lf 828755799320117260) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 891789696731316236) (lf 548869)) (node (lf 1400875) (lf 15704342568) (lf 1400875) (lf 1400875)) (node (lf 14832738445) (lf 128655746220096) (lf 14832738445) (lf 14832738445)) (node (lf 7315497005) (lf 84670650122266) (lf 7315497005) (lf 7315497005))) (node (node (lf 614411) (lf 119856096297012) (lf 104465953177632) (lf 614411)) (node (lf 12282388627) (lf 8486322023603420708908) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834291348) (lf 8634031095177303195712) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 206716307161204) (lf 1103492970520854566) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10268876947) (lf 1053925882802274328) (lf 855785095679164458) (lf 10268876947)) (node (lf 35738356162593) (lf 12214255668) (lf 35738356162593) (lf 35738356162593)) (node (lf 9224362949183415074970) (lf 9371954907919625748556) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277077) (lf 909831586185822270) (lf 3277077) (lf 3277077))) (node (node (lf 1826975) (lf 8265096191712208519192) (lf 1826975) (lf 1826975)) (node (lf 15503777987) (lf 1144040757645852724) (lf 15503777987) (lf 15503777987)) (node (lf 15369789603) (lf 1103475376321282056) (lf 15369789603) (lf 15369789603)) (node (lf 3162439) (lf 882806691161735176) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335443) (lf 3539325) (lf 972854492708667404) (lf 1335443)) (node (lf 26941055131661) (lf 1144024264971190312) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695949) (lf 126457528238156) (lf 1695949) (lf 1695949)) (node (lf 1007699) (lf 16442064928) (lf 1007699) (lf 1007699))) (node (node (lf 139271) (lf 14630469643) (lf 7453232293481722200100) (lf 139271)) (node (lf 101717107957927) (lf 7527136367765052981292) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769429) (lf 9150620994035402981440) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056381) (lf 1103492970789290026) (lf 2056381) (lf 2056381))) (node (node (lf 18143619751945) (lf 918817891967991832) (lf 118759604551728) (lf 18143619751945)) (node (lf 13624713411) (lf 15301640244) (lf 13624713411) (lf 13624713411)) (node (lf 14832804045) (lf 9150593983432754987092) (lf 14832804045) (lf 14832804045)) (node (lf 3227943) (lf 1130514570432561222) (lf 3227943) (lf 3227943))) (node (node (lf 12013838499) (lf 9372062965723380514840) (lf 12013838499) (lf 12013838499)) (node (lf 14564270277) (lf 8043645207327418089526) (lf 14564270277) (lf 14564270277)) (node (lf 15369789605) (lf 1103503963624030216) (lf 15369789605) (lf 15369789605)) (node (lf 3391829) (lf 909801898902110216) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10000343173) (lf 3489988619) (lf 999900282278887444) (lf 10000343173)) (node (lf 103365704188044) (lf 1117012562409111592) (lf 103365704188044) (lf 103365704188044)) (node (lf 12470404363979179180050) (lf 139652607492186) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2056403) (lf 1130496975964553252) (lf 2056403) (lf 2056403))) (node (node (lf 1695919) (lf 1053947875249963072) (lf 7453340379872779288612) (lf 1695919)) (node (lf 136902151184537) (lf 7822338316140471222316) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101272217) (lf 8634058121173113978952) (lf 15101272217) (lf 15101272217)) (node (lf 3187075) (lf 134703462531120) (lf 3187075) (lf 3187075))) (node (node (lf 972878684850651272) (lf 109961363914776) (lf 999903583229689918) (lf 972878684850651272)) (node (lf 55531042086981) (lf 1008916274136809524) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025195679) (lf 9150621008329054142554) (lf 123710025195679) (lf 123710025195679)) (node (lf 3457325) (lf 7305541231908302716936) (lf 3457325) (lf 3457325))) (node (node (lf 55528894275589) (lf 426024) (lf 55528894275589) (lf 55528894275589)) (node (lf 99740291233317385855918090) (lf 8633995060882726027318) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1108012517094375590) (lf 134702523580428) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3318163) (lf 666609718046916620) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40134925950981) (lf 954857688331354156) (lf 855785094605422618) (lf 40134925950981)) (node (lf 35737416622125) (lf 918828887084269612) (lf 35737416622125) (lf 35737416622125)) (node (lf 51133264076821) (lf 7822320312737077985344) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121147447) (lf 1103503965503078436) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220755) (lf 1144030862041055243) (lf 891813892429758502) (lf 1220755)) (node (lf 96114251527134608588390430) (lf 8486484153190006341676) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 51133398212635) (lf 8043735291414593568844) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293449) (lf 134703329247300) (lf 3293449) (lf 3293449))) (node (node (lf 120956615032972) (lf 7527172385566955733016) (lf 7453367415764194721854) (lf 120956615032972)) (node (lf 125908377182341) (lf 1117009263874179124) (lf 125908377182341) (lf 125908377182341)) (node (lf 1585320401457348696) (lf 9371999958209550696550) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3473719) (lf 7010510420318724866056) (lf 3473719) (lf 3473719))) (node (node (lf 88859811120685952419553286) (lf 954863182198259752) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 59928551710789) (lf 9150593966940080570422) (lf 59928551710789) (lf 59928551710789)) (node (lf 61030076604459) (lf 1130494775867523092) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424615) (lf 909804095509102604) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548875) (lf 3449251) (lf 891813890684928012) (lf 548875)) (node (lf 10994736874783047434250) (lf 918839882200645672) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6375989323) (lf 116561655005256) (lf 6375989323) (lf 6375989323)) (node (lf 69826438291535) (lf 1130511268944838682) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1663115) (lf 136348770959412) (lf 118759604551712) (lf 1663115)) (node (lf 1387172460461703188) (lf 105564659515436) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1827033) (lf 8412697187890150195264) (lf 1827033) (lf 1827033)) (node (lf 1121531563521802424) (lf 1130522264866586662) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14295408773) (lf 7379472332187444281368) (lf 7453340383171314171946) (lf 14295408773)) (node (lf 106115624304824) (lf 954863182198259764) (lf 106115624304824) (lf 106115624304824)) (node (lf 6241869909) (lf 9371981929517390020684) (lf 6241869909) (lf 6241869909)) (node (lf 3195163) (lf 1130522266477199422) (lf 3195163) (lf 3195163))) (node (node (lf 53330676293649) (lf 9150539907251877609496) (lf 53330676293649) (lf 53330676293649)) (node (lf 40136939708425) (lf 105565330604086) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772442819) (lf 134702523547656) (lf 15772442819) (lf 15772442819)) (node (lf 3293511) (lf 999900281473581064) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1089541) (lf 3441023) (lf 738671705970737172) (lf 1089541)) (node (lf 26941055082509) (lf 1026932871938015272) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101173961) (lf 119860995244116) (lf 15101173961) (lf 15101173961)) (node (lf 679987) (lf 138001460477984) (lf 679987) (lf 679987))) (node (node (lf 647199) (lf 15301959780) (lf 7969759141945038684196) (lf 647199)) (node (lf 135802505339063) (lf 8412580083304722071596) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526426865689) (lf 9372062987713613070400) (lf 66526426865689) (lf 66526426865689)) (node (lf 137455329837244) (lf 1130525563669954602) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 1261056276323049492) (lf 1026904284635496472) (lf 891820483057057840) (lf 1261056276323049492)) (node (lf 14161600707) (lf 17046683700) (lf 14161600707) (lf 14161600707)) (node (lf 53332690034767) (lf 9371972926716181774420) (lf 53332690034767) (lf 53332690034767)) (node (lf 3408169) (lf 134703462858822) (lf 3408169) (lf 3408169))) (node (node (lf 15235080355) (lf 864785690750451752) (lf 15235080355) (lf 15235080355)) (node (lf 119310502109321) (lf 7527172402059630149686) (lf 119310502109321) (lf 119310502109321)) (node (lf 61029808365607) (lf 666609718516678668) (lf 61029808365607) (lf 61029808365607)) (node (lf 3539285) (lf 666609712812425228) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11074117765) (lf 126450682626055) (lf 7453376399873705295892) (lf 11074117765)) (node (lf 4228259887) (lf 1117015860944044072) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 136354475212896) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 101166076616740) (lf 1728691) (lf 1728691))) (node (node (lf 2214731789) (lf 1008916274136809483) (lf 8191327236412815376420) (lf 2214731789)) (node (lf 136351858475160) (lf 8633995055385167888428) (lf 136351858475160) (lf 136351858475160)) (node (lf 123709622493385) (lf 8634085142770878251080) (lf 123709622493385) (lf 123709622493385)) (node (lf 3260675) (lf 111058929401904) (lf 3260675) (lf 3260675))) (node (node (lf 1270064574955216906) (lf 123155503644696) (lf 972885284000301124) (lf 1270064574955216906)) (node (lf 112713432342723) (lf 954875276826345524) (lf 112713432342723) (lf 112713432342723)) (node (lf 17114587355) (lf 9372063002007264231514) (lf 17114587355) (lf 17114587355)) (node (lf 3244337) (lf 7453178234893030866952) (lf 3244337) (lf 3244337))) (node (node (lf 125905692565637) (lf 116553870114856) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410282221763) (lf 8265096208204882935862) (lf 120410282221763) (lf 120410282221763)) (node (lf 2040039) (lf 1130512367516958732) (lf 2040039) (lf 2040039)) (node (lf 3440993) (lf 828747003226963980) (lf 3440993) (lf 3440993)))) (node (node (node (lf 79791760533807327459983364) (lf 1026915279751708683) (lf 7453340374375221149722) (lf 79791760533807327459983364)) (node (lf 35737416572945) (lf 1026915279751774252) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762974708232082422267924) (lf 7822338327135587500096) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13798732086666477748278) (lf 1130496976098770982) (lf 13798732086666477748278) (lf 13798732086666477748278))) (node (node (lf 1269907) (lf 1117015862219309152) (lf 101166210727974) (lf 1269907)) (node (lf 140200686117047) (lf 8486511174787770613804) (lf 140200686117047) (lf 140200686117047)) (node (lf 104576584825608357357961290) (lf 8634031101774372962380) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3244301) (lf 138002266783818) (lf 3244301) (lf 3244301))) (node (node (lf 120958896734348) (lf 8412616101106624823320) (lf 7969903271426765963326) (lf 120958896734348)) (node (lf 8412670170696942895236) (lf 1035947767908483124) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101321433) (lf 16845283438) (lf 15101321433) (lf 15101321433)) (node (lf 3277119) (lf 7969741112153366380552) (lf 3277119) (lf 3277119))) (node (node (lf 100067236438178) (lf 1035927976698888232) (lf 100067236438178) (lf 100067236438178)) (node (lf 12249124504285601153092) (lf 9371972910223507357750) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 109412288167125515646877738) (lf 138001058529300) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3391851) (lf 828752500785184780) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 7453340366678639755276) (lf 77978150488493595035746308)) (node (lf 129204361715875) (lf 1026926274868150312) (lf 129204361715875) (lf 129204361715875)) (node (lf 7449862223) (lf 126457259802696) (lf 7449862223) (lf 7449862223)) (node (lf 13503584176538181550126) (lf 1130522264061280282) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 81000834017446539126980612) (lf 1116992772475125814) (lf 909834881834975264) (lf 81000834017446539126980612)) (node (lf 34638307680295) (lf 119858310889516) (lf 34638307680295) (lf 34638307680295)) (node (lf 1827027) (lf 8412724209487914467392) (lf 1827027) (lf 1827027)) (node (lf 1007707) (lf 134701583302698) (lf 1007707) (lf 1007707))) (node (node (lf 12282224793) (lf 8264916047727113371672) (lf 7453376411968333201450) (lf 12282224793)) (node (lf 1597507) (lf 1116992771199516724) (lf 1597507) (lf 1597507)) (node (lf 6241820749) (lf 8265123246295321624660) (lf 6241820749) (lf 6241820749)) (node (lf 3178785) (lf 1103490773510832196) (lf 3178785) (lf 3178785))) (node (node (lf 10625756967207516225552) (lf 9371927857734559154200) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1477229061188648968) (lf 119858981978166) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 55531981545509) (lf 1103489669972656136) (lf 55531981545509) (lf 55531981545509)) (node (lf 3162443) (lf 7453340364479616499720) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630585349) (lf 774702701744422923) (lf 7453232284685629177876) (lf 4630585349)) (node (lf 11068532857727317475340) (lf 1008922871206674472) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1679505) (lf 128657088397396) (lf 1679505) (lf 1679505)) (node (lf 2007267) (lf 138001997414432) (lf 2007267) (lf 2007267))) (node (node (lf 1302673) (lf 15704612970) (lf 909817289648767012) (lf 1302673)) (node (lf 12819292339) (lf 9371810775139363586092) (lf 12819292339) (lf 12819292339)) (node (lf 66526426767385) (lf 8412634141893413404744) (lf 66526426767385) (lf 66526426767385)) (node (lf 14093884496544902529086) (lf 16443179056) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14563877013) (lf 7379517368183718068248) (lf 972888576092618800) (lf 14563877013)) (node (lf 8338874188302428700867) (lf 981890277923356724) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69825364451407) (lf 8412724223781565628506) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162411) (lf 1130525565817438282) (lf 3162411) (lf 3162411))) (node (node (lf 1351717) (lf 981879282806915112) (lf 1351717) (lf 1351717)) (node (lf 1646729) (lf 8633977046484216512566) (lf 1646729) (lf 1646729)) (node (lf 13208400242012121219110) (lf 137998104789004) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359067) (lf 666609713886167052) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221798021) (lf 139646432772107) (lf 101165404782618) (lf 13221798021)) (node (lf 7449468971) (lf 1117018059967332392) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 136354743648356) (lf 14698569923) (lf 14698569923)) (node (lf 958549) (lf 1130507971080994852) (lf 958549) (lf 958549))) (node (node (lf 3288604689) (lf 981896874993221643) (lf 7969759143044550311974) (lf 3288604689)) (node (lf 1581245) (lf 8265096202707324796972) (lf 1581245) (lf 1581245)) (node (lf 136903762026649) (lf 9150611991234194735176) (lf 136903762026649) (lf 136903762026649)) (node (lf 3449251) (lf 138003205521456) (lf 3449251) (lf 3449251))) (node (node (lf 981871590588432522) (lf 136349643374616) (lf 999907981276201030) (lf 981871590588432522)) (node (lf 125908377182403) (lf 1035940071326974004) (lf 125908377182403) (lf 125908377182403)) (node (lf 17114587343) (lf 9150621011627589025888) (lf 17114587343) (lf 17114587343)) (node (lf 3391797) (lf 6125057697579801018376) (lf 3391797) (lf 3391797))) (node (node (lf 125355399856260) (lf 126450682724392) (lf 125355399856260) (lf 125355399856260)) (node (lf 129207314800843) (lf 9150539923744552026166) (lf 129207314800843) (lf 129207314800843)) (node (lf 16711983305) (lf 1103503963892465676) (lf 16711983305) (lf 16711983305)) (node (lf 3375461) (lf 7453178237092054122508) (lf 3375461) (lf 3375461)))) (node (node (node (lf 900803498022609028) (lf 1116987274916986924) (lf 101166075904032) (lf 900803498022609028)) (node (lf 11215908654132681310224) (lf 1144008871808237612) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 117112149942421) (lf 8486421113790339317824) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783975) (lf 101166210834470) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161240211) (lf 774702701744554008) (lf 7453367402570055188518) (lf 14161240211)) (node (lf 140200551833759) (lf 8634103141776224976940) (lf 140200551833759) (lf 140200551833759)) (node (lf 122610379350219) (lf 8412697194487219961932) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211535) (lf 134705074077790) (lf 3211535) (lf 3211535))) (node (node (lf 6375612447) (lf 7822338305145354944536) (lf 6375612447) (lf 6375612447)) (node (lf 56629748359235) (lf 1026943867054456884) (lf 56629748359235) (lf 56629748359235)) (node (lf 6913040483) (lf 1130484879457419272) (lf 6913040483) (lf 6913040483)) (node (lf 3408193) (lf 7453250292487068925960) (lf 3408193) (lf 3408193))) (node (node (lf 1035927981531652258) (lf 12885426216) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12249124504285601103884) (lf 9372062982216054931510) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 137454725906602) (lf 1103500665894404116) (lf 137454725906602) (lf 137454725906602)) (node (lf 3285391) (lf 7010510422517748121612) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 7969903243938975268876) (lf 1597573)) (node (lf 1053936882281627786) (lf 918844280247222312) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13893198023) (lf 116561923440716) (lf 13893198023) (lf 13893198023)) (node (lf 974947) (lf 137999715434528) (lf 974947) (lf 974947))) (node (node (lf 11610988677) (lf 13690830859) (lf 999910174259494944) (lf 11610988677)) (node (lf 1396180759832092722) (lf 128654404042796) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 2023623) (lf 9371954901322555981888) (lf 2023623) (lf 2023623)) (node (lf 1007725) (lf 1130507971483648042) (lf 1007725) (lf 1007725))) (node (node (lf 1499283) (lf 9371720692151699734552) (lf 104465953177648) (lf 1499283)) (node (lf 5033746499) (lf 13690830900) (lf 5033746499) (lf 5033746499)) (node (lf 1810651) (lf 9150566961834990714964) (lf 1810651) (lf 1810651)) (node (lf 3195173) (lf 1103503967650562116) (lf 3195173) (lf 3195173))) (node (node (lf 2885984291) (lf 9150593950447406153752) (lf 2885984291) (lf 2885984291)) (node (lf 1646791) (lf 128655075131446) (lf 1646791) (lf 1646791)) (node (lf 13134604253569890156580) (lf 1103492968507588616) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3457357) (lf 7453376393276635529224) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483200005) (lf 1008889888743620632) (lf 882806691967041556) (lf 2483200005)) (node (lf 103365704237220) (lf 1144030862041055272) (lf 103365704237220) (lf 103365704237220)) (node (lf 1843345) (lf 125358956118106) (lf 1843345) (lf 1843345)) (node (lf 2023651) (lf 16845226016) (lf 2023651) (lf 2023651))) (node (node (lf 1433739) (lf 17046790270) (lf 891813892295540772) (lf 1433739)) (node (lf 9076653869361651925158) (lf 8265042159511796252716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885013) (lf 8412670170690432434248) (lf 16711885013) (lf 16711885013)) (node (lf 140204511772862) (lf 104461859536944) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 101715094446217) (lf 8264961083723387158552) (lf 882809992917844030) (lf 101715094446217)) (node (lf 46734412161093) (lf 1116998268757737524) (lf 46734412161093) (lf 46734412161093)) (node (lf 12913288357382577569822) (lf 9371954915616207143002) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3309867) (lf 134704670818392) (lf 3309867) (lf 3309867))) (node (node (lf 55528357437477) (lf 1053936877918584872) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979639883) (lf 8043699250522946633782) (lf 58829979639883) (lf 58829979639883)) (node (lf 15504007367) (lf 1103475376589717516) (lf 15504007367) (lf 15504007367)) (node (lf 3490139) (lf 7305577262904345001996) (lf 3490139) (lf 3490139)))) (node (node (node (lf 581639) (lf 11543085067) (lf 7453232287984164061210) (lf 581639)) (node (lf 11745452199) (lf 819749693805723692) (lf 11745452199) (lf 11745452199)) (node (lf 51132995625029) (lf 136355146301546) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007253) (lf 1103492970386636836) (lf 2007253) (lf 2007253))) (node (node (lf 1204243) (lf 1053954472319729740) (lf 972868784883105830) (lf 1204243)) (node (lf 69823350956079) (lf 9150539918246993887276) (lf 69823350956079) (lf 69823350956079)) (node (lf 1794139) (lf 9371981927318366765128) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 8255291440) (lf 3178761) (lf 3178761))) (node (node (lf 14832328845) (lf 8043645190834743672856) (lf 999917876880851032) (lf 14832328845)) (node (lf 117111478853765) (lf 981901273039798324) (lf 117111478853765) (lf 117111478853765)) (node (lf 53332690051161) (lf 9371981942711529554020) (lf 53332690051161) (lf 53332690051161)) (node (lf 3522869) (lf 7305649318299359805448) (lf 3522869) (lf 3522869))) (node (node (lf 56628540153895) (lf 12214255656) (lf 56628540153895) (lf 56628540153895)) (node (lf 8634058124478226456714) (lf 9150566945342316298294) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 61030211084363) (lf 137998641659924) (lf 61030211084363) (lf 61030211084363)) (node (lf 3506533) (lf 747674506507845644) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1138699) (lf 105557411659787) (lf 909818389160312864) (lf 1138699)) (node (lf 3557187603) (lf 7822239236948668891180) (lf 3557187603) (lf 3557187603)) (node (lf 9003002018649834406084) (lf 8043735284817523802176) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577781943) (lf 1103489671985922086) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801122309) (lf 900803493189976088) (lf 7969903258232626429990) (lf 46732801122309)) (node (lf 1144019871287591070) (lf 9371981911925203976236) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 120410684874907) (lf 9371927886321861476428) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326223) (lf 16845832302) (lf 3326223) (lf 3326223))) (node (node (lf 1302683) (lf 8486421091800106762264) (lf 1302683) (lf 1302683)) (node (lf 12027736546106405347334) (lf 1144037459110920244) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 106993846205060452603936802) (lf 1103472077786349576) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3178821) (lf 891787497708060680) (lf 3178821) (lf 3178821))) (node (node (lf 26940786647049) (lf 14630469672) (lf 26940786647049) (lf 26940786647049)) (node (lf 121509793849541) (lf 119859653066816) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315742797) (lf 1130493676758532122) (lf 7315742797) (lf 7315742797)) (node (lf 3359091) (lf 7010528436916257636364) (lf 3359091) (lf 3359091)))))))
set_option maxRecDepth 524288 in
private def p40168 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a9e05986f50df21b1c36686df0f164a069408070a54b201c3c552a38e561f1c3c752a180ba017c741529f8342079294ecec9253716cc94d524381121a7434d9242a5370c7c1c05299a41609840138220a52f1a7434d8411082a4a5676891cb1d91055e0458156a527472c7965291809246d2947c09304e21bb4946c8190e994a2e0238074a513023c943c41901914a1640386f8a50702cc37e82750ea71b543a95281800e0dea93fc083010a381293ec04524f7174403c527980da48ae059922b0dbd49de13182ab03dd49d60c29270a4e71fdc38952718d4e098c34c82ff06060aac18a526d85760c0a935c6991416182450246d18d361a644df89c30c1226f22ebc69b24d9076e353869b0bae49ac04486d103b6098c11f926d83560882931c39906d93bfe182819083b71b44735926b24c63a540ed81fb1b5a3bfc91ec045027201d20edc1db2479495614a830524e147268e48270a47b3b843688e6b1d2a067493580890bae088c353869b047e098411080271bf2386c0419255247a481a92ac26124d60224931840b1ade03240c48f42a40f093402e8699016648bc37c83050d9a0bec393829503c51b460c28e3f240e1b446d6927302724952368d26b0bae08f4759926d04c63a54770824b0d32481c17d83050da149ce935804f24c601d2938c2712392078a937c8170e4549b6353869905fe494c18a526ba4ce175a934c8190e1d499e353869b24cb090c123808d04c24982931c5d70d4e1a6c05a80b901b6090c1239261834a088292fc8170f0d4976387925b90321bda2ebc5d71dfd496638b8192a483490437e52198d4e1a6490c5257832202cc9158716a4ab1a9c34c831505f5175e2eb9253830a1a64928c2ad060537e60c0920a8baf175c9228eb30d4e1a9434c80b9018609241318e951dc208941138e6b1bb6013c15682fb060a38fc3688dad00ea074409f8027241605a2368c6d1024a049c6fc923581ce048a368c1fd01ae48d40c8871d0da21d4413b524f827e01d2926c6a70d4a05a2925c7192493206438145d79dfe3b840c289ad0bae1a640e98e6b03f23a5492482ab060549264d685d704c63a5477081f903a639aa923c82b0ffd491634d9237811a48da921c3fd07bd46e604791b8a483078c91fc6d50e5548f606b8e3ea47720b43f7c81f0fdd48e639580b30daa1bf20abc69d02ad48de130821c83b748d471f41d383a600740ed523582e21a740b98e1b2467022c0ab52318342078a0abc0ef02ad48be138922d81661d2c915c8170de948a62ad92178aba065a6b7c69d0d36104c2078f3123963cea2ebc5d7240e488c6b786990d220b6c91482631d2a3b8490b89c1230a270a90bc1fd1b5a485c2ea8078a453481c34c9227830a0c0a912c13f02d1488e34c80b701720c0a910c263243f068c0f745d78d32481c17d85cb0bae007490b81f31b5a3a5477f868d058e3d047708e3f025a07f447b45d78bae1a6490382fb24423bfc34682c71e8207447708e3f0346487c03d8e9503fa36b2910c69905f639ac77f868d058e3d047708e3f243e07fc03d8daca43f23dc03d812d1b59487623d8110a437068c0f841458d4e1a6403d8079028a02dc90cc0b9062a0bfa90bc6450c6a012402585aaa42b198c8fe86b6a42700ac0e851a580964692908c0d900f1483e33486b7241b20a436e881b90361a8a905c69d2413022c0ab51858cc64612903c2ad1dfd0bf6262857285f70bf406182fa8ed3197c1ac852708fd1b6e36d8768a40b197c25f868ea40706b40d78650a3ab0b5c29591d48d1311b43d686890db31b6440951fd90521b748fe52018cc647b28ffc80b0eaf207c3ab46d7901a1b5c3bc8308a3fb202434251fb850a00b28fcc6750cb60b0c34751f7835200b28fac66b0d7147ce0c6830a8eeb1dd43b0c82b0ec147c62b387a7103e1f328f7c65f08921304294810d090147b634986b88eb31d6418591eb8dae1de28f4c82910561d528f3c5290d5d479614791bb8d4646ec3ac51e3870e0cda8f0c27b03be0a723d4c80f0f51477e34c86710d7d1c2e36c870aa3bb1e943dbc82b0f6d476e36b8765053d47664078758a3af009c0148592a3ab02740b551958c8a18dc8ca51d385ae1aba8e8c26104311f3e2b3880d101e1f3a8e7c66b05ba0a728e6c01b00520daa11dc1a5047608628d7c32d235d472e047841f065a0f8a8e4c723102e1d2a3b5c8170ed5471e34c91c585aa1aba8e1c67d0711170e20f85bf871216fc2e18650a383030401651bf8caa168c8dec6a30fb646ee40788208353069c0d48650a37310841f151b7876a01da3e0c8170f8146d61db8078a367196c338868ea3631a6434d8c60a35f023c20f83daa35b15b435751ab9b4213ac6d4519f811e0c9c8cf51a98836469e1cc83250711469606e83ab00f1468e20e855aa34303741d58076a33f0fe420c83daa33b1a8c184881d103e1dda8cdc52b23330b6435751978c8e18e48cac2d70a561aba8c9c5110d2e0ef42ff84ef0d461edc8c8c82b1035463e0d58218a31b194c343859d2317202c3ecc81f0fb1462634b85110c0e1d1e11a86a30e8e1ff441145238a461aba8c3c429087603228c2c6870d6e460e4049181905620a28bfc65309621a2a8bec6530cce1a228bdc44d089e00b28bcc6530d12188c14651778356097c0fb517583be0802342c6530d09) (q (ReplayFast.packedGroup 6 0xc4c20b815702e21a647008e0d1bf6382435981fd060e23249984067830a105c0ab8171010a019c7008e0d1bf638240fe83072661178636f935089c7031406180bd00b61a7434d83bb07c600ac18b832704423a8c73784e90d99019e20b935702e2016c04180b30df61fdc3b786f9100e1c9c3c586f710321e6438786f5102e1bac0c280c5017a1a7434d84e323960f7c1f183e5062e0c9c92185e10bca019c96c45e581063a046de80370129019e041805b0b664a7c1bd8067071e4ad46e545e180b6388c71b8e3309d316cc99f44e38106105c0b884e31e1613ac2f3935289c71a7434886990d361acc62382e918c213ac27484e30bca17847458d6b05320a5c8c853558d3a1a6c9aa53598bce310a9abc0d301aa38a29aace390bce13ac6215239a47207929a9c3c9029b004c0a653378d3a1a6c2088415266d4cc612d805b01aa4cc29a8c389071601c2400c81f100218c299cc69d0d324ce416e8c46a69f1a745ff534d80b607ec01a806ca697377c3a752f9818602f434d819b03424be29a4c25504963b029a3c25d1d654d1606a9343860e09da9a0c0c3243d4cfe1c7837aa67b16b40f8533b81460912942c4171add079e94281e6a6731a745cb53379c72472c71b53358fee1dba999c7f70e3a0642998c0b3265f1bd440b874b04ed496e00b80b324b61b22996c7c70e7d392e34d8e4b1d3249860469260a6573ab42478eae8ee305e404187708f07201c3c1532983a6075c993c1a504854c9607392e28f231dcc3c8477185c6052c3b887c70e294c8e027823d264306940e8531f8dee02ca92ec0b324ba052a98ec08d25f54c6e96a8190a4ef068c93b531980b60334049806f262f377c3774209810a0822399c7332603194c98047338e662042989d20b01d205ba984c26b061947ae029804f02dd1cc68f58730a5f71a6c9844ddd82ae3772926c7f70e79382e2e481d69bbb175c97d8e091bba35e40fe8e0b056238026eed313249a3774023931581ba01d2989c11b0bad4c460998074a61f024c986c73f0f8e1bca985c80d0ef1493607c924ca61306ac12f8220a60f0e3c70753058f8e1b4a981c68725ef1a8c405881f10391cce3fe873304014bd63ad928b8ffa1cca927c04502dd46c63fb86fa8da302dc94545d78bae4bd497b82db2362055c36880e72606048c0c3924f1c314c0e35381350621493e3598e1a8d13194c22284af0a1e1a2236cc6d90f59175e97e869b16564bec45b85d70da3055c92645d78d4e4b9c7058e09249e37fc0de81f90da2380411f82630bad493e9738e09244648840298e0103fa493c6bc53018cc61a1a92bd2571ce51ee640f87b8901b203c40652ff8dfa02ca97ec1571c194bee34d8a068f4f207c3d352f984423a7a97ac69b25ea46c297bc69b180d4bd616e8b9ea5e73c2c2088f14a5df022c34d92eea5e3060418152ef843e087401380c32415055e0bf8156905320ac41492008e071c0c40c86e0a5d74bac4d652ed9c0a179c70a52eba4ea1b4473c81f903fa39446c89291243302dc90c51aba35635e2974c24b049a39ba368c6d124ad4b9e0748df8a5cb06040b452e3830a4b92368d2dd0da24b8c0b88156a5c74ab497152e5855a048a971c139055a488c03a46d18d362a7c0ed924525ba4b8c2f3817103ba191431e815725ca05ec0b98e3d1afa126c0fe86d0a5cb077434e86450c7a1a6c6bc8e1503fa472c368c5c70da14b8e0b88e2502e6055c7024dbb841602cc92d87388e6f205c39b47238e4636ec6e052e181b201d296fc0dd076e01f26e7c4150822102c6e792811ba60e84908c04524214b760ed860b24ad4b6e0c480c88d9b1a7434d8ea923963a92363c05d04a202cc37c86cd0e4e1bd4363874b25b5481e04682610d36087411082230336481a96dc69924620a5417d830504ed4b6634e869b07be373c1f28031012948f60d085b303d1391e40387269bd307e40fe8d808e4708bc1138e468c171a640c282ad05f6488c181830504c2182c06b80d1259a48f46db460b82ae49fc35386a50c1638943918125027204d46c48de925af064494c92d58e36377e40386e28c17055c35386a50c161c8e96b81228c17049409c81350c161b1c36f8717032235f494c8dde8c170174128869b0d321bd439180b30822105496381fd253e182c3078a5aa58f1a7434d8da12396367294cc05d03fa4b1a92bc1db04a249d434c92d325aa4a640c28157055a380417d8e23060a05cc96c8123024a04e46c2805b24ad4b660ab86a70d4a4b5e0738168a5331a6c03f8083010a3804737818125314b5606b8e22a5a71a7434d8411082a3a2c8e58e82a5a3035406892431ae54b3e06283029b9f1a7434d808f23960f7c1fe8dcea59b035c06a8d7ca597196414691ff0d0d4b2639c928d04e536ee1128dbaa58f00cc03652c59d1616cc79346ed90321bb2916d22d04e54b0e34e869b1c0238542d991cb1c21464631886a323221ffa35cd20d0d714b06329920d24011b7636e882923d94afe2ce92478c62491c3eb52bd810a01740d0929f04164aee39292b990321ce2942d2850e4d4ade02e929ea56b05cc05980950dea205c37552b381a208bc13952b18d4e1a949568077255f04cc0b452ad8d4e1a94022804702d9490e20c9242a503104420a8f268dab1c8c39586c70daa1b7c3c79280a5571b34954c6f90165) (ReplayFast.packedGroup 6 0xf8c01582491cc2087c6de8f25a4864d8a6dec2230d361a742f091cb011e0f8c193928502f6020c02d80b30dea205c36f8f250d66490c041805b01661bd440b86eb0d36023c34e83df07ca026496c8dbd0b663bba792c05b1d2a3cc47708f2503fa00dc1c780709cc339840668e24a50f1784047928502f6020c02d869d0d364a1c9b8931d267e4a9c059919f08323a8c94b83e2a50f023c03380cb250d4dc634d869d0bc2023c730936d844200ac20c83e2a6d700c404b4e61a50a020c0bd82db0bca016c05986f5102e1bac34d869d0bc2023c712841900624cac04a45e189d64a140bd80831e7617849b88ea926d63c2c131936d1cc14dae27585e104923cec942817b0106016c9b553718bc209242758f3b250a05ec041805b04c23c2c9b5ced10d66035405986fb0fee1dbc9b582e4a6df037c0a54eef81661bf43e387f90c2d17862758f3b0bc23aa412b928502f6020c02d8eef26da02ca777c4eb1e761784754825700ce1a6437c88070e4e4dbc7778f0aa6df1bec3fb876f1e76095c0bd86b305ca3b449b5c3071c7117862758f3b250a05ec041936d26d617829b6c0d51da139867458ed10d8f07f436345e180b61a6c04692fb04423a2c015819b034a096c73080b303f600d437a9239102e16b42f092c49ddf0c0c14a936d1d160aac777536d80b648c40fe8ed0a6d703042758f3b250a05ec041806700b61a6c97d82211d16009c0cd81a504b6398405981fb006a1bd437c8817100e1b7c393806d03c64da6092829502454d9e6ef873aa6cb05cc71e52aba6a60322762c05b08264aac762536381aa03346e24ec580b61e2c393837b071e3a0476281a103fa0792366c4eb02f6020c02d8e251d321b347378ea3019a00c420981fd071e35be6b780b2a6c30e3c70f53319ba6090c998535f8d3a1a6c047935507bd4d76353869b011a087411080c9034a4d4a9adc22525d5490692080b2a6ab10dc064535381b6091a6b7c6f91bbe01c2033c1571ade03540338e08a6a3490c6ec52939e22372427592929c4b3abc6e084eb1b6f490c75440679ade034c0668db72486019c98e8e251c7e4d540c38e3c8dff1bfc0595347a54e3a7a9a0c69d0d363c1478891cb09d63c2a99fc6cd09d63aba99ec6b30a7d4cde23d932f826e1372995c3e507bd4bb66ee92ed1c354c1e2f383c8a54f09549a352978df2201c3c583170056016c1c7933d06f538ce35386a502d535be0338d6f1c6649d47604e339ade38cc941d2971dc10f0612a8013002a05441e0820e9c67055c033931d24fe35bc74c825502e2016c05986fb0fee1dbc0ab8d6f1c12019c0b880c5018602f47708e33030e3b6a719d31d1d32095434e86990d361acc62382e909d60a5476883e3005607ba70fc05b254d35be70f8067263a49d46ed8d6f02ae49fc0b8805b0d4e1a6434d8e3f266e02cc37c8e250626201c6058c070f16179c7194e1f9ade38fc02d815700ce35bc93a931d1bb638bc93f8171250638942f3933701661be4403878b1c66387a95ac317064e4c1c1bc4e33a66e031405e805b0d3a1a6c3048e3923960f8c71b8317064e0dec1c78e329c3f35bc0ab8067263a49fc0b8805b01661bec3fb876f05d20a5498e86a70d324d0470f823f044a2a8a941d27f1c4a05c4941873910321bdc99b80b2a5071a6c106826b140d4a0640c870f0e72392e1078011029535be0ab8067263a49fc0b880c300b61a9c6b792750626376c7258223047e090c0d1924303e217147359283060e4cba735d2811e62103479d4e4b80ce4c7495a812d265e4cac73582251c954cc61138e6aa65f061c78852b580ce4c7495a805b006a07fc03686e3100e1d3c1399343044a3a7a95ac067030e030c95a8e68a5f31bd40594e4b80ce061c7348e4b1df14a4e9218f0a9cd70c1c5474d6fa50a055c033931d24fe05c4061805b24ea376c05986fb0fee1dbc6b781ff25260c1c9418223256a39ac35982e4a56b068c0f885c903a54a4e9498e569adf02cc37a88170e964c746b79343034607bc1588ee4a5273b94725c2b12681376e9a4824f1d3d35be059922d0dea205c3a593431d3e089472b4d6ba4fe38140d09238919302cc183932e80cf061403385e58bca096c12e8e7c8bcb3a5412c8f1480cf4d5c0c380671c7e3d0c0ab8e1b010605c402d8d6f01661bdc40c870f018a02f434e869b0296053c00184eb1e760f7c1f292b509c7490c6ed4067a6ae061c34e869b00ce3a442718411082a4a4c79b44e389c63abc0d081571c32020c0b880c5017a016c34e869b01661bdc37c8819100e1ce43c5820f0bce3cdc8e583e31e5a0c5c19385b3267e3c82271c1571c32020c0b880c5018602f402d869d0d360884015819b034a0f8c7348f3703f600d42089239016616b42d986f51e5a205c2f04067a6ae06140b8805b0d4e1a7434c84170626019c2f2808301661be4403878b09c623247118e7d1d1639cc3598d6a9193030c97c88c903fa07ec72552f98d4e061418980c3017a1a7434c869b0336067497c82211c961acc7128ea91ad70c1c2758c949193105c0b8805b010602cc37c88070e4e1bd440b874b0d4e061418981e3052a4cc435988c91ad638e42759338a663030c05e869b1d3e3b0410e8dcb844609ca464c6b31ad60c1c46493389ad7020c20b869d0d32325499888c989d63b422f2c6a7030a))) (q (ReplayFast.packedGroup 6 0x16be0a486a70d4a16bc7354e1f825a064a6f3c5c70b6631026ecc0b30dee20643878231029d1dbe3c486fd90321e621efc08f07bd053605986f9100e1e2c37b88190e1e08c40a646c780b602cc37a88170dbe01c400292388d23020c0a7460b8d66311a0a6c14d06f108c69ab82308697107406442318dfa1a44118834b0d8e126c7418e371d9205cc3058eea86970d2c39146fda4ea1b1e34882310696126c782469184621a7434c80670d22156c1a5808300b61bf43919275082a3b043638e2f04a20e440b9812d01661bd437c8817100e1b7c3c5806f000e0de237ec3750d220d2c118808300b6191431e87230b8e105430b8e250f16201c37c80b302e638a471185b303fa2812363c56f1e1d185e20a83750d3a1a64033855b00b6185c18b831f0d9a4b14363837e8d9b1a7434d83e3811e0f8a30bc4150d3a1a64033855b00b60de41c083910b661bf21dfc609184d0d2e9ab83bf06950f061c8838f1e390efe047869d0d3608c421083df02921a9c35283fd02d50d2e118834b0782185c118834b07820efc24d82db0d4e1a6c7648e370626139e1838c0687830dd4735434b869609540bc82310106016c05986f710321c3c39c83c10d9a139c30b46cd87821784118461789363c9a1e0c34b04aa020c0bc805b01661be4403878b0dee206439c870f0462019c34e86990782139c348855b0d8e185c1bc46c7872215bc79a46178e1e185a348c41d0461185e041861689cf09540bc808309cd185e009814a87833cec1a58255010605e402d80b30df2201c3c586f710321ce438782310782019c02d869d0d3210742ad8379072215bc7a0434b8696052435386a50b5f490c0b5434b8462185c2d7825d02f208c4041805b01661be4403878b0d224c7475486c7263a0c7c20e806700b61a7434c855b06f20e441a546918b5e08c434886cd046205e4041876f09363a0a3b7c25d00b602cc24d876e9b97372c10f476f811a1be440387270dea205c3a586df04ba019c02d869b1d9207f43b78223043e009c0cd81a503c6397414a934d1adb0494091476f84ba09ca366c25d010605e402d80b30df2201c393878b06ea1b3474592c51da207f40f2801507011b36041805b01661be4403878b00ce1a7434c831f09c639cc36680c70ab60de41c886fd8ade3a3a366c08d0dee206436486f5102e1b7c041805b0d36088400e802703360694721803503fe005c036807101c204941c8838f1bce3a3c90e8e8089c70c7c02d80b30df2201c3c584e28d230974041817900b602cc37c88070f163aa473786910d8f126c752469180b64a6a2d7c2311e7616bc30bc49b1cd516be759808d25f60b6c2f281790106016c05986f9100e1e2c2d785e189363cc22d7c0670d3a1a6418f85af07223d042d8c41d0ade156a2d7c05b06f113a612782591ce50d2e2b78eac84631a7434d834b0462472c79684e90b6213b478893651e8616bc12b84150106016c0d085b30bc248e2276c5b1010605e427645b1819a4d42276cf4304ae1a6c34e91cb1e5a1054047805b01661bd440b86eb1db6490c20c86171bb113a61a58f430d361a7411891cb1e5a105404780831d5e4bec748825b0b6613b42748f1102f216c2276c34b09d916c604792fb1d2216c434d869d23963cb470f85e183fa3b6a2d8c69b0d3a472c796838f233e3c82118c34b046213b606a8eda84630d2c7a18f37082208c478884e91d5e179c27685afa4ea3a42276c34b0d363b6c0fe8a0689d3020c033805b0d321a6c04692fb04c23a44110830304b6066c0d282951cd207ec0f1872b0f8e1bf49b280b284630d2c7a184110106016c0bc825d01661bdc40c870f0e7208c498e8eaf09cf179c725423186963d0c208808302f2016c12e80b30dee206439c8e9104623abc2f381a1041d08c61a58e911e861044041817900b6139c2768edb03fa08c2271c5b3070108c6046825d01661be440387271ada1a4434d922d0446087c0cd81a52472078c73485b10b5e0a5c1189190869717841a584e909c61b1c066927525251b1e1a585e109d2138c3918257011e4a140bd808300b61a7434d80b30dea205c37592751d8239849494617844e1b1a271c17b01063c94047869d0d361b3406383e300560954942805b0166138c37d86fd0d661fdc3e3876f0ff20ba430b82950b5a07ca271d28504aa016c05986f5102e1bac770808f0d3a1a6c2718e61844e1064363d32b26d513a62f08f250bc20d2c7308f150e46023c34e869b018e0f8c19383170492472c942817b0106016c05986f9100e1e2c27486c71d8a16cc75144e98e46016c9a08e7d09d23c0a78ac20705b60992751d2571cf11b1e3918f051d061b1c7644e9b852a0c0a730c5e10d9b019c20c935e8697019c34c834b0d9a4c7474f8dbd84c649b2366c34b0e461784047928502f6020c34e869b0d9a36f4063824904c20f8c9a08e7d1d820c9c2d980d503fa4d847814dbd8d9a36f42f04e2584a2096c7394dbd8d3a1a6c047936c8e47076c78a46cd86963a7c3918eb31cde096c2f0808f0d3a1a6c06383e3064e1b32391d2531d350d2e2f0808f250a05ec041805b0d4e1a7434d9287018e09241ef83e307ca00ac00f8317064e36f498e933f1d463a6401b838f01aa389405980910dea090c40b86eb0efe025c1a587230b2a07526dec5e1011e1a7434d9287018e) (q (ReplayFast.packedGroup 6 0x52a3cdc20d0e7e1f1c38a814a8f33035c3cc470781aa1c1c3c5c0d500da00dc8b3808904461014052478781aa00c4113930f04191cae389820e8e47156c22885068e2749343894707a592083a37dd12503fa3e2a37cc7730f35185e02393108c1b205c386460b81020344117803b0125178600b93050e5516c638b81908a77019c6c8414d82ae0532276c0470d4e1a9492744e7838246320a6c067029a365406e92b100ce0edc6ca414d8d4e0c4c0a6931d00ce1a6434d84e71b423b4471c8617060e011406c8c0b180e3cec304927b1809139e0a686a7062638cc27392ad0d4e1a9495792e089d3068c0eb44e7a63a019c2738d8c829b0534700805d1c2a021c70684e91c1237ec0ba80d71c36104405986f5102e1d2c9a180671af203740fc92911bfd138e02591a0829b053478580831c5e05cc9798ee51d8238bc06b8e7d00ba093405986f710321ce439180671b2a03741db84ed00f23a7c00c84e289db09340338d950d4e1a940d085e7041608941138e571b92012491292e089c70374353869b076e4a4403c801d008a091c10f4231830e156a0c5c04900f10536274814d04623a2c7688e3900ba0c1c06b818b030e3cda118c14d030e138a0a6c4e902f2020c033869d0d3205346d08e8b1da23cec71c805d060e035c0c58f371c66024420e855b242e1c743fb86fb1b9e02ca0c5c0671b4238e40bc80830d4e1a9494280b30dea205c38b92ad02d6065c0c880d90ac604948db8f34829b08c40a68e33031638b40338d7d078301142d8418b89d205e4041869d0d320c1c06b818b1d2a4b4c20e855b242e1c743fb86fb0166126c950418b81ae0c1c0bc80830d3a1a6402e818b082202cc37a88170e2e1074914418b80ba035c183817901061a7434c841d0ab6485c38e87f70df602cc20685e0829b1a9c189869d1c660f042768307029a3a549698e9109d623040c544ed808a182c71e414d81b20114353831309da05e404180d700ba13a420880b30df2201c3c586a70626062c0a6841100ba4a6c79644ed9e8613ac27643c180ce1a741e042318d4e0c4c27480671b1a39cc71492831dc201740c58edb0c1a01740bc80831b8a033c05986f9100e1e2c24d929c831713a40bc80830d3a1a6427586b30462325409c8997031a062c29d80b323621f12273c0670d3636b46c48d7d0bce139a30bcea91da21a9c998460d80ce363402285b11d75179637d80b289c71a9c18984e31c6601142f284eb0b623be22f2c0450bc9182e27585e5846216c609c92e089c7019c34e8d8d078335f48d5861684631a9c324863d057e0c3c30541db81c2052a0a6c3a500f102a609d84a080cf1a6403382311b7a055c0a68e091c0207f434d869d0152472c1188ddd0c8a18f40ed85c724d502a60ab80a8815b1fdc38340a9878202a40568231029a019c02d86990d36380470481fd0b62023492282610442088c17f8303033649521e0c23126ae0f0403392708783055c1e0869b0d3a472c118814d00b6191431e8e011c2238240fe824d03b6171c20a85b31ad6214490343c18462019c34c8dbd26ae055c11882db029a382470a8e010782104439143c183fa053470a80870462481c2d84231829a4bf40a684e304624c7430683c102ea055c6fd43c18d361a748e5814d1a92053402d81571c1249fc70d80d5082a02cc37c88070f16106495a86cc84631a6c34e84e32396053402d85e5015202bc11884210d9a0c5c1938157091e383c7048e111c020f0401b81fd0f0d179634d869d09c6472c0a685e51a93055c70845e589c6055c27483bb029a016c70d8e091c024b0c20a80d503fa106436683271c1e0e3c36386d5001a0792271cd4909c617940ab814d1c3616c47048e151c22380404384111b96126c1184dcb81aa016c05986f50df21bec40b88070fee1b7c3a587270f8a07f406a808d029a1a6c24d8e190d6637640138dca9bb302340a6805b1bb24d340368dff005e00dc0d2802d064a383a6ecc14d00ce126c70c805b024a048c14a849103c614f470b8005096601c2271c4e31a934c740ab85b08f330c1c0c844e38bca055c1ba8e6b029a386c70a8e0109c605d46fd44e3810e053470480d509c518369a493468b63053497645afa4be1b7a118c17d02ae38620a6d357046205342d781db24ea4a0c96981fd0b6116be0a682310d4e1a7434c869b250616bc6218c470c1a0c4c71f8617860e2ffa2d7c14d0d3a1a6c97991cb0b5d182e99c934e89db0c1c9a7414d8462053427692751c4a16c634e89fe89db13b4041805b029a16c498e8ddb1bb116c6276808300b617946ec44ed82f205cc717414d8462019c34e869b029a3b842768ec91c6e106c2d893591d3116c6130935c89db49d47398ee10d3a191431e83751bcd0536041805b1d8205e4770825d01661bec3fb87c5029a3b247608ee102f208c424d933d1db5053676081790106016c770825d01661be4403878b0dee20643cc823100ce1a7434c8617263a3a640a6860b072213b42d88ed68c2f3b846a4841d0c2d38de34e869b252938960fe8ea29a930dd431e86450b8e1a7434c8ec11ce63b8476d86b30b6635220a6c08300b64d240a6460b9d82182c770478780e21b7c40b878706f1182e34e86990c1513b611880831e863abc2768f371a770c7c9834d399a76182469c41e783ce02ca711c2532461) (ReplayFast.packedGroup 6 0x1b4c00b46cf8d9e005a365c6cb002d1b2636480168d8b1b1400b4d9981a6016c6e54d9582f209541714d8d80b605cc06a812703fa00cc6e54d8980ba388a0edc17303b5361633992049b0302348e8423b811a08ea1edc08f07b5029604480a487bb023c1ee43e1811e0f822fbc69b0bed088604682208433023410c421b811a086a10ec08d043935f6046918e843f023410f46c38d321b0a35fc6990d7d1af634c86bc8d831a6436044818cbe1202281c69d0a05141634e85048a0f1a7428345018d3a14022d5c65d0b55121e32f84868907197c241447f8cbe11fa242c65f090917e634d85f88bf71a6c2fd45f58d3617d2347c65b0d1d142634e85089af3019c9634d77826a4c926b9c0dd2521265e0338dac9193019c6d448c180ce3692428c0671b411e1e0338d9c8e7f019c6cc473980ce363238ac0671b111c1e0338d848df7019c6c046f780ce35f237ac0671aed1b8e0338d7282cf019c6bc414f80ce3652059c14f21e644b4837910f049a020c0d0909501ae02cc80b822704161cfc3e386f3012600bc018803d007223047cb40b3a25a42548378173221e020c37d8f970e1a412c0598135228502ce073804d03fa035c0d0824d00ba3c2409180b7030e45c437b8223044a431c059812d1b9e45ba059c0d70e0e1b7c3718817100e1bd438d80b30326104c2b181668def07f40d0824d00ba082c95e873b0e7216b440388190dc61bdc059841322d646a424891671c2e45ba386c0d702e6049c94c86df102e1c340ed46fb85ca04e48a142e5808a4b820b3d16f092245aa0a7c16705ca1bec8318f811d9a43748829009010605e402d82590342033410787390e7e20643e386f70e321c540598851224a42140ed8dc5029e40ec111822b026a42dc09181871b9e44e489b852f1c3d1bee12786fb20be3d3c7eb906120b207f404082270342082c4cb8d488df7093c04181790f0e017437d8f771d4e400484180d503fa00c418388c9251e40e4111822f215a372c096911b024a373e02980e7024602f4248848b092604440d4847b03b200b42c283369b974c6c03646fb80ba05e4041824f03421bec6e5820f02461cec39c8187100e206437186f71bb203540fe80b30e56000c0368dcf1fce40840968413203e124480d4dd9849e37647a447878106093c86a8f6d0f0e3fe23cdc413016648e437a86f7102e206436f86c900e20ddc00b4727810a3fe481b822701c21e6a172c16705ca418c7c090dd220a020c0bc805b04b2068410787390e7e20643e386f70e321c54892908501a602cc0ed903b026a076c81d80e701a6020c09181872272104c0a791330a5e12440c9812d226d076e04181da85cb059c172906121aa3ddc041817900ba07f48418307119240e43938dfb826a442a3a8c58f00591c9e073804d060e093c09180b70ea204b488d8727006e48748894751860e03540c880d5049e1c743fb87512685232606a812725ad1c9e06a80890922123c88b911d082602cc91786f50446205c05286df00e20e3c202911285cb059c17288c90df63d3c82c8727205604d483446fb834202141278e0d041e1ce440c874d1bf604d48468f8b0df64d126fdc24f1bfd23261278f6d20be41fc06a8179060e1c3c81b813521d10b966fd805d03420b947a7905903fa1c9c81580e70246061c83a80b701ce0134183817501aa0214127808902c6382440c87390416088c052811111921124709841320e21014248847e9c131bdc38c80b30322104c0969071092241ca393c1fd01aa093c09392990dc6201c3a7934285cb068402e8085049e05e4107873b0e721cfc40388190f8e1b8c39386f70e9a1db438a8e0d1c12039c091818705ca03540fe80b3253e16b47078307213e104c84c84912352427484b8e17806e0e4c0384e0f849e09da172c18702f2093c7a98fa501ae0c1c05982e50a6e053a706c24f034203843954e09849e02140d0820f0e7220643a68dff9e9a40b406a81fd268537ee042824f1eda417c83f80d502f20c1c387903701ce048c0c391012502016c37b87190eda02cc17284130a6643ec0cc8491025a43fa387c1270e1e06426edc0d5253135ae16a823e82cf059c83190dd220a020c0bc82590342083c39f87c70e2a214439580e1207604cc6ed485181064dba0b3c24f10a235ac83080832106035c1838dc92002379c6ee910a82cb059c35681649bcf00bc02490ad03f208bc9474ddd82724c526edc6d1024537261e0910a9ad7093c04281a11ad637247eb9059044e082c39c88190e9a35240fc906920b604e402493149b9306841278dc9202237660688dcf844e37126e4c24f0342372c09c8dc903f2048c05b86d100ea012439580e12065372e06f872a9b93093c04281a1041e1ce440c874d1b92089c7f380d7268537261278085041e1ce440c874d1a923f9c0688dc5810a083c39f87c70de61cac00180929a93093c6a44d6b9ad636461e090689ad70684042805d049e05e410787390e7e20643e386f70e321c54395814f01be03841e0824f2086423409980d7060e065c09180b3030e14bc8ae4d4981ae0c1c138472b810a05e4395814a90a3093c86a905f010a05e483f80d7192a3fe41138851041932561e090e88e1f021438e87190fee206439e870f1c95265e94687389183459c8259143027e4682428c73f0f8e1bcc38a80930006)))) (q (q (ReplayFast.packedGroup 6 0x1a4687487271b523db487481ff01ae092c348826b0e1e3692348d0e91b4a429c87486910e0204f487f4dada4d2076a6d0c7b709dd1c06070804f02e61c0439b820b033636b41c583931b4136b601980e100de1b8492481d7020616a423490f68d2300cc07090e900b605cc04282ad25c600a407980f11b920e2c6d690ff091e1a3424891011b8a1a4487d4dad80b61c046d6840b0f2d3726019817300de1b9438e8eff059136b67458e8707160e442df90fa8e0300cc36f87010e2e36b40374dc58e021c5c081819308b6157426e4dad820612940c94da9a1d20f04393cd770e4d209e18282f88e4f092c0b98726845341fc00188271eda43a41148da59aee40da6d0c39121ee43ec2d48405064a0db26cec0db080a02926cac32506dd32560cf803504164d9c036422980b6035c0b98e891d0a092c042812701c200cc03686df0dc21b94373860d0f2e492438e875302a2040c0c984450a1e14bc27787b7103608a41394827992a43a4412c0031aee0592395c093261a082a348c4130f2d0ca6964820a85c71a8c3bd830a85670cac1948650845b19e42a486bc832f1d843aa40b38e421cea001c14d01660a54171805d032e0acc8969063220a3b2c767900904aa05e404181a1041e1cec39e92b9265a391c93993350de607a41748669210a033c348872b104e4c7c29b8003045a183c35a8095105a14443e942b3832e0b8c0a680b31b2a443c159910a8f17200c23ac7d10acd0ace8009083060e41846ce90ad01a205e4753824d1b423ddc0fe80311b1a36644129039024a04b411182b30552039c029911b022214a423a816b0352194416b878b03b136868009083060e41840688083049a379c6ee4d9d849a07e4068803b045e20926cac2e3049a065c0d0820f25721d346ca906f20b23f5c18380cf044e09d26cac2e3029a02cc14a81a1049a065c107873b1c8e078c0fe81f9265a1bcc39e93351b4236748468d95228536866ec8f969b3b36740688227027236848638049012601ec01e83b122cd36860688227104d36767f390171b2b0c1c6ca4d3b8f42200a463c445067e11aa3c5c5850b06231c016476d8dda024a0cbc2e3029a02cc14a8d3b032e44b483191051d9a3e0412a81a1041e1cec39e8e4724e6078c0fd9125216e013c84281db2076039c09a81110a520b9e0b086ae832f34ec171814d01661db4830910f1eee020c0bc9083060e363481c8dfb052a0134887830701aa07f4753824d011201740a6878b025a446c885848f223a065c0f1819b033a42b46ce9117082648bc11187fa832f0c1c394923f0e3a4cd497f82e70a66065a3c5c295221e0c1c0fe824d0f16078c0028d988f17443c18380d526661ca23b6c2e3049a34ec02e814d01660a5404281a10eda3e5c837909503fa03540b9870d1b12412c392923f25721b9c97f820b044a431c08d804d1e1202240a6878b025a45bc2479171082645ac8a18d9d81ce0acc154811108ea19440d4833100591e2e06d878a8edb068412682951b3a07f47a98f4f060e365410792b90ed936760d0824d052a362439292b9041d364634082be9a770b8c6e48d910342036417286170272410c8a180e10e5520ae951837a8ee300c404942e3a0be43cc0bc90d504aa43740a680b3052a41fc18382e30eda4ae410780110ee11e2e02d878a8e1f05cc387482784aa3712412c081251d208e02e923883cf01740f346b98d261ae236ac05f0da9170e19685c28e5709543954821849e4d0a40fc087260d20760438d3a9033105c99e481780be48f2407c6932581201e0409318900b1a4c8c247ff81024daa3fec06723551fee02981d08ff31a4c90a47f78d2647d2038c05b00e101b602d806c80df016c037407380b601ca2f8c6950be117b634a85ec8bdf1a542f745eb8d2a17aa2f4c6950bd113ce34b84f289df1a5c277459f8caa167a2d0c6550b41052e041814a83c701740f140978102025a105c08504150546041815086fb017c1be437b80be0dea049c08101250f1604383c486f3017c1bc438180be0e021bfc05f06fd07a602e81e883cb01740f243c3810e0f0a1e3c087078d025604080948133020404c42918cb20a42147c659051d0a4e32c829288df195c23744738cae11ca238c65708e111b632b846c851b1964146420f810a083a1e4c08707911a1e32986868d6b1a4c35a44f58d2e13d2278c69709e11a2e329868a88d7195c23546b78d261ada35dc6930d750836042820c8b4719542d1459b8caa166a2cec6550b391f9e40787e68ecb203c3b247db901e1f6a3e9c81f0ffd1e7640f879c8e87207c3a146cb900e1b2a3d9c8070f651c8640387208e0b201c382466f902e19ba2bfc8170afd1e5e40b92f88d8b205c362477d902e1e5a3bdc77d0ef51d7e3be875e8e931df43a447358efa1cd23e8c7d30fa11efe3e987be8f5b1f4c3d647a18fa61e823cac7d30f291fce3fe87f28fd31ff43f4479f8ffa1e7a3c9c7fd0f251f763fe87dc8da720ac36947ed90561fb23f1c82b0fc51dce3b987fa8f931dcc3e447858ee61e123e3c7c70ff1111e3fb84468f8b1fdc3e247b58fee1ed238ec7f70e391b2640c86c88f0320643c0471f90321c7a351c8270d45200e41286a28fff207435147d590461a8a3d1c8210d4519be402866e8c63200c31846d38ffe18c22bfc7d50afd111e3d18446802f) (q (ReplayFast.packedGroup 6 0x188c151507189d60f0a831c05302210f162f383c4a0bf1f444014da58082369230ac5e70c29416e04682610191415613181ee8e070e4c234806f0e06040a07ac0f524111db63b686e0a0a7015c2d481d6a0a3015c016504f8b1619fc328504d8496067c112820a9fcf107c7f3504b8302410e13082f8a07747643bc50398a56028c0b75037a3021ad2819c5770b391f8e3f187d6a05b15dc95f502b89b6408e2928572a0431484357501f8a4211fa80dc44b08fd40462688f60a013196c3574fe7865a0e227d3c7db0fe13e9605182469f470a441b9c62d0b410da61b4801f06e53e7e06d80a49f2f0144200832706d53e0613d875f05193dde3d688029edb14c428685689ec3146c22584809ea7202c7814eb38bfa3aca7a7c7a70fb2166c315846a87eb145c1a383f49e9b112425d84809e93112c2424f438d361aba2f6c60110361fb42f644838892120a7a0c35d090d3cee29686b49e6f09ec16e829e9e6b1f543f985ee9e6311242404f2d86c216aa793c5410a053c963dd8f21901a1a1a78ecf0508d93c562c185f49e2314741e985009e1f1f342b34f0b88923c26294847e89e714c42794f058f5a204c3424f038cc61a1277fc26105fd3be640586849dd706342b54ee1821e121276dc5870b0a00b276bc4a708da03e40b74ed188a2140a753c50f1d4d3b3e985830a9d9712ec2b94ec9821a1202762c14302d13b06351861d0d093aee2a786c09d67021c0428ea89d5f4bdc3424ead883a10fc0644ea98af217ba753c44509e91e3e13092f0801b01743c792a5247e4aa400681e49d4b021c20887969d47006c0e84e9f8a3a141a74cc05303ad3a5637687889d230dec2d780709d1f19740eb4e8b8b1217d2744c0d107d200f404b4e858a4a05ba741c5af00dd3a067409135072644ba740c38f072244c273ed0230b66406a739c54d08a21402737c6790d7d39ae09a81229cd30c1c0ba8d989cc316a41b68371075a146c2404e5d88a214642a085009caf048c24781469c97020c02e825902f24902721c3b500f938fe01a80708ea316443a84e3d8cf61af2197c331065e194271cc08504aa497271bc2b306d538ce20d83889c5f0444716c52902d538a6224847e9c4b11142774e23830a032270cc6790a921b0270bd3170129384e0c381229c1f04e4971801b00e9383628687a29c13095c9544dff818e11026fdc18905f1377629386ae8167067c10580b30391373e2c485fa9b9312f42248768904b0c641bc409985b20912001c00301324492395c193012a1bb438c409980060264885470d85660dba379c5170d450ec615e82b70ca10ca62c185fa82971c143774099800641a404c812502960684126870d044e000c1d883290e5600f47c584e322990266001906902960684126870d044e082c99686f30e7a1c74068808500ba000c1d881730652064c97f872b013200f42ae840b07ca45347c580dd07561102386c00320d2000c80883b10296000c6ed88511f161c3477682e68e1b1c34821472b80620334395400380062092114c0d7007208a21d7c3af00f5325606e91b48653035c114c2270e55052e82f822921a9000e001832921ba418c88281a104a642140b98d77029640ea3cdc02b03ad1cee14687570eee0c221e0c41b08810ca61e08003065243547bb873b1aee40e239dd0610e1a420a389c6df0c1a076a194c3c110a2000c6e4805d03420ca40fc81fd1b3e3d3c1d8871305cf058c173471381ae3d3c0b98f61009e367c125808510a23d34389812502523e8c971802701e603c42478493092219447d28f9f0b4e104c6ee81d48e27092c7a78f4d01c2035c7b0804f01b60214156879b0416088c052840702d20b5c16587018ba6074a194cdc90782000c1948c950652372400187131aee05cc06b81a1049602143808127025a4144247849120a6413c20988230b664152380c0d701b60684125873b009e1c0411180a5080e10140b48dcf05ae1b7c0e9926f03c60a542e982ca9bcf00ac1b64c959e9e32546bb902a992b06841258127192937761118dba86530ca482c4ddb808a03648da4dc98452417a6d2c46902051c4e0018229076235dc38949078f2e4962389c71302e6068412581391e9a052e070814a8f3705cc39e92b924e61c7498f8151032614bc7d28fa7082a126c7cf471381b6068412587130f36082c111822505ca3d347b08129009e3e8c05282ad091e14ac249816905ae1af417d479b81ae05cc02e824b010a4ae498f82e51e9a04a47d1848f1f4a105c7d340ad815a1b3a389c5f9120d0ec611481a104960ca40fc81fd0e263f9c7a99079211a089c068804904164cb43798da5027e01ec1d88093007a425a389c1fd1b910ca68468003010a092c11481a106520354389879b1aee40b23cdc05d01c200cc095909d0922123c84c909f02f61e6a389c0031bb635dc846414b82961c4c1074ddb865208a40d0824b192a40b26ecc1a903b1373e06a8ddb00da00dc826473b8342092c39d8225206632566ed86df0e6e083a39dc0d50342092c64a820b20661cec6ef8dda9b97371417d4329865203447f38dc99ea60f048464dc58cf21af26d4c185246936967f3902d0e4f00e40494329845206847a98329044a35cc83c470f864a0e6c1b7470183420ca612583288d2346f42d04229800641fc1148da91eda43a434881271b49) (ReplayFast.packedGroup 6 0x15dc343880b0fb2200434f859aa59316cc96453ad8a5605ba9d5c22301254ea6377872103914e9e2948484a74b143c222846aa747202c9c9c50f088a4e4a8fed1fd0d694e8601c872aa5b3067496c539f81f23d329ced23f03c94e6e15782a50ca14e660e885aaa72f14ac20453958102021c7fc53938f4e11aa9c8c3f9233e3d841b5538f8a524de29c6c6a902dd4e2e20386aea71307ec85a53878ae21aba364c08503421b229c2c039019e02529c1c5291e614e063828710829700e4067814aa6ff192c242537d89ba4dee2939379889212129bbc52b0909025e1178096a6eb2044345537385b24d029b8c19d03c51b6636c868aa6df1d7c149536da6da3e241c9914aa6db0e441c68f86a3ff1a1c8ff828ea6d7068441153678c0a07141499365a43a168a95bc253256d4d8e4149300a6c30e347bf52d983f24b629afc449203d4d7687b9214a6b74d6c38a53598a1e46d29abc5271c514d46311828ea69f202c3ab9214a69b1a143698808a69315e42fe859ca68f15dc2cd53458eae0a4a9a1c03124f14d0632e86aea67f4a8c345533d8cc61ad299cc3d30be94cd60a1847b09b94cce18f83c2a663202c995c75705194c960e286050b45052e04a814b02054c6e00a80051d214c6616e9146a463181491853158dbe497c1bc4e959d2a0252988c0fd08e5436e289846a8e7709ec39d50a5a14a07fc86d530f83f207ec7c1530ba43a0a3281bd34b04e51f2e81b87caa60f0b743fb930586124bf63bd8834a0730b6481c52fb8eae0a3a97cc51f0d5d4bce0fe81fb21614bc641192ed802a0e02970c1fd22454b6612688228dab1b540f252d78a3e05ba969c319071a0de2964c25b03c93c267848110a58f011406c8076875f012c1d752c5a3820e22961c40125830c9c1ed52bf8cf61afa95ec25101a24aa227dc4fb24114ad62a79208a563480c0f751db88a60cd4328472d8a3a0f2c739426d80be16cc04385e7034209b40f291db0e5909b6136820b0e82476e3b9861284db09b48ed8612a55f0634767868aa55b03a490452a7897644b2951c80b0fb2166a950c6770d794a7e30383eea53b112494dc6810ca14a3e301928ea533011c03d4fa386863e8c237862b0c5e168490e828e9f471eac3d787dd0ebe3e8a94bc62d05214a561a192938af2166a8d5c6210c4646aa948c67b05de1b02947c3410b354a363118686a50f18ac23185a0a50b0f4c20452838aee180c2cd83ef25031e843ef527f8b06084c2fb52718faa1e7c1fb526d8d021282935c50d0a6213ba92ec2d90146090a92cc605037e09ac11c525789a63d826e7c08f011a373a92ad1531f220e3c8ac524f9eca43941c790e6a41f1f8439a8200a3eb434c87485e721dd22568ec828c909b213445d8653112a21848fa8f1d11564814907880b0fa6493634a9167116d483e289850d114a21768c288a8909b218444a885d0032008c90785cf1166174c45781d5109a06fc0ef90a2a48319b42be9190a47b19dc35f5239845e3ff2918c1bf0b4548be047808b0a3e1412907c0bf004607ba82fd05f0ad1481e26291169c5f18c4716c7ad08d521b629482d710d92236303888c90e302240458e2c90bb38bc45d9207242e2172436c65f0d5d21a6047808d10e1219e3af88150d09217642e866705ae3c74907886d10ce144c253868510161e9c044808b02d6059428f80f9236a21a2438c6030bfe21c41948874848b022400c808d0046075c1225229899e11fa912c59d243b1f743ad521785aa237290ac27b051d481e71788bb112a0b5c78e88ab240a483c40592071149483e044808b0a5205b408682ce9e3b0b5c78e52078f4e0b5c8fa86530a26129c3e9808901161a5c31388a908da147c07c816ca40b199c34351f5811e02343008605116e0ca44574f4d8a423d328edc7c725fd47462bc859c911b023c04686010c0a2232717c2c705ae38ba8dbc4a9236b11142365185811e022c28d9184a36314543d151ab88da4686147918f8ebe1eba717c089004200640458e2f02c946162258506a2e302240468244a2df00c4036516b8faa1f742cd51338032008c0eb48dfa2661a1a46ec089011a090a446c8df06522372284c08f011611442a7850890b7216c300888ca2cf023c04685f8a26f199c89b514da3b620ba89cd133053d43de3af90f6a26f0a7c34291338db62052896c5490ae5447629884f0a227023c04584510a0d3c76044808b0a4a05aa45fc13502c9226e01080bd0246444c88d81351136445c45d489b804202f4091911b01f247bc45288950112022c333889b02d6142c28f8525115222ac22284a71e39226e01080bd0246446c43e88950cce09ec07c91ef114a02fc16b828f05f2226c3aa875f0ec2205414f917d05ba129c45f511b8112022c0b251178ce61a3a889c089011604dc0b2510f85aa0c52885cf7708d544063298685101643fe3ec87d30c4a167287dc673099a1a3a87bc8150d0d22fe4558e19117d43ce12f81ab03e1437602880a4944328e451483411441435634986010c12483a863c1b10366194285bc2d91f3d42b6206831f07021dbc1e450a788220c7c2d98380a13f16cc1bf509d810e103c3cb50998cd21ada84bc1a5043142160248076905320a44045083a3161a1a83fc5790b4141e63299075a5ee45f2839c31f081a0e44741837885470b24347429b8536))) (q (ReplayFast.packedGroup 6 0x33caa0cc5ff0bfa33aa10dd4190435542620c83deaa0f2b542868ad6a9c717f4a7154c98cb25322a82c6590fa5540e0e294c28daf1b5c343523b8c0248eaa80c5ff247553fe3e78f02a9fb0b7439d54fb8672420e2fe9083252548eea4e923b29b953e630287d2a9ef0d0c9428e2d9c5a1f7aa7ac1df206953ce0e281c1135d53c68de9292a9df143c28b8b50a9db07148df446d81fa11b2a0cc587283153ae3018347221553a6252834308d5539e287851719fd53963ed8778a9c715e40e0859ca9c3015c1b74f219e425272a6fc6652909537630486690d69536e222910aa69b09ec9a654d9868e3d3aa6bc1bf231953560db918ca9a7143c2898b6a99eb143c28b851319e9534628785131a7d533e07e91aaa99b028c76b54cb894e2f82a64c1c52901531e3008aaea98b4c2c81954c3837a28e28d0d1a108e5523ea4787dea98307044e154bf8a2e1f52a5ec5770cca4632a5dc27b0cda1b4a537c5fd0c0229baa5cc1c1136952de90e8292a96b1a4c3319484a9671dec98454b188a249b2885c657221552be0e29331a66245f2a56c1bd052552ae5bf860916f152a6a4b9488a94f199434353038ca64c0aa52c4a72909528e0e294a184f60a329b7d36f0d45527e0e28292a93717f4a4d54978056007ca4b549d8afa18242f44f818c0217fc5334d098f461f6c9da4af79f021a8a567caf70c0a180c5674af795ee181c684549b8c0217fc566549981f246aaa4bc335064e4e62a4ac5ab0baa0daaa49c4a723554ff62ff85fd18e946ae8d593fca92317fc2fe8d00a91f1eb42394f539e9e3d4aa46d1c107b9522e0e09032a91310641ee54878c064eca9fdd3fb08e1521632c8eae9eef3ddc2395483865a107c1ee49d993ae27744ec8609213150fe222943ea9031a542bc85fd28ff46f42ce533184f64cc2a3ec08101063f747ea85cb0106020445890f30b663f2aa3dc67d0ca151e629383f9083211fc226844b07c53b8634c8ee0a8ef50c43425475811e45ec23f8481064e51ce084802ca8e351bc66684b7133151be25884b512dd51b621383e29dc319e432843638a4e0d8c770546b85aa4022a34c6530caa2e02a33c2dd209151960628122a8c7009c0148221018e0f8aa24c0c3018a5122a30c26103020bfaa2fc029003e0442a2ec0f9051d0a4613d8290886710cc064545b81fa0a3aa2cc0fd0d113aa62fe8ea89daf129c76b868aa8af19ac16e86b6a8ab19748cd4ed78a56202c3d38ed6a8a719f425054518cfa171aa1fc6950afa1994400943e999712ac665544f8ce61282a26c7ad0fbd512e33b85c6a893088401583e2a827504c4175447894e12ac66753fd8d0a202c3ab87a727f95116317846ca8870ce42d55441a6621a2aa07c693281d50fe40586869e43198c79087f0a87b202c34553518fa61e8c40591d926a21a1aa1dd1db07c550e63468f50a86f19cc26484a0a86b476414954338eaa0a32a18d345101550be222926a9e4b111493586631e4950b622a8650a85719c435e54298942509e08a84dca3bb111475391dd08d550967a7880aa84714c49b1542180ae075aa0fc4a30941507600f81d6a83718cc357482990521a122f8c57d0c1217c2a0cc1a50b55505e782846aa82b1d7c147534fa69e45f2824cecf22f9411e81e90490d66411aa09c80d26015046329865716cd503e3e9940d90164c0279ac6951e69502e25284a719ad502625284a719c1501e3398650a80b11cc8c78292a7f319549fc54038356097c11054018ce21b029ffcc4b0c1231429fcc6950bfa4fe29fec46d27f718bc14753f98af23cd29fbc69327eb198c75752f7a5ee1a2a9f9c6630cce2c629f8c2cb1de14f9e25284a716954ef6349869517154af633e90c684db092c13652af896a4aba730c0571cc1395e0c38e569c7305e471c52b5819e4e8294ec18325694a5604092bca5070d049414e1f81a6387a114c24b0451025e01d80968d93017436451b78a1e46da942c5fd252949f628e9284a453197c94e509f882a427a279c50d09e541fe12a82089043035c410481f8822207a40ec40d103920660be8818902f095c40b48078062201a402c65310090a9e2909228835b06b41534e1b83064ef270ac5fd20fd36f60c28dbc9c230b743fb4e0581b249f23ffc0cd0ffd3806041869b0d3a021c70a91cb1c220214702931d1c02386c322863d27cd4fbe2d988b081ef060c07b48698c0e21a29f6c2c721f535f612f8d7ca7d716cc36a53e9897a38a29f3c5b30b8e22c29f2c6930fa94f8e0e28236a7c303e414945ed8d2a17b29eec4cf27b94f7e0df8846a7bb112c80f53db85de4afa9ecc1bf0c0a40ca9ebc7d90e5d4f56013801b03ad0a9e15381f2a7a7068c0f953d181aa1b5298dc127006639a26a4c2251a911b5698d86d4a79f19e4228854f09414f362a78ed0943f1484240476d868e0d0c50f44fb80621db207bc0f709f54f2e09d83b5258d4f260ce825903c5269e4d3806b14b94f1e28c93c58896140a9e1c58d005947f633191fc8edb03343b6806ca78303dc27f9208a713060415693bb01de1e3c09e920908a24ad433c84a0a14b42940fe9388a77f0bfc71e82f8a77b108427e855aa77703bc97153b98b1e0f442fa51998a4a46629dbc01f064e3c22735c0e7055239aa392c71f0e494ed6301859aa76719942bb92a30d0d4ec6301918ca75f) (q (ReplayFast.packedGroup 6 0x59261a194f0ac7b0a2c2384e139c261282abfcb3116e315e49474b59aafe2dc4b1e8b58ac8f2d742888b74ac8b081c1dd85eeac8702e405b8300ac8315e42f44bbf8a1e145c5df563f8a1e145c67d563d8a223abab1dccef0a223472b1cc2dd061158de19c93b2ac5f0d1cb17562581f25892b1ac4c7225952e60e294b885fb152417e56338a4a4022868d13d204e08bc86842fd8a4a0bf2b00d601047158c6b18850f0a2233c2b18cd1f0a2e33f2b17c343197558b61a09230ac5714a424056298a6215a2b13c0f909015896048816ea3c70d4c8f1554baa9616729e1c67d0ca2162e2c593c2ac431814b1056198caa5862a6bc5790bfa535a414c6631051588e9ba859caa9f198c30281c52a9d588632a81c50f46582e3ed91d905260a3407c862d2c161212b0ac5fd2c29587e2518f30ac3b12f4798561b8e861dda580c6050bfa2c02b0cc1c51d81585e3be86eaa6eb1f749ba51d1a3a21a2a9a6c6672699585634291d1a31647426d0cda10fad584e07c960ca9a353446944a2d945a1444520561181424eb2a2dc27b28b553060e294c0aa530704a94560f8a26143469055e980d657a4918560d897e3cc2a60d4c114ed46260de826b2311545e294953906724c92a22c4bf2a72545c79851e5895203f43d191e50f5251129b7c51301fa4dbab05c3390b411f2e3e58568ac13144ca8356079c2247a68f494a0ac0b043426b84808bd715e42f54745838a1d1411b5603858a1a3aa78c69529e158063a487e0abff18bc44a55fd8a2614345af48f9837e23e2afdc4a506864e92afcc1c526174c2c8e855f7a3e640ec14755f583be16daaf9c13502d110ce00e8027022110962128432abe3489414655ef867254e2af6c3bd07dd57ae1a18b40abd31f7c3ca8396959f526c56754818caa5202af3c16902d657960268110abc715f471755e181fa4682aefc4b3198557760628440abb714b4a1555d9831a2452aebc2db23bd57562298ee0aba7194c9fb54b3831a52cc35155d188420f7aae7c4530ca15596ab28f20a0bf063482f55cd867e12948f8d1f12749572e28f9008ab930ce49d255c7867e442a909c05724260daaae2c26b260d570e2959008ab8314542898b4eab7f1f4c41686b4ab7b1a4c34a8d68ab7710841ee55b98d2a1f4aadbc515281d56d62968566ab6705240b451b781fa46daad8c27b23c956beab593f6ab5b12bca67511d8f724472ad5c52d0d8156a613d829eab4f2bc4a074d17831a0c3267accf51a2d569622283bd2b47129419f846b07de1e7c3d54f058cce3c12abed57d0c0e17fc544557d978e180453e4f059e0a4e927c0c33f27491f3e3e7868495bb3e0430385ff15b93e066778601158d29ce7c0957d14e5568600e802b06d5345e68b85150a1a339a68bcce90a22345a9c9d3932ad5567e310910aaab71a54aad4ec19d821d7c14686290c463abaab5d56b0bfe1804564511d888a4472578caf10bfe18045654af19a06181c578559d8a622aaaacdc62905194a36946828cab2b56544b954178c5e188ca0b55998cce19945e95597a3961282acac4a9095a3342ac9cbe7094a2ee2ac8c27b0cce0a72ac6d58d19012e1e3328b86ab1f09ac1844d3d9a7a111469353e7a7ce2d2c5be84a516cd4f9eac793e709622d0aac7cb4709562d82ac6c4b118cd52ae5e784ab1765263e2878c8c92e7267c4b984a5131d2dee5bd8b7f16fa52ac8fe558b8c0252128eec50f23b9562633186670cca2fca9ccc02b003e16149cc5587896224925c5cb8b0a622dc2ac2c4b7168d560e1ef9581884250aaabfc6970d2a2dc2abec60716b155ee28a850d16a1479632c91e4a8cb51941ef557985b61b02abbc01d0149352e34b86951a953b0640a8ec0a8db51b4204524b8206492c0c9557586c255ce19383dcaae334ec94f4b03960617fc3008ad296072c0c3038d12aadf12d425891ef12e9344668885ff0c022b42688cb010c0e344226ac529021a1354243556d821a05baab5cae90c0e33eaa2ec4430c5e5172982d3050d6d55a60de828caacf14a4a9cc4492a715596980940f10124604ab1c4e129b95586a2b82dd26095176a2e8484aabf06a40e85435829213d23a2d4350e8955760e089beaab71a4c34b8d4caab306f4a5055578cce5212a6dc69729b555569d98afcaaa70c9c1f0544f8892513aaa8c6652a49553e980954da31a202c316932aaa97188c98555498c06200aaa3c6930cc6180c9815545a8621a2aaa1c4a32a8303e4798553fa43a40caa9ec5150a1a33daa9dc1c5038226e2a27c4bf289d54e625f847eaa6f54dc288850d1a0954de69e851519f954d65ef8c9305ba353aa99c67f0b1a1942a98c1c5038227025b5cb530a222daaa97c06b0261549e32586412a4d54b632992f699ff54b4286851519fd54b668385111a7d54aea958c730a223232a95c50d0a2a31c269bcd010a2234daa94c1c5136d549e0f685c6aa4b194c7575523894638a2a90d18b0d09547e0df89ccaa3b01541b6551b95ea06f452855198cc619946875517867203e470a54b7837a292270ad4b71c29531e2fe94c6a5fb4894149456589aa12022afc2dd2a2e15942af830b25fa1fdaa8bc2dd22fa519c404856123021fdaa8acd550a2a3432a89c51b0896544602b80530909543e16e936295ef196457b550d85ba4672676cd1b0a2233b2a85cd210a22) (ReplayFast.packedGroup 6 0x2dba6abd04520d63e3489390eb211e430c6c64cbb99765a2c93893a29a7b2ff45fc8c0117fe301cad28bfa9977556c65d93a31ab62dcc6ab8d271a7a196433495e2a74751045924cbba4e22dcc1468cbb0eb61e4c1ca5271a3fa51042988b2296eb30b45ba93a324e12ee65d88bb3094e2ee2b5ecc8924d944e633191391e055a9e0b18146ac1f28542988a129977330c6708cbb2d7a3322757c67f2d7619426a6cb8d280a34d230dd68529a2583c30d86211a9a34d42228d4e9a9b556c3458eaf101618043d38d33274a353283ac65304462c0c6308ba318a21a54b539074ad6f5adc4ef5129a2525b86b418c08a2535a4cb32852d0d665a7c8945665ad5a5ac2979d1072176089488f5129acca44a2725ce4b1eb64bcc85151899a2a32bc5c68a5d1a9e19648c456df889659c2100cbfd164227f40de826b04015b760de8200adb75a4cb4a5409894a502486a8cdcad2b30e4b4a8c4ead275a4c61896d98962303ab6bd10b2da7180462f50db8d16202c3d391fd21b630c49d28c3ca1b714c486d8c2eac1f556ca68960f1ad25b4c69a560f8ca61a2cb6b880aa9a3583ca6856d78f4e11ac3e986011a655b5605c80b705fd5b4e300910aada3449c86082252219598e14687552a374604b549662a77b2cb40de8a0896f7088c58186530d16202c40987d1091a546cb538566891b4ef45bd96a70fa51226244848d03515b3e016942d8d0250b2a1fc653287d5b3655f84a715755b2e0ae86aead935b048fe56c7ab123abab5dc2852d7508461088d9ca3f7047c8fd92289b3b01446ce56c585521942b61cac315e6129456f56c1953a182454f56bf8926122c328569f88a259c2725d69f1c9508462d48210ad7b17fca6d56bb850e00b2b5cc41d08815ade16e89f6a2b71074b5b426da0d644348ad912722aa43ac8af916102f609b2b5ac15916fa051a669ccc519a6338c6728cbd169a195c28985ff1d81598e35a866918b55966b318b7ea2f330b4b5392712cb245e43e7927f8c4211aa938cd692b7a49c469a421181460b6432e927f04223e5c193852907c2483634e86ae84230b64908865d241a0844b2f96a185a614ea8b1c6630d0a202440991810fa2384449a8b93173245760c685150ad5084616c823f2d6a0d5c2948051011219748ae82112d2e00b423d96a0a2bb0b64294809b01461abc220814d018a10749df4a1da2ba458c2088a1c9817430c60556b5a4fe014405182d90cba0dac015823f2d6a0884b2f826102995ad602880a306d600ac04d82d92d695ade9368122abbf14b4b385595a1d643040fd8f8c92e756544b995df1a4d5ad611f8dff0441483616c920d047d326e64d86091931483693f8051014648340638221005647bc1b5520da3de4832b59d30123fa204c3e883bf2d3a4ffa906d27f00a2028c04d82d90cba0dac015822104c20534b2f844098f71a4cb588cab167e32746538c7b0cb2537428a85ff24195ac68fe96af980e182460256ada6024d8c40482dd23022e7ca6e8b9ca7ff4ffc62656ab8a26145460f43bf877e30a2b54cc5f0c12316a938c5ff0cae49c2b53c5130a2a33cab52c68b18c55a8e34588130fa230b4b4ec5150acd56962ff95a4a4ff014416c85831e2a17dc93f8f97064e0854b4e91c1021214a4b50c0ef02d15a7e0ff81f91ec95a767cb809b05b2014404492c30a520324a3a815308f605a2b4dca0911f612d450056998d0211541438650ad1f5a3c35a56978a5245ec016810909015a562528c1aad2712ac2538c12a63333d498c8c9ca2f31ebc3d6875f102645e45bf917f16995a461698b7d82360b2a5bad5932d0d045e169811705952dce5be8b730a622dd2b47d45717325a362988b968d771aec84c8d470a62355ab45cc3918560cfc60d568996422c7c19f8b1cad0f339419f8d34acaf04f426e5593985a5104b2c833f16994e8e345965727465962ac6c11909b934a640588130f4e1f4469f93a50ace34a269fc5671a7d322608d84dc97af564c5eb4c6dab1a31b464484a519395636ac684ab094e31a2b42d68519ca34d42528d5cad0b30ec25584a719a559dea2b8ba0accb59dc78154f5988e4e9461d5319acfe5992894cbfd1e06202c3d393a517fd430e8a29127060e423a725d0d925e63dea5d5c2890565287698c8e4a92cb0b2c6538bab167e2874644896501fa53d2836c0550221392e7c7914721da41b489490c301aa4bcc0ce8e4aad070b745d05681987231146158c4f2b9a306ab3fcc930a623272b3ecbff0a222feab3dcbdf17922f5c5dc95cd17cd59e63b2882eacef594c40587a7172a4e945cb567581d603b43285673a4120592b38c51f0a0159be2298336acdb0b1415f566b84f62e62b34d4a1174547a68f49456accf077c8e7566598f6324c64495cd18d9598ea208d5c96eb598c5ba933d16962d9c5ad95cd16e52dd65a68b7516ba57345b4566396fa47f45bf4f258d0e202c3ab94a117322e5c5d18f25172959866008bff17fa3c94605565f8a4a1abab2ec09b02d5596e22c8502970f1a1c9808b86a8274bd4146533da8264cf2665cccb1a415966a208b68acaf51045ba56558e6e1c5ab29c2dd0ff1594634d85252389593e16c950b8136090aa73d4e72a154bf60e292fcac9b47bc48f564bac9612ac257890eac972aec25b891292e3592c25584af12e1592e66084b71319))))) (q (q (q (ReplayFast.packedGroup 6 0x177e7f395bb094102860509693171513862e487872306000c08b84512d0a31b428f869d2422197402781d103521a0416586af08a2128c28f815d02c2140c0a3852d2141045e00187870cba138408b85de8d7712742814117809e074408b84510d7527669809545101220548c0877b2b1e27624b2c2d31a7d1aee28f869d2d96140a2efc4510bbd138610885c90f0e460c001851f22e6022432e85ab0c96161c35d84e1014200b40aa85030a5a259408f96ad1975259629680e7023e04540f996b112c9138632584e1291259c2270c51f0d3a56ec270481788460e2235dc63f0c96022435d80a1005a05541fe8e9e8d772a8c2ef8fe707ba108463184a1191241d22efc51f0d3a1386b658506822f1a7427c80b3893a06a2001c817013a14ac059804f230645cc3c385c90cba07442c38aad000631b413683bb084e045c16d82bd156a324c59f8c9d1956329c286865921a90af6b578804822f068c991921101120534357826502ba0584064958d022e355a136d6611709000e556809d0a5638cc1fe842716e60bec001811b12e5000e02781d10346069c01393232422061490482db036e2dd4353800309c20bec50e82bd055a1944245915f081e09b2270d6a90d75000e329930126c6201440a877b0616138400185df27ee15849ff45df8c025b02270d301102a1dec185880526c6194c2ef93f709c2158469c45dfa60220543bd88050bbe5b04ac78a0696eb1abcaf3853b027a23025b9c04f03a2068c9919211011209940a680c90d5e0584ac68117028e430c4b9d69312e52ade3358f36955b013c0e881a326460274aad80892d0a534455b917905b6109c13280c92b1a045c86148178166013c3c38f9e823b5a148e040b3a30602cc08e8cf51a7908c6b0781bd2b3a2ab2059c0b3023b08442d580a10b0e45cc2e480891c66109c118863f0c962e22059ccf50b2a08442e4878722e6460c2d58587023a205c31f86450c961974357815d016528760c4855b018e0bfa40bc63f0c96142c295815f01670f8410f921101b63e7c22096b91c6600bc06380c505fe07c4a0f8817016628745ba8c89059502ce35996912286441c72592f32176179c12b80b2902f556c40b8d1116e6196440d91812d7a59da40bd6bd102d047610885ab0b0e460c8b987870b9218fc32580892d0a4704050802d1c66109c08e855b28514706a68955b160654b463151838422160c2d593230bed1aee8bc88050d7620b441a87570f721dec8c1828d0c5e31149358c4ea30729d4ac789daa2f35a14b5288150ef60c24505826b154545ce3c3821127313c86b32852d2ce20eecb57930110161fbc5478c05180e32b62be86010bd132a616e957d173e3c845ce4ab7995a2adc6578ca90c025542850d6ad12e52e1655a967f195648ec6534b75a14245cc183913a902f198c98091832d1d1e1e10885c92422197411182d901462e145ba965f0d36191434e85ab07c208f4428814d0e2a1ce44cb82fb24ea092c71985e7052a1c1c3c381a1102e4aec1054d5b85b208fa5bacb750b06161c5c2809f014602246ad8c0b0059356e5ba85a7170a2dd42c185870c7e192c16c85c9047e027c04482210186031c016855b071250a2605c51f18152dd610885ab047a17dc0e681b7170a027c05185c90cba2dd463696851ab62e2c8bc869d08a219448e086810a5a5ab28bccd5b17164f9c636921101120f8497c9178971702245c552f98a760534938c2ad059545e6980880b0eae528414696cf2cd65a34b564d5ba7ce022413c828d0ebe20549808b8b92e604540164b75842216ac11e85f7039a2e1416c85c90cba2e2c6948e3316e934fe8a2915f0d664582694c69d25f1302e22c8155238256ec2834b75813e028c16c8cf5036e02245ba8d3d1816334e22a802c98170224605802d023e32ee17d82cb2d06509c8a24c0b98160224b59852d0d5e18f45c44c0b81121a94328868105f60b2c861942700592dd667a80890122334c5ba8c2d1ab600b4317868b08aa302c65d852d285218f43574cbb90261f4440587b919ea34a469f833f09de0ef46994c0b88aa1a94328942d05f60b2c2498c0a971708442d5823d0bee07340db8b85013e028c2e4809104f232ec1ba94830712108cb4f8b8a997745e465d51c18a3e59c428183dd02aa47028bcc51f0c9202248bc854d0aa20f743918155005945e6321864f2d3e50a4a464cbb812209e467a8b751a7a022465d96bb05f60b2cb41968b227d32ee321864f2d6614b45c4d42900592e1616c8211242219742c28b852cbe14ec323852505a604f42b9924309360cda0cbd4a1032e3cda5c2c09b01460f0432e82110b0a16ac11e85f7170a2e2416c920d197541ae17d93d304ca03242a88d8d82a6140a6adccf519a6353c6168d351aba56946b44cbb88a6028ca8483369713028c3528d5b2cde127c1974b858b0a08442d5823d0bee06dc014802b01460b642e4865d0c9e192413c82892cbe32ec7f38d5b1b1a2e14251926d09fa046caf34b859fce028c04896bd077614b483591792cc62e245c2950116b545e6b2c8c2d2d0e45e2835d4412d662dfcac991789b1b3f9c1ef84212d79356e28f950899770b64324965f04f2193c0518091066e0dd465d849b2ce132ee5c5968527ce0a343af881526025a525c5ccf516ea32ecb5494412d664ffc5c585310c12) (q (ReplayFast.packedGroup 6 0x5aec883511d82aa596a883c451253543c6357931302d543563918504a017525c1ee411d99ea04726aed3210bed351e4fe94ad1641347e32996851aba569a08ec5c902392ee62fb844101720862463c0b72bb90476463811c8f0f14a455685250a56147c28585c90d9204744639695281e1e1c57848c7955a2ee467e96b30d66231a67ecd1118725a2ca6d8c4497bf447c805822f2175291e6648d47148e347c67e8bdf067e077c8784d4f84d608123fdc11b05a50656001865d05ae0654292965f02d605bc9738312832b0b5c001865d032a14a43578d4f0a521fea850d49707c534e692292eb044e1c523fdc65d05ae1abc32290470ff616aa0cac2d70006197469c81950d5e1fec6a7d26706252e260d2821e8ff70b5c0b5816f17121fea463cd4f2b4d1b2678a8cd1055f106478a41958a56147c3528d3905ae000c32e8195039a443c121831304c208842c186c9059e0abc15286511e2a106455a46c985ae090c1898261118d06560ca8973032a5a1469c80030a3e3a8c556852b0a160b5c18982db193a0594085932119a617243644dff82fe34fe07781229a6b02e46ff4c9d830248220cac52b0a3e142c69c82d700062ab475190a120c6042c9908cd30b92065418882db1a690656556852b0a3e142c1608d3f193a065269fcaad0a56142c69f50a19a723a8c28f80032127059483ac17f24113a8e0138ea29a730b5c001865d1a721abc32285ab208f05ac0b7808b171203a49738055029a3cde193802c9e4f0c9c6b4c41907b5353e8fe85312ad6503a69ecc430c1231025c5c3270b551b263648d5d2d862e2ca048d1e9a6b34d45dccaad17722ab46b48d3c9a73000c6a7968505ae091c28f852b1a722ab42858f150d922ab469e8d5d894e2b74a074d4f8006353c16b82470a3e14ac69c8aad0a163c5469ad55b16064bdc0cacd35032a35726b4d3630a6256ba6abc01d005652526a7c00305ae091c28f852b1a722ab42858f151a7f2ee4285851f0a5634f45568d3f27ee052456e8a73293205925dccbb9189d34fe5568d3d26024fdc4058add223a55aa69ecb8b188934e6a8494970b06334ca4a83db003a3456063821899bb07ec6cc4cd38b0617da668d49707b5332e4a78ca7894e252a129d6871a29082e6938d05067e33420cacd6919ca3454ad28d4e8007000c16b92110cba065429486af0d36191434e820b0b563cb40289509029a094c37d82d70e72084411f826124a5094e88792190149082e001865d05ae065429486af242214ec10582530c8e14a40ac85a90909082e32e82d70a521abc921814c832b000c16b8195041614942958ca7062932ee11f8313195709841104ca78626036c22080c7018a494264ecb032ab65b1a649d6c1152e14c499e4bb995e24fda5c5c5312d011e1e25396d88d932bc4a078c4e84170b5c908865d0d5e191429d86fb0b563e5c0a687390416094e6bb816884231a6c91b935a84173e5c0a6869b1bf22e248e680a3043e4d6a0cac00305ae484432e932304221494b2f85a90dee14ec38a85c90d9205640b3817317161bdc2ae804f060a0494160819527a61c6438380a124864ae412981a1132e088c42885e7041508462d4800305ae484432e821102c60564357853b0f0e2e2e07390628f0f0b5caf9421180060b5c908865d04221b24352852b0f0e026c88783130b4e2e2c9cd82ce971737fc463d10f0582489a37ac7a71876311c60e88c718591b26991804f05ae0c1432e86af0d361a7439f853b0e2a1bd40208b8b03a2088c05195090e720534428824b24ee0c6c3838169259a37e413a80df0d921d325c5c2d702d22e2601580270d3a48246fc80c516eb1b340a6421180060b5c8cb8787221e0c4c10882ad059d2ad619983da8f0f013c7cf4211809e02241608211014a07342298cd2842302e405b83030625000e0018529042219743c38b75156a19243574b758a5202245b9c5ab0c9616142c38485021e51ca55ac211000619742d38529242211248f7847f05a614ec2498650891312242814787800614a4108816126f11d66a5584b11771138698c8cf52a6a0b745f385312cf508063ac828c822f3e3489381fd21d5000e00182110f0e045c25180a1009e16ac2c18435155a1724811852d09c208045818c630a87539caad8ccb0fa6202c34386212a3219948c98d66840308443c38003022e128c050804f0b56160c81184e12ab614b42e48435155a08046889631170908063c38003022e128c811852d26c60b6c98088092302204494585c9011210b421f80a1003a087c2a580c904ca07740f9811b2c9625c410094dd095e254a270c5250cba1a742a1965f02ba10d4050801f009e0f742d5864b0a0d045e55680030a4a1e1c10885c92422197408b85ab0c8a16142c1965f02ba0584270955b156a10d45b98d112c622dd45c2d51b10352dd6292852d0ae638cc26382d32c6234445568b7510364604b54909924aa33725b9d2111c662e145b9933c970b14b42b984c705a62dd45b9880496eb14b416d86b3208e49547c89093024e251a5b9ca1d2d812ad621a8c631606539caad92f7155b1964a084a1d8ca60efc30393f70a2e144461745dfad16442a270c64b0a4a3c9a08bc0030f0e013c050c4351f3d000e001811708a2128c8c1851f22e608442e4921109c216ac31f85870142177c28396b512e5) (ReplayFast.packedGroup 6 0x6f476044898152160c24485ab1a2a02a42c184890b563a8c34d87870cba494478a86c9011e525c2259513005a12140d4815b0d75122608e80a906720d846548c6319a230b4628848907765b7c29696a289131a2c405879d0911334658289c3158a1a2c4088793072e01acb264ca9832a02a408e836119a633fc1038c93195246245824ca98ca61a2c4068aa30f46181c6164c938d2e311a08ec5c902392e2611d8c3d0a22308a4ecc6070c0230a211dc50d0a2a308208ec0a90f0e0654001823b023a0d841e5c409011e525c20c843728da112c24283630212197401685870b560f2c5c4906a823b08ec34980a9032a1e1c08e89d9154234446048c4f18f6112c2428c89821a28245968c2b12ae196428a94b298f754dc5bdc69318be2cb46158c450cb20ef45bd49d9823a08ec054878719124614225848501f204240878cd118f62764b6f852d23fa194c3498c9293b319741dd9497005a161c2d583cb036e32a44ec4c7b8f0e04740548195047632242258485021e04248c2869d18f6525c0168f210b0e47ea63dd6df0a5a31ea668c787023a02a40ca823b1912112c242810f021203e48c2865d2d9214b4b6f9497005a161c2d583cb036e3c844b29254823b08ec34980a9067233445508d112006313c5968c2b1e6e196428a83bb0fa60474b6f50038d26317c6278c2b188a0ef479b4cd1815208ec6688c892dbe14b4b594c93877e4ffc303851527e932266448c929fe3194c5038a0513fe1804ab24c89ad66194c6448af1189a30f4ab28c4a991332242988c209a77181c3008c7899a308ec05484192ae908ee05485831a76160c0548cd104763c5419c83bb1542313c3498f37965a30ac32c86070a2a55c211dc583015208ec69dcf2d1a2b17dc990844906c508ee2c180a9047633462d58aeb1937544c6ae4aeb9e2a334c66881a51a2908ee78a819500061e1c054823b15d63c9c1b383570b06065432e85a9011e326c6568c89164a349e0de8a00995b2c7c0de89fa9913194c6444c9ba3de0f2c16982fb22c6431435990ba9913181cadb4b8b8cba3d0a575c339000606543c380a904763c0c4058aeb07763c525c2c60717f52bae3ce8bfb1802122628a929e8477160c34d865d047616ac57586c90896544c242847f03a2056c2444aeb8bee4c84486c10f02dd08ee78a8f0310221e4c19c823b06ce0d5c2c1869b011e24345758a98921b2594b5d890c95d74abc8f7890a921b48a44b2423b954a26bc1cb806b23de243208ec52d1e1d02a60548c63023a02a411d95bd0f0e000c2e48aeb08120eec5508aad1872313c2898b7b98be180440d87ed293a316a575c0a9047656f419c8aa1277a2ab461c8c4f0a265b5c3178aeb051a2cb2575c75f2da61a8a08ec0a918c602a411d85c9253604745758d11155a56f4b4f852d17092bae5758d270a2a33c2575c5130a2e341230dc5132b460fbc3138d3a891b440c91c90aa86ab160c1aa8f1486cb44fc8a886b322a50d562d5805502a508c60478f3682a72e2ca4a40a984761e1c001865d0d16202c3ab87a7091a02a4118815308120d541b285a522260af61e58b7a82a71a2c40587570152204c3e8800315460af40a98c5087971a748af42bd84761a2c4058757015217243d3848d04623f9c22896bd16f508c63c380030462102419c861b15d508c63c38003292e460ca3640a98d16204c3e8823b0b9202a429691fd27fe159c2898c350c1230da0a9c52d1c36159c289816501f2351a054c2bd2d3e0af434e8231091a065411d85c90f0e000c32e83bb292e3f9c1e59025086e1abc0548c89171248bc2288ed12d7a054c17d93d304ca0322644c68b102a1dec2d58c9b0b0e322410f8cad21a21acc1848ff1044a08bc8014ff19fe2089c85740a98d16202c3ab80a9036e1144b5e91928153447491785ab0c9618fc2c38503005a056c02c80a900f940961fc848c995b433c812822f2275326e345880b0fde0becb3282cb17be0b743598b9f195a2e724b2c2dd14f10af6118848d032a172411d878700060af420483391936259434588150ef620248c087f92402563c9ff853113fd326e345880b0f4e5b2454b93a50a622b5a4b2c2db2252322408d89649927324c54c42bd8476525c20c83e284db482407493ac846312340ca85c904761e1c001823104da5a7c29696b084db065411d85c92d6214b42e48fe7000606543c3823b091a08c422896bd24a62a3c4fb81bd163508c6345880b0f4e1d5c2e4826d0776102419c917304625ac415e828d0d6618bc86d42318d16204c3e8823123fa5b2464d81bd0ace144c5085173966a4e9459b42118e72053410886fa891b172411d811d253645e45818aa322e61a2c405865309194aee4fd851713f945e694d823b023a17248bc529b847652a292ac7f913b25b0211dc23b1e292bae57093a515d5460e19c94f48477460c001823b0b0617dc1fc85ab2642014c0b2456b8a2615aa11dd25123060f4c2c185f707f216ac751823b01864822928c69b0f0e4d028c1d183292e3c52913c279220d460e8c1858324a2489a929cb1b26622e3a928cbb9247706942fb52278b06525400e8bb8a383014c0b7519394c2528453c5183818e160c2fb9097292a007410c47fb8ff60afa5bdcb2f1546282c0de9668891b12345bd8c2d1d82145c61d5179ad6645ce296969ea2bf))) (q (ReplayFast.packedGroup 6 0x1a43c3833b2952397458184a307e2194c2a1433b8946047436442df815210d4054806909461e1c001865d05be0d5419d918508963d8480d805502b60d5c9e385070a8e56ec2c18217ad2e3ab410b85f686771e1c03484a301521b2419d86530ae614b499e83bf13b2503c2888d3c86ab597c8238647203d0b7e054806909461e1c08e82df015201a43c383ed09460cec1aa83f18a5a15ca1aac65313b2503c244963f2c750b7e05480690f0e000c90983f106aa0b7a244c653281e4cf430483bf0a2e30d21aac4a306aa122478a45df8a823b42244c57309fa05921f8c0a900d2128c3c380030d920cec8e686530ae614b484980f926024cf44058757077e27646a38517281d054e287851118dd02a6054806909461e1c001815306c21024243847f011e51e4087864b22f648ec796415381521e1c034969509465a4c1b08e28815301a4054968518c655bc62840a980d2128c3c380a902a6406cb6d415381521a4c0ca80690946054c1f88d1118122a84627969519123d821f8c153015201a425187872d26112c7b0810d07e2141c0ad865d24190fc61b383570896461434e95bb0b4a0fc428141538152065403484a302a63d841b3810d00f60b4c2c185f721e616a4725969a87e347ec6ff41538b0602a49098f151aae0f5c5dc40a980d2128c3c3815307da38a405443ed8b062bac2d5415380d2054c36480a90d4e169403484a30f0e11248f78f3102120d9c1ab806909460fb44638441016a47ec09143ed818a46a48ad415380d21e1c0018b8b015205ac1b383570116128cb4b802720e902a667a8d1f18f62a82034c5c9015210d4054806902a6318458194a918c6397432983ed2c8e4bda1f6cc2d18ba311c28894de87970f2c55043eb8896141c0ad848482a702a403494a902a62a8472e83cb988a30ac2888b7a82a7065405480692952054c22d855d079639741f58f03102a1dec408928b10161d5c3a186630ca63fc44ec826b2b1e4c249fb82e107da2c7c2888b2287db06f4a3b828d0472081413f80cf0072049c92543eb8ca634ecb3e93f687975b2429696df0677194c54f8a9715262a742ff956482a701a4054815305bf52a472e42bd8e7234e4371415382a6065405480690aba0af455685df05be198c34288150ef62044945880b0e862874b448ff113b247f43fc81bd04d64c249fb817d28ee081411c812707da4ad216fcd3b19524fda0a9c06902a60af6b188cfc82a701a40548195295239742ae86630ca6054c53993f716b253bc676956516bd054e3318685102a1dec408928b10161fbc3a1865302a6122466886a12576287413581bd2612563c11c820505be51dca208175019e049c31693a107d617a20a9c6630d0a202c3d38a95274a2a5a034c0a9086a054c0ca806901521b241e582d306760d9c15e807b160a29746728b8d134e06f42d48f5a8677160c19d43cb821a495a15ec1530d9201a432e8583079616ac78a9513292e0af21e5c65d06ae0d9c15ed1850d16202c3ab82bc82a702a421a8069015206541e5815304a50f2e1e5921302a632bc5828a5d04d644840d391308797054c6578b0514ba2e3413581bd216242e40d3c4c705a5054e5518aad185a2cbc61d8a0b0c0e145c35d4069815210d403485830d92054c19c833a82a701a40ca86c902a60fc4550951303a2069c78a9497165a544c8c285830d3619746048a090796441cb4143f18b0619742d5835706ce2a84596869b1812461450483cb22be5a0a1e5c1bd04d61cec8af8ba082a701a4364858302a60cee64d85aa82a701a42c183671aba01a41b38357032a02a432e869b0d9246142c1815306763c541e586630d0a20543bd89c704d658e48af8b0687971a6c3318685102a1dec19d880b0f3a46141dd83cb037a32b41f882dd22be277a1f8c607061208bc1f843cb8cc651dc07c925705a601ec7ad80f924ae41dc858812704d623ea19dc69b1636198c342880b0eae27dc0de828d244e494a0a9c69b151e46144d68a9102a60cec8af89648677198c34288150ef620443c9830903fe0e5a0a9c6630d0a202c3ab918522be464a034c5830152054c2d58435015206dc556855d0f0e065457583cb2d1617742ef87332d124c0440a877b10224a2c331947728820b7c020827f04fa4fdc3038c1f13f6227c606889d01fa09acac7930906761b2c10282e10e3601a40c9473399522e149fb45df952a2a4c19f8a9087972ab41e58aad0bbd0f2e2ee855d079612246688d1505bf1a8498088150ef62044945880b0eae1d0c3319477051a4aec13e826b2612563c11c8205046a05d416f8cfe82a702a421a83390152160c3c381950006484c36483551e2a054c0258aad0e66177e5508b2d0d2630e46158a090c0e145c0de87a32bfe177a399c5dd0aba3c0c40588150e861dec1e5848919a21ccc68acb210a2e2c7a399c6a1257609ac984958f037a1ccc7f68235205e3d640ba82df034233fe067820f024e59540c94cd1a7ee181c58f86071e06202c3ab8c1f195a505c1464489891232a65fe851717f51226781880b0eae4fdc3038c6f1666283ca0b956887973c0c40587a7152a2a4c28b847314c203f448584c7023b15042b940a98b92065408e80a90f0e000c2448cd1079632a46314cd1823a12240548c6306c232a65818c610ca630b497b851518a1318634a8c608d77) (q (ReplayFast.packedGroup 6 0x4d22917c26325610cce19984f907c53d3e0e290249bcf3d3c77c42b58ca2171c90182b4933f00746f342b584c60ad40f74903a45e3cc21e6c5c91332240c2e7899f079a24b496dc1c120490f362e489990c0617f44bd899d0b123a2c2fb92a1247a0f340c4843720b54b4e293836108fd4aee33c85590d813d4e19f85170c063d4a953c4211d154a6e2288ab4a5271a9c11f8210a4af068c74c4271a25207fc13852558cbe1a7428d86aea4a700e406780930c0e4e12928c6ad04853c962948f2481b3011406c524b953629840e089aca4832dd4193814c9e0b129c7824da18a1e11142bc8347276a0ef46d0523ba50a12aca9052399e9a148425d922f80aa11fa913c5890bed484e3a78272a41b0ff40268f9ea4031aac3548168a3fb10549f544878a4e121a8c9c38d0632068420a882aa313295c4ed81c51381460e0de81bf170145e68bc8b13037a2a128bcc1c1037e297a479c8f310ee07144474097807608bc9d48096a25300d48945173872242d28b1c02506d9457e16b816aa2b7431c10c515188424b028a6d0c71b0109c69a58270a2771704328512983fe01b23dac7b50dc9447612c87968f6b1ed425c5101806201ba87fc4192ae5436e1dd8500a1a3006c86841d980ae00b41ab81d89f9b02140418fcca1a300a41b64bab805600a45d550cf81ba390a862c187234506ae0d5825f03dd42be6ab81f501e6030c09150ab808e0442849c00f002a208a83ac3272b7541ae20b8566a06f01741504e9f87a63a7a817c5190a8a140a812d0250c3e552a812d54d0d0d407e06a903700e1406e32c934c83b3015c0ec50038caa440430f861d28fd3fc633286090d690cd632585030a0e0cd4add4fed8d3a572a7bbc6790d7a153c79bc42107b5245e79b8917094e244a579cadf15e612a448e4f37896a12bc56b4f278d364022792d17b08fd3c8620c85f49d9f10dc96d48318fd220c2764c3d90a0117ae2bc87dd0fe617ac2ce4e8585aa0c4a739d1b92b2d38a62a7969e832f19ac0cb4e1f849a4f426b7c66b229a1fda6aec05b1add355e90181f29a9b17148d34d4780660384069815106aa01ba69ec41325a534ee06e834b83120d2a69cc08d04be032268fc40d063e0de268ac0e102e605420d9c21d043206cc2fa4cff8ac605dc70f470380661c0a67ec319071a11a41a44ced876a03742b796b899cb146c9e24c6182ea3182668c2db2b5532be06a8070995b145430195249953144ca494c9b8a2a1f4a644c415033a20aa63dc3bb0be931c62948ec88acb14a4086856498c3034c0c892d500dd2f5e29491d29773515cb3c91ce97173d942d98f88970b17f43ec87ef206617ae2f581b7040e08fa5bed37f0b5517860ce85e127912dee051939696d717f4b204b598a5258122f5c5fd0bd52c1634c934081a317f4949409781a2025a393c0cf0e4d177e28c85de9607147c88e4aeb8d26324a56ec69318c1291e28d901a943b1964a3449a78cea0b1439d496586664eda468c6952481227632a93ae905716cc41592c88e531ca4372806d000a079241fc65529f120f632b8f768ff3195487f47878a221e8a3acc521254d1cee26d868e8e6701541b546f59d9e1a1a365c2f305e20322364d447198212c469246bb8a621fda2a3c04b00f5150e028805502c913862fb8d7d0b8d113e044808f0811036606c80a487db55ec5b5415382a631c428b8c7e8417147c10543d58a1e536a1dfc0bf00590d961b284b1096a20f21b2c83f096e23421aad2690dc10cee16b8e84855f202c9c98adc841759c42838e73032b060c06441078eb22f5a034c44b089e4822001c003032a01a416c81070a8e082c12381cd039e14a432e887122f6121408692990a761aba105c5292ada0b4a083c5c900d20b640ca8003020e0b4c1058247039e01ec29d945484a714ac9a0420b820e01a416c80030416091c10bc16f02d603a4831420b820e01a416c80030a4a0f2c0e683bf0a3e14941e5833b0052418c4639672820f000c034810707960d540e6852b05b219741ea41078cba000c03482d90416041c1238243034a0efc32e806905b23d0c105c00300d20b6412381b7048606948798217032a142c28f8525077e0cec78a82af00520ccc7f38f27118e3bfc904855b02ca03e412996bd0596082a129d68504a63532105c4e106ca291c8a385310415085e10b852b00d20b64001865d07da07342a183d587aa090a2a3c5a907d9150e03483558a560b645c54107acbe3a140b590f10d361a740838c9d018a0f7c0a6421780d2000c16c8217048e073432e824306aa0f5611080c321e10d5603482d91716085e1aa852500d20b6400183ed039a085c78a83be842f142c28f8525042e01a40e682d900063f9c1df83bb0cc6065428f8525036e160c2fb833b064e114c1ea88c70ab63bfcb5e83651e4a5a22244c5871aad0fb6034800307970b641234217ad0a085a1dfc2431a6a08821aac19516f90cee28f8d691e290b7e34095ce842f1bd4a1e40a9821a134c2b9816501ee1202034c5c9015210d410b8c63015201a42518787023a085c36483ca842f02a421a80a900d2128c3c380030cba0cec1aa821729520b7c2258f6102b6141a16fc06905be0cec00180a909460efc60e84b712b10efe0868a1f089e424a10bc5830d9246147b0901b00aa056c1ab93c70a8e085a19dc2df0152) (ReplayFast.packedGroup 6 0x1856042825525510ace159905085c30ac47dc42758bce092c042904d044a1d0495c87730e9a4c7c30a82e104e953e690f8fb0a6d702149b554f583f207f47d88d731e8943fe1fc90fea9e30fe47de54ef8bba184a9c4c17d02f23f1427e8faca45f126c7e24e839f7220ae09c813d1e8a0e447e140079f5e05cc0bb81751f5a3f147dd8497093a36d46d88007245e3eca003c49b27123ed47df8dff02723d1409e8fc3072204947e3882b213e001c741482b882a068441581fd1f6d536e7d681731f5d534603e81391f7152de2d98319082a0e0281dd58f207655a2a56c557019150b634a942ca9572464a54c60712f95266302860315a552563018910a92712bc25a8d22a91b300ca3dc2dd173551ce60282dd173951a6b708c62a88f45f45f754318aee16ea579c5511b19245e48b8af29b1b147c6c6542d8d2e310a274c65d09d13786731828b1bc150a62488ee8a7e3196c9f84de59d1a0a2c6f25427851637d2a0fcda3051635d2a0bc65b0596363a30ac2570c2950565888a83038a2f82a08c0db080e5ae2a05c2dd173103062ad80c10191502616e8b90a7ff2724a798a16a2a3181c11b44f78d2630721ffc3ff09ee45429fbc01d00560dba9fac44928f521ce04685fd0c0a21d49138872a7d7006401181d701314f4634a88b6910b221c442850d086a22227a0c52706c2113a474c52521ed236e29084cf1e81236647488db0a1a2362474c5110a2a23a2442c8870a22221204cc089011a02629e4c4cf143d43561ae93e881831a7406080bd011e022c86a53c59d3205929ded2a51a3d02fe05f80bd109a0be29dbc08f011a17ea9d4c5311f1d4e6623d836ea7270704a189300a6ff00ac0148288a65714a416b8b04a62f149c1b0937f1e594be606890830fc2188ca0a52f7aa42034294ec6a125b543de34c86ae9d5b1a746214329811a023c1944ea18b0e07347964e7f8a9e3712710c34701a11ffe98b87fe9c3b2d9c1a38b5a97034cac316859e9137180c812434f8cce43dca50428ba5ee128c07c86a92752051c14585730236226c9cc428ba5ee046c97c828b069e2e0432d865f27ce06dc25192f701f24ea40a386330d5618e4165839f0232128420e929d06252e0632e865b1c3a129c5c089db037e29d270ec65d17cf274c5bb81bf14d90d3e14592f908d24bdc07c84a32752051c32e865b0cbe046c44d834f03a639645f383a927cd2f9e35485730752126c756434f89464bdc07c93a9028e1aa444d93c5069d1e6e02b879b06dd0d3e25192f701f24ea40a392f9024a0d3c5f34c6183fa38825f3c4690cb60b2c07c86a90cba1aac32f816f240240e404f8be70066365c6bf879b06e10d3e32d828b0cbe4f9c97b80f909464ea40a382cb060a4be423481250d521aac9c98033069e05ba1c1c5bb277a0a6a1a7c65d0cbe40e404f849b07060dc4630428ba5f211a425192f701f24ea40a381250d521974355865b0cbe03fc9db82cb05160c140b792011c3a0d3c9e49039013e2f9c24d8c61064a0dc2630c65d1cb23c7c7188d9703ae05dc76181a31b3207f473f4be78cba318472c8e311b2e3c5c99181d701a63a8476181a30722092c73f8be71e453186182865d0d56197c1b8836900560e2c0eb8c61271208fa9e4c65d03a6367472c434f8946480435586a902de196c0a382cb062606dc13d84a30c661aac31c834f09424f2411f86bd0f1d4f2632e8dbd094e0e7c990529da6a6416c11f4dbdaa7652dc576434f85b606dc0bf80ef113618dc31d86ab0cb6197c296849b253a4e2411f83031b7a02e412481b52792014486e802d069e35bcb4253c99c6239fc7918d971e2e034c1c881fb23f9387607786a90ae638742a08c9ca76f046c97b52818c060fdc94085a285174be497b93a905153876355865b276d31866bf8e1d18c2394a145c65b0516129c5d053c78c5a0a32145c0f90946051c44d86a905164f162b99399893610e47564be783fa47f2145c45d08d2197432d865f020e2f845f3828b0ba22f8a97cd2f725f2046c32f8b94a5f3197c59092f904f6128c97b80f927520a5432d81470596199c343880b10121d5c3b0829f05b6528474293c50cba197c9cc89b4a78b197432f9502a77b1b6c3f54ead830e197431b86330d56196c2ed8ead0b8e0ac413193b786260b2a3dac7b500dd4ebe92f87b0a7530edc07c86a90d5648440b7539983822b6297bd39925ed4e8e0df8a68a73304ac09480f90d521aac0b782e51af54bde97b865b12ad4bde49192f70cbe252a97bc4ab128e4e6421c845d08d20a2c2e892f6a733128c07c86a90cba1aac32f898908ba119c25584a712de26649cc89a12602202c3dc93a10a5a15044c995b309e14e863198639073e12829cdc43506d116be2d78d1e9e9f18147a753998d5244b244ec37509410a2e2bb86650d0e2274405828b0fb2167a923d2470b354e4e1cd8d96a6b715dc8b5534d8bfa53c299ec6a9031215ca6b2c6370bee196c7508e7f1e323c5c79185e70b66359237ac6670de9155e2ab86bca643196c32f93e70cba5b0c0e28d539a5a502c6a9531389564c4a98ccccd281632fa889c6a90cba18dc32f808d00320094044808f016a030488985fb06de51b422053138962348a97cc65b0cbe30e297bc4a7095e266a67ec04119f94bd633695f4a5e74bd4b6e52eb8cbe0b648f352e7837e)))) (q (q (ReplayFast.packedGroup 6 0xc861cf8fe685bf03cc7df849b1f8a07ae20b8fc681e707ac0bd8fb304be3edc12683a51e8a07f4aa686d507223f0c079848f04eb540c7e2425f8b663f1a0f5c40d08263f047e2841d074a3d140f5838b071e4144a78844083d73edc0bd8fb3049a0e947a281fd2a9a47f47e340f39f6e05ec7d9824d2a9a3f1c20a80f282f716bc12f8fb51f8e3edcaa683a51e8a07ac1c582751f6205ec7dc839f07660ea47df8fc31f7a0dec190417b84be3ed41318fbb05be0cc43a5817a86630214aa683a51e8a016c3a68fae85bf3f1c20a839f1f7d09d601a81ff00e21b9c3a9922e83d716bc12f8fb51f8e3edc6da8db103d63efc2e28e331fce0cc47e085fb0bce09d49e982df035a3ee213acfb5074a3d147d8824103fe1b1a0f5c5af04be3ed404282631f763f1c1248fb72a9a0e947a2805b082a07ac13a8fc121fe0c9c1fc919f0bba334c1b6938900ae4bfc7d8932d209909d62d7825f1f6a3f1c0f5841504c63eec7db954d074a3d1402d861904ea3ec230cc1a320a507ae1d28f451f7a0e3c0f585af04be3ed47db82e127a6544c7d841eb8b5e3f1c20a825f1f6e55341d28f450b5a17040f5873d1f821f147de803706320e3c30c8e908f8b489c87f473d9f8e3ed41d28f450776179c2fd8619144a0e3c7de90531f620904363c225137d18661d28f45000e54846da8db103fe3ec47dc90531f7a0dec0f48fc28b5f3edc1d28f452a424a247e086c71f7e16bc30c46c7aa42106c06480250b8a0e7c7194619aa420eec30c8fc5083a34e40648fb51f8e179c2fc88528c333edc7e3950304a20c7c20680872a9a0e947a2805b25524a941c082512a9a0e947a2805b1d4a1b7c00395210b5a486c7d8912905c235b22d7c1ff1f6254ec7dc44258b5e01c2205d20303e10f1e12892a8874b0edca6842718172486c7d886e70ea609c47dd82b122ee3ed46a48fae84e302e490d8fb101965484155917704e23ed2191c0352ada3eba06fc1fd049a553400395211bbe391c039936901bd0c867e182512a9a0e441908fb329ea47f2190c2b127a50aee1cf8fe71c660cc42fa429987220e4c7df91a91f790a5e2c185aa83d304f4091848b09265b120bcc177213903ce2d994f5001b0034849838081bf07f4657800503c5001e7e38fb7000e3ecc7dc80f101e6009c158913b03e5001ea7a954d01be001c06380ef1f5a020c15d802902f23f1420b81e91e8a0a5c7df82990b5a0e941c442999f5e0174aa692ff0ea64dac7da826110423eea14bd54d0b664b646b98fb083d3037c02e80ef1f5a020c15d92a9254a4bfc91f81e91f7e16cc97692c883d3037c0778fad01060aec00380c701e603c40148db51b6206841c585be83431b1c6ae85ad006e55920bcc82700ba553406f800701de3eb404182bb25fe1d4c91f81791f7605ee4108fae82f309847da81a125924ae206fc0ef29b5001e7d78fc7104e03bc7d6817302f63f1c0bc80212a42001c06480cb2aea3ecc02e80830576009c97f87c701be4dac0f4417b852e3efc003802902f5037e0778fad02e6001c14b8fbf00521ac406f817b8b5a0e7c1c440dfaaea3ecc0778fad01060aec0109521000e0324065817901be05ec7dd42979f8e05e40109521000e032406595751f6603bc7d68083057616cc20a8faf02e6003497841e99f6a540430c417b9d36079a0bcd5752add001eaba8fb324ee05e40038fb5081655d47d980ef1f5a0aec20d841d1f7e3f1c7e285b302f64daa0bcd5351f5d001e06f8fbb02f23ee4156800682f3102caba8fb300ba03bc7d6808305764bfc3e38fc702f2107c7df85b329de009c110417981de3eb4aba8fb3004e08847e08fc70816020c15d805d0dfe1be497f87c70bba3c540bc84eb1f8a108c7df85b30c2505e6205802900360f241e3831f06360f947df92631f79045626f815081bf03bc7d695751f660084a908fc701be032c064841b083a10647df8fc51f8213ac853951b1031037e7e380ef1f5a05e4aba8fb300ba020c15d8daf1b66037c41392ff0bca4aa491f87c5254a04542128fbf0b6652dc84f83811f7a0e2c00a83230642208c0f48299052e151c7dc86d31e8a20241c8806b0d0a3f0c34689a2884b03bc7d680290042548424d8fc51032137c2758fc11c6610948d740df8cfa16b47e380ef1f5a05e416d95751f66017404180f301e20aec06f80290036009c6da8db10ca216242c082211f6a068439e907f041e088c2f38fc1104e17949b5927302a2075426f8fb1237206fc7e286c10d663162413c417082a209a95cc49b1f7d1cf604182bb01be1cf495c9273263e054420a841109be3efc8e58fc0aaeb0b84aba513b9b6236d433e913aaaeb009c0f742bbaaea092401381ef2aea3f1c12e82baaaeb3ecc1268fb6aa4f0a14a939532995f07f465755718f2252da1bdc37b2adf3ecc93bd4f51f6d0dee18c8415071a16b41bd92a500be3edc06a81ff1f6249dc1588fbb0356001c30a8fb4aadb034c096806ea9a30374a68556b89223f0aab2d1a71f79556e09c807caaa3431c110554d81ae3ebaaa5c0d5225154ee158921eaa6b035c7db552182fe0592a8dc7c50f190cce2fb8332aa330cbc1c45513848208940ff89b085770aec7dd522f849608941394827a45e3efa138c24b044a209c138550382ee3ebaa80c5dd044141461c8856f1f851d360ba824f0f2d) (q (ReplayFast.packedGroup 6 0xaf693382bca20303348804141876a0502756c69b1d59503e33c85569f9b02047e65239889248e2919c17f2465186e32b861a9c5f195c717530b8bfa4c2a760c6591d81302e00d8c0aa08f1a9c82340a98a4a02a29f1c6012bf14f3630293e28e8b18143a253af85e239ba9ccc5132b994e26294947487d7147c1f551078d3a441a9b7c2d5048d4dae2ae9608a6d3143cad25343850a54ca97ac51525054bc60e981d7034a4942976c399078147de02991f6a5ab033c0c952d3827e4a623b8c2270ee14b2e0c0905a9ddf0e748d785df078105f60be86b31ddd4a3e08781090b15498e13181f49bcf0c9493148038a2a0d1c2538de687cf194c25383e689df194c3d195250fb6187c94743e7888a200c1ea87bf07ce13ba964d4250d154ae625f8e6b1b094ade2a793cd27765002958c7650539135e26b9602a5470b6c7425297a656000a2a9c5530d794a469948246a4ef14a49f45255aa4a1a1431292a2a47f0b5c92a522f85b2402290fc44b0ac947f69ec94e526113e9616c8fa4a3cb0b5c18a51b589a631c2278c445236a13c407c95b2a39b145ca6c51bd8a2e571a8ddc3850cfa1124250513b8ca6503a7c0c4ab1f0144a62bb92f4a14f19542bb8603237a4a3a84fc577251d408632f9020a1270bd495f4f5389563d4a838c2d5061d4146040805b019a4d0a7e3c5fd0c0a2aca1ebc17702ea20a2105c20b07ae2bcc0644fc5a35a1abca0882469f87195432b8cbe8b1b16242c682209f8317540014fbf8a4e11fa7dec47b144136ee0428dba9f7701549cc4fb9a6fe0cba7dbc0e71c253ed602a847b239a04427d9d1f9091e4a420fbc26303ed3ec625f91f89f5f15dc1d24e6b88923cc423f805506da00a41958327064a12840c3813525c6048c735814d24511dd63ba829c9f5b199c9814fab8e5e080a7d4c1c11b693d162288f109d371f9c97a4e918f4e1964b1e88009d07196434987d3101e52d43bb8563061536d632c87d50d461f743af8db49c8f18140e287d90eae36d69e3859c9b6715d42fb4db18cb24dba6d7c513294935b6289865923c9357616290fa9a934b6c4fc4d4782523692512c1271a8d288e2fe96488edb12c429994fe88231994965400d88220032057c0af0eda28ba510c05528be0dba4d1c091044e12324c1cb410f670d1c5a1476d944202bc19f8a22815f1db451040ab89721ec43d9925f0e360de405780ab0325214e209856306f24ebc25c482b982606345fc439f873e0f0229cc40f0ac614e21f3c3e70f15209e1c98cff25aa55b2381c0e10e05208e20790709043016c0fe824d24f120663d186250b351f2e30185ff1ac51f1e16a92548f8b14c43e5474b83820dec149473d8cee19c42ed472987a617e236ac4a72a4905060a092988d8f012403d4619ac0216722fdc189247916be3ec8757252e167224fc6030bfa33ea1e3c65923390f165b689d114d64f645b743a5868e4ed21d1c62523190df616c816886f748742cf4331874617147f3432388320ff41ef42e18306482216fc97712f6129c4c142a99f523eac3598f988533112c3318f61090a128c19c92f684eb1124969427189823cc212fd1bb2ab107ae06b922c83cf0b74ac741a189020e9c9d3417b8c9a18fc15f40f381ae0f1a06fc93512b20b744a2407185ae0c4a00ac18102c9003e1fe8f9f003e5222006c31b0789001e0288230800b0e947a28fb701e63ecc0fe800d1f7e124424c849f1f86003c36f8005019602d41d28f45000e36d46d88faf025a01cc894806d05323ec4017838723ed003e0068fbf09223f0c7db80f31f6609341d28f4503fa00140658015001e3ebc14c871d025a16b43944015874a3d147db80f31f66037c38d800f8f8200347df849b1f8a12447e18fb7074a3d1400280cb1f5e04b40bb856303323ee418283071f760ab4b2186b103d614f2006cfb701e63ecc12683a51e8a07f400686df24be49bc007825f03ca00541be400f801a1b7c7db80f31f6609341d28f4507223f0c12f848f001e3f12006c3a51e8a3edc0798fb303fa001406580072a42003409181251d0601ca006c3a51e8a3edc0798fb303fa001406580b5000e36d46d88681001a3f1424b848f1f860e44191807100e63ec401b82a903520acc7de400d849a0e947a281fd0826540c00280cb04be0032079c0072a4203cc170812281e7001405c8db51b62046c0798fbf0932127c95840f3823604947db8005019602e41d28f4501e61b7c89494f881e7046c0928fb7000a032c05c83a51e8a497c7dc882b243e3ec40ff912904e216b41bf84151f8d003e209925f000a032c1d28f4500b60e0400795030f2d00160798fbf000a126c13a400586623f0404380051f6e05ec7d9824d2a9a0cc47e08087074a3d1416f80f31f7e106c0fe81a10b5a0a64ab5400585be3edc0bd8fb3049a0e947a281fd2a9a016c00395211046079c00282951ada49e2198c0f31f7e0c840798fbf070a05eca9080f31f7e4a247e3833104ca0cb4047841b000e36d46d891c30932126c86386c1005a00bc1988fbb01e63efc16f8fb72a9a05ec7d9824d09363f14359817d09320cb420d83a51e8a07f402d8db51b6216fc154885724f10aa60039521024a048c1548fb8866303cc7df841b074a3d147db817b1f6607f4a90905b1f6a0e7c7f385ad0f8a4adc7de926f006e1b7c65783932ad5) (ReplayFast.packedGroup 6 0x19e475d4a1da36a2874609850d2bcd28768da83d50d324bac50e8c150c0a2a4250eca7b0d320f549758529024a2874a378449299a333250ec69907aa4bac50e84f7154a1a8c3e9875f101645f456194a316952a9627b907919ad29ee34c83d525d631ac60a8605154a29ec5618abf257e0b6c9574c6b8d320f549758529024a31aca378449199a12d46094ccd89ee2b0cb108b4a98d70f5450e8c6b0d324bac29484f70cf21124b028ccd2c4254b45a5560589ee2a94b108b30999b13dcb028abe98d713dc6358bb5199a19ecb024cdb99b64a9aa37ccd728de333205fc2ef017e1b2aafcd5f9139558f664e92bb241158ee19c8482ac634854b0cc0f92071582619c945da8ba406ab02c7d30ad157e60e289b0abb72e4454894af163947468e88b2aa97b47bc1ea533b85b24ceaa10c1a9284146d63ac83d489a752f45a440a98a5202a48da810d09a6120c2b98051080a03dcadd55d5a53a3ea2ad1d40f2b4545d60df93d904d61f8439a9174a99b13dc7d6520d8b1e5752900c34712cd32ce287851719651ca61e98729267206cc31f8ece8aa70b5c28f91671e8618cc31b85530d7e1af42fa86cb09fa4804b2e920d22bd512e36186bd0c8218fc33d8503209617daa1ac6030bfa32e22a2c5451b890f5673f83d4a05f1514b0096050d86190433d85f7209640baa19d10b0c4254929dac83f15214d5628b83471006187c3108e2d27694d4e8e68ef8a38f12bcb184fc385ae570a65fc1c10aee09eca5d943287ab303c65f865b07aa3f0c34c919b09ee30546088a910b9e143c3028c170f461f6c9ec89f89f8b48749ec4d49ad26306a661cc1518362a443028d4916390fee90b9353238e10dc21383fb0d96576c2fa4cbf9f8a32fc661935515763d3c5a145998b3251029aac8dd07a94d4e8b386330c6e1afc35e85f71e420624130935491bb1a648cd86331f4a49740d288dd04430884767c2610d7d237616c86992336237492e86370c661afc79082131d9e1af20b6c2d901462dec0b683bb2869499e30285fd158113862c484e09f8b0f5460a8c111836143c7e28a910c0a4d4cb499266a6a710d41ea5267ac322c727e2cc110a1e111421a8c1305b25332793c2d7198f14ac79343d5981a303c1ea8cc71f8a512c60a4fc58ce2196c34c86bf28564a9c66d926705aa16447e2856d1d324f54a994cc7998e303266dc2610d3206ccb07914c998f303c1ea8fc3182a4d4c66d934d198d336e1a386030a2e3684b0485cf19b5512e6088da118314d4e1a386030a2e19c427486bf28560624953826105f2304460b8445268e1f7c3d693a508e2128c8d982c5163a03f44a352a78bf257e42fb43d587aa3032274d2a1247a062433b86990b123a2c91392a7235e583c1ed905b2896138415a801f09d21aac9a9562fa4c2090aaedc63f0d7d0f5660a8c1b1822303c1a386032c5e0f526d0d5db1b414d361a38517269958c68e6943cac5f08b4b49560f8c8213e435e560989ee4d6a764ccc32c5e335a22bc4571d9200b2b02c63f2c01580e3a88650ac03151435e55ff868e319aafcc58f1e6d50062a79400abeb139c4fc44f789ee1a5caf3ce7f1821578e262912ca61b0b645484fbf86a63efa01dc03b0456067c049930d20fd3e6e7b485b31f35577618c834899130c6464455cf84f6573607c91feab97180c3c355c78a5a408aadec1f91b0513c6289853109e13d2628d8f48ab7705a485b8164ab6f17fc98147878d2e1e1a401c6031005342630185771a114d76333935cab6711ec83653619efa4d847c155af83fe3dbaad5c341250151d61309474ab4f42c434690b8a80b1a84a0244d78cea135aad2c2f72575568e3658e6e9f4f3e9c5b54dbd808e01e25f3cdbd17cd56762f39124a4eb49d45ba559794d229942528a6ca71b1aac9c64fef844a3fbaac9c6bd06055636024958d00f202e490d81a31c153f5e04080871fad13e627c8421156920768bd84848edf1dbc40e558d8092068c2ea81d688af116422b802caafb013c0eb557b8d26318a1aacd1506aa523a2c8c5912aeb08542fb556f8aee07042cf4f11ab6a3c426eec65f1bb955ae25584a7157d55968c18a08aa9b5304a9dc9dd2a6b06fc0e08a76a5af4b5c0b2553382ca05bc28f8c9ca91f00cc069812700d94b5e96b923293e727ac4f984a713cd1866302826b037e18626b0c517068e523c1d24ad195a2342c3038af895a318143018ad096032c0457c86011ac154be1e98e8aaa4314c49cc47758eea0c2a8c7d18f26b1546e32a934caa2712fc13a550387763a2aa80c4b32a5d53fe33c83250aae0e229a8c65326a14bee31192faa813502460e54f9ad7600b42c89228a887194c9a644ef8c0613ba8b1c01922c533462ba94428ad31f343bb818d0ad247ca36cc6d928bd15a66688568a9eb07f405754f18956289aa77c6031f5153a62fe92da8e1f015c2d4870ea1af067c0ce90d6a2df03348b754db89760472a6cc2dd160d42668c09098a617070498554d1983e129c611497b92f632d4254896692f71294256897a866b1ab42d58297066952de2f98650a94b096412a90d2a91b523462c54758c8618ec324864f2aa14b560b992d4a39b180c8e64a2582e62892413c037104d517e28994e8a7eb197c9fa4c0b804e302aa12c2d726a55046292811ca667103499952678d3651aa2b6c56d2821))) (q (ReplayFast.packedGroup 6 0x1a14404876110161fbc3ab87d901a24d2459094a30411111e3338685102a1dec4058757088e2c9c34a8667242a03e47a6895109ca562c54d44e598925ac48f98e7f2919111e29486670d0a202c3ec86950bfa0344ab58fad06721b74592850d0abe2cbc73f8b228413010c75985790d2a199c13d92150376406c81b831d01ca005c367932d088e13945b58ea904ae082297bc5fd25ed5b365878bd11e9e29fab0ac3d519894bdeb0a857925ee5b2e0db83392c115b0e28a8fac8b2f3eb42858596a8bb276454f4597a6620ce42cb945ca6ab129c9aa4771819a1dc21d1c61d07450cce2108332ac8311dcb204c0b8052302a823c6a5208d33661ea8cd89faf020c7eb56458d4e091a76bc5131dad0f9e28683e69033195440c527980b649e22f0c05d0bc125960148964a57319cc95c482181aa20823e2c50d0f891b5628986d48c370cfc30d4cbb85aa32ea105c45104150e8e34f83a28a7305dc29c470382561c0a3a6c0d70e9949160348c70a29b49148a654bb8cb252ea70fc1fd1c3d54f6a9e96c2a8fb51f47e643f78d060fdab04d33b2c8a2deaab5c68b10161d5c3ec86950af25824068553dad9a55ac2588ad6a9ef48ec31094f698cf319c25784ab12b5319e4ae84b718cd34dea9e8d36ad9350b467a952c92ef0d0c1a08976ad8f2364a964991895612dc4c856c186860d0460f46d38ca615e4841845f0da55ad669785131aa95ace5e8851317c1114e014838708a55ac6624850d187d0f3625884b707992f3ea5a8c2f0a1a30c20b6c33902d92c46086852906f924feb46893f1622533c5e756af8a425a02b56cb790a262d92b52cb570a2e2d92b51c1550bbd5a6e261912cad2f1d7caac568dad1a129c25a893aad2b2c442538b0eab271074ac94dc5849a407a2acc5591b8951ce333866517d53176a398c5cad2330cc28b8c24ad1f325c2898c82ad1b24fc2578bceabcf3bccaf38d00ad1734bc25789a0ad1334c42538d58a9272f8c2538bd29333524c4cc56878a5247bcb40568395a6145457a56818cfa0e1425e84491f6e58728e9c65d23a55706ae08b610a2e2d4ab3fcbcb0a2e2f62b3ed67d1782145c5e7567d8a2a144c5de567b8052114e2298e12acef2fa42538bd8a98f0b5c0c28312951302e405b830300e105f620b817c950b531c54285fd1511531e300860517d93f1e7e394c7194159ce25395d2ace31d640014b05960a000a65ccca50c022ac2560ccb9157217fc5604cb98c02181c65c566f8892582a9a7d39f269d59a628a95568a97152c41556658152598e3418cb2acc3312428a8c24a867596ca19565d979a14445de565b8c4e11aa0f5d17d102a1decb29841728ce58e40bb81ea976b2ed42558bd0acb30cfc6865655896e12ac4c4564d8eae5562a83c695153d4dae9b595070a1e2b8ab24d0f3047d591e29490d4ac8714948e951b59cba520c8da50dba93a14b486d547781fa12bca3b564181da41b2847c1890ab541167c69045024e423ab1fc4c104e9589e3418002ac4b10dc21380c8ac43110cb1349999332129c4c4560586a25a5a656c6630d2632b2afac6031935146628c86ae83ab00ac00f81d4abcf145c6914af388a22bcaaedc1b30bf1571ea9489d0ab5b0b5494851bb897a46eaabec65f0ca21a9424054f98cbe1a742258650a9b710ac21e80c8a86b1f2c6864cd5809e059217ac2f5019132de65b943519a95336294864b251e1202a5ec23f2afa090aa5ac50f0a2630f2a58c01b013e54ca537ca6f165551be94c853a996f50d42ff8cb6a81312bc25589248f9f198c28685310f9d4ed628b95aca6bf48e425d836d26bd4d8e34d94f8a36b1504a58504985824792811c5132b593bce28a851319d53b4677994849d971a4c34a8d629a931a5462a4cdb85da032266bc3f71835289e25d9144943b1484a6d482986721b7625d935e87ef1b741fb82d7236a14a432f8f43182a30642bc85fd0cc628721fbc3f72d261b741fb8b91144e3c0c404918107aa30546078c1319ae0b6c41486bb0a5a304428f8ed10f1e4d54606925d2bb5335e74295da944f0f5466c9685169a4cc40e08a268bd717f42f543f78dba0fdc0548cb3859e4792415c4bb20450fde36e91b507aa30541fb82db1d0a2a44aa78b1c87ef303c66b852505ae3c0c405879d0f4e10d46068603068e145c1fb962508e5203e1ec85f48dbb0f545a58b91101e46d45fc86dd182647bc4a3882b096a412236ec5290cce32cc2518f4d163a03e42b9827b051e14b436e8754996714a4414852d1d95203e1ea8b4b172246d460a8c0f101e3524609917d0a26202c6598b1d296a32a430180f919b532ce27b93b4901f203c3019362901f1494a0484a30ae614b42a084351966203aa04c66709ee549428b9363886a30328dac3d5183941e616c80a30a5605aa75dcc130a2a303266dd03918192ec65d884af126d335e2519693183a3336ae3936282db14ac0b64b4ba8122fe247fc243035255f21eac3d50a522d2c34c88ff1f8619c495c4c6ba18e087a5ebc65522d52d2e47f83d5169619c46c282ad0d7d2d2e1ea88ff1b0a11245ac82c89587336c35f4aa584c24a9a50ed5f5163923fe47f83d512cf197c34c8bd691ff306ca5e88fe921f1a6497548ff943a0f5434c896f124a2a9448788ff0c06259c16c8ddc91ff4b6c47f4aa5924a3d3c4b74a7b85b6) (q (ReplayFast.packedGroup 6 0xa9c59c892e92b7197c90a80f9143e191c8cc49258cce1a1c40587d90946256c49684b10892249423f835d06720344497495b8cce1a1c40587570946256a094c667059a1a1c4048761022e12bc094895d0a4a1bd24f1d4e71f59257625a84af18611bd659084af09462adc8968c3a8253045c25b8667059a1a1c405875705b2197c294893f12ba23a4b238b4b0dea04a490a8b1c92bb12d425b84a321aa2d1c4add541242924fe2948117096e1a0c49f843919ad24fe25a86670d0e202c3ab87d909461124798847f01f20ce490a80d116ed0b3608b893f059a257463384a708722582166c683059a199c4ad865f121e466417d80df1dc9256e29489610962256c86a927729f6258a49fc117095e2ff408b84b5096e1a0c29489e3127e14a416c84391609278e08b84b70d06335c21c89e293d709ec58d49e3822e12d4600493fa1aa31a2153c8292105045e08b8b9f022e0a9c4aa46d7888a3c14668901a854f0a9c333868510161d5c08b8b2b0773281caac8a9e854f045c595893f0cce1a1440987d110161d5c08b86832c62516c15382d107722ce4692915d19dd0a9e333868510161d5c49f945b022e1a0c16882a71a56133c51d42a78cce1a1440587572c620b644048761121e0a9c4f186d7099e0b746b149e394b6293452a8cad146124fe333868510161d5c08b8a1b127e2accaac8b2a927f045c333868510161d5c341893f19422ce4595945b190d24fe08b8a1b0cce1a1440587571656133e0e094a0822f045c49a84cf022e24fa4f0c60114f11a2634588150ef620449458688927f2e3c4ef8b070d1620543bd8811251629e4344c26b261206f410281272a89133e26786890d16204c3e881170d060b441dc8b3913c23bac49f49e185b2142cb3e84311609133e34182d1022e133c5838dc51735133e345880b0fde1f6434a865313da17f42bc962301a206dc19c87d32c1227945b88515239a278c4f589e7099e55fa344c11705b21a0c4f08ba916722c245d2868b01fa202c97d8689174e3bce28f870a93c327845848dc58af217f40e096228daf199ca5086d703f2564263ad55914212dae40587d910520342223d2c7253205ba08bc683088e045c553c5d5045a000a47ec5d52ce10ee6292865d05b255fc8cc83b91609045e223868305a2045c47e81b71d460d3c4918aa720c6175426e86c720892a9e32e86830baa000c34c8529089219e40d4951103a123f647e8117088e1a0c16885c9154e175400184dd218231d45b590eb03ea098c8614c758d060b4426e84470b92199c34288090ec2202c3ab8695140a271c2be94bb04f648546e28c750541371622186990cba16ac8a7863f08c631acb6889b498eb53fc8aa85b322c12a9e2238c75154d355e08781091db52a9e22385d50d0614a42e482d1154e43046ab8b6b21d634d40fa4d578cce1a14405875710121a5450289c70afa52ecb109214954f111c2ea86830a522c1435380030b92197416884490cf2355c5538e4b2532151c9d34aa78cf2199c34288090ec2271c13d848f2af20a7a47ec6670d0a202c3ab88fd036e528458d48fd8cce1a144058757088e1a0c16885c9154e175400184dd218223f45b590eb190707d44e4c2631cdd23f650888fd28b62722553c117088e2a9c63ad3171e5a043c0848f411db52a9e34a8aa72a5a55aca954117888e1a0c1688b3918ea06dc1a789c70baa1374363811698eb0b642e485d500062c1426e88dd2182122412381f305ca058c8758f8d208a07ec47d41178b924f4c08b4b6b83f2449a59cc2d9141b14a4385c5d516091b3e0fe8dc4854f148481082a70d9e3bd22cbc3870bb513960fe911e888f1394593844709ca199c342880b0eae52842cb870b086a199c34a949b2d225212385cbe712a2408c61945978d2a58c4b4895570bfe5064a2d897c89873bcc691444789ca2c9c27284c30cce1a1440a877b10121d8440587570d2a485407c8f4d088e243cb1885972aae17fca48897d1a1a0b748f946cf875e14ea2cbcab72a291396333868510161f649a485fd0d2a165c10486cf2a5a13949a98513163e10d45f346cf8b2e0824333868510161fbc97b8b2126a62c7a2cbc6670d0a202c3ec80d1067217f426187ef0eae1a5422486dd0b2e49dc9d3844701f24bdc48786cf141a1c2c4938b7112491c2e409870b031a5404a338b4c941b2d1c5b88b528d9f27345b889ca87730ee429d42098cce1a1440587d9269203443f785fd10121d843ab8695290a528c5b582088987199c342880b0fb21d5ca79868305a2130c3678c83167231d42ff8a0c967311246e4836300f614ec9754a0d8d060b4426186670d0a202c3ec875729e60b64b588c9716761a54b34439780d60e5a261c6670d0a202c3ec875729e61fbc2fe8579269203440db83392c122ce4abf84c3141955fe9f88ef523312ce606883390af217f43338a0d24ee55fc2738b391666200c59a557f94224d4c5074a0d8af217f450684e72afe2cca506ca0f16e22832a79d4f3142e2abcaac8b3aa9e74d24531d4f327fe06fc53142a7a042191c29d8485054e4a62b67caf3246950562899414ad63408425d8ef4ab1731549a98c28954f18042ff8aa6aad7302c5798122931f549436a898e96d717f48be88090d2a199c13d86d329091b3e333868510161d5c4b1945b1675139634a8fad0cce) (ReplayFast.packedGroup 6 0x24ac265869502a6236449889270bfe054c98186650b92524a498c1530d2a54b42ff8b928997054c01f84cb125747bcb3e4927977a129c5e048e9a9962f42265c15307721a54341865311b21e8c40686872a5a199408385d129250ee62fe85ff1785054e0a984cb1656199c343880b0eae0ee240cc687101620343ec88188dab1f643d3859b08e318ac23844cb82a6199c343880b0eae132cb188b2a8997054c61484cb02a60b6434186d5126e24e236ac03f0996054c16c86d50cba23a48f78c370a2e2b747d646d5899600fc0a9852523de58d4333868710161f6461b85171f5a18941d28eca8997054c6148153189a132c34f8931007e054c3418b2b069e06dc49386d51256310a265c153007e47bc49d8d250a2e24c426585d50d9124ee01f91ef02a6145461b84a70997199c343880b0f4e054c01f86831656555ca19833f09ee132c1658ed09263054c614803f23de054c333868710161f6440689311aa2349430183470a2e2062498c153126224e63018c54926300fc8f781531262129c61b49318a2a00fc0a98667124e200c6a494851655249e8f78c36903b4c5c1b08ea1039e207236bc4ab26a51b5625386d683774d649d280f902d9054e49381530376199c34a8683086a175449880031cfe172436a94b52606180454c46d58cce1a5436a860114c209ec54e943f152d24c6493803f02a606ecb1f84350cce30c434a86830baa000c73f89312606180454a49318a1a30ba493c1530376157e341870a863b48447b241bb924e06ec2fe82098c022a6a0ddc03f02a610d48f786670d2a3eb418e86d51892199c0dd8209022d0c7601f8153086a47bc18e8c310abe143461d8e7f185d249e0a986670d0e202c3ab9631164e17f4343880b0fde1f64369c57921065b2c9a4431d807e054c369963f063a1a0c2ea8435000631b42e48e7f13d61a543338927131e180465c943f1555249e34a8aa9190231fc300850d1f591b4e18e8fc702a61a54333803f23de10d434389eb26062024b4786d317f90c76341831d02a61c2e16c84c38a561c2a18ec1530cce3e940db868710161f643ab934929422cea0a9c4c3063a00fc26386950cce1a0c29291ef087258d42b980030a5a150456781530d0e20248c08e1113c5054e8f78152863b24c449384c3007e236433386871012460440587d9101a131c2928439225a15cc29685411c2224e418e8d0d250a32f249cc6531a4250643c38cf2926f197447484390005249e493893185b2130c3418525160a10e426149278986236401f93fd02a71a5429284c70ae615040a98fac924b520ca2946f5868257fa261c4c3007e47bc37a8c31063a534237ad4d10d2a17fcb6144c3807e47bc37a86830986249449396c91257175473f8002924f180454949258d2a17fc18e8fad0a2a30c2261cacf124a130a37ac03f0dea0b648be88090d2a199c34185d5160a142c28f95250bfe2c7c2e491ef0d2a307c6138c210afa1114a5d46f5807e47bc26186f5124b0c7434a86671f5a1b54ae082091a010c7634a831c89871a54a0c8fad2b82082426149218a2a4c0a47ec0992555236e16c8ef291b347bc01f41bb8d2a17f40dd90828deb17f4321c5ff1849119e32194750d7d11962ff8a92885f1ab45be435da30a236218ec5ff0a2e3eb216fcf8b1f22179c7b842cd94d2144c53641bb88ca4c0a08bcb210a262c9206fc6950af2491a056c2d901463b5a01fc117007e02b44a184b7095e12d45db8bd517ca372429086dd2d5e2f1c86a833917e2521c5f640ad807e045c06f80ad131a25c425384391339037e08b84b5095e12dc01f80ad198210e469240ad822e00fc33384a3089214a424095cf165500fe056803f022e037c49d84ab037624da06fc03f015a1a5408b84a301be09d449c85ff094609d449c85291e62248407c93510a225b3c49e40df807e02b408b84a3128211242948f3108fe037c49040ad822e12dc01f80ad176200fc08b81bb88725a32056c117007e12dc29480ad21aa2e42056c117094614a401f84b7096a02b479880f90dba0ce43ac8b9b0253420c97c86631631037e07c833925f102b65f08bb30bfa5a049f4963717c500fe094803f015a199c08b81bb0d0e20543bd8ccb129612ac16689470a4a5a6c06f958f11f50b3621c964a83772514094c03f0252045c25784b518621494333868710121d8425786f48253045c257803f015a199c554868710161d5c63a8b34807f00fc09480ad0cce045c25186830ca614a44928687101620343ab967111b60d7421780f9148e48544958a730f0e249a01fc129022e199c343880b0eae128c2948f3101f200fc90a892e807f00fc4914129815a045c34184b7096a24fc47e8695094609d45788c1321aa142c7d6403f8cce1a1c4058757242a0d3c404876104f640dc01f40ad8cce045c25182cd0d0e20248c0812912b60b7c29280ad125244b4a04893328ae18242e88930815b045c094895b05be199c34388090ec2202c3ab82d904f6528490a9631206e00fc056865d11d2252c4a4895908ce17fc89d40ad8d2a26244be84670bfe3eb201fc03f0d0e202c3f786950ca615e4759908303762004072831d015a369216fc2df12bb24a4253892c85bf199c343880b0eae1a5434192152c620b7c2ff8fad08ce14544c3495b8cce1a1c405875709461a0c294892512b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa5c2c1867b0d3219748498cd30bea1af41ff84f926e6456a9adc4650a924bea5a4d351260619945a452ab8ca64aac40586850c3a567a955c7a725554d6627c85f4a697583c2fa5319a14a3dac7af51879e3a461a6abc64b1aae4e9a958c5d525614c5e08f892586ce0d5c492490d8a522432989d5a114f14c3e8c293d12d8d126633f821f18d61264a9352b188ca1a0c9ed8002a2df0b0418a4e3d85de0c4264dcc9b139932ee8f79587125924de167853a91b74d44aa1952c88cb1a0c23282d9141a236c01f8465091232ea46dc68308ca236c2c185f704260a5c8b78e3d1f81236e34188db08cb4ac401f846505ae1a0c50644658b924c3c49b8cf5256250b42328d2ca61f147c958803f0d3a474a958d2fb25620a5a97dc6831f814806303913aa05f30bc07e894c926f1a0c49b82d7007e0a5c7e0902f24012dce2948b728417509416c820b042608fa97cc4a710cd45be16b82970cba34a490048678cce219caac4b7996a612c45a04b49969212c45bc47ff8ffe45ba97bc6ad048d38f671e83271e2938f671e8f14a59f06f41a752b19cfe4802955d65b0fa526463408651055a05324bac991198a12bc4ba5287a1e6278a92ac5a5245148068cf8f14a3f712ac9d251ab895e4d4a8aec6030c0a29f28aac6030c0a26ca893cc250c0e2a6a4ecc6630d264c04981880b137620fc30189b288cb51744ec8464937726ec3038a2ea23f46bc74551038d36580a87ec9b90a2626d286fc2db257d435601180250b253dae8528f6b03f23dfa7aad4db0bb508d611a961b2b1d329eb0d8232954b12d46534a2d9eaa28b250ac679154a39ba508ca17141e28549aa8a10900727f4500880313f534b6696952c954b3b4455286bca18710c42ed504f837e5202696cd2d26054116257894ea04707e414e4be5837e2ec25e3cbed17aa2f949aa8bc69f4f562c61b4d09868e34227c5ce6f1ee30bc417994da9eab143428a8a2a9d9f4ebc84b4ec99d9e3b42750d58d1d4201da5dacbb51d911a4632a8690866b0cd42d5808b1db53b4676886be9e0b123c35e41f783ee1afa77ac69518bd3bce91b86be9dcb09842c7c5f70bf2163c1ed45558aaa3632768cdfb0d793a86b6a82be99975264665480f93d602343a8880f005938f679b83db0d8603149df4dc584c217da6a9c61f176135462bb85b69a5b199433394929a5719e473f8ac395861af2691cbd10a2e2f0a690c5131891342e600851317f933be28b8c3099d7180c3514ce998a2502c6004ce58c0618145654cd1a9ba18245c2882c999734343038afa9973596466c4cad8caa4d6a650c51729d52e3e7f38c27171d25a64b4920112dd321e6ff848f19c9320630e925498eb52341a1888c98d32e4c16e8bfa98cf5aa463143378c9e0cda474cfad11d120f63ea883d22161f749434c278b1e17d25f1c66b0d6e4ac44174bc1a6324c4c6a94bbf8d2656fa5dbcbbf0c0618145634bb5976a2edc6964bbf95b2181c675488d98762ff416e8b9490d322344348864976f0cfc1a18d0a976b0d041a18cf097671814a5445198d3a14625d8c65528fd2e3e1c48fe7018e576a5bec69718892d1eac486869673348c19f8d0092db0d041a18ce885bf0b7c8fa496b92d625d4298896c82cf05cc0ab81669613472c70980291ce52c1ea32802907c12476b258adf095a2472559c02906dd2aa6a998312950b14a42958368950737a43834a798b0e16aa511c1ab19a510262938408927f4db449f4a1f9ed60e347b449f3a44e334c2ed49eb8bee17e4047875093c7278c9878f6303fa42e24f1d0df2b5e42a24f0c95b08461af24cec05506dd01b6126806c85bf26740fe82de933b440cace912a931f263c7b7406d81aa07f413b934b00d9263e87c838f21f926367d393488333034c0cc498789460e4c1c88e8103fe432219bc64d066d24fe49f914e92e301ac057495b818e4b3a4a1c655144524fe7c6838f22a924ee39782049273195c3ea87dd0686166c315910a926350e47aa492b9c523f9c9e745498a9238f2493c69d0a3e4d02492cedb23f5132e1b3810f1e91130e827858b1d5d0ee6350949d29ba0eecaef43a587aa2d320a9c1ff24f104a66398347190100fe0a9803f173d04762a08e5d08a2249201fc4c3007e047434184c70a4a10e48968002823b054c5cd84c3086a00fc0a984c3074a04a4263811d177e597208ec50b023904a63ac8f4d0dba03e419c8128874b054c26184cb086a149421c83b90d2a194c89d93032a5a1f5430f84a3176a1f748968bd9074a2f2a265c153098610d41dc86950ca656e44059301099623669cf935089971d6458c44c391b2130c2658153124e2e542898b98924f054c01f8361021a3d245cb850d1731236626186a102a600fc46c892723de5accb4a96cd282a4092493c8d909861a840a9803f23de5accb668579282a588a46cc4c30d42132c0a9803f0d0623648f796b32d2a4b6c4f948d9a3de1a2c40587ef0fb21a84b5985792c46157eb6580d08987249c46c84cb02a61a5434184c30abe2a0c300952d2606041c33285cd2925130e46c892702a61a5434184c3125654b49818107094e1734acc492b82a62782261c2d9124e132c34184c2924f23640a986950d06249c47496950bfa3ea44f9492791b2132c0a986950ca61a2c40587d30bfa2a145898bd12c3246aa265c153007e) (q (ReplayFast.packedGroup 6 0x24b65b88e21168524a61d185af242e1a6c9758929169e2d4c253820b0f9e2d42494c3a309961a6c9758d6b042616bc9b79425242e4c0440987d110221e4c405879d0fb2198c4e1904905ca24b49aa89bb139e24a45a184b5139717441d99286925b2d848d5892c938701c44dac95b1c4516be6b582d50b5e01c413089b185da10b447e47b3a602202c3f787d910220b546b587c70bd6081c3048ea90f662d4c5a88b570f9e17445bc47b396e20ef45a285d116dd1c961de8850872f0cfc1cb45af8a4a0b543418d6b1d0a443c16d878f059e3b1466644cb82f62c9a1d1c17b0e4a16bc1d18ccb1e9e4b6c4e143a382f61c942d78ccb13ba2d74a9a84cb16fe14541d18d532605132e2d784cb16ba29dc4ee87250f6602a449989b108722d324d8c341096e57a23d9c7b31e9e2a8a3d9c9dd16d229dc5ae834724621f7c3d686d5095e479416089328dab145c1a3927f26a516be39286d50f66553c549817b1362553c2d78b39137116be0bd865f05ae14a4506930110161f640e085af0b4603e419c938e9363553c32f852105ae283454982d70a42553c32f930110161f644da843913622dc47a189be936b4c0440581c1273e16ba3d9c6d50e4a26d43d986052602202c3498653176614a416b8acc8f671c9436a89b50cbe4c0440587d90a420b5c3d989f513991ece16b85210cbe4c0440587d915c210e43d989ca95c30b5c29089b5159b197c980880b0fb227d69738af0936b4c0440686930ca6299c30189b5236229b24ddc603213e26ea4daca670cbe4c0440587d90a420b5c21c8a650f672dc457846d589964c0440586930e4a05ec36a954f0f6611944da47b3aa9e43043018a928dab27d436a930110165704349883e8dab27d43d986d494872d5c1a38b648f674c0440587d90c0a06fc3d993d90d2620fc2e896a493eb198c5338a6926a612bc82489088e4b05ec3928c5893b334bc4d0968b299d1c960bd86930cc62a6c8938b27260659840bd87252602202c3ab880d02f6194c4ec8a2f0f0e287452149d9837a219e9cf82928e4b449cb48913a8aaf1a0c2ed44cb8aae1c940bd865310ce132c2328b550d264c044058c9b0d2626e44d996c31355132e0bd87250aae219c2658ccb2a6a27647a78b2e93b30e8cb418db514ed132e0bd87250aae219c32f86630996553ca6b8b2b05ae24ae2948f42899705ec392855710ce4c04405875709961a4c49595d514cd24ae0bd87250aae219c980880b0eae132c3318693124224aa4ddc51509625a741a08b710a620fbc856839492572f9c8128a6c90cf219c5a48b5490cf3364980880b0eae219c4dd8acc90cf4c0440587570cc61a4c433860712422f9c5bb94a117c1219e57685150cbe14a47c6913a8aaf1c940bd855708ca2d54349930113b2202c4da8e47139a274c9aa89ce8aaf1c940bd855719b2219c92a892b1a0e2f2c97c8b5c92570d1c9aa923116fe2fa4b4b87e090cf2bd4569935515c1155e0bd87250aae4c04405875712564c0440587570aae2a6c90089ba8e4b219c0bd966301521b5451f89c314b228cc4fa89dd068e1c9451cd21d26491b5623286932602202c3ec82d70a4a27644da954f139e27348e68517068e388436a8b2b05163d0a4dac9b3135226d428b950493b328bc51c851713b1219e4338d230d064554a9a92ab059e394443652ab8152219a8aacd2302f633665c18bef259e2bea433cd2302f6219c66c9155246249541a38f4f16b933665468ad315c2199c9a984ab08722b12433cb8317de2bec6978867095610e466c52559e9e2da28aac7dd10221a1c7a793f2a21b0d1c1a096148f671f6472387b30b45348eb328d229f1b0b5c5064d2382f64c0440587d91f1a348caa7923108721ece3d995eb169d1eceb1687b29a474c0440587571376181c89d89bb0a2e348caac8b629f1b4c0440587571f1a132c86050d7868e168a860d2db227629a428b8a669f1b2b645668517224e44ea6c4c69b10d9326eaa78bb39936274a5aac9c314b23d3c4ee4b49949228bc59cc51513b12bc67a18b2a941b3d0c56749bb96aa55645e1496d89625a72495c4cb2275249e34193e72a9e54f2392c9c314b2528c4ee45bf9d1a3b4c0fc8e62835f06bc2fb4557abce4a74ae044cb8c0a457430184ca8a0b1a0c03885db07660edc93189e28997133c533448992da2ce2232d155137510be045808f0a090ffea558bb329290d9616b8d28866b0b6449342af8a2e12ac19f92aa82f717242ea83ff08ca589c33d869926b64ac43419093055e0b6497584892c920cd42d5858506ca0b4c0bd81850aae23f21b2c09905b2091c04f811300590cd634c92eb023625cc34c92eb09120b64111867b052a1654b24811b09ba151c1698f8d2b2a430487580350442435c88681c90e4a3622157c3ff08ca589c33d935b0d060abc5068335285a0d942d5842f1aae03e41ae88691692132a1b2c4652c4e0abc9ad86990b7e24ac1b2931692570d9c1ab962707fe4d6c23284cb2d761a6492a45bfa3de0aba265c869261d0cd6605918509963b6c19a94f906ae5aea157c3ff26b6589c232865d0d064db44b984dd12560abc2d5864b0c9a161434c940f0b7e49b42968af0855f1a0c4b98339055d24ae341935b26da1374495962695e333d434596c9102611d4578536d82361192157c68b055e5b221ffc4652c4e) (ReplayFast.packedGroup 6 0x28c295915f1d0a1e3c92e414387ce46541ca83e7232e01c40c48d8d05ae14ac97280c50d0626d452889b919662a0c2ca81d3151217442d7807909e216fc82a802b24ea1abc18a8143125116fe16b83150286278a282c1c116550f5e31e941a872b0b5c1f386830a5626d452889b919662a0c2ca81d3109a2a24038923706060c5413185d124f616bc1fb83d70b7e18cc2e3837509e20e5450a95350cce296c77c43958cc64c0440588110fb21e4c1ca834313be1414a6b8b2a89e316545aa84f1281916fe35790f124864a4a1ebc12503a60b5c18283650c7618cc0da85c7151a16fc71d8a6d07ae2d52546cec502aa0e1c01649b987ce1a0c2ca90c289e31ee43d38add0b2a2d544ff89fd0a1e13c441f89b89507042cb084a778d06245c7a7895d92ba12bc25a8b60936b01c41f39195276e2a246e289b494db398c7468e3b1b4600d466e454b8a963ca252aca9513b22a5a528c43507cd2926015941c924f2a948228c30800f267c86880068b5f1a0c49396848aa735dc9dd816887cf1a0c2ca85af0416290c899807105e20bcc2a983e7295a593c2f5c1a50441154e2a985ea8b5f1a0c2ca85af0416290c9ea87c700e232748878b11059d285650a8b188b5f29541058071036e0b6c52485af0b2a198c980880b10121f643b09349165656a45e34a4994a201c416d820b036e29542ca82d70a4a47acad6843901220fdc5248a5b101648145e5967f2b55296e3ec875726922fd4a508b2a949333342518a4894ab1654528892d94aa082a2d7c5af125929569ea82d70b22075c04f8053155127764ee8d0e94a316545214a4d9e9e2a52524c6630b2a3e9cb6090829487074c1054a3f8c0a298251dcbe92cee12c46e48bba946f18145f24a318672167a0d7c1f321e606ba517c6550c0a07143a34a159e9e2a32506c4372b4527d663d926a93bf1a0c56a8ad72a7a1f3a4eecd5926aa34c24ecc34323f5274e81990990fad272e325934a93871a4c62c49bb8b123aba4d8c5ad0bb5206673f8a148c3b194c40c861f0c3a45aa4c4c697214d13be25884ee92df574ca9d900292d334043038aec926730f47a48c3089df180c2778341190124b65bf8b6926aa2d72495d5d32982400a490c97d13120cfc4b748e992ee25a246dc6050c06299a46cd3510c3a18a48ff47cb8b2a4432199c64b066511362268fbe8f671954923451ba5de456a0bec25d02f90a6628d82988db30b64a5844578cb232fa217c42f08ad1b5625386d88a970e3c78d42ed82de03a464e420b84164f6c0bd820b0d060bb490b942500e20bcc17894ad07cf3dc433b85da85db152c0bd820b0daa1f2c46c86830cf2479435e82cf0a5a47bc17683e7054e26b49f187b287cf2b3c96d42eda85a2b3c59582ed19ea413c4e889d3139a0f9c4e748d982f61a0c2a586d50f9650b456791e5059e47bc67a880391d254b23e5ce7f04151b560bd820b0d06459c2a98e6f05e60bc42f5c4e91ea9152e116820a874739fc27442ed94da299c9aa8a68854f09ec4ef420b854e05ec10582ed0746152c2f586d5146653a468946d58f962b7496d8a5114b614549a8952d2a3603e4330c4a32c7517ae2948d0d1d9654543e588da8a970e8c10582a70b5e152a1d1c5eb074602a434189b08bd717ac176820b0cc228cc51f8a5b1c421f7c3d6843929e21b52330c5eb054e0e8c34181c10a4a0b546b5936f087226c48878e85242241243c782610df60c0c762933d233117ae176820b054e05ec6868ecb0f96152c46c8511143a350a2a5c2a704160bb40bd8d0d0f963b2c697851713b23eb48248bee85db082c15383a305aa152c17685af0cbe24aa2d7cc2d0b5e28fc9aa8a508b5f180c96d42ed87461a0cb28863705aa35ac74285eb1e42084c17688fc8a97082c0bd8c588a0b07049a48c3684170e8c16a817b0d0635ac9b785af284a027c105865f0a524bac3e38f430c8e18f4322931d2a1205346558027073e171c2ed856503420ecc1d48f08841714141d182a70b5e4c0440587d90cc6082c2a586611005152e980880b0a96198c34986031241152e3ec86930a96308c265c5170995082e1d185af0a0a24b41058cf52a8e307c25387cf184124b61d185af0a0a24b467a9547184524b61d1820ba42e082a2a5cd2529c628da282c3a30b5e0b540bd8505125a197c294854b0f8e3d0c5248a2d120a28bc52a84b50bfe574a496c3a326de141417285af242e35ac0bd8683133231243e78a03187e082ca0189e313961372494cda31da607fc7314505874635ac2d7817b20923a143c7826106062c446248a031866129c46385d10a0919860e093491851132e3019504854f132c1d1817b170627745ae82a716fe4d545b491ef0a9714a432f82d51ad64dbc7a192eb28060b9449642a7899605ec5c18b5d0a4a26ec59589c3126624a48e38b69054e198425d854b23ca39ac8c382eb00e124a69f9892921060d1c5b449b185aa443c74282cf05d626c24e1cb8301522da41a3908320924fca4ddc4cb02f62e0c5ae860307461a0c34d886d16d20d1c28b89bb126612bc96449bb85aa45bc2f5492d95061ce2494d3f3054d1ece5268a3126aa28ea2f5d6510a4a0b548f28071047e0b3c130878f06063b1499e44cb8746132c980880b0fb2204433182d50b5e24a459580d10f6617ac3048a430ba224b45a7923b1681))) (q (ReplayFast.packedGroup 6 0x2141dd950925a2265c6bc843500be156c0be88c89207037403c48f98d4e1a942e98b0490e71a0c439414385ae19740a1487392de4f9a438c52925711fde335829d2cf21fda422c27b05ba57da41fc1df2ab209ac97946e38a2603f4254856908db1d5c3d3846c8cc318242fe89d28c8f06dc105446d851e18bc236458b9eb2130e85a8391217112662e98fc087db1a1c980866519bd0f8e2e485d51fcd0f4602f8087081a4aa21cac24d03f24dc2074c16f02d603a4855429997ce063403ec93727fe2cec0de8aae80f7132403e807b016e006c09141ed8ce23c120d5cad929862d8a086c1ab042219fc8f7803a811b0144123403b811a165414c803b0416015c52485d106d900ee086803b0d060b4c0f682d90cbe4664323853b107e4f2403d41ed835600ec08681ed05320ce4487808d072a1a74975810c872b1a2c40587d901a2204c3e883d10c3a180c24f8c791a062604689818d2c510a6601d938e83db14a4b0f410d835616540468acf007604341ca859503da1a541f185150a222f9c52882992c0255321f1c61d0cc254b21cac3952a3e299a1cacf4f25b626ca0f6cb2b25b623e2086c08d03561654567803b0ba2043419c85a30fba20440f6902512de1a2a0f6c03b1e99043624184a3079d00ee04681ab0a52165408681ed0d4e0b6416b8161159e0e5401d9523079f40948e8403b8cbe084434182d30ba2126494c8595126e23dc36e8be7031a4abc7f18f512102033401d439583da1a9c32f81ab042211dc046847b0b2a042408785d122c60db4a6684c3064a0ae42e341ed8356084408686830b2a02340f682d3072a197c8f343958ba251ba0f6c10f041644cc0e98a4903ae069494785d103da171cb27935f0781084605f803e811b06ac32f808d0d3a112c91f918506c600fc1088eaf079e478a108c08d230a06ac91f803f08960d8c08f858a811b06ac2d6808d0c9615d410894cd251e4ddc19c9039094606ac1ca8605267d0e56251937501a2167caae8b2a842314a421a844f10e20ce416c8873285a0fb45eb408d835614a42ca85ad089210d4108839523c60f8c046844f067244cc99d884487c70d8c32f8eaf085d0e5632f84490b5a16540d58211084e10d404790ff28f2472c1f193a7094600a407c83951f4a197c32882790356165415a923d120508462188363086e01e421383e5132e1ce410883bb21fe490c1f192d11af21cfc3718317082a00f474a83808423053415e80a303a60842481c68b10161f643ab828f165629bc9a4892b14a214345f34887951a57e2422c8730c3a0fb64438f4f25b621121e8c3ed253a28b20d5c1ab0cfe3a2c34d83d112060f649758a3a920716249db85290cbe1124494890318520b6441f4c298cfe124427043d18b124edc74583d10892197c1b189288357489c34d865f089230a495e810f0212489c0d58589276e3a2c016832d28a130a62e88595085e197c34d8589089214a424290d1133e19f4144865097eb16cc70f470183a617540d28d810e02074c737800292d333944b4435b86b6000a5f4c657297d2f9617d814c870b0e1433e8fb68167125c0594bc790161ee44fa4bbfad6e282a5d9cf7922320e3c88a423584d608d25bcc98716f20e347be4ab380362aca5bfc2e5048d2de67b590b496ef498c8ef4b7180b6017c7c44b61882e10548ab4b55a1ce104c876407580ea563490c82be8b0f161c0e685aa96a7196c34c919a969312ec36e8449235249b25a2c6090c022efa59cc58326712c662d28d5696232cec0c6892e95db195c32c8b6295c31954afa4ad7867249f2566c1c51b612a963498aa2951b07040df8a64950707049d14a6d85b23fb2531c1c12901296e885862b17ad295616a8e3c92132cac0e088f8859b16545f38513059a06fc48442cda1fa07041664a51ab8e54a40df8a6a8b4319542d04909838a273a2d0c3430b4123e659581c5137d23de47c88f703822422278c4bd09e20d7e087835f274d28ee2c485f5235e138250ac4d123f1277e1a18b4e921b12b498848898caa145c68446278c0a189a41ec2d71505166e444859a8c4f07145d845a1907a18943138e2d0b412226313890d0fbd221e444850d110d23e60e288f893771954816496f997612d4ac2492b925625ba4dcc60529d926d65bf851316d124de2ca8a6292531a6c4dd4215842a0f9a486c7ad28bd159617b962489ab13542b2835f0c9655d48bd483f813e24323c9c343068231ba39ec6490c76597a396c019004a0dbc22745eb8d7e1af40c496248b5f520459544f1ac0a3c92217c42f017e00fc2ca80a305b214ac34d85911f4a4bac9ea81d702de042c2d7442f886e10c4217807d0d0602fc16884350b2a00fc2f584f1101627cc0d581d31c9626b472389c6885f47bc05f803f0b2a1a0c21885db0b124ce421785eb8e7a3b244f9442f95d610c42ca83f7086a13c440587a7085e20fc52a45bf819e1caa2d7c2d920c605ba217d36b1e9e534cafe8b6087cf147c581842e817f16bc05f83e70d0637248f782d70b7e2a246ee8077126d16fe08796108b5f02fc32f83e705ae050e29590f6817f0f9c0a180bf07f60b5c29583d724ba17ac7d240bf82860f9c16b8683062a0b3c03885af0b7e02fc04e8135275916fe39692328b5f0b5c18a852b2be513c6980868b0d0e199c51d4395949247da0a1c3e70286) (q (ReplayFast.packedGroup 6 0xace06584190266128c52383db0056007c9c441338752032c04992ed21ce11ec875847d00aa02cc73a8e79118e34d494490e90d5e42dc7fa825300f23d92065c0931cea39e41f280cb089a04cc873841b26ae10141ac805508ee0d847fa91c31bba0b646ec8079214602cc7b290d91c9606c611787fe8267032c9ab80cb21d602cc20283f91fea43a40d8813309c506c61298f6481970f9422d847b21ca05047b2907d019606c2129c391063e103498a91008363034c01b80b300de1b843c095dd0263124487340b3816641f2096c223044e08bc86987012145044607395b2817b1c2409840b381663d9409292de816704b48758491016604b4875848f024e40d409282b30222061406180bd21da05dc07380d32b66018492790e521c641745aa90e701ce016c73a8e790916124c0d88ff5009a094c881955082230acc09690eb091e02cc093903501ce049473a8e7909165afc0888ff5011201349e18edb2bca12f4a2785da822341745aa90e721da05dc069803101ce020c02d80932b660b34872882510464a9408890e8856704b4875848f16aa43b40bb8127206a034c09281591fea439c0738031056643a4ad982cd21ca347c1f48e94856702040bf80e700b6024cad982cd21ca20949528111a552092494440b3825a43ac2478127206a039c09281111fea02cc15b82cd0922439c5aa90ed02ee034c15942cd81ce56cc03080ca816704447fa8061025a43ac24790ed02ee049c81a80e701a604946d4849121ce2d5405982b3856606c6871808100b60b34412411180c204b4875848f21da05dc093903501ce034c02d8111030a05fc82e849116aa439c04190e3009a022412981b1005a0c5c1bf80931cea39e41c5924f1b3a10144b74253a1ce020c86994a51c72185497f801300224a94996907f06f2088c6ce924e82230134044848f01ce049412982b7155e1244871815902220c5c8738b5520ba11ec041924f06ff0de4166d2a52552097487742b3ab66439205ac49b21cd024e04990ee816756cc9274093812643ac1d3907d02ee036c7fa80dd1eca105c86c809321d602cc02d9295254a02d4065c491249d02d6248837f21cd024e06580dd01b63fd483e80b321ca3d9401883932ada02d437086ed21b202e43b8809321a6088c84b41d589fa48ca05ac60b0dc102ce86c825101ba3d9402d80db1fea00c4040907d019639d473c82cd21ce10540ea90eb072255b436f86e124be1d343cb86ed21c605dc0b990ed20ba0f3c07780dd016a127472b8681056e02cc159449d81de02d424e849706f20c5c8fb460b8dda43641e7c60b2145075683e81d502ee0e9e24790ec83ab0b34873841521b2094406e8f6500b6036c7fa8031010241f406580b7252a4c7c6ef86ed03aa49e4a47812504a640d408f95b283ab0e9c06e8f6501b63fd4018907d0196392c2d48057079e4eac0ea43cf86da3eec1f2938520690b36248849b01ba3d9483e90eb025a4364128805b01b63fd404080cb21da158c20b8177120d094e83e8f65024e48d481a42158ce250ac6fd86be822f2f3c73f8bcf022e3f04614821517ee094c16685131875085608b8fc1042a0f4c74590c2859b3144129c3cf1936198ca6b895c822f173c2e982cd185208541e783e504a6342c08b8c3d12ba15dc9ec8af90c3126d6a7293d891f309ac0de86a1101620543a1875715da08e2129c25319762f3c34e83cf0a16474caf38f4f2b81094e65d8683179e0b5c1e78223136a094c6668d2903a60b3472685d1058223e426e8e62859b0f3c11182cd17ce144c0d54253997602fc5e7869d05ae094c4ae49b59852333465d8cd919ba4f6cb5a929d1369337665d80bf12b933668cb8bcf232a333465d93392602202c40487ef230233645958b632d59336635092db12b933365e7869d0a16474a65fd20f27b132ee28582d7179e1a748048c9a987b30d42898c4a9853280428989fc97ef30dc2898c4c861f4994187495d9a4230ca1e7c2151852326c65d8bf7187a028c217895d197e1a8481283cf2bf925764ae8cbf836e3e924aec6a1204a046c4ae43cf8d16462c1e74cbb9852326c5fb8c3d0d42045c56bd2db14010f3e35085a315ae0f3a61ecc3d0e16312261ec5131879326e61c8513189d320684980c898f7173400144598d1a44d20aac15508b23a7a63cc6752cd930f63858c32842b5aac6778c22813f0b64123823f013e0852614c65b0a1630a461e922f0d3a2f3a61ecd2926d530a616c8bf7952a144c54c4b638a161a8486d8ff095f31f843af8aedaad20a4c13f826b0ef61cd4ac79309040a049c0ba814b0a264ad2179c2f325752abeb5d8d9082cf059c37b470b8ba61c2a392d2110e4911c63d68470951b149416b936f23d656b2537c6932a1924260698906910f2424942888694af03f4a028fa29477174c1ea4a2d8cda19a45fb49d38ba60da24cbc4fd1e6d208e18d83e910462606b0b809492df03148cc8440926f1954576492b810a38221bfc82506fe454c2d990e491f325744cc8f4f122d1c5605d843707b50af68c482bd230654c453a42bd94ae460c57c41ef803e00ac34d890303de0af40a68cab252623e452442bd8e0e1a9c34e86450c7a1a6434d83bb239635e419182bd132e171c0a785b3062631720f7c69d0d321a6c98e81f320aa07bc38a85ad029e053439c84190186) (ReplayFast.packedGroup 6 0x39d473c90d9076e35cc851819f209a08a43a08ff50df200341f280510881012e07690ed074e43ac0258097872202d2025c021206a00cc87681890126107482d90d3074e43acab686e10dda012c0a08ff480971b7c39b81890126107482d90d3000e02246ce834b044647d4124820c808b033c069831d1fe9001e055804b1fea41f40109035008a43940208007016602941f280cb1eca493c04b40ab8922001a025c3fd0095023e0418173121101468cc80d8809741f400380931cea02941ce8eef235e0f040ae8518808b04b4003c00721ca41f4010903521d6011482e80e1016636943828162800f012c0038ff4808b04cc0258ff5022a43b41fe841921d6023c1dd8b0320fa02ac1ee80451eca034c0284045808a03642c8802c8157158c010903501660c5c193832d21ca439c234838d015504ce0258ff5022a43b41fe841921d6008481a80b3258646bc1ed90e521ce0c5c83e8469071a214a08ac3fd09fa060c4cb80292411012e83e804b21da04540ea905c822b41f4010903521d603840b981630e0a351c09990e50e32467c934811480970eec1298021206a00e487580b30126033c0bb85630e56064c1f2804b0e3643949528d3d21ce0e840ed42539eca033402841db883e46bca0884408337376c7fa4051a1d243ac01090351eca00cc0598093083201440cd8441071601bc36f925f0752024c87590e51a7a0e7c873419b804240d401980b307ca0ff41fc8ff521ca0e4c04b40519eca01442ae90eb004240d401980b321ca0e4c23487b482a3008481a80330166106420d90e920e6439a028cf6500a2428c0598093086a436472590ef01aa0944aa586e70ea64acc1398ff504464372028c05b0752157401080b3012639d473c80570b5210b421a90d900a20da48b1836d133e379c87786af04a245ec19390e7216e120420a93950ade41f487681771211041e851822f21b1014620184410a420da2003c00700424e0c010810700a2100419385d506e1001e049840121ba0b641d68f97000e12fc23c8b04825b12441fc80a520f9041e9c18f96819704ec86740a5a1ce10640498e751cf2032c0968f65076a33b422090ed020e3fd402280a4825b032c069812d0dca1c7420c809302a20ecc2204151816615742b7819302ee43b2096c0d3004240d401980610166523c037924f064e467c27f8e611c95032e010903501664174070817301963d9401980d303361c6c38c8ddf24d201bc0a8812d249d066e0658f6501a6008481a803320ba05cc20c80b30126064c2ae8441071601bc6ef81628197417420c802101260ed4220857101963fd402295ba8267008481a80e1016643ac0998da51eca012c8724163804240d438881da80970c9c02583ab272104ce010903501a633fc38190ed21ca126c8cf90e709be0e44512412d89be467a083c55d20fa0204209805f0166024c0bb80cf120e09240bf92888197008481a855d016641f496a8dad0e31013601b956c804339e473a802101963fd4049804d014a032c7fa802102c239d473c8522814b466405240eda34a3d92065c10720ba056c83e80ed1eca032c8728055004239d473c812d270e43aa096c0cd0aba02cc049812d0266439c1c891010dc21b94376871d032633fc0ba90ed21c6107496590d302831dc486c41338a4a0e649038b051bcd04b601880cd1cea39e41f28095235a1bc4876871d19fd041e83e80ed1eca00c406680cb21ca0154010855d01664b5438d87191bbe1bb4880809507160f9408390eb0722439c8d485c91bcd041e09b8fb481db024c30b40eba1de094486c40cb8196033c83e40cb819643ac010855d0166024c09b848f21da185c7b2907d02ee064c38d8ddf059a4402065c09301d6032c82e80210aba02cc1c991010dca1c7496a907c81d700840498e751cf2056c83e86171eca209c8d690ec8197185c7b24097a202033470b402180420e2c05980971fea0edc7b290d9025a201a04bce751cf20b9a01ec2490191008683e803d012e39e40a08f6501a600840b081632011008601090e5012e05047b28037007a02cc0498ff5019602543778ddf2202493c2e783c11fce4e5a065c09307ca0fa44638d35251243a201ec097007a4cba04bc02121ca43ac0658f650726025c01e911712e6046c66b4097807a445c87593e701f200f40109117019643948758f65072639dc04b80eb2a7a180407682970e0227ca076c6c919c103ae01090e521d6032c7b28393007a445c4b9822305b23d940598b05100e5a9c7fa409792e6045cad8811b020d008601080e7007a4cdc266906c8043008487390eb012e3d9407580b3080a0fe47fa825321d103ae01090e7072200f40498733064e43a468f878d0e3a41f467f96b921d9025e02a809300f1008601e8055064a365404b8023004217249624097812e00f402a8d950b4a03b407580551b2a0c941b58e751cf259d4770867306b5025e01e80551b2a0c941b58093005a01e4387819b0b2a428c1f290d91c96025c2028ff48197024c6de403d8166024c065813321ca0acc874831b007a0f0422096b921da5b7c15b8141249e1304a07896a856f43b4873845b016643ac1c6885320f900f609982b321d20e2c872831b08b602cc9f481631fea00f41f483490efe1e1492f86e91a3e440487383a11ec90ace06580930832110415984bd21d5)))) (q (q (ReplayFast.packedGroup 6 0x66c0cf85d9189d067e0cf85d10335067e6258665164a066c0dd85d5033e31220ddc68710161d5c592819b051a18b40dd85d5189106ee0cd93b10862308a0cdca0104a606ec625820304a6313c0cd81bb189619940ed8c31164a51dc10641db964a06dc0ed818f0e1605ec2e98c4e83b7349c54c419b831e22ac1298c4f033606dc58c81728337066c48782530006063a0cdc253189e304c50081db033606ec625818f15320a24135929718010a26332868510224a2c102806b041909ce293881c837717240c7419b84a6313c0ed818f1732199c342880b0eae06ec6258581033605ca0ddc2530375080e1018b2484d31a347bd41db83b6313c129c5d3031d076e60984b723de253a0ddcb25040628020c7cc49031e313c0ed81bb041b046c4a741bb83763124592818f189e3d3c54c820d11ba3142106ca010376304c6248b25031e313c25b868b10161e9c12985270fb207049c9944101f218b42cf833926f1063e0dd818f0419094e6188117068624320c7cf271892063c5928a0103820b0c12981d31ca23f0a129c2d501460c3a106c5cf1826312459281bb031e3004500820d18a235744a7806b04be2d4c54c420d9896083429395ef04a5097e0e0826b1c8e24ea129c5772c261d2a106c6930cb630c408b8343128626e46268a990d36466a0ddca01164a06ec5cc8c13189208a461141bb84a608346278c131892308c1a08b25140207040dd91f905864fb4251894f14ae361461841bb9846180c1a08c510382168c3ee86930caa30043ea8b890d3a06ea129c20d189e304c6248c230682180c592869904a63ecc6008a01037707042d187e10e6a1d7c14981bb1aba253a0ddc06b01fa0814618826b0a5206ea129cc131892308c5928b99140208a61a0860303824d94267420d98462c94624860315ad080e1018c4f1732077c165803f069e001c0e08a231891080e6278b9904064b3c54c4203989e2e640ef866711be4a8cac841db964a304c32a85951732199c108842f18464d743438603055e0d0407c880d18624ecc30e878718962e24499867d0b1253e4868899f0511063e5008b25085e313c2e78c4b0bb2063a0ddd22f1531067e0e08a00833706dca508b24831f2e6433681df2cd607042088c4f03221d8c14e82db23be063a0c8c757099d063e6098b9903be0b6c6748b252cd607040c79071058e253c03594130405063e5928a991f8a133a0b9cf2d02f5058ea26909e82b349f42258f4902b23a7a0aad1290fc64d1a0a8c5d3154d05062c285aa8267181c3d1413189ca3e12096c6810ff504568bc89c5135607144f64111aa9a296457d81bd1705041e09b811081db0af4726403d91ee00f2075c18f0ad503862228bc681b3112c0aa933906c61d4205ad0930aca4afa059c1df000d02ae22281ba814b3e440fe912a812f2e2c7c840938d8e2dfa037d177047d01460bd81b7069d013632c825e809709ac16e9304808b173c5bb4041872646a4859403d923224bc0de8904804336d42d7400d8c5257c2004c6651459001e83e800902ee001c8748021206a02cc00690e5008203ac01e804507160ed41ce8f6521ce034c0378ddf07a1011601e800d21ca001c8748021206a01147fa83e9270a1bb40258130808b00f4006804d21ce01149e5924e809b124401e404581d600240bb800721d201149de83d0809703ac00390e90012103c0bb808700be011498f403d800e43a400690e50012008481a90eb007a417404b800d21ca00248758021206a11a42b180b300a21ec4025838b0971012e87580510f62008481a800721d2002400690e5010e103c0bb80eb00963d942348563063602cc0498e751cf214e425c87c3071a1bf487383c307ca0fa40264051800e43a400487c10a7101361e080511fe900f607084eb1a8e4e0468a400da34a3d94006905d011605fc01e90eb009a025e26f9232807b034c02d800721d200242078177010e02cc049856302a200f4484404d8922439c075800721d20c7c8d28f6501a6016c004840f02ee021c1e8931f0dfe4a9437e87c907020f2429f860921dd00367b280d3004240d402d800721d200242078177010e02cc27583551a2a49cc30685e50e2e064413490d8801343b400390e90012103405a4009a1de00348718175074e43ac00390e9010e008481a825d001243940268ff50072033c04b80ed00b602aa04bc3a721d643b405280971ec902960268ff5004240d4067800d21c609740ba90ed000e43a4043849b21ce017c98f86ed1ae6041c393404d8012439487680931cea39e4052838b083a3674202804c814b0034871825d02ea0e9c875800721d2021c0109035014a3d9402d803301a602ae915956c814b002487290ed012639d473c841d1b3a10141d5804d85b246b42204009801a438c12e8175074e43ac00390e9010e008481a80b3067211a40258f65009a002402f90e701563fd405284830742232a055c3e9029502961c59210809b001c8748087074e43ac00690e302ea09740258f65009a033c0cd404d800e43a40ba825d01663a9438b879921b1012e02d839301a648ac026400d874e43ac876800721d2024c0c4841d20b6434c02590e5063600347b2805b0726034c02686df1bbe1df4877892b103e05cc26f923320b90036877804b21da0624049841d20b6001c87490d30bce439401090350126) (q (ReplayFast.packedGroup 6 0xcbc2d581d105b2542c2fa84668bcb02d4284c329116e142445485e50c1617242e98f41022e49342ea860d2d2622cc45294df0d16180440580ab10c118367a08117249a0ca434c93e72a5a515442d460b8ba622ea2f2d24d0652174c2e48359116622ec45b88a10cca56da2e1c6a30ebe0a4c50481bd154116be2bb8a3688a737b46f786ae81d319f422940698a564a6407480690ed103a617280e880d30b94368806902d5168e51c94a28b0348749a3408d811a0dba2b6c4ad14ad07be02e911c81e3168c03885cf0bb207bc33991f901e227841c440f18bb2173c2b680f088ab09ec33682c78ec20a82078c65b05ae3d0c2e98673222e0b1c8fc94c7024611540788c0b23ae1604328456da3f2445c33982d7058e531c91a812308aa12842b692d683df19cc88b82c723f2196c0f78fb92cf5168e32d8fc31e4e14ac1b291970b03445c8fc863d05ae0b1c5848553029915c63528447118115be123804925e115ae27689028acb4f548314539931e287c1c9839121e9149e75a919c8a4307fc85f44f188923eda10ad1df1dca0852272d40f2a3112e6346841e893b07e47ae449384f6581c16e930703f21fda241c4e32532120a243c68d1c9511f61a18a5688ef1a8c34884758ebe4f1a234d349165511367409360878309ac035818d040a1cc4984439f82ee105c079437f88d2254c23b847d06fe256433483c109460e7c0cf844d129a14c435a84751065113622689490a56254c23e837f12b219a434983710d3a48bc491890b0cb212044a88451167225543008b4527ca14b43f9850107765272240c5770c4d11f61e0839f06e212fc08b447792a611344a4839f033e0dfc4ac883b0c12255423b81170a1a03644a64477889a11dc3e687d906e2254c1bf89590c1225542e989510d3611344a4865b11f64f648cd890a88ef25241bf895912a618244aa84770782128c1cf84798ace067a23bc39f033e0dfc4ac852d0a623d144a6444d92a60f04251839f033e0dc428a8479128e174c4a89283213e0eec3ef844d08ed11e62ec837088ef0f041b884bf12960e7c0cf837f12b213244a395212d3e25321e0c3710b9e254c2e989510aee248c47d81c1073e067c1bf89590d260e744a4852b07821a8408b850d206625343f08f610ebe4f821e0c37f12b21a4c1b8865b14c628dc4aa847112150e7e1b885d9073d0e9e1e08370873f10d4491894706e2196c4a4839f02a225441a083a70a16145c288894b129a11c4808890b01f24d9a1d3c949128e05444a8834112460dfc4ac869306e226e41e0439f929225541cf837f12b20dc41a0951b01a2145c28887d7129625348c087ed08960ee41d3437f86fe08b40cf437f86e219c41bf895508d2254c35f85d305b6254447d84771e4e2d4c4a283c9121511de1b8942b0a5a174c2ec8947129239fc438894d2732252a238c2d91e850dfe234837f12a511a62e78370889b1f44296969c86ff11a44a6850d06e2174c1b88951089a25246d0837f129511a61b886990a3e500416d922f12164adc8f285d311f625141e48950889b0dc45a9890b2992248a1d3c5cf12a50dc61d3837112a2014400143a786e217544a8439f82a225421b8c95700a22564491954f12164c0440587a70eae0dc41cf86a1074e252c21683430862251a216d61927f50e9e4ab8371073e17f44aa869b00a22564491954f12160b6441d8dc9204203644a3819f129a12c43e7439f92ae0e9c491437192ae248c4a48603074d01464ab892300a225441cf8370883f14948964411a81e569464043719e9e226c48588dd129101464ab892300a20dc40bd81b7101a47649464371901a1a1c34586650946254c13a85cd129612ac4a3405192ae248c208805102a224d413d866706e2252c49386852662202c0db81430f4e00fc59c82972b9225321b8d5cd06e101462088935124601444ab441192ae248c208894d0a8a067c20f894902f614540db83351216181c46c8ec101f2128c7b08926883f10444a6883b15e6424cb1244118cf220ec84985eb12ae17244a986650d0e202c3d38151033e143434b86990ca62524099890b02a24bac4a589270baa4e9419f8946880315dc26781c124490f6e13581bf197d0f3e2ec86711cde1af42b6925104c23b421e4c9b52b1d0f0e161853a8783251c1e085250cb616542e7891b11f6074c47b86732bc6131448f92df0d2619a437d83c3086a244495c836906823d744c390ca8787246c2ca8fe7083639748d38389122a10d436e832f07fe244c13c844513750f061e085210b2a10d495c43c18cb64664292843505b216544a3897706d2111c39f43b583820a4c3a584710eb90eb616b900887570e7c49143a7a5b623ea1d0c5d318290e7e0e088fa873b180c28a8fa887331f640e08b80872f12cc2568c3086ff1764438437186c2121c25e937c86d7463c90a40df8caa037a1aec6672b51012e335804a8277459c506407b827601ea187c511061d0b9e06282e686b7143c71242739e8209ca1acc35d022d0cb6196841f0d9a170a1a5c0491d41054e01a8152869319549a6431d89660e5a18dc2d71551037e2fe80de862f0b6447e430f8bfe57b2173c0c72b250b361c5891c856f054460a42b38bfa1b4a144c0a31519094e1618a5481571e9c3dc80aa841b49dc6184203822e44ea0edc44909e106ee9bf920c833f) (ReplayFast.packedGroup 6 0x21c04191dd067e13244404387810e020c75387bb0f5246dc41c41eb83d622e2106d3ed124507ae16b8fec83c312fc0784129831a3db2075c09f069603ac3018385013e080c0948abf06824ecc0868aee825303ac101859507ee145427740eb870a10bc549834b013f067c1069355040616541fb820d06861b5431584a70d16202c3ec859f025220543bd88130fa2045c07588090ec21114317842f070a2a4c5c981e1013e0e1c616409f885e08443b6950f0a6a58e48e7852d25b2164404f88d683c31b54253868b101620243b0862f0c4210bc81b8b1f0322227c150838703c230b40f5950e841b080c217820d19622ef4258917d10162ef45a781911451083610682030b2a0fda106c11709dd04a608b8203085e084405f868318da04a41068c6f174a180c37a866727661a14642880b0f3a540c1f7420d885e02fc9aa8bfa8253080c05f868318da045c2178c73025230c430192c884070e1c1ca820d040617441dc42038c06521c1a3820318750ee610683b9072a0e1c21789dd022e067c1f0935517a50f8630182dd1d064d545b2420d87720e543018387070a47bc1a5852924ee5a1c106961d067203e49d98aff150e246c4228a7087730e5430180bf070a0ee41a592772d0e0ce49d98ab087730e541c380bf0772327c9aa8c8a877302fc1dc8663072a180c2e88c850aee02fc2178595166a139c50843b9822e0e5430180bf068e4eccb3985d119310e5605f842f17f60e1c2178385033e0e548f7834b0a5224445698a7d2c3a299c07c8844872b067c1c3842f070a045c2e883951796343ca53880b0eae2d742678a32872b10bc5498c1f085e2e4c10884a72ca6164478188092302384429a852d10261f4483582dd0d7620543bd8761085e03acb1c8251013e33e446b88d5245a077c14d409f85b2147c04f91eb07cd0e1e05f8211085e2062106c42f070a2b2c5778ce527660ce41a3820c870b0e147a78b2f0cc61a1c404918110161fbc30286932606553c1c3819f0a2a1434086887d163e2c8c59480d908960ee45954387822e0e143028f4f22762cba1c2cf4f033e0e1c345880b102a1f643f7877b072a142c08b85150a1a0e1458f842f0cf6424c1f083eba2ce17aa1f0c42f165611a4068833907c20eec754822521be0c221f0c65f21ee0fac5914385870a2c6a1cac3870c0a54b434b8b230c0a0e140cf83870d1654b434a8b2b0a3e204c3e895b528950e1e0cf84b51246129c8f78b20870b4f6c05f42eb8cbe13744b98ef080cb0bac66d406380ca018c4fc436d8b22075a1afc3252a390d2e1a5852905b205a4975834b23de015c34e869b1b52053483c8b06865b47bc294890f00d2015c224865f097e19ccb0680f11f6e161432482fb065a05321a5c05723de37fa193c4c1190d0afe47f823e80d301a497541dba64e091a03ac59103b501a68f784bd00ae1a6434d8dc90d3a1a949f49553029a256c31e84490c921914abe8385234e13c202bc4490762119c15f91ef00d2372425e927706a20d2c34e83e1029a015c340811f064e0ab403a434b857e197c2d2806924ee1a04224942080d3169403485e485571a641a5853a80d314a4034865f0d020afc22481a90b4a54440eb4069a3de0afc034835f057e47bc22486a50b4a1b1c29d836d24ae0aac920848486db01a432286810b8d0d7e32286810176421429d82b10b8d01a63528449070e01a4248847e80d3112415f86a52a2216941b68491089219148f7846707621a0416c957d023e01a419342bfa3de169423383b10d02112432f839506be243c15f435f81124354b228650857f112415f835f24ee0d442d38109005a142425e8dc907621a0432f860d24da520c305460d87620afc6e4927720ea11241af83510b4e04240168509097a1a0432f860b8c16431c6ad460b864e0534b6a86168b4f12f49c145098cbe0ec42848681057e119c22483950b4a48a486a81db218e35aa284c2bf097a119c1d8868108921914352957d08fe0424a128617064d0e5615f84bd1b92119c1d886810892197c8dd811f072a191434e957d2ba226440a685a72432185a1cac2bf0892197c9a181db0b4a4faa15fc58705b20afc1238295072a4b1cb50439584460c1411f8247263a4b1c38386fb0e720e541268de9259a472215fc2d9047e182c23392290b82112432f93430b0e0ec465586810a120afa305c5a50bcb161c2ed43278d3a169c1938e728b4f14ec971814c8b4b591c29482d9160a161eab3846707621614322869d1b0a161c05190468b0f112432f95531321161616c85292011142674282d288cf192497543e383ae45c21d8c69b25d50cde00d80271c1507462f2940f04360cdcab98e2904365694849940f0b520c5c10d85e50b5205ec2f2821b066e174c28486990cba1694b4c8925155a34446a5953703a2175433d963d189e306c2a18e370c9e5af42968c39094a1e2a19bd40f1cfe4b0478a421ba126172410d81f1243629e210dc21b257d0cbe7148c9c843714242f281d10baa086c197841101ba19ec08d811f25c61a6432e86bd092e123c328893f0b4e392c4fc432f99a6104406d867b0d321974327864d050e16ac73f963d2a120cdc8fb81648437424c34c865d043639bc2c189cb0761086e10d867b0b0e08820e8c50908221724a0785d50cf61a6432e94ff07120f8c015801f0b0a))) (q (ReplayFast.packedGroup 6 0x227c08983b110bd07360e0884a82271d0c0af8005010202149e68221115a06dc2c1817281eb044c0e681cf03d6227c07a81b710f6057c1e987570fb20a34456862d14622dea0f5cfa5113d073e0e6870b113d073611b81cd10be06dc3a180f701020214119826b02ae211a0e6c499000a05ec0af872901e9044e3ce8005010e02041f281eb1146145c08981cd02f621bc30383f2839b1d0c0db822110bd044e1f281cd036e044a0e6c00502f622b2089c757022621eca508892822721ec00288a3276a22b4002815f0d06073c0e6837101ea044c4074221810202148a841eb8f3a07ac451415f916a09cc0028eb30fe220343ed868b01a2128c19c815f1e160b820afc00504e63acc3f887db01a20ce407b8305007e203434584a326021fd43df82f50106021c0af86dd236a088217ac273000a03dc182803f116a3acc3f8880d0fb64c0434580d109460ce49ab82e102be239c257811b10850b860438085022e4fe2139c27305c21264478427385c2001417a87f1101a4c0434388f50cca09ca17ac2e105ea22c4456800505ff1a0c63d42f5810e02142be85f10bde23d430085ff10f21c2c47042e1915a001407b8305007e0a960a881d082bf001434584a3083d03de44c80f7000a057c05f930127b622f20afc8ad01ee057c00242738b9222c2110c8eb1d4e239a0afc5c9294e22c207bc899101603dc0af82210f8e08de45687430102021442f93cd0c0a4f7c11b4221915a228c3f78eb3116a1e741b2863703d64ce444f41eb810e020430183f482bf202c3f780f5115a3acc6c488b481eb1ee4041808701e903de40580f7000a1a0c9ed8fc082af217c3dc87570e86020c0438081010a06dc11b828d0d421804303862f116a227c27a8f1507a6229a07bc0f70cba1ee40418087117a05440cf84f306ca229a07bc75701ee217c43d88932ab2212a07bc7b90106021c4b3833501eb228c75388a680ff227c13988a2805319546754005917207ac1ca889901ea001403f8029010e067c42f80f702ae4234183912482af020404282c506fe21ec425818d04d606f4653930881ef020c043815720d20b1407b905882af021c042815728c24414135884a82af021c8a182c5212a03de0c6837e81eb001403f80290106021c0408be505f622640cf88bd11260b7483790171e0e05740af865b010e02149a095c31e8622b4567889f116a15e428a8f34800b00a4002852d01ea217c03f83b881eb00a444c885f033e03d43bb884b04d6345c6ae883881eb02043a1884b24b2119a002c221000a057c0ab815d20110016110800501ea01fc0408085054a3ffc07b82fa854b0b84152889285c30b7444c42a5833e1304040808511320dfc0c68fe081eb01fc45e4005844200a432d92ef000a0f8427f867318d5001600280291afa020406385cf11620c841f3400584420a9406385f300fe518401492ef0cb602042e985cf1162176415d8005278203d469a86730a3503d632d933901ea501a002c5d90e0235f497780c3118e0864ae1801d02b6325400282e10b6640548038fe526324c6c7a342e19fd63fcc7ef8ff7060e01f2152c0c70102067c7f480810ac6409c040868d2025088604180810442031c7ed4221810602040638fc904423f642b1819e8443020c040868d1f9d031e20c83fd01b61764220407fa856477c1108029018e0a947e695810ce21a6432d807f03120b842a79583287646e404e82f526fd0b86063802904420a947e695810a9e0ff42c742a5ab0219c432d8083010235f477985f323be06248a6905b09f202747e58fdd092a51449f78fd48443031c0ea942a81ef13049dd8ffc818f1a64014865b018e03dc8ef80290ce2020c043808520c23bcc13095da81ef05740af86ae818f477c0408087010a40047eb8d81004e0cba014ca6d07ee00a49198fd6805329b401480c7018a560417f9233044100a601483f71f9a29b491940298ce600a4536942b0cb603dc77f822101ea4f041f0869b296d0886014942b07ee020c0408fdb1fba3f4435988bc81ef29b4a2480f7042b0b6466340f794da2ad48d792c1246600a4a1583f701060204a3e8fd3010602041968185024250dc7e88c75169500a60c38a6d0ce60fdc32d80830102139c07b84212ba23cdc2ad869b0052476c0dd82e11f9e0a948ef40f78ce6196c0438081010a374c8008fd7241203d407b80270ca2108c2ad890f08fe08842c1821511da231444588e31aba1b8c42044238102021c0429001018e108c2c684851161139e5a991a28983020404282c51ff9121673e81f11ff10fde1fb8e01090a147c917448587ee3804051846725d611fe08b88a3114e020c04386971d4e1efc32a9549113d119e2e988ac87ef057c1fb43958a4a0e541fbc157245d0f9e7fd90290b6640721f0d44928c648220abc1571c010e560438081010a0e5470092ef1b6e37021cac1eb072a21fc42c808102a2222c2e788b10aee18644234395898a58cc1ca902b0a5a269c17e885f0773226444988bd2b8a212a1cac8390772217c0a883948773228ca0885252c1a1b740b0815b233e3f5a1cac081010a03f43a288ac83d707ac45c8387898a03c20f5c1eb033e22e49f688a7070e03c425f88a2870f020c04380851d4e1ef43f9838705ae0e54441852b1e4e402459586991d66224444585f10b9622c21cac0f10946) (q (ReplayFast.packedGroup 6 0x29440e580e50c0a40cc3f0875f051a09e40e6859503a605fc25c8bff03c609ac261825e83c724042598a40839f011452880e50b2a074c0bf95a717fe09ac4ff40e5808a03940e781e30d1a079487d891483cb1a34358804502fe2aac528859503a603dc23e8ad509a241dc0c68ae283c71ac402281cf136e29442ca81d301ee0e2c8d982c5122a01ac23e8f6309062b520e7c6b101ee128c8d982c5122a12cc25c8ae281cb1ac402289b714a216540e981cb0aee03dc2e78b7715020644059866d01ca077c3f2868d0b760e4485441cd8ce21a6432d84e48397173c5b7817f008a1ac407b859519222b9c0e281d3148a097c13581b980c242c434695a70082162a0d2c5fb254105fe078868d23c901165a9804482b348442b740458d6203dc3388595121e065417e817902fe01140ac86be832b0e2c0ca819301b64fb46ae82d90796542c0ed91df20964f120cac67109721cea0acc38b02b1064eb5c942a82b30b14a0782d902b2110406d824727aa1594a99417f83da46ca0bcd10f0d1a03c2022cc470ce205cc08b84a3008a2d7c6188985179a31fc2b48757099e28d2022c0f7022e311c338817309461a64022819f022624e43028a6b05b20f3c804404581ee01141a18117188e19c40b984a3262211f43d781c10ebe516c4f44045988e19c40b9893d0b9e1a340228995016623ea0b9c0f10545056690382ad1c31055e25695e082270d0c312869f0b350416528847c820712b423e400d8d3e003207bcc4701ee040c1ea85d91889040e2ea8a3b1991040642695a281ef03dc60881010baa30fa080cb2318423d3c54b85d11882243ca438347185d03de07b8b23187e3d3c46e8a9681ef175460840f58716000a072c1df032207047d540e384d23e0a067c0fd08d902c6a3c83dc8107020c115822f1d2d020e72282271c9100e624689a3045642c2009c12711f5004609380cf007205dca4786e10dca1bb4924871d270a494c0c980130106103c30d81050cb20042041c005022603dc0bb80cf291e1b9438e81930dc21bb49c2851519fe494c92484fb0072366436f905104ce055c0bf81ef02b244aa008c113291e1b84376925302ee033c372871d03264e1428a84fb0072366440d801301ee33fc92486df24de1dac033805b0162104c299840f0a5e186c1aa8103020a0044072819502ae0ba4041815903ca52ec2ba906502e644f2041c05b09f605dc01c8d99291e1b7c37092490dda4e1492980cf0dca1c740c985150226004c207861b020a065407b912a8027001408980f702ee033ca4786e50e3a064c37086ed270a145467f92530e3e492436f926f09f600e46cc8ddf01ea0404082801300220394071865701062fa48858ca10db61fa43f983e9039605e40ab822704ce17b493c84130a66069414f829b0cda07920d2d26f03c606920bcc17724de1dac39b805b1cd21d1c30a853302f106960d285bd0c3e16e20d2c57f2a5a19bc8c8417984aa083c17488d10bd2079430f82a081eb05dc067948f0dca1c740c980f5022603dc37086ed270a145467f925324921e0436f876b09f600e46cc8ddf00b6196409987d523b21e7c0ca815702fe05e40d2822b04aa1854a50853305d1069632c8a2f0e8e06e40d241798a2a4a7c0bc825902b3419489e815921c106960d2801301f60d320d2c005034a040a0cac0050cb21f543cf813323b2033c01c822f04ce0654146817901f609f41f781a5867a1b120cac103020a038c32c8895026505fe389948e82e703bc0bf81e902bf12447634159856204f46ff411381ee00e40898e691dbd044e34b835501ee523c372871d19fe13ec1118113045e089c77e815f02b206946c08f1282b33a7475581591c05057e7328e5502b237f2089c177019e523c372871d03261b8437693850a2a494c01c8d990226523c372871d0d2e0d5467f8ed51d7e381c0acc2ad027a061469f40f7800a05dc067948f0dca1c740c986e10dda4e1428a925324921b7c3e080391b32377c02d8417073e414412e81570d261a5c29f40f582ee033ca4786e50e3a064c37086ed270a145492984fb0072366407a826701ee0974089415786121dec1e380830209044e75c852681ef099c89540f5800a05dc067948f0dca1c7467f803924f2105c209916109224562055d1b3055a5002043c41d0329021610e821f017255da041c6570de502060558f0e80ff5514539952c800b001403f880b0d0e199445885c90106001403f880b01ee1a1c30f93010102021c47a861910ad020e002807f1016020c3459301010a03d443c822d10d612d408d883681eb03d4043c00500fe202c3438665116208b404385d107a903d6002807f1016020c343866511621a2c980805711ce12ac2e888d2810b001403f880b2602021445e800500fe202c343866511621734002807f1016020c07a868b0b4a08b446684a7119d03d61168087800a01fc405868b096212ac343866511620f348f78c30810b001403f880b0d0e1994458930110f208b42e6886b22fe218a041c07f10160014902889280ff21ec07a874302be0014040808500fe217c9e688ad0b06055c0b9407f822603d40af807f036e020c4568361052d020e07a8113039a01fe1f2800508b61ee43ab87d902be020c0438293051a03e4316862f0c4601fc456859f231a0ce4350815909ea229a089c0f502be) (ReplayFast.packedGroup 6 0x73458e41eb80a2202c60a83d5070a1814723803b169a248c89d80a91686145c0f5426983ba09a2174c0c900050b9e3ac809a85c3243c04d4297854a000a139c1c12b363ea2134c2db0259027e04f81171005026e116809b013e050c08b807f0cf21afc35e852d01923b44130922728e61a1c40987d11cfe4a9c218826908f1026e33c822d01361af429680c90d7e0bdc8b3909300a2204c3e88117052e30c4a6d82730acd0a5e1168297094e067a14bc6790d7a14b402888130fa208b408b847881370a9404d40f5895603d2136cd490fa5026e13682d9048a424c16c809a84db194c116811700a2202c152817b0fa609b454d82758bfa2a7a136c22d070a08763008c5482f7541c1c28d4881371044a0795a5013658bc18b414380fe00fa080c52508e103260f4821c813b115c34f84008073123401c8fef200901fe03f81bb013901fe04e8143013a054404e82a52cc602740bd8ea31cfe58f403f810b19a901fe73f809d02f63a8cb1e807f1f3e059203fc09d02f639fc7678cd3285a1a6443680f90b92175408b817b036e03240cf84b100fd032608b8ac11a59027617980c9148639fc064809d27b6040204ec2d723aa0274136427389620f52064c2d71cfe1a6413a807105e20324319863f07ae466c2fa8d692512007c04d92f12849032613a807105e24f6c16b82e707f6164413980c904160a5c74c809b063509d633c807105c2082c13a93db05e20b9c930964f0d950b8673f9079255a40e2155cb9b164e30fc61989510cce516214bd3d5041509f616b82ed22bd09d616b824484e700641f142698d0608b45e0408da9c20232133d6551e9a51c212ec6bf086e1b2a10dd4a1172507a624c825d037607a42d4815104ce086c01f42678932097438585d30baa076419a8c5f02a2067c77a8c2b183630e462285ff088a12948de425d8e1607a42d485d50376054424c8cd31cde084c463821b05f109660288b4684ab2c5c0ef89da83d31c2c1e585d50ba60544001809b281e11020ddc499066a485c15286990cba4ebc48795a30baa5154038964f03d23c540dd871483d332ac930931283b3243c02641d1a8ae384420b82dd04f61dec3af86db06120c2ca5091cf01ae05dc0f441918d2e38320b0c1c501c9050633681910ec6575c8f0404d843a0584a07900b1c520874995815103a200fc0b085d31a2254dc6a58141112e21dc447804d10a905060ec825506ae050212ac679089205440e885c90baa0764a07838904aa09648f78fb684b311ec5b94255889258ac0a881d1265619e42478dcb0d81076622486790d3219740d48ea304aa07649d341618d3237741b0821d02a20744a07937b04ea0c9c85081610811095602986992abd087610e8f15292e09541b08f7684ab334c2c187010b55087610e8cd302a239bc0e885592085087678a8cd302a2175410e8255052d0876194821c84ab0fe469a95a1043108de028880b0ca61f4c89d8c92823b372452140f5896230c2028c0f500a2054434386652602047411b80f500a21a2c25193010ba23a2c6e78255023625d212ac65f08923d3491c89290473046c4b2411d80a210d412a825901ea4c0411c805102a21a2c251811d021a539c12e8cbd19c60d24b0a425d895633cc69987cb2885096607a805102a21a2c9808c15096e046c4d042558ba208e607a86870cca4c040288151046f357c21c86870cca1a2c9808cdf170e12ac7a78d3100ae2bfa07ac22d00a31a0c028823701ea014411b86870cca4c0411c805105fe08da11cc5d519bd08de11b80570d161a1c3329301047212c412a85d115fe0e146af4255982a0e1456242399aaa0e1457a42378d161a1c33293010d065a142e8968880a301440cf95a503a2424c34586870cca4c0425384b12c2a174447294da8467088461940518d161a0c0cf84b523de0142115ca91046e2a841158232846f0d0c5308595249635742b6837e822712940898938846712ac22d8117033e1b549aa868b29ee110c2228a9310262a7c54b87d11e2108ae548854915463d4c113c435152508865268b20843f19241558e5082eb1a841868309047205d42df421dab4602e433c8e7f0bd6425c95386bc800b00144844153800a054a0bec00502f9083e002882081e7001407941f1800a17820f7c00524b507a600292d883cb001437f41e3800a1e5a00bc005002d073e002922c839b13dc60684cb181d00ee01d89f9038206fc0f181ee807716541ea81cf039a00ec0f241cf839e3d3c0f4865f0a4a4c347a141cf83d2078c08681ce83d307a40f7cb43238e07ae21a8b4083d307a4980880b268a03f460741e9824a16541ea8cc512ea03f4aa241e590160fb20f1c05714c9073e7a7860509a500ee33f81250b2a0f540e6880b26021a2c01d8974839b1f649a48c18839705442ed41b9877e07c2037d3d300dd052e4c1834113bd03963028db4808b2aacaec8ae2801b05fc02286b101ee16542e7800d166e29ac0e98a51078a27443f0826b0e6a06e41024041808245ca006c1cb0aee1ac407b817f008a2944072860520661f7c3f087ad0ebe07340e7812521f60034af884b90c5e09ec13f829317b62e9c4f4945f0c320e740a591fc839f07340228a510396039430290330fc21d7c2ca81d302fe0b24a5190b1174e09ac4f441cd839e128c8d982c50d6203dc1c585cf008a))))) (q (q (q (ReplayFast.packedGroup 6 0x363a018c03100da368a018c005093600c4046c03b0cba197c1b4808c806300c401d808d80da0232018c03100da3ca2018c65f0cba1aa4396803100db123c002403187ca0014769843507f2101406a8f331baa00c403690c509be2604999406d800a1074319825d016a4fc2002c6330c72001403684a0811b152c1c983911e2d01b600286a90ae605640798137000a023408c8147083601b432e865b0b2d01b601d865b0cbe0e242d685c500da0e4c4b9828b026a37ca036c0d500b6196c78d8e8d1e7e00dc0be8f0d055a0b3c1658125060a01b2046c005028e04dc079865d0d56197c1b4840523520c944ce94e1011a04f46f082f51baa37dc0088e3a82b3001409b803b01e61974355865f1da60e4417b8ec706d20c943878e49086a023417a4005826e0464354865d0d56196c32f800506d2101421a933502dd04f62e281fa800b046409b814701e604f40cc8435000a00ec713838f1c6a197432d865f0bb602bc2e28c60800b00ec1c7865d0cbe10d40af897102ee00ec2ae838f00b605647978251082e00120acc65d0cbe00dc0ac8417081e3ce419894f51d2505660bb820f02b209441258e93034e3ac20acc17701a6157402d865b02b1069e2e290f2833304dc08c865b0cbe595a09ec65b0cbe595c2ae8491027905660f1871703320c140d3413d9c6205dc76180d500b63c5c2098f2304a207943e48e3102ee1aa4355813d0a7a1acc2a98f00828f04dc01d811901e6197432d865f028e3cf4248965705fe3caa0a3ced9026e00ec079865d0cbe0e4c1c88f1f1e560da4202841b0e1e35341f284351bae399c0fd81b08233046409bc3b3274104667158ef701e6197432f803b028e046421a83691dce0e3ca144119807605dc75b80d500b61aa432e86ab0cb6197c17581370922046488984531dd20e3c773836907f20f9415b96251dda4e14124909d0dd5051e01d80f30d52197432d865f1de215cc1c9839105d63b9c7748159028d06c61cb81b085ff0e3c21a83691e3d03ce6d3865b0cbe0bfc1668da3092203cc1d984dc81e7366c209805f1b16197432d865f087210d41b48d7b1b2e05dc18c8dab01e64a944d88380859b362c355865b0cbe0a2c6ba80e72bca418c6b882471afe08bc48b82cd087200ea17fcd8f027a04d4a0f42e99cf607f475e419982ee06620fdc1fb05d235fc0fe8e4085d307fcade41fb9b1639240fd8e708347197435581a305d1020e0418dc31b7208946df42f79b160e4c76142f58076197c07a932085e70a2c6f54297852e3b72176cd971b3635fc6448d82852f3b0c7638e49191239c2066c0d5019a370a021c2971b2e010c6bf42e9a97a074a15bcee7080a371a14bc037006a3962076c65d0cb6074c0764217869e2e0a10ac65d0cbe29dc4cc415980aa3652097cd831b3616cc6d540e1921e000a040c531010100ee01d80e08217181456640e181c2305a07bc68d0a7500ee2e7803a81c303dc01d85d3182a27e40708b1d14c6306207bc0f70216307207bc29713f200ec34d80f70cb6466c097869b01ee16b410a81591661085601d85d3182a04bc34d80f701c216b427b815929de31920acc03b0ba603c4a3582d51ad605648798486825f00ec07b865b13f2040410a803b0d3603dc32d919b0076174c60a80e109ee3ea430180f7196a07ac10b85871aba32c44a3897b031a033c07e8709025d085601d85d3182a1a6c07b84f7042a2d0497588891685085610a803a852f00ec2e981b7182a15dc34d80f701c2196c27b8bb10c06466c60642178d3600ec32d84f716163ea4301919b175d07ae0e08196839b19543e98763156d03de4fc80f7182a073453280e109ee16ba0eec2d710da14a422386fa839b00ec2e980e109ee30542408a9081ef174c01d40e1839a038408581dd01ee143c1a58cc483bb142c01d869d245d042e51d803a81c3042c1ea82a501c1042e07081cd158a2d3414a810a81c3073401d80e114762eea0e6cb1d039a1a8401d85d3182a2a444fc948b0fae46043f6803b0a161a8432d922f08e21a7460c8c112ac652720e6c0e1163a042e01d85d3182a27e49ec87e10ebe06fc111850b0526074c5c8810b17f20b0c72883ac82174f643f0875f2ad209e401d83c904be47f41ed82db024e077463c894681c327e401d83a10d42100458e403b983600ec08580e1056e194c27b85950422014440587d3086a32da070cc1b0076042c0e68c150422014440587d90fde038423483a51656198c06881eb1686052c159888683d72dac02840e1983607340708c14839b0544085c10b182a0a5c60d803b182a050c001410b8076306c32984f704220144406810b03d61e8c93385fd199e0844595805110161e9c3ab80a305b207346608ca9042e3b5a0f5c5951986045c60d803b039b015c108410b983600ec10880511016165432984f7196e3aec3e9403b85d200ec66b40e1a53a27e201dcc1b05d207ac1ea803b039a0bb4070810b1985085e231842c821714ac16c80a308e23e940ed821702de042c747421785a60baa070c52b183601448ca82d701c2028c9b79049042d03865628abb157e4ce40708abc85db015c66141cd98360ba401d81eb00a2202c60a84f7039a015c55c8ae1157d073660d82e900760144406880b182a194c27b81170f46180c0e68b40807701444058c150076251c0548435182a) (q (ReplayFast.packedGroup 6 0x1e40228033008e00346238a51032d01e6076850b00f103b60238033001a311c02280830c0601e429581eb1455020e34981cc80f300cc023800d188e011416e8295060a48bc17d85d90ad6053a022c033008a35745cb4045808e0dfc041818d008a01e434986590216181407689ff0a52071430293092cde1de2076c55d0d26045ca598a348107011c0cf80330b9e0dfc02281c5006603b409781350206020a09acd1b27b228d2097c7e10ebe40bc14940ed808a071407687e10ebe219a076d517006501161bf803301da01141a58047025e30c42ec803b14820e5c021412f826a01141a5803305b201e4349837f0bb200ec04989ff09660e744608043025d04d64ff8033099200ec251837f01da01141a5811705b201e43498a6300860e74756812fab86339a096c27b05ba0802082c4b3007501160398ae506fe00cc02284a3099212fc01d810515a901160768305008a2b8c039837f00662b942ec803b14a2074c259907a81db01cc076837f00662b942ec803b14a2074c4db806b098a4b7c7b184ad15aa10d443840ed80da03b208cc5cf006503b601d837f00660b6429284c5069640242b884ad185d01e60198c47001a011a039c5d3006501b62ec8032808f011c019cc450066311c04d81d9187e00cc6228c470136243c0ec80730eb201b2039c033188a311c04d890f1e9e2a5a019c0ed000a31140398033007e1a6c0759199152e3114039803301d614945cb8bff164652bca5184a3019900ce622812f025a311454b811900f230fc0cf870b047600ca08cc12d188a198c028880b0fde1f6454b82b30d260d2c08c412d825a2a5c622812f81da553c59140ed8d6203b2096c34b000a3ab48cc81e9025a30fc08b8c4500a2202c3d387570cc61a4c591819f185e10b46d784a7015a18bc2cc412d83d23114028880b0d2630fc08ccb231842132c61740f380be16ea039c0f3023216b42ca8073218603cc08c8577188a01fc62386630416127ca6a4073800a311407980730d36466c09a4073800a01ca08cc005025a0b5c0978119026b31140798595125904be0978c4501e602fc028880b0fb201fc6238693026a082c0db93491a8a33ec08684cb1a3904d60968c4501e602fc028880b0fde1f6403f8c470cc60acc621412f800a04b462280f3017e014440587ef0fb201fc623866305ae2dbc0868b5f2092248c8e38b510a560acc578412d800a31140798073817e165403f8c4705ae290c03981198a563d0a039c05110161f642ca8a51269201cc23440f3988a01fc076cfc1187d00a630186930d2211d401440cd8eaa46041f88e10811b168401d408b868600ea043c5d3191d02162e98bdc8107176401d407982a230fa039cae92a9e3502036ca6b070a2db2023c5d3187d010e0e0847c806f06fc6a740358caa180c014919d17ae46fc36d862d204500ce89d85ff159207a467b40318ee6079402e829a805f035c0bb81ce800b001406e83b7000a484403c80472719001601780050d521aac32d8031055a57cc16740319b1e3adc01883b3005e01b41c5812f1df604dc003402f805e01b431d865b006604b40794033805e3af40368e7b049a364c06a82e900620e2c32e865f060a09dc3a78ddf195e38fc03980331ca604942b28df0805f39bc01884390c6601b431d865b005e1fec3558312805f00c435583130269001600281d5006200dc09e802f008601b40fd80ed000a022c046838b0c6e10f42188087049217d401a80850446407c14b403580da07ec04680310716033401a84251d8e396c08c8dcc805f00c401b80ed00da0e2c32e86ab2646074c9948223005e014c1d980830d9e379209ec3a9006100d603681fb00620e2c7668e871cbe37441268035023308bc80f40ed806e00c41d48031011a01b46cf838b1b2e03b40fd82ed1b5503b6018808d1b36362c32e86ab2646074c6b8932904463a241f480530dde35d43c18cfd0766368a041c2f31da500de0028183011600c4046806d0ba20e2c32d865f075210f404382650106026c84982f11aca505c165803701da3adc00382230d9d020e0188439000a10741d9806d0716156c26f8083025e046474b8eb11cda04de20a8bf4823300c41d983a900da046478c8ecd1e723ccc74381fd232504be0468f29284e35dc774411980620ea4036838b063e347c3c487910dfa1ba440f8edd1e463a4c01b8cae810701b40468d9b1b3e361c6d5812f0bce42b2036c08d00620e2c002841d087a10e40368d9b010604640c18e1b1a72156c6cf8d8709be36ac3b78d1e823300c4218843d000a107431b8137027a34e42fb94890056174408c81f2827b01b404180310872001435581891b260c4c08c8134826f020c046806d1b36362c0188439000a10741c586a90c6a367c391840d063e05c40c483791b2635ec952824f01ae0f42036c06d0107046401886330ab217440fb80231392536a036c119006210c421c843d000a1074046838b0d5218cc355865b0c7201b40c38d390182098c2e881f3034601bc00e80271f3e384c041812500e2201c1658dc6826b197432d94690406523208cc6ab0062174487981a3047e0ecc21c811b05623bc410a80ec81e70b2c771408d89360012018c005093600c40798435011900c6018803b01e60e44002828b0cbe196c4b9849b1bea04d477440f380620b341458d75026a) (ReplayFast.packedGroup 6 0x4ba402e909d0b61076e0b782d70626412418a92231c1d05be0b786a50d3a0b5c18982e504f905be29d869d0d3606ec10a814d06460b5c35281db1d3205ba10ac6a505ae154a097c12f044a085403891e51e3a10ec2148065059d089626c80f0825f149410a82d7088e04bc2a98070825f149429d812e842b0b5c9f680a9087206ec1448215176a45bc0104215837610e4054828906d205f454692110e7d04ee33c8e7f027606aa107c2d702bd083616c81a283f71a340fd420389764e6a100c2010406083411290c90722432a106d11107222eca101c20107260e3c5d98225219908061018201044a3de41c68f7484073d741128f7284033d7c1c68f6283f714e44f1931916f2261c1c6849c83ef0d0418741018a8a0032002c0050201078600282be83ab00147dc41d1800a11c20e7c0050815073600291028363001487b41ab800a2b0a0d4c0051a55069e0028518834700146944199800a5afa0c4c0052c8505f6002919882f300142914171800a4e2a0afc0051e85056600282b482af00145d54149800a45320a3c00522b5051600290ae827b00148cd4137800a1c3209ac005220d04be00291c482330014901410b800a431a081c005035103de00286ae81eb001432840ed8322067a070c0e713d5021ea5c81aa803f007400f8592810b001434096c4808f008434180470136000a036c51d0019011e0108683008e0134001404780421a0c070402180da021401d80450042011c00280eb020200fa023c04701da10bc255915d055e021ca1e40ed81362c3c5ec954f14fd011e333842f008e03b436b823281db199c343881510124604405809b01da0d0c9d98b1f1c8e074456940ed969e391c5634047813652645db88db0956011a043cb0d1c8e29f2042c04501d6008401f808701da10bc0424017a73a005a042d2392d460212076c03b008a00845fe8343095603ac043854501da1a0c217836926a631f407a8545098e0bec634916881eb151416882fb18d244fa076c6630cce2eb2043c03b008a0084006806d01362ff425589d90f5a204c781917d175901b602280eb004200fc036810f021210bc042c6dd26be267c1188c2680db01147a680ea808b008401d804500da2ea459d8085192e12c41a5807d26610216010806d008a00ec3ac868305f652348f784bb05a2258c25b914480e7243c54d406d808a47bc022852900da19e40398f3109e236a424d86c280e719e4782406d98b22e6c010804505ba01b4039827b010a51c489b4085a3de0112039c19f10e6519c8f78b1080db2e6c16e802100da1a0c022803b01520b4417d8a9b00e6248c25b8a2680e70b7413d903b11f612dc023406d86960116010803b008a2c9a023c27b05ba44e2022c045095630ca022c09b291a0114404876106ba2e6a021c0d7039d00860218021006602fc1554033800a0d92010c043006602fc01d8021096e099c4a080f926b900860108033269e011a010c005017e0084021923f001a51c403f8045101a194c0cf81910f9e2bec30082d70a523d0c6b14047817e2e6a022cf03288d010e8f78005008614ac41e82d7004200cc05f807f0076074c3578d291386240c37d800d0a7606ac08a8111088a143c25593012036574c460880b1d8a1ee40a484f50bc6175a021ca43004302fc010807f18b1008602180bf0d06011402382cf28e20d2c341803b06d213748a780210911011e01d804323de03d4002803b00863c0c40587a7008a02fc01083651a0230c47c0800c808b028c022883d2b59011634182cf221d010e00296510086149416a80bf00fe011407c837d00e20b6c3c7880518aa1824629965f047e0cdc6fc404580864c044058757051200cc05f8b9b0c8e0a42021c0bf00fe0014b288d630a4a0b5428c91991d0a003413e895b086a0f7c3928d0c806702fc5934021800a0b5c3e78d29001b00340228bfe801b0084036803b008600cc07884bf022e011c00685d300e634640428b6d067e09ec0ab407380da00cc07884bf00420f942e9836900760d0403981d314a21a3485e407382f200ca023c08700e6011c47d4087806600349f6893c80e700cc2e98047004201b401d89230452264a023d3ed0065010e1c380328043008401993ed008601b401980f105ae14ac7e1844701ed010e67380330ba633dc0368b5101e2128c01d93ed12f2010c515402183c200ca006c0330ba6021c019806d008e01cc161803b1f8600345b68b5113a2427c3ef879501da2d7c903820d063a067a006c005006601b402380731f860b5c61f89ff184200340e0860315d6040c6178529142a3d0c5c48020820700cc02389ff01e2128c036803b00864fb41bf40ed808e3ec401940878066173c6204073858603c416b83c309da05141884047808a01b459b803b0066284c076895f008e32342598073010e2ff2039c06d00760114076895f008e32342598b37118600cc29495670696583425f83390a8e2aac07c88c126ce4c5c6474047800a00cc0818073008a046459b88c32ace11241a58f4d06722aac07c9367191e2d24a898b19008e0d5c79b8990820700cc0228a1300da00ec076895f166e2ff425680878086021a039c045006601cc9038c8c80e70114076895f142601b459b803b006612cc0398c8f008636145fe40ed9aba00ca03cc19f022e1294235404786ae0d9cb5d40459646))) (q (ReplayFast.packedGroup 6 0x6840a380e0808b00cc33d82e1013614a401f80210d060074087804521261af42ed81a104320cccaed4033813600cc17081a90041011e01f8556808b0324010403f807e172401285d1008900fe023803f050e0a1433f85c9004201cc05681d309c2174488f873d101e504421f811b0bbe390c101815b02ba0162056c047013f00140104073886a011e2e4805110161d5c01f804700e609e40129619051e2c9a039c047004254bc006803f244e09e4327805110161d5c33f85c90202067c0a485d1257e00ec25887cf004a2becab48b82808f00fc3278051101619fc2e48021004a194c0238073244e052495f89c3224e1f4a039c03f004219fc15c82d902be16242e3851f223d011e2e48140807f008401f85890d364fd409a867f01ea110c0238435033d011e0108589001a026c02885c9004a2f1c62c403f80421a6c2c481350cfe03d401085891d163c8455a402180e6126401040339b92011a010c0250ca600cc028880d007e0034010811d0f0e3092010c435004100fe01980510042040434e817d007e0b5c04f83e5101600943298143021a09b204fc02500421a740be803300a2202c3298acf04da2874b48407f804a2a6c6018689164d00fe0d38020806700840128439008900860cf803300420144405807f007e06dc0b38025004201444058757164e0a3431780ad013d059e012865302cd00fe019802100a2202c012865302ce3e9403f4033886200cc0128653041600fc028880b02cf050462a8c250bfe09b20a0c0252cc100ce039807f0066014440580250ca601a408b826d0862009408ec64318a9027e1a58c32806706dc16c8025007e00cc006831302ce0b6c0b7407f804a194c03f8117013e00fc028880b028609b204fc07f022e00940398033013e050c11b409f804a01cc7658143013d01fe012807f008a047401f407f804a194c028880d033e01fc91f800d0286064203fc05110160094039807f07ca05040a1c20918a90506405802500e63b2c08086530fa60436012817b153501fe0128ecb0ca62b3cb3087d280e701cc173819e80e7026c4878101004a043403f821d021a026c012807280ff026c0a083e50286014440580250ca609b4039814300a201fc012817b964e009447c8c02828315740a18051101600943298acf2cc209b2086c04d013504060128a0301d703ac34181d91f8103ae04d92fa817f14b47a2800c804b02fc1a58024817f009405f8211000a03aa05fc05110161e9c086803b020200344ec80bf101a194cae58c1e821b10e4080809b017e01444068653001a572c616865300a22034ae580bf033e53443e74101841a009205fc0252072009405f842f00a2202c05182d901f24d140db8246817f009405f80d98d3604f205fc42f00a2202c3f787d9004a2cac23485fd0af2157a012c0d9004a02fc028880b0b2a04047238a4301da2caa080c0d9153e16540128a4301db0b5c295815e81b303640068025017e01442fe880d0ca603b401280bf00a2202c3ec9349036e10d410540d980660092055c5010019009606c810104ea009408080ab01b22b7411486530fa6045c5308a950996089a080c2291c8e03643ec8b2b25ce271a055c683021a02ac6e4810103960e12080c10d01b208a43ec810104ea20a41104101804a043406c822500a220248c0880d0452194c13a810101da0032080c44b15ba1fbc32987d315462a7c5b18a9c81570364114817b04521f6411280d9021a165456781010442194c028880d01562a4a080c02504520e147238140804b03641128051101a08a43ec85950ca6026c294810127a246140068025159e1f4cae588851c8e2192012c089004a10d4a3683850672034443a4101844a424c04d80d900a220342ca8653020237242a48385031e2a7c2fe8191001a112c2aa962484430344aaa410181b20894028880d045208842ca8acf0ca605ec3c3810084432a4c7238b1e82f716541c2817b045d036611580d904420e141148aa5045f067c5708a92845706a406cc221070a089406c9167016a2a8a06cc43104420e14112805110261f44341803b033e21841158a8f09622a5406c800d025247bc1b84221886a10e401d822504521f6411781411c8e08ac5498221213e043454e422f8a8a19ec0d542258b2a0892114c59510160144112c021087203aa0a0c141021a2c7c21c803b0682521c5944141947e2c7c0a08b69068e145c30e4141a276145c11040f1896a3baa055c33906821e1c01d93dd001902a630190d680eb17546e48653001a01d405580a912fa0ffc3c340ab80ea003434b85d5097a37243298d370f4625a41ff800d0baa37243dd8c7109aa110c320864b13ea06ac665404180820bf40cf4041894603c42528bfd0ba630cc2e782fd044a0e5c08b81d3071602ac6ae80412b2e2b6c0a08a7e8083181413587f90e5e010401b40ab81e2174c61985cf126e19c41518913131602ac9ec8605001a1f6c0c8422597ce129410bca83186508565a9819483b70cfc01d416fa846067a0b3c21717dd04fe09782d70d361a6434e86a5001a05bc7d2823f02ce4124189831512b61e3c84783df02d204fc3fe416782de0b5c12382e505ae1ce429d816725ba0c4a0b7c16f024a1a9434e86990d3604bc16b830520920c4c4ad922104fa423c051823d07be076c37b81670e721c1c4648851259a) (q (ReplayFast.packedGroup 6 0x316062945f121a35744b040c58f561f746028faf17f50106059890f17fa17642e98699027a00ec338822d1676325c0ca804112c502ce2e9803f1f66300c01f8fb313ee08b40cf80c9045a174c2ec803f21263ecc05980c52bb60eec03e803b25ea2a3c9ec87df0fc21eb43af9569052618bc5fd80f928be14acb068bfc819308b42e985d9007e424c7d980b3018a576c1dd91670076067c97a80b516650316601819f163601f47e390330fc21d7c3ef87ad0076301c146862f28be2ff42949444816700e4602409b96662d5c586917514cd02663f0875f04e5016602c85d313a902461a0803a8113192c9ac4051873a0142029d08b0d1a426a020c6e3180500fe01f8671008207b40b94041807e176401d80531cfe19c42e980390d32133487d8b770d7a022410a8091027248cc02081570a860dba020c5d303a60104338844d23be052410089ac812300fc33884970d79014e029803f0ce212fc2248b59054502260ea881680a705fc01f40418082278a026c27b01c100fe01c8c83007e2374026403f809a00e41088053044a00fc003405380fe19e402680390422014c04d80b3007f00fc165405381c200e4108866d2ab21d543b091e105b61afa026c0ed00a61754116819b00a603240f4804d0baa02b401d804526d239fc00640538042014c03f80738382050a029c0210c0600e4108953f0286008403f84cf01c100e691e80390b92014c17785d1007601cc2e78021041604ec73f8045001a4d243ef87e10f421d7c0fb821b02cd01ce02985cf0011014e01c83a30072172402985cf00e64a8411685d12d72036c0108045290206dc1e54073845a1a64975811680a700e4116805306b2459c2e781a10042520402240538ba2014c01c923d254208b40398d351a7501ce2e781d3247a4a8433b869900fe392c2e085c5092e0562029c5cf24e248f201cc053247a06941168699084e10dc2e785c920b6008491380450d2a17f42bc80391bba090c08b806584162ec201cc5cf0b9200840d28427247a10dc82d9227008a15e434a85d1045a1ab401c962503221cb4899810d230a026400680f50a1a28da01cc5cf034a109c91e843720b6014c2e882f121260b2c032818b0072090407540658b9e424c91e82f10596098c0d28427086e416c2e4805305b2074c01c8e4b00e5014e91e81a50d3202242e485cf0042381405a9625080e0ff407b82f104c6098474582cb008a0b7c02c82a727c60b64039401583d2180c0104009825e04fc09e80091a6a231c00a904900e20d2c0dd8203041a003401d80210bb6014c02284e90605014e06887df0f421eb4187817b2bf6057200ac2d5069600244b984dd0126230407b8371007606ec09e8a8504063e74035807e8013002402282d502be14ac0298009008a1744108843d023a084c0e5822b018a485c038806505aa057c00a936f041a0034295834b0122142c0dd8021026602b40e08445013a05bc1a39280826706c42bb81670412180c5eb405381da0d2c1138050802b0024022811d0426072c11e813300a60052115d2171f15005600a80708397485ca6d4133823a08f40dd95ac823b002402282d50376090c11f804f06d900262e88211087210ac21e8133045e00240dd802105aa072c1068b85001a1f9408e8d5104560892117d2172b45072e2ee81ca8267485c0328e84823b04cc0dd802105aa08bc08e422b8456111434b81bb00421744108845701c108be2988cd0845701a405642298ba20842113c1bb0042089c3ee85d11f5e0842113c2d5044e1a5c0d1800c844f06ec010860317d100860108c56844b008412a42218042559210ec0210b8508460108c5a8417008415e420980423872101c021176907660108b7c8397008463341b1804255ea0d4c02115a1069e0109468834300844794191804223ba0c7c021181105ee0108cf082df00845e4416780422d6a0aec0211a09051e0108b3e82870084596414180422c5a09ac02116cd04ce0108a4e823b008452e410d80422152080c02115bd03d6010887681e3008463140ed804230aa075c021154103860108ba0815b008461c40a3804222ea04fc0211719026e0108a8a80ff00845044075804229d2039c0211381016601089da80a3008451e40458042317a01fc2d70a5606c2019c021054a2c02012cb0300190086075804500420094076892c804b011416c80250a56028c12391c12651009602282d900a2003402c8073033e09140128d37180600cc01f825910261f440128531008a008461280f112da254401d84d51866129c3e74073813e011202cc02500663162028c20d008b03ac01f802518a6011402880eb02020094a53880b2c9a2c9a022c0eb008a00945cd405181d6009454d404580661a0c7e0802500420114295820f00a220543bd88112516202c3ab81010d062c9c54d8c032ad2563c13596dd04f209a2022c033004a270c0228051101a194c6128a9b2d2204ca023cdc90bb501162948021041e1a0c0198fc1008a372402340458d0600cc7e08051101a04043298059001a01cc21c819f032221a40228021004a049403a40738d0600cc7e0804680b31a0c0198fc1008e1a0c0198fc1004a270c028880b0202194c90f8439033e05043e9804587fe12d403f4033807e0084341809b05c200cc022867b0a521a6c06490930d7a176caed8dc909f2) (ReplayFast.packedGroup 6 0x9ec335877480070d2c00181d300a9015e89f8159228101560448057000601a402a8449069647bc1b18019086e01dc047886d05a2069c17d820b2175023e10586fa811301a402a808f1a6a231c00c80a30a520b5c04483032512053407b40a3811e01a44638d3500320154180805700060d2c8f7837105a2069c84382992175023e02b80550dba1d64051834b1b3a023c04f80d500ea47bc16882fb17bd023e02b80030dba0ce47a680f900d24d7c25d808f004201548f780e9025e160410840a3a3de015c02a8cb2811f000c02b834b0351000e0348057000501a62ea8057003201a410581d3011e015c01084bd089214a493b962b041e0ce407c81470089023e02b805505960bec0d390ba80af12fc02a867302e611245ac405580aa174c02a80030baa01562948055115e015459380a32a72046c02b80550192074c271808f0df503262248141014654e40878d85010a4a3c19585d9014612fc02b8055028203e43408449003238cc62a808f09420a4c296875523023164a6e8c52811f2a6c0de8a0280ab028ca9c814100aa15d42bc808f16564edc087408f80aa050407c80a300ae11242ba85770af254e419c93671b0a023c34d8084811f173c57e4055814654e419c814101f2015c02a874b26ce26b202ac0a30bb24ae4a9c8353097e03248f781412532042402a83390892067c4918105118237740ad808f10fa4d8a047c19f1656546c286808f0201043e0848055097e4d8c3a882390be9032605184bf0d02481c21a85d91cd5028e0a0810f0212015c07c80c924ee0d4419c80a326c60114010820b028f38540a140c9819247bc1b8814100ae082c0e982d325323d6c035807e8193032493b814105ae015c0b492d3028d05a6064927705ae47bc0b482d7088d05a629d80f6828f082c0e9811d8df603da064c14108f61124064926d023a0e6c1af411d80ae47bc0a340c985ae061c06480b501ed03260a08109019204348af816912ce04720b4c05723de02ec86e81479b92051a064c2d700ae1b74090882b01923674086816a82833d340cf960d0042050430284492c3a09c41b88057028e050c0e2960b0ef2063c0c6930900fd051e10581d303b90506b06805701d503d603c852b004203d430180ec81eb14ac063850b003206c401086550faa03b407a87dd07760ef40228e8b0422050ca45807e81eb149400c81b100421954285881b0f6e14a4078819f285e02b206ac14105ba051a060c34702c50036062800d01aa03d40604167816a05e2097c04d051d044e28b813f03b611ca050c08b004100e62bb80390901011e023892080e33d2c0ac904080371084089400f81f2149416b8169025e0cec00780f70306482c00d80a0801f149407c833b025e028400d820f001e0b5c0b480710302043405541638caa11da039c0730041057e852815713c502ae06280aa82bb0e2c1bc403b86ee00ea0acc38f0075055e1c8803a82a70e4c01d406b80d600ea0a4c345007504fe256803a82770e3401d4133894a00ea08ec4df0ab5044e26f83de821b137c904400d8a060032080c507001903d62a6800c81ab154400640c98a820032063c51f00190316228800c816b1a7400640b38c7a087a058c6a70ae101460938050813319b48f0408f883202c2044c019151101e600c8fc080cb1a645f2405180b6023a023c59511d1010606a8152807f006424c40038032000a01cc6a125f900ce1db92df01ba556c87d4019806600fc8498039192a477ca1580191a7500e6023804100a200fc84995db0066176401c8b8f0ce21af48b385d303a600ec1168699016a031c23281ab01120f6427e81cf02ca392ca8e81fa80a3011c01f80410066176433885d300721a64567852b016a4354227872d097e135c347911b2c820212023c0330ba6176401d8699027a065448780330d3248bc09e82d90bb2174c116819301b6477c97b929127aa418c36c4041807e08b40cf8041008e00cc2ec803b0ce2174c01c822d00a2019426b837f0966026403c85150a1a217405980b513f502ce02080330ba6176401d804700a208b401c806509ae0dfc04c818d016629848fe8b28816700cc2ec803b008e0104028822d0072174c03284d706fe19c4259809900f21434006844b0a520704b05877914f647ca04cca9b14062c9c0de83c080f3063403c8099165247f44e340999c8e15a203cd24b0ff215a2032c117164230cc61a8a9513fa02649ec40518066176401d85d300721a6416c813d245e243c7f6850b183e30cc61a89890019011e01985d9007608b402085d308b6045c0cf8113164e19c43718d5d06fd00ce01c822d042200fc02882a5004215dc023845b022e00cc0598064806700fc0288079212619ec1f58032808f01e401f8051054a008401c80c50c0a011c08040c580a200fc152820b0072084401f8051054a02cc116802100f215dc5d88047022d01e601f8051054a00e410881a901da01e4059c0210c52050c0758221298901e601f8051054a00e4108822d004215dc1058bb10a2a067a028c22d0d3207a409e890f041a00840ec8079186204d4028817a80f308340ec8699027a07a401080390422222407640418082063c9ed803e808302cc0208253007d0106059890f0d3204f42ec803b00821e4c16c81a3001a2ff4222922f0a1600e4116803f018a2cf4599816300f1)))) (q (q (ReplayFast.packedGroup 6 0x3d4407182d902e20f2a009c00d023e00fc00880210192060c00183af2b660da43cd8f5b0026007c0718f50803f0084001803f030640e41b44013a07200f2008c00d0022047c03380210192000c0c0803f0916004c8318a492266040c012802c80270084245849100ce01840c18003001a0604725802b21e60ae40e78159033234d400983f9026e17e400f4013809201e2008c0210922008406481830022018c47d401180c20084064818300060034008815900260144093804500d2047c83195e5217a00fc1e580e2808b00840c18003008a10141fc8403001a00842478121020e02ac03a816480a30184010818300060034029804507f2100c846848f0242424405584eb00ea415a009c0a500410046010848f007e003408f915700c200840648183000645645b0908b00ae452c057801100a257940098068802300840c1817701a601840648003002201c4219806700b60f9409e80950dd6078c12482570432442202bd08b004203240c180031f7a0da420290410022403a028d00d02b2403a024cf8703fe4482012c04f03a60b6496b400d8042060c01080c90042027c248803f003237fc03d853b02fe03040a28007004a048c06180b7030a231c006804900a23ef402b4049813e00640244051804201ec6ff848f00320142012c17f004201ec29d809f028a0304001848f092200fc00c80e727aa2acc725806900a623ec5058127033e4ea40124057834e015a028c1a7141645248a38f8520ce40f484385310a6e096c02840bb818e068a05cc00302e9029606488fa812f000c1b4405780ae3e12024c0070262025c0cd40238316012401181d6812f001c05280970b664b82015c5212245009e0708b2e804703740114009836206e408680088047007401f80db00464ca416c81d28047027c05d802b071202f4001843f003200fc0c98b75030205040c4843701b6009c158864b003a00ac01196bb017602e40da929b079606ca013d3f7003a00ac01196bb0302009c084810b039a040c1208add159e49b4296810511f600f40dd4105926e045c0b48be700fa041482f4169837602bc4fe813f219504360ac81a8817b00fc05d802b013e0e2421f8019017207d405b816916ea009c05e810d018e068c0e981cb248a4fdc02681a7034a065409989e28397054401040bd82fe008405e80db117d06ee98c89e302ae04ec7ae41b98276054c7bf41b19efa44bc0ab91308357006450540ad832a022c0d0409b815a026a071c0ad053102ce05680b28013038c00441a988b20022032c0ad00c901ee03d8008834f02b45df41a5815a33a20d1d22f00110686056948c833702b462e407d815a01f20cac0ad1119064e05696d4832302b477f418fa05600220c4c2c50011061e26d80088307132400441818cea00220bfc673001105ee0568ca482f302b450b4175815a2ff20b9c0ad141d05be0568c7682d702b417d4169815a0be20b3c0ad1679058e0568a1a82b702b45d44151815a0b220a3c0ad1431050e346800882831a3c0044135815a26ba097c0ad1945047605689f6823702b458d4119815a300a087c0ad1809042608c81b8820316a43cd40f1801202d42e980f115b103d606381d081e3031c91740ef80e604ca076c073020903ae3028a5a81d3002434985af0ba62c4a070c0ad29b22c6a064c4cd0011014e00484a30d1a014c4988159211103062628008817b05cc00440ad82fe0022043c003010d027e2e78008811b022c1da407fa40e0022019c033001101e685f90bd02b23d6a03ac0ef021901ce2ec800880db03f406780bc809b01340368f9502a645b2036c13b02b23e62026d1691f26055c8b2404593a60022010d117001100560358204801f180c007400980060022007c09119590036036800c801302b40a1807301fa0dc40a1800f00420114160804d003206c408b8aad001200543d191d902020a32039c1430032011400481b1001e045c55680150439003e02281510012074c105800f00e6378c0c44073808a149416b8151001200840e9820b08724b4c08e40218032011400480211f82074a010c0450012006403f8073022e030404f80750d26032403c80210b5e08a404640c1818203260228009020103060228e5101820b5c29580f68183393c039811700f20114004801501da02b406080ea80e701fc022815100e639440c440c18042088406040a184fe07c2046c135002a4f9c046404582860324022811701422ab400c8015036202b40cf80eb0d461d7c070813300fe06f40b185d50041038600c81b1221618bcab4807e8193011408b80a1002a00640d8807f03d200840398162808b02b40a181510042028400c801501921d6c3ee80f101ea011499280ea8193063c0a880210142006400a80f101ea011407581c501920a343f08372808b0544349802103a205f402280b50af2143c074869081931d243bd81510d2600842ae81c5293e058c07e80ff0a2e05d4135807e814302b40a180e1014203b41a380c881431c2c21880a081c30054070803f0042022c21c819e81c300640d88d6d06e2144c0808af702360382080c03f041503a60e0807e81ab143c0b381168147077c5f140158146005401f81a8802b028c00a80ec819307a401040a380f2008430280eb00f200842fe80d90089023e00181168113076c03bc133274901a6038903e80ab) (q (ReplayFast.packedGroup 6 0xbe06c8b568057195433580010d2600ac16e802d103629bc35c82e30ec2094406b841702ee00c4309948103f20a6a016c6b10a1605ac0d1814f09da3252015c001021d00960008007004a1ac400f802b02ce066c335827b099e1d543b0829e8057000416e802314e218140f381bf046a1ddc10387d925ce2cac6d9859c80470b74000827b099e07042498755025a53f420b876102ee094406b80312616184a00fc9d7028e26f430281c52946020c09696070a16158400f8a4a803b06fc5384009813e2faa003c001013e2e72000c073007e1824000802b173e000c000802b001200740128125008a1ac4349800713ce21244f689c5011622244f293b9004600b44d58041090100b67d289e4804716b43cd81d327aa008c1118591005a16cc3ff804f2031001e0158009003a16b403080450d6200bc3cd802303fa001a017c5ad0056002400e81af00c201140af402380c24f4c0b5804d015a43d40ab90f8803b16b4304800100560072004c5ad0c1200040158009003b0aec5cf4009807e1ac4304800100560074004803302d616b44f88115034e16447ca81f300b90026019803f003a00ac00086090012007401580010b5a1ac4011815b022a16440f9816b28f6017a011c01d0056000435881c1022a16b42c881f302d6009c02f401d803a01cc2d68609000200ac01193d30d6200fc0178bed0072000c08040399f36022c0018bd4805f00fc0e985ad27a601142c8905302d601347cd80030159008e022803f00450076015802500e605fc0228049007e16b437d8f6300aa3d7c0f98053027600747ae8003026d00ae2d68047008600ac01c8073007e00bc0e98b8f00ae23ec01e805103a6054c0ab90c9263243cc2fc83f9012d015e2d68043005601cc01c8b8f007e074c023813f00ae01e4095815302ae40c48648003144101e60158043007201cc01f813f00ae16b45c781d3005e0146028805480af01e4043805680f3000c10b403980e600ac0218047008a16b401c803f007a074c03c8b8f219901e602285b300a242a201cc02b008a00fc01781d3007201ac7b18075a49606f40df8b26807300ac01f8693135a271c501803901fa01c600189fc80af000c4e7402f808e4b7a015c04300d201cc01f802b000607442858a03164e01ac0178c33027e01b2017c119031a00ba015c02b00e6010c2fb80690d36011c02286b10d26000c16c81d100ae048403a80930a16064424b8079138e2c84035813f055100ae021806900e61a6c02380450b5a1a4c03885f921e6000c16c81d10126142c015807500f2271c590806b027e3dbc15485b309363e8203ac091011601d203cc57700f203f409f93111ac21eac3ee956f027a27ea03cc00f00eb04f460f40718b2217cc01f82d9297901be12f91fd024e00e2034c04706fd017e7ca805d8b663d9a021c609140e000c02140559eae16cc7af404380e6011c1bf803f1656315461b8577011603f43a540098a0a2fb2000c0090002046a004c0730002002416e804303ce077c3bc87650535010e001803f0d2627544e786050116222465689cd008310d408b402f800a067a004c001001200fc59340098002271c2bb82dd0cd2077c004805f070500260ef82dd053619542bb8009005e0a0c14081df05ba0a54304860f0c2219a42d687630ece1b6c3b287d90fd220d43bc94311c220c24185826f02ee07946dd8791008200ec0f781c30292167a020c15d076e0ea418c859f03fe3da48bb8f72805f19a434988010ec6599a004c57702fe011416e860f0c2219a4221862f0012077cb3387f70ece14b43f4889d2861002631782dd0cd20a7c3b3802f0fd2017407940018c1e184433480010082015416e800900ba077c02140558002015404e811c80ab02e400080690b6611543eb875500aa019e7d7827b00c615dc2ca956f0b3e019c22e921480d315dc13d866900d216ec3f586db054101a60ef811c80cf468407c807d207205ca031c6a108c2117c2c0828e80b70deca504055800601cc045817480830004a518605038a54fa000c6b10002010401f822304f60a5403e8179051a1d543b081a10131010601f82dd000209ec81d8a02800309ec14a860f0c2216b4358800103be0094092800b05ba124cb3380550ec61d940bb87570ef252841848041007e2a6c0b580331ece0b64037400b807e0462000c001007e05e2000c27b0c2219a416e805b0002002c0539037032e1d940e487790e42484c184405b85ba183c308866900872adc017c6db0eca20d43bc91ed061600bc18440098aee09ec16e866900aa0a743fb81770ec61d9c3b287570fd21de426785bb0612017c02140078012001a02bc085000d014e0d6800680a30ac400340498272001a023c189000d01160a1800680570ab4003402582a2001a010c2dd04f635ba00fc1870199001e03f800680274d9c008c0fd06fd00360458cb8800f027c01084910026003401f8011004203240c18181003e06dc36381d301662dc47c48f8705b23e447bd8f51082a035c128848f09163e3c0f0817721e60794ab88006803f004c01f80110042032400f8025007a433c7ad4025807e0084064818300060b64049853b1f0e03dc023817125ed007e009803f002200840c18003003e00947c38f5b015e392c7a890f31ab6038a012c0cb0041007e00880210192433c01f853b1eb6) (ReplayFast.packedGroup 5 0x4400e8001001e0704016852b027a074461b8661131a0b6c1dd814c805b000c0088175003a003c0138693004b000c0ba8b95152a011c037837e803b004400e402180e601aa00ec003003230ea008c01d008e003c0088024803b00640108ba30d26222400e8021172500760008669001e00742bb804502fe01cc04583990fca20b42da86b506ea14b42508435018a14c40cf4025801e0074039857701161d2a00ec00f004a23ec07e802b005a1a84039808b268e1f7c3d6801d0c5e11ba016c00f004a23ec00c8a0b004201cc07e80010cd215dc045813f26221eac3d287dd0fd246042cf85b50b6e071c01d91a101421ada012c00f0032282c3498021008e01cc045888913ca00940b0951b135603644f8402580060102010c073001e022c0168001005e1a4c2d1866d04f615dc32c80250fb21d5c4008faf01a2019c2228031004226cc05f89be804b000401786930b4619b413d85770fca20b42da945706ea04d401980df0f66058c301869b004900ce0bf804508863cec250402f87321f94894402d811615dc00c8a0b0382016a00ec08b08de018c8d0400f813e00bc001802d003a1a4c039800f139e04cc02c819f111210d44e6402f801e275a016c003003a1a4c039800f139e027c02c89d7011622244e68435022e00b4001800f139e007434980eb135100b6001800f139e01cc0cf8133022e0064505803f13aa022c018853123e1003e01f800e804f00040ef82dd004d003e0078b26805701cc09f4027a8ae2f8c417862d1d35007600c8b2e801f0064597800300e6027c08d801d008e248c035800f005629a45b2802727b100ae0078073003a011c491806b0236022c5309231004f4f5c01b400f800601cc00e809f001e2d9401396a505b20352013c003008e248c5b2808b027e1a4ca8d8a5b1656180c017400f800601cc3498027001e2c84045951b16561a6c09e8b1e804f000c590850f0061007600c801d0056009c016402b800600742ca800702361a4c039809f00560b74a2b866b105a20bc3ec87a70fce44a45b2808b01a22cac019819f086a00d45ab403380062d9403b80f48057000c587808b162a1a4c007951b161a0364595401d80061654003809f003a045c019811b0096515c0158a708067297c0748b14803b1654003801d086a000c3508073013e052c04d96a50a2e0554587401d800601cc04f84350296236c04d869300e6027c007801d237d00c605a80ba805720c48944025827a05ca011d2150eaa1d8455b4017833a005a003c09f000e00046294007800228140128001000e00ac2fe8603004605ec06c816e8047001c00080250056180c2fe80231656))) (q (q (ReplayFast.packedGroup 4 0x343348001004a000c0188bd117c214c435a882d0f4e1ee41ad83bb00ca04f45e1807301110036008800d00323552006c003002230cc0778003002230cc08b8021008e003c00e80150cb200640188bef06d609ec07c80270d3604f400681df0cda111423582c70f490036039800c804f000c3368c33088a1a5c08b8d630afa23443188e2f286a1efc0b640218006003c00e80150022006401f837f004e045c0158c331aaa0634254802100d900ae00182230cd200040158c31031a03b43e280f0805700ac0018117019e1f340cf81290061009e1bf803f002a0044001817d00e60114058802b186500760088026802b000c008800f003a06ac0168047003200fc57d89a1186604bc08880fd04d60a4c3ad928b00e60052016c01d03560044007803f00322bec097883f17dd0076008801d004f00fc501401d807e009c0088b9b001e007403480fd005a003c008801d005e1ddc03a82930eba1eb454d826b1a2e067c21a807302263092017c00f0eae0a4c0de924a805b00fc0088118804f0004008800f04f6077c5dc800a804b09ec16e80a2803b0044001803f18650046001800f002205d400e8693005e009c0128003002200b40198603183d00ce0018011003a003c017802d0d263ea460f8511006100be0088070805b000c00889fd0006) (ReplayFast.packedGroup 3 0x3c07e80070002143c0468a04800f00046294005801e000402380051abe2fcc0d5808b04f6133c0e0930b0eb6168c6b387dd15fe1a6c054813d1a1d0016023800f000a0004003800b14a6002413d956123d207e45dc400b808e001c00780050002022c00581c103d600340478517086a2f12006c693001e0004072802929022a1c5e280d917e1002e3498047001e00044f7884f04f6008c335956128ae47a45dc801f01fe03ec126882d0062005c28784450af63a42001c003186900260008008800b027c08780018022002c01f80010042011c00a818f000a00c40be843500360192000c021008e003c00e80150022)) (q (ReplayFast.packedGroup 1 0x40028007011600244d283ab00160e9c48d808f133600c40148133010225fa005c013001d0026003808b001e03f400480310002003c9b38a9c8013) (ReplayFast.packedGroup 0 0xe600fc04f80050002000a002c019001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40168 : (runProg 6 (evenMask 217) (s40168,get4 s40168 0) p40168).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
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
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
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
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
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
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6239 := (m.poolC false [12, 17] [60] 0 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6251 := (m.poolC false [12, 23] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6459 := (m.poolC false [20, 30] [60] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  intro h28 h29 h30 h64 h75 h78 h80 h84 h90 h93 h104 h107 h116 h118 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u14 := (R u78 Z652 78)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s40168 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3835,Z6976,(R u1 Z3 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5108 u29 29) u84 84) u93 93),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1957,(R (R Z5514 u29 29) u93 93),Z1957,Z1957⟩,⟨(R u62 Z2781 62),Z6244,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4267 u90 90),(R (R Z7424 u28 28) u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1250 57),Z5214,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2185,Z5610,Z2185,Z2185⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6420,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4760 u84 84),Z7620,(R Z461 u14 14)⟩,⟨Z1604,Z5308,Z1604,Z1604⟩,⟨Z2342,Z5732,Z2342,Z2342⟩,⟨Z3412,Z6570,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z745 71),Z4855,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1791 u43 43),(R Z5406 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2535 121),Z5976,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3633,(R Z6833 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3876,Z7024,(R u65 Z28 65)⟩,⟨(R Z1075 u93 93),(R Z5128 u84 84),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u71 Z2018 71),(R (R Z5534 u29 29) u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2940 57),(R Z6298 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4380 u29 29) u93 93),(R Z7483 u80 80),(R u78 Z291 78)⟩,⟨(R (R Z1365 u11 11) u28 28),(R (R Z5233 u29 29) u93 93),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨(R u107 Z2236 107),Z5639,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u62 Z3191 62),Z6462,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u107 (R u75 Z538 75) 107),(R Z4784 u90 90),(R (R Z7689 u28 28) u88 88),(R u107 (R u75 Z538 75) 107)⟩,⟨(R u1 Z1674 1),(R (R (R Z5330 u29 29) u90 90) u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2386 126),Z5767,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3491,Z6620,Z3491,Z3491⟩⟩,⟨⟨(R u1 Z823 1),Z4893,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z1851 104),(R (R Z5429 u29 29) u93 93),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2585,Z6008,Z2585,Z2585⟩,⟨Z3677,Z6865,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4027,(R Z7130 u28 28),(R u1 Z44 1)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z5165 u84 84),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u104 Z2078 104),(R (R Z5561 u29 29) u93 93),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u121 Z2956 121),Z6350,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4437,(R Z7527 u28 28),(R u71 Z326 71)⟩,⟨Z1426,Z5254,Z1426,Z1426⟩,⟨(R u107 Z2272 107),Z5668,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3260 u128 128),(R Z6500 u88 88),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z587,Z4807,(R Z7734 u28 28),Z587⟩,⟨Z1724,(R Z5352 u90 90),Z1724,Z1724⟩,⟨(R u107 Z2428 107),Z5824,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3525,(R Z6700 u119 119),Z3525,Z3525⟩⟩,⟨⟨Z879,(R Z5071 u84 84),Z879,Z879⟩,⟨Z1888,Z5457,Z1888,Z1888⟩,⟨(R u116 Z2643 116),Z6056,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3750,Z6895,Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4200 u29 29) u93 93),Z7337,Z141⟩,⟨(R u71 Z1169 71),(R (R (R Z5194 u29 29) u90 90) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2143,(R (R Z5583 u29 29) u93 93),Z2143,Z2143⟩,⟨Z3018,Z6380,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z392 1),Z4551,(R (R Z7587 u88 88) u119 119),(R u1 Z392 1)⟩,⟨Z1563,Z5276,Z1563,Z1563⟩,⟨Z2297,Z5703,Z2297,Z2297⟩,⟨Z3352,(R (R Z6532 u88 88) u119 119),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z695 78),Z4831,(R (R Z7765 u28 28) u119 119),(R u78 Z695 78)⟩,⟨Z1755,(R Z5375 u90 90),Z1755,Z1755⟩,⟨Z2458,Z5858,Z2458,Z2458⟩,⟨Z3572,Z6800,Z3572,Z3572⟩⟩,⟨⟨Z935,(R Z5089 u84 84),Z935,Z935⟩,⟨Z1922,Z5488,Z1922,Z1922⟩,⟨Z2723,Z6114,Z2723,Z2723⟩,⟨Z3783,(R Z6934 u80 80),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3858,(R Z6986 u88 88),(R u1 Z9 1)⟩,⟨(R Z1044 u29 29),(R (R (R Z5113 u29 29) u84 84) u93 93),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1975 u118 118),(R (R Z5519 u29 29) u93 93),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2836,(R Z6252 u88 88),Z2836,Z2836⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4288 u90 90),(R (R Z7445 u28 28) u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5218,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 Z2216 107),Z5615,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6427,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4768 u90 90),(R Z7645 u28 28),(R u78 Z473 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5314 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2347,Z5739,Z2347,Z2347⟩,⟨Z3433,Z6578,Z3433,Z3433⟩⟩,⟨⟨(R u71 Z751 71),Z4862,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1814 u67 67),(R Z5413 u90 90),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u121 Z2544 121),Z5984,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3644,(R Z6841 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R Z7035 u119 119),(R u65 Z32 65)⟩,⟨Z1080,(R Z5138 u84 84),Z1080,Z1080⟩,⟨(R u104 Z2061 104),(R (R Z5538 u29 29) u93 93),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u57 Z2944 57),(R (R Z6308 u80 80) u88 88),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4392 u29 29) u93 93),Z7497,(R u7 Z304 7)⟩,⟨(R u75 Z1370 75),Z5237,(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨Z2255,Z5646,Z2255,Z2255⟩,⟨(R u126 Z3205 126),Z6472,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z559,(R Z4789 u90 90),(R (R Z7694 u28 28) u88 88),Z559⟩,⟨(R u65 Z1694 65),(R (R (R Z5335 u29 29) u90 90) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z5773,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3503,Z6638,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5057 u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 (R u104 Z1856 104) 116),Z5437,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R u116 Z2602 116),Z6020,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3710,Z6878,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4132 u84 84),(R (R Z7136 u28 28) u119 119),(R u65 Z64 65)⟩,⟨Z1129,(R Z5172 u84 84),Z1129,Z1129⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5566 u29 29) u93 93),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2960 121),(R Z6358 u88 88),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4467,Z7539,(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5260,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u107 Z2276 107),Z5685,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3319,(R Z6508 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z599,(R (R Z4815 u29 29) u93 93),(R (R Z7740 u28 28) u119 119),Z599⟩,⟨Z1734,(R Z5358 u90 90),Z1734,Z1734⟩,⟨(R u107 Z2433 107),Z5831,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3534,Z6725,Z3534,Z3534⟩⟩,⟨⟨Z887,(R (R Z5075 u84 84) u90 90),Z887,Z887⟩,⟨Z1897,Z5462,Z1897,Z1897⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6068,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3757,(R Z6917 u80 80),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z160,Z4224,(R Z7356 u28 28),Z160⟩,⟨Z1187,(R Z5198 u90 90),Z1187,Z1187⟩,⟨Z2151,Z5591,Z2151,Z2151⟩,⟨(R u57 Z3029 57),Z6392,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4624,(R Z7591 u28 28),(R u65 Z418 65)⟩,⟨(R Z1579 u29 29),Z5288,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2308,Z5710,Z2308,Z2308⟩,⟨Z3359,(R Z6542 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z4839,Z7772,(R (R u78 Z701 78) u80 80)⟩,⟨Z1759,(R Z5381 u90 90),Z1759,Z1759⟩,⟨(R Z2477 u64 64),Z5871,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3579,Z6810,Z3579,Z3579⟩⟩,⟨⟨Z943,(R Z5094 u84 84),Z943,Z943⟩,⟨Z1931,Z5493,Z1931,Z1931⟩,⟨Z2740,Z6124,Z2740,Z2740⟩,⟨Z3789,(R (R Z6945 u80 80) u119 119),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3862,(R Z6995 u28 28),(R u1 Z15 1)⟩,⟨Z1050,(R Z5117 u84 84),Z1050,Z1050⟩,⟨(R u7 Z1993 7),(R (R Z5524 u29 29) u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2843,Z6268,Z2843,Z2843⟩⟩,⟨⟨Z247,(R Z4311 u90 90),(R (R Z7450 u28 28) u80 80),Z247⟩,⟨(R Z1312 u28 28),(R (R Z5223 u29 29) u93 93),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 (R u75 Z2224 75) 107),Z5627,(R u107 (R u75 Z2224 75) 107),(R u107 (R u75 Z2224 75) 107)⟩,⟨Z3124,Z6440,Z3124,Z3124⟩⟩,⟨⟨(R Z490 u90 90),Z4773,Z7660,(R Z490 u90 90)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5320 u90 90),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u62 Z2356 62),Z5748,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3445,Z6592,Z3445,Z3445⟩⟩,⟨⟨(R Z779 u14 14),Z4867,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1827,(R (R Z5419 u29 29) u93 93),Z1827,Z1827⟩,⟨(R u121 Z2551 121),(R Z5992 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3651,(R (R Z6847 u28 28) u119 119),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3884,Z7088,(R u1 Z36 1)⟩,⟨Z1089,(R Z5144 u84 84),Z1089,Z1089⟩,⟨(R u120 (R u104 Z2068 104) 120),(R (R Z5544 u29 29) u93 93),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u57 Z2948 57),(R Z6318 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4403 u29 29) u93 93),(R (R Z7512 u28 28) u88 88),(R u7 Z316 7)⟩,⟨(R u75 Z1375 75),Z5242,(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨Z2259,Z5653,Z2259,Z2259⟩,⟨Z3211,(R Z6490 u119 119),Z3211,Z3211⟩⟩,⟨⟨(R Z572 u28 28),(R Z4794 u90 90),(R Z7708 u88 88),(R Z572 u28 28)⟩,⟨(R u65 Z1701 65),(R Z5340 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2404,Z5782,Z2404,Z2404⟩,⟨Z3510,(R Z6652 u119 119),Z3510,Z3510⟩⟩,⟨⟨(R u65 Z854 65),(R Z5061 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 Z1860 116),Z5444,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2631,Z6030,Z2631,Z2631⟩,⟨Z3725,Z6887,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4171 u84 84),Z7159,(R u65 Z68 65)⟩,⟨(R u7 Z1139 7),(R Z5177 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5571 u29 29) u93 93),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2964 121),(R Z6364 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4488,(R Z7563 u119 119),(R u7 Z337 7)⟩,⟨(R Z1445 u84 84),Z5266,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2280,Z5691,Z2280,Z2280⟩,⟨Z3324,(R Z6512 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4820 u29 29) u93 93),(R Z7745 u28 28),(R Z625 u29 29)⟩,⟨Z1740,(R Z5365 u90 90),Z1740,Z1740⟩,⟨(R u107 Z2440 107),Z5839,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3548,(R (R Z6783 u28 28) u80 80),Z3548,Z3548⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5080 u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1903,Z5467,Z1903,Z1903⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6078,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3762,Z6923,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z164,Z4232,Z7377,Z164⟩,⟨Z1203,(R Z5203 u90 90),Z1203,Z1203⟩,⟨Z2161,Z5600,Z2161,Z2161⟩,⟨(R u121 Z3045 121),(R Z6406 u88 88),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z4679,Z7597,(R u75 (R u65 Z427 65) 75)⟩,⟨Z1588,Z5294,Z1588,Z1588⟩,⟨Z2318,Z5715,Z2318,Z2318⟩,⟨Z3376,(R Z6554 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z705,Z4845,Z7784,Z705⟩,⟨Z1763,(R Z5393 u90 90),Z1763,Z1763⟩,⟨(R u104 Z2491 104),Z5954,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3611,(R Z6819 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5098 u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z1947 u40 40),Z5499,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2745,Z6134,Z2745,Z2745⟩,⟨Z3805,Z6955,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,Z7009,(R u65 Z20 65)⟩,⟨(R Z1070 u93 93),(R Z5122 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5528 u29 29) u93 93),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2851,Z6284,Z2851,Z2851⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4371 u29 29) u93 93),(R Z7468 u80 80),(R Z271 u14 14)⟩,⟨Z1359,(R (R Z5228 u29 29) u93 93),Z1359,Z1359⟩,⟨(R u107 (R u75 Z2230 75) 107),Z5633,(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6452 u88 88),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u107 (R u75 Z526 75) 107),Z4778,Z7669,(R u107 (R u75 Z526 75) 107)⟩,⟨(R u1 Z1663 1),(R Z5326 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2377 126),Z5762,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3470,Z6606,Z3470,Z3470⟩⟩,⟨⟨Z783,Z4883,Z783,Z783⟩,⟨(R u104 Z1845 104),(R (R Z5424 u29 29) u93 93),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2579,Z6000,Z2579,Z2579⟩,⟨Z3663,Z6852,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3995 u29 29) u93 93),Z7112,(R u1 Z40 1)⟩,⟨(R Z1102 u30 30),(R Z5151 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R (R Z5549 u29 29) u93 93),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u121 Z2952 121),(R Z6328 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4415 u29 29) u93 93),(R Z7518 u88 88),(R u71 Z321 71)⟩,⟨(R u75 Z1381 75),Z5247,(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R Z2264 u43 43),Z5659,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R Z3234 u64 64),(R (R Z6495 u28 28) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u75 Z580 75),Z4802,(R Z7720 u88 88),(R u75 Z580 75)⟩,⟨Z1712,(R Z5345 u90 90),Z1712,Z1712⟩,⟨(R Z2423 u43 43),Z5818,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3519,(R Z6670 u119 119),Z3519,Z3519⟩⟩,⟨⟨Z869,(R Z5066 u84 84),Z869,Z869⟩,⟨(R u116 Z1864 116),Z5452,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R Z2636 u52 52),Z6046,(R Z2636 u52 52),(R Z2636 u52 52)⟩,⟨Z3735,(R Z6891 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z87,(R Z4191 u90 90),(R Z7301 u80 80),Z87⟩,⟨(R u7 Z1146 7),(R Z5182 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),(R (R Z5576 u29 29) u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6370,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),Z4524,(R (R Z7578 u28 28) u88 88),(R u71 Z361 71)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5271,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2285,Z5697,Z2285,Z2285⟩,⟨Z3337,(R Z6522 u88 88),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4825 u29 29) u93 93),(R (R Z7753 u28 28) u119 119),(R u78 Z683 78)⟩,⟨Z1749,(R Z5369 u90 90),Z1749,Z1749⟩,⟨(R u107 Z2446 107),Z5846,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3566,(R Z6795 u88 88),Z3566,Z3566⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5084 u84 84) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1914,Z5472,Z1914,Z1914⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6092,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3776,Z6928,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4251,(R Z7405 u80 80),(R (R Z190 u67 67) u84 84)⟩,⟨Z1235,(R (R Z5208 u29 29) u93 93),Z1235,Z1235⟩,⟨Z2173,Z5604,Z2173,Z2173⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6412 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z440,(R (R Z4752 u84 84) u90 90),Z7608,Z440⟩,⟨(R Z1600 u93 93),Z5301,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2332,Z5727,Z2332,Z2332⟩,⟨Z3385,(R Z6560 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z719 7),Z4851,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1787 u43 43),(R Z5398 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z2512 57),Z5968,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3616,Z6825,Z3616,Z3616⟩⟩,⟨⟨Z971,(R (R (R Z5103 u29 29) u84 84) u93 93),Z971,Z971⟩,⟨(R u104 Z1951 104),(R (R Z5509 u29 29) u93 93),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z2769 u118 118) u119 119),(R Z6168 u119 119),(R (R Z2769 u118 118) u119 119),(R (R Z2769 u118 118) u119 119)⟩,⟨Z3824,Z6965,Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3840,Z6978,(R u1 Z5 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R (R Z5109 u29 29) u84 84) u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u104 Z1961 104),(R (R Z5515 u29 29) u93 93),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u62 Z2789 62),Z6247,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4271 u90 90),(R Z7428 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1251 57),Z5215,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2186,Z5611,Z2186,Z2186⟩,⟨Z3071,Z6424,Z3071,Z3071⟩⟩,⟨⟨(R Z462 u14 14),(R Z4761 u84 84),(R (R Z7633 u28 28) u88 88),(R Z462 u14 14)⟩,⟨(R Z1605 u93 93),Z5309,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2344,Z5734,Z2344,Z2344⟩,⟨Z3413,Z6572,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z746 71),Z4857,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u107 Z1793 107),(R Z5407 u90 90),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u121 Z2538 121),Z5978,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3635,(R Z6835 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3877,(R Z7026 u119 119),(R u65 Z29 65)⟩,⟨Z1076,(R Z5132 u84 84),Z1076,Z1076⟩,⟨(R u71 Z2021 71),(R (R Z5535 u29 29) u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2941 57),(R Z6300 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4383 u29 29) u93 93),(R Z7491 u28 28),(R u78 Z293 78)⟩,⟨(R (R Z1366 u11 11) u28 28),(R (R Z5234 u29 29) u93 93),(R (R Z1366 u11 11) u28 28),(R (R Z1366 u11 11) u28 28)⟩,⟨Z2242,Z5642,Z2242,Z2242⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6464,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R (R (R Z4785 u29 29) u90 90) u93 93),(R (R Z7690 u28 28) u88 88),(R u75 (R Z540 u67 67) 75)⟩,⟨(R u1 Z1675 1),(R (R (R Z5332 u29 29) u90 90) u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2388 126),Z5768,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3498,(R Z6626 u119 119),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z840 65),Z4896,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 Z1852 116),(R (R Z5430 u29 29) u93 93),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R Z2586 u52 52),Z6014,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3703,Z6870,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4047,(R Z7131 u28 28),(R u1 Z45 1)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z5166 u84 84),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2083,(R (R Z5562 u29 29) u93 93),Z2083,Z2083⟩,⟨(R u121 Z2957 121),Z6352,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4440,(R Z7528 u28 28),(R u71 Z330 71)⟩,⟨Z1427,Z5256,Z1427,Z1427⟩,⟨(R u107 Z2273 107),Z5670,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R Z3261 u119 119) u128 128),(R Z6502 u88 88),(R (R Z3261 u119 119) u128 128),(R (R Z3261 u119 119) u128 128)⟩⟩,⟨⟨Z588,Z4809,(R Z7735 u28 28),Z588⟩,⟨Z1726,(R Z5353 u90 90),Z1726,Z1726⟩,⟨Z2429,Z5827,Z2429,Z2429⟩,⟨Z3528,(R Z6708 u119 119),Z3528,Z3528⟩⟩,⟨⟨Z880,(R Z5072 u84 84),Z880,Z880⟩,⟨Z1893,Z5458,Z1893,Z1893⟩,⟨(R u116 Z2647 116),(R Z6058 u88 88),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3752,Z6897,Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z155,Z4207,(R Z7347 u88 88),Z155⟩,⟨(R u71 Z1172 71),(R Z5195 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2145,(R (R Z5586 u29 29) u93 93),Z2145,Z2145⟩,⟨(R u57 Z3019 57),Z6386,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4567,(R Z7588 u28 28),(R u1 Z395 1)⟩,⟨(R Z1574 u29 29),Z5285,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2299,Z5704,Z2299,Z2299⟩,⟨Z3353,(R Z6534 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z696 78),Z4832,(R (R Z7767 u28 28) u119 119),(R u78 Z696 78)⟩,⟨Z1756,(R Z5376 u90 90),Z1756,Z1756⟩,⟨Z2461,Z5859,Z2461,Z2461⟩,⟨Z3574,Z6802,Z3574,Z3574⟩⟩,⟨⟨Z938,(R Z5090 u84 84),Z938,Z938⟩,⟨Z1923,Z5489,Z1923,Z1923⟩,⟨Z2725,Z6116,Z2725,Z2725⟩,⟨Z3784,(R (R Z6936 u28 28) u80 80),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3859,(R Z6992 u28 28),(R u1 Z10 1)⟩,⟨Z1046,(R (R (R Z5114 u29 29) u84 84) u93 93),Z1046,Z1046⟩,⟨Z1977,(R (R Z5520 u29 29) u93 93),Z1977,Z1977⟩,⟨Z2837,(R Z6256 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4291 u90 90),(R (R Z7446 u28 28) u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1296,Z5220,Z1296,Z1296⟩,⟨(R u107 (R u75 Z2219 75) 107),Z5616,(R u107 (R u75 Z2219 75) 107),(R u107 (R u75 Z2219 75) 107)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6428,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u78 Z477 78),(R (R Z4770 u29 29) u93 93),(R Z7646 u28 28),(R u78 Z477 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5315 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2348,Z5741,Z2348,Z2348⟩,⟨Z3437,Z6580,Z3437,Z3437⟩⟩,⟨⟨Z775,Z4863,Z775,Z775⟩,⟨Z1818,(R Z5414 u90 90),Z1818,Z1818⟩,⟨(R u121 Z2547 121),(R Z5986 u88 88),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3645,(R Z6842 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,Z7062,(R u65 Z33 65)⟩,⟨Z1082,(R Z5140 u84 84),Z1082,Z1082⟩,⟨(R u120 (R u104 Z2062 104) 120),(R (R Z5540 u29 29) u93 93),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u57 Z2945 57),(R (R Z6310 u28 28) u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4396 u29 29) u93 93),(R Z7502 u28 28),(R u7 Z306 7)⟩,⟨Z1372,Z5239,Z1372,Z1372⟩,⟨Z2256,Z5648,Z2256,Z2256⟩,⟨(R u126 Z3206 126),Z6479,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z561,(R Z4791 u90 90),(R (R (R Z7696 u28 28) u88 88) u119 119),Z561⟩,⟨(R u65 Z1695 65),(R (R (R Z5336 u29 29) u90 90) u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z5775,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3505,Z6642,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z849 65),(R Z5058 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z1857 104),Z5441,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2611 u118 118),(R Z6026 u119 119),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3712,(R Z6880 u119 119),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4135 u29 29) u84 84) u93 93),Z7139,(R u65 Z65 65)⟩,⟨(R u7 Z1132 7),(R Z5173 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),(R (R Z5567 u29 29) u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2961 121),(R Z6360 u88 88),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z334,Z4473,Z7542,Z334⟩,⟨(R (R Z1442 u84 84) u90 90),Z5261,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2277 107),Z5686,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3321,(R Z6509 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z4816 u29 29) u93 93),(R Z7741 u28 28),(R (R Z620 u14 14) u29 29)⟩,⟨Z1735,(R Z5361 u90 90),Z1735,Z1735⟩,⟨(R u107 Z2434 107),Z5833,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3545,(R Z6738 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z888,(R (R Z5076 u84 84) u90 90),Z888,Z888⟩,⟨Z1899,Z5463,Z1899,Z1899⟩,⟨(R u116 Z2694 116),Z6072,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3758,Z6919,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z161,Z4227,(R Z7358 u28 28),Z161⟩,⟨Z1193,(R Z5200 u90 90),Z1193,Z1193⟩,⟨Z2157,Z5592,Z2157,Z2157⟩,⟨(R u57 Z3031 57),(R Z6400 u119 119),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4647,(R Z7593 u28 28),(R u65 Z421 65)⟩,⟨Z1584,Z5291,Z1584,Z1584⟩,⟨Z2310,Z5711,Z2310,Z2310⟩,⟨Z3372,(R Z6544 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z4841,Z7776,(R (R u78 Z702 78) u80 80)⟩,⟨Z1760,(R Z5390 u90 90),Z1760,Z1760⟩,⟨(R (R Z2480 u40 40) u64 64),Z5930,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3606,Z6811,Z3606,Z3606⟩⟩,⟨⟨Z956,(R Z5095 u84 84),Z956,Z956⟩,⟨Z1933,Z5494,Z1933,Z1933⟩,⟨Z2741,(R Z6126 u88 88),Z2741,Z2741⟩,⟨Z3792,Z6946,Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3863,(R (R Z7000 u28 28) u119 119),(R u1 Z16 1)⟩,⟨Z1053,(R Z5119 u84 84),Z1053,Z1053⟩,⟨(R u7 Z1995 7),(R (R Z5525 u29 29) u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2848 u56 56),Z6270,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4315 u29 29) u93 93),(R (R (R Z7452 u28 28) u80 80) u119 119),(R Z268 u14 14)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5224 u29 29) u93 93),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 (R u75 Z2225 75) 107),Z5630,(R u107 (R u75 Z2225 75) 107),(R u107 (R u75 Z2225 75) 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6446 u119 119),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u75 Z522 75),Z4774,Z7661,(R u75 Z522 75)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5321 u90 90),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u62 Z2360 62),Z5749,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3446,(R Z6599 u119 119),Z3446,Z3446⟩⟩,⟨⟨(R Z780 u14 14),Z4877,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1833,(R (R Z5420 u29 29) u93 93),Z1833,Z1833⟩,⟨Z2556,Z5994,Z2556,Z2556⟩,⟨Z3656,Z6848,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3885,Z7089,(R u1 Z37 1)⟩,⟨(R Z1097 u30 30),(R Z5147 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u104 Z2069 104),(R (R Z5545 u29 29) u93 93),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u121 Z2949 121),(R Z6320 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4404 u29 29) u93 93),(R Z7514 u88 88),(R u7 Z317 7)⟩,⟨(R u75 Z1377 75),Z5243,(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨Z2260,Z5655,Z2260,Z2260⟩,⟨Z3231,(R Z6492 u119 119),Z3231,Z3231⟩⟩,⟨⟨(R u75 Z574 75),(R Z4798 u90 90),(R Z7712 u88 88),(R u75 Z574 75)⟩,⟨(R u65 Z1703 65),(R Z5341 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2409,Z5785,Z2409,Z2409⟩,⟨Z3512,Z6658,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z856 65),(R Z5062 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 (R u104 Z1861 104) 116),Z5447,(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,⟨Z2632,Z6031,Z2632,Z2632⟩,⟨Z3727,Z6888,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4176 u84 84),Z7160,(R u65 Z69 65)⟩,⟨(R u7 Z1141 7),(R Z5178 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5572 u29 29) u93 93),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6366,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4511,(R Z7568 u28 28),(R u7 Z339 7)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5267,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2281,Z5692,Z2281,Z2281⟩,⟨Z3325,(R Z6518 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4821 u29 29) u93 93),(R (R Z7747 u28 28) u119 119),(R u78 Z629 78)⟩,⟨Z1743,(R Z5366 u90 90),Z1743,Z1743⟩,⟨Z2441,Z5841,Z2441,Z2441⟩,⟨Z3550,(R Z6787 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5081 u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1905,Z5468,Z1905,Z1905⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6080,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3763,Z6924,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z166,Z4236,Z7384,Z166⟩,⟨(R Z1205 u56 56),(R Z5204 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2162,Z5601,Z2162,Z2162⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6408 u88 88),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z4688,Z7599,(R u75 (R u65 Z428 65) 75)⟩,⟨Z1589,Z5296,Z1589,Z1589⟩,⟨Z2319,Z5716,Z2319,Z2319⟩,⟨Z3378,(R Z6555 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z707 7),Z4847,Z7791,(R u7 Z707 7)⟩,⟨Z1764,(R Z5395 u90 90),Z1764,Z1764⟩,⟨(R (R Z2503 u80 80) u128 128),Z5956,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3613,Z6821,Z3613,Z3613⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5100 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z1948 u40 40),Z5502,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2764,Z6138,Z2764,Z2764⟩,⟨Z3806,(R Z6960 u88 88),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,Z7016,(R u65 Z21 65)⟩,⟨Z1072,(R Z5123 u84 84),Z1072,Z1072⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z5530 u29 29) u93 93),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z2936 57),(R Z6292 u119 119),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z4372 u29 29) u93 93),(R Z7470 u80 80),(R u78 Z287 78)⟩,⟨(R (R Z1362 u11 11) u28 28),(R (R Z5229 u29 29) u93 93),(R (R Z1362 u11 11) u28 28),(R (R Z1362 u11 11) u28 28)⟩,⟨(R u107 (R u75 Z2233 75) 107),Z5634,(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6456 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u107 (R u75 Z529 75) 107),Z4779,Z7674,(R u107 (R u75 Z529 75) 107)⟩,⟨(R u1 Z1666 1),(R (R (R Z5327 u29 29) u90 90) u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2380 126),Z5763,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3471,Z6614,Z3471,Z3471⟩⟩,⟨⟨Z811,Z4884,Z811,Z811⟩,⟨(R u116 Z1847 116),(R (R Z5425 u29 29) u93 93),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2581 u52 52),Z6002,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3670,Z6856,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3996 u29 29) u93 93),(R Z7122 u88 88),(R u1 Z41 1)⟩,⟨Z1107,(R Z5153 u84 84),Z1107,Z1107⟩,⟨(R u104 Z2074 104),(R (R Z5550 u29 29) u93 93),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u121 Z2953 121),(R Z6334 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4416 u29 29) u93 93),(R Z7522 u28 28),(R u71 Z322 71)⟩,⟨(R u75 Z1384 75),Z5248,(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u107 Z2269 107),Z5661,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3235 u64 64),(R (R Z6496 u28 28) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u75 Z581 75),Z4803,(R Z7727 u88 88),(R u75 Z581 75)⟩,⟨Z1714,(R Z5346 u90 90),Z1714,Z1714⟩,⟨Z2425,Z5819,Z2425,Z2425⟩,⟨Z3521,(R Z6672 u119 119),Z3521,Z3521⟩⟩,⟨⟨Z873,(R Z5067 u84 84),Z873,Z873⟩,⟨Z1871,Z5453,Z1871,Z1871⟩,⟨(R Z2637 u52 52),Z6048,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3737,Z6892,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4192 u90 90),Z7314,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5189 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,(R (R Z5579 u29 29) u93 93),Z2136,Z2136⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6374,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4528,(R Z7581 u88 88),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1553,Z5272,Z1553,Z1553⟩,⟨Z2287,Z5698,Z2287,Z2287⟩,⟨Z3339,(R Z6524 u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z684 78),Z4826,(R Z7755 u28 28),(R u78 Z684 78)⟩,⟨Z1750,(R Z5371 u90 90),Z1750,Z1750⟩,⟨Z2451,Z5848,Z2451,Z2451⟩,⟨Z3568,(R Z6796 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5086 u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1919,Z5481,Z1919,Z1919⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6100 u119 119),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3778,Z6929,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R (R (R Z4259 u29 29) u90 90) u93 93),(R Z7407 u80 80),(R (R Z191 u67 67) u84 84)⟩,⟨(R u57 Z1239 57),Z5210,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2177,Z5606,Z2177,Z2177⟩,⟨(R u121 Z3057 121),Z6414,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z450,(R (R (R Z4754 u29 29) u84 84) u93 93),Z7612,Z450⟩,⟨(R Z1601 u93 93),Z5302,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2334,Z5728,Z2334,Z2334⟩,⟨Z3386,(R (R Z6566 u28 28) u119 119),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z720 7),Z4852,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1788,(R Z5399 u90 90),Z1788,Z1788⟩,⟨(R u57 Z2515 57),(R Z5970 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3619,(R (R Z6829 u28 28) u88 88),Z3619,Z3619⟩⟩,⟨⟨Z973,(R (R (R Z5104 u29 29) u84 84) u93 93),Z973,Z973⟩,⟨(R u104 Z1952 104),(R (R Z5510 u29 29) u93 93),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R Z2771 u119 119),(R Z6236 u80 80),(R Z2771 u119 119),(R Z2771 u119 119)⟩,⟨Z3825,Z6968,Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3850,(R (R Z6982 u28 28) u88 88),(R u1 Z6 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R Z5110 u29 29) u84 84) u93 93),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u104 Z1963 104),(R (R Z5516 u29 29) u93 93),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u62 Z2790 62),Z6248,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4272 u90 90),(R (R Z7438 u80 80) u88 88),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1276 121),Z5216,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2187,Z5612,Z2187,Z2187⟩,⟨(R (R Z3092 u52 52) u64 64),Z6425,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4762 u84 84),(R Z7637 u88 88),(R Z466 u14 14)⟩,⟨Z1606,Z5312,Z1606,Z1606⟩,⟨Z2345,Z5736,Z2345,Z2345⟩,⟨Z3415,Z6576,Z3415,Z3415⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z4860,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R u107 Z1799 107),(R Z5410 u90 90),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u121 Z2541 121),Z5980,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3641,(R Z6839 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,Z7031,(R u65 Z30 65)⟩,⟨Z1077,(R Z5134 u84 84),Z1077,Z1077⟩,⟨(R u104 Z2057 104),(R (R Z5536 u29 29) u93 93),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u57 Z2942 57),(R Z6304 u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z296,(R (R Z4384 u29 29) u93 93),Z7494,Z296⟩,⟨Z1368,Z5235,Z1368,Z1368⟩,⟨Z2253,Z5643,Z2253,Z2253⟩,⟨(R u126 Z3198 126),Z6468,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z546,(R Z4787 u90 90),(R (R Z7691 u28 28) u88 88),Z546⟩,⟨(R u65 Z1689 65),(R (R (R Z5333 u29 29) u90 90) u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z5770,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3500,(R Z6628 u119 119),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z843 65),Z4897,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 Z1854 116),Z5433,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2589 116),Z6016,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3707,Z6871,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4124 u84 84),(R Z7133 u28 28),(R u65 Z62 65)⟩,⟨(R Z1127 u118 118),(R Z5167 u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u57 Z2089 57),(R (R Z5564 u29 29) u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2958 121),Z6354,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4447,(R (R Z7530 u28 28) u119 119),(R u71 Z331 71)⟩,⟨Z1430,Z5257,Z1430,Z1430⟩,⟨(R u107 Z2274 107),Z5671,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3317,(R Z6504 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z592,(R (R Z4813 u29 29) u93 93),(R Z7737 u28 28),Z592⟩,⟨Z1728,(R Z5355 u90 90),Z1728,Z1728⟩,⟨Z2430,Z5828,Z2430,Z2430⟩,⟨Z3530,Z6713,Z3530,Z3530⟩⟩,⟨⟨Z882,(R (R Z5073 u84 84) u90 90),Z882,Z882⟩,⟨Z1894,Z5459,Z1894,Z1894⟩,⟨(R u116 Z2649 116),(R Z6060 u88 88),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3754,Z6898,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z156,Z4212,(R (R Z7352 u88 88) u119 119),Z156⟩,⟨(R (R Z1177 u88 88) u119 119),(R Z5196 u90 90),(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨Z2147,Z5587,Z2147,Z2147⟩,⟨(R u57 Z3020 57),Z6387,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4572,(R Z7589 u28 28),(R u1 Z396 1)⟩,⟨(R Z1577 u29 29),Z5286,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2300,Z5707,Z2300,Z2300⟩,⟨Z3355,(R Z6536 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4836,Z7769,(R (R u78 Z699 78) u80 80)⟩,⟨Z1757,(R Z5377 u90 90),Z1757,Z1757⟩,⟨Z2467,Z5864,Z2467,Z2467⟩,⟨Z3575,(R Z6808 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z940,(R Z5091 u84 84),Z940,Z940⟩,⟨Z1924,Z5490,Z1924,Z1924⟩,⟨Z2732,Z6118,Z2732,Z2732⟩,⟨Z3786,(R Z6939 u80 80),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3860,(R Z6993 u28 28),(R u1 Z13 1)⟩,⟨(R Z1047 u29 29),(R Z5115 u84 84),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u7 Z1990 7),(R (R Z5521 u29 29) u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2839,Z6260,Z2839,Z2839⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4300 u90 90),(R (R Z7447 u28 28) u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5221,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2221 107),Z5625,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u116 Z3117 116),Z6434,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u78 Z479 78),Z4771,(R Z7648 u28 28),(R u78 Z479 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5316 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2351 62),Z5742,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3441,Z6586,Z3441,Z3441⟩⟩,⟨⟨Z777,Z4864,Z777,Z777⟩,⟨Z1820,(R Z5417 u90 90),Z1820,Z1820⟩,⟨(R u121 Z2548 121),(R Z5988 u88 88),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3647,(R Z6844 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3882,(R Z7076 u80 80),(R (R u65 Z34 65) u67 67)⟩,⟨Z1086,(R Z5141 u84 84),Z1086,Z1086⟩,⟨(R u120 (R u104 Z2064 104) 120),(R (R Z5541 u29 29) u93 93),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u57 Z2946 57),(R (R Z6312 u28 28) u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4399 u29 29) u93 93),Z7506,(R u7 Z314 7)⟩,⟨(R u75 Z1373 75),Z5240,(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨Z2257,Z5649,Z2257,Z2257⟩,⟨(R u126 Z3209 126),Z6480,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z564,(R Z4792 u90 90),(R Z7699 u88 88),Z564⟩,⟨(R u65 Z1698 65),(R (R (R Z5338 u29 29) u90 90) u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2401,Z5777,Z2401,Z2401⟩,⟨Z3506,Z6644,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5059 u29 29) u84 84) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 Z1858 116),Z5442,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2613,(R Z6028 u119 119),Z2613,Z2613⟩,⟨Z3713,Z6885,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4136 u29 29) u84 84) u93 93),Z7146,(R u65 Z66 65)⟩,⟨(R u7 Z1135 7),(R Z5174 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),(R (R Z5568 u29 29) u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2962 121),(R Z6362 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4475,Z7548,(R u7 Z335 7)⟩,⟨(R Z1443 u90 90),Z5262,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u107 Z2278 107),Z5687,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3322,(R Z6510 u88 88),Z3322,Z3322⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4818 u29 29) u93 93),(R Z7742 u28 28),(R Z621 u14 14)⟩,⟨Z1736,(R Z5362 u90 90),Z1736,Z1736⟩,⟨(R u107 Z2438 107),Z5834,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3546,Z6742,Z3546,Z3546⟩⟩,⟨⟨Z897,(R (R Z5077 u84 84) u90 90),Z897,Z897⟩,⟨Z1900,Z5465,Z1900,Z1900⟩,⟨(R u116 Z2695 116),Z6074,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3759,Z6920,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z162,Z4228,(R Z7359 u28 28),Z162⟩,⟨Z1194,(R Z5201 u90 90),Z1194,Z1194⟩,⟨Z2159,Z5596,Z2159,Z2159⟩,⟨(R u57 Z3033 57),Z6402,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4651,(R Z7594 u28 28),(R u65 Z422 65)⟩,⟨Z1585,Z5292,Z1585,Z1585⟩,⟨Z2313,Z5712,Z2313,Z2313⟩,⟨Z3373,(R Z6546 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z703 78),Z4842,Z7778,(R u78 Z703 78)⟩,⟨Z1761,(R Z5391 u90 90),Z1761,Z1761⟩,⟨(R u104 Z2482 104),Z5942,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3608,Z6812,Z3608,Z3608⟩⟩,⟨⟨Z958,(R Z5096 u84 84),Z958,Z958⟩,⟨Z1942,Z5495,Z1942,Z1942⟩,⟨Z2743,(R Z6130 u28 28),Z2743,Z2743⟩,⟨Z3801,(R Z6948 u88 88),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3864,Z7002,(R u1 Z17 1)⟩,⟨Z1056,(R Z5120 u84 84),Z1056,Z1056⟩,⟨(R u7 Z1996 7),(R (R Z5526 u29 29) u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2849 u56 56),Z6272,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4316 u29 29) u93 93),(R Z7455 u80 80),(R Z269 u14 14)⟩,⟨Z1341,(R (R Z5225 u29 29) u93 93),Z1341,Z1341⟩,⟨(R u107 Z2226 107),Z5631,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6448 u119 119),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u107 (R u75 Z523 75) 107),Z4776,Z7663,(R u107 (R u75 Z523 75) 107)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z5322 u90 90),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u62 Z2362 62),Z5752,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3447,(R Z6600 u119 119),Z3447,Z3447⟩⟩,⟨⟨(R Z781 u14 14),Z4878,(R Z781 u14 14),(R Z781 u14 14)⟩,⟨(R (R Z1839 u40 40) u52 52),(R (R Z5421 u29 29) u93 93),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z2560,Z5996,Z2560,Z2560⟩,⟨Z3658,Z6849,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3886,(R Z7097 u28 28),(R u1 Z38 1)⟩,⟨(R Z1098 u30 30),(R Z5149 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u120 (R u104 Z2070 104) 120),(R (R Z5546 u29 29) u93 93),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u121 Z2950 121),(R Z6322 u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4407 u29 29) u93 93),(R Z7515 u88 88),(R u71 Z318 71)⟩,⟨Z1378,Z5245,Z1378,Z1378⟩,⟨Z2261,Z5656,Z2261,Z2261⟩,⟨(R Z3232 u64 64),(R (R Z6493 u28 28) u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u75 Z575 75),(R (R Z4799 u29 29) u93 93),(R Z7714 u88 88),(R u75 Z575 75)⟩,⟨(R u65 Z1704 65),(R Z5342 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2411,Z5788,Z2411,Z2411⟩,⟨Z3515,Z6660,Z3515,Z3515⟩⟩,⟨⟨Z859,(R Z5063 u84 84),Z859,Z859⟩,⟨(R u104 Z1862 104),Z5448,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R Z2634 u52 52),Z6032,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3729,Z6889,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4184 u84 84),(R Z7162 u119 119),(R u65 Z70 65)⟩,⟨(R u7 Z1143 7),(R Z5179 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5573 u29 29) u93 93),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6367,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4521,Z7572,(R u7 Z340 7)⟩,⟨(R u126 Z1541 126),Z5269,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2283,Z5694,Z2283,Z2283⟩,⟨Z3326,(R Z6519 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4822 u29 29) u93 93),(R Z7750 u28 28),(R u78 Z632 78)⟩,⟨Z1744,(R Z5367 u90 90),Z1744,Z1744⟩,⟨Z2443,Z5842,Z2443,Z2443⟩,⟨Z3563,(R Z6789 u80 80),Z3563,Z3563⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5082 u84 84) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1909,Z5469,Z1909,Z1909⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6086,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3765,Z6925,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z4240,Z7385,(R (R Z188 u67 67) u84 84)⟩,⟨(R Z1206 u56 56),(R Z5206 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2166,Z5602,Z2166,Z2166⟩,⟨(R u121 Z3048 121),(R Z6410 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4691,Z7605,(R u65 Z430 65)⟩,⟨Z1597,Z5297,Z1597,Z1597⟩,⟨Z2320,Z5725,Z2320,Z2320⟩,⟨Z3382,(R Z6556 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z713 7),Z4848,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1765,(R Z5396 u90 90),Z1765,Z1765⟩,⟨Z2507,Z5958,Z2507,Z2507⟩,⟨Z3614,Z6822,Z3614,Z3614⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5101 u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1949,Z5505,Z1949,Z1949⟩,⟨(R (R Z2766 u118 118) u119 119),Z6142,(R (R Z2766 u118 118) u119 119),(R (R Z2766 u118 118) u119 119)⟩,⟨Z3808,(R Z6961 u28 28),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,Z7019,(R u65 Z22 65)⟩,⟨(R Z1073 u93 93),(R Z5125 u84 84),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z5531 u29 29) u93 93),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 Z2938 57),(R Z6294 u80 80),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z4377 u29 29) u93 93),(R Z7475 u80 80),(R u78 Z288 78)⟩,⟨(R Z1363 u28 28),(R (R Z5230 u29 29) u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 (R u75 Z2234 75) 107),Z5636,(R u107 (R u75 Z2234 75) 107),(R u107 (R u75 Z2234 75) 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6459,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u107 (R u75 Z532 75) 107),Z4782,Z7675,(R u107 (R u75 Z532 75) 107)⟩,⟨(R u1 Z1668 1),(R (R (R Z5328 u29 29) u90 90) u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 Z2382 126),Z5764,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3472,Z6616,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z814 1),Z4885,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1849 104),(R (R Z5426 u29 29) u93 93),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2582 u52 52),Z6004,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3672,Z6859,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4004,(R Z7128 u28 28),(R u1 Z42 1)⟩,⟨Z1108,(R Z5155 u84 84),Z1108,Z1108⟩,⟨(R u120 (R u104 Z2075 104) 120),(R (R Z5559 u29 29) u93 93),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u121 Z2954 121),(R Z6340 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4419 u29 29) u93 93),(R Z7523 u28 28),(R u71 Z324 71)⟩,⟨(R u75 Z1386 75),Z5250,(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨(R u107 Z2270 107),Z5662,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z3258 u119 119) u128 128),(R Z6498 u88 88),(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨(R u75 Z582 75),Z4805,(R (R Z7729 u88 88) u119 119),(R u75 Z582 75)⟩,⟨Z1717,(R Z5347 u90 90),Z1717,Z1717⟩,⟨(R Z2426 u43 43),Z5821,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3522,Z6690,Z3522,Z3522⟩⟩,⟨⟨Z875,(R Z5068 u84 84),Z875,Z875⟩,⟨Z1879,Z5454,Z1879,Z1879⟩,⟨(R Z2638 u52 52),Z6052,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3738,Z6893,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4196,(R Z7322 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5192 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2140,(R (R Z5580 u29 29) u93 93),Z2140,Z2140⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6376,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4532,(R Z7582 u88 88),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1560,Z5273,Z1560,Z1560⟩,⟨Z2294,Z5700,Z2294,Z2294⟩,⟨Z3341,(R (R Z6530 u88 88) u119 119),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z686 78),Z4828,(R Z7756 u28 28),(R u78 Z686 78)⟩,⟨Z1752,(R Z5372 u90 90),Z1752,Z1752⟩,⟨Z2454,Z5852,Z2454,Z2454⟩,⟨Z3569,Z6798,Z3569,Z3569⟩⟩,⟨⟨Z917,(R (R Z5087 u84 84) u90 90),Z917,Z917⟩,⟨Z1920,Z5482,Z1920,Z1920⟩,⟨Z2719,Z6108,Z2719,Z2719⟩,⟨Z3780,(R Z6931 u119 119),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R (R (R Z4260 u29 29) u90 90) u93 93),(R (R Z7413 u28 28) u80 80),(R (R Z192 u67 67) u84 84)⟩,⟨(R u57 Z1244 57),Z5211,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2180,Z5607,Z2180,Z2180⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6416,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z456,(R Z4755 u84 84),Z7614,Z456⟩,⟨(R Z1602 u93 93),Z5303,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2336,Z5730,Z2336,Z2336⟩,⟨Z3388,(R (R Z6567 u28 28) u119 119),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z725 7),Z4853,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1789 u43 43),(R Z5401 u90 90),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u57 Z2518 57),(R Z5972 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3620,(R Z6831 u88 88),Z3620,Z3620⟩⟩,⟨⟨Z976,(R (R (R Z5105 u29 29) u84 84) u93 93),Z976,Z976⟩,⟨(R u104 Z1954 104),(R (R Z5511 u29 29) u93 93),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u62 Z2777 62),Z6239,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3830,(R Z6972 u28 28),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3854,(R Z6985 u88 88),(R u1 Z7 1)⟩,⟨Z1023,(R (R (R Z5111 u29 29) u84 84) u93 93),Z1023,Z1023⟩,⟨(R u104 Z1965 104),(R (R Z5517 u29 29) u93 93),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u62 Z2792 62),(R Z6251 u88 88),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4284 u90 90),(R (R Z7444 u28 28) u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1277 121),Z5217,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2188,Z5613,Z2188,Z2188⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6426,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4764 u84 84),(R Z7643 u28 28),(R u78 Z467 78)⟩,⟨Z1614,(R (R (R Z5313 u29 29) u90 90) u93 93),Z1614,Z1614⟩,⟨Z2346,Z5737,Z2346,Z2346⟩,⟨Z3417,Z6577,Z3417,Z3417⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z4861,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R u107 Z1805 107),(R Z5411 u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 Z2542 121),Z5982,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3642,(R Z6840 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R Z7033 u119 119),(R u65 Z31 65)⟩,⟨Z1079,(R Z5137 u84 84),Z1079,Z1079⟩,⟨(R u120 (R u104 Z2059 104) 120),(R (R Z5537 u29 29) u93 93),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u57 Z2943 57),(R (R Z6306 u80 80) u88 88),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4391 u29 29) u93 93),Z7495,(R u7 Z303 7)⟩,⟨Z1369,Z5236,Z1369,Z1369⟩,⟨Z2254,Z5645,Z2254,Z2254⟩,⟨(R u126 Z3199 126),Z6470,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z557,(R Z4788 u90 90),(R (R Z7693 u28 28) u88 88),Z557⟩,⟨(R u65 Z1692 65),(R (R (R Z5334 u29 29) u90 90) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2391 126),Z5772,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3501,Z6632,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z845 65),Z4903,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z1855 104),Z5435,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u116 Z2590 116),Z6018,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3708,(R Z6873 u119 119),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4127 u84 84) u90 90),(R Z7134 u28 28),(R u65 Z63 65)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z5170 u84 84),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R Z2105 u43 43),(R (R Z5565 u29 29) u93 93),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u121 Z2959 121),Z6356,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4456,Z7533,(R u71 Z332 71)⟩,⟨Z1439,Z5258,Z1439,Z1439⟩,⟨(R u107 Z2275 107),Z5683,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3318,(R Z6506 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R Z598 u80 80),(R (R Z4814 u29 29) u93 93),(R Z7738 u28 28),(R Z598 u80 80)⟩,⟨Z1729,(R Z5356 u90 90),Z1729,Z1729⟩,⟨Z2431,Z5830,Z2431,Z2431⟩,⟨Z3531,Z6724,Z3531,Z3531⟩⟩,⟨⟨Z884,(R (R (R (R Z5074 u29 29) u84 84) u90 90) u93 93),Z884,Z884⟩,⟨Z1895,Z5460,Z1895,Z1895⟩,⟨(R Z2665 u119 119),(R Z6062 u28 28),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3756,(R Z6900 u119 119),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z157,Z4216,(R Z7353 u28 28),Z157⟩,⟨Z1184,(R Z5197 u90 90),Z1184,Z1184⟩,⟨Z2149,Z5588,Z2149,Z2149⟩,⟨(R u57 Z3022 57),Z6390,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z4587,(R Z7590 u28 28),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1578,Z5287,Z1578,Z1578⟩,⟨Z2304,Z5709,Z2304,Z2304⟩,⟨Z3357,(R Z6538 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4838,Z7770,(R (R u78 Z700 78) u80 80)⟩,⟨Z1758,(R Z5380 u90 90),Z1758,Z1758⟩,⟨(R (R Z2475 u40 40) u64 64),Z5865,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3577,Z6809,Z3577,Z3577⟩⟩,⟨⟨Z942,(R Z5092 u84 84),Z942,Z942⟩,⟨Z1930,Z5492,Z1930,Z1930⟩,⟨Z2735,Z6120,Z2735,Z2735⟩,⟨Z3787,(R Z6940 u80 80),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3861,(R Z6994 u28 28),(R u1 Z14 1)⟩,⟨(R Z1049 u29 29),(R Z5116 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1992 7),(R (R Z5522 u29 29) u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2842,Z6264,Z2842,Z2842⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4308 u90 90),(R (R Z7449 u28 28) u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5222 u29 29) u93 93),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 (R u75 Z2222 75) 107),Z5626,(R u107 (R u75 Z2222 75) 107),(R u107 (R u75 Z2222 75) 107)⟩,⟨(R Z3120 u128 128),Z6436,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u78 Z484 78),Z4772,Z7654,(R u78 Z484 78)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5317 u90 90),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u62 Z2354 62),Z5746,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3443,Z6588,Z3443,Z3443⟩⟩,⟨⟨Z778,Z4866,Z778,Z778⟩,⟨Z1822,(R (R Z5418 u29 29) u93 93),Z1822,Z1822⟩,⟨(R u121 Z2550 121),(R Z5990 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3649,(R Z6845 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z35,Z3883,(R Z7084 u88 88),Z35⟩,⟨Z1088,(R Z5142 u84 84),Z1088,Z1088⟩,⟨(R u104 Z2067 104),(R (R Z5543 u29 29) u93 93),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u57 Z2947 57),(R Z6316 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4400 u29 29) u93 93),Z7508,(R u7 Z315 7)⟩,⟨Z1374,Z5241,Z1374,Z1374⟩,⟨Z2258,Z5652,Z2258,Z2258⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z6484,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R (R Z569 u11 11) u28 28),(R Z4793 u90 90),(R Z7705 u88 88),(R (R Z569 u11 11) u28 28)⟩,⟨(R u65 Z1700 65),(R (R (R Z5339 u29 29) u90 90) u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2403,Z5778,Z2403,Z2403⟩,⟨Z3509,(R Z6650 u119 119),Z3509,Z3509⟩⟩,⟨⟨(R u65 Z853 65),(R Z5060 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1859,Z5443,Z1859,Z1859⟩,⟨Z2626,Z6029,Z2626,Z2626⟩,⟨Z3715,(R Z6886 u80 80),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4169 u84 84),Z7152,(R u65 Z67 65)⟩,⟨(R u7 Z1137 7),(R Z5176 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),(R (R Z5570 u29 29) u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2963 121),(R Z6363 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4487,Z7561,(R u7 Z336 7)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5264,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2279,Z5689,Z2279,Z2279⟩,⟨Z3323,(R Z6511 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R (R Z4819 u29 29) u93 93),(R Z7744 u28 28),(R (R Z623 u14 14) u29 29)⟩,⟨Z1739,(R Z5363 u90 90),Z1739,Z1739⟩,⟨(R u107 Z2439 107),Z5837,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3547,Z6773,Z3547,Z3547⟩⟩,⟨⟨Z909,(R (R Z5078 u84 84) u90 90),Z909,Z909⟩,⟨Z1902,Z5466,Z1902,Z1902⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6076,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3760,(R Z6922 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z163,Z4231,Z7364,Z163⟩,⟨Z1199,(R Z5202 u90 90),Z1199,Z1199⟩,⟨Z2160,Z5598,Z2160,Z2160⟩,⟨(R Z3043 u43 43),Z6404,(R Z3043 u43 43),(R Z3043 u43 43)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z4668,(R (R Z7596 u28 28) u119 119),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1586,Z5293,Z1586,Z1586⟩,⟨Z2316,Z5713,Z2316,Z2316⟩,⟨Z3375,(R Z6548 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z4843,Z7783,(R (R u78 Z704 78) u80 80)⟩,⟨Z1762,(R Z5392 u90 90),Z1762,Z1762⟩,⟨(R u104 Z2485 104),(R Z5950 u119 119),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3610,Z6814,Z3610,Z3610⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5097 u84 84),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R Z1945 u40 40),Z5498,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2744,(R Z6132 u28 28),Z2744,Z2744⟩,⟨Z3803,(R Z6949 u28 28),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,Z7003,(R u1 Z18 1)⟩,⟨Z1062,(R Z5121 u84 84),Z1062,Z1062⟩,⟨(R u7 Z1997 7),(R (R Z5527 u29 29) u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2850 u56 56),Z6280,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z270,Z4364,(R Z7462 u80 80),Z270⟩,⟨Z1352,(R (R Z5227 u29 29) u93 93),Z1352,Z1352⟩,⟨(R u107 (R u75 Z2228 75) 107),Z5632,(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6450 u88 88),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u75 Z525 75),Z4777,Z7667,(R u75 Z525 75)⟩,⟨Z1659,(R Z5325 u90 90),Z1659,Z1659⟩,⟨(R u62 Z2365 62),Z5761,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3469,Z6602,Z3469,Z3469⟩⟩,⟨⟨(R Z782 u14 14),Z4882,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R (R Z1844 u40 40) u52 52),(R (R Z5423 u29 29) u93 93),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z2570,Z5998,Z2570,Z2570⟩,⟨Z3661,Z6850,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3983,Z7101,(R u1 Z39 1)⟩,⟨(R Z1101 u30 30),(R Z5150 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u120 (R u104 Z2072 104) 120),(R (R Z5547 u29 29) u93 93),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u121 Z2951 121),(R Z6324 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4408 u29 29) u93 93),(R Z7516 u88 88),(R u71 Z320 71)⟩,⟨(R u75 Z1379 75),Z5246,(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2262,Z5657,Z2262,Z2262⟩,⟨(R Z3233 u64 64),(R (R Z6494 u28 28) u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u75 Z576 75),Z4801,(R Z7719 u88 88),(R u75 Z576 75)⟩,⟨Z1706,(R Z5344 u90 90),Z1706,Z1706⟩,⟨Z2415,Z5817,Z2415,Z2415⟩,⟨Z3517,Z6664,Z3517,Z3517⟩⟩,⟨⟨Z864,(R Z5065 u84 84),Z864,Z864⟩,⟨(R u116 (R u104 Z1863 104) 116),Z5450,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R Z2635 u52 52),(R Z6044 u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3733,(R Z6890 u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4187 u84 84),(R (R Z7297 u28 28) u80 80),(R u65 Z71 65)⟩,⟨(R u7 Z1145 7),(R Z5181 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),(R (R Z5575 u29 29) u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6368,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4523,Z7574,(R u7 Z342 7)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5270,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2284,Z5696,Z2284,Z2284⟩,⟨Z3333,(R Z6520 u88 88),Z3333,Z3333⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4824 u29 29) u93 93),(R Z7751 u28 28),(R Z651 u93 93)⟩,⟨Z1746,(R Z5368 u90 90),Z1746,Z1746⟩,⟨(R u107 Z2444 107),Z5845,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3564,Z6793,Z3564,Z3564⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5083 u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1911,Z5471,Z1911,Z1911⟩,⟨(R u116 Z2706 116),Z6090,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3775,Z6926,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4248,(R (R Z7401 u28 28) u80 80),(R Z189 u67 67)⟩,⟨(R Z1207 u56 56),(R Z5207 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2171,Z5603,Z2171,Z2171⟩,⟨(R u121 Z3055 121),(R Z6411 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4751 u84 84),Z7606,(R u65 Z431 65)⟩,⟨Z1598,Z5299,Z1598,Z1598⟩,⟨Z2323,Z5726,Z2323,Z2323⟩,⟨Z3384,(R Z6558 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z714 7),Z4849,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1768,(R Z5397 u90 90),Z1768,Z1768⟩,⟨(R u57 Z2509 57),Z5960,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3615,Z6823,Z3615,Z3615⟩⟩,⟨⟨(R Z969 u67 67),(R (R (R Z5102 u29 29) u84 84) u93 93),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1950 u40 40),Z5508,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2767 u118 118) u119 119),Z6154,(R (R Z2767 u118 118) u119 119),(R (R Z2767 u118 118) u119 119)⟩,⟨Z3823,Z6962,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,Z7023,(R u65 Z23 65)⟩,⟨(R Z1074 u93 93),(R Z5127 u84 84),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u71 Z2016 71),(R (R Z5532 u29 29) u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2939 57),(R Z6296 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4379 u29 29) u93 93),(R Z7476 u80 80),(R u78 Z290 78)⟩,⟨(R (R Z1364 u11 11) u28 28),(R (R Z5231 u29 29) u93 93),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R u107 (R u75 Z2235 75) 107),Z5637,(R u107 (R u75 Z2235 75) 107),(R u107 (R u75 Z2235 75) 107)⟩,⟨(R u62 Z3181 62),Z6460,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u107 (R u75 Z535 75) 107),Z4783,(R (R Z7688 u28 28) u88 88),(R u107 (R u75 Z535 75) 107)⟩,⟨(R u1 Z1672 1),(R (R (R Z5329 u29 29) u90 90) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z5766,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3489,Z6618,Z3489,Z3489⟩⟩,⟨⟨(R u1 Z817 1),Z4887,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 (R u104 Z1850 104) 116),(R (R Z5427 u29 29) u93 93),(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R Z2584 u52 52),Z6006,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3675,Z6863,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4024,(R Z7129 u28 28),(R u1 Z43 1)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5156 u84 84),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R (R Z5560 u29 29) u93 93),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u121 Z2955 121),(R (R Z6348 u80 80) u119 119),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4420 u29 29) u93 93),(R Z7524 u28 28),(R u71 Z325 71)⟩,⟨Z1389,Z5251,Z1389,Z1389⟩,⟨(R u107 Z2271 107),Z5666,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R (R Z3259 u119 119) u128 128),(R Z6499 u88 88),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨Z586,Z4806,(R Z7733 u28 28),Z586⟩,⟨Z1723,(R Z5350 u90 90),Z1723,Z1723⟩,⟨(R Z2427 u43 43),Z5822,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3524,(R Z6698 u119 119),Z3524,Z3524⟩⟩,⟨⟨Z877,(R Z5069 u84 84),Z877,Z877⟩,⟨Z1885,Z5456,Z1885,Z1885⟩,⟨(R u116 Z2642 116),Z6054,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3739,Z6894,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4199 u29 29) u93 93),Z7326,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5193 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2141,(R (R Z5582 u29 29) u93 93),Z2141,Z2141⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6378,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z387,Z4540,(R Z7584 u88 88),Z387⟩,⟨Z1562,Z5275,Z1562,Z1562⟩,⟨Z2295,Z5701,Z2295,Z2295⟩,⟨Z3351,(R (R Z6531 u88 88) u119 119),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z687 78),Z4830,(R Z7763 u28 28),(R u78 Z687 78)⟩,⟨Z1753,(R Z5374 u90 90),Z1753,Z1753⟩,⟨Z2455,Z5856,Z2455,Z2455⟩,⟨Z3570,Z6799,Z3570,Z3570⟩⟩,⟨⟨Z926,(R (R (R Z5088 u29 29) u84 84) u93 93),Z926,Z926⟩,⟨Z1921,Z5486,Z1921,Z1921⟩,⟨Z2722,(R Z6112 u80 80),Z2722,Z2722⟩,⟨Z3782,(R Z6933 u80 80),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z194,(R Z4263 u90 90),(R Z7417 u80 80),Z194⟩,⟨(R u57 Z1245 57),Z5212,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2183,Z5609,Z2183,Z2183⟩,⟨(R u121 Z3059 121),Z6418,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z460,(R Z4756 u84 84),Z7619,Z460⟩,⟨(R Z1603 u93 93),Z5306,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2339,Z5731,Z2339,Z2339⟩,⟨Z3390,(R (R Z6568 u28 28) u119 119),Z3390,Z3390⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z4854,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R Z1790 u43 43),(R Z5402 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2530,Z5974,Z2530,Z2530⟩,⟨Z3632,(R Z6832 u88 88),Z3632,Z3632⟩⟩,⟨⟨Z982,(R (R (R Z5107 u29 29) u84 84) u93 93),Z982,Z982⟩,⟨Z1955,(R (R Z5513 u29 29) u93 93),Z1955,Z1955⟩,⟨(R u62 Z2780 62),Z6240,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3833,Z6973,Z3833,Z3833⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40168 ok40168)
