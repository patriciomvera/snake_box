import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s23966 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85766202163211) (lf 90117) (lf 90117)) (node (lf 10994466657705893576714) (lf 15301640256) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449731143) (lf 7453205258689818394636) (lf 7449731143) (lf 7449731143)) (lf 1941613)) (node (node (lf 1269899) (lf 9060614208) (lf 1269899) (lf 1269899)) (node (lf 1515685) (lf 900814490990870572) (lf 1515685) (lf 1515685)) (node (lf 135804653068439) (lf 828755800259641370) (lf 135804653068439) (lf 135804653068439)) (lf 140754200363192)) (node (node (lf 1812127763) (lf 963872580610506776) (lf 1812127763) (lf 1812127763)) (node (lf 55531042054213) (lf 1026930673720262728) (lf 55531042054213) (lf 55531042054213)) (node (lf 14832738461) (lf 936856486981271620) (lf 14832738461) (lf 14832738461)) (lf 3309867)) (node (node (lf 4228112407) (lf 7527109337371195686940) (lf 4228112407) (lf 4228112407)) (node (lf 128107132035271) (lf 7453115184498247565320) (lf 128107132035271) (lf 128107132035271)) (lf 1044961022799544484) (lf 3424615))) (node (node (node (lf 1204359) (lf 13422878792) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 126457528238156) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192777) (lf 882806691430170636) (lf 62128917192777) (lf 62128917192777)) (lf 7584210991)) (node (node (lf 7526974222789667537028) (lf 1008923970718318603) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 2039993) (lf 8265123224305089069100) (lf 2039993) (lf 2039993)) (node (lf 8120885273) (lf 7674638256163890004000) (lf 8120885273) (lf 8120885273)) (lf 3187075)) (node (node (lf 47830836387863) (lf 1026932871938015256) (lf 47830836387863) (lf 47830836387863)) (node (lf 125907840311429) (lf 8412724216084984234060) (lf 125907840311429) (lf 125907840311429)) (node (lf 1008928926708908190) (lf 8560226107782356140102) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3522881)) (node (node (lf 35736342749209) (lf 8043699236229295472668) (lf 35736342749209) (lf 35736342749209)) (node (lf 120410416455883) (lf 828753600028393480) (lf 120410416455883) (lf 120410416455883)) (lf 128108608413863) (lf 3449251))) (node (node (node (lf 11074084997) (lf 1106032) (lf 11074084997) (lf 11074084997)) (node (lf 3288719399) (lf 123159932829786) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229322158224) (lf 8560226075896518934540) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 958515)) (node (node (lf 1302667) (lf 774704900767711256) (lf 1302667) (lf 1302667)) (node (lf 4362575901) (lf 7896161328929044070458) (lf 4362575901) (lf 4362575901)) (node (lf 12765570287955624935450) (lf 828759099599880230) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3326221)) (node (node (lf 120407194837147) (lf 119854284357656) (lf 120407194837147) (lf 120407194837147)) (node (lf 127007486189767) (lf 9150621005030519259220) (lf 127007486189767) (lf 127007486189767)) (lf 141302345375905) (lf 3375437)) (node (node (lf 123156108132496) (lf 8412724189696705167388) (lf 123156108132496) (lf 123156108132496)) (node (lf 100344827885064449117683724) (lf 8560145008904202862600) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 66527500755045) (lf 3473791))) (node (node (node (lf 1630343) (lf 94565516541963) (lf 1630343) (lf 1630343)) (node (lf 16040452263) (lf 7527109346167288709164) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 7305703369191469744150) (lf 1744981) (lf 1744981)) (lf 974951)) (node (node (lf 3288473609) (lf 15301640216) (lf 3288473609) (lf 3288473609)) (node (lf 4765294659) (lf 1008926169741606976) (lf 4765294659) (lf 4765294659)) (node (lf 6241869853) (lf 7453376411968333201450) (lf 6241869853) (lf 6241869853)) (lf 3375389)) (node (node (lf 85837127663781805736280076) (lf 123155772080156) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4899528713) (lf 9150621013826612281444) (lf 4899528713) (lf 4899528713)) (lf 1859779) (lf 3539291)) (node (node (lf 125905692565667) (lf 136350985551916) (lf 125905692565667) (lf 125905692565667)) (node (lf 121509793800333) (lf 7453160222693544607756) (lf 121509793800333) (lf 121509793800333)) (lf 128108541542600) (lf 116557292929048)))) (node (node (node (node (lf 548871) (lf 963856087935844363) (lf 548871) (lf 548871)) (node (lf 11611234467) (lf 116561655005256) (lf 11611234467) (lf 11611234467)) (node (lf 14966989007) (lf 828753600296828940) (lf 14966989007) (lf 14966989007)) (lf 7315693645)) (node (node (lf 42334217805837) (lf 1008916277022687304) (lf 42334217805837) (lf 42334217805837)) (node (lf 16577454265) (lf 8412634126500250615852) (lf 16577454265) (lf 16577454265)) (node (lf 1108003719927611542) (lf 828759098794573850) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1711431637323710524)) (node (node (lf 10403111059) (lf 119852807749656) (lf 10403111059) (lf 10403111059)) (node (lf 112713432342723) (lf 1117002666804641864) (lf 112713432342723) (lf 112713432342723)) (node (lf 6376087639) (lf 1044943977549987910) (lf 6376087639) (lf 6376087639)) (lf 3309873)) (node (node (lf 10805829783) (lf 9150422815860589019164) (lf 10805829783) (lf 10805829783)) (node (lf 114912455598217) (lf 7674521149379438624776) (lf 114912455598217) (lf 114912455598217)) (lf 61029942616103) (lf 3285391))) (node (node (node (lf 1597579) (lf 14227767303) (lf 1597579) (lf 1597579)) (node (lf 90673421238057828838834188) (lf 119860995244116) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 101553901350691461298454544) (lf 7453340366678639755276) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 16040911023)) (node (node (lf 90119) (lf 1117010364392734806) (lf 90119) (lf 90119)) (node (lf 11584834534455804051482) (lf 1008900882047959084) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 8120868937) (lf 1044936279357980704) (lf 8120868937) (lf 8120868937)) (lf 3482023)) (node (node (lf 10256777031044682629126) (lf 1008922871206674456) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8412634141899923931268) (lf 9150611993433217990732) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 6510338141) (lf 3227973)) (node (node (lf 53330676293661) (lf 918820093407363100) (lf 53330676293661) (lf 53330676293661)) (node (lf 14698520779) (lf 828759097586614280) (lf 14698520779) (lf 14698520779)) (lf 135805726941383) (lf 3219847))) (node (node (node (lf 13221601413) (lf 16644137080) (lf 13221601413) (lf 13221601413)) (node (lf 4228243499) (lf 136354072559706) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 6493974572352735019030) (lf 6107603027) (lf 6107603027)) (lf 811091)) (node (node (lf 1433735) (lf 981870486713761816) (lf 1433735) (lf 1433735)) (node (lf 4362592287) (lf 9150548933142830039098) (lf 4362592287) (lf 4362592287)) (node (lf 122610245066955) (lf 891813892429758502) (lf 122610245066955) (lf 122610245066955)) (lf 3260687)) (node (node (lf 120409073901723) (lf 123152819290136) (lf 120409073901723) (lf 120409073901723)) (node (lf 8486430125394151096454) (lf 1008923971792142422) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 9445746397716005126304) (lf 3211601)) (node (node (lf 2885984291) (lf 1116978477548830748) (lf 2885984291) (lf 2885984291)) (node (lf 114912724082885) (lf 8560172030501967134728) (lf 114912724082885) (lf 114912724082885)) (lf 66527500755017) (lf 85770966892568))) (node (node (node (lf 9740205143287027277830) (lf 954865381221548043) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 62126769446957) (lf 9150422824656682041388) (lf 62126769446957) (lf 62126769446957)) (node (lf 14832804037) (lf 1044936278686892054) (lf 14832804037) (lf 14832804037)) (lf 16712130775)) (node (node (lf 5436219409) (lf 94562295316504) (lf 5436219409) (lf 5436219409)) (node (lf 13624713411) (lf 1035951066443415616) (lf 13624713411) (lf 13624713411)) (node (lf 6241820749) (lf 1044936280431722544) (lf 6241820749) (lf 6241820749)) (lf 3522845)) (node (node (lf 10537361549) (lf 6862963500321660567580) (lf 10537361549) (lf 10537361549)) (node (lf 44535120437257) (lf 792710508083281932) (lf 44535120437257) (lf 44535120437257)) (lf 107598678076773038304280612) (lf 3277151)) (node (node (lf 125905692565637) (lf 116560715481146) (lf 125905692565637) (lf 125905692565637)) (node (lf 8707800064226900869260) (lf 6125012663782550487052) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16040960227) (lf 119855827861528)))) (node (node (node (node (lf 286739) (lf 11543830572) (lf 286739) (lf 286739)) (node (lf 12550791339) (lf 125357748158536) (lf 12550791339) (lf 12550791339)) (node (lf 16040714443) (lf 7010528436916257636364) (lf 16040714443) (lf 16040714443)) (lf 1941709)) (node (node (lf 95118293082253) (lf 1026932871938015243) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819161239) (lf 8043735273822407524396) (lf 12819161239) (lf 12819161239)) (node (lf 5839167561) (lf 8560181047596826542106) (lf 5839167561) (lf 5839167561)) (lf 17181802716)) (node (node (lf 14295474323) (lf 136347495432216) (lf 14295474323) (lf 14295474323)) (node (lf 125907840311491) (lf 954875278705459276) (lf 125907840311491) (lf 125907840311491)) (node (lf 105784551419033653416149022) (lf 1071978769453793374) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3506491)) (node (node (lf 12819095707) (lf 981870486714056732) (lf 12819095707) (lf 12819095707)) (node (lf 936859236700815496) (lf 828750301493461000) (lf 936859236700815496) (lf 936859236700815496)) (lf 108203214782563847118569510) (lf 3441009))) (node (node (node (lf 7158066364012550996100) (lf 14630469643) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 14227996756) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573321) (lf 7453367388276404027404) (lf 123709085573321) (lf 123709085573321)) (lf 62129856716849)) (node (node (lf 385055) (lf 119854284357643) (lf 385055) (lf 385055)) (node (lf 12752216218) (lf 1116987273641852972) (lf 12752216218) (lf 12752216218)) (node (lf 6510157849) (lf 8560181050895361425440) (lf 6510157849) (lf 6510157849)) (lf 3227913)) (node (node (lf 18143619768329) (lf 981902372551442456) (lf 18143619768329) (lf 18143619768329)) (node (lf 1630279) (lf 8265105231896812109908) (lf 1630279) (lf 1630279)) (lf 53332689952801) (lf 3227975)) (node (node (lf 87046201075363972919820304) (lf 8486457122796149047324) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8043708269824413548682) (lf 7674638242969750470664) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 9076870068535266394310) (lf 3441021))) (node (node (node (lf 1105927) (lf 954857684640038923) (lf 1105927) (lf 1105927)) (node (lf 11879702699) (lf 136354475212896) (lf 11879702699) (lf 11879702699)) (node (lf 14295916739) (lf 6272631657866327261206) (lf 14295916739) (lf 14295916739)) (lf 1859795)) (node (node (lf 1695919) (lf 12482723864) (lf 1695919) (lf 1695919)) (node (lf 105015844126878) (lf 954873077803057216) (lf 105015844126878) (lf 105015844126878)) (node (lf 999920078253867210) (lf 1044936279760633894) (lf 999920078253867210) (lf 999920078253867210)) (lf 3227927)) (node (node (lf 8043618172539944263818) (lf 136347495825432) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1646665) (lf 1117010363386036310) (lf 1646665) (lf 1646665)) (lf 6913040483) (lf 3424597)) (node (node (lf 11476967587) (lf 112161729380396) (lf 11476967587) (lf 11476967587)) (node (lf 121509793849541) (lf 8560181037701221892104) (lf 121509793849541) (lf 121509793849541)) (lf 66528037642313) (lf 94567060045848))) (node (node (node (lf 109960357789828) (lf 102262098051083) (lf 109960357789828) (lf 109960357789828)) (node (lf 97318457409680) (lf 981879282807078956) (lf 97318457409680) (lf 97318457409680)) (node (lf 6376054807) (lf 7674728322658879438870) (lf 6376054807) (lf 6376054807)) (lf 2023639)) (node (node (lf 14026940557) (lf 963864884028997656) (lf 14026940557) (lf 14026940557)) (node (lf 14161600707) (lf 9150503904843137646664) (lf 14161600707) (lf 14161600707)) (node (lf 14832853205) (lf 8560172052492199690288) (lf 14832853205) (lf 14832853205)) (lf 3162407)) (node (node (lf 990879889489084556) (lf 7895981168451274506268) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 7047094345) (lf 101166881873968) (lf 7047094345) (lf 7047094345)) (lf 128108474425541) (lf 3514795)) (node (node (lf 1324083581831888902) (lf 126456320278586) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 5436465227) (lf 7010456379322219577356) (lf 5436465227) (lf 5436465227)) (lf 16040878251) (lf 125353386082328)))) (node (node (node (node (lf 1138821) (lf 12482723851) (lf 1138821) (lf 1138821)) (node (lf 26941055131685) (lf 116561923440716) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 8560054939110678544396) (lf 1712209) (lf 1712209)) (lf 15906480301)) (node (node (lf 112710479093893) (lf 1026937269984591883) (lf 112710479093893) (lf 112710479093893)) (node (lf 135252682408102) (lf 8043744281021662281772) (lf 135252682408102) (lf 135252682408102)) (node (lf 8120967255) (lf 8560027928508030550048) (lf 8120967255) (lf 8120967255)) (lf 210014640521278)) (node (node (lf 1745053) (lf 1117002666804314136) (lf 1745053) (lf 1745053)) (node (lf 112713432342661) (lf 8265123241897275113548) (lf 112713432342661) (lf 112713432342661)) (node (lf 123710025162911) (lf 8191246189211708604484) (lf 123710025162911) (lf 123710025162911)) (lf 3408193)) (node (node (lf 14966841503) (lf 1116978477548437532) (lf 14966841503) (lf 14966841503)) (node (lf 1044949476249731208) (lf 6272631650169745866760) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 135805726957799) (lf 3252619))) (node (node (node (lf 2483134469) (lf 15301927012) (lf 2483134469) (lf 2483134469)) (node (lf 1062944631225090188) (lf 125358687682646) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1008921229322191048) (lf 8781541968785162420236) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 13577312605488510795824)) (node (node (lf 1187975) (lf 1117015860944044039) (lf 1187975) (lf 1187975)) (node (lf 4362575931) (lf 1026922976333267002) (lf 4362575931) (lf 4362575931)) (node (lf 1794139) (lf 828753601907441700) (lf 1794139) (lf 1794139)) (lf 3178765)) (node (node (lf 1269787) (lf 117655261069336) (lf 1269787) (lf 1269787)) (node (lf 98531217821735768226848774) (lf 981901274516242516) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 141302345490641) (lf 3424585)) (node (node (lf 88521290514576) (lf 8412697168098940895260) (lf 88521290514576) (lf 88521290514576)) (node (lf 42336231399437) (lf 891813890416492552) (lf 42336231399437) (lf 42336231399437)) (lf 9076870068535266164902) (lf 3359103))) (node (node (node (lf 581639) (lf 981879286095626284) (lf 581639) (lf 581639)) (node (lf 11745452199) (lf 15435956326) (lf 11745452199) (lf 11745452199)) (node (lf 14430134419) (lf 828753600967917590) (lf 14430134419) (lf 14430134419)) (lf 958549)) (node (node (lf 2214731789) (lf 14227767320) (lf 2214731789) (lf 2214731789)) (node (lf 11806208975238779502624) (lf 1117009263874179136) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1810525) (lf 8191246172719034187814) (lf 1810525) (lf 1810525)) (lf 3162395)) (node (node (lf 18143888236557) (lf 109961632350236) (lf 18143888236557) (lf 18143888236557)) (node (lf 5436416071) (lf 1026940569324912730) (lf 5436416071) (lf 5436416071)) (lf 15369789603) (lf 3359067)) (node (node (lf 15235113123) (lf 123156845821996) (lf 15235113123) (lf 15235113123)) (node (lf 130306155323589) (lf 6272568601973985820684) (lf 130306155323589) (lf 130306155323589)) (lf 136904835915977) (lf 109960223064088))) (node (node (node (lf 221195) (lf 117653516058635) (lf 221195) (lf 221195)) (node (lf 11879694480) (lf 94565516705836) (lf 11879694480) (lf 11879694480)) (node (lf 122609976631447) (lf 7674755344256643710998) (lf 122609976631447) (lf 122609976631447)) (lf 140754200477928)) (node (node (lf 11879587985) (lf 94565516541976) (lf 11879587985) (lf 11879587985)) (node (lf 8338874188302428700867) (lf 8265105225299742343240) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101305037) (lf 8560289146082511536176) (lf 15101305037) (lf 15101305037)) (lf 3326247)) (node (node (lf 6375612447) (lf 8486276978811053899804) (lf 6375612447) (lf 6375612447)) (node (lf 99135754491495030974873608) (lf 6051162634893771505672) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 128108474179749) (lf 3457381)) (node (node (lf 15503581351) (lf 14227767360) (lf 15503581351) (lf 15503581351)) (node (lf 5302214727) (lf 7674539165976971395084) (lf 5302214727) (lf 5302214727)) (lf 130857723248810) (lf 136348502523928))))) (node (node (node (node (node (lf 155653) (lf 918820090991050763) (lf 155653) (lf 155653)) (node (lf 10994520702001000833034) (lf 15435874368) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 7449862223) (lf 8560009903114404757516) (lf 7449862223) (lf 7449862223)) (lf 7584194661)) (node (node (lf 1400971) (lf 7516717067) (lf 1400971) (lf 1400971)) (node (lf 1507492) (lf 7822338316140471222316) (lf 1507492) (lf 1507492)) (node (lf 1108007568553951430) (lf 7674611231267590848538) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 893021)) (node (node (lf 1237139) (lf 109955995140120) (lf 1237139) (lf 1237139)) (node (lf 55531042086981) (lf 9150611991234194735176) (lf 55531042086981) (lf 55531042086981)) (node (lf 1826911) (lf 1044942878038360132) (lf 1826911) (lf 1826911)) (lf 3391789)) (node (node (lf 6375596055) (lf 7822257242551085383708) (lf 6375596055) (lf 6375596055)) (node (lf 114912455614601) (lf 6493929528659879837704) (lf 114912455614601) (lf 114912455614601)) (lf 1062975421309026468) (lf 3457383))) (node (node (node (lf 1597575) (lf 13422362635) (lf 1597575) (lf 1597575)) (node (lf 33538393350157) (lf 13691125836) (lf 33538393350157) (lf 33538393350157)) (node (lf 101553310987325458780586000) (lf 909828289194442764) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 7449927727)) (node (node (lf 7527046280383705464964) (lf 1035945571099918422) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1531963) (lf 8412697176895033917484) (lf 1531963) (lf 1531963)) (node (lf 6510256201) (lf 8560081971703559094304) (lf 6510256201) (lf 6510256201)) (lf 3318163)) (node (node (lf 10256524826167014998022) (lf 112157702848536) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 125908377182341) (lf 9150593979034708475980) (lf 125908377182341) (lf 125908377182341)) (node (lf 1008928926440472734) (lf 8560289163674697580624) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3547567)) (node (node (lf 35736342732825) (lf 8265060165114212745244) (lf 35736342732825) (lf 35736342732825)) (node (lf 13893214411) (lf 7305658325498614562824) (lf 13893214411) (lf 13893214411)) (lf 131407143526599) (lf 3473785))) (node (node (node (lf 13221568645) (lf 1138800) (lf 13221568645) (lf 13221568645)) (node (lf 4228259887) (lf 125358956118106) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229187940496) (lf 8781587004781436207116) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 974947)) (node (node (lf 1433739) (lf 837755296490422296) (lf 1433739) (lf 1433739)) (node (lf 4094009373) (lf 8043735281518988918842) (lf 4094009373) (lf 4094009373)) (node (lf 12765561280206010400794) (lf 7010555472807673069606) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3162383)) (node (node (lf 102814874558611) (lf 1117012562409111576) (lf 102814874558611) (lf 102814874558611)) (node (lf 127008023060679) (lf 1117009263874408532) (lf 127008023060679) (lf 127008023060679)) (lf 1153045214564942032) (lf 3391821)) (node (node (lf 123156108116112) (lf 8486511165991677591580) (lf 123156108116112) (lf 123156108116112)) (node (lf 100344827939109294114947084) (lf 7305793433487435923464) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 57731273498697) (lf 3506559))) (node (node (node (lf 9739988966106397196292) (lf 102258876825611) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16040583343) (lf 7822257251347178405932) (lf 16040583343) (lf 16040583343)) (node (lf 12544308438262509879364) (lf 8560081966206000955414) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 974935)) (node (node (lf 5435957257) (lf 15435874328) (lf 5435957257) (lf 5435957257)) (node (lf 5033730115) (lf 1026940568519524416) (lf 5033730115) (lf 5033730115)) (node (lf 6510321749) (lf 7674755355251759988778) (lf 6510321749) (lf 6510321749)) (lf 3391773)) (node (node (lf 10805813403) (lf 125354795368476) (lf 10805813403) (lf 10805813403)) (node (lf 57729259986953) (lf 1117018059967430756) (lf 57729259986953) (lf 57729259986953)) (lf 1859747) (lf 3162463)) (node (node (lf 15369281699) (lf 12482773050) (lf 15369281699) (lf 15369281699)) (node (lf 130305886822541) (lf 7674521151578461880332) (lf 130305886822541) (lf 130305886822541)) (lf 1117020816129425608) (lf 116553869885451)))) (node (node (node (node (lf 155659) (lf 981870486713761803) (lf 155659) (lf 155659)) (node (lf 12550774955) (lf 117661166649416) (lf 12550774955) (lf 12550774955)) (node (lf 16040730831) (lf 7453232280287582666764) (lf 16040730831) (lf 16040730831)) (lf 7315693613)) (node (node (lf 80999653353768227677749252) (lf 954875276826345483) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416508055) (lf 918828889500385324) (lf 12416508055) (lf 12416508055)) (node (lf 1108007568553853078) (lf 8191147086930162090010) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2105581)) (node (node (lf 14161207443) (lf 125351036977176) (lf 14161207443) (lf 14161207443)) (node (lf 117111478853827) (lf 8043735291414593568844) (lf 117111478853827) (lf 117111478853827)) (node (lf 6376087631) (lf 936859785516154954) (lf 6376087631) (lf 6376087631)) (lf 3359035)) (node (node (lf 12819112095) (lf 918820090991345692) (lf 12819112095) (lf 12819112095)) (node (lf 128106595131529) (lf 8191029983444245594120) (lf 128106595131529) (lf 128106595131529)) (lf 61029808136231) (lf 3342703))) (node (node (node (lf 1335443) (lf 14228185172) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307602444) (lf 123159530176596) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 101553901350691461164236816) (lf 7674701295563557027852) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 131407076245678)) (node (node (lf 253963) (lf 1008926169741606923) (lf 253963) (lf 253963)) (node (lf 11584834534455803985946) (lf 9150593961442522431532) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 5704851481) (lf 1071957877122252832) (lf 5704851481) (lf 5704851481)) (lf 3383707)) (node (node (lf 14429642899) (lf 1026937269984591896) (lf 14429642899) (lf 14429642899)) (node (lf 8412670170696942895236) (lf 1035940071998275660) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 53332690051105) (lf 3342661)) (node (node (lf 35736342700049) (lf 9150503880653881835548) (lf 35736342700049) (lf 35736342700049)) (node (lf 13893198019) (lf 7010555456314998652936) (lf 13893198019) (lf 13893198019)) (lf 135805726941351) (lf 3375485))) (node (node (node (lf 1351813) (lf 837764092583575563) (lf 1351813) (lf 1351813)) (node (lf 4228243495) (lf 125359358771296) (lf 4228243495) (lf 4228243495)) (node (lf 6107619411) (lf 828750302432985110) (lf 6107619411) (lf 6107619411)) (lf 811059)) (node (node (lf 1695879) (lf 1026906483658555416) (lf 1695879) (lf 1695879)) (node (lf 11732417495893935505438) (lf 8412697184591615311930) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122610245066907) (lf 909828290939273254) (lf 122610245066907) (lf 122610245066907)) (lf 3293455)) (node (node (lf 120409073868947) (lf 1117015860944044056) (lf 120409073868947) (lf 120409073868947)) (node (lf 8486466154191170060422) (lf 9150593984532266614870) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1153045214564843680) (lf 3244369)) (node (node (lf 2886000675) (lf 102266124582956) (lf 2886000675) (lf 2886000675)) (node (lf 121510062301387) (lf 7453376393276635529224) (lf 121510062301387) (lf 121510062301387)) (lf 66528037642341) (lf 85763786211339))) (node (node (node (lf 79174032212100) (lf 963872580610506763) (lf 79174032212100) (lf 79174032212100)) (node (lf 62126769446929) (lf 918828887084367916) (lf 62126769446929) (lf 62126769446929)) (node (lf 120960574963908) (lf 8560145016600784257046) (lf 120960574963908) (lf 120960574963908)) (lf 2040055)) (node (node (lf 9731940489) (lf 900814488306286616) (lf 9731940489) (lf 9731940489)) (node (lf 14161584323) (lf 1117015860944044096) (lf 14161584323) (lf 14161584323)) (node (lf 6241820701) (lf 7305766433879904206896) (lf 6241820701) (lf 6241820701)) (lf 3178785)) (node (node (lf 121506572230797) (lf 774704902110019612) (lf 121506572230797) (lf 121506572230797)) (node (lf 7047028805) (lf 1071933684980760588) (lf 7047028805) (lf 7047028805)) (lf 107598678058756990325784612) (lf 3318163)) (node (node (lf 15369281669) (lf 119859250413626) (lf 15369281669) (lf 15369281669)) (node (lf 8707854109071898132620) (lf 6272586616372495335436) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 15906660523) (lf 123154362794008)))) (node (node (node (node (lf 548883) (lf 11543085067) (lf 548883) (lf 548883)) (node (lf 12550758563) (lf 126457259802696) (lf 12550758563) (lf 12550758563)) (node (lf 14966972615) (lf 7305676342096147333132) (lf 14966972615) (lf 14966972615)) (lf 1941677)) (node (node (lf 112710479126669) (lf 112157702848523) (lf 112710479126669) (lf 112710479126669)) (node (lf 16577454231) (lf 8412670155297269645356) (lf 16577454231) (lf 16577454231)) (node (lf 8120885333) (lf 8191291202118238208026) (lf 8120885333) (lf 8120885333)) (lf 7449862207)) (node (node (lf 1745043) (lf 954873077803057176) (lf 1745043) (lf 1745043)) (node (lf 125908377182403) (lf 9150539935839179931724) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025195735) (lf 1071984267011932264) (lf 123710025195735) (lf 123710025195735)) (lf 3522875)) (node (node (lf 14966579355) (lf 1008892084880932892) (lf 14966579355) (lf 14966579355)) (node (lf 8560226109437932765320) (lf 7305631303900850290696) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 131407277777123) (lf 3457393))) (node (node (node (lf 872488965) (lf 15033171975) (lf 872488965) (lf 872488965)) (node (lf 792728653582860428) (lf 136353669906516) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709085556937) (lf 7453376395475658784780) (lf 123709085556937) (lf 123709085556937)) (lf 62129454063665)) (node (node (lf 647199) (lf 119856096477274) (lf 647199) (lf 647199)) (node (lf 104466155389082) (lf 918836583665762362) (lf 104466155389082) (lf 104466155389082)) (node (lf 8120967193) (lf 8560226086891635212320) (lf 8120967193) (lf 8120967193)) (lf 3260681)) (node (node (lf 2214797335) (lf 1008923970718318616) (lf 2214797335) (lf 2214797335)) (node (lf 56630687899719) (lf 8486466160781729382484) (lf 56630687899719) (lf 56630687899719)) (lf 6510223393) (lf 3260743)) (node (node (lf 87046201075363972919787536) (lf 954848890426392604) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1679437) (lf 8191147077034557440008) (lf 1679437) (lf 1679437)) (lf 9076870068535266394278) (lf 3473789))) (node (node (node (lf 73735) (lf 963864887317676076) (lf 73735) (lf 73735)) (node (lf 11879702695) (lf 126459138850916) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 6493992586751244533782) (lf 14295916691) (lf 14295916691)) (lf 16510632146)) (node (node (lf 7600842271574581133446) (lf 524312) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35738356162593) (lf 963882476215304256) (lf 35738356162593) (lf 35738356162593)) (node (lf 999920078253867162) (lf 1071957877524906022) (lf 999920078253867162) (lf 999920078253867162)) (lf 3277079)) (node (node (lf 8043618171440365453450) (lf 94568469331996) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 44535120453701) (lf 8412724223781565628506) (lf 44535120453701) (lf 44535120453701)) (lf 15504023779) (lf 3490133)) (node (node (lf 15235063971) (lf 116559775957036) (lf 15235063971) (lf 15235063971)) (node (lf 130305886871749) (lf 8191291192222633558024) (lf 130305886871749) (lf 130305886871749)) (lf 13282196226605860044872) (lf 94560952975371))) (node (node (node (lf 109960827576454) (lf 112155286831115) (lf 109960827576454) (lf 109960827576454)) (node (lf 11879694508) (lf 1008900880973955116) (lf 11879694508) (lf 11879694508)) (node (lf 5839052823) (lf 7453376400973216923670) (lf 5839052823) (lf 5839052823)) (lf 2039929)) (node (node (lf 10805715081) (lf 981879282806915096) (lf 10805715081) (lf 10805715081)) (node (lf 15235342531) (lf 7896161336625625464904) (lf 15235342531) (lf 15235342531)) (node (lf 14832853197) (lf 7674737344151785357360) (lf 14832853197) (lf 14832853197)) (lf 3227943)) (node (node (lf 2214846491) (lf 8043555121041219354652) (lf 2214846491) (lf 2214846491)) (node (lf 5436416009) (lf 1044931878425788464) (lf 5436416009) (lf 5436416009)) (lf 125909316706469) (lf 3375461)) (node (node (lf 10847144907794593103878) (lf 136351925076026) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436465223) (lf 7231817308207136849932) (lf 5436465223) (lf 5436465223)) (lf 16040681643) (lf 125351036649483)))) (node (node (node (node (lf 1204357) (lf 1105984) (lf 1204357) (lf 1204357)) (node (lf 26941055131661) (lf 119860458373196) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843434569) (lf 8781415867995595816972) (lf 62127843434569) (lf 62127843434569)) (lf 1957999)) (node (node (lf 112711552835717) (lf 116555749425163) (lf 112711552835717) (lf 112711552835717)) (node (lf 135252682408086) (lf 8265105209906579554348) (lf 135252682408086) (lf 135252682408086)) (node (lf 6510272537) (lf 828753601639006240) (lf 6510272537) (lf 6510272537)) (lf 210014103650366)) (node (node (lf 1745029) (lf 954875276826345496) (lf 1745029) (lf 1745029)) (node (lf 125908377215173) (lf 8486484170782192386124) (lf 125908377215173) (lf 125908377215173)) (node (lf 1008928926708973774) (lf 8560181070686570725444) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3440961)) (node (node (lf 8191210140627843104918) (lf 9150485866255372320796) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1663051) (lf 6493992579054663139336) (lf 1663051) (lf 1663051)) (lf 131407277777095) (lf 3375481))) (node (node (node (lf 4630618117) (lf 15301959780) (lf 4630618117) (lf 4630618117)) (node (lf 1062946280693858444) (lf 126458199326806) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8265082710607389065360) (lf 8191264172823892541452) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 13577312604388730732592)) (node (node (lf 1302673) (lf 125351842578443) (lf 1302673) (lf 1302673)) (node (lf 4094124077) (lf 1116994970222854202) (lf 4094124077) (lf 4094124077)) (node (lf 52232909840411) (lf 8560054952304818077732) (lf 52232909840411) (lf 52232909840411)) (lf 3195149)) (node (node (lf 50031738724379) (lf 1117010363385823256) (lf 50031738724379) (lf 50031738724379)) (node (lf 113812943986883) (lf 8486511196778003169364) (lf 113812943986883) (lf 113812943986883)) (lf 123710025113761) (lf 3162443)) (node (node (lf 1008894837821505680) (lf 8486484144393913319452) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 44535388872717) (lf 936849886690279432) (lf 44535388872717) (lf 44535388872717)) (lf 9076870067985174806694) (lf 3383707))) (node (node (node (lf 1122439) (lf 1008900880973791243) (lf 1122439) (lf 1122439)) (node (lf 12819226795) (lf 136354877866086) (lf 12819226795) (lf 12819226795)) (node (lf 14698569923) (lf 7305658333195195957270) (lf 14698569923) (lf 14698569923)) (lf 991351)) (node (node (lf 3288473613) (lf 14362001432) (lf 3288473613) (lf 3288473613)) (node (lf 1441187619047604256) (lf 981902372551442496) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6510321755) (lf 8560181054193896308774) (lf 6510321755) (lf 6510321755)) (lf 3195163)) (node (node (lf 33537051025421) (lf 112160655638556) (lf 33537051025421) (lf 33537051025421)) (node (lf 57729796874311) (lf 1035947768579670106) (lf 57729796874311) (lf 57729796874311)) (lf 1892579) (lf 3391835)) (node (node (lf 1017906985415508131) (lf 125355869110316) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 114912724033677) (lf 6493929530858903093260) (lf 114912724033677) (lf 114912724033677)) (lf 136904835899593) (lf 109960491499544))) (node (node (node (lf 352267) (lf 119852807749643) (lf 352267) (lf 352267)) (node (lf 11879678096) (lf 1116987273641459756) (lf 11879678096) (lf 11879678096)) (node (lf 118211661586583) (lf 7674566195271317061658) (lf 118211661586583) (lf 118211661586583)) (lf 1153058410315186360)) (node (node (lf 14027071633) (lf 1116987273641295896) (lf 14027071633) (lf 14027071633)) (node (lf 1613893) (lf 9150548940839411433544) (lf 1613893) (lf 1613893)) (node (lf 15101304989) (lf 1044939579503476798) (lf 15101304989) (lf 15101304989)) (lf 3162411)) (node (node (lf 2080595991) (lf 774704905331245084) (lf 2080595991) (lf 2080595991)) (node (lf 114912455614661) (lf 6272523563778688778248) (lf 114912455614661) (lf 114912455614661)) (lf 130307497435301) (lf 3506533)) (node (node (lf 1035923583015338118) (lf 14362001472) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989323) (lf 8191048000041778364428) (lf 6375989323) (lf 6375989323)) (lf 130857723052202) (lf 10469212171))))) (node (node (node (node (node (lf 286725) (lf 954848888546885643) (lf 286725) (lf 286725)) (node (lf 11745468587) (lf 16643981376) (lf 11745468587) (lf 11745468587)) (node (lf 14027448523) (lf 8781370831999322030092) (lf 14027448523) (lf 14027448523)) (lf 7584194637)) (node (node (lf 1663115) (lf 963880280480464968) (lf 1663115) (lf 1663115)) (node (lf 12819308711) (lf 8043699245025388494892) (lf 12819308711) (lf 12819308711)) (node (lf 999917328870719638) (lf 8191120065332397817882) (lf 999917328870719638) (lf 999917328870719638)) (lf 892989)) (node (node (lf 1269907) (lf 116553870213144) (lf 1269907) (lf 1269907)) (node (lf 97926090784102505085681668) (lf 1035937872975020104) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510338139) (lf 936857586492899398) (lf 6510338139) (lf 6510338139)) (lf 3457325)) (node (node (lf 6375858207) (lf 7896044218846057807900) (lf 6375858207) (lf 6375858207)) (node (lf 128106595147913) (lf 828744803935240200) (lf 128106595147913) (lf 128106595147913)) (lf 1062977070777794724) (lf 3309929))) (node (node (node (lf 1204363) (lf 13422911560) (lf 1204363) (lf 1204363)) (node (lf 90673421238059478307651620) (lf 136353133035596) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 101553901283135817486237712) (lf 936849886958714892) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 13503521126143398363182)) (node (node (lf 7527046286980775231620) (lf 117656804786262) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 34638576050203) (lf 981879284283686956) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120967253) (lf 8781442900588476366880) (lf 8120967253) (lf 8120967253)) (lf 3350935)) (node (node (lf 84023517438318590189256710) (lf 1117004865827602456) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8412670172896167502018) (lf 8486529206778466173004) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1004422578034032798) (lf 8781650092559614853200) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3178821)) (node (node (lf 53328528777241) (lf 8412634117704157593628) (lf 53328528777241) (lf 53328528777241)) (node (lf 120410282221763) (lf 7674593206973476683784) (lf 120410282221763) (lf 120410282221763)) (lf 131407143526567) (lf 3539321))) (node (node (node (lf 1155205) (lf 16644104312) (lf 1155205) (lf 1155205)) (node (lf 7449485359) (lf 126458467762266) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 8560289126291302236172) (lf 1728595) (lf 1728595)) (lf 974931)) (node (node (lf 1695883) (lf 85766202163224) (lf 1695883) (lf 1695883)) (node (lf 1564735) (lf 8486457139288823463994) (lf 1564735) (lf 1564735)) (node (lf 12765570287405265141786) (lf 855785095410728998) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3211535)) (node (node (lf 120407060603027) (lf 1026943867054456856) (lf 120407060603027) (lf 120407060603027)) (node (lf 127008023109831) (lf 981902374027870294) (lf 127008023109831) (lf 127008023109831)) (lf 1013431976714698912) (lf 3457357)) (node (node (lf 1335331) (lf 9150593952646429409308) (lf 1335331) (lf 1335331)) (node (lf 100344827939107644646129676) (lf 7674728314962298044424) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 66528037642343) (lf 3539327))) (node (node (node (lf 79791760533807327459983364) (lf 918836583665713163) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1450033) (lf 8043618180232095678508) (lf 1450033) (lf 1450033)) (node (lf 14832804051) (lf 891813891356016662) (lf 14832804051) (lf 14832804051)) (lf 7986798679)) (node (node (lf 3288604689) (lf 917528) (lf 3288604689) (lf 3288604689)) (node (lf 5033746499) (lf 119854284357696) (lf 5033746499) (lf 5033746499)) (node (lf 6510321741) (lf 882806693846089776) (lf 6510321741) (lf 6510321741)) (lf 3473693)) (node (node (lf 88521223397517) (lf 126454307012636) (lf 88521223397517) (lf 88521223397517)) (node (lf 5436416069) (lf 1117019159479058534) (lf 5436416069) (lf 5436416069)) (lf 1876069) (lf 3211615)) (node (node (lf 11611185285) (lf 109963645616186) (lf 11611185285) (lf 11611185285)) (node (lf 8707854109071898132676) (lf 8781325796003048243212) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 136355080093896) (lf 116557561364504)))) (node (node (node (node (lf 286731) (lf 1026906486276390940) (lf 286731) (lf 286731)) (node (lf 102816082649251) (lf 119860189937736) (lf 102816082649251) (lf 102816082649251)) (node (lf 13893198023) (lf 8191102043237306908684) (lf 13893198023) (lf 13893198023)) (lf 7315497005)) (node (node (lf 81000833945388945089052676) (lf 981896874993221643) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16577405095) (lf 9150503889449974857772) (lf 16577405095) (lf 16577405095)) (node (lf 9076798001593970114710) (lf 909828290133966874) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105565)) (node (node (lf 14161240211) (lf 126450682822680) (lf 14161240211) (lf 14161240211)) (node (lf 125907571876035) (lf 8412670172889455689804) (lf 125907571876035) (lf 125907571876035)) (node (lf 6376054863) (lf 999913478834339920) (lf 6376054863) (lf 6376054863)) (lf 3391803)) (node (node (lf 14966595743) (lf 954848888547180572) (lf 14966595743) (lf 14966595743)) (node (lf 128107132035209) (lf 8559964864919107715080) (lf 128107132035209) (lf 128107132035209)) (lf 108203214782563847118798918) (lf 3375473))) (node (node (node (lf 1597587) (lf 14227767307) (lf 1597587) (lf 1597587)) (node (lf 97318390292645) (lf 125358553464916) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858317001) (lf 8191210129628363997196) (lf 114912858317001) (lf 114912858317001)) (lf 62129856913489)) (node (node (lf 385035) (lf 1026940568519524363) (lf 385035) (lf 385035)) (node (lf 105015911211163) (lf 1026915280557473836) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120868889) (lf 7674701306558673305632) (lf 8120868889) (lf 8120868889)) (lf 3178761)) (node (node (lf 14429708439) (lf 1035944469373550616) (lf 14429708439) (lf 14429708439)) (node (lf 8412670172895966150788) (lf 9150621000632472748108) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 6510338129) (lf 3162439)) (node (node (lf 53330676293657) (lf 8043735265026314502172) (lf 53330676293657) (lf 53330676293657)) (node (lf 14698537163) (lf 7231916385199915925512) (lf 14698537163) (lf 14698537163)) (lf 131407143297191) (lf 3391869))) (node (node (node (lf 1613957) (lf 837764098019508268) (lf 1613957) (lf 1613957)) (node (lf 7449468967) (lf 126458870415456) (lf 7449468967) (lf 7449468967)) (node (lf 14430150867) (lf 7305631311597431685142) (lf 14430150867) (lf 14430150867)) (lf 2023651)) (node (node (lf 1433759) (lf 1035913683047514136) (lf 1433759) (lf 1433759)) (node (lf 12819325103) (lf 981886980865081402) (lf 12819325103) (lf 12819325103)) (node (lf 122610245001371) (lf 936849888703545382) (lf 122610245001371) (lf 122610245001371)) (lf 3326223)) (node (node (lf 6862900449933387776138) (lf 125351842578456) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8486466157489772093574) (lf 1026938370301657174) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1153045214430625952) (lf 3342673)) (node (node (lf 3422904355) (lf 11543248940) (lf 3422904355) (lf 3422904355)) (node (lf 130306155323595) (lf 7674737322161552801800) (lf 130306155323595) (lf 130306155323595)) (lf 62129454227529) (lf 1105944))) (node (node (node (lf 900799099506311300) (lf 981886979388424203) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11215908654132681342992) (lf 954857684640202796) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1761367) (lf 7305793441184017317910) (lf 1761367) (lf 1761367)) (lf 16577781975)) (node (node (lf 10805715085) (lf 918828887084204056) (lf 10805715085) (lf 10805715085)) (node (lf 15235326147) (lf 125351842578496) (lf 15235326147) (lf 15235326147)) (node (lf 6241755165) (lf 7305793455477668479024) (lf 6241755165) (lf 6241755165)) (lf 3244321)) (node (node (lf 10805813389) (lf 7527046286976412385308) (lf 10805813389) (lf 10805813389)) (node (lf 4899512329) (lf 792723702222815268) (lf 4899512329) (lf 4899512329)) (lf 107598678076771388835266596) (lf 3342687)) (node (node (lf 1026915284114751620) (lf 123157785346106) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854107422429315212) (lf 6493947545257412608012) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15906463915) (lf 123151744958475)))) (node (node (node (node (lf 548899) (lf 11543863340) (lf 548899) (lf 548899)) (node (lf 6862972516324592599178) (lf 13422690376) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714439) (lf 7453250294686092181516) (lf 16040714439) (lf 16040714439)) (lf 15906676941)) (node (node (lf 112711552868493) (lf 963886877550231636) (lf 112711552868493) (lf 112711552868493)) (node (lf 16577257623) (lf 954857686519414828) (lf 16577257623) (lf 16577257623)) (node (lf 5839167513) (lf 8560226083593100328986) (lf 5839167513) (lf 5839167513)) (lf 210014640652382)) (node (node (lf 1286277) (lf 963880277192015896) (lf 1286277) (lf 1286277)) (node (lf 117111747322053) (lf 8265105227498765598796) (lf 117111747322053) (lf 117111747322053)) (node (lf 123710025195727) (lf 8191291221909447508030) (lf 123710025195727) (lf 123710025195727)) (lf 3309887)) (node (node (lf 12819095703) (lf 1026906483658850332) (lf 12819095703) (lf 12819095703)) (node (lf 1044945627757707400) (lf 7674566185375712411656) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 128108608643271) (lf 3482023))) (node (node (node (lf 2483101701) (lf 15033491552) (lf 2483101701) (lf 2483101701)) (node (lf 1062946280693907620) (lf 119861129461846) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 123709085556881) (lf 8191246158425383026700) (lf 123709085556881) (lf 123709085556881)) (lf 13577312605488510992464)) (node (node (lf 81605370723245044590002182) (lf 1117012563415990362) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550750362) (lf 954865381221597242) (lf 12550750362) (lf 12550750362)) (node (lf 8120770585) (lf 8781587015776552484896) (lf 8120770585) (lf 8120770585)) (lf 3293449)) (node (node (lf 1677910025) (lf 1026938369496236056) (lf 1677910025) (lf 1677910025)) (node (lf 98530627489893313900199942) (lf 963886876006727764) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 12986944728738600452128) (lf 3293511)) (node (node (lf 123705863954589) (lf 9150548916650155622428) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535388921925) (lf 8560081958509419560968) (lf 44535388921925) (lf 44535388921925)) (lf 8781695141208057757862) (lf 3506557))) (node (node (node (lf 188423) (lf 963864884028997643) (lf 188423) (lf 188423)) (node (lf 12819243183) (lf 15301738596) (lf 12819243183) (lf 12819243183)) (node (lf 14698602707) (lf 7305649325995941199894) (lf 14698602707) (lf 14698602707)) (lf 991349)) (node (node (lf 1187857) (lf 13422362648) (lf 1187857) (lf 1187857)) (node (lf 1441187619047702576) (lf 112157702848576) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 999920078253801626) (lf 7305793449980110340134) (lf 999920078253801626) (lf 999920078253801626)) (lf 3293463)) (node (node (lf 8043618172539877081226) (lf 102265050841116) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4899528773) (lf 1008926170815397978) (lf 4899528773) (lf 4899528773)) (lf 1876195) (lf 3178841)) (node (node (lf 11476983971) (lf 117659287601196) (lf 11476983971) (lf 11476983971)) (node (lf 112713566560397) (lf 8560226073697495678984) (lf 112713566560397) (lf 112713566560397)) (lf 136904835916005) (lf 94567328481304))) (node (node (node (lf 1138699) (lf 116553870213131) (lf 1138699) (lf 1138699)) (node (lf 97318457409680) (lf 1026915279751872556) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232641372183) (lf 7674737329858134196246) (lf 52232641372183) (lf 52232641372183)) (lf 1693419988264583272)) (node (node (lf 11879456905) (lf 1008900880973791256) (lf 11879456905) (lf 11879456905)) (node (lf 14161633475) (lf 8265096218100487585864) (lf 14161633475) (lf 14161633475)) (node (lf 14832853149) (lf 8191246178216592326704) (lf 14832853149) (lf 14832853149)) (lf 3260711)) (node (node (lf 2214846487) (lf 8264916049926136627228) (lf 2214846487) (lf 2214846487)) (node (lf 57729796874249) (lf 122058139672670) (lf 57729796874249) (lf 57729796874249)) (lf 130307766132933) (lf 3391845)) (node (node (lf 11745419427) (lf 13422362688) (lf 11745419427) (lf 11745419427)) (node (lf 6376005711) (lf 7305604284502109274124) (lf 6376005711) (lf 6376005711)) (lf 15235375275) (lf 126452897726488)))) (node (node (node (node (lf 1335429) (lf 524299) (lf 1335429) (lf 1335429)) (node (lf 24741897609229) (lf 123158993305676) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843418185) (lf 8191147079233580695564) (lf 62127843418185) (lf 62127843418185)) (lf 7584211047)) (node (node (lf 112711552966797) (lf 1117009264881107028) (lf 112711552966797) (lf 112711552966797)) (node (lf 135252279607446) (lf 963864885774172204) (lf 135252279607446) (lf 135252279607446)) (node (lf 8120885321) (lf 7674593220167616217120) (lf 8120885321) (lf 8120885321)) (lf 17249018081)) (node (node (lf 116558702723204) (lf 963882476215304216) (lf 116558702723204) (lf 116558702723204)) (node (lf 125907571875973) (lf 981896876469731404) (lf 125907571875973) (lf 125907571875973)) (node (lf 8265145767599913156766) (lf 8560226106682844512324) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3473729)) (node (node (lf 1318945) (lf 7822338307344378200092) (lf 1318945) (lf 1318945)) (node (lf 99739700883462732043010058) (lf 7305649318299359805448) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 131407277777063) (lf 3408249))) (node (node (node (lf 9463472261) (lf 15436144742) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 14362214486) (lf 1433647) (lf 1433647)) (node (lf 941365585509941392) (lf 8781559983183671934988) (lf 941365585509941392) (lf 941365585509941392)) (lf 974965)) (node (node (lf 1433745) (lf 1117018060974129252) (lf 1433745) (lf 1433745)) (node (lf 4094124061) (lf 8043699252721969889338) (lf 4094124061) (lf 4094124061)) (node (lf 12765570287955625001034) (lf 8560081973902582349860) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3244301)) (node (node (lf 85232590831888008332066826) (lf 1008926169741606936) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 118210990497987) (lf 9150593983432754987092) (lf 118210990497987) (lf 118210990497987)) (lf 141302345490593) (lf 3195211)) (node (node (lf 123156108132508) (lf 981870488190664732) (lf 123156108132508) (lf 123156108132508)) (node (lf 51132727140365) (lf 999900281473581064) (lf 51132727140365) (lf 51132727140365)) (lf 1908841) (lf 3408255))) (node (node (node (lf 1237127) (lf 1026915279751708683) (lf 1237127) (lf 1237127)) (node (lf 16040452267) (lf 16643981424) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 6494019608349008805910) (lf 14698569875) (lf 14698569875)) (lf 8121147495)) (node (node (lf 5435957261) (lf 14630469656) (lf 5435957261) (lf 5435957261)) (node (lf 1441187618913386528) (lf 117655261069376) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6241869909) (lf 8560081977201117233194) (lf 6241869909) (lf 6241869909)) (lf 3277083)) (node (node (lf 33537319477261) (lf 116558702215196) (lf 33537319477261) (lf 33537319477261)) (node (lf 44535120453641) (lf 1117015860944175200) (lf 44535120453641) (lf 44535120453641)) (lf 15504007363) (lf 3473755)) (node (node (lf 1351717) (lf 126455380754476) (lf 1351717) (lf 1351717)) (node (lf 121510062301325) (lf 828744804203675660) (lf 121510062301325) (lf 121510062301325)) (lf 1117020816129425608) (lf 112159246352408))) (node (node (node (lf 614411) (lf 123151745286155) (lf 614411) (lf 614411)) (node (lf 3959840803) (lf 7822320301741961707564) (lf 3959840803) (lf 3959840803)) (node (lf 135804653068487) (lf 8560009910810986151962) (lf 135804653068487) (lf 135804653068487)) (lf 140754200477880)) (node (node (lf 14027202705) (lf 102258876825624) (lf 14027202705) (lf 14027202705)) (node (lf 46734412161093) (lf 9150593976835685220424) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832804045) (lf 891820490707484740) (lf 14832804045) (lf 14832804045)) (lf 3195179)) (node (node (lf 4228112411) (lf 9150359765465805717532) (lf 4228112411) (lf 4228112411)) (node (lf 128106595147973) (lf 6493884492663606050824) (lf 128106595147973) (lf 128106595147973)) (lf 1062977070778040516) (lf 3359079)) (node (node (lf 1400875) (lf 14630469696) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 8559982881516640485388) (lf 7449731147) (lf 7449731147)) (lf 129757540335786) (lf 774704900767711243))))) (node (node (node (node (node (lf 548869) (lf 954848892238331932) (lf 548869) (lf 548869)) (node (lf 102815948431523) (lf 112163608428616) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448519) (lf 8560027917512914272268) (lf 14027448519) (lf 14027448519)) (lf 7584194605)) (node (node (lf 1155085) (lf 1008916276754251848) (lf 1155085) (lf 1155085)) (node (lf 12819308695) (lf 8265060173910305767468) (lf 12819308695) (lf 12819308695)) (node (lf 1108007568553951382) (lf 8560054946807259938842) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 761917)) (node (node (lf 1728659) (lf 117653516058648) (lf 1728659) (lf 1728659)) (node (lf 97926681079912863791333380) (lf 9150620998433449492552) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510338135) (lf 999907981276201030) (lf 6510338135) (lf 6510338135)) (lf 3178801)) (node (node (lf 10805829787) (lf 8412553052910864777244) (lf 10805829787) (lf 10805829787)) (node (lf 128107132035269) (lf 7305586267904576503816) (lf 128107132035269) (lf 128107132035269)) (lf 1892455) (lf 3162479))) (node (node (node (lf 1335435) (lf 13690830855) (lf 1335435) (lf 1335435)) (node (lf 90673421238059478307651596) (lf 117661971955796) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 101553901350691461298487312) (lf 1044936278015803404) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 16040911055)) (node (node (lf 139275) (lf 117655261069323) (lf 139275) (lf 139275)) (node (lf 11584834534455804051498) (lf 8412724198492798189612) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6510256153) (lf 999900283084193824) (lf 6510256153) (lf 6510256153)) (lf 3449251)) (node (node (lf 10256777031044749778950) (lf 963886874261880856) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 7822338331541218279556) (lf 1026932872743518284) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1843297) (lf 3195205)) (node (node (lf 35736342732817) (lf 8486421093999130017820) (lf 35736342732817) (lf 35736342732817)) (node (lf 13758980291) (lf 6494019600652427411464) (lf 13758980291) (lf 13758980291)) (lf 127008828350631) (lf 3187075))) (node (node (node (lf 11074117765) (lf 16643981323) (lf 11074117765) (lf 11074117765)) (node (lf 3154468903) (lf 14630649946) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 8781650055176219508748) (lf 5839167571) (lf 5839167571)) (lf 974899)) (node (node (lf 1302663) (lf 963856087935844376) (lf 1302663) (lf 1302663)) (node (lf 4362592315) (lf 9150539925943575281722) (lf 4362592315) (lf 4362592315)) (node (lf 122610379350219) (lf 882806693175001126) (lf 122610379350219) (lf 122610379350219)) (lf 3244303)) (node (node (lf 120409073885339) (lf 1035951066443415576) (lf 120409073885339) (lf 120409073885339)) (node (lf 7896134315035445444742) (lf 9150566962934502342742) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1153045214564941984) (lf 3178833)) (node (node (lf 2617548835) (lf 8486529180390187106332) (lf 2617548835) (lf 2617548835)) (node (lf 100344827939109294114897932) (lf 8191237149027105013768) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 62129454243913) (lf 9060220939))) (node (node (node (lf 9740205138888510980100) (lf 918836587893719098) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 62126769446959) (lf 837764096207568940) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916741) (lf 999900282413105174) (lf 14295916741) (lf 14295916741)) (lf 16712130791)) (node (node (lf 5436088337) (lf 16643981336) (lf 5436088337) (lf 5436088337)) (node (lf 13356277955) (lf 1026943867054456896) (lf 13356277955) (lf 13356277955)) (node (lf 6510321693) (lf 936849889374634032) (lf 6510321693) (lf 6510321693)) (lf 3490077)) (node (node (lf 121506840682651) (lf 136349911810076) (lf 121506840682651) (lf 121506840682651)) (node (lf 57729796874309) (lf 891787500862357512) (lf 57729796874309) (lf 57729796874309)) (lf 107598678076773038304280644) (lf 3244383)) (node (node (lf 15369347237) (lf 112162668904506) (lf 15369347237) (lf 15369347237)) (node (lf 8117504253868195217548) (lf 5903651734897633214476) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 136355080077512) (lf 117656804573208)))) (node (node (node (node (lf 548875) (lf 85769423388683) (lf 548875) (lf 548875)) (node (lf 11745452195) (lf 123158724870216) (lf 11745452195) (lf 11745452195)) (node (lf 14966972619) (lf 828755799320117260) (lf 14966972619) (lf 14966972619)) (lf 1941733)) (node (node (lf 81000834017446539126980612) (lf 1008918473160097803) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16577405079) (lf 7896161321232462676012) (lf 16577405079) (lf 16577405079)) (node (lf 6510272597) (lf 1044936278955327514) (lf 6510272597) (lf 6510272597)) (lf 1941725)) (node (node (lf 1286291) (lf 7516717080) (lf 1286291) (lf 1286291)) (node (lf 117111747289283) (lf 8486457149184428113996) (lf 117111747289283) (lf 117111747289283)) (node (lf 6376054815) (lf 1044949475108126800) (lf 6376054815) (lf 6376054815)) (lf 3473723)) (node (node (lf 10671579287) (lf 963856087936139292) (lf 10671579287) (lf 10671579287)) (node (lf 1044949476249747652) (lf 6493974564656153624584) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 108203214782563847118798886) (lf 3408241))) (node (node (node (lf 1597603) (lf 14362402902) (lf 1597603) (lf 1597603)) (node (lf 95119232770189) (lf 126458065109076) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085573325) (lf 8781505939988143390732) (lf 123709085573325) (lf 123709085573325)) (lf 62129856913457)) (node (node (lf 647179) (lf 1026940571136852058) (lf 647179) (lf 647179)) (node (lf 12752216234) (lf 9150611975841031946284) (lf 12752216234) (lf 12752216234)) (node (lf 8120967241) (lf 8191210140623480274976) (lf 8120967241) (lf 8120967241)) (lf 3211529)) (node (node (lf 963857191810515078) (lf 1117009263874179096) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8412670172896167501956) (lf 1117004865827897420) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 6510338081) (lf 3211591)) (node (node (lf 87046200935750735069642768) (lf 8412670146501176623132) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14698504387) (lf 7305703361494888349704) (lf 14698504387) (lf 14698504387)) (lf 135805189808295) (lf 3416479))) (node (node (node (lf 13221798021) (lf 918828887084204043) (lf 13221798021) (lf 13221798021)) (node (lf 7449600047) (lf 15033303136) (lf 7449600047) (lf 7449600047)) (node (lf 14698586323) (lf 8560009908611962896406) (lf 14698586323) (lf 14698586323)) (lf 2023635)) (node (node (lf 1695903) (lf 11543085080) (lf 1695903) (lf 1695903)) (node (lf 12819325087) (lf 1026922977138868282) (lf 12819325087) (lf 12819325087)) (node (lf 120410684874907) (lf 999900283486847014) (lf 120410684874907) (lf 120410684874907)) (lf 3162391)) (node (node (lf 8043492070650799079562) (lf 1117019159478976536) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8486466157489704943750) (lf 9150621006130030886998) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1859683) (lf 3391829)) (node (node (lf 11208532131) (lf 109962706092076) (lf 11208532131) (lf 11208532131)) (node (lf 114912724082829) (lf 8191246156226359771144) (lf 114912724082829) (lf 114912724082829)) (lf 66527500738633) (lf 1138712))) (node (node (node (lf 900799099506311300) (lf 1026922976333217803) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11216124826914795126800) (lf 963864884029161516) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6376054855) (lf 7453367393773962166294) (lf 6376054855) (lf 6376054855)) (lf 2023655)) (node (node (lf 11879456909) (lf 954857684640038936) (lf 11879456909) (lf 11879456909)) (node (lf 13624729795) (lf 136347495825472) (lf 13624729795) (lf 13624729795)) (node (lf 15101305051) (lf 7674728336952530599984) (lf 15101305051) (lf 15101305051)) (lf 3277089)) (node (node (lf 14832345229) (lf 7822194192156302082076) (lf 14832345229) (lf 14832345229)) (node (lf 57729259970569) (lf 101166210785318) (lf 57729259970569) (lf 57729259970569)) (lf 107598678076773038304034852) (lf 3408225)) (node (node (lf 1368103) (lf 125356808634426) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898083468) (lf 828747003226963980) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16040878283) (lf 123154631229464)))) (node (node (node (node (lf 1106053) (lf 12482723847) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 136352864600136) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 8191120057635816423436) (lf 16040845519) (lf 16040845519)) (lf 15906676909)) (node (node (lf 95118293049477) (lf 981901273039798283) (lf 95118293049477) (lf 95118293049477)) (node (lf 104465954029718) (lf 9150539918246993887276) (lf 104465954029718) (lf 104465954029718)) (node (lf 6510272585) (lf 8781650062872800903194) (lf 6510272585) (lf 6510272585)) (lf 210014640652350)) (node (node (lf 14295474309) (lf 1008916274136809496) (lf 14295474309) (lf 14295474309)) (node (lf 125907840344261) (lf 963882477960216652) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025195679) (lf 7674737355146901635140) (lf 123710025195679) (lf 123710025195679)) (lf 3350935)) (node (node (lf 14966579351) (lf 1035913683047809052) (lf 14966579351) (lf 14966579351)) (node (lf 1044949476249747592) (lf 8560009900915381501960) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 128108608643239) (lf 3539313))) (node (node (node (lf 4630585349) (lf 15033171979) (lf 4630585349) (lf 4630585349)) (node (lf 1062946280693907596) (lf 123159664394326) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709085524113) (lf 8560181039900245147660) (lf 123709085524113) (lf 123709085524113)) (lf 13577312605488510992432)) (node (node (lf 1187979) (lf 123152819290123) (lf 1187979) (lf 1187979)) (node (lf 104466155389082) (lf 963872580610555962) (lf 104466155389082) (lf 104466155389082)) (node (lf 12691792315561036808216) (lf 8781695102167609573408) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 3326217)) (node (node (lf 2214797321) (lf 1035945568885194776) (lf 2214797321) (lf 2214797321)) (node (lf 98531217785703672605851654) (lf 9150548947436481200212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 123710025212113) (lf 3342663)) (node (node (lf 123705863938193) (lf 8265123215508996046876) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535388921869) (lf 882806691161735176) (lf 44535388921869) (lf 44535388921869)) (lf 9076843046387410583718) (lf 3539325))) (node (node (node (lf 319495) (lf 981879282806915083) (lf 319495) (lf 319495)) (node (lf 16040468655) (lf 136354743648356) (lf 16040468655) (lf 16040468655)) (node (lf 14430134467) (lf 8560027923010472411158) (lf 14430134467) (lf 14430134467)) (lf 958565)) (node (node (lf 1140957193) (lf 13690830872) (lf 1140957193) (lf 1140957193)) (node (lf 1441187619047702560) (lf 963886874261880896) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 990912328639266970) (lf 7674737338654227218470) (lf 990912328639266970) (lf 990912328639266970)) (lf 3326231)) (node (node (lf 1286173) (lf 10469507100) (lf 1286173) (lf 1286173)) (node (lf 40136939708425) (lf 9150593986731289870426) (lf 40136939708425) (lf 40136939708425)) (lf 15369789635) (lf 3277145)) (node (node (lf 15235080355) (lf 119858310889516) (lf 15235080355) (lf 15235080355)) (node (lf 121510062301381) (lf 6051207673089068548108) (lf 121510062301381) (lf 121510062301381)) (lf 128108608659657) (lf 4295163915))) (node (node (node (lf 106507) (lf 117656804573248) (lf 106507) (lf 106507)) (node (lf 97318457409680) (lf 1035922479140831276) (lf 97318457409680) (lf 97318457409680)) (node (lf 122609976631495) (lf 8191246163922941165590) (lf 122609976631495) (lf 122609976631495)) (lf 141303956185273)) (node (node (lf 14026940553) (lf 1026915279751708696) (lf 14026940553) (lf 14026940553)) (node (lf 15235375299) (lf 9150539933640156676168) (lf 15235375299) (lf 15235375299)) (node (lf 15101305045) (lf 8191291214212866113584) (lf 15101305045) (lf 15101305045)) (lf 3309863)) (node (node (lf 4228128799) (lf 8412490002516081475612) (lf 4228128799) (lf 4228128799)) (node (lf 7047028745) (lf 5682227753418909384712) (lf 7047028745) (lf 7047028745)) (lf 130307766132901) (lf 3424613)) (node (node (lf 15503515811) (lf 13690830912) (lf 15503515811) (lf 15503515811)) (node (lf 7449747535) (lf 7453178237092054122508) (lf 7449747535) (lf 7449747535)) (lf 130857723248842) (lf 9060614168)))) (node (node (node (node (lf 1597573) (lf 1138752) (lf 1597573) (lf 1597573)) (node (lf 33538124898317) (lf 125358016593996) (lf 33538124898317) (lf 33538124898317)) (node (lf 62128917192781) (lf 8560081960708442816524) (lf 62128917192781) (lf 62128917192781)) (lf 7584211023)) (node (node (lf 6346382602072256233604) (lf 1008923973335646294) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 135252682260630) (lf 9150548925446248644652) (lf 135252682260630) (lf 135252682260630)) (node (lf 5839069209) (lf 7453250305681208459296) (lf 5839069209) (lf 5839069209)) (lf 17249009888)) (node (node (lf 1237015) (lf 1008918473160097816) (lf 1237015) (lf 1237015)) (node (lf 125908377247941) (lf 9150566957436944203852) (lf 125908377247941) (lf 125908377247941)) (node (lf 1008928926708973726) (lf 8191291226307494019142) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3506497)) (node (node (lf 35736342749213) (lf 7896125283639350624284) (lf 35736342749213) (lf 35736342749213)) (node (lf 12175202411205714526218) (lf 8560027915313891016712) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 135805324288199) (lf 3424633))) (node (node (node (lf 1122437) (lf 15435874315) (lf 1122437) (lf 1122437)) (node (lf 3288719403) (lf 136353804124246) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229322190992) (lf 8191291194421656813580) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 958547)) (node (node (lf 1695889) (lf 10469212184) (lf 1695889) (lf 1695889)) (node (lf 4362575917) (lf 918836586081779770) (lf 4362575917) (lf 4362575917)) (node (lf 12765570287955625000986) (lf 828755801064947750) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3260685)) (node (node (lf 102815008792731) (lf 1026940568519524376) (lf 102815008792731) (lf 102815008792731)) (node (lf 127007083520195) (lf 9150611997831264501844) (lf 127007083520195) (lf 127007083520195)) (lf 123709890896033) (lf 3244363)) (node (node (lf 1008894837821505680) (lf 9150566931048665137180) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 59928820162573) (lf 1044936277747367944) (lf 59928820162573) (lf 59928820162573)) (lf 62129454243941) (lf 3441023))) (node (node (node (lf 1368199) (lf 94565516541959) (lf 1368199) (lf 1368199)) (node (lf 12819226791) (lf 837764092986343468) (lf 12819226791) (lf 12819226791)) (node (lf 8043744303020015894674) (lf 7453250300183650320406) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8121147479)) (node (node (lf 2214731785) (lf 15033171992) (lf 2214731785) (lf 2214731785)) (node (lf 1597507) (lf 1117010363385823296) (lf 1597507) (lf 1597507)) (node (lf 6241869901) (lf 1044936280029069354) (lf 6241869901) (lf 6241869901)) (lf 3326235)) (node (node (lf 10478164998020239958042) (lf 119857237147676) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 7047028807) (lf 1035953266137808996) (lf 7047028807) (lf 7047028807)) (lf 15504007331) (lf 3490139)) (node (node (lf 11611185315) (lf 11543642156) (lf 11611185315) (lf 11611185315)) (node (lf 130306155323533) (lf 7231799293808627335180) (lf 130306155323533) (lf 130306155323533)) (lf 136355080093924) (lf 112155286503435))) (node (node (node (lf 1155211) (lf 125351036977163) (lf 1155211) (lf 1155211)) (node (lf 3959840787) (lf 8412616112101741101100) (lf 3959840787) (lf 3959840787)) (node (lf 122609976533143) (lf 828753601236353050) (lf 122609976533143) (lf 122609976533143)) (lf 136905708339384)) (node (node (lf 1204243) (lf 954865381221548056) (lf 1204243) (lf 1204243)) (node (lf 55530505183301) (lf 8486529204579442917448) (lf 55530505183301) (lf 55530505183301)) (node (lf 14832803997) (lf 909834889216999492) (lf 14832803997) (lf 14832803997)) (lf 3244331)) (node (node (lf 6375596059) (lf 837755296893321244) (lf 6375596059) (lf 6375596059)) (node (lf 110514274869385) (lf 7305541231908302716936) (lf 110514274869385) (lf 110514274869385)) (lf 1062977070778040484) (lf 3408231)) (node (node (lf 90067113590792198824411146) (lf 15033172032) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989319) (lf 8781343810401557757964) (lf 6375989319) (lf 6375989319)) (lf 130857051963562) (lf 837755296490422283))))))
set_option maxRecDepth 524288 in
private def p23966 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ce63d087388eef1e843bb47718f5e1eb23a1c7af0e851c0e3d787028dc71ebc37146c38f4e1b0a39dc7a70f0d1c8e3d3873a8e431c8c39047138e461c4a374c7230dd11d7e3b8875e8ea71dc43a946e78ee21b9a3c1c7950f051d163ca87448ef31e543bc477d8f761df238bc7170f151db638b876c8e9b1c5c3a6472b8e2e1caa3b5c76b0f091da63c487688eaf1e243ab46ef8f121bba393c7a90e4d1a263db86888f6b1ed434447ad8f5a1a223d5c7ab0d111ece3d986888f631ec4344424780ae091a71cc6690cf909ae041826a876302141d840a580fe0292051c07f014507ee02f81fa842b020c10a4d41810635021a4c061069101ce02d8072814301fc050409f80fe027a097c05d025d01be02d806e9a5b0204696414f8102053a0a6c0810299054e0408152869701841a5434d80c20d321a3c061068d35de1778d769c6f04dc0d74e358ac200c2382c7950e0938ce33486789c6318641f24d6b8a7635aa1a7c061069d38be29085231c5b115426b4e2b8c2608da38ac76b0e291b663d386d89c5301dc06d82210072022a713c18901a538960e781ec9c470d0c24446c98b8e366205ac6c9016901ae01e805b00d535960208d649b2301046c84e218812034a378c6f1011d387e12b82789c3b18c42124e1b8e5a1ab270cc05300fa1a9470447978f2e1c8c39082dc9b8b19546984247848e371239ec7a90e79385e041825101a5375e05a8dd7024938561b484229c271ef434a4e1188121492707c0bf04f13836019808e9c130fc402982e51c11382e0298e0986ba0cda363c0b50d8e1ac403346cd8d9a02d2703c05302620492702c0bb1c07033413a4d578a62355a6efc6b10e951b0e36180b49b9b037c034c05300d11bde29884288dab014c36a876b0dee07c400880051b991b5602986b50daa377a3ccc0bb019a09e2380c76b0e011ca63cc87288e6f1c5c39b46f18de202d2362c6c50169355e05a84291aae1b0a700c05301ae022c0328dff8d621af26fec1911bf7095416841ff80f607fa6f7c6551bdd37e615c82c705a937de3de870d8f5e1c326dec05b007e36f26fac74d0e2e1b0238dc79f0e351a8e351874c9be719d4344879d0f5e1eb26f8c0bb018e37726f7c65b0ce937b63de875b8f5e1d6a3cfc7a10f3d1b2e36580b48e9f1ebc3a74deb8cc6141c34c4dd18b8234fa6e7c0ed1ba1370605d80c11b811bf610080b51b9e1bf237dc7a70df51bce3cc86f29bd31bb4358c7990d6101ae075806a9bcf015405a8dd702511c2e3dd870a8d771ea435d4d438d321ee63448d430f71374e69787728e6b1ea437e46f18d861e9c35c46a58e6e1a8e05a86a50d991a8637886f70d421a8c35687351ba5379636380b49ba7374c0334de3816a0cdc36387318f321cc26f0c16d0371377e03180030245377601f806a9bb710140694dd99bae02d26eacdd501691b463cc86d09baf1b443cc86c69bab1b246c281228e131a8c3844dd3800e0cda6e8c07f02da3702367c7a70d9d370e03180b51b861ab236ec7890db91b6e3d486da8e5b1e9c3964dcf8f521b1237ac6eb035d054604081508da71b4c3c486f49b9b048c0318dcb8d9e1e9c3564dc981de09d26e3c6f7016a1a8c3654155810205526e2c1cb03e1055608481549b871e9c3614dc1808a027a038c05b00e136fe02f825f039e07ea3c9c6370d531aa43c9406d808601b26dec0f300d536ee04081549a63196c6984db9819e0b426dbc3151b6b13f42354db383ae194a6d8c5d90cf136be04983ee8d571e6c35587b90edf196c34c46a78f3e1a9c38d82d48a6b1a2429a876f0f5936b633582a10cf936ae6bc80309b53074402381ec8edf1ebc3b74da789e61a423a8c7a10ea11d663ac87bb0dc1369602581ec9b471d7c3b887109b431eec3ac4d9f8a02024c0db817084d7096c10a41ab84d606ac16e4d9d8d3a19e26cdc61109e60ea41f24d998d2a18d4221c7b90f761e3221cc439017e110a6cbc57d0d1e11aa6cac01b005a0c9a6c9c1d10569364602d80f500d5122e177848a965b36446c985bf0b962cb26c9cb2f0b822caa6c8cb29164e171459246818d3a1a026c7cd8917aa0d7c5e64d8d817602fc2904d8b817e033c0dd4d8986e20d645e84d8780c20d2433683469b0b1e243694d83869236062ca859f0ca535fe06280cb006135f630186570ade35ee34487770f421ec26bcc1d30ca535de030840d068d35d6334851a9ae7105c0694d71820e117a6b7c4f907d535b63268651090d35ae2048d69831a14726b3c6670cfd35960798d6380b601aa3b1c7a70ec53586081811c838713e41f741bd838602ec0de4d5f8c321a426aec409088106fe13c80cd037d356e02d838b00dd356607c82789aaf1e9c3a34d5584ae18aa245c085081a0ec2242c48b0c9e12126a9c5410a7e1a426a8c5390a6e1a4228fc08505d2354228dc51f019e146a036c05b01ee0e240364d51879210141d84d4f8d120b543d687af0e3135360f581e30061352e30c8d498a021a426a3c4bd1a8b1a243ac8d438f761eaa6a0c1d5042934fe32a86750ad234f63ce87758f5e1dd269dc2251a731a2438287950f6534de30c84f90d2134d6218843701a534ce32a865b0b6e16ec2de861b1a6319d434b879b1a5f1eec3dc4d2d821a053a695c45108a600c2694c60704d218ea153c2b9054d349e13486070449) (q (ReplayFast.packedGroup 6 0x13342454f998bde194a7cbc79d0eea159a3acc75902c13e562268f938ce2194a71ec3951c7a0e627c8c03f00e1152627d85489f1f062c78d43c785860f1a7c6c171008a028a7c5c3a907d93dee2a98f7a878f183404487b30e8a0f1a7c4c67109053e1e346868b07460faa25ec4db0a0a12f27c2c619013a08da7c1c30d063a00c27c0c049014939b604280831cd93dfe3bb87909efb337c613821b19d13dee2eb857c98e3107431a4be3810a020427a84d497bf31c45f183b517bd31c61db83b918e13de606280b708813dde219854c9eeb34bc34b4f738ace3dc632484629edf14041f54e6f818a030c04280830d1639ba7b6c61b0d2d3dae04280831cbd3d6e03f80830c2e3d6a7b4c07f010638aa711c66d1c453d9e06280c1010a0204716852309a93d96042808109e2113c26b45938b26194a7b1c7b30d5218d23c9c7930f653d863d987790acd3d7e11b8f5d818602dc13c4f5b83ce08e27acc0c5018602140418e6f9cde17ea3dcc7b90d2d18e63d986a90c713d5e2e588429c5b02140408e2c9eab00cc0328dff0f153d4e12c81d503f53d461298f4a9e9f28b450c82ff14113d360ec86529e97073c0fd4f4985d6113419685d7064d3a461738e909e8f01f41fd86c29e8b092c0c28de49e870644156814c9e83198434b4f3f8316034a79ec4f907a61a4279dc0f9031a034a79cc41506993cde203843c9e6b074410a4f33805a3c5c695811c960b173c2e58b049e63180c7894f2f8b8a17242e08b009a7b172c2b78d3d0ce93cb619e80309e4301747904edf88aa3b7a795c04f1ccd3ca615f82691a9d3c9e31b8f258d521e8a75bceb7066937b66f684be9e4717fc30883b09e4301842424f1f89760e7278ecddf08493c6e041825b01a5375e30885f883ff01546eb41cb8436072c0ff4f19809e00c20e4c1c9043a07fa78bc55d1e2b19bc3294dd9847e072410c8200865f034405f81fb003a01ba13dc40d065d049e0ba8dd9024d09ce13d80bd04e5260e4c182c115693c4e2a885689e23163c3be87729e1f13dc2354f0d88aa134a785c10502993bce3048ef29e1311ac783c6510af93c162278db69e07113c2354ef185723bc2780c0f1087d0cbe1778348864b0c9400f832e9dff1ecc354863a9dfb03c40514efb8d3a1a4277cc3a91d5d3bde0a382b49deb13a4779c3030789131628484c49de30b1c1554eed89e6196c2aa83a909a23bb42fb4eef8ce20a6a776c61b0a061a52775c31f0b053ba610582b49dcf15542fb4ee5858a0ac2771c4f307521342770c4f51dbf051c2694d978636365a76ec5590061130628284c09db7096c1684ed98e4e1d221e1c41f0c0a0f0a76bc2fb0acd3b562ac855700613b1e2738ec69da7113c2684ec389ba3b0a768c71b05ad06d60db81b501a53b3e13482269d9b082c2fc4ecb8ebe130a764c20b055d3b1e03c807705823b160d481609d8711242614ec189e6135a75fc6bb0e5d3af619b8e1b00cd38860c680fb1c411c562ad85f68597090c16986cb0e2a0b2a75dc0db077200ec0474eb9806e0d5c19b8eb79c360192676c36106da33b275acc3d0b1630ca759c18f02120532758c61907d9152e05f855b1c8915162a5868d0a89356e0218d5a9d5f1154277851309a13966173847f1cb13ab606e803b0776023a72fc60f1cbd3aae0a68151021a1342754c189038138d62b18e349d4f168c2d486529d4b12e42924ea389fe1a42750c25504ed3a7e17982f10ca53a766a981bc9d37363c1934e99880e0d2274bc44d08d53a5607e82789d27104c1a74e9186fa0d22747c3f50d853a3607782789d1700cc0314e898a760702743c03306d20eec742c0651bfe0232741c6110bf93a063088d489cff15542be4e7d89b61ec2713c05d1c4d39ee022809e9cf303340dc4e7784aa356273ac4fd0d2139ce15a82d09ce3095413c4d73833235ca737c62b1cdb156c2fe4e6b889a36da734c53308451c5e17083348df31c5c37c4e679b1e0caa732c4e90d11398e20b8e449cc309042c4862f0c4935ce1318d729cbf15542fe4e5d8ab616da72dcde9035d396620983469caf0eec0464e55871601c2729c407068d394629981ae9c9f166c1a74e4d880e10ea1eec0bd01760b420b7c0f102de0f740504e4b85ce0c9a724c02f0651391e6bc81ec8deb1b0c37a4e4584c618aa721c2e7069d390635880669c7f105417383489b0703841b98d829c7b101c1a74e3b8c2608d270cc18b0371385630187709c1b098c1684e0b8e8e108a703c6110d21380630a8d489bbb1a2439082d69b1f0bb417586529b1305fc3614d838c620fdc2124d27807e358a37fc7bb025d091e37f86f3048d1eee33882988de301dc37847b780c2360a3d7c3f91c311a8602c86a08f5b038c70a46f787ea1bda3d4c0771c011e9e2de8d8e837f03e40df47a182ea381a3cac3f31c151e2e03b8e0c8f130dcc6c4406780a6019a031c05300c5019602980648ad7195c2b5456d8cae15b20f8c05703e1023e03b808e840301ec100413d80f204f219bc059066d022e03b808a873f01f41cf433580b20cd219cc059067107ce02b81f282530154094412580aa0492093c055024d048e02a8122873b01f41ce408d80ee0232231c65908c519d632a8674840701ec1014787857e349a2b7c6570add159e32b85668ad3195c2b4478580ba37723c0c7a10f01) (ReplayFast.packedGroup 6 0x9646a040058b16001266ac14709a931de20b8c7584ba034a113cd39044d31ce2278f0e98db180c2b34c658aaa183c2bf46a19e4617e2002c0050d41318620b81990a41260e4c182b9057a263262dc2b9057a263a62ac4dd09d613a44d04bc78b9a2f1a626c6710cde0d2a5b0c5cd0b8e17445b04bd38cde154c2d84bd1942e171450947a797a21e9a3c4cbd10f122f525e8c3611fbd2f3e338847f05392f2e5088bc78ba2295a5d2c3030602281a583c5bf0b9a172c5834aff96063cbc57f4b9d821a3e8a5cac03f1ac12e4e0e881ec9717113c2694b8983263c2a5c3c55f00612dfe1738e5296cf0b8c1da839c914b166c7d6489f821a133c6dd4887831203b46f04885881e3f2a440c6110ac20e9c2fb4877841608d2429c5511e62187478847d98092027a397c365077600ec06e83f305c21f647d7872f0e621c9c3a58305094e108a3ecc365077600ec06e849509360c1476c84228fa3125424d84a116791a9603c805908de05fc3528fae8f8f01cc03880bf003e0d1a378c6090acd1b5632e85511f2e19d2351c6091a7d1776266814e8b1b117c32945378c9e0a7a234c269057e0b72213c19f04d9106e030805f0cda16da031c1311cb6018a1edc221011d0f5e2a9857c83e31a8c21341c7838e07c2090c61d0b1901460288bb906da33f2028c36106aa2eda010c0511f9a13ec27b8021002e0472028c12100a211a41eb85370836140c790835108de1f6479083da8a6f018402d87a70a063c8402e8bcd170e2f442968471113e0f6e2a18677115212d43f343d78a063c84030805d06c20dcc36a8c7480a317741b081211f76177429b85031e420d4406580b900c2017c02e805118b60db41bb847119aa0f6c66d405182423eec2ee85371f6a0d4406580b900c2017402886f118c20db4070824118da0f5c1408d53087a315462683c9006a04dc0bc8c7300c63d1c35643db887a0f6c45246f18242140c79086d48a6f177403081210a063c8429b45dd8bba04821afc35f06d62f0a2eec5031e42018402e805b0bba2e1c36ac471105d17762818f2108de20ba1edc41907ae0a041ed823b10a61a442de8677115221dc6948f251bdd14de02e836118ca11c47e1446980c22f1c1b083731a09106e030805b06c21e9c1ac8bd4824f0db41bb8d1a824304841b0812100c2017409383731f8a31d21ebc0cb01723f92093c1211f9a0f5c29b812706a202e40658e0708790f8e420826910350f5e0938351019602e4030836d06e6346468f83d71fcd049e0648061024e0d841f1853919e90f8e0308fbb06e633ca093c36100c2017c0938cd90a722212093c241024e03841bb813507c6060436a43e38d3a1aac422412780c2017463b83730a7231d2090cfcd06a2018402e805b1716221c3d38bc7024e22145e68b8717a20d945e18281173a071c090869d0a7a3eec5c98baf01ce0f8c16987c7083622021f1c05b00c23eec5d78b67108221143188d308243016c0308281173a11a402e8b87179a03240288023002e15345e786910aea356419485dd175e0ecc79e83e30c3203a41208bcb16fe0fc401c82210de21f4409088528f8f09040ba805105a607c43e38dc6824f018402d87a717160d4402f805d06b20d545d28b8917aa2f142398bd30d3a14f47dd8b95176204cc42280e500a2196c6f7879b1a5e1a5434c840105a61f1c09346ab8d5637ba5e9c4690046005c34885750c220ca25e7c023002e3f5a234c023002e11a427c8326978f018402d8bb906b22eea443c351019602e4443843c97672f441aa8bc8910f3f345c586111aa117762dc88870bb92e2e1a880cb019202e4030805b177a2f3c7908b8b06b20d545e98bc705020f5c7f4868b1d2a21dc21e88a517660f6c134823b10a50f5e011801707ae11a41934fe980b601845e78355178e0d645e98351019602e47f3c6911fcb0f6421e4fe3828e0ac27ebc32b064e18547eb4fe18ce20a7a66bc2811f912216030805f110a335a7efc37306ee34827e6cfcd10693f7639987311b0a379400581249f6b0d447da4fcd8a4e3f327edc5530afd3f66328864d09113f5e01080171a9204727e4c5e70bca154c2c145b98cda3f222dac5b90c9a16d27eac0331b853f4e1b08d089fa3196c34a4fcf875217da093c24b024d3f363f584af09621fe27e5c4cd0a413f0630c809d07dd3ee6163876e9d7b0b941ce401589e21a42002c015000a3af2183c3070e4e1aba75fcebf01193ae630b8690974719ac1508fb8970b0b8475c48878cd23f22442c06100be016c1ac837317451fae5c28fc08fb31f643f5889f096222123f5c49b093e221a3ecc7eb0fb2125c3f34fc980c201747e3c44d09113f067e087cd093620d27e2c1350f9933d674a8cf49717018402e805b171611cc5e74fc180ba01847e04fc3826a1f9a7e0c485105d2e1606580c700c2017429185210cd2115424446d382662e12094c1f30da604a27dfc131194d3ef616a87c58e421f127ddc0c9017209e27dcc05f00ba0a727dbc5530b6d3ed606580b908813ece359873306ba0cd400380648d431a840f94fb18ca2076a7d7c2e106aa0cd2720c4231c821d2a7d6c41506913eae06780bf03813ea6313855b0b610f561ea8fa785d20ec27d2c24501b637927d1c4cb1b751b2e02a81830d953e8622b8f9f85ee194a7cec0b9016e0ba402680309f37))) (q (ReplayFast.packedGroup 6 0x42ce1628dc4a163063c09750af85120ac2856c04f0af93a861ee8ea09a6300ec69850ab832236ea854c2e90061429e17a83b0a14b0a7414c8195025d2cf62aa8b3ca1473e4c82ad0a120a941fe05d907ea0b7097c0fd502d88260d22815c2b9058e0b5a37fc6ff052d32be0878d4c95f332bc57c4bb9853a042e085865286b70d6c1ba8bb89c3f15fc2ab85591bef043c0184b3d9c3e17e221dc40908752bd6010882084c309840fd4917922e244c2598af4922f12b42528916922340b4815905b16791a6616382b90d3237dc1554907920e2442850c6710f4d427e2818ad6a13b02747b742a7858e0a9a498c931127a1424499509b809a3a6a84cc4fb1df5425e0838652a12b0634291509383160b42848c5011d612f465e88a149c3f184c0f38e1ea11f0b1c776508988ba134a70fc239046a024470f4f0b89d2353a56cc20b1dee2b642aa8613041617f404285f9013a14047888f85074e08e412b81e104f202e407c8031028605c256cc5550c26082c2fc85fd08220ec417481e70b052b5e7858fd09223244456c490795ae124c56b84ad120d008e00b802300b601841968390a10f104c1cb4ad795ae12844824a7da112421c255849515f525465a18951092a2d42488cadf092a2442477c69d1b5923ae47784a9095a23aa477ca7d096a23ba493c4a9096a249a846d08d092612b4478508d951e1284477508b879a1a42844cb37125e127c57b50879232124449d4a9f952e2a7c24a88fa9fe70e5c7f98d62a10b051c26b508385ce0d2a5b2c5c316c928d62e785cb1429111e2238a349bdb19bc2d94af186062bc2679c51319e51f163e286969b63199c34e8db08d2b198c284844b1bda1a52840c69d1eed41fe05f852495e30c04578507d886a10bc069492b894a12cc4954b878cda194c2aec55d170d41ee5ab8030a0f3142425f5077805e07b2772c449097f1e743cd875b1a5e3b9425f507589c628a2839c04f1c8d41c63818718a0df115c78b4df59bea108a353c5cb04d21a9a836c7230d7141ae256849312653dd67ba878c8ed302d43b48510a0d30a842ec8d66a0cf198c22585091bda1a623bbc77719e941960ee8282a06b0afc81a49318a0a141c49847978f2e18ea831c2691a52418682c82d4a0bf0cec17c505d881e14723bdc77b0add416e2588af6a0b31aa438e4fa589ba11247d28582a0af033c21d504d858a4134112505588ae3532829c0fb03824146067843ea09f0b14826c1fd055d0cf622b833d05f118e613482bf0c71412e13489fca09319a4823c2a10cfd411622b86528f2709a43c950438a0e3e8a820c285055d40fe1348636a07b276413489fe9c271dc4709503b88aa407281cc343072d40de2a985809feb0d0c7fa5035835a0b72819c01d005e0c9a818c5531e2940b6816902aa05f129425484ad122d3b7e280861501323b7a816c4a709562bf2815c94b1232128c4975029881e148a68ac8fb09362a7a159c08101060aca657c4b3093212bc48a4af9995e128425a8af8995f245c24e8932995b32b468a8533195d32b6297852d1959409e0e08170a04b175433f4fbd9f7a1a5a811c5091fa140867938deea03f18742e28634a03b16dc2d98415068d3f0e30a8fc2a0370ccc0905019889a3e5a5abc66f0abe194a4e2d01916ae13844e2501989b6139c4df50158ca2193c80a501789b6257a4c9c99109b6264a80ac1f70b75404e278844f08d60ba4808c04d0651403e1038238a01b19b4329500b859a0aba591cb23135613944e24b2389da139c5914b219642139427389a4a01313b44b04b21964213b44e04ee58ede04e4772500789be2672353c6a70ce9401630587709b5f14046d75003833a1512800c4e90f651df63be879a9ba3154432e8dd09dbb16142bf83211db93ffe337829c9ffb133c3294ff98cba3fe2052c04701493e7e17a8f9e9ff703f41384ec58352377216cc6e90e4206a416082b5055e04e41628ec505b2021c13282369ff3170433a4ff78c121b527fac66d0b613fce1c78043072d3fc616782ae9fdf0abc0c8814e9af735ec2b44fed8352068c4a24feb8cda16ea7f4c6630a12350a485c90b13293f9e7e485849fcb096c7efc19105a13f5e0158dba9f9b115c0184fcb81f605c23bdc7530ef535166a28ec29f8b17147d18f0b9e161efa7e1c3171ef53f060c78109029d3ed607d84409f67172c31b4fa585f6118a1ebc5d507ad3e8e330861d0d293e5e33484829f17112425e47a788b2194a3c4c7a70f113d1606681c09e8316ec2d985d9068d3cf66978eec9e6317642d94f2f862e160a791c31907dd3c4619081e90b053c2e3cf8dee9ddb18747a04ee7830e034a76fc32107dd3b663b8879d1bdd3a1e30186889cb7094413c490b834a242a72bc499124d018e06f80629c83038c72043c789da0f1a71bc6111dd9214e2df88528d4b0ffc35246d58b821b52090c661024137860718fb29b8f01dc7d24d5980ae3d1243bc0df1c6d1ebe07187ae87b7184c43b403980720f6a093c361024d35062798f8a960b17045824d3181ba395a262c44b0989130626d84c09a3f037474346f781ce1bda3d4c0330f51335627a8cd496cf0fc45b348858326221268dc1930bb934662808fc099fb06240974cf58b7e3cc2679c4f51dbd1e2e06b878a99b7183c7734b9d83262e7266cc69d1c7105be022816e84b3) (q (ReplayFast.packedGroup 6 0x184c11d4f4782f23d1a6e5c2d3036504966e58124a317156c32945af8b4e16bc32945ab8b4a16aa2ffc40d0bfd355e0bc8d56a02b40545ab518981be461e09b806487d30fa419a471786a61c5a6e5cdcb00d1389e23a83388d8f038c36341f3882a0d3a094c0f91c4d00461f882e3073d002e0c08055001637946f386f3002207ca005c00b001a04a26abc3f51aad46161c285a1065e0d228c1c17704861b0a8c0c07b0492379278ccd8f1e3145fe0cb812ea2fb02f405f862aa2f70d648bcc03522ef038c033517581d218cc214502f82123d0a37cc6f903e5166629684288b2716642c9491786fa2292488c911122e40bc8b9c4b5095e24a28b8c28322df012c08e4c5391ee312e306892091db18244764bdb858e27a25c8cb91026a312a5ebcbd7043a08645ed4bd797ae086c629516d825a45ae3388486a2d314041f2516787e614cc1ac8428a2cb007c1a44f55809e0cb26efc0d71ea910961da842483ff038c1b984291bbe0192009c1ff07d2004c19a51618c1a1dc28afd16122bd458e27184e712b945868b081ad034a255a8b0c9ff034625828afc8df11a606a445f515d83f60a7a8adc0f700e508a63068228a2b337e44f244c781ea01ca1e8c3d1098e4422587c4eb09da2c3a806c44d2019455e1bd857ca2ab0d1c2d8483b9ed620ea7abc7b50dce057a783c31b1e0e3c3a5bec31b1d2d20ee41d8f5716f93ca630986909cdf0a846b34ba789de1a425cdc6071e512df65be8848973319ac06180b700fe020c1508279173219ea5bec66b0b7a0a84737867a96f7030c0608ba696f32dec5cd8b7904322df25cdc21b043a2e6a5d3d0bf05a106be0ac81ae97331a2c11b4b7b96f62e641108ba69dbb185476e50ff8c2a15f2760c02d08b63b0487f84d09327264c27384e115c1454e018814b0561454618783a51d610e861d0851509a1453e2aa802d04163b3472f82b50822052c1d8514d84160f6c8a5c23901de0282879c5cd21e51f1616387c520554526141804b2271451e16184e70ee13ece3018fb2a28b10447224d3d8c0634f23aac72d0ea9386e70d90e2a2871cb43924ebf81ba438c1db8ebe9b0b038c6c24b3b967612cc4965141894a12b44a3513f8cde0a7a89ec6132277156c2fc51398416084c0f6513787361c5289ad097006144ce7608b8909a1392600e8e48a2630afc16a512f8c2e079c7ed512d8c2e15fa895c0f3037544a627e831f08d5449e8508030a1a3105c8684cd58752335285ec1932179449622a90a69fa314147e840a389de13ec0a7403d807a028a891c4f71ffb01342354b4f9ffa0ad25a0c6150b09253e5a7894f092a2d02890c64f0531321e03d8079190d00162008004860f00dc17183b9060e447e06b8066a23b101c1a6511b85fe1bc288cc54301f6151a88bc65909d61dc272ece5d0c5544568898a5714ba16fc52d4f259e4a18ea889d11314aa171452951138b82172c52c46d3826e1b4a5c1c13702662e0a888c0330115443e0808124841f18a410785f89e9b3d3410a510d881e13347d3510b83220ab47555109881e3e9a031c17500c5441e37781b2a20b03f421e4b7f86f62dfa19bc2e507f20cda881c03300c929fe303860314fd4406016801b0c22183c19450ff8326053287ec07b00f22faa87dc72b0d81270e3099098919b270c46681ad132d39460738e50a163042485850f9881a0bbc1a7425784ae383c6aa4e6986b239a27dfc60f1f7d43de1d48ec0884b0fc42124e338d3a38ca87ac6690cfd2a7e20783b08ecb423454f46db8a2204f436d8764a1e7107417f86351efe1bc2878c4fd07dd07be16281ef053143be1d784d0a1db3bb46e98cf4a1d70af43b84f01809e42a21e7c3cf1e01388602e82b1021200c2241ce21080e120a6edc187010203ec6ed50e9830e053270ec0e91c39439e0b4814e8d8f014c3634815810601fc11988149f5f0ffc7d750e587e611cc7d750e387f20b9419a4e8586da0ee474250e18a5e05e443b50df8212346a7dfc5550bf12e2e2788b8a98cf13943b84bbd98ce3efc5de50dd873617da86dcff70fe13c967928674a18b193414e4ecd8c263b32848c31b1ef5214e33088529bc30fcc6f05089813a4242840c4f92101421627a90849e2318647884eeb8c2a3baa01cc0db007135063088d409a2b13bc68a4fdd89ea4222799c61721893c0e2788f0299fb040c67e4eb7805e3cca6eac0551ba90b2e0bb82ca87d301547ee43e787d21a3c1f34d8586d200dc03247a1826237841ae8d850f42004c0018eb6a00b195c80250d98cae1dc286bc4df0f6136560268d95023943560268326a1a707742b74ed19da219d2868c2571e75409e040807f204d3ef61638fbca19f01fc04283eca05b04ac244902d090d4336095829ca1970fec25d8ebc91130a2432940a381d6028a3f7c557062615f23edc7ef095e12cc3ed47ef8fde12d444445ab8b56194a864c19905a116de33785b6a18f3b6c0c5819102e143162ac81e10afd3d1605e8f44a18700c40a182b0a08b19c482244bf8a0a12fa860c171021e430268ac5131e192aae68a8aaa8f4f19b43d350c1810200c285fc08101060ad27ebcfd70429409e05b80c1204d42a604290a8a17b066415842a9858e0aa285dc0b7018609c281dc64f207542260a29088a17311547c950b784a2095c2fc50b5808601c282bc0bb20ad) (ReplayFast.packedGroup 6 0x183455751938c161824546511b88322bca2e1c5c30aa2446a894c3a923253bae89486511dd54766104856303b5475e63283170bc947562f2919ea1d7195c30190ea855707f41554da39b4613028e9c603231d474618b919ea39f00c42b18f948e370b1c38d51cd8aa6365a567c41107611c6e16b871b1bdd2afe55f8609159d472e3148714a2af0e048ab44898916429c24443fb80f212ec1fd87689d17035c74551b5889a3c3a762d1190372151a748c5951d2132962738ec48c8f0b1c3d58d430e16191c154423384f208ca650c1a9205518b63168ca10c5e32d2316c6330c5a3292874ca1f0c06288a490c9210c06248a124c24b049232fa5c4cb8921d2151206cc17301b140fe303903ea2cf03ec8da4b618b8e2d820e5c2410395389e1ff8e268027039c0094ec181ce459a1d2c3a51d8101a607080689d1306347444e1d87ee387281dc65120753af61fc8ebca3930ed4008517986ea45e238bc3f30e2d471e30c8da69b5308bc6d443a189de0e82107c55f041d440e06b9102a23f00cc88f43cf880a0f3a7d7c46f1f5d3b4e2788ed2a0d705b4835514182c645028cfc60f1cfd43f603b90fca24711348914155831e055275bc0291d6d3e863388fa0a0c70afc83146398c0e18e27a0c6671e810b2e07282caa077116c81d42a985720aa253ec91514f93dde27c8f76878713941e14c758bee17f420a8c749b570dec7264929899a24a20d7c04b1b55036606c81aea21f05ec8874dd583f608f46ea511184364442855c05d01060744081804b006206548cf812e9a2f0ab408290aa979b064478d4bc397860d841ac835517892f0e5e1836d06ca2f325e1cd1706e62f0a8e2c69d0a85470e27c861508660c5c1f2438d871a0e2c68c51c189fe3a5a721c3991c860e5a56bc61b15ad33ee3028cfaa37f07dc0ed4f279e4e19d28dec5531dd546ee30e8dc4a373068c8154ed98caa3b628dbc2c30c0e1ec28dac40b1611463e16087b0a2d7113c8a3c04b1c8d44ce88c843d0a853f5603b805301ae3f5287dc66d091134e6161808909da34e41154f758cd244943294f6d8c1a451a7a7c3a92266117408e804d008a35025ebc5fd0bee2e4612e862a95e73dd431a49278c3a2e4248ac913093a249a489c913094212b457949139226124c48a46fd80f61bf2043c08717ae2f626d9c21303b5097e14d829d04be36ca79fcc9b18b204c45d04f3d85420a0a3b9cf3d0ee53cb6307845108a63534233918e9ae7183c8c74c6f80760c1487d808c98c3153c3218f6d0bf1152e131819918c205c420b82d1028e1494338854b00ba017c030829d05423974162861b0b7a3714422454b9cc631bc20b819904c631840b882d1028e1494338854b0ca63184131819902e20204168814702860ab420b852520de19c423c8d73022a00c26b9c1f71f620a0414e47a187e61e82630c4f509f63182637c19904c6105c6b98f1b010239ca023c55521ce18548c78d41008e08bc79f497fa2d63e240958f2c92d325fc4b582b912d125fe15f82bb12fd317616182c114e531465ef8c6e974b2e947a78a1e810f021c5eb8c51044231728d9ce9f068d46c600e802b023939e605e8e78a35f00ac01790331dba0caa7a7cf4f174a0bf450851ad809a399a5d2cba51e9d46ae0248e668eab0ffc297846f066a1d5425b51a9880a0ec278fc3fb1e3d469e02281709f9b041c7e6507b9e2e41ea8d2ced503ce365a8d1c105029d45060828187029d41ae0769061808a028282ec45d08b635321eac5fd047210441ea4b6596ca16fc2e38a1096cb284c2e68a5296c3170c52a4aff95fe2d845b285cf0b922d7a5b2cb6116ca2d8a7e7c6111f9d2d962b28b6116c9339e017821504ba2202672c56321cd2ea65d48ce706d2339272bc02b003607b2038c04100e1348e309820b047133ee20f86348de30c0c3784c1f8d1a0fba60cc2831dde07940958030980f10cc68c4b3b99f6337c1528c8e966f418431b4b3184d244c23e8c7d1166e12b42598b30843b450459d4219843a307c603821918312cde3e88b37169533e621981c2966f1f442538b3699ef33e4691862f19ed2d6658e860916b133e6316863119f124be30e8694924b24944a5892f091e24ea494c19320b92496492906b125124962528e569237246c48f84a51249098613085f8a34303340fd519f8ac241127bfc61908792e4630185bf0aa218d47bf85668e0f017c8c8426f8d721ab4383878b223e107413746d38da62e428cec44d2251365e30b85828c9b19343278d969f7f186c7df5079889641e2814cee1210a42f4814519b857e40128a8c613041617f2873c3a91d05427685f91510c32046c018900f83be403a79fc09f01e2366a747c68d0d160f941f680f1013d337630c909c9977193414c42b7852e0a6415b8671216106161fa81850d852c261318f3e960f041487343e981ca0fa210ecb0719ba087465e4b078442086c65d4b0581ce3a3a57fcaff160a2c1c58451998c5610442fe519780fe026486151958746464e3088714a323073c78c517785ce0d1a8b2c03706d245da2ccc3730b3136ce6d981fa865f010c6b1406f80de0cbc8b243e9848a3792009c3f302ea04cc1ac847307d2003c00943e982660d641f44e55808639521f4c17508e60fa22ccc0670d6e1d342cc518f8aaa160a6e5c1771b95245e1738916a31b)))) (q (q (ReplayFast.packedGroup 6 0x3122011cb79026a021a010c4b90761005e0118021002e20f402d88450bb2208202dc021002e008c05085bd00b6017c417806100ba3c847ec85030835017e02f805d11463c8428186ab058a3f82050c83d0bae208202dc05b004616f405090b315ad028600b84a10fe9016e339861b0046018402f85df0cde345a011c0230192018402f85b5019619bc72e4023907a005e3f08839002e008c02d80c90b0e032c31580c7017219ac4208d9d0c3a16fc0e08cb680b7032405c8279002e206c030805d00b61f3457a884117060e5c330861d0b7e180c169911a80471f2442240178f92211457a85bd0fc216e406380b90cee20e42a880231022005c6a581b921021faa011c8410c06032405c82790f9a206c030805d00b60afc1f187dd17061e5c38c84190eea0e4417d8c6c802f2bd43f085b90cee032405c82790b72005c309802301420a0411d40238c26032c05c89c3087e3a8c01147e18f9200843f088210bb621123f0c7c9108a2bd4030805b072a0c6c18b83970172032c21f8e330f9a20ac24a882e8f93008441087cd1f76197442085c50cea1e9439087dd0f9220440f38d73063612b441547c98f9220e23eec81b00ba016c1348b8308d11f26420802110423fe43ce87750aa2170463682fb0aca19cc2c3806100b6177c1ca477b813a186411d45b995ea2e8c40d806100b61dec44a87f90fc2195441a85b90fce197c3f88391072a3c0c21985bd0fee1fa43ee86750c0a137c3cf918f02321f223f8cba30ef61fe457a88950fc20bec18d83150fe21f747fb87f500be01747ff45b989ee39ac8da85b916fa1f7417d90db0fe920d63bd88950fc2018402e8835089a3f647c9483597461dec3fc889d106922563bd8ba30ff21dec02f805d112a0b1414b4895912a124c3f3489580c201747908fd90a06106c35588950fe9227624c87e6912b17143fb477b80ba016c3698d2115ea2e8c06380b900c2016c0e081b909f6058c44a889d1aca22a468a8f21050622d4744853d03ba13742248391072e1a4417d857b0b7a1804231877b117935965d18d21112a125444e4895818e02e40dc81c109f6348457a806100b622547908e890a7a0e441cb86910aea184401148959a4212b425088949a43031c05c8d21023206e2690c05d00b61b4a68bc55b0b7532c689c82ae992b13dc2a14c919f9e19447714ad780be017489f441b80c2017c20d8feb0b7a2b5a643c5510b7e159a63ec8c718f3084c15a4c71889e34b2635c31721fd318e2ed831b0cf21a2c3468f0898a318146384c41a12e119c0d74bcb8ab2073c2bf4bc781023b9a51acbc7146a2f2c52a4bc794ba2f1c50b432786560c9c30a8fda97ef010403844c9a33e44e208fc4cd023d0e3603b807d17ed048e264840f214d047e1578dba80df14c47a340418082358c05e8f4b0cde03dc05b8dbd071a047c0e7805b024601bc2ec8597186e246c3298d2b0b3a1cde83f8544824701046b180f702461cdc1c7433988020ce261bcfd917b9300e32b8659167d2f7e339859c97bb4114893499d989e31ac1698c62924b01642008de287970f2c845491b8ca6231e22e845b00611f462528a30871b0e340208d63017a3d2c05b81cf00b6040c601906f00610e360208d63017a3d2c834838c8f0b0bd478b459d8fa224921c6c2810719152624284550a410e360208d63017a3d2c33780f7017e02ec05b806b1b22359409181cf00b616743c285d70b2e389414d81050ca600c46958fcd1d6e116c17a838d1a2e08dc3458bdd0a4a152446347858082358c05e8f4b016e016c3c281050ab91e160208d63017a3d2c33780f7016e048c0e79135067e0e3a2cec0411ac602f47a580f702461e142ce85ad071d1e1639b80411ac602f47a580f700d63594091805b230a38943c2906f1e2e3adc22882f51a3205c427d8bdd118f231c5ef8c51077631e2463c7d112351e160208d63017a3d2c33780b7039e156c89a47378082358c05e8f4b0cde02dc0e785a7067e44d2376c61919f1048e1c581230082358c05e8f4b0cde20ec02d91910ab6425a36bc99d1356124c4cf46d194ba27841348a048b570fdc318842882470dfc03685ab0f0a047c63e8133024634842398105192a041c0208d6300d602f46208f4b02b243ec08788c6824731f408280ff0b561e140ba837f06a2048c36886ed0dae324429980d900d630da36bc0ff02ea048c36b873701ce04140e783f3190e161c6584c879ea6321c6ea4c7d808231f46b14cb188e60ce263ec1cf00b602dc05e8c7d1e311e1602d8cb10f0a040c14a80b7232132c61408c6898fb19bc7a54c03820637c409745ab86fe36f4658806d19660fcc02081cf00b636446b1806b194602dc05e80d518063d2c03b866f1e3203fc0818105020e313c63e85ab08e605ec65b82451bcd47b62ed91d0a3d715340c68542a3d3119c6b851e7a2a21044766500989ca40228f2c6130ac608242fc4125826a04928f1c20b1c5547862ed90f49be719546f951858bae2f4a037c385230a1684017806f017a07ea63bc08318ed362603c8d889e8f0fc40738f471c15477e05d80cf088144d602d803f22692e965d28d02a3bb115424351db889e117408e4afd80f608fc6f2491988da2be457e849b1231304e03d807718253d5e1608f5695f72be449d8afb09622d2a8c9c3eb0fb20f92557d1931652) (q (ReplayFast.packedGroup 6 0x258c2768a1e926b04fc10880d28293052485e84d48b83170449a49afa0aa3efc4d74b33961e26c253bcb331e0e26524cbce3d12ae0afc4a9497994ee25e415f899694ef0b041618a76a01300b400f811c943b402450e84e712b5415627584e9134940de1418e5722dd15b6324856c843b4154275821c89c7138c8b18a2aa05b25942768a20a03b271c2768b249e8f282c25088d49a0b12cc46a436386c626a426f89bc86c713b42708b1c86b70d6c5dd83631a093c1e1618a7489c713ac27189609c7b0b0c16089cc944f41f446a458583ce1612489c10322fd1f4618890fe84a73d4c1294581a12e04722aec0311a964112020c55d0b7a01043e884f71226289c2c08f0706363c3c34584511c7a319e6de854d086e349a513c0410fa2244c2ae8553107616f4307919f21223d1c0fb9058922713dc2ae8b7d089a40c42c047d192261f44840908b0b8a319a3e8c55d206e07ac3e849139226183c2ae49138aba16f47ed81e303d6244c80e902d144d244e2ae85bd1fb620ec2a98b0321361744489509b9462422e2498a3ca10328bc2e28a30944f420451384a111b1420624984ad11b541f6256907b896a282282aca1909da257210ec4e912b5010602085810aba087418d905c8fa315740f1883b0aaa2f7210ec0410fa2171410e47d18fa2293a129c1fb04a608d281bc55d17bf16f463245c9817a034421f45818b0219cc5e845818ba2172452c40418aba16f481b80410636467a020c55d20aa40dc5ef85530cde20ec2de83431f6e07dc020902d15e901060208580a06f40dc57c505d8b7a467a81bc55d0aa640342a9883b0b7a2c0c2a9866f0afe40dc30a909aa0b3154c1918f82a0ab1574339860f20aa154c33785bd0afa42448ab831d1f6e07dc80e902d0b3941562a9866f107616f421c861521fe3f6c188909711512c6e27084ed163540b62aa90a084c33d4c130501d907616f457a8d4b0af93eee7dd84e309ca28627ddcfbb1455404e76f8daf1ac53fe6338902c928f23340d181a9128d3fae0c88e0c9fb322a42ab8b029f9b04bc14d4b33857e0b044bb492d98ce2ccc250892c98cf12b42498936934f13a44d34a398c12319a4b4c96914720af41618a5e9f7f13b45864fbb89c613a450e4fad89be26b27d4c4b30932236a4c2c2c113093e3e22786529f07227478a404180820e4a7b0c33f08be16ba7abc2cd059e034a540c01f1501127624e84b511b53c6e08d8f1a9e8f19bc80e85b708a20b9c7874845908a0ac279dc3e523560faa51cc2c112d116c632884770b6124ae20391b28abb19cc88a8a390ce224ac2e58673107616f479d8a3506863d1c2ae8a309e8f24ac2e584ad11c93cee49585cb1693293c25988e4947324ac2e58a3d094223924a4ca39169212844a44a398966126449c492b8ce644543398a35125628e4338883b0b7a0d0c79d855d89ee3a5c8918fc7061604ac018855d1e313cee4708f2d895a28b2790c30907c934e63068d38969b2d34250894c9e37044c0184a39947212844704f1983ee16da784c55b1e293c064638dd49dcf040c14e4ee197724292495c92b1496444c2ad900d1dc124ae4958a4a9dc3126451c4edd8582445a76ac457170d3b36082811c9d6f22741234e8f874e3a3a758c2c518c13aae1d79150907b0454774814310793a3628991dc9d1305c48d38efc9a930274280817096031a7c6a44a7f8c063b6241cc83914fe2c02031c03500c539763138fa9081a1c52685c6571ec11d662738df289871d642614cff889a2e1a612c1a308d130866128cff076e0ed46104cff99fe0eec6114c25984a342c1dc8d009cb73bf42a64e35a0263b4a70fc2351d1a08e270bcea71f590286050829e98fb08844e74017802e31f2620c017188131de00b8c76978f005c5e34c37802e30da48dc0171235231e00b88c697bb005c5ee4df7802e473a0d7c017035d31d600b8c749be3005c7964ded802e459a5e6c0171799379e00b905c9bc7005c8d24ddb802e46ba60cc0171831157600b855c970f005c5c3497f802e25fa6eac01720f5372600b909c9b4f005c8cb4d91802e3c626b2c0171e012c2600b8b089a9b005c8a94d4b802e3b5269ac0171bb5120e00b84829a57005c8684d21802e430a68bc0171c3d32be00b90a89893005c82a4ba3802e43025c7c017195d2c0e00b90a295f7005c83e4af7802e3b7257ac0171f052bc600b8f8e95af005c70b4a81802e3ada45ec0171e7522d600b8f1a836b005c0da48a9802e3532069c01701a5228e00b8d348063005c018489d802e34aa44ac2c103460b72422d0b10535210604d8238907b1f8476648398c16180c54048359d561352417c619013a08e2415c1a31ead20862fa82b49037084c1574811a16e37223fcc4171c5d1fde30883a921ce17ec2ad8e628fe33b8c66a86510fe11fd600b81471dc2045463e47f189e60ea4873910b09a91fae57b8af116051fa600b88c721de00c23f3c6530fc3005c71a47dd942a1f3613489ce8f9311a482c903e8f2f246457d45b983fa3efa2dac6111b4d106e1038501013a106c17582f51d61106e00b810700610f8e0c381630371091e1878db482a30ab40a841cb848e072a065c017022a37da064c0f91cb5031e0fb8dec8173040c09740a1821604ba043c2e106090186301911680bf182486b405d8eea434a02dcb8f026a) (ReplayFast.packedGroup 6 0x68c0af48f9834625d247bc8f711f12bb667586070c162bb2675ca790c0629d2661c6090d1132be2ad8ff4975718243058a6a86bb39d41ae8a7a96271f847c7435d9cea2c4a0edc31521e1038e2aa81db195d0016134906305aa330c5d58ceb0e3a038c1ae86a9000a40fa8b3d1170e31110e221903e8f270afc3c9422789da022411351638ab6375c12c85b284ef03f413b51538c22140405d80931b3e0fac1d48fd68e2b3a9c38a4951a136254271fc27b1c7e17da3fac5030fe9312627e8e06967f312459f514da3d606e42a65135823638822f4c5630bd109de85b827691ef44d430188f6a297156c8e58f350bf93a3e6c58fb492f7180c305897a8bd31f842f4808321a538b61848611074e10cc8b44c4985760afc55d4b63828e13d422d83af09ad2cfe53482b914f52c367168b0d16c52c9e2b08aad99ce2ab22f4c7e10be217a40618b26965315442b54b13858225f2549ca930c12182c54142f9875e0be219dc2ef06762f5a586c6030c122cba11ad14b04690bf658982fd167d2a4e549860d16190bf617e830116512c4e17f83011625262e624898a9897182c6254e7585860afc4cc4e2d8c0a180c5944e21913a38b24a6c69d0cf9248649086050c12253258cc4e7163135ee32b8d7a95673884559430f861e3a3c73a490d928e24322ffc4150bfd44e606988a306820e5a593c56121a635fc3154aad874e3a0a545cbbf195204c46344a899516181c302860315112a2e5458aad0c1a2c9a545c6090c162a2a47cc8f9226b181c305894ca24f15845ee4ba58bce28d41928ba49cdb39b48914cef8af2178a5ddc5811a022eea5d8cbb106da0dcc6774bb197620d945d65077881210f25e4c5e518c9289e5138a16814715342a2851901452f16089811b19fd2ece027907686d72f241bb836b06e22f121afc5550c1e31d2093c12706be2eca6b0cd6114b9448e2ad87a69dab28cc25588e68f4f1e9c76a80309a3b3e9c5eb4bb7939e2edc3068a0697ab156c8064bc997920db41b28bd497932f241b98d1ca23712a446c4b7984320ddc5bc48fb91d62a5c25588faa22700b419544b188d61a3c2c144af8962239c25788de896312d42588a508ab315642ab80caa223141c50750fb880e1102879ca1711aa12cc5074bb7940e273c50b895909da0b0c76c4af9a1620a5a4e0c9c12061250e49d850912851e5e1898f1a893b12745db44978f2e2be424b50ef826a3162657cd73195e397a86dd1990bf1435624788de9aab434c6aa91990ac235fa869c5f90bf602143f050d1809a1602861c04d20120caa860c04d065541de83b832a9ef310e47bc8190a16742fc48d4e039c0606ea7e9ce9f1afe46ca0d9c0df03652ece0938bb2976f239c24f8a3e86eb10242a3436f9fa62efa1b3c36f21660dd41b38bb6a1672efc1b48d0286b70d6c8594497a18212c424b893aa183252c24f8b4aa1672efc687835d1a1135862e38a5a9a030a0c0258d609777169c14e436f9a1e2eec1b78d0093672ce427089b2a153352c7ca477d8efa19d2851c4e509be13b44db509d836a469a4aec95d09da137c4b9495d92da138454248af92be13744ae480d9eca203427088ae9347138426f89a29fdb25842708a408b330fd42cc4f5f810601fc7af4f738eea1d3c7b94fad810601fc11c4f4f89e22df2799d0f907213a1615a8ff1234506463e888a903212d0630a8fc9168139fe57a8d969cd313dc5be4e2185820afc460490b8636242a6f8c04b1725378e0d28a7285b7154c80641a183420b6a064c77b019220ba6edc2831b93077c0654d179a3232bc66e4357a2b60d5c5df4ae79eb6185c5734c4985820afc4b74ae7822a345a4cacfad1341242e089811b13291fbe7ad86170fde3ccc78d48cb91963fb44858ae6890703442414be381ae312241ed0bf107916c633685b08feb2f8c3fa45ab81d216aa582c0d722212bde0138b04956b039c55a47a181be1e820c8c7d115ed031e2af80c682a306440a84c878c06321a326c5db0c990bae17591e8874b13cc1d247d18aae1f421c6c0790719300e32a8c0287ab0f542fc426f81ba09ba6e1c0531b850b6627382d89a9b13cc7a74c5b89e637222ccc0e30b31120e0628482989300ec74246db82fe1b6a5c7c65118912cf630a8e7e960b00746ed40e581ca460a568c1791609002e125800a95830acc6a64ab78c2645324a7c60921e50936496894e800b09340024ab587e639a2536c2b31c41298e3098b3c93833dac6f849959eb6378a4c6cb8f0505232e4ca88cb035a27024c2cd031a120d4c687490598b626144c64903920a12b42548902920b241425a8ad091fb23f453682bb156923f615f82b914c5230e47e82c10572230a559c8c5058623a2537ca6f0586263a47ec8c5057a23f24c6cc5b156d262e53682c313192406480898b058629aa480c2bf058225b247fc8ff092612b448048ff91fe1284560498193022acc15e898a93030b0415c898099f30c2467c432d9b1e0134196508b8ca6363c23390d49c5b41f47874b879c5a11545c3508184d237e283ec30b1e3541562358fbf88a23c6a599c2bf120d2ae656b82ae930f2ccc4c382c115712cce15c82bd1329081e10381da8daf315436b84ed09c22c2a587cb0f1666256a7d6c4db13452cce26f895e961f13b42708a1a934f2ccc58789a68daf31547d686d69e0f))) (q (q (ReplayFast.packedGroup 6 0x10453b8ed8846b046c089823492170014485427f943a09fc4f382c1057e260c83b8ab3094225c250ec27f1306230c2508904930709fc4c1811b0226113433887e71f2a42fc11a8968930709fc4c19077156612b44c54983918612b44c149e79c3e09fa4d4d1b51dae3e52490c30308c509fe4d489e720ee248450e80411bde3b643d186a912b6138450d811b022642fc2278dd504fe288a4f3ca1d12b6287402089f713ce1c6c0d188d693532484020821d1db1248650e80050c0626a4490907715112486020800515aa2afc73a892095ab180c56a4e7583461c6a50ece9b143a39d274dce9b1cea01046f7879d0eea137c276860912be3b9436a85670a9e3e3c337902c9dcb0bec6394e9b843a39d63048e5f80823b6271ec4ed1575387e4ab82bd1c7a41dc4f14db983fa0a9a6d9d01f06a604826cbcfa308de04826abc551203532c60f38cb09a3b158c6d94995a14626521afcf6b06bd318e0ca80b898a7157c8df49a389b6268a573c1e715cd091e22882468c9b19346314c5189ba3b92323c2b90c8d130e27084c287f705fc1fd426f806609ba510c0e71aad1fa651087e8971304145c44c4b889a3e2255fc603157d2f7e8a891e70761148e85e852295773fd46f94ab78c3a3142555c30309d23dca549cabb096643a2510c081010a13524e0ca93095a23b66298c4b11d915662a983131382156482c49c1889e3c52496c4e91411097e095825e8837106c129437586ea1532481c61b21b923ae0688db8906b07dc14f4323889a0c4c7fc832321511fbe0fa90da8db7139477f457187523f3c279915117ae105c067883487ab082c1ea45598412479472f86270761102e55b80491a450f1627683c4840f0ea47e78bd722fa102c8c940058ce6001422182070ae1106e7a981f51c3d081e08a82831eb615646cb810f15ce046410385d70cde375474d841b105d081e6cb85e52082081c57a4571800a110c08a8f5b0ab2365c3398ae702321b6c2b885d70cde3a6a2b8c673000a110c7ad85591b2e043c57385e50ae22bd236dc1151eb615640878501013a1dec555882f019205c41288e9504f2375466e80bb113d15c61048a62888735cc3398005009a110c2b88ecd1dd115c67ad87ef0f2e119c5ab44438aaa001402686171eb644b422185d70ae23bac8c887968ae3365433791dc888700148968673009a3d6c5ef85e50fde0df48d8811d020630dc32d86750f3634bc33988ff125a25448478906800b00146b9427f93a2288473a89f6800b2704002827f217e15643378d8f019607dc6d9427f938200140878283217e1564339904118ca36cc7d440059ae6270400286730cde154c08c8f6b18ca183c6c785d70196422c8df8e0103fa1a7c2938a7d120623ac2368bdf1bde1e94390879b1a5e1e743a7870d0232055c8f982a7058e3ee47788df904fe371420186db04d23e9451840059ae619cc5ef89c1022a043c1398571155604642218671211642e4632860f06fa0e2c68e80d1019e436c1688f5304e642bc25688d1119e239446982bb058e0012857c27313f2274c51891f911fa00122b8c571102a352a4e0d0af0cde27048eb50419ea64102857d1f71ae60c744e091f1215e0a0a8f8c9c10ce6155455591f0a3f32f6c4fc51f78ce62f22857d1d71d9a42ba4e0cd73138219cc18d8bc8a3eb0c5c6b951f393d212a44f251f1843a25a463285bd13be3b628f7c31b1ae51e1608781df019636443c29088a0a302ec8284fcb81223f2a7b0cf611fa5205604188149cdb184c7364815907601fc40a51e99f2a158c78d4f69816e030c13c8f68a3bb18542a990d10b05475e2aa90d11ae508ce041807f016e030c11942358c261f840418234a3673dac4548d72902b086440a4aab8c2a46cc2bf449989322aaa243cd2d1f82121a62bcc5711ce28fc24d8a50a39f259c512808913c1472e472841f11ad46ce79785e4a1d3129446c4abb91be12b451549bf93fe12944fc490b957626fc52a47ef921617943f749bf8c0a43a24d5d1b3137e137c4d551b389da138458f51af8bae44ba83ecf6520fa3c0a10ad1b1042946ae303860313b5111e2248446a34b182458851978ca217da84dd1d71ae53ea657a85e499330a0c0ef8f1a957718248744a9ba1f20e3a4efcabb13be183451148f198ca35cc18d85e489332a6c259849911e12a6e47a84a11535315e7d48a370942237a5cfcc9918ae04c45cf48af915e13842758a289563460c546860515612aee303860513a1266621991a8931326244cc82bd1575421e05e84408f27181c3c9498584163a121f6cf9f07d91dde3bb87b086af3424681835713091fae8438e4284c7098c84d42fd85fa1faa17cc2f9006146461048234a30b0bec787498985820ae44c451838c1a181c597516f8bea0f9a8a6cee921e305a46915077956e01146914ec59d8a41fc83b914c8b1b363c2c64ec5a266033c7624eb782363adc78d4ed78a9e3b5a57ccaf905610be646382f8955b1f845568030a1373f7c86484d2a0ab182c4b648538226046c0188d8f20a907be87681ef10a5110e33988ff120e1d9484d824d211e18742215063819a1bfa47cc1ad11f12c4e7b28b129feb190c6bd4f338aa2163a73ac61d207d26ce4d984eb09ba26f24b7c96f09d613845484ceb9e660f924b7c96f09ba25ca187d0bf02363c6c308830e82bf) (ReplayFast.packedGroup 6 0x2c02190c5d5064119ee33582a10506012c33d87e708aa0332466c20b1ded0aae6f7871b058e1e743d2819d0e1a1c846a482d504ca04e41558f848d570104355467b854237547808b871a3105160a2845d21ed159e2b4856703ba19ea3f4c613047638ec04b87e8888722a422143d7918e3c52190c6150cd60f5c7e185530642194c48d8bcb207520be33582a11c7220ba188c8cd121903260648d49020a0c442aa8f111ed6335474d803086230c447ce40c983ce032229ac6930a692e7e3038b9b209e34ea54fc14b0321240e2828f8b1206384a4cec4cd153d04c617183b91e3e41b40464063833a04c40d681a3173e26740318bc0a00312e428d4f2f822e22726e9c19911692b663339024881713ec75785130796150a1eac6170aaa2b641058d7307aa439c2054db983ce0012659ccb3140120d632788348fbb1f7416e4cd583d207840184c1fa17204ba120ca05058e27ca0e3c241038d2ba60818d8f035d251e3458c1e919b23344a381a515d12a9e55381a914e931de03f808507d52e5e0208aba826b04cc09a8b9698c311dc3db47778c061dda3fcc1490ff12d366e98fa2840f13cc3088571040d192e3258db918c1052627a861107522d3466a81490ca2354463b4d058cb2400267fc6151e5d1ece15c87b2922b11e42408d78897b1e743cd875b1a5e12f23f7c59b1e71036e06d8afc84c33d4c3f782608f8b341446a8915141e1f1433f849b0cd2282a3e2c915141e46fc50587c5104a43cc71c844d0d1a11ac2f08ffd216a25340818cfea1e72354655c4a714111f1687985d50b7a27d45098a150cc2187465587c90f8a095c1ed89e4a1e717542de8a15142618740f387c89a0b24548794bd19a0a285a48ac91517a1253636988d4922b253450b8915104a01046548f47089a46d45ab90590bcd245648a8bd1a03217945e88ca8922b475c48a8a17129b199c4a651d799b2289a8dfc49b11a932761f883b50f59037e01b80651b0a037c64e51a191b2123c46d4b19963223928c9c205047145a61ef854ca287068c46a492b86d624ac0934f5d9eba2052896c2731d2a03f48964e0f81a2383a896c0d11efd444e34e8d3696cb006c88943b19f3e0ec25b0c8bf09d62362098c99d05a604c45da4a5996c22d9452c50e989f2381a86ecfab1f691f2650a89f50f92273a7d4c64f1f514336175839087ff33241ff8cce9b8b01046e2509f8096078c84f8b028bc7178c57f8218996f15e41414cb393b609a452a462d8c5a32cc65b863119450be619d82f8a15f2394467826911a5127624e8a16a153079c14150178cd6405c0f18282a14719ac4178113019a0a0a0f9c5d721f20cec0f98cda881f103c290505b9ea6416c157509f8ca2155c12fc67104be00c27e8c6712199149621984f9192a47ac7e88524a0eb0c6c7874323864646d282fd0f91da54066335894c9f9b18542aa8206956f171c55b4fcb94ba181c4f04f6f8aaa3f3a7b2c40d18e91b2630e86c89d57158475589849ec319bc7b74f079f2611ec1c84cbd946a179c65e4a398cae28e2770c66b129a3d9406280c10cd63b8471c844d0a4219fc346865320323a4474b4ee18cd63c1a68cc1f71f9920be82f901703be0a0a3bdc77b14561374520477b89b641d233dc82f0ef60bec1288e951a310bd6335867b0d1a1a2c87a828303be07942ad8e5d0ca63b842c0909712363d843838bf71bb61e141c982f5087e454405d8dbb1f95417e816901a819b42946df8f4b05360334097502d850604540878e252149406e8d89017a02e416c773cee72149405e14d8299234202e2804d0ed145d3fe646b830311b13fd62df8b189fdb0e8c8b443ab87560c2c82f4fd18c2202fc1d1842f23253f363358fa98ca23b827d2c61d1c251dce3b98c869f3b0e9c84446658cae180c3324b198c3a3d8a332c6650c3a2c626e9cdd3190d2c662838e12932b428c4ca49a3917e138446e4995932a268c58c4f6f9ffe040c8524d419a8236a48734b09a1a617f42088b089eb7450c04347e984121fa2791c08300fe08da54dca9b1c613c1e01280c116f63f3277fc66f22e234040838fff1dcb165c3294ed781360c643764eb18ce20a0c0ef90091a0230646df829c99772dec2cb8cba9b2f07dc852477f8efe1ef46cb43098c220e9c18491688133140404c8f229d3708244174c778c2235bc2fb8e83012631da1f7c09d0c221404064882f0ef605c410282091d2a041413c8f6f1f3a0fba73acdff223d1fe65a686510ff1387e3088501219e42241d38dda8fd313d47ee87e8867b0e9c184856106790cee19f833a9c17179c2ef834107212f7e4408dd7042600c25a6c3a921091fe628083a91f9e33540a381490ff12ca60ee82c518c215a256ac81b1a412b161098e84957f1c8c7054ab381360c646a04a91895a2a4225ecfd1120612f23fbc565096623da3f8c20b1d921fdc3f84a1d9fda139c80b497392e6136c270897492e72a84273897293cf113c7e78ee30c36427a4d8c1fd1bad26be17d8b28930f184c764820b1d61260e1058ee917be3fc4016814e921726c415e8ac4901b4524742427f800a09fc50f8235846a001413f898720ee29da11ac00504fe3c1c0208ed90c0a08d413f8005169908d613f80051216260c7ca880d046a25c2406cf950ac220348f4498384fe00144d7804112e241dc4c38ed892e3)) (q (ReplayFast.packedGroup 6 0x3dc66683f50366035400785ab19a617cc65f8afd02521cc4033412981da326c0758ba10366001c8c44067836603dc66680ef198216ac66980eb17421e5402ac58722f9003e0768c9b01d62e8402c80f7199a0fd40d980d50e961d1c398826d15a2019c6c4800f1e7e31fc19a846d2161002666780090252332c02a8c0904db03bc1364055999e00240948ccb00aa2e8407a826d9982091411f80b1866e334a02ac0f7199a0fd402a8cc101f202c202ac1b300aa1d2c0f8c6b1223d02c60948ccb016203dc66683f50366035464d81f10d5a1acc35b87630dde1d3421184290766122c25c851108da188487c8cd31d4e133c870815918fd07c664d803303664622094c0f7199a0fd40d981290e961d24358873d0d7607c466080ef01f203d46048c9b174200cc8c441f1836603dc6668243048a08fc6628cd3197e07c460483b7007232e40e88329198e013c88f826d17410ca65b38d31097212ec0ab815118fd09b605f80b705ce0dfc01883491b0e168c84b41f1997e06cc07b8ccd01d603b45d081f119a201a48bc8f3f215632e20f8ccd301ee333448b9165198d04a60d980f7199a035421183b7076a302466380ef198209140f8400981ee333466783f50012302407580ef01da330402a8ba1193603dc66681b301aa04dc033c0530e961d1c3588ad10002019202ac1b301ee33342d5917519a633442cd917c801303dc6668ccf07ea06cc06a80770012316402a81830d861b343a3876d08460ecc1db8ccb091612e42388510801303dc6668ccf07ea06cc06a80bf017a02dc0048c9b01e604a45d08cc10066019c72086b707761d3466385ab03e345d4669891719a1053e5d0803301ee33341fa81b3076e3902004c07701ee333466783f5033a053c23681f10e462b44004826d19960edc1cf426d80a62e8407b8d7721f20e142a28cd11ace010445c41f1836603dc66680d50d5a1d1c21183bb076e331c6658d7706fe2e840199186829f333c0bc807701ee33341fa81b301aa07c436187690e8e12e421183b3076e053a0f8c19d01ee151441941b381ee333405f835106e60d941ac83711742331c6648cd101ea03ac07982e7122e33046048c9b068e334c318853308da09140f88ccf02f21edc0d9847b00aa31620f8c0f7199a0dcc5d080f519820d64664837119a20d94663891719a609141fb835101e6326c29980eb181201dc31880d50176396462c8055026605d40f886f5076e07261fc8cca836703dc66683f500ee03540f8876907660edc25c814f8916332a07dc2e90be60ca465f85791bb232e207bc0f101ee30245d083fd1d1609b466980f7174203ec1b6837706c2331c6688917199103ee35786bb0d5a1bec1368cd301ee2e840788c09006603ec64d80fd198203540a780b102f205dc0b98175199e331463f8c590a963acc817810921be0a8c65f808f199607241dc8cb9121a331a0a7c6af0d761ab4396826d19a603dc5d080f1181203ec64d80fd1982035405d814f036633241bd8395070e331c7d78ccf07f22c1419b43f982ae056463f81050bb90e5635786bb0d622e8402983950a3e17cc65f8afd160a0ffc0ac84cd18fd0dee1fe88d4866f17cc65f41b384da334c17781b31aee229487a8cd1060f010450b41b38d5e1aec1368cd301ee2e8407d8c9b01e2302407e8cc1086e17cc65f8b0502ae457a0a7c6af0d7603dc5d080f1181203f46608ccb036633240a7837b198e0ee475d83070072085c10d8565197237c465f414f999606cc664826d19a6053c01681071c2d06ce356872d04da334c07b8ba100a603c4604807701f6326c07e8cc107f2438c19b80e508de161c6628e63199d053e66586b30dde1abc35d83fd01ee2e8407d8c9b01e2302407e8cc10176109c29380d910ee06cc50a8c7f02ae09a40a78ebb1d5e2dfc663442784da334c07b80fb084e326c4a68a0f08fe14bc66744279e721fbc50585a90cfe2462200c0b918b10ff607b8ba101f604dc64d426d884e331c07e8cc1048a03dc5d0805301e23024019807701f6326c06a836d23121ab41368ccf080605e4361426d81aa03f407b80f1181203ec64d8427198e2e84019836d231209b435786bb0d6204dc0298cc1017e0ff463f815902e62f8c582808d0116371c6658cbf0766085c2008123009633242fa85ed17260bbc8ab87b70af90ff635786bb0d5a109c66380fd1982091407b8ba100a603c4604803300ee03ec64d80d507fa03943618cc502ea3164084808f0772332c26690df02aa055c58282ad197d023e047808d0436055c7a18cbe87fb02ec05e80b708020ff46648ccb1f36133457d8d8c84db1ad438486af0d761ac466082451742014c65c80391c5208841dc815702b209b46658c7f033e04146e38d1b0806333a213c0fd1982091407b8ba100a603c4604803300ee03ec64d80d50ef63324200836123121ab435786b50d861aec384817902e605d46678c7f18b2243465c8e290442109a486c109016e42c433889151b211dee5bf837b017e0b9c6c380fd1982091407b8ba101e23024019807701f6326c09b877b1cb2316448683fd19960f2428f8513087124360ba80d51b851dee07b8ba101f6326c09b846d01fa3304122805301e2302403b80d50176333c297840302f21bd43b4815702b212e42438c7e89c71dec26c84e31f763d9c0a286110cf6) (ReplayFast.packedGroup 6 0x4dc0d98dcd01ee33340218cc907e6003c6048039198e01240038ba101da326c09b853301de330400481b301aa1acc35b86ef0e9a45d466880171b96331200bc0bf017602dc83f8e450b2638342658016808700e466380071742003c60480ed193604dc07b8ccd01de330400481b3017e0b9c74983470b0e0df4668863300d21ad43b580410ba500e60038ba1001e30240768c9b026e03dc666853301de330400481b305f6019406f86b70e9a16ac64e8cd319960bbc5e78d771d26166c1cc400f800e2e8400480f7199a02ec0078cc7007243bc3978cc908fe02e201cc00f198e015405b80bf001202f40218c9b117a33040038ba1036603dc66691031bbe1ab435b821b0e461d3465f8d8319a617cc8e48cca801f015405b80bf001202f40218c9b117a33040038ba1036603dc66680392206377c35b82170442086c3a68cb9197e360c0278b9319a615e42f9800f07e2332a01cc055016e02fc00480bd0086326c45e8007174203dc66680bb21de02e4081848108fe11e46c781af0072332202ac0b7017e002405e8043193622f46608007174201dc0298503036603dc66680d516de0ecc1db83bd077e0eec6658cc705d244244ce8c7f00aa334c1fb82450c62016488186ad0e761b0c312817d0cc2350c111815b0f5101660038ba1016e43bc026805902061f8202ac3b3001203dc66683b719960eec66382e9133a31fc884812307a202dc05f80bd0086326c45e8cc1000e2e842f98cbf047e086c02a82030df609ba02cc0bb0206307a02ac2a3054a098c6624043800e2e840198009036603dc6668533231204dc35786b30d6e1aec377874d01b231fc0218cc700aa0ecc1db806e80ab06cc07b8ccd01aa02ec046842307e20722021c007174200cc0d991890d6e1d3435786bb01ee33342998009017634c464e81c8800f00240d980f7199a035405d80eb01e6302464d85330086331c1dd800702ae056463f83f92346332c25c83f1157e2d9a003c0eb181203dc6668043198e0eec0038cc901e6326c29980f5198200240d980d51a621afc36086ef0e9a108c2158e1d016618cc6698e5119a204cc1c287ef08fe3162021c007199203d46608009036603dc66680bf05ce0dfc1a38c6100aa3342003c0eb181201dc0798c9b01ea330400480f7199a035405b8087198e010c00383b3076e332c17481232212267425c8c7f02b205cc02c813d01fe04043f38c59090245fa02cc3f300b214cc36f86dd0db21d3405a86eb1d82099c0d8400781ee33341f980f3193600240d980bb156a1d2c3a487310e7a1aec0338007066a11b4239840080cf03ac60480f31936035405d808d00ce055c0ac84b9234631fa043c0f3193603ac60481b301ee333406a83bb00762ad43a587490e621ca435d90e5010e023462c846102ae2e5201cccc1197204a46ff803880df4434665406781aa02ec0468ebd039101960768c9b01de33040758ba101ee333466483f300b206cc06a8037170a01942c386ad0d6e1ac4391874d00ce18c46698e63198a05dc8c091c9011632fa033c0f7199a1cb438b846d01da326c0778cc107e601640d980d5084a10a46658527125231fc03c817307d22bf405840558c662852004c0f7199a333c2968008801f06cc07b8ccd01aa334488f86331e39002666780091992003c6048067193603cc02a814f199501560798ba10066015407b8ccd07ea06cc72080f9198203cc5d0807700b203dc66683f50366035405f80bb07660eec2f985ef198e32fc7d3823f00de1cd438086c50d9605fc62c8c7f0212307a037c21b047e01641008dd9038a32e46b281f101b605fc0c18c7f02123162033c05500ee016407b8ccd07ea06cc06a817900de28845688de50d8a1d1c033873508462e841d983b7077603d46658cc71982010c3198cd1071603ea037c05501ee33341fa81b300de2e8407a8cc1048608fc6628cbf011e1d2c3a487310e7a17cc66582e5076e438c78f839d08ea31fc25c8c59055a0552047c1b301ee333406a8423076e022e2f98cca80df05e402a861b01ee33341fa81b301aa02fc5b7803300ce1af43a5876708460ecc1db83bd077e0eec6658cc71f4e17cc25c8cbf0492144433187b9043e05740454067806606cc358918880ab334c02a8cc101ea03e464d8059036603dc66680670c421bdc3a58623036602ec39883391c4e11b42004067974200cc64d807701ee33340d98ad10d5a462202ac07700b203dc66683f50366035405f82450c6216ac510874b0e921d1c64d86b10d761b0c0c28d8901e604a40c18cc518fe2e840a78c590066332c084808f07660eec8588cc7052644946bc8d64801f00246648059199e06cc07b8ccd01de03b46608c9b001e332c03e805519a609143188a2080ab332c0768c9b01de33040758ba100b203dc6668ccf07ea06cc06a8067198e01541d9809307c2108c0378749048608fc39e8cc5197e432c8858c7e80cf0fd401b83b51c81015666580ed193605e40778cc101d62e8407b8ccd00ce32fc11f80550f5d019e0248ccb01de33040758ba1036603dc66680b700ce04a411781d11f022e4c2bc8cd10c66285418680ca82532e848bd8cb880cf03dc66686ad0e5a0154704400f81da326c0bc80ef1982016407b8ccd07ea06cc06a800f0d6e1ac43a68afd0b5602c2007c0ed193605e40778cc100b2))))) (q (q (q (ReplayFast.packedGroup 6 0x361435b874d0076327466590f90916166c1d98cd307ee1eb201cc0171e06331c001801106a200cc6668461000e00e46648385174236143598757096e00ee299852d1936333c2098d688073005c663835100663334230800706621c5c1c887330eae12dc299852d1936333c0c6816d2255005e001801106a200cc6668461000e0c54185838b06fa2e846648017181241ac64d853300ca24ca00bc00722061acc35b86ef0e9a005c2378473199e316467e8c9b0a66036455a8c7f076e26746654017800e440c35987570d5a1b3c02184b7199614cc2968c9b199e33f44ce804918b1000e0088351006633342308007000611b47358017199200e408b81112382356c1858ba11bc21d5c25b8533193641ac6048043199602146fb40398066004400b8cc91cd611b41a88ccd08c2001c0019061181200dc663838b174237843ab84b70a6614b464d8ccf031a06ea01bc71700760eec7ad40179cd60d446668461000e000c1c2837d1742331c78191c1006e361424590610d5e332c610872700a500466688033199a001c02a80590636005c033837f002200e41a080690a6614b464d9095199d01a64a2894b0b96252201cccd1000e390c3f58039019e333c05c847118b100466b380110fd6417a033c033199a001c6648065123a24cc20f893880cb11bc2398ccf1226316200bc03300aa016418d8017207243d488a8cd0802f00cc02a801700b333340038cc707323c0c1c7848b19960ed448f85330a5a326c667818d082614748e0912a80ab39ac78280108067000c0198055198e0164726843b199e33241aa846f1896282a02cc05500b2332c0328f03002101961a88cc705c61184003846d1d2e05bc604803b07720c14392872b0e5a1adc871910319920e0c5d040598066000c02c4011800e146c00840558066000c02a8059880a10fa02ac05507122e841a88033000636ac6648461199601646678409087d0166172800708de1d540218c9b20d6302202ac0330871014e171830480870d840214049a21e31fa021ce1b220500ce23080030066326c021806d062a0f245d08ccb009243ec6644049800e000c1b082e50eaa357466740439b6a11347d44039926e170449d4033a1ba39ac0038f051ad600464988cce800f000c01c8c9b00862e8487781890382000c01c8c9b00862e84877818902060f8c63f804919fa19c40088c090066035c0038ccd0a7615046678d150372055c6a9805305061bfc73b8b7b19823f646f68f2b19a6331c12281310d4a332c66483cb05de46a2029c53f0a8214ec8da844d07b2120c89940498072326c0218ba121de040c0c48007199a000c02c84310092014c04081631eae0532029c055198200e464d8043174243bc0c48007199a01642188003009222d465f823f0a76333c2938cfd08da004460480d700a631fc68a83fb19963e844cc40598072326c0218ba100063aa487740558072326c73b80498072326c0218ba121de040c0c486fe808700e46de8c9a802300e464d806b0021001e003806b000e00e464d8011910e010a003c0070022010e8778ba080230044663801780060cba003c039193633f40038039193639dc3dd40078022331c60480391936000c660832f174200cc00b815721de0dcc67e80490086334487a86330082001c50b404988da3e841738ccb1d7e3322021c0391936005c0018011198e0cbc5d090ef19fa19c4236804d02060dcc0ab8c090066010c1be8cc91d7e332c04287bb009219442268cb71bb60a0c7aa8b9307a62c22024c085009a1f9a021c04302324302021ccc1181215e42ba8cb9047631f200bc0030022331c1978ba10072326c87781890371001e5d084190072326c87783970b32333c0038cfc8023000c008835106d201cc5d0401198120eec17d84190072326c00b8011008639dc02440439742010c10b8e751d59010e01c8c9b1cee33140218ba100a6037403b800300aa055c69886b90e4609d4702823d04a21b0c0c2818102fa333c8e48c5918fe332c084811e80ab00e464d8e77198a010c5d080530776037403b800300aa1d243a3873d04ea08f43618185030205f466791c918b231fc86f8cca80ab1eb42938e02809333140408083010a0acc63f8cbf07ce0a944334011802e2e846608c0903e20eec35e873f0e961e2c70e821b19a632fc2f980111995005e01f801680870fdc1fa8cd31a56333a01cc003026e349c5d040178006358a007c3bb18dd00261dd8df51a61001e23f90ee800706cc07b8ccd01aa00240038ba1001e302407780ed1982326c2998137002e010c00180392312331435982d302ee441a021c3f707e60fc46698cc9199611dc23e8f988073005c0078c090072331c0248007174203b464d813701ee333429980ef198200240d980d5000646240ff86b70c6218cc3a68cd319a2108c73183b31e92164a001c01708da00e4663800f181203b464d80071742002407b8ccd016e000c01a8cb9008633243d08c59090211e45744043802e11b40078c0901da326c0038ba1001206cc06a847f18b205d409240178072331c0038ba1001e30240768c9b026e03dc666853301de330402980090366035405d80b7008633241f9801719a6091431885ab002607fc3a38c59000200d407286c3197233140b98103052631fc6c781af09962c1a00bc00f1812001c5d080ed1936) (q (ReplayFast.packedGroup 6 0x4945088087140e18246e88a130ab6273c15f8b970cde13a426f86531412113c5064125942e010450b8db9139e196c4fa80a51429021e50b812512b2021c1838def0f461aa43cf89cf13ea195450a8123207e181c8db80dd0c36138450991291419021e4fa812512b20b045e88a0f142e36e40438a10824b2f445078a1713ea04940648a11008203843ce879b0eea34bc50a80870c060ae42b3898713c904964fa89cf057e2f445078a170246021c5088041142a181c4fa82bf0cb620946f78f25204204943d284190c3627943908edf11022b541629130810f285c2b28a35142a180c76c8087141213742758a0d12b204940a489e4810f159451a8a17142a180c76c85e7010e25642708a0d1df23d1a043cdef0f3634bc3ce8775142a180c4128e810d1626a45058087141a408c30d861d1102284c337855b1cba4552092c9f51bde1e9439082ab024637e2084c41f0db503860208dee81ab1544301861d0f7a1efc3e087750f021aa4643812106a618d2052c6750f3a1e8c38186a9011f1e1c2dc903e81170c347bd406385721a24389864705523bc428581cd0df9015e04583d4808f0c5473584331e1e023c4a3844f1cf6373c39b4035875218448a584f32252379c2c98a9f09ad003e46789e1096a273a003c007001e42fc01a83db03be07941058ee91dee04147558030806b018c00390bf006a0014070804b1bce078c05280470f2e015a023c007006a03840528063000a42fc6f38f91233e417402385e51b020352052d0bf16c6263202bcd951d9a43da01ac125000e003c2f38a35006a0a0402581ed22923df477b8ce5014900d651a85e7024a018c7c8800f00ae285441189f5142220e4091865b057e2ed48108f25197a1a9c30f824f006a0b243634057946a179c03180071f220a8c084812911ca015c4714129896a018a092c063139e12d446741098cde156c7c790b9235a24aa031c9e100c62812070c555000e0a046328d730bca013433790b30426314a031c6d1000e003c50b80630bce28d452b8b731daa297485f8113023604642278dd50fc2259c10381091449018e7e58a5d11ce0afc3688007024a04642278967034611a438c870300c640c44784063823207740f1822b061e473a003c0070502018c2f3800501c2049676a8a2681c3001c14080630bce03848188119237a0b6c2338465092e3f9c3458ec480c7001c070866f05023e44007855b18ca0f6c3298a3500c604948d68129176a33c4098836d095a2352098d07b11b104a609184b52235049685f8119158a3efa091ca150f9a27d2031c0070502319451a80e1001e0f6c36882811f22239c502812305160a1415880632282328a091ca170cde156c32990bf1a3a3efc76a40e1800e0a040078bc9146a0f6c0708a5b14ae29745028a4913c2195c30e879309c213744b38119146503860038281001e41041ed8d1d179228d4070865d0cea1e743ba82a300ae28544728a550b8612b45118a3101df046418740578cba19d43cd8d2f0f461aa43c1861d23563f1480f8eed1e4e0fd465985510daa3ccc6d9805710460b2c3e440e191c612d450940d580a22eda003c0ef0506001c0e890bf01aa340408181231e350356141800703a2012c85f80e101aa3c6c0928313229104960708fff0bca0a0c02584c9000d03860778283000e07440258f91001e42fc82d85870cde2a0414d8f1b02a23bfc5dd85810aa6169451a8da91cce344c6748bbf184e31a46818d0906ae323c12280e100ee0b840bd892481df0a0c00381d1217e046408780cb024603ba06ad0bf01a9048e14181d1217e047c0918fd92291048e6318af8823f416c148829520de2112077c28303a2012c85f80d520b641bc53e40d5a18a2f7453e40078506012c7f882b51d0a2c1c082811901aa29f4141800f217e0a8c7ec85e7146a389466f8ce9184e072c00340d58506003c0f38f851749003e85f84c704e61e6470780ef0506012c118822d03ce077c15782b50bce28d47ab8105023e2efc61380d50062343c16f8123024a468c0ab8119064a340c1b38d1f05fa12b400741258506012c85f81df020a00c40a38eaa82470ad4082828303be012c68b917118b63a12077c28104e642fc3cc8e0f024603bc69141239eae2ae208fce0f0f3203f474a8ad720150396707910480db0b0c072406980d20a8403685d5213e0a0a06ec61d0b8a4082004c0dd0011042620e82ff078d04061d9823481f70c6c07d40ff8bb6412207dc5d7233d03e618185510b7e321c3ba877e81ef193c22980cc81eb42b42bf40ed8aae160a072c4ed0c1a1ec206fc99b093e26d206dc51709a9036653482c714f5035e106900a816b064419540b38cae1ed468587531ee102c65b480a516d9024e34088e6811f3c14292401781e2005a046c4cf1a59022e2aa915103c207a48a783af0061021e0a289e7022e1f82042c4351b5d01be4da8333133501b61508ad9202d01a6335904680cf42241d38e1f0502019674d80ca80b3180c796860311c1015632e877d0b1d014e04b8236809313e477d4043858e371201dc269057e085c141827303ba2dc45cf40398c0e171476c40379956283a019c3dd053d005e1ef8f7f1df900468c48de910ed001e2f38a3519a1000e0198ccd08c20d440088003002e331c78180071992019401b80391811001e00383851742) (ReplayFast.packedGroup 6 0x238430188bf01f205cc46c91170e32457c469817916c2195c3e782a1091e377423488db058a233c758906f0506077c60c417980722384301817316c203e40bc88e6830300e4470815b0c0605cc5b088d901f205fc473869d0306199c6d8803706020604059418382e62d840ad817f11ce00e441741818b7a36720bfc03911c2180c07c81798b963b620b9c8bf01f200e447086570f9e05cc01b88d302f2173c32d8def0f461e7c3c1815b0c06463c3ac84ed1346237c46b844f1df2236c6ab88e316ae3c5c78d417982e6234c45f88e70542406446f915f09ce00dc07c803911c2195c0ad86030b9a10846ee85351ec505ce0b981790542239a0bcc17902fb03e401c88e100823b64301815a82e705e40be88e7008205ca0bec17f20ca05f20bfc0f90072238487a86811ace236c46f815b0cca238a0bec0f90072238432b85d902b61ddc471417382e605e645f84ed13463c1446b41739bde1e7432d80f9007223843e78df3200a182446788d7048e326207cc0f911b205e408c88be81f303e401c88e102e6238c2df815a82e703e40be88e70b7a11840b987cf1b62234c15f88cf05420bd20bec03911c205ee2e5815a81f3118434386850072238407c88e702f63fe46f78f730f3905ee0bd817d11a20ae4469417d81f2239c01c88e101c21e6c697879d0eea1a144c388d30ace0b0445f40f98f9e234c16082bf057222fc46788d1022a03e446d817d0c32043c044914d03be2f720bec46111a60afc15c88d102b623bc46f88cf058222fc34386850072238446b8ff91ee61e3c67d861b107903e64698173007223840be88d7091e237c6d888e301f2056a0bec2bf119e444c86a4173806e234c16088bf02e6046446c817d0922236c1408cd90946237a0bec8d30572234416088bf057e4534467417391a60b0445f803711ce12a4034c11911b100e60b9803900d2234c16082bf057222fc46788d109f6185c77d800682e700e40b988e71b7205ee46782bf11a505ce2ed803911a60b0415f88bf15ce233a01cc17b0072236c0b988e700d21f3c24988d906363c3c0838451115200120bdc17311ce056c01b85d10072236c32f80051b72077446780a511a505ce0b988d700d21a74874806882e701a434e803911b605cc46c8491006e176c335867882e701a40ad86050766198c34e864d006e10740b986c911c6199c2ea8d9c82e701a427b85030a12325489988dd080a3b4a01cc0690f9e00e4734817311ce38cc2ea832282e701a48da8313233a235c734803702b61f3c00285d10ae637bc3d18c410d5219b455b88e2807305ec46c817311ae13a4473800502b61f3c6dc81eb03c6233c01c912311c505ce03488d902f605cc32c8ef911ba13743b8879d11ce37bc25485bd23a200da0b9c8e702b6181c0b9417b91b21964034815b0d3a05f40bd86050c0e235c69b88ce82fb01a434e88d909d22d8426e88d7081623720bdc0691c66175447180ff006e056c0bd8419083a235c27c91c50a0619847d2417b80d238cc2ea88e30b7a2c620bcc2c111a505d608a8d4a80d305d43e7806882eb237c0ba8c57095e00dc5be8f4f0d1e237484888e30a0a05e43de8fa302b505e60ba88df11ce19540028db903c6233c08c88bf1eda05e407788d682f3233c3e78f6d11ae2c9c78d41759526239a0b9cdb9119d057615090a282b705740ad8a3c82df427c2a98b0282b7056c52e866b054200ec52788430cfa3cf4346815f1462129c472415f889a35e4429415d8076293c24d88e482970abc158828303a23d4c0a5804b1e01056e01d8b4880af3dac02b41598c26464a0a8c35114b1053e22883aa829b13a4490411f857e047a0a4c1e51961036e27780da828b157c78c413d8c4e4652099c43522a504c6309857082530c7c2ac41258c2a404a091c2c102bd047e3038ece8213158419d40898ab617a2043c35111f500ee47788e514ba00ec2568a308077297401d84a1147900ee089811b1086113433887e6806f00ec04480870cd604641508a09006e282c816848f1386283a01bc0870542022408c88d519b200da058c2990536073c08f8a6c8077021c79e8087011204644fa8125104a079c0f189cf057e032c01d85bd016215dc50a81232132283c27181090f26281c30d8880807720940f180890252032c4fa81e7139e0afc08c8a09024a1f4450384e90c1a1a243908a15024600ec8ac41298542021a092c0890cb20464504408981123cf40434089811202c45088603142902c60f389cf0c0e2852044c959011216f4058828113ea28544ac82c1010e43d434087c51416283c0df8e8f1b164254331911109ce33dc5ba8e128163450c4fa408993ea25648a1895903ba02240f38a110cae27d416080870c2602c46528ddd141e136477d40b193ea0b141638ec913c9022650a89f512b20b044e780890f921f7430d861d0e32284c381855b13621e1a044c9cf12b2281c044812304e602c469c408793ea04a44e782bf024a021c50b81dd000a284432d8a070c1209fc0208df3023224b2094c087140e285c09281dd000a2844304827f13ea1954070879b0f4a1e7c69787210252279415c8fb91bf2435c28182650fd22832094c087142e04940ee914d04fd04960948613024a284450b865b13ea021c503804101c21a8c3ce879b0e1a34bc4c389e5058e192a094ca1713ea))) (q (ReplayFast.packedGroup 6 0x5545f08c3b1fbe30a411184150be230cc32984750cd202a2111c07d00ee08d210dc21704360344067841105a208f411f889f0bea19ac329421b8326085c1178063044608f487e807700f63fac608821b1f0a1e64121421b80f601dc87e815517b2305c245821b182611d40544243820a36ea11ec06321fa085c11e8dfd1c5508f603181930479088e3358222847f064c031807900ee2fec11f8bfe844717cc03a91e5044622040654223845e0ec20cbc0a900ee1a4c61c847517c9064e11780631aea088c0678193031a065c1c68d490912146a111c22f042e018c2078d75071a36ec5ce802b0ca6148403b807d01a2105c209855b044620fa11fc69317e108f603b807b1836305c3498c10846b30f4118c6931875088e75a81fb1815085e031807700f6348c1058281181d02ae44182c710e102a643c82c710d5018e0b4809d042e029c05480ab015a01e403e807b045e08c411a822310fa223c45589ed0c0a137c77880630e2218fc765422380f201f403b807b04421d04111423582d23ba2118c8b71dd208b2117c07509ea043c33d4223878621cc4328223111908b603c807d00f6220c43888b10447368c778422180f201ec385822110f63bc443642219b4201e403e84c0843f02248a8421b82aa122c334848d0762033c44f40939de22192000c9c3000100466068c470b1630d2000d0990d3a0004049801104423ddc1e981630719024e00081192132024c3088324812715ec79e40018232086c0008037012612ac416400184363e4484c869d09f6149c0ab807d00ee088410f81630a9a0f340008c3106da2e02110c4fb02da45a210fc07900ee2fcc5bb836d006d086e84c861100231a7427d8c6706a2045484c852702ae083400881630a9a151c1ba80010326267426682f71eea3842106d06b1cb5004603c807700f62fac2f6838c80030004055807d00ee30040088b80840f20fc03c807700f62fac1c682590be62fa45ff858b0b122fd41c08bfc83ff047c8388468830700940168c991cad035e0c18a5b1e7a012c33582a1217e07fc06b81df20b60a7414c8195020600c47cf8e9f040220bc345868d040e1a740ae8457210a086c15a8169046e383c106421ba10a08bc15681711f5608362908f96840f060c52d81ff01ae08043358f3d03be0a8482d8d01053908060d9815c81af07fc0c18a5b1e7a012c33581ed1726391c6c98ff101ae476c8d140d79e7a012c0f681d301ae2e4c08c882f0d16436a0ffc18314b63cf433582a1217e078c0b7905b1dcd060e0ff89dd140603843d28721057e060c162820105a9060e50181ff030600140ee80e10f3a1c0c15781fd0f0e056a100c26902b507fe0208207040209fc0ee81ff0cb619d43cd8d2f041a261c69f8603165508360208207040209fc0ee81ff0cb619d43cd8d2f130e1a8a0ffc207040236e4501804103fd08061008207823228bc101c4ad0071060e0c182031fc60b143fa86aa840703843d28721140627740ad8039184a25920c1c9dd140603845228a5303061e743ba8041057e072c802860b09ba28bc4d48a3a84031fc44c241ff938e2c9480e82c11db218145af41f188a6113c22881bf022e00c20f0c2b913d1072e0f8860b0cb601040f0821712d237cc0e5895701c21e6c69781cb12c225542948fb883c307840e582170aca19cc0f880e10f3a04044ad895723362874782800683e304640f041e9889e40a20f0c15b03c20afc4df41e18b96138c0e6c60b1db1072e30582c300823b640ab84e722be27fc07087a50e4211a40ad4101820207740e58609008207340f082c31c7907860e681cb12c204040ee86091ba2010427284a5172e262c4b482bf12f2196c070866f0d4645ac32484bf1321073608081dd039601043398609039a25d432d84e5094a1a8c6f9898b0a9e3e5424c41cd8082182408081dd09da2e5c62e82c10cb61294351898b0a9e3e54474849b14dd072e1d98a771642072c4bb8a75154e32cc1d9865505ba1c645448770839718341d98b2112e107263ce80e0838b1c541a741c39ed6185c66a91910061070634f8f28837f00bc3098563041206ee2fc8acf0bf906ce2268f930236184c0898088826f00e409ac135026d06c622c85af1fa1020641d807f0106020459d8f7d1099062618e83430bae154c0a287a6826f2e3409b8c4e830b1bc4324814c8307128401c40f380d603cc19781c283032dc46a7417f82fe230447481a911e905fe47c8de312d505f632b8e1481f3182455540b383ce3cf2034c6d3007305f44738f3d030205fc0ad80b311be024c01c88e10c0605cc07c865703ba18443da8d7b1afa1d7c2a7864305f6350446e890300d105f60be8181816605cc08c84e282ff056c01c88e10b96239c2de80b311be05cc82488db091e01a2059c0b311b2024c0ad81730c224264473817f09ba237477c849311b502ce08c81728127056c46988d7030605cc07c803911c2195c04988df09ca28e48e5878f054202cc46781190c7234a446c861b0c3a16f4247817911c632bc46d40b382e61f3c6ed856102e6046482291a08127235c0c182a1007223840ad860301f2235c0c081830ce605cc04981190b7a02cc46c4181830205ca0c1c03911c2056c301817301f2195c47385cb1bde1e743b8818189d201a20bcc4a3006d02ce7fc80b282e7056c0c088df0072) (q (ReplayFast.packedGroup 6 0x207432a80a7015e13a40588063000a217415f916080c71c0c0ee80ab10ba01f403c875b1d861c0c0ee80ab10ae1c3440e807b1de2212c03187fd1dba1814430406380ea018a058c0790e1a2074000807b1b72196c778886f04163b241628057117502be3818001113200140ee80ab1b722142055c81d00ee01ec15f8228814f1d0c053882c8153038400040a780fa01dc3048ef480c7043c5b188a880af1a5c776861b227a20fa008c005000320740088001108e0a8402b901910b5015e0088001108e0a843e9805703460b0403a807900fa01ec76386e10dce3684385871f09823bc424d82d710ae212c42a82c502961eea000c05705820044423800100ea01e403b807b0cd6056c134811f04e61c1438e82d5058a0a84644829b05323acc0a58fc080af00043fd4049854240da008c0ab00ae01e403e8063002222ac0538a2b00921b846d084c503662282024c0ab0022015c03188ab09c221f4160807900ee01240b040a7915621f4160807900fa01dc22484c30093068c3f64011908e02cc0318057002222b402b887b0582184c423869d1e52012427b888d0152225a008c8470d3a018c055807900fa01dc0088131014e0b040578f2909ee226422484c303461fca057c2c109c201e403b80a901621ba40b08f29034613dc3f140a780f201f403b887f015e18247618303014e1d72098c4e1108e1a7403c807d00ee13143ae87451e5213dc098887f1de621d2098c07900fa112c03b82c1098604360d1803880230044270807900ee0b0408687610dd205840d18613108e01243ef410d80f201f47618613108e1a74794804909ee222a057c875036621e2031c0570002202c031807900fa3b0c262880503662022055c057000201e403e80af10161304031c7610e26018c02b8847000202aa057c057000202bc15e82c1130a218a057c4e700ae01e403e8077015e21ec26087610dd205840d287d6815f015c42380011d8e1b8411080ab81660a84406405780ae2072054c07d00ee18241818d05014f1d141e24057814e01e403d80a90582139c76386e10dd21c2c77880ab015e224c058887100ae22ea058c657198502be055807900f6029c0548ec70dc21c2c77887f110e102ae03c807b014e02a476386e10e163bc437287450dd2139c1608847000201d403e8077078602ac05787f110de15541908130815f219402b88908157195c74340a9814e000403e807701521fc4401880f07861d046978ec9058a211c0008deb1dda202441f866908aa462a054c0a700021ffc031870d0e3240ac0d687ca814f184c42388370d3a2e9a031c00100f201ec3ff8ef1100100464238873222621f2005c07900f63bc2000c847000208bc005807700f619ac1508f3d022a02c41678011056a2c1c60740118cd60a8479e8115016201e403e82ad00c63232005c2a1001601e403e8077184605a4646400b8022002c44280638cd601d403c8077021e0a8479e8bef1f3e22a46d440118016221403c807b05423202006c11f02b5002e005800d02d201dc03d82a1181d002e0068fe5001617cc2f685f5014e004403180a902ca20440578cad015633dc31685331a4902be2f6816b0d22059433b8ca70a663432054c00b0be6029c008800d1fca01dc6168c47187e02ac31882731839004605385f50bda17cc0068405079e01dc6238fe5185a002c12c8141015609dc60e862f188a004421c810d0881004603b81550702004441f40a78bea002c2f98259001a02a405780a70283002c031814123be08b40aa861d107d05563338f30814f10142fa85f304b2227c05386670b6617648438f4c814f20fc44f80630bea194c334861d014d02be05780a9001a002c0318fe50a5a01dc3498c2a815f05a400640a9801617cc00680630152003405786690016018c2fa85f300ee05546218531180a061c44f865282ab003403b800b00c617cc2978c051e8a34d2086c0bd1f9e3f5a057c0770016018c2f980af16d6043420c8155180a14ac053850710aa18e443c41558016018c057810d080a17d42f9825900ee059c69a90c70b9230bc6738fcf1e82055487c8196821b17cc03b852d188502be00580630be602a60b283cf0a5e14b465a40a78a0e229a006c0a70be6029c005807900ee01ec2f685f5001a2fec64b810d079e324c4088c8b0c6208b4441887109ea3c3434c8663114d0036053800b04b202a400682511ff500360b683cf001a02bc056807900ee2fa45ff8bfd17da39842c486f882db01e403b816d079e2f9c297810c82db002c20283cf1f6a176410340a980f201dc0548bf9021a14bc0b68c7a821b002c03140a9814e17d40058063015208b428384f51e1a229a054c531083e043405488730a0a3f3c43d410d909e3f3c2828856815301dc03d81fe814f01e403d8c8521fa002c1e78c830a5a018e03c807700f621f44f6885b1de21c3c382811f116d002e086806304360e3403b807d00f6305410b800b18520f745e6400b80fa086c03b80630016088c61e400b821a08bc10b806304360e340aa819300fa01dc7f58c2901521214236807d00ee0e340aa8be100f630545c880a7015e01f403b85870b5a002c60540a980c601dc03e821b042e0e347f58c29045e05545f08193187611c40544223832608c2086c22f042e018c10d819300ee01f403d8c1501a20e340678dbb021a) (ReplayFast.packedGroup 6 0x33bc7a581cf06b6030c05e80d10046389400b802d019639e40344025804a00a42f24025804a00a6335829d1b7e3cf2012c283000e42d4007835b16f60f744758023007200940f18017005a032c70c86d2804b2bfc5d98a8b02323862011d0b521522bfc1b74017832210f2009c0411ac1003e014800f00260b9c012802316f6005a011c01305ce3134011800f005201e403e8349004a0a7c14d807b0b4e0a8480680871b22212425a84a90fc9021e1738349009a0c9a03cc02505ce31340268fd2804b0b9c0118c4d004a006c03c9177210635dc05f80cf11d60a7c2d38f8306be0caa03cc02305ce313403c807d81a223ac1a2915c80f30b9c85083490aa601e2014c01305ce3134014810b00fa11ec7c94029802600a4081807c8053004c007812b00523a4417383490aa6313486085530ca206cc8398f1b21762052014c2e7009a35fa007c01300460b9c626801d004e00ac014855f03ae352c0e981d906960d24733811901a202fc06788eb03661f6413886ff0542178c007407da2ee033c09740298056009c00e802305ce31343f3802906920d1c0fb8bd5006a11ec1958073106a42d42ea8b8f01c6001412d90931d4200e4368805b9706016a014c027017e033c206835f18ea184472440238046158c01482130bfd008e85f82e70046006c880807d1c7e42847c19177027a392a03ec55500f3044c5b240738056007405a903280530b9c1a4834716ae07dc23d8fff0542001a011d0bf002f01340184013802600bc016802905e2007c6ea82f317ba0d3405f8073223a0dac00980791d3d004e0098017004601f41508087019e062c0cc83470f6e15142268910810f004c00b802300fa0a847c882810bce179400391cd000a37ec3688bb080fb313403e834706961f1c067892b0b421654050407d802e004c150802300f60d142f2407b80f60d22011cf9106d5005e7298e99002e01ec01181f9012501ee6c085a108f644fa011c07d080e110404a8e53236a004c74c807d080e456c00b8023010e0a84626868b0d1e01ec069812d0a3244fc7468d6d0a8e16b45e381b505620854350407ba36a009c041801900fe01ec0f68b3d087902560098e5300fa101c150809501a6212425484b50fb646d43f240958026394c74c8017018204b489f81f70b4e16bc85090b90f4e11dc15081151d3a066c0038152810f101c7bf8f2301a604b489f81f70b4e1e9c0f28045010d008e01180c31d29008e13980171d32394c03e80231f2611ec89f81f904f1008e8968e991ca6101c2af85a7227e04ac096803115ae079442080e4802f01f4738801300fa005c2038b7b1eae3a6401182810196314c76d90c70a0213ec82b402380260a0403e840716f63d5c0098017010e0a1c74c915b1ca60a845e291b1004600e2043cf7f0475008e1358023010d005e5bd82871d32456c72982a1012a005c0229122802f101c74c82a1003a031c00b8cd6812b2dec74c8ded0b46166c79b90ff007228d409a407d80fa3a6472980130542001c1ee8093a27e11ec2ad8f9280fb03f407880bb017a02dc8ad8e991ca6004c1508c4d03ee16842d385ad0b5e0a143d3900d217216c41408115090e0ac48c6821500f72de4043401380f601f46268e991ca6004c5bd81b103ee169c018900d022a45c203ecc4d1d32394c0098b7b03623ffc23d81af050501ee03d807180e20a0a009ceef00260a6203dc36700f601f42f0834b069203140b78f3c80fb0d9c6268d810b2a16845dc91211ffe065423d812e80f70d9c62685e50bce154c81885a121522ee4890827316f62ea44c684430da101e6335859f0bc901de89d8a5a80eb01d40d281a315c101d648481a91279018e50d83031451015e82589d6806b077c0fb82091f61004e23d85ae8023177c2f285790721000e7b5831b0226000c22891b280070c6c7878003002229242828a508023000c28184f109a20ebc18d81132365000e18d81131e06046c6a58f950636046c6a58003115212c2001c0fb23de0c6c787851b0502296c307814f04c204245eb80031a0e162c688862b228a418a006c6591cc9002e764820b1c764534691825504f2025483b400180020724054800b0e06207403b807b02b6047c409400b8016082c00680751d923ba408d8ff1002245341418113051231c43f34011801600340ef807502323aac78d400b90321c34005881c801b000440e801100c61e6c697800d0e1a01e403d865b1de221a4764820b058a015c44d40118f3634bc031800d0eb601e403e8ec3002200d404988310c26000433980750fe2077c0f291c7118e43dc77180a7074a3acc34f8ee3075202b403e807b1df20e8429c853d038a35bc6d48c5f19c2338c0098c9e814f0ea430980010ce633746a88b0081271c3440e800100f201ec32d8ef110ca082c0a482c500ae224a01ac07d00f21d6c761870d103a000403d803504fe22344668092806b01f403c875b1d861c3440e807b006a3bc4436820b229a3a1201ac7f107de3532008c00d1b720002006c75b00ea01e403e80a70aaa00444168ec3001a213c42b84f31ede439c12e8f350ff200d47e6400d8e06207403b807b0019029e41680a70e06207403b807b001a01f403c875b1d861c3440e807b109e215c778884b0ff221843fe86031db9029e381881d00ee01ec42e811f1175018e3cd8d2f0002)))) (q (q (ReplayFast.packedGroup 6 0x3ecc31d861f13ae00e44fe9035057e002411540ad85920682033ca4901c21e743ba80410c06196c69e800d1ed2046403380628157292448480a9895a27e2050cf57055e24d41584077885a3fb2033c56f05f6019a03ac61b0c3a01da02bc4d91abe2652024c6070c0a2a12023c3030ada0532006c057008e0034150866b010201247708f3d1b5a428c346815e80af028403a8619008e0034150866b1e7a3d7c0ee8057040228a4417869d01522d542478eb1168902a60f78a44814300345214075801a290c03a899500ae02840ad86030cae290450d8a45083e3fd203ac8ef008d015e0408046809f015c523400d801a079c30b80751dd6044c027811b038501d60ad800d03ce01d4053d1f5001d01d603a800e808f011c5244075808e01d407f8a4880eb011c00681e7014e01d451440a78c0a2c7c2ed8c6480eb00348d78075008e028432c87710f621ef43a880a70bb6296c5a38fa3092a250a053c6170b0a0bec2238462801b011c524800f23da003c07f864d001a2ce45a2849512810036007864d01fe00344fc8adb092a2422006c057001e1934050800d150a2684585860722ce029a006c057001e02844af86050c9a28a40068721014f176c44a82dd03520a84340893c80eb315458584ed1359011e0238075014d011e0548075143a22bc023800e81532c3c05480a11cbd02a64ef807580ea02b430180e10f4a1c840548acd015626f48dc894080eb028472f84d9015a003c03a8db90ce602c405a8433016e26cc0d98315015d02de0008a44816b0d8c0008b1b137502c60508e5f001e01d433980b104fe07940ef86131eb239b471086d68163028472f84d900ea22bc00784330c3231dc0168db6815f177c54d40ad9b7226e40548acb01c21e943908ae3237224fa03acdb9015203843d2872100ea2b2c4dc8b5319422b8a03ac0ad01c21e9439080a9016201d481580af13d902c64db84b3119102be07087a50e4232844f540ad814202ac4c98e5e8157180c57240a9930a03843ce8703001e028474281fd0152029c34180ab044a412c52340ab92e62574023896e814f029c070879d014205f48028aa48153029c742821301c21e740ee89fd04fe03bc457919b152223ca053c15b1486196c0028db903ba27f44eb8041014902864fe82c112bd025e55e81851585025682a89a481270404480402b8ac600ac1098c7921ce3fba048c1d104fd021e2e291ba8007000c0074081a0d2003a03fc5c70ba2296a03ec4151c9d01ee10290b71c5501e61348fbc80e7024404b8ec91eae3ba48f381430fc101c6254917280ab13843b840519b1e0fb2014c029001d000630e85bf0aa2180c07080551f8a03746e88dc50f46071c3c186a90de6048480f83f301d20002027c31301d900be002800f0502005a016c0351f7d00a60c48f7a804b400c16b400180023562011c0010d85005e00b80230bae154c337833f0b5a2ee47b588a918c9008e2eb8bd3018e154c2eb8fc30c1e3dac66d80f51e2a231c24540178bae154c0a2866f1ed6467c84b8af48027043c066400f806e3e4400b80130542003c5e18127004600a41408fc90d161a3c8968025175900a6009800f024e2f0c00b82a105023f24345868f225a33b4012c5e7000a3ae436840238026003c00b82a106aa049c5e1828100463f242f380e50c2e00143688ced175d008e5a085e6802f004c007807100a1004e00b800f002619bc0118553004a0a841458fb70b7615e42ba90311b1e0014003908b08ce43440648b011092032c62985f304ba04f409980d3025a063c06d82ea804b154c33790311b1e42a423390d1050626342bc90bf16f642ec0404023802619bc00b8023004a013408191ad08ce194c65d8dd4804b008c15085e68047004c737800f216a005c51a836f0516156c2db4013802617840a890b5001e0dbc00b8103009a004c2f090b5001e0a3c6c791ad2022119c3c483d90112194a009c02300260a046324013a16a003c0118017004a004c1b74025801e0a84340835b02063de2011c5e50af23cf200bc017054200942f280250046005c150866f005200b489f81f70b2e01342f382330f2e246c84b855d0b1900b6150804d0cde2dec14285e70aa647640948d8f01961602014c00f002e008c0128029023219bc2de82a11b1e46b48188005000e212459f80cb202a20d430d82c50da2056c5028fcb166d00a6026866f0052430c08e8553212d00a6026866f0226119c014829f16f63752014c66f1dc9009e0bf81cb11950096011800f004a19bc0a280271b1e00a485a804d064e046478d808300fe02dc06090bb0372086409a87d48053363c89791ad20223c6c30c8fac804f00943378023002e0a8451a8fdb0aa6185484540258046005c15090b5001e1e240128b7b0512009c57b8a7d009a30da013c0291f8e009a014c11916f601340898d4b05da00a2013cf8f05d6194a012c00f216a1e240118017054200947f0802714fa04647ae8eb704fe1272013c027005e01cc08c8c65005342d457f901107b23a7409b4025802e0a3401281fb004e00bc0eb807308ce194a012c017051a013400782a1018607d461b8d8f1e3629f2011c281002f005c3378fff053607dc5bd82830e0e00940118ad916c900960fb866f0e0e008c5b2816f14f9008e82c8182802f42d4007802505360a5c3358283009e) (q (ReplayFast.packedGroup 6 0x9601286030002072c55487f7004b010402e8ed8800300042e5803a8003009434180010122159407090bf0ce21e743ba89a901b601dc17d8d8f0ade077414180c9019501de30890bf09f60214050842f00ee0e8c79d40db8002024467980250d0603843ce87751352002426e84df0a4e03c2012c05d004a172c53f40258122003c00090bf0aca0464679800900ba038407780e90f3a1e9430884331c5a466c3908099152a2b5462882c50a060092058c92309422c5a048c00100ba42fc070879d01620024048817d200a036a048c001012242fc058800901c21e6c697879d0eb6149c26e84df01e203d459a80e5151d03d60078e2d0c2213ec284876f058a0ac41578139027e084c10884c511460e6c6d383ea81e32a0c0728b1081d32bb406e89f88163051c5b18c790195024608c8001800219c404891b51b1e42fc8f4409181220024070879d00ba159432a80e9016227043b840ef9512397a074c091001203843ce805d0aca195407484e100aa05f480288f7095a2a52074c3b30122149c004805d12f6397c06e896f01ca26ca048c001217234542a781391df203843ce86e30eea01042b2827f03ba15a43418609175623b40918094800300040488061089e159413f81dd228e19bc070879d0eea010406b89af1e1d02460008565001e0064742802d0121024e17d90d718e60022000c0e10f3a0004846860b012627e410e919a8003000407440ed808225ec76c40e982e6274c24a89d48003149c007843302b60ecc00080e5801e0d4407087a50e421e8c354804113f22cc481f8d2908d2093c1fb80e7084605dc3a388290045000602e860b01ba0024007800101ae19bc0158d9b0ab60c6485940e39cfa435c54340dd89ba397a06dd0791539024e02e846101c21e7410e90d880bb0174049820311f9024e4cb810f217e045402e8093050203240188673224e2ccc3b240c98192206a06acf070a6e3e4a064c2851a39024e08a86850aca0a0c0ee81ed03a6073c5c98dd1056e035c162866f16ae3d847ff847b1a6501762b2800f005a017408c809280bb196c007802d0d0a159400c817b019219d478181190f3a0bec02e827e8033003c0169135003204640f6827e8193003c0168565003a046413f8b931d0a25a2063cdb913b9030e6fd8edb1c7501c603880371c460d0c2a440c1892200da05bc02d000d014e0a1820b043e45442fd80530ab6095a05ac65723a502c627084dd200d02be5e18391006d02ae01684e2813f0b3c0464061805a003a019c02d0066018401c88ff158e12545644061806600b40308039015610cc2a2819d015e027c4fc40afa0561c6401c89891466259c24a91170c062d42055ca2b092a2d2a030c033005a03843ce87a50e4202ac461859d005a10cc2a2819d205627e44628061121d02ae07087a50e421e74019802d0b3a10cc2a2819d0942241481589f915ba01844c7409f892a2b7a019c56500f900b60198e6b005a01f6040815c805b00b4219869f189100ce01982811dd500ce7e1831509fa39ac23580f71dd500b6019861903b601ac18a8e6b09fa33ac019861909fa0c54867802d08d500ce7828db700660c5427e861107ca0e9c0ed806b1cd6194403e8dd6806736dc30881db008a0c5427e83e50bea17cc8678e6b0c9e114c44e8bdf03aa0464022809f1b8202e4019407da19a01f41cc40978ca22f72031c4f3001101460028de71c6d013e30191a4808f206c560400d81aa3e8a004c9fd00120a84007800d23c2011a006c00d0012043c150800f1e7a19ac0668017008f290c004800d008e013c79e81e50cd6043c0068f690c2602246e48f9f22a227aa027c00d0012159433581191e7a0a8408a902d00c609cc0278e471c4a336489084e3058a060415f89d6808f00242b2800d058e0ae4023866b02320a84816806304e6013c66c84e30301011e0068009023219ac1508a2900a2011c80c84e2808f002404b8f3d03ba0ae432b87b30f621de43a880471435025e2b2860316b101462808619013a270c02890271bb5021e309820b1d9201cc594823880cf129c01c40638c16180c552404980e6348a004ca49001201246dc8a42809300245248049000a290a024c009009e012452480e10f4a1c843d186a90f3a1c0c02081dd00c627f46fc9131057e0b144ef822503fa0abc521808f1599018e004800f001a18445808f590866290c2aa8b0318d60c5c7e1812503e60042024c00f149203843d287210f3634bc0068a71154621645528df90aaa0014581811514ca00bc54c80d72086021c06e8aa1058a01247168ad48013292407087a50e421e74020800d0012013c4fe800f023204546fc8a2901f2286c3088f59160238b44eb800d226227ac1628ad48013292402080e10f3a002400681dd07de019c0ee8613001a2924070879b1a5e1e743a7870d0eea010408c914d0156025c163864b00c631b2033c00d163a046407c8b388013159452480e10f3a1dd4020800d001e00242a88cf51ba215ac033860116b20bec6038b008013003452480e10f3a010400488b316b619bc2ad865300ce184c08a802d006a2ce407c8b1d0a022c0404e813d00a22e8c03d81b480cf2b943d287210f3a1c0c0278aa51bf2182c89882bf209a2b32004ca490cb6003c1a8800d01c21e9439087a30d521e74381804102ae180c69e8067009e) (ReplayFast.packedGroup 6 0x2200cc6130ac64794104807b23310056308809906122b52005c65323ce4544853915104162d3a002c83521921212000c001096600e2000c0010016292c0028db903ba01040ad89d90cb6000452580a513fd002e007800b02b600140f181eb1b721954070879d0f3634bc00a8019103e27344f18e210c0e0aec4fc877101ba13a4004805113ed006607087a50e42056c6dc8019005e031c84089f0803303843cd8d2f0f461aa4020908f0c3a40fc4e54015801e002c00281e303d642fc71080390152003c00281e303d642fc71080e10f461aa43ce87030082056c0ee8db90aaa023c581908c8017000400a8963001600e200ac0010cb6280401c800f0582068c02080e11da21c6c3ce87a50f3e0b144f78721055e0b741328015005a28b40ad8059222d00560ab80010caa09fc50f8da900da478c4ed400b82323cb2000c0010016006400a865108a2113c00e827f0c26077c00f81ba802b0054304801900161594339804101c21e743ba811904fe07742b48f130ade153c17d8f0f00363c540de83110bbe32a200dc0190232002c140827e802b006c2e586030016007413f81dd01c21e743ba85690a9e00640008613002a114422781bb037e007e0418fbe802b006c30185cb0016007413f81dd01c21e743ba856f05f600544c08abb09b211ac00c401d8232006200ac00b003219cc00081b30036184c105801515a6007458a80e10f4a1a7c16c8ea3133d007600d865b0039005632f8015003b000430980191eb2082c005900b1fe23ba400e88cd00e607c40248143037e478c0258dd51aa9007600c800b04fe31c40ee91851a7900560008613003219cc764869f1dd20b1400a8ea300ae04e483380088037002c00c8001036602c200cc2030032002c50c40198016006400d8001217e013c070879b1a5e1e743ba8041010d006e00d81e113f1006e00c800101c21e7432a879f00be002408a800f0016013c3ba80410c263da400d85871fee3c4c17d81dd021e106c3f091d905f2032a00dc01901c219543cf805f001228bc00081151ed2043c78080351ba90066005804f01c21e743ba879f0082000432a827f03ba15a4789854f03ca077c00c805f0ee2002427689a7100e0f5a00cc00b04fe00040f28019009e0104070879d0eea07742b4854f1e26242c337858080330104005804f01c21e743ba827f03ba15a42a78f13000207940ef80d70cde42cc4c1400b801e00b400080e10f3a1dd433980190016006c17d824d190e254200dc5650bbe006c00e84f9086638c200ec02d0b39006e87c801b0d3e0f2c1c7401b88660e4c03586ec80170004007802d067a002c30c8f5903be01948d8400b800218647ac800f067a006400d809704be0074140800a803b000430c8f59001e0cf400c801b006204ac04b825f0ce20a04129829f018606648b6401b8c32079404d83191a46094c8c6823902b200fc3cc8e9505a245bc06a4019800218647ac800f005a19bc2ad813d0ca600d400c801d0036007c0f2809b1dae0c6422f918d02b200fc3cc8e951e0e01c200ec001001e18647ac866f0ab6194c01a8019005a448c00e8d71086613e41d38f20803b19bc2ad8653000218643398b01003a3b248a8809f1dd1007600086190ce62c040078f590cde156c32980350032146c004844501c212f401940199566246a000c01d004a05ec07087a30d52000481f815a800303843d287210f461aa400e81cb0a4e00641d9800f06a205ec012800100ba01dc01c815b1a5209a4310861f0356108c0568747102e008a012c01d0396009c004803b1df2009201dc0250ce6003c0168906804f009402e856500c203a2012c01d0396149c00c401d80ba19cc32a800f004a009c29380e10f3a1e9451c8721003a274401684e30ee232843008b0112f50076013852702f6003c02e856515da00740558ed8804f273400c805d004a0b1c0bd8def0f4a1c8416a800f005a274c25690ae804b00044e5401d80ba072c53980e114d628e43ce40198032046407087a50e421e8c354879d02f600744fc80f913ed00760bd815b001e0d4400e89d1207e34a4598846907ee039c211824f02ee1d1c4138022803b000407c89d317b62cc200cc02500ba15940078027003200b400e827f172607740e9803b00aa1824021405581c21e743ba80410caa15bc17d8f0300aa0022021c0010c02182c5d585f914c2186c021403b801e009c01685650076182404a403b8caa017402080e10f3e1e743ba8027001e00b413f81dd0ade024c4ad4027804e255c013800112a601dc4aa402781c21e74000803b004e466c27589e900ef03843d28721058e2cc40ad4027804e01dc27589d280ef000401d80e10f3e1e7402e85650caa02d43b88a6701c21e6c69780431f72186c2818c91151100ee070879d000227e4275803b14be43ac53c403b808201740e64027804e017445780ec804f002402e856501d20024270800101c21e743cf805d233602d40048a6701c21e94390879b1a5e1e7438680410276010c38d8fb91bf20aa47788403048a067c0d3827d10be1bf2012c041000201742b281cb14e627b4013871a800300040e5802509c600ec03b897509da018454340778002072c01284e30d0603843cf805d0caa01dc004806101c500ee27184e509b6139c004803b00ef07a408881170ce22c4a01dc06112d9))) (q (q (ReplayFast.packedGroup 6 0x2d405480211d060dfc01b913900e61512008c00f0c222c0421980991c5a3d6400a8e070022177c020809d00323e1c5d180f30a7a011c7214041813e445403d861d0c6e1e34697908f004d00460078611160210cc2aa83172136470c5818c6b024a43e4008403f805600ea018c66f0f0a0fba015c611001100a601984e9004500968dc8038803b056c00e8605006500763018001012a079c053400b803a3ba40058d23020a012c012400b803a002a012cee90416402c7f886131eb21f8410f90db011a3c22005cee90416402c3098f59020a3aac02280310fc200ac86d866f0015008603180a907c9007e00f80210c9a003a010c003003f11340d986710236007c0898f93009e1f8200fce471e79006e0fe8074802b005427f84fb0a02006c304860500023dac2aa8085003e010c0f38a63021e082473f817880371404019401589f613fc00d801513f2019c035401b89f61a3c00484ff13da019c0204015858e0054010805709fe006c32c8022803713646a1802509b21eac6978d430c8a006a00ac4fb002a015a010c68f001200ec15c84ff13f21a3c00484fb00ce01ac15c89ec803713643478d470d36186c89b40078012183c0034009807a013400d82b1058a002408c802309ba19647ac8007007a00845cd8029010e155463c8e0100a61a7c5ee8d9f00da02841d191c3018100a608c80230cb2002426e801b05620b1401e8007003a3d64010807b1a9d008603286070f563fa469789fb1dda00a404f401b8012046401184dd0cb20074003803d0272008400d9045001e0c340458583013e01ec0ee803f057e2e7c0ad403f80ca24bc4fd402182863d640ba80068037050c7ac80070036003c4548cfe8037050c0048f59022a008200ac50500a1001e01c8007023201442538022800f00fc00a86110036050c85f84fb0d16001c0b180a306ea10dc050403f89f60054308801b027e01743458163007e151a00ac0091eb20054034801b006604e40a184df022a02242fb80210c36411434a802e802b00f402680b7004e007403d800100123d6401e860b0cae008c26e8d4f058a003c219801480d3006c1cd805d007a0004305865702720464011804d09ba3512010c0310426434c2fe84110041006e85f805d09f6007463c80690d22006c29e90bd234e3e3405f8ea500fe2f7200dc01d00d201c415a82b104b631e485f8545036e06d400d807f8ac2032a00dc01d056a37c405e801b056231e485f8283001e032c6b182891fe6363c705407189f6354c744406989f60ad4158868b00d244642a1854715e210c40074069a17e0ac415a825b003a31e43458069036a104c29d81b700e2193c797832d1a4e02ba038c5eb0ca60a248a4406989f605c48d3820c80bb13ec038809318f242fc065404d857e009a01fc3751d4900f600e802c801301c4004401b809a00fc0574009a17e015c348801b00fe31e4049800900ba0ac415a803104b64272004c057012e024c63c801d001202b429e80a902e2469c01e8d210062040c4448068812f194441080ac80ff01fc04b80b08037015c05d801b012e02c40568417232d02ee10882b48037015c0498c79017605c48d38d2100620ad400d805d0206374c056803901d617d484b82890da502ee02b80bb0162063471740bb80ae024c63c80c30176045469080311ce6006c02e85f51f26148a061c0d303160ac2049c06f012602b2029c04d0096160a00ec053217e3ba40a18ec9003a184c87882cd00961f8486d866f0186002a029c05300ae0702029cee900a21414029875f0f863b2441e82c50c361a6a029c13909820e6c3098052816301c402b80b08187027430c810f022a403c0188cf9000d02f606780bf018a3d9205ac4b908bd002626980088163135400440ad89ae0022054c3a90011025e1d6800881270ebc004407f8a2a0022039c517001101c60a3800880df116c004405d88ba002202bc4f50011011e04b897e806f02f409940258cc2027a006c0ad012601cc006844f001e2d5c83e400d80e601c40568093089e00947578513001a41d413d8f88804b02b401980ad00e2003402b80730126113c83a803700fe027c30e86610d0613b4012806f083a2adc6cc8af30f1e1e44281850d0a1e1d0c39c87811da616441cd824b008e0bec1bc83c101523f52023c44f20ea4752006c09f00021544056809300e601c426c80570c3a02c40238037129e0032023c44f00ba0b147878ffd0616011a058c0ad00ae00040398093089e027c0388f0f05f62d34493850308322e245c5400d965a000404f8037001a140c71a405da30a1dca02bc05709da0172056c06100e70164275802280e301cc038869f0b6902ae44a80388003000452b4075800201d2001c001000502a600080de814b000406c406f800201ba04fc00114b5026e0008240812b00047e54093800226aa048c0011311023e000835c810f00048c1408580022ac2041c001161901ee00086d080ef0004557407380022712038c001164501b60008b5080d70004575406580022bba02fc001151901760008b2e80b300044b340578002272202ac00112f901460008a50809f0004424404980022a5a021c00116b901060008ac6807700044f9403380022892017c001147d00b600089e0804f00045024025800226d2011c0011465007e0008b42803b0ab47f2401b9fba) (ReplayFast.packedGroup 4 0x164778000800714242828a3680030014001800700160034000400b8036001c005400d8036020a000c08f0002195c00686890e42004402a8015004d004600d802700020064008401b80c20012005c0270016016401d80910106000432b800d0d121c84012401980ee023c000807b00b20b1432b82c7007600cc15781fd044d005603d80aa8023056c00686571736009a004c0b91779001e08c800582b6008c0028059004e001400680070016002432c8b9b0059002616282b102720014006801d0cb220ac01c4007803a3b7438c809b0582043416b4005800e00f40138005057200ea002c005005200440138007007a056c00e8023022a00e432c87710f7a00ec027908f013e1254004802e8023009c003803d000a0074024805f014a01ec32c8f0a80133c2401a9122800f009c0ad8009000e183c601801117360b1c01d4011800a00a2004c009000a056c01d82bf003a420438c870d00521dc431e864100f2006c1534005801e00fc015815b003a18447ac8b01086638b404c80110062005406580051ac639546d740058056184400e815b007e00447ac800f160210cc0188f09027a083c0da80190686001423c8544803309cc03d843300721514489805a802b003c3088433013238b4784813d0ab619bc8b18629036a041c55681450686)) (q (ReplayFast.packedGroup 3 0x3c3358005019a365c85280170bb236945fb8b991b921e146ea8d91067e01bc1c990010006414c8288008802300040408011000242a4006882f0d163d7c758815c80230004006800f0cd6004400991e12035004e006903680230204000400d8002003c00f864d00f9002e000815b000a002c52580071e7a077487680811499002e000800513fe056c00780070166193413989d9207a138c5b88b9a800f00040408001058a19ac14d829900023d4c003800f000a057400f8e39025604b479e868b0d1a45c47a881cf1e96409c068804b1b4a032c02382371f4205a471740078002003c335801723c2193414180131a01) (ReplayFast.packedGroup 1 0x20a84000800f000643d42ec8f3d000e00e4005800d02b6077407f84a7201228b2001c00100223cf4025810f0072))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23966 : (runProg 6 (evenMask 217) (s23966,get4 s23966 0) p23966).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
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
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h44 h63 h64 h74 h76 h84 h90 h91 h94 h96 h108 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u27 := (R u91 Z1341 91)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s23966 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4071 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1046 u53 53),(R (R (R Z5121 u20 20) u84 84) u96 96),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1996 7),Z6940,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2772⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4458 u96 96) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u90 (R u74 Z1328 74) 90),(R Z5255 u120 120),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨Z2234,(R Z7333 u28 28),Z2234,Z2234⟩,(R (R Z3123 u108 108) u122 122)⟩,⟨⟨(R u1 Z398 1),(R Z4817 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1726,(R Z5695 u120 120),Z1726,Z1726⟩,⟨(R u126 Z2394 126),(R Z7743 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3524⟩,⟨⟨(R u7 Z722 7),Z4968,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1850,Z6725,Z1850,Z1850⟩,(R Z2610 u122 122),Z3787⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4142 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1088,(R (R Z5143 u20 20) u84 84),Z1088,Z1088⟩,⟨Z2047,(R Z6993 u28 28),Z2047,Z2047⟩,(R u63 Z2834 63)⟩,⟨⟨Z295,Z4595,Z295,Z295⟩,⟨(R u91 (R u90 Z1424 90) 91),Z5285,(R u91 (R u90 Z1424 90) 91),(R u91 (R u90 Z1424 90) 91)⟩,⟨(R u44 Z2252 44),Z7439,(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3318⟩,⟨⟨Z500,(R Z4853 u76 76),Z500,Z500⟩,⟨Z1757,Z5732,Z1757,Z1757⟩,⟨(R Z2451 u127 127),Z7825,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3619⟩,⟨⟨Z764,Z5004,Z764,Z764⟩,⟨Z1899,(R Z6808 u28 28),Z1899,Z1899⟩,Z2649,Z3861⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4178 u20 20) u84 84) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1135 7),(R (R Z5165 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2081 u120 120),Z7029,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u57 Z2937 57)⟩,⟨⟨(R u71 Z324 71),(R Z4734 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u62 Z1516 62),Z5542,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2319 u61 61),(R Z7578 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3380⟩,⟨⟨Z629,(R (R Z4880 u76 76) u120 120),Z629,Z629⟩,⟨Z1797,Z5781,Z1797,Z1797⟩,Z2500,Z3671⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z5036,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1947,Z6854,Z1947,Z1947⟩,Z2668,Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4243 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1174 71),Z5224,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,Z7241,Z2136,Z2136⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u1 Z1663 1),(R Z5625 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2358 62),Z7667,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3451⟩,⟨⟨Z676,(R (R Z4914 u20 20) u84 84),Z676,Z676⟩,⟨(R u44 Z1827 44),Z5855,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u121 (R u117 Z2550 117) 121),Z3741⟩,⟨⟨Z897,(R (R Z5071 u20 20) u84 84),Z897,Z897⟩,⟨Z1968,Z6911,Z1968,Z1968⟩,(R (R Z2715 u84 84) u120 120),(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4087,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1056 117),(R (R Z5128 u20 20) u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2012 71),(R Z6961 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u62 Z2789 62)⟩,⟨⟨Z267,Z4488,Z267,Z267⟩,⟨(R u91 Z1374 91),Z5262,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2239 u108 108),(R Z7343 u28 28),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z424 65),(R (R Z4830 u76 76) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1739,(R Z5705 u120 120),Z1739,Z1739⟩,⟨(R u63 Z2413 63),(R Z7752 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3550⟩,⟨⟨(R u71 Z736 71),Z4977,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1857,Z6759,Z1857,Z1857⟩,Z2620,Z3823⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4149 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1101,(R (R Z5149 u20 20) u84 84),Z1101,Z1101⟩,⟨Z2055,Z7003,Z2055,Z2055⟩,(R u117 Z2864 117)⟩,⟨⟨(R u7 Z307 7),Z4614,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R Z1470 u61 61),(R Z5295 u120 120),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u44 Z2256 44),(R Z7451 u28 28),(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3335⟩,⟨⟨(R Z519 u27 27),(R Z4861 u76 76),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1761,Z5741,Z1761,Z1761⟩,(R u44 Z2455 44),Z3635⟩,⟨⟨Z774,(R Z5009 u120 120),Z774,Z774⟩,⟨(R u117 Z1905 117),(R Z6829 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2656,Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4184 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1143 7),(R (R Z5170 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),Z7191,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z328 71),(R Z4743 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u63 Z1563 63),Z5557,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2332,(R Z7590 u28 28),Z2332,Z2332⟩,Z3386⟩,⟨⟨Z641,(R (R Z4886 u76 76) u120 120),Z641,Z641⟩,⟨Z1814,(R Z5799 u120 120),Z1814,Z1814⟩,Z2504,Z3690⟩,⟨⟨(R u1 Z817 1),(R Z5054 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1951,Z6861,Z1951,Z1951⟩,Z2674,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4383,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1197,Z5233,Z1197,Z1197⟩,⟨(R u74 Z2180 74),(R Z7255 u28 28),(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z344 7),(R (R Z4771 u76 76) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u65 Z1692 65),(R Z5633 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2365 62),(R Z7695 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3458⟩,⟨⟨(R u74 Z683 74),Z4923,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1831,Z6057,Z1831,Z1831⟩,Z2582,Z3754⟩,⟨⟨Z909,(R (R Z5105 u20 20) u84 84),Z909,Z909⟩,⟨Z1973,Z6919,Z1973,Z1973⟩,(R u117 Z2746 117),(R Z4018 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4122 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1064 117),(R (R Z5132 u20 20) u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2019 71),Z6973,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 (R u117 Z2806 117) 126)⟩,⟨⟨Z287,Z4531,Z287,Z287⟩,⟨(R u91 Z1384 91),Z5269,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2244 44),Z7381,(R u44 Z2244 44),(R u44 Z2244 44)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u74 Z473 74),(R (R Z4836 u76 76) u96 96),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1744,(R Z5714 u120 120),Z1744,Z1744⟩,⟨Z2423,(R Z7767 u28 28),Z2423,Z2423⟩,Z3595⟩,⟨⟨(R u71 Z745 71),(R Z4983 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1866 u108 108),(R Z6783 u28 28),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2638,Z3828⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4159 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,(R (R (R Z5154 u20 20) u84 84) u120 120),Z1114,Z1114⟩,⟨Z2061,Z7010,Z2061,Z2061⟩,Z2888⟩,⟨⟨(R u7 Z314 7),(R Z4639 u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R Z5310 u120 120),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R u44 Z2260 44),Z7472,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3353⟩,⟨⟨Z551,(R Z4868 u76 76),Z551,Z551⟩,⟨Z1765,Z5754,Z1765,Z1765⟩,Z2463,Z3645⟩,⟨⟨Z782,Z5016,Z782,Z782⟩,⟨Z1919,Z6834,Z1919,Z1919⟩,Z2660,Z3876⟩⟩,⟨⟨⟨Z88,Z4215,Z88,Z88⟩,⟨(R u71 Z1158 71),(R (R Z5176 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2117 121),Z7203,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5588 u96 96),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R Z2342 u125 125),(R Z7595 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3425⟩,⟨⟨Z649,(R (R Z4901 u76 76) u120 120),Z649,Z649⟩,⟨Z1818,(R Z5814 u120 120),Z1818,Z1818⟩,(R u57 Z2509 57),Z3710⟩,⟨⟨(R u65 Z843 65),(R (R Z5062 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1955,Z6867,Z1955,Z1955⟩,Z2683,(R Z3982 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4411 u120 120),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5239 u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u44 Z2196 44),Z7267,(R u44 Z2196 44),(R u44 Z2196 44)⟩,(R u121 (R u91 Z3060 91) 121)⟩,⟨⟨(R u71 Z364 71),(R Z4775 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u65 Z1700 65),Z5661,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2380 126),Z7710,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3498⟩,⟨⟨(R Z702 u94 94),Z4928,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u44 Z1835 44),(R Z6493 u28 28),(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2589,Z3763⟩,⟨⟨(R (R Z938 u20 20) u27 27),(R (R Z5110 u20 20) u84 84),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u7 Z1981 7),Z6923,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u117 Z2758 117),(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4135 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1077,(R (R Z5138 u20 20) u84 84),Z1077,Z1077⟩,⟨Z2030,Z6980,Z2030,Z2030⟩,(R u126 Z2818 126)⟩,⟨⟨Z291,Z4567,Z291,Z291⟩,⟨(R u91 (R Z1389 u89 89) 91),Z5277,(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨(R u44 Z2248 44),Z7409,(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R Z4847 u76 76),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1751,Z5725,Z1751,Z1751⟩,⟨Z2434,Z7800,Z2434,Z2434⟩,Z3615⟩,⟨⟨(R u71 Z751 71),(R Z4989 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1870 u108 108),Z6794,(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2644,Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4166 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1127 u94 94),(R (R Z5159 u20 20) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2077 u120 120),Z7021,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R Z2902 u64 64)⟩,⟨⟨(R u71 Z319 71),Z4665,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u62 Z1504 62),(R Z5515 u96 96),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2295,(R Z7491 u28 28),Z2295,Z2295⟩,Z3372⟩,⟨⟨Z599,(R (R Z4873 u76 76) u120 120),Z599,Z599⟩,⟨Z1790,(R Z5765 u120 120),Z1790,Z1790⟩,Z2488,Z3654⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z5030,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1931,(R Z6841 u28 28),Z1931,Z1931⟩,Z2664,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4224,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5184 u20 20) u84 84) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2125 121),(R Z7217 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1630 u64 64),(R Z5615 u96 96),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2348,Z7615,Z2348,Z2348⟩,Z3441⟩,⟨⟨Z654,(R (R Z4909 u20 20) u84 84),Z654,Z654⟩,⟨(R u44 Z1823 44),(R Z5825 u120 120),(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u121 Z2542 121),Z3733⟩,⟨⟨(R u65 Z856 65),(R (R Z5066 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1962,Z6905,Z1962,Z1962⟩,Z2700,(R Z4002 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4435 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R Z5244 u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2228,Z7278,Z2228,Z2228⟩,(R (R Z3118 u108 108) u122 122)⟩,⟨⟨(R u71 Z368 71),(R (R Z4781 u76 76) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1706,Z5673,Z1706,Z1706⟩,⟨(R u126 Z2388 126),Z7730,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3506⟩,⟨⟨(R u7 Z714 7),Z4932,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1841,Z6717,Z1841,Z1841⟩,Z2602,Z3780⟩,⟨⟨(R u91 Z961 91),(R (R (R Z5117 u20 20) u84 84) u96 96),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u7 Z1990 7),Z6927,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u117 Z2767 117) u125 125),(R Z4042 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4079,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1047 u53 53),(R (R (R Z5122 u20 20) u84 84) u96 96),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u7 Z1997 7),Z6944,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 Z2783 62)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4459 u96 96) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z5258,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R Z2236 u108 108),Z7338,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4826 u76 76) u96 96),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1729,Z5696,Z1729,Z1729⟩,⟨Z2401,(R Z7746 u28 28),Z2401,Z2401⟩,Z3528⟩,⟨⟨(R u7 Z723 7),Z4969,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1851,Z6753,Z1851,Z1851⟩,(R Z2611 u122 122),Z3789⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4143 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1090,(R (R (R Z5145 u20 20) u84 84) u120 120),Z1090,Z1090⟩,⟨Z2052,(R Z6995 u28 28),Z2052,Z2052⟩,(R u63 Z2843 63)⟩,⟨⟨Z296,Z4602,Z296,Z296⟩,⟨Z1447,Z5286,Z1447,Z1447⟩,⟨(R u44 Z2253 44),Z7442,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3326⟩,⟨⟨(R Z514 u27 27),(R (R Z4856 u76 76) u120 120),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1758,Z5736,Z1758,Z1758⟩,⟨(R Z2452 u127 127),Z7846,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3620⟩,⟨⟨Z770,Z5005,Z770,Z770⟩,⟨(R u117 Z1900 117),Z6811,(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2651,Z3862⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4180 u20 20) u84 84) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1137 7),(R (R Z5166 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2082 u120 120),Z7030,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z325 71),(R Z4737 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u62 Z1520 62),Z5543,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2320 u61 61),Z7579,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3382⟩,⟨⟨Z631,(R Z4881 u76 76),Z631,Z631⟩,⟨Z1799,(R Z5786 u120 120),Z1799,Z1799⟩,(R Z2501 u108 108),Z3672⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5037,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1948,Z6856,Z1948,Z1948⟩,Z2669,Z3885⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4371 u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1175 71),Z5225,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2161 u10 10),Z7246,(R Z2161 u10 10),(R Z2161 u10 10)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u1 Z1666 1),(R Z5626 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2360 62),Z7673,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3452⟩,⟨⟨(R u74 Z679 74),(R (R Z4915 u20 20) u84 84),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1828,(R Z5860 u120 120),Z1828,Z1828⟩,(R u121 (R u117 Z2551 117) 121),Z3750⟩,⟨⟨(R u90 Z899 90),(R (R (R Z5102 u20 20) u84 84) u96 96),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1969,Z6912,Z1969,Z1969⟩,(R Z2716 u84 84),(R Z4011 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4091,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1058 117),(R (R Z5129 u20 20) u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2013 71),Z6965,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u62 Z2790 62)⟩,⟨⟨Z268,Z4515,Z268,Z268⟩,⟨(R u91 Z1375 91),(R Z5265 u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2240 u108 108),Z7350,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u65 Z428 65),(R (R Z4832 u76 76) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1740,Z5709,Z1740,Z1740⟩,⟨(R u63 Z2415 63),(R Z7754 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3589⟩,⟨⟨(R u71 Z739 71),(R Z4980 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1860,Z6761,Z1860,Z1860⟩,Z2632,Z3825⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4150 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1102,(R (R Z5150 u20 20) u84 84),Z1102,Z1102⟩,⟨Z2056,Z7004,Z2056,Z2056⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u7 Z308 7),Z4623,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1471 u61 61),Z5296,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u44 Z2257 44),(R Z7452 u28 28),(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3341⟩,⟨⟨(R u91 Z535 91),(R Z4862 u76 76),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1762,(R Z5744 u120 120),Z1762,Z1762⟩,Z2458,Z3641⟩,⟨⟨Z775,Z5010,Z775,Z775⟩,⟨(R u117 Z1909 117),Z6830,(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z2657,Z3873⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4199,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u7 Z1146 7),(R (R Z5172 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2095 57),(R Z7192 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z329 71),(R Z4745 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1574 u27 27),Z5560,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2334,(R Z7591 u28 28),Z2334,Z2334⟩,Z3388⟩,⟨⟨Z644,(R Z4887 u76 76),Z644,Z644⟩,⟨Z1815,Z5800,Z1815,Z1815⟩,(R Z2505 u108 108),Z3691⟩,⟨⟨(R u1 Z823 1),(R (R Z5059 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1952,Z6863,Z1952,Z1952⟩,Z2677,(R Z3975 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4387,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1202,(R Z5236 u96 96),Z1202,Z1202⟩,⟨(R (R Z2183 u108 108) u122 122),Z7263,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R u71 Z361 71),(R Z4772 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u65 Z1694 65),(R Z5636 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2367 62),Z7698,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3469⟩,⟨⟨Z687,(R Z4924 u96 96),Z687,Z687⟩,⟨(R u44 Z1832 44),Z6097,(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2584,Z3756⟩,⟨⟨(R u90 Z910 90),(R (R Z5107 u20 20) u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1974,Z6920,Z1974,Z1974⟩,(R u117 Z2752 117),(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4123 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1067 117),(R (R Z5133 u20 20) u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2021 71),Z6975,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨Z288,(R Z4543 u120 120),Z288,Z288⟩,⟨(R u91 Z1386 91),Z5271,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u44 Z2245 44),Z7389,(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R Z4839 u76 76),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1746,Z5715,Z1746,Z1746⟩,⟨Z2428,(R Z7768 u28 28),Z2428,Z2428⟩,Z3596⟩,⟨⟨(R u71 Z746 71),(R Z4984 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1867,Z6786,Z1867,Z1867⟩,Z2640,Z3829⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4161 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1123 u94 94),(R (R Z5155 u20 20) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2067,Z7016,Z2067,Z2067⟩,Z2897⟩,⟨⟨(R u7 Z315 7),(R Z4640 u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5510 u96 96),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u44 Z2261 44),Z7481,(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3355⟩,⟨⟨(R u44 Z553 44),(R Z4869 u76 76),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1773,Z5756,Z1773,Z1773⟩,(R u44 Z2472 44),Z3647⟩,⟨⟨Z783,(R Z5018 u120 120),Z783,Z783⟩,⟨Z1924,Z6836,Z1924,Z1924⟩,Z2661,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4218,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5178 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2119 121),Z7204,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z333 71),(R (R (R (R Z4755 u20 20) u76 76) u84 84) u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1614,(R Z5599 u96 96),Z1614,Z1614⟩,⟨(R Z2344 u125 125),(R Z7596 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3427⟩,⟨⟨Z650,(R (R Z4904 u20 20) u84 84),Z650,Z650⟩,⟨Z1819,Z5817,Z1819,Z1819⟩,(R u121 Z2535 121),Z3713⟩,⟨⟨(R u65 Z847 65),(R (R Z5063 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1956,Z6875,Z1956,Z1956⟩,(R Z2691 u20 20),(R Z3983 u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4427 u96 96),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z5240 u96 96),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R u44 Z2198 44),Z7272,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3071⟩,⟨⟨(R u71 Z365 71),(R Z4776 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u65 Z1701 65),Z5663,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2382 126),Z7713,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3501⟩,⟨⟨(R u7 Z707 7),Z4929,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u44 Z1836 44),Z6525,(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z2596,Z3775⟩,⟨⟨(R Z940 u20 20),(R (R Z5113 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1984 7),Z6924,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u117 Z2761 117),(R Z4027 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4138 u20 20) u84 84) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1079,(R (R Z5140 u20 20) u84 84),Z1079,Z1079⟩,⟨Z2036,Z6981,Z2036,Z2036⟩,Z2825⟩,⟨⟨Z292,(R Z4579 u120 120),Z292,Z292⟩,⟨(R u91 (R Z1390 u89 89) 91),Z5278,(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨(R u44 Z2249 44),(R Z7413 u28 28),(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R Z4849 u76 76),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1752,Z5727,Z1752,Z1752⟩,⟨(R Z2448 u127 127),Z7801,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3616⟩,⟨⟨Z754,Z5000,Z754,Z754⟩,⟨Z1871,Z6795,Z1871,Z1871⟩,Z2645,Z3858⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4168 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1128 u94 94),(R (R Z5160 u20 20) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2078,Z7024,Z2078,Z2078⟩,(R Z2904 u64 64)⟩,⟨⟨(R u71 Z320 71),(R Z4683 u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u62 Z1509 62),(R Z5519 u96 96),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2310,Z7510,Z2310,Z2310⟩,Z3373⟩,⟨⟨Z609,(R Z4874 u76 76),Z609,Z609⟩,⟨Z1792,Z5769,Z1792,Z1792⟩,Z2489,Z3661⟩,⟨⟨(R Z806 u76 76),Z5031,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1937,(R Z6843 u28 28),Z1937,Z1937⟩,Z2665,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4227,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5185 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2126 121),Z7220,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4759 u20 20) u76 76) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5617 u96 96),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u62 Z2351 62),Z7616,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3443⟩,⟨⟨Z660,(R (R Z4910 u20 20) u84 84),Z660,Z660⟩,⟨Z1824,(R Z5829 u120 120),Z1824,Z1824⟩,(R u121 (R u117 Z2544 117) 121),Z3735⟩,⟨⟨(R Z859 u89 89),(R (R Z5067 u20 20) u84 84),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1963,Z6906,Z1963,Z1963⟩,Z2706,(R Z4004 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4439 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z5245 u96 96),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2230,Z7302,Z2230,Z2230⟩,(R Z3119 u122 122)⟩,⟨⟨(R u71 Z369 71),(R Z4782 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1712,Z5678,Z1712,Z1712⟩,⟨(R u126 Z2390 126),(R Z7739 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3517⟩,⟨⟨(R u7 Z716 7),(R Z4934 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1845,Z6719,Z1845,Z1845⟩,Z2605,Z3782⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5118 u20 20) u84 84) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1992 7),Z6929,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R u117 Z2769 117) u125 125),(R (R Z4051 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4083,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u117 Z1053 117),(R (R (R Z5125 u20 20) u84 84) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2007 71),Z6945,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u62 Z2786 62)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4478,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u91 Z1372 91),Z5260,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2237 u108 108),Z7340,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z4828 u76 76) u96 96),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1734,(R Z5699 u120 120),Z1734,Z1734⟩,⟨(R u63 Z2404 63),(R Z7749 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3531⟩,⟨⟨(R u7 Z725 7),Z4970,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1854,(R Z6754 u28 28),Z1854,Z1854⟩,(R Z2612 u122 122),Z3799⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4144 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1098,(R (R Z5146 u20 20) u84 84),Z1098,Z1098⟩,⟨Z2053,(R Z6996 u28 28),Z2053,Z2053⟩,(R Z2848 u53 53)⟩,⟨⟨Z298,(R Z4610 u120 120),Z298,Z298⟩,⟨Z1461,(R Z5289 u120 120),Z1461,Z1461⟩,⟨(R u44 Z2254 44),Z7443,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3328⟩,⟨⟨Z515,(R Z4857 u76 76),Z515,Z515⟩,⟨Z1759,Z5738,Z1759,Z1759⟩,⟨(R Z2453 u127 127),Z7847,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3632⟩,⟨⟨Z771,Z5006,Z771,Z771⟩,⟨Z1902,Z6813,Z1902,Z1902⟩,Z2652,Z3864⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4182 u20 20) u84 84),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u7 Z1139 7),(R (R Z5167 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,Z7034,Z2083,Z2083⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z326 71),(R (R Z4738 u76 76) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1553,Z5546,Z1553,Z1553⟩,⟨(R Z2321 u61 61),(R Z7588 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3384⟩,⟨⟨Z632,(R Z4883 u76 76),Z632,Z632⟩,⟨Z1808,(R Z5793 u120 120),Z1808,Z1808⟩,(R Z2502 u108 108),Z3675⟩,⟨⟨Z811,Z5040,Z811,Z811⟩,⟨Z1949,Z6858,Z1949,Z1949⟩,Z2671,Z3886⟩⟩,⟨⟨⟨Z163,Z4379,Z163,Z163⟩,⟨Z1182,Z5227,Z1182,Z1182⟩,⟨(R u74 Z2169 74),(R Z7250 u28 28),(R u74 Z2169 74),(R u74 Z2169 74)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z342 7),(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u1 Z1672 1),(R (R Z5629 u96 96) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2362 62),(R Z7689 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3455⟩,⟨⟨Z680,(R (R Z4916 u20 20) u84 84),Z680,Z680⟩,⟨(R u44 Z1829 44),(R Z5866 u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z2560,Z3752⟩,⟨⟨(R u90 Z907 90),(R (R Z5103 u20 20) u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1971,Z6916,Z1971,Z1971⟩,(R (R Z2717 u84 84) u120 120),(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4100,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1060,(R (R Z5130 u20 20) u84 84),Z1060,Z1060⟩,⟨(R u71 Z2016 71),Z6968,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 Z2792 62)⟩,⟨⟨Z269,Z4523,Z269,Z269⟩,⟨(R u91 Z1376 91),Z5266,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2241,(R Z7356 u28 28),Z2241,Z2241⟩,(R u126 Z3202 126)⟩,⟨⟨(R u65 Z431 65),(R (R Z4833 u76 76) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1741,Z5711,Z1741,Z1741⟩,⟨(R u63 Z2418 63),(R Z7760 u28 28),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3591⟩,⟨⟨(R u71 Z740 71),(R Z4981 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1863,Z6762,Z1863,Z1863⟩,Z2634,Z3826⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4151 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1103,(R (R Z5151 u20 20) u84 84),Z1103,Z1103⟩,⟨Z2057,Z7006,Z2057,Z2057⟩,Z2884⟩,⟨⟨(R u7 Z309 7),Z4627,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1487,(R Z5300 u120 120),Z1487,Z1487⟩,⟨(R u44 Z2258 44),Z7456,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3351⟩,⟨⟨(R u91 Z538 91),(R Z4863 u76 76),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1763,Z5745,Z1763,Z1763⟩,(R u44 Z2459 44),Z3642⟩,⟨⟨Z777,Z5013,Z777,Z777⟩,⟨(R u117 Z1911 117),Z6831,(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z2658,Z3874⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4200,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u7 Z1148 7),(R (R Z5173 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2112 121),Z7195,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z330 71),(R Z4746 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1590 91),(R Z5563 u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2336,(R Z7592 u28 28),Z2336,Z2336⟩,Z3390⟩,⟨⟨Z646,(R (R Z4891 u76 76) u120 120),Z646,Z646⟩,⟨Z1816,(R Z5804 u120 120),Z1816,Z1816⟩,(R Z2506 u108 108),Z3696⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5060 u20 20) u84 84) u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1953,Z6864,Z1953,Z1953⟩,Z2678,(R (R (R Z3978 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4391,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1203 u20 20),(R Z5237 u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2189,Z7265,Z2189,Z2189⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z362 71),(R Z4773 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u65 Z1695 65),(R (R Z5640 u96 96) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2368 62),Z7705,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3471⟩,⟨⟨(R u74 Z689 74),Z4926,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u44 Z1833 44),Z6357,(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2585,Z3757⟩,⟨⟨(R Z913 u84 84),(R (R Z5108 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1975,Z6921,Z1975,Z1975⟩,(R u117 Z2755 117),(R Z4023 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4124 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1070,(R (R (R Z5135 u20 20) u84 84) u120 120),Z1070,Z1070⟩,⟨(R u71 Z2022 71),Z6976,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z2815 126)⟩,⟨⟨Z289,Z4554,Z289,Z289⟩,⟨(R u91 Z1387 91),(R Z5274 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2246 44),Z7390,(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R Z4840 u76 76),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨Z1749,Z5718,Z1749,Z1749⟩,⟨Z2429,Z7788,Z2429,Z2429⟩,Z3611⟩,⟨⟨(R u71 Z748 71),(R Z4985 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1868 u108 108),Z6788,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2642,Z3830⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4162 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1124 u94 94),(R (R Z5157 u20 20) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2071,Z7019,Z2071,Z2071⟩,(R Z2899 u64 64)⟩,⟨⟨(R u7 Z317 7),Z4642,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z5511 u96 96),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨(R u44 Z2262 44),Z7482,(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3357⟩,⟨⟨(R u44 Z555 44),(R Z4870 u76 76),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1787,(R Z5758 u120 120),Z1787,Z1787⟩,(R Z2478 u64 64),Z3649⟩,⟨⟨Z788,Z5027,Z788,Z788⟩,⟨Z1925,Z6837,Z1925,Z1925⟩,Z2662,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4219,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5180 u20 20) u84 84) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2121 121),Z7208,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z334,(R (R (R Z4756 u20 20) u76 76) u84 84),Z334,Z334⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5605 u96 96) u120 120),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2345 u125 125),Z7605,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3428⟩,⟨⟨Z651,(R (R Z4907 u20 20) u84 84),Z651,Z651⟩,⟨(R u44 Z1820 44),(R Z5820 u120 120),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u121 (R u117 Z2538 117) 121),Z3725⟩,⟨⟨(R u65 Z849 65),(R (R Z5064 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1957,Z6876,Z1957,Z1957⟩,Z2694,(R Z3984 u76 76)⟩⟩,⟨⟨⟨Z194,(R Z4431 u96 96),Z194,Z194⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5241 u96 96),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2207,Z7273,Z2207,Z2207⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u71 Z366 71),(R Z4777 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u65 Z1703 65),Z5665,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2384 126),Z7715,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3503⟩,⟨⟨(R u7 Z710 7),Z4930,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1837,(R Z6557 u28 28),Z1837,Z1837⟩,Z2598,Z3776⟩,⟨⟨(R u91 Z954 91),(R (R (R Z5115 u20 20) u84 84) u96 96),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u7 Z1986 7),Z6925,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u117 Z2764 117),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4139 u20 20) u84 84) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1082,(R (R Z5141 u20 20) u84 84),Z1082,Z1082⟩,⟨Z2042,Z6989,Z2042,Z2042⟩,(R u63 Z2830 63)⟩,⟨⟨Z293,Z4582,Z293,Z293⟩,⟨(R u91 (R Z1391 u89 89) 91),(R Z5282 u120 120),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨(R u44 Z2250 44),Z7418,(R u44 Z2250 44),(R u44 Z2250 44)⟩,(R u126 Z3302 126)⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z4850 u76 76),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1754,(R Z5729 u120 120),Z1754,Z1754⟩,⟨Z2449,Z7810,Z2449,Z2449⟩,Z3617⟩,⟨⟨Z758,Z5002,Z758,Z758⟩,⟨Z1893,Z6799,Z1893,Z1893⟩,Z2646,Z3859⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4170 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1129,(R (R (R Z5162 u20 20) u84 84) u120 120),Z1129,Z1129⟩,⟨(R Z2079 u120 120),Z7026,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u57 Z2933 57)⟩,⟨⟨(R u71 Z321 71),Z4686,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u62 Z1510 62),Z5534,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2316 u61 61),Z7520,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3375⟩,⟨⟨Z621,(R Z4876 u76 76),Z621,Z621⟩,⟨Z1793,Z5772,Z1793,Z1793⟩,Z2490,Z3663⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z5033 u120 120),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1939,(R Z6845 u28 28),Z1939,Z1939⟩,Z2666,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4231,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5190 u20 20) u84 84) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),Z7227,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4760 u20 20) u76 76) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5622 u96 96) u120 120),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u62 Z2354 62),Z7641,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3446⟩,⟨⟨Z666,(R (R Z4911 u20 20) u84 84),Z666,Z666⟩,⟨Z1825,(R Z5850 u120 120),Z1825,Z1825⟩,(R u121 Z2547 121),Z3738⟩,⟨⟨Z864,(R (R Z5068 u20 20) u84 84),Z864,Z864⟩,⟨Z1965,(R Z6907 u28 28),Z1965,Z1965⟩,(R Z2713 u120 120),(R Z4006 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4443 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1253 57),Z5248,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2232,Z7305,Z2232,Z2232⟩,(R (R Z3120 u108 108) u122 122)⟩,⟨⟨(R u71 Z370 71),(R (R Z4813 u76 76) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1723,Z5691,Z1723,Z1723⟩,⟨(R u126 Z2391 126),(R Z7741 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3519⟩,⟨⟨(R u7 Z719 7),Z4935,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1847,Z6720,Z1847,Z1847⟩,(R Z2607 u122 122),Z3784⟩,⟨⟨Z1023,(R (R (R Z5119 u20 20) u84 84) u96 96),Z1023,Z1023⟩,⟨(R u7 Z1993 7),Z6930,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R u117 Z2770 117) u125 125),Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4084,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1054,(R (R Z5127 u20 20) u84 84),Z1054,Z1054⟩,⟨(R u71 Z2010 71),Z6957,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u62 Z2787 62)⟩,⟨⟨Z247,Z4486,Z247,Z247⟩,⟨(R u91 Z1373 91),Z5261,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2238 u108 108),Z7341,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u62 Z3193 62)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z4829 u76 76) u96 96),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1735,Z5700,Z1735,Z1735⟩,⟨(R u63 Z2407 63),(R Z7751 u28 28),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3545⟩,⟨⟨(R u71 Z733 71),Z4973,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1856,Z6757,Z1856,Z1856⟩,Z2613,Z3818⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4145 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1100,(R (R Z5148 u20 20) u84 84),Z1100,Z1100⟩,⟨Z2054,(R Z6999 u28 28),Z2054,Z2054⟩,(R u117 Z2863 117)⟩,⟨⟨(R u7 Z302 7),(R Z4611 u120 120),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1469 u61 61),Z5292,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u44 Z2255 44),(R Z7450 u28 28),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3333⟩,⟨⟨(R Z518 u27 27),(R Z4859 u76 76),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1760,(R Z5740 u120 120),Z1760,Z1760⟩,Z2454,Z3633⟩,⟨⟨Z772,Z5007,Z772,Z772⟩,⟨(R u117 Z1903 117),Z6818,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2655,Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4183 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1141 7),(R (R (R Z5169 u20 20) u84 84) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),Z7035,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z327 71),(R Z4742 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u63 Z1557 63),Z5549,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2323,(R Z7589 u28 28),Z2323,Z2323⟩,Z3385⟩,⟨⟨Z635,(R Z4884 u76 76),Z635,Z635⟩,⟨Z1813,Z5794,Z1813,Z1813⟩,(R Z2503 u108 108),Z3689⟩,⟨⟨(R u1 Z814 1),Z5042,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1950,Z6860,Z1950,Z1950⟩,Z2672,(R Z3923 u96 96)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4380,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1191,(R Z5232 u120 120),Z1191,Z1191⟩,⟨(R u74 Z2171 74),(R Z7254 u28 28),(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u65 Z1689 65),(R Z5632 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2364 62),(R Z7692 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3456⟩,⟨⟨Z682,(R (R Z4919 u20 20) u84 84),Z682,Z682⟩,⟨Z1830,Z6001,Z1830,Z1830⟩,Z2581,Z3753⟩,⟨⟨(R u90 Z908 90),(R (R Z5104 u20 20) u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1972,Z6917,Z1972,Z1972⟩,(R (R Z2718 u84 84) u120 120),(R Z4014 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4111 u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1062 117),(R (R Z5131 u20 20) u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2018 71),(R Z6972 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 (R u117 Z2803 117) 126)⟩,⟨⟨Z270,Z4527,Z270,Z270⟩,⟨(R u91 Z1377 91),Z5268,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u44 Z2243 44),(R Z7360 u28 28),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R (R (R Z4835 u76 76) u96 96) u120 120),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1743,Z5712,Z1743,Z1743⟩,⟨(R u63 Z2420 63),(R Z7761 u28 28),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3594⟩,⟨⟨(R u71 Z742 71),(R Z4982 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1865 u108 108),Z6782,(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2635,Z3827⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4154 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1108,(R (R Z5152 u20 20) u84 84),Z1108,Z1108⟩,⟨Z2058,Z7008,Z2058,Z2058⟩,Z2885⟩,⟨⟨(R u7 Z310 7),Z4628,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z5301,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨(R u44 Z2259 44),Z7458,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3352⟩,⟨⟨(R Z541 u76 76),(R Z4866 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1764,(R Z5750 u120 120),Z1764,Z1764⟩,(R u44 Z2461 44),Z3644⟩,⟨⟨Z780,Z5015,Z780,Z780⟩,⟨(R u117 Z1914 117),Z6832,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2659,Z3875⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4211,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1149 7),(R (R (R Z5175 u20 20) u84 84) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2115 121),Z7200,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1591 91),(R Z5574 u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2339,(R Z7594 u28 28),Z2339,Z2339⟩,Z3422⟩,⟨⟨Z647,(R Z4896 u76 76),Z647,Z647⟩,⟨Z1817,Z5809,Z1817,Z1817⟩,Z2507,Z3708⟩,⟨⟨(R u65 Z840 65),(R (R Z5061 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1954,Z6866,Z1954,Z1954⟩,Z2680,(R (R (R Z3980 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4399,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1205 u20 20),(R Z5238 u96 96),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u44 Z2194 44),Z7266,(R u44 Z2194 44),(R u44 Z2194 44)⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R u71 Z363 71),(R Z4774 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1698 65),(R (R Z5650 u96 96) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2377 126),Z7707,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3472⟩,⟨⟨(R u74 Z696 74),Z4927,(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1834,(R Z6409 u28 28),Z1834,Z1834⟩,Z2586,Z3759⟩,⟨⟨Z917,(R (R Z5109 u20 20) u84 84),Z917,Z917⟩,⟨Z1976,(R Z6922 u28 28),Z1976,Z1976⟩,(R u117 Z2757 117),(R Z4024 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4133 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1076,(R (R Z5136 u20 20) u84 84),Z1076,Z1076⟩,⟨(R u71 Z2023 71),Z6979,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z2816 126)⟩,⟨⟨Z290,Z4559,Z290,Z290⟩,⟨(R u91 (R Z1388 u89 89) 91),Z5275,(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R u44 Z2247 44),Z7396,(R u44 Z2247 44),(R u44 Z2247 44)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u74 Z484 74),(R Z4842 u76 76),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1750,(R Z5722 u120 120),Z1750,Z1750⟩,⟨Z2431,Z7798,Z2431,Z2431⟩,Z3613⟩,⟨⟨(R u71 Z749 71),(R Z4986 u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1869 u108 108),Z6791,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2643,Z3832⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4163 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1126 u94 94),(R (R Z5158 u20 20) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2074,Z7020,Z2074,Z2074⟩,(R Z2900 u64 64)⟩,⟨⟨(R u71 Z318 71),(R Z4663 u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1499 u89 89) u125 125),(R Z5512 u96 96),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R u44 Z2264 44),Z7488,(R u44 Z2264 44),(R u44 Z2264 44)⟩,Z3359⟩,⟨⟨(R u44 Z564 44),(R Z4871 u76 76),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1788,Z5759,Z1788,Z1788⟩,Z2482,Z3651⟩,⟨⟨Z799,Z5029,Z799,Z799⟩,⟨Z1928,(R Z6840 u28 28),Z1928,Z1928⟩,Z2663,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4223,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5181 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2123 121),Z7213,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5608 u96 96),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2346 u125 125),Z7613,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3430⟩,⟨⟨Z652,(R (R (R Z4908 u20 20) u84 84) u96 96),Z652,Z652⟩,⟨Z1822,Z5821,Z1822,Z1822⟩,(R u121 Z2541 121),Z3729⟩,⟨⟨(R u65 Z853 65),(R (R Z5065 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1961,Z6903,Z1961,Z1961⟩,Z2695,(R (R Z3999 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4434 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5242 u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2226,Z7275,Z2226,Z2226⟩,Z3115⟩,⟨⟨(R u71 Z367 71),(R Z4778 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u65 Z1704 65),Z5670,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2386 126),Z7724,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3505⟩,⟨⟨(R u7 Z713 7),Z4931,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u44 Z1838 44),Z6715,(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z2599,Z3778⟩,⟨⟨(R u91 Z958 91),(R (R (R Z5116 u20 20) u84 84) u96 96),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u7 Z1987 7),Z6926,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R u117 Z2766 117) u125 125),(R (R Z4038 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4140 u20 20) u84 84) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1084,(R (R Z5142 u20 20) u84 84),Z1084,Z1084⟩,⟨Z2044,Z6990,Z2044,Z2044⟩,(R u63 Z2833 63)⟩,⟨⟨Z294,Z4594,Z294,Z294⟩,⟨(R u91 (R Z1393 u89 89) 91),Z5283,(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨(R u44 Z2251 44),Z7428,(R u44 Z2251 44),(R u44 Z2251 44)⟩,(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨⟨Z493,(R Z4852 u76 76),Z493,Z493⟩,⟨Z1755,Z5730,Z1755,Z1755⟩,⟨(R Z2450 u127 127),Z7824,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3618⟩,⟨⟨Z761,Z5003,Z761,Z761⟩,⟨(R Z1894 u53 53),Z6804,(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z2647,Z3860⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4171 u20 20) u84 84),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u7 Z1132 7),(R (R Z5163 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2080 u120 120),Z7028,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u57 Z2936 57)⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4733 u20 20) u76 76) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u62 Z1515 62),(R Z5539 u120 120),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2318 u61 61),(R Z7568 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3376⟩,⟨⟨Z628,(R Z4877 u76 76),Z628,Z628⟩,⟨Z1794,Z5777,Z1794,Z1794⟩,Z2495,Z3665⟩,⟨⟨(R Z808 u96 96),Z5034,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1940,(R Z6846 u28 28),Z1940,Z1940⟩,Z2667,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4241 u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5222 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2131,Z7232,Z2131,Z2131⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1659,(R Z5623 u96 96),Z1659,Z1659⟩,⟨(R u62 Z2356 62),(R Z7650 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3449⟩,⟨⟨(R Z675 u10 10),(R (R Z4913 u20 20) u84 84),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨(R u44 Z1826 44),(R Z5854 u120 120),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u121 Z2548 121),Z3739⟩,⟨⟨(R u90 Z895 90),(R (R (R Z5070 u20 20) u84 84) u120 120),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1966,Z6909,Z1966,Z1966⟩,(R (R Z2714 u84 84) u120 120),(R Z4007 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4447 u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1254 57),Z5252,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2233,(R Z7322 u28 28),Z2233,Z2233⟩,(R (R Z3121 u108 108) u122 122)⟩,⟨⟨Z387,(R Z4816 u76 76),Z387,Z387⟩,⟨Z1724,Z5693,Z1724,Z1724⟩,⟨(R u126 Z2393 126),(R Z7742 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3521⟩,⟨⟨(R u7 Z720 7),(R Z4966 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1848,Z6724,Z1848,Z1848⟩,(R Z2608 u122 122),Z3786⟩,⟨⟨Z1044,(R (R (R Z5120 u20 20) u84 84) u96 96),Z1044,Z1044⟩,⟨(R u7 Z1995 7),Z6931,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R u117 Z2771 117) u125 125),Z4067⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23966 ok23966)
