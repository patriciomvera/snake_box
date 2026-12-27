import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s22409 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119852807749656) (lf 90117) (lf 90117)) (node (lf 1450033) (lf 8486529211176512684116) (lf 1450033) (lf 1450033)) (lf 1794139) (lf 3457325)) (node (node (lf 112711552966797) (lf 8265042150715703230492) (lf 112711552966797) (lf 112711552966797)) (node (lf 1613893) (lf 8191102041038283653128) (lf 1613893) (lf 1613893)) (lf 141302345441441) (lf 3424633)) (node (node (lf 102815008792731) (lf 8265123224305089069100) (lf 102815008792731) (lf 102815008792731)) (node (lf 128107668906181) (lf 792718200034066458) (lf 128107668906181) (lf 128107668906181)) (lf 8121032805) (lf 94567060602924)) (node (node (lf 6778363941) (lf 112157702848576) (lf 6778363941) (lf 6778363941)) (node (lf 114912858317001) (lf 8560262118987189125158) (lf 114912858317001) (lf 114912858317001)) (lf 991351) (lf 116557561659476))) (node (node (node (lf 1597603) (lf 1008922871206674456) (lf 1597603) (lf 1597603)) (node (lf 3959840803) (lf 1035951067651424352) (lf 3959840803) (lf 3959840803)) (lf 6241869853) (lf 3342661)) (node (node (lf 1695879) (lf 8412697168098940895260) (lf 1695879) (lf 1695879)) (node (lf 112713432342661) (lf 7969849198544423469064) (lf 112713432342661) (lf 112713432342661)) (lf 1892579) (lf 3408255)) (node (node (lf 10478164998020239958042) (lf 918836583665762362) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 59928820162635) (lf 7305793446681575456800) (lf 59928820162635) (lf 59928820162635)) (lf 15235375275) (lf 112159246352448)) (node (node (lf 7046733833) (lf 125351842578496) (lf 7046733833) (lf 7046733833)) (node (lf 14698586323) (lf 8191246178216592326704) (lf 14698586323) (lf 14698586323)) (lf 210014640652382) (lf 1035953265466703883))) (node (node (node (lf 581639) (lf 126451891093528) (lf 581639) (lf 581639)) (node (lf 104466155389082) (lf 6493929528659879837704) (lf 104466155389082) (lf 104466155389082)) (lf 14832738461) (lf 3391835)) (node (node (lf 10805715081) (lf 8264979109117012951084) (lf 10805715081) (lf 10805715081)) (node (lf 127007083520195) (lf 8560289124092278980616) (lf 127007083520195) (lf 127007083520195)) (lf 129757943210210) (lf 116557292929048)) (node (node (lf 6375858207) (lf 8486421110491804434490) (lf 6375858207) (lf 6375858207)) (node (lf 130306155323533) (lf 1044928579017981988) (lf 130306155323533) (lf 130306155323533)) (lf 15906676941) (lf 918844284206678088)) (node (node (lf 12550758563) (lf 1026930674257133640) (lf 12550758563) (lf 12550758563)) (node (lf 14832836821) (lf 8191246189211708604484) (lf 14832836821) (lf 14832836821)) (lf 3244301) (lf 837755296490422296))) (node (node (node (lf 1155211) (lf 7822257242551085383708) (lf 1155211) (lf 1155211)) (node (lf 1441187619047702576) (lf 747672307484622856) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 12986944728738600517712) (lf 3457381)) (node (node (lf 14295474309) (lf 8486403088396713525292) (lf 14295474309) (lf 14295474309)) (node (lf 48933703852101) (lf 8560009908611962896406) (lf 48933703852101) (lf 48933703852101)) (lf 1071984270166999238) (lf 1035913683047514123)) (node (node (lf 35736342700049) (lf 1008908579166224442) (lf 35736342700049) (lf 35736342700049)) (node (lf 14027448519) (lf 1071984262045827108) (lf 14027448519) (lf 14027448519)) (lf 13577312605488510795824) (lf 1035940071326973963)) (node (node (lf 129754184654988) (lf 1008918474234003532) (lf 129754184654988) (lf 129754184654988)) (node (lf 1777753) (lf 8560289158177139441734) (lf 1777753) (lf 1777753)) (lf 3391773) (lf 1026915279751708696)))) (node (node (node (node (lf 548899) (lf 7516717080) (lf 548899) (lf 548899)) (node (lf 4362477613) (lf 1035944470581657684) (lf 4362477613) (lf 4362477613)) (lf 12765561280206010400794) (lf 3391803)) (node (node (lf 7527046286980775231620) (lf 7822338307344378200092) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 55531042086981) (lf 7305676339897124077576) (lf 55531042086981) (lf 55531042086981)) (lf 9445746397716005191840) (lf 3539321)) (node (node (lf 120409073885339) (lf 981879284820557868) (lf 120409073885339) (lf 120409073885339)) (node (lf 8560262142083443769540) (lf 792721498568949792) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7584161865) (lf 94567329103916)) (node (node (lf 11745419427) (lf 1026937269984591936) (lf 11745419427) (lf 11745419427)) (node (lf 114912724066449) (lf 7969876238833885413418) (lf 114912724066449) (lf 114912724066449)) (lf 1693419988264583272) (lf 1035947767908483083))) (node (node (node (lf 2483134469) (lf 116556286296088) (lf 2483134469) (lf 2483134469)) (node (lf 12752044182) (lf 125352379547748) (lf 12752044182) (lf 12752044182)) (lf 6241820749) (lf 3342663)) (node (node (lf 7600842271574581133446) (lf 8486511165991677591580) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 117111747289221) (lf 7969876220142187741192) (lf 117111747289221) (lf 117111747289221)) (lf 1859747) (lf 3539327)) (node (node (lf 10805813403) (lf 1026922976333267002) (lf 10805813403) (lf 10805813403)) (node (lf 51132727140421) (lf 7674737335355692335136) (lf 51132727140421) (lf 51132727140421)) (lf 129757540335786) (lf 119855827861568)) (node (node (lf 1333122667527831560) (lf 8053981248) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 1728707) (lf 8191291214212866113584) (lf 1728707) (lf 1728707)) (lf 2105568) (lf 125353654616164))) (node (node (node (lf 1630343) (lf 7379472334386467536924) (lf 1630343) (lf 1630343)) (node (lf 4094124061) (lf 8559964864919107715080) (lf 4094124061) (lf 4094124061)) (lf 6510338079) (lf 3539291)) (node (node (lf 14027071633) (lf 837764096744439852) (lf 14027071633) (lf 14027071633)) (node (lf 8486430125394151096454) (lf 972854491231846412) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1892455) (lf 126452897726488)) (node (node (lf 10671579287) (lf 8265096210403906191418) (lf 10671579287) (lf 10671579287)) (node (lf 8707854109071898132620) (lf 972874282441244708) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7584211047) (lf 109958679560199)) (node (node (lf 26941055131661) (lf 8043735291414593568844) (lf 26941055131661) (lf 26941055131661)) (node (lf 14967054547) (lf 8560226106682844512324) (lf 14967054547) (lf 14967054547)) (lf 3211535) (lf 981870486713761816))) (node (node (node (lf 1155085) (lf 8486340029205837201436) (lf 1155085) (lf 1155085)) (node (lf 4765294659) (lf 891787497707962376) (lf 4765294659) (lf 4765294659)) (lf 123710025212121) (lf 3424615)) (node (node (lf 10256524826167014998022) (lf 8043699245025388494892) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 48933166948361) (lf 1044917583901655062) (lf 48933166948361) (lf 48933166948361)) (lf 1908841) (lf 837764092583575563)) (node (node (lf 123705863938193) (lf 1035930176930496570) (lf 123705863938193) (lf 123705863938193)) (node (lf 14966972619) (lf 8191147093527231856678) (lf 14966972619) (lf 14966972619)) (lf 958515) (lf 981901276059746388)) (node (node (lf 3154468903) (lf 1026932873280389196) (lf 3154468903) (lf 3154468903)) (lf 66526426865737) (lf 3522845) (lf 102258876825624)))) (node (node (node (node (lf 1597573) (lf 1026930672914726936) (lf 1597573) (lf 1597573)) (node (lf 7583834161) (lf 8486529214475047567450) (lf 7583834161) (lf 7583834161)) (lf 999920078253867210) (lf 3375425)) (node (node (lf 1302673) (lf 918820093407363100) (lf 1302673) (lf 1302673)) (node (lf 112713432342723) (lf 7453277314084833198088) (lf 112713432342723) (lf 112713432342723)) (lf 1859683) (lf 3391869)) (node (node (lf 8043492070650799079562) (lf 1008900882584829996) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13893214411) (lf 7674593220167616217120) (lf 13893214411) (lf 13893214411)) (lf 128108541542600) (lf 981886979388424199)) (node (node (lf 3288653861) (lf 1008926169741606976) (lf 3288653861) (lf 3288653861)) (node (lf 8265082710607389065360) (lf 8560145030894435418160) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 892989) (lf 119854821228555))) (node (node (node (lf 13221568645) (lf 119854821228568) (lf 13221568645) (lf 13221568645)) (node (lf 34638576050203) (lf 6124949611188743929864) (lf 34638576050203) (lf 34638576050203)) (lf 14832853205) (lf 3178833)) (node (node (lf 2214731785) (lf 1026906485001322524) (lf 2214731785) (lf 2214731785)) (node (lf 8412634141899923931268) (lf 8191246156226359771144) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 107598678076773038304280612) (lf 123154362793995)) (node (node (lf 990879889489084556) (lf 8265042167208377647162) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 100344827939109294114947084) (lf 8560262115688654241824) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7584194637) (lf 125353654517824)) (node (node (lf 10994520702000933650442) (lf 8265096218100487585864) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 102762974726248130400632900) (lf 8781695110963702595632) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3482023) (lf 126451354222603))) (node (node (node (lf 79174032212100) (lf 8264916049926136627228) (lf 79174032212100) (lf 79174032212100)) (node (lf 1564735) (lf 720650709586149384) (lf 1564735) (lf 1564735)) (lf 123710025195679) (lf 3342687)) (node (node (lf 1269907) (lf 981879282807078956) (lf 1269907) (lf 1269907)) (node (lf 57729259987013) (lf 7010555458514021908492) (lf 57729259987013) (lf 57729259987013)) (lf 128108608643271) (lf 8053260299)) (node (node (lf 8191210140627843104918) (lf 954865383637680186) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6376005711) (lf 936856480001851428) (lf 6376005711) (lf 6376005711)) (lf 13503521126143398363182) (lf 109960223457352)) (node (node (lf 90673421238059478307651620) (lf 954875278705459276) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14967005383) (lf 8560289157077627813956) (lf 14967005383) (lf 14967005383)) (lf 3326223) (lf 85769960259608))) (node (node (node (lf 81000834017446539126980612) (lf 954848888547180572) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 14161584323) (lf 999873890375467016) (lf 14161584323) (lf 14161584323)) (lf 141302345490641) (lf 3408241)) (node (node (lf 18143619768329) (lf 918828889500385324) (lf 18143619768329) (lf 18143619768329)) (node (lf 57729796874249) (lf 7969786155846221561878) (lf 57729796874249) (lf 57729796874249)) (lf 66528037642343) (lf 918828891043889196)) (node (node (lf 123156108116112) (lf 1026930672914726976) (lf 123156108116112) (lf 123156108116112)) (node (lf 1712209) (lf 7674728331454972461094) (lf 1712209) (lf 1712209)) (lf 811091) (lf 1026937272333533268)) (node (node (lf 11879702695) (lf 8412697198885266473044) (lf 11879702695) (lf 11879702695)) (lf 53332287234073) (lf 3227943) (lf 981886979388424216)))) (node (node (node (node (lf 1335435) (lf 1008918473160097816) (lf 1335435) (lf 1335435)) (node (lf 97318457409680) (lf 1035947769116541018) (lf 97318457409680) (lf 97318457409680)) (lf 1810525) (lf 3506497)) (node (node (lf 1433739) (lf 8412670146501176623132) (lf 1433739) (lf 1433739)) (node (lf 125907840311491) (lf 8560081958509419560968) (lf 125907840311491) (lf 125907840311491)) (lf 15504023779) (lf 3506557)) (node (node (lf 1286173) (lf 1035922479812231212) (lf 1286173) (lf 1286173)) (node (lf 14698504387) (lf 7305703374689027883040) (lf 14698504387) (lf 14698504387)) (lf 16040960171) (lf 102262634921991)) (node (node (lf 7046832167) (lf 119854821228608) (lf 7046832167) (lf 7046832167)) (node (lf 1728595) (lf 8560172052492199690288) (lf 1728595) (lf 1728595)) (lf 2105565) (lf 1035951066443415563))) (node (node (node (lf 1105927) (lf 123153356161048) (lf 1105927) (lf 1105927)) (node (lf 11584825526706189451290) (lf 7674476113383164837896) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 15101305037) (lf 3473749)) (node (node (lf 9731940489) (lf 7379535393577343860780) (lf 9731940489) (lf 9731940489)) (node (lf 12027736546106405347334) (lf 8191291192222633558024) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 130307766132963) (lf 94560952975371)) (node (node (lf 2080595991) (lf 7822338323837052616762) (lf 2080595991) (lf 2080595991)) (node (lf 112713566560397) (lf 972868784883023908) (lf 112713566560397) (lf 112713566560397)) (lf 7315497005) (lf 7516717067)) (node (node (lf 11611234467) (lf 981894677983346760) (lf 11611234467) (lf 11611234467)) (node (lf 12544308438262711230532) (lf 8560181067388035842110) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 3211529) (lf 9060679792))) (node (node (node (lf 106507) (lf 774704905868115996) (lf 106507) (lf 106507)) (node (lf 12819325103) (lf 7305631303900850290696) (lf 12819325103) (lf 12819325103)) (lf 1008928926708908190) (lf 3514795)) (node (node (lf 1286291) (lf 94565516705836) (lf 1286291) (lf 1286291)) (node (lf 44535120453641) (lf 7969876222341210996748) (lf 44535120453641) (lf 44535120453641)) (lf 128108608413863) (lf 85766202163211)) (node (node (lf 35736342732825) (lf 981886981401952314) (lf 35736342732825) (lf 35736342732825)) (node (lf 6375989319) (lf 1044943972181000228) (lf 6375989319) (lf 6375989319)) (lf 62129856913489) (lf 981896878281670732)) (node (node (lf 96768634470540) (lf 8486484170782192386124) (lf 96768634470540) (lf 96768634470540)) (node (lf 122060287918230) (lf 8191291226307494019142) (lf 122060287918230) (lf 122060287918230)) (lf 3277079) (lf 918828887084204056))) (node (node (node (lf 112711552868493) (lf 1035913683047809052) (lf 112711552868493) (lf 112711552868493)) (node (lf 15235342531) (lf 7231871349203642138632) (lf 15235342531) (lf 15235342531)) (lf 123709890961569) (lf 3539313)) (node (node (lf 1261056276323049494) (lf 8412670155297269645356) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 128106595147973) (lf 7969885235038023893014) (lf 128106595147973) (lf 128106595147973)) (lf 7047274569) (lf 1026915279751708683)) (node (node (lf 11476983971) (lf 981896874993221696) (lf 11476983971) (lf 11476983971)) (node (lf 62127843385361) (lf 8560181054193896308774) (lf 62127843385361) (lf 62127843385361)) (lf 1851602) (lf 116557293158484)) (node (node (lf 12819226795) (lf 8412724220483030745172) (lf 12819226795) (lf 12819226795)) (lf 14564368585) (lf 3195179) (lf 102262634922008))))) (node (node (node (node (node (lf 548869) (lf 123151745286168) (lf 548869) (lf 548869)) (node (lf 4362477615) (lf 1026937270790029396) (lf 4362477615) (lf 4362477615)) (lf 12765570287955625001034) (lf 3506477)) (node (node (lf 6346382602072256233604) (lf 8486403079600620503068) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 46734412161093) (lf 8560036922513145774088) (lf 46734412161093) (lf 46734412161093)) (lf 141302345375905) (lf 3449251)) (node (node (lf 120407194837147) (lf 8412697176895033917484) (lf 120407194837147) (lf 120407194837147)) (node (lf 128106595131529) (lf 7969876230037792391194) (lf 128106595131529) (lf 128106595131529)) (lf 7047258185) (lf 94565516541963)) (node (node (lf 1368103) (lf 112158239719488) (lf 1368103) (lf 1368103)) (node (lf 123709085573325) (lf 8781695105466144456742) (lf 123709085573325) (lf 123709085573325)) (lf 8121147495) (lf 1008926172627337306))) (node (node (node (lf 7158066364012550996100) (lf 1026937269984591896) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1564839) (lf 123153356292192) (lf 1564839) (lf 1564839)) (lf 6510321749) (lf 3162439)) (node (node (lf 1433759) (lf 981870488190664732) (lf 1433759) (lf 1433759)) (node (lf 125908377215173) (lf 8560145008904202862600) (lf 125908377215173) (lf 125908377215173)) (lf 15504007363) (lf 3441023)) (node (node (lf 85837127663781805736280076) (lf 954865381221597242) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 44535388921869) (lf 7674728328156437577760) (lf 44535388921869) (lf 44535388921869)) (lf 130857723248842) (lf 112155286831115)) (node (node (lf 7046832137) (lf 125352379449408) (lf 7046832137) (lf 7046832137)) (node (lf 14295916739) (lf 8560181059691454447664) (lf 14295916739) (lf 14295916739)) (lf 210014640652350) (lf 125351842578439))) (node (node (node (lf 1122439) (lf 8053981208) (lf 1122439) (lf 1122439)) (node (lf 12550750362) (lf 7231799291609604079624) (lf 12550750362) (lf 12550750362)) (lf 1826911) (lf 3440987)) (node (node (lf 11879456905) (lf 8412553061706957799468) (lf 11879456905) (lf 11879456905)) (node (lf 127007486189767) (lf 8781695088973470040072) (lf 127007486189767) (lf 127007486189767)) (lf 127558718603460) (lf 119855827861528)) (node (node (lf 10805829787) (lf 918836586081779770) (lf 10805829787) (lf 10805829787)) (node (lf 8707854109071898132676) (lf 855780690384781348) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 15906676909) (lf 1008916276754251848)) (node (node (lf 6862972516324592599178) (lf 1035937872975020104) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564368581) (lf 8560181070686570725444) (lf 14564368581) (lf 14564368581)) (lf 3293453) (lf 85766202163224))) (node (node (node (lf 1269899) (lf 8043618171436002656284) (lf 1269899) (lf 1269899)) (node (lf 1441187619047702560) (lf 765686706262540296) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 12986944728738600517664) (lf 3506533)) (node (node (lf 1745053) (lf 900814490990870572) (lf 1745053) (lf 1745053)) (node (lf 57729796874309) (lf 747680004066017302) (lf 57729796874309) (lf 57729796874309)) (lf 1071984270166999206) (lf 85770967580700)) (node (node (lf 53330676293657) (lf 8486529196882861523002) (lf 53330676293657) (lf 53330676293657)) (node (lf 14966989007) (lf 7305703377987562766374) (lf 14966989007) (lf 14966989007)) (lf 13577312605488242360368) (lf 112159246647372)) (node (node (lf 3288719399) (lf 1008918474770874444) (lf 3288719399) (lf 3288719399)) (node (lf 53332287332425) (lf 8191327260602071187536) (lf 53332287332425) (lf 53332287332425)) (lf 3440925) (lf 1035922479140667416)))) (node (node (node (node (lf 1106053) (lf 8053587992) (lf 1106053) (lf 1106053)) (node (lf 7583703085) (lf 116556286525524) (lf 7583703085) (lf 7583703085)) (lf 122610245066955) (lf 3506491)) (node (node (lf 81605370723245044590002182) (lf 8043699236229295472668) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 55531042021381) (lf 7010555456314998652936) (lf 55531042021381) (lf 55531042021381)) (lf 9445746397716005126304) (lf 3187075)) (node (node (lf 120409073901723) (lf 8412724198492798189612) (lf 120409073901723) (lf 120409073901723)) (node (lf 7969930299079227113608) (lf 1044923081459793952) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8121032777) (lf 102258876825611)) (node (node (lf 15503515811) (lf 1035944469373550656) (lf 15503515811) (lf 15503515811)) (node (lf 123709085556881) (lf 8560172049193664806954) (lf 123709085556881) (lf 123709085556881)) (lf 1693419988264583256) (lf 119856096477274))) (node (node (node (lf 4630618117) (lf 1008926169741606936) (lf 4630618117) (lf 4630618117)) (node (lf 1531963) (lf 126451891175526) (lf 1531963) (lf 1531963)) (lf 6241820701) (lf 3457353)) (node (node (lf 1140957193) (lf 1008892086491807772) (lf 1140957193) (lf 1140957193)) (node (lf 125907840311429) (lf 8560172030501967134728) (lf 125907840311429) (lf 125907840311429)) (lf 1876069) (lf 9059893259)) (node (node (lf 88521223397517) (lf 1035930175722225722) (lf 88521223397517) (lf 88521223397517)) (node (lf 59928820162629) (lf 7969885240535582031904) (lf 59928820162629) (lf 59928820162629)) (lf 130857051963562) (lf 119852807749643)) (node (node (lf 1400875) (lf 918844282663174216) (lf 1400875) (lf 1400875)) (node (lf 1728659) (lf 8191327243009885143088) (lf 1728659) (lf 1728659)) (lf 3252619) (lf 125353386246244))) (node (node (node (lf 4899151881) (lf 7527046286976412385308) (lf 4899151881) (lf 4899151881)) (node (lf 4362575917) (lf 693629111821877256) (lf 4362575917) (lf 4362575917)) (lf 12913153249393756454942) (lf 3162463)) (node (node (lf 14027202705) (lf 900814488306450476) (lf 14027202705) (lf 14027202705)) (node (lf 1646665) (lf 1044912086343516172) (lf 1646665) (lf 1646665)) (lf 61029808136231) (lf 126450682494987)) (node (node (lf 12819095707) (lf 8412670162993851039802) (lf 12819095707) (lf 12819095707)) (node (lf 8707854107422429315212) (lf 1044931877552914468) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 62129856897103) (lf 109960223391816)) (node (node (lf 24741897609229) (lf 8265096220299510841420) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564352199) (lf 8781587035567761784900) (lf 14564352199) (lf 14564352199)) (lf 3244303) (lf 1008892084880637976))) (node (node (node (lf 42334217805837) (lf 837755300651417628) (lf 42334217805837) (lf 42334217805837)) (node (lf 5033746499) (lf 909801896485879816) (lf 5033746499) (lf 5033746499)) (lf 123710025212113) (lf 3285391)) (node (node (lf 1252017190627065862) (lf 8265060173910305767468) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 57729259970569) (lf 6494001593950499291158) (lf 57729259970569) (lf 57729259970569)) (lf 62129454243941) (lf 94562295316491)) (node (node (lf 88521290514576) (lf 102262635364410) (lf 88521290514576) (lf 88521290514576)) (node (lf 16040714443) (lf 8560081975002093977638) (lf 16040714443) (lf 16040714443)) (lf 974947) (lf 981901273039798283)) (node (node (lf 4228243499) (lf 1035940072535146572) (lf 4228243499) (lf 4228243499)) (lf 48933972287513) (lf 3178785) (lf 900822184887795736)))) (node (node (node (node (lf 1204359) (lf 109958679560216) (lf 1204359) (lf 1204359)) (node (lf 62126769446929) (lf 1026940569324912730) (lf 62126769446929) (lf 62126769446929)) (lf 999920078253867162) (lf 3408193)) (node (node (lf 1433745) (lf 918820093944234012) (lf 1433745) (lf 1433745)) (node (lf 117111478853827) (lf 7674638242969750470664) (lf 117111478853827) (lf 117111478853827)) (lf 6913040483) (lf 3416479)) (node (node (lf 8043618172539944263818) (lf 8486529189186280128556) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 13758980291) (lf 7969741125347505913888) (lf 13758980291) (lf 13758980291)) (lf 15638249672) (lf 981886979388424203)) (node (node (lf 2617548809) (lf 1026940568519524416) (lf 2617548809) (lf 2617548809)) (node (lf 941365585509941392) (lf 7305793455477668479024) (lf 941365585509941392) (lf 941365585509941392)) (lf 761917) (lf 119856096542810))) (node (node (node (lf 1155205) (lf 1026943867054456856) (lf 1155205) (lf 1155205)) (node (lf 11584834534455804051498) (lf 6272523563778688778248) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 14832853197) (lf 3342673)) (node (node (lf 5435957257) (lf 1035913684256079900) (lf 5435957257) (lf 5435957257)) (node (lf 8412670170696942895236) (lf 8560181037701221892104) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 107598678058756990325784612) (lf 126452897726475)) (node (node (lf 2214846487) (lf 8412616119798322495546) (lf 2214846487) (lf 2214846487)) (node (lf 100344827939107644646129676) (lf 792724797103849508) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7584194605) (lf 126452897726528)) (node (node (lf 102816082665643) (lf 954873079682203720) (lf 102816082665643) (lf 102816082665643)) (node (lf 12544308438262711230546) (lf 7305793463174249873470) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 3514795) (lf 126452897874022))) (node (node (node (lf 109960357789828) (lf 8412490002516081475612) (lf 109960357789828) (lf 109960357789828)) (node (lf 4362592315) (lf 6125039683181291503624) (lf 4362592315) (lf 4362592315)) (lf 15101321375) (lf 3408225)) (node (node (lf 1728659) (lf 1008900880973955116) (lf 1728659) (lf 1728659)) (node (lf 40136939708425) (lf 7969786150348663422988) (lf 40136939708425) (lf 40136939708425)) (lf 128108608643239) (lf 9329115160)) (node (node (lf 1318945) (lf 8265123232001670463546) (lf 1318945) (lf 1318945)) (node (lf 7449747535) (lf 936857579513495588) (lf 7449747535) (lf 7449747535)) (lf 16040911055) (lf 109959216431115)) (node (node (lf 90673421184014633310388236) (lf 954875279242330188) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14967005335) (lf 8781650085962545086532) (lf 14967005335) (lf 14967005335)) (lf 3162391) (lf 837764092583575576))) (node (node (node (lf 112709673787525) (lf 981870486714056732) (lf 112709673787525) (lf 112709673787525)) (node (lf 15235326147) (lf 1044909887320260616) (lf 15235326147) (lf 15235326147)) (lf 123710025113761) (lf 3441009)) (node (node (lf 48930482233367) (lf 918828890037256236) (lf 48930482233367) (lf 48930482233367)) (node (lf 57730333745161) (lf 8560081966206000955414) (lf 57730333745161) (lf 57730333745161)) (lf 7584161895) (lf 918828887084204043)) (node (node (lf 2617548835) (lf 109958679560256) (lf 2617548835) (lf 2617548835)) (node (lf 62127843418185) (lf 7674737338654227218470) (lf 62127843418185) (lf 62127843418185)) (lf 811059) (lf 1026937269984591883)) (node (node (lf 12819243183) (lf 8486484175180238897236) (lf 12819243183) (lf 12819243183)) (lf 66526963769369) (lf 3309863) (lf 1008908577555300376)))) (node (node (node (node (lf 1597579) (lf 1026932871938015256) (lf 1597579) (lf 1597579)) (node (lf 97318457409680) (lf 119854821408858) (lf 97318457409680) (lf 97318457409680)) (lf 6510321755) (lf 3522881)) (node (node (lf 1695883) (lf 954848890426392604) (lf 1695883) (lf 1695883)) (node (lf 125908377182403) (lf 8781442887394336833544) (lf 125908377182403) (lf 125908377182403)) (lf 1876195) (lf 3539325)) (node (node (lf 51129505521677) (lf 1035922480349102124) (lf 51129505521677) (lf 51129505521677)) (node (lf 8043708269824413548682) (lf 7674638256163890004000) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 15906660523) (lf 102262634921995)) (node (node (lf 7046750217) (lf 1026943867054456896) (lf 7046750217) (lf 7046750217)) (node (lf 6107603027) (lf 8781532981377116962864) (lf 6107603027) (lf 6107603027)) (lf 1941725) (lf 123154362925152))) (node (node (node (lf 73735) (lf 1035953265466703896) (lf 73735) (lf 73735)) (node (lf 105015911211163) (lf 5903633718300100444168) (lf 105015911211163) (lf 105015911211163)) (lf 15101304989) (lf 3490133)) (node (node (lf 10805715085) (lf 7527109346167288709164) (lf 10805715085) (lf 10805715085)) (node (lf 12027736546106338197510) (lf 8560226073697495678984) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 128108474425541) (lf 94567328481304)) (node (node (lf 4228112411) (lf 8043699252721969889338) (lf 4228112411) (lf 4228112411)) (node (lf 121510062301381) (lf 1044926379994693668) (lf 121510062301381) (lf 121510062301381)) (lf 1941733) (lf 9060679744)) (node (node (lf 12550774955) (lf 1008916275210747976) (lf 12550774955) (lf 12550774955)) (node (lf 119311307530437) (lf 8560262132181328658494) (lf 119311307530437) (lf 119311307530437)) (lf 3227913) (lf 8053981195))) (node (node (node (lf 221195) (lf 837755296893321244) (lf 221195) (lf 221195)) (node (lf 12819325087) (lf 7674566185375712411656) (lf 12819325087) (lf 12819325087)) (lf 1843297) (lf 3375461)) (node (node (lf 14295474323) (lf 94566053576748) (lf 14295474323) (lf 14295474323)) (node (lf 57730333745223) (lf 7969903243938975268876) (lf 57730333745223) (lf 57730333745223)) (lf 131407143526567) (lf 900805696441352220)) (node (node (lf 53328528777241) (lf 8412724206189379584058) (lf 53328528777241) (lf 53328528777241)) (node (lf 7449731143) (lf 972891874627551268) (lf 7449731143) (lf 7449731143)) (lf 62129856716849) (lf 1008918475777507404)) (node (node (lf 129754184655018) (lf 981896876469731404) (lf 129754184655018) (lf 129754184655018)) (node (lf 118761350283414) (lf 8560226107782356140102) (lf 118761350283414) (lf 118761350283414)) (lf 3326231) (lf 954857684640038936))) (node (node (node (lf 95118293049477) (lf 85769960554524) (lf 95118293049477) (lf 95118293049477)) (node (lf 14161633475) (lf 7305658325498614562824) (lf 14161633475) (lf 14161633475)) (lf 123709890896033) (lf 3252619)) (node (node (lf 1261056276323049480) (lf 8486457131592242069548) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 128107132035271) (lf 8191246163922941165590) (lf 128107132035271) (lf 128107132035271)) (lf 66528037642341) (lf 1026915282369413164)) (node (node (lf 15235080355) (lf 1008918473160097856) (lf 15235080355) (lf 15235080355)) (node (lf 101553310987325458780586000) (lf 7969930279830390702118) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 991349) (lf 116555749425163)) (node (node (lf 16040452267) (lf 8486511196778003169364) (lf 16040452267) (lf 16040452267)) (lf 15101272265) (lf 3326251) (lf 109955995140120))))) (node (node (node (node (node (lf 548875) (lf 125351036977176) (lf 548875) (lf 548875)) (node (lf 7583703087) (lf 1026937271326900308) (lf 7583703087) (lf 7583703087)) (lf 12765570287955625000986) (lf 3522861)) (node (node (lf 7526974222789667537028) (lf 900805694897848348) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 55530505183301) (lf 8781397851398063046664) (lf 55530505183301) (lf 55530505183301)) (lf 9445746397716005191888) (lf 3473785)) (node (node (lf 102814874558611) (lf 8486484153190006341676) (lf 102814874558611) (lf 102814874558611)) (node (lf 128107668971721) (lf 8560262112390119358490) (lf 128107668971721) (lf 128107668971721)) (lf 66528037642313) (lf 94567060668460)) (node (node (lf 6912598055) (lf 981901273039798336) (lf 6912598055) (lf 6912598055)) (node (lf 123709085573321) (lf 7969786166841337839658) (lf 123709085573321) (lf 123709085573321)) (lf 974951) (lf 1026940568519524363))) (node (node (node (lf 872488965) (lf 1035944469373550616) (lf 872488965) (lf 872488965)) (node (lf 1564823) (lf 1035953266137808996) (lf 1564823) (lf 1564823)) (lf 6510321741) (lf 3227975)) (node (node (lf 1695903) (lf 981870488727535644) (lf 1695903) (lf 1695903)) (node (lf 125907571875973) (lf 7305793433487435923464) (lf 125907571875973) (lf 125907571875973)) (lf 15504007331) (lf 3473791)) (node (node (lf 10478164998020038606860) (lf 981886979388473402) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 59928551710789) (lf 8560172043696106668064) (lf 59928551710789) (lf 59928551710789)) (lf 130857723248810) (lf 116553870213131)) (node (node (lf 1333122667527847972) (lf 126451354222656) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 14295916691) (lf 8781541988576371720240) (lf 14295916691) (lf 14295916691)) (lf 210014640521278) (lf 125353386180708))) (node (node (node (lf 1237127) (lf 6862963500321660567580) (lf 1237127) (lf 1237127)) (node (lf 4362575931) (lf 7305586267904576503816) (lf 4362575931) (lf 4362575931)) (lf 6510338139) (lf 3473755)) (node (node (lf 14026940553) (lf 8486340038001930223660) (lf 14026940553) (lf 14026940553)) (node (lf 15503794375) (lf 7453178237092054122508) (lf 15503794375) (lf 15503794375)) (lf 129757741859012) (lf 123154362794008)) (node (node (lf 12819112095) (lf 918836586618650682) (lf 12819112095) (lf 12819112095)) (node (lf 8117504253868195217548) (lf 891809487940616228) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 15906480301) (lf 1026930675263766600)) (node (node (lf 1417261) (lf 1035937873511891016) (lf 1417261) (lf 1417261)) (node (lf 14832804037) (lf 7969903274725300846660) (lf 14832804037) (lf 14832804037)) (lf 3326221) (lf 918820090991050776))) (node (node (node (lf 1400971) (lf 8264979100320919928860) (lf 1400971) (lf 1400971)) (node (lf 1441187619047604256) (lf 792708304429416456) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 12986944728738600452128) (lf 3539301)) (node (node (lf 1745029) (lf 900814491527741484) (lf 1745029) (lf 1745029)) (node (lf 44535120437257) (lf 792716001010810902) (lf 44535120437257) (lf 44535120437257)) (lf 1044962122311188646) (lf 85769960259595)) (node (node (lf 87046200935750735069642768) (lf 1026922977138868282) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 16040730831) (lf 7674638259462424887334) (lf 16040730831) (lf 16040730831)) (lf 13577312604388730732592) (lf 112158239719435)) (node (node (lf 4228259887) (lf 8486529206778466173004) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769429) (lf 8560262142076933308496) (lf 66526963769429) (lf 66526963769429)) (lf 3473693) (lf 94565516541976)))) (node (node (node (node (lf 1204357) (lf 954873077803057176) (lf 1204357) (lf 1204357)) (node (lf 62126769446957) (lf 8412724223781565628506) (lf 62126769446957) (lf 62126769446957)) (lf 122610245001371) (lf 3522875)) (node (node (lf 1187979) (lf 8265060165114212745244) (lf 1187979) (lf 1187979)) (node (lf 97926090784102505085681668) (lf 7231916385199915925512) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 9445746397715736690848) (lf 3219847)) (node (node (lf 120409073868947) (lf 8486511174787770613804) (lf 120409073868947) (lf 120409073868947)) (node (lf 8560262142083443753096) (lf 6494001599448057430048) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 128108608659657) (lf 918836583665713163)) (node (node (lf 15503581351) (lf 116555749425216) (lf 15503581351) (lf 15503581351)) (node (lf 123709085524113) (lf 8560262121186212380714) (lf 123709085524113) (lf 123709085524113)) (lf 1693419988130267224) (lf 119854821228551))) (node (node (node (lf 9463472261) (lf 1026940568519524376) (lf 9463472261) (lf 9463472261)) (node (lf 34638710399019) (lf 792710508083281932) (lf 34638710399019) (lf 34638710399019)) (lf 6241755165) (lf 3391821)) (node (node (lf 3288473613) (lf 8486529180390187106332) (lf 3288473613) (lf 3288473613)) (node (lf 125908377182341) (lf 7674737322161552801800) (lf 125908377182341) (lf 125908377182341)) (lf 59930162274341) (lf 116557292929035)) (node (node (lf 10537361549) (lf 102262098100282) (lf 10537361549) (lf 10537361549)) (node (lf 44535388872717) (lf 8191246169420499304480) (lf 44535388872717) (lf 44535388872717)) (lf 1941613) (lf 123154362794048)) (node (node (lf 90067113590792198824411146) (lf 918844283200045128) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698569923) (lf 8560262124484747264048) (lf 14698569923) (lf 14698569923)) (lf 3318163) (lf 125352379449355))) (node (node (node (lf 79791760533807327459983364) (lf 7822194192156302082076) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4362575901) (lf 6125012661583527231496) (lf 4362575901) (lf 4362575901)) (lf 15101321435) (lf 3277151)) (node (node (lf 1812127763) (lf 918828887084367916) (lf 1812127763) (lf 1812127763)) (node (lf 44535120453701) (lf 7969759128750899150860) (lf 44535120453701) (lf 44535120453701)) (lf 108203214782563847118798886) (lf 9060614168)) (node (node (lf 14966579355) (lf 8486457139288823463994) (lf 14966579355) (lf 14966579355)) (node (lf 8707854109071898083468) (lf 1071953475719790628) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7584211023) (lf 109958679560203)) (node (node (lf 59926403964965) (lf 8412670172889455689804) (lf 59926403964965) (lf 59926403964965)) (node (lf 14564352151) (lf 8191327254005001420868) (lf 14564352151) (lf 14564352151)) (lf 3260687) (lf 1026906483658555416))) (node (node (node (lf 80999653353768227677749252) (lf 900805692213428252) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 13356277955) (lf 936823494652755976) (lf 13356277955) (lf 13356277955)) (lf 123710025179345) (lf 3342703)) (node (node (lf 1237139) (lf 8412634126500250615852) (lf 1237139) (lf 1237139)) (node (lf 57730333810761) (lf 7969741119849947774998) (lf 57730333810761) (lf 57730333810761)) (lf 66527500755045) (lf 900814492534374444)) (node (node (lf 123156108132508) (lf 954873077803057216) (lf 123156108132508) (lf 123156108132508)) (node (lf 16040714439) (lf 8781442903887011250214) (lf 16040714439) (lf 16040714439)) (lf 974931) (lf 1008922873824018516)) (node (node (lf 7449600047) (lf 112158240014412) (lf 7449600047) (lf 7449600047)) (lf 66526426865689) (lf 3162407) (lf 918836583665713176)))) (node (node (node (node (lf 1597575) (lf 109959216431128) (lf 1597575) (lf 1597575)) (node (lf 97318457409680) (lf 1026940569861783642) (lf 97318457409680) (lf 97318457409680)) (lf 999920078253801626) (lf 3440961)) (node (node (lf 1695889) (lf 8043735265026314502172) (lf 1695889) (lf 1695889)) (node (lf 125907571876035) (lf 7969786148149640167432) (lf 125907571876035) (lf 125907571876035)) (lf 6778806339) (lf 3441021)) (node (node (lf 8043618171440365453450) (lf 1026915280557473836) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14698520779) (lf 7969759139746015428640) (lf 14698520779) (lf 14698520779)) (lf 15638233288) (lf 1026922976333217803)) (node (node (lf 7046750245) (lf 1035947767908483136) (lf 7046750245) (lf 7046750245)) (node (lf 1008921229322158224) (lf 7674728336952530599984) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1711431637323710524) (lf 1026943869403299936))) (node (node (node (lf 13221601413) (lf 1035951066443415576) (lf 13221601413) (lf 13221601413)) (node (lf 11584834534455804051482) (lf 6493884492663606050824) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 14832853149) (lf 3391829)) (node (node (lf 5436088337) (lf 85769960947740) (lf 5436088337) (lf 5436088337)) (node (lf 8412670172895966150788) (lf 8781541966586139164680) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 107598678076771388835266596) (lf 9060679691)) (node (node (lf 4228128799) (lf 900822187572265018) (lf 4228128799) (lf 4228128799)) (node (lf 114912724082885) (lf 891803990382395428) (lf 114912724082885) (lf 114912724082885)) (lf 7315693645) (lf 126450682822667)) (node (node (lf 11745468587) (lf 954873080219074632) (lf 11745468587) (lf 11745468587)) (node (lf 12544308436063486623812) (lf 7969876249829001691198) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3383707) (lf 126451891093515))) (node (node (node (lf 109960827576454) (lf 8486276978811053899804) (lf 109960827576454) (lf 109960827576454)) (node (lf 4362592303) (lf 6493974564656153624584) (lf 4362592303) (lf 4362592303)) (lf 14967070927) (lf 3440993)) (node (node (lf 10403111059) (lf 1026915279751872556) (lf 10403111059) (lf 10403111059)) (node (lf 48933703852103) (lf 8560081960708442816524) (lf 48933703852103) (lf 48933703852103)) (lf 131407277777095) (lf 774704900767711243)) (node (node (lf 35736342749213) (lf 8412697184591615311930) (lf 35736342749213) (lf 35736342749213)) (node (lf 5302214727) (lf 972886377069330468) (lf 5302214727) (lf 5302214727)) (lf 16040911023) (lf 954875280248963148)) (node (node (lf 90673421238059478307651596) (lf 8265123241897275113548) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14161600663) (lf 8781695121958818873412) (lf 14161600663) (lf 14161600663)) (lf 3211543) (lf 94562295316504))) (node (node (node (lf 95118293082253) (lf 1008892084880932892) (lf 95118293082253) (lf 95118293082253)) (node (lf 13624729795) (lf 1071931485487136776) (lf 13624729795) (lf 13624729795)) (lf 141302345490593) (lf 3457393)) (node (node (lf 48929945346057) (lf 8043735273822407524396) (lf 48929945346057) (lf 48929945346057)) (node (lf 99135754527527676485877828) (lf 8781442895090918227990) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 66527500755017) (lf 954857684640038923)) (node (node (lf 2885984291) (lf 109959216431168) (lf 2885984291) (lf 2885984291)) (node (lf 62128917192781) (lf 7969885243834116915238) (lf 62128917192781) (lf 62128917192781)) (lf 679987) (lf 1035944471588290644)) (node (node (lf 16040468655) (lf 981901274516242516) (lf 16040468655) (lf 16040468655)) (lf 66526426767385) (lf 3457321) (lf 1026922976333217816)))) (node (node (node (node (lf 1335443) (lf 112157702848536) (lf 1335443) (lf 1335443)) (node (lf 11879694480) (lf 1026943867859796064) (lf 11879694480) (lf 11879694480)) (lf 6241869909) (lf 3547567)) (node (node (lf 1302663) (lf 954848890963263516) (lf 1302663) (lf 1302663)) (node (lf 117111747322053) (lf 7231979435594699227144) (lf 117111747322053) (lf 117111747322053)) (lf 15369789635) (lf 3359103)) (node (node (lf 10478020867438799962124) (lf 94566053969964) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1679437) (lf 7969786161343779700768) (lf 1679437) (lf 1679437)) (lf 16040878251) (lf 102263910498362)) (node (node (lf 3288637449) (lf 123153356161088) (lf 3288637449) (lf 3288637449)) (node (lf 5704933395) (lf 7674737344151785357360) (lf 5704933395) (lf 5704933395)) (lf 17181802716) (lf 123154362990688))) (node (node (node (lf 188423) (lf 125351842578456) (lf 188423) (lf 188423)) (node (lf 12752216234) (lf 675614713312362504) (lf 12752216234) (lf 12752216234)) (lf 14832804045) (lf 3539285)) (node (node (lf 11879456909) (lf 7822257251347178405932) (lf 11879456909) (lf 11879456909)) (node (lf 113812943986883) (lf 8781587002582412951560) (lf 113812943986883) (lf 113812943986883)) (lf 130307766132933) (lf 102263641554968)) (node (node (lf 4228112407) (lf 8265060181606887161914) (lf 4228112407) (lf 4228112407)) (node (lf 130306155323589) (lf 1071947978161569828) (lf 130306155323589) (lf 130306155323589)) (lf 1941709) (lf 8053587979)) (node (node (lf 11745452195) (lf 1008916275747618888) (lf 11745452195) (lf 11745452195)) (node (lf 14564368595) (lf 7674737355146901635140) (lf 14564368595) (lf 14564368595)) (lf 3178765) (lf 9329115248))) (node (node (node (lf 352267) (lf 7379535384781250838556) (lf 352267) (lf 352267)) (node (lf 105015844126878) (lf 8560009900915381501960) (lf 105015844126878) (lf 105015844126878)) (lf 53332689952801) (lf 3391845)) (node (node (lf 1745043) (lf 7822320301741961707564) (lf 1745043) (lf 1745043)) (node (lf 48933166964745) (lf 8560262104693537964044) (lf 48933166964745) (lf 48933166964745)) (lf 127008828350631) (lf 954848888546885643)) (node (node (lf 35736342732817) (lf 8486511182484352008250) (lf 35736342732817) (lf 35736342732817)) (node (lf 7449862223) (lf 999913472794427428) (lf 7449862223) (lf 7449862223)) (lf 13577312605488510992464) (lf 1008918476045942860)) (node (node (lf 1062946280693907596) (lf 981896877006602316) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 122060287819926) (lf 8191327255104513048646) (lf 122060287819926) (lf 122060287819926)) (lf 3490073) (lf 981879282806915096))) (node (node (node (lf 112710479093893) (lf 7822320292945868685340) (lf 112710479093893) (lf 112710479093893)) (node (lf 15235375299) (lf 7674593206973476683784) (lf 15235375299) (lf 15235375299)) (lf 141302345441489) (lf 3375481)) (node (node (lf 1269787) (lf 954857686519414828) (lf 1269787) (lf 1269787)) (node (lf 128107668906183) (lf 8560262110191096102934) (lf 128107668906183) (lf 128107668906183)) (lf 7584161893) (lf 1035922479140667403)) (node (node (lf 15235113123) (lf 1026932871938015296) (lf 15235113123) (lf 15235113123)) (node (lf 101553901283135817486237712) (lf 8191291208715307974694) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 958565) (lf 116557293224020)) (node (node (lf 16040452263) (lf 1008922872280514644) (lf 16040452263) (lf 16040452263)) (lf 123709622493385) (lf 3375405) (lf 112155286831128))))) (node (node (node (node (node (lf 548883) (lf 126450682822680) (lf 548883) (lf 548883)) (node (lf 62126769446959) (lf 1035944470044786772) (lf 62126769446959) (lf 62126769446959)) (lf 12765570287955624935450) (lf 3359035)) (node (node (lf 7527046280383705464964) (lf 900805695434719260) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 55531042054213) (lf 6494019600652427411464) (lf 55531042054213) (lf 55531042054213)) (lf 8302034753247350751392) (lf 3506553)) (node (node (lf 120407060603027) (lf 981879284283686956) (lf 120407060603027) (lf 120407060603027)) (node (lf 119311039013001) (lf 747685501624156192) (lf 119311039013001) (lf 119311039013001)) (lf 8121098345) (lf 94566053412875)) (node (node (lf 10847144907794593103878) (lf 1008922871206674496) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 123709085556937) (lf 8560081977201117233194) (lf 123709085556937) (lf 123709085556937)) (lf 13872496543863466164312) (lf 1026940571136852058))) (node (node (node (lf 4630585349) (lf 116555749425176) (lf 4630585349) (lf 4630585349)) (node (lf 1368215) (lf 1035953266674679908) (lf 1368215) (lf 1368215)) (lf 6510321693) (lf 3260743)) (node (node (lf 1695919) (lf 8412724189696705167388) (lf 1695919) (lf 1695919)) (node (lf 125908377247941) (lf 7674728314962298044424) (lf 125908377247941) (lf 125908377247941)) (lf 1859779) (lf 3506559)) (node (node (lf 10478164998020239958028) (lf 1008908577555349562) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 42336231399437) (lf 8781532972581023940640) (lf 42336231399437) (lf 42336231399437)) (lf 130857723052202) (lf 116557561364544)) (node (node (lf 1333122667527847944) (lf 126451891093568) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 1794259) (lf 7969930285327948841008) (lf 1794259) (lf 1794259)) (lf 210014103650366) (lf 125351842578443))) (node (node (node (lf 1368199) (lf 774704902110019612) (lf 1368199) (lf 1368199)) (node (lf 4094124077) (lf 7674521149379438624776) (lf 4094124077) (lf 4094124077)) (lf 6510338127) (lf 3490139)) (node (node (lf 11879587985) (lf 837764096207568940) (lf 11879587985) (lf 11879587985)) (node (lf 15503843527) (lf 855760899175383052) (lf 15503843527) (lf 15503843527)) (lf 129757943210180) (lf 125353386082328)) (node (node (lf 14966595743) (lf 8043735281518988918842) (lf 14966595743) (lf 14966595743)) (node (lf 8707800064226900869260) (lf 909823886718533668) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1957999) (lf 1035937872303685643)) (node (node (lf 26941055131685) (lf 109959216758856) (lf 26941055131685) (lf 26941055131685)) (node (lf 990910679573217476) (lf 7969930296323065118788) (lf 990910679573217476) (lf 990910679573217476)) (lf 3162383) (lf 954848888546885656))) (node (node (node (lf 1663115) (lf 8412553052910864777244) (lf 1663115) (lf 1663115)) (node (lf 1441187618913386528) (lf 855758700152127496) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 12986944727638820388896) (lf 3359079)) (node (node (lf 116558702723204) (lf 7822338316140471222316) (lf 116558702723204) (lf 116558702723204)) (node (lf 57730333745221) (lf 972859988789985302) (lf 57730333745221) (lf 57730333745221)) (lf 1071983720075411622) (lf 837764092583575559)) (node (node (lf 123705863954589) (lf 1026922977675739194) (lf 123705863954589) (lf 123705863954589)) (node (lf 13893198023) (lf 7969786164642314584102) (lf 13893198023) (lf 13893198023)) (lf 974965) (lf 112159515148364)) (node (node (lf 7449485359) (lf 1026932872743518284) (lf 7449485359) (lf 7449485359)) (lf 53332287332377) (lf 3490077) (lf 94566053412888)))) (node (node (node (node (lf 1335429) (lf 1008916274136809496) (lf 1335429) (lf 1335429)) (node (lf 4362477585) (lf 1008926171352268890) (lf 4362477585) (lf 4362477585)) (lf 120410684874907) (lf 3350935)) (node (node (lf 1187975) (lf 8412634117704157593628) (lf 1187975) (lf 1187975)) (node (lf 97926681079912863791333380) (lf 7305703361494888349704) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9445746396616225063072) (lf 3375485)) (node (node (lf 6862900449933387776138) (lf 1008900882047959084) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1663051) (lf 7305658338692754096160) (lf 1663051) (lf 1663051)) (lf 15638249700) (lf 954865381221548043)) (node (node (lf 1035923583015338118) (lf 116556286296128) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1008921229322191048) (lf 7231979457584931782704) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 893021) (lf 119855828107354))) (node (node (node (lf 1122437) (lf 119854284357656) (lf 1122437) (lf 1122437)) (node (lf 34638710399003) (lf 630578717038575624) (lf 34638710399003) (lf 34638710399003)) (lf 15101305051) (lf 3457357)) (node (node (lf 5435957261) (lf 1026906484464451612) (lf 5435957261) (lf 5435957261)) (node (lf 7822338331541218279556) (lf 7969885227341442498568) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 107598678076773038304280644) (lf 119855827861515)) (node (node (lf 10805813389) (lf 102262634971194) (lf 10805813389) (lf 10805813389)) (node (lf 51132458639373) (lf 8560181050895361425440) (lf 51132458639373) (lf 51132458639373)) (lf 7584194661) (lf 125351036977163)) (node (node (lf 10994466657705893576714) (lf 8043735289215570313288) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698569875) (lf 8781623053369664536624) (lf 14698569875) (lf 14698569875)) (lf 3350935) (lf 125353654681700))) (node (node (node (lf 110510650499205) (lf 8043555121041219354652) (lf 110510650499205) (lf 110510650499205)) (node (lf 4094009373) (lf 6493947543058389352456) (lf 4094009373) (lf 4094009373)) (lf 123710025195727) (lf 3318163)) (node (node (lf 1237139) (lf 954857684640202796) (lf 1237139) (lf 1237139)) (node (lf 48933166964805) (lf 8560054939110678544396) (lf 48933166964805) (lf 48933166964805)) (lf 131407277777123) (lf 9060679704)) (node (node (lf 14966841503) (lf 954865383100809274) (lf 14966841503) (lf 14966841503)) (node (lf 5436465223) (lf 891820483057057828) (lf 5436465223) (lf 5436465223)) (lf 7584210991) (lf 109960491827272)) (node (node (lf 26941055082509) (lf 8486457149184428113996) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564253847) (lf 8560262135479863541828) (lf 14564253847) (lf 14564253847)) (lf 3293455) (lf 1035913683047514136))) (node (node (node (lf 81000833945388945089052676) (lf 918820090991345692) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 13624713411) (lf 972852292208590856) (lf 13624713411) (lf 13624713411)) (lf 141302345490649) (lf 3375473)) (node (node (lf 1302679) (lf 8486421102795223040044) (lf 1302679) (lf 1302679)) (node (lf 48933703852041) (lf 7305703369191469744150) (lf 48933703852041) (lf 48933703852041)) (lf 7047274597) (lf 918828887084204039)) (node (node (lf 123156108132496) (lf 1008916274136809536) (lf 123156108132496) (lf 123156108132496)) (node (lf 16040845519) (lf 7305793449980110340134) (lf 16040845519) (lf 16040845519)) (lf 974899) (lf 1008922874092453972)) (node (node (lf 11879702699) (lf 8265123246295321624660) (lf 11879702699) (lf 11879702699)) (lf 66526963769417) (lf 3211559) (lf 954865381221548056)))) (node (node (node (node (lf 1204363) (lf 954875276826345496) (lf 1204363) (lf 1204363)) (node (lf 11879694508) (lf 1035947768579670106) (lf 11879694508) (lf 11879694508)) (lf 990912328639266970) (lf 3473729)) (node (node (lf 1302667) (lf 8265096193911231774748) (lf 1302667) (lf 1302667)) (node (lf 117111747289283) (lf 8191147077034557440008) (lf 117111747289283) (lf 117111747289283)) (lf 6778806307) (lf 3473789)) (node (node (lf 8043618172539877081226) (lf 1026915281094344748) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14698537163) (lf 7231916398394055458848) (lf 14698537163) (lf 14698537163)) (lf 16040960227) (lf 1035930175722176523)) (node (node (lf 3288653833) (lf 119854284357696) (lf 3288653833) (lf 3288653833)) (node (lf 1008921229187940496) (lf 7969876242132420296752) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2105581) (lf 1035951068658057312))) (node (node (node (lf 1613957) (lf 123152819290136) (lf 1613957) (lf 1613957)) (node (lf 11584834534455803985946) (lf 7305541231908302716936) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 15101305045) (lf 3424597)) (node (node (lf 5436219409) (lf 837764092986343468) (lf 5436219409) (lf 5436219409)) (node (lf 12027628456416746422278) (lf 7969930263337716285448) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 107598678076773038304034852) (lf 94567060045848)) (node (node (lf 6375612447) (lf 900822188109135930) (lf 6375612447) (lf 6375612447)) (node (lf 114912724082829) (lf 936839987327189028) (lf 114912724082829) (lf 114912724082829)) (lf 7315693613) (lf 9060614208)) (node (node (lf 102815948431523) (lf 981894677446475848) (lf 102815948431523) (lf 102815948431523)) (node (lf 12544308438262509879364) (lf 8560172060188781084734) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3178761) (lf 126453166309478))) (node (node (node (lf 1138699) (lf 774704905331245084) (lf 1138699) (lf 1138699)) (node (lf 4362592287) (lf 7231844327605877866504) (lf 4362592287) (lf 4362592287)) (lf 14967070879) (lf 3490145)) (node (node (lf 14161240211) (lf 1035922479140831276) (lf 14161240211) (lf 14161240211)) (node (lf 57729796874311) (lf 7453340366678639755276) (lf 57729796874311) (lf 57729796874311)) (lf 131407277777063) (lf 837755296490422283)) (node (node (lf 35736342749209) (lf 981886980865081402) (lf 35736342749209) (lf 35736342749209)) (node (lf 6375989323) (lf 999907975236206628) (lf 6375989323) (lf 6375989323)) (lf 131407076245678) (lf 981896874993221643)) (node (node (lf 90673421238059478307602444) (lf 8412697194487219961932) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 122060287918278) (lf 7969930297422576746566) (lf 122060287918278) (lf 122060287918278)) (lf 3227927) (lf 900814488306286616))) (node (node (node (lf 112710479126669) (lf 1026906483658850332) (lf 112710479126669) (lf 112710479126669)) (node (lf 14161600707) (lf 6494001586253917896712) (lf 14161600707) (lf 14161600707)) (lf 123709890961617) (lf 3482023)) (node (node (lf 48930482233353) (lf 8265096202707324796972) (lf 48930482233353) (lf 48930482233353)) (node (lf 99135754527523827993837576) (lf 7305793441184017317910) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 8121032807) (lf 981879282806915083)) (node (node (lf 2886000675) (lf 954875276826345536) (lf 2886000675) (lf 2886000675)) (node (lf 62128917192777) (lf 8191246172719034187814) (lf 62128917192777) (lf 62128917192777)) (lf 1859795) (lf 1035944469373550603)) (node (node (lf 11745452199) (lf 981901275053113428) (lf 11745452199) (lf 11745452199)) (lf 15101272277) (lf 3522857) (lf 102262098051096)))) (node (node (node (node (lf 1597587) (lf 112158239719448) (lf 1597587) (lf 1597587)) (node (lf 11879678096) (lf 1026943868396666976) (lf 11879678096) (lf 11879678096)) (lf 6241869901) (lf 3195205)) (node (node (lf 1433735) (lf 8265123215508996046876) (lf 1433735) (lf 1433735)) (node (lf 125907840344261) (lf 7305766411889671651336) (lf 125907840344261) (lf 125907840344261)) (lf 15369789603) (lf 3383707)) (node (node (lf 10478164982626875817996) (lf 900822184887844922) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 44535388921925) (lf 8560081971703559094304) (lf 44535388921925) (lf 44535388921925)) (lf 16040681643) (lf 109960223064128)) (node (node (lf 7046832165) (lf 1035953265466703936) (lf 7046832165) (lf 7046832165)) (node (lf 1745107) (lf 7969885249331675054128) (lf 1745107) (lf 1745107)) (lf 7449862207) (lf 123153356161035))) (node (node (node (lf 319495) (lf 125352379449368) (lf 319495) (lf 319495)) (node (lf 12752216218) (lf 6124994647185017716744) (lf 12752216218) (lf 12752216218)) (lf 14832803997) (lf 3359067)) (node (node (lf 14026940557) (lf 8043618180232095678508) (lf 14026940557) (lf 14026940557)) (node (lf 13490512067) (lf 8560262102494514708488) (lf 13490512067) (lf 13490512067)) (lf 1062977070778040516) (lf 109960223064088)) (node (node (lf 6375596055) (lf 8412634134196832010298) (lf 6375596055) (lf 6375596055)) (node (lf 114912724033677) (lf 972870983906312228) (lf 114912724033677) (lf 114912724033677)) (lf 1941677) (lf 9329115200)) (node (node (lf 12550791339) (lf 1026930673720262728) (lf 12550791339) (lf 12550791339)) (node (lf 14295916741) (lf 7969885260326791331908) (lf 14295916741) (lf 14295916741)) (lf 3195149) (lf 774704900767711256))) (node (node (node (lf 614411) (lf 7527109337371195686940) (lf 614411) (lf 614411)) (node (lf 35738356260897) (lf 8781370829800298774536) (lf 35738356260897) (lf 35738356260897)) (lf 53332555735073) (lf 3424613)) (node (node (lf 1286277) (lf 8412616112101741101100) (lf 1286277) (lf 1286277)) (node (lf 57729259986953) (lf 6493974572352735019030) (lf 57729259986953) (lf 57729259986953)) (lf 131407143297191) (lf 1026906486276390940)) (node (node (lf 53330676293661) (lf 1008908578629353530) (lf 53330676293661) (lf 53330676293661)) (node (lf 14027448523) (lf 1044953867785797668) (lf 14027448523) (lf 14027448523)) (lf 13577312605488510992432) (lf 1026932874287022156)) (node (node (lf 129753983303820) (lf 8412724216084984234060) (lf 129753983303820) (lf 129753983303820)) (node (lf 122059885166742) (lf 8560262136579375169606) (lf 122059885166742) (lf 122059885166742)) (lf 3375389) (lf 1008900880973791256))) (node (node (node (lf 112711552835717) (lf 8043681221830785957916) (lf 112711552835717) (lf 112711552835717)) (node (lf 8338874188302428700867) (lf 7969741112153366380552) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 123709622460577) (lf 3408249)) (node (node (lf 50031738724379) (lf 954857687056285740) (lf 50031738724379) (lf 50031738724379)) (node (lf 128107132035269) (lf 747682203089272858) (lf 128107132035269) (lf 128107132035269)) (lf 66527500738633) (lf 94565516541959)) (node (node (lf 124256223805603) (lf 1035940071326974016) (lf 124256223805603) (lf 124256223805603)) (node (lf 101553901350691461298487312) (lf 8191327237512327004198) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 958549) (lf 116556286296075)) (node (node (lf 16040583343) (lf 1008922872817385556) (lf 16040583343) (lf 16040583343)) (lf 123159866671304) (lf 3391789) (lf 116553870213144))))))
set_option maxRecDepth 524288 in
private def p22409 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x44e087811301ae1042666c47d0b390c1e1838054993f12a464f4ccb887e167213cc1f3043509de13c82770af111ee23d816c999309cc1574cc786c20b22662c0cb0439330e17c82c8998302f410e45bb8b7601ba65fc53d0a5132f624d84be9977106c34a4cb9887a167265bc24304b932d60f9821c86c707cc0a783629847053c6114cb38aae32c62508528995f0fe41cf829c995b09cc1594cab88521652654c36f18cd308e0ff8c22994f126c2944ca589421392651c32d00dd3276049809104b9325601082b086fb17cc1be4c6783fe155a617c53f03b530b630d859497cf05140b5469f8a5e18b234dc1ff04b91a4e29e859c8d23165430d826284e709cc13885788d1b1a6432b84608d1703340754683825e327233dc0590cf519de0248c2c8cdb02cc64a435786ae319a335c4e9185d189e1778626809b00ec02644b38afa12ca25ac57d096901c602c8070835f01740d742b780820ada15dc04105750ae602082b8830f00fc0c340eb807a03aa037c05900dd0ed62bf83b4877315fc1dc43b78afe0eda1d9c57f076506c602e81b08b1315ec2c4458d8af616321d8c57f076119a61258be6896f15f425b44af8afa12ba258c57d0961197e34186688cb31a0c32f462d8d261a4230ec6930c5917fe34985fe8bc31a4c2f045f38d1617ca30dc61d0c35183630e860c8c0b187430245f78c3a17da2f4c61d0bd1195e32c86568c8f1964323463b8cb218ea2f3c6590bcd18be33b862e8c5719dc31546618cee1982333c69f0ccd183e307866c8ca3183c32846338c1e18ca310c60f0c411936335864c8c3f1a3430f45958d36165234cc6990b291a4634885948d1f1a3c2ca46978d2e165234ac6950b290c6e033831a81130184044408780c2021a0c7c047031d070e03281c29813019460442c980920b2202ac04300a902160308084810701840414bed80c62fb2088c0630221043e031810e822b018c08a4ca18a82167264fc4a70045180633b8600993b02ec0b54c9b88f23266240859c992f1164637c3a7082d2fce29f81dc80db0974048821c8053016405681cf005201b22e6c063029a0d8a045c2c507b501462e6808a805b00b4021805086c7032c1b180a88cf731bc038462583ea0872311c6230b6d172e2bd8bf28b8f01940f780a88007022c2e385cb0d1619ec2db8625009a000c15b4c9585ca0dea649c6a10b41324604a821c86fb18c41be45d18ba2022a647c3c307fd323618e837a8be7171c04545c38b8617ca645c09101460872314c60f0c5131be637808a8b8331fc13345bb8b761702644c1f304b906b602e81ac990f052c1144c8598ca06942fa868498cb15ec6324c83849608241334c81848a094c13046098d261822060c043005e0302061c0430185193e319860f0b89170e32785c298ff1a0430a45af8b5e18ca63ec58918f7165433f86930d2117d633b85f498c7022c631804c8b1715ec1cd83ed083a162a2d9c5b30c7531e61cb846298cb16042c446418d261902624c21104c12fde6248bf68d031a0c34045cf8b9e022a31ac6930c69030e0618c6498ef13b46034c6d86de1162630c0b918d917e6048809718c117260d7808b0b9217e22f8c67b0be116ee33d85ba81d300f40744051817201422d5c03d0b55181e34f86068b7f1a342df4c758d3a1692605c57b189a1a762ca8c0b0d3931ce5f7865a98e31a342fc4c6f8b8e1a2c2de4c6d80c200b404145af811616bc2e84c6b8b96022a634c67b0c49319e13582ba98cb00bc02845d78cf6175a2d5c08b0b9616ac2eb80ea8ba71a2c2e94c6398c616da2f6c68b0bd9188e34586228b931a342e4411380c6044a2d6c5ad0be5045e03180d5022d318e34585c698c300cc04140538086014a33ac6a50abe16c62d8867498bf16042d18bf10b0d0306060805098bb0a8c1e34c5b80c6045a5f9c58117e53166052825c853b0a7462bc43d078d31560bd85788b170ecc31d858b0b6716cc3434c53884e056c2314c5180ee0d32627c0ff024116d633e85b50d3a31362c085a4989708041304c498ada1692623c61904c531160b187e09887084448a4c4188c230fe31a86930ca530f62bd858a987710cc2ce46378d0618da61cc0fb0bbb16cc2ee463f8d3e18fa61bc44100ee05a40984213842605841334c358a7a10cc18a8342986711841cbc6810d0619521c7c38f012a0e5a618c00d003e0aba60ac275182930be6178ab705ae2aba617c62715760b6c556462785da0b5455945d98c4e19ac2ec4c2d859230ae26885789853026c0508022984f15f425b8c258b2a197c341869498470dbc0544c2188720d2260fc57707b111962228464983b010c028464b8d16192a0b8c439069905b60b8809102d9306e2a2859c9833031c10e4c1783ea155a60ac06706ce0c6a23dc48308f61672609c47108d6167219ac06704de0cd41af831a9823165413086910d26184a607c4410b39303620185950c7e302e34f868e981305e40e14c078af616242588c058cfe1976349865c9807107c29c8c0183a22ffe2ca86010cee1a5a5fec54517f710e42ce4bf980fa16642cb838b006e0d325fbc41b08090e161c2838d01512fd62bd858109ca139c274854717e716242d18bf18cfa2fbe34f869c97db035c08843a587460e940114beb8a6608342b24be9848a08ca5f3c20d0a6607422c3c57b0b0d) (ReplayFast.packedGroup 6 0x118a69ec63b076134ee22083488a57155c2954d398a8e168a69bc62d1a6b19fc2c64d3380ce019429a8ca70df534c6030806503bd34be03080651a5b150c0ef4d2b87fa0f1a694c06700ca329a568ccdd0d292b1e56381cb038e2b42563cac703922d0a63dc57b18f6349e28385889a4b13a42604d2387360eca690c06700c610c41d08416899f133c2bc4d1f8d2e16c42ae4d1d8d2e19842574d1b813602640338065196732cc293469d8d3a168a68cc6970b62158268bc445080934562d983b29a2716c434b4d019a021a5232ac655076105e60fb8179031d3446320865308c5330e1368cc28573132c15c4d0f88661dda686c5850b45342e00f8c0b074a039a684c52f0f6934162a489c699cb1074608475f89f612dc60285888e8b0afc0114741808a3392186c3a706190a0e1418741050e1d7a141c28905061d12681c24b041a304267fc55f19f716c434246238c460ada67ac52b0a7a0c6a672c04907b9337e32b869898bb01940fc80a8835b14f4292417582ea072c0d64c0b894615e237ec3670df92f16128821f835608f210bc21f0126085a5c4c54909e6157a56dc861049a248a3dac49309611ec623187a18cae1a9a3ccc437078d1e262c0858a8eef0e9c209476181a2043a05cc0b90f691d1e1d0829c8e6b0e841e3411d848a047238bc49b09891bf613a82c88dc3150c2ce46cb8a7e1672359c6970b621592043c0bf010d195631d86988bc7111420d846289ff0c54667440d8212090a198c6350cba12bc2b883b0823f10a41448332823b094c11b40b9817204743bb84290ec2103419883990aee047c3d0854109fe19fc67c44ff8c6a0ed414084c4823f0cc41cc840d017204743bb84290ec2108c3cc811f0f1213fc33f8635076a0a0414387470ab30e1c61a4331817204743bb842b0dc2047c3c484190b2613fc33f867d0c122fbc1988717021215642098443189913fe67c840d823a1bf43bb411d823e1e241d080b90832160407186e1085a1d8408e8589187a0f841e3829d054e1d1c27f87a0823b1b8408e867e84730a9c262411d8172164c02c805b0bc2047439a81590d95047e05c8421083a08e205cc05b00b210342c880b9024a195205cc5df00b6047c3c4805f0c7e102466d8777073202e43cc8ce50bc61a042c08c5d0f611036359840d0dc2093439a46fd87da1b2a359c11f0f1215ec02d805f00b21a3c34c863f0bce336c09282388cab1b84206c11f0f12038c3bb86cb07da340a08fc3a7023e02e43cc842f0b02103432a87170e6a0934370810901c6104c3bb86cb08860fb467f4655848a1cd22bac1bb048510362bd86990bce10bc2bd805b00b21a3c09286070dc20cc438b85590212302c221841284731b840718776823f0e9c05c8799085e047c20887b10a6215d208fc5810886047c35085a5081a08e438b440d8886160408f86a10b4a09442d08547047e103411e865503761bf232ac52d0a6e1e8424d85228aeb0c543b0455984a21146084823e823f113c2288591085e016c02c85e10c12049437083310e2e042408f433180b6017411b823984a61cd208fc6b300ae08fc12181f90152059c61b81310ec201d429c86fc8173047c3bb83e50caa02e408f877707ca1564681878900be0164230844315b619fc2f086090c3a18d41d98575047216441988761162b10cc18a84108473016c02c805d024a08e43708717160710d41864adb823e33ec3bb45f98bce1a622accd03074e1e22203c65308c1047e08f80e30dc2056c365430d8212104a08fc0b90b021b2c1f98467072e30f205cc0b907e61b2a05cccf50eee160405c85870cfe1a1c32b811f1a0a0c3208fccf50eee178402d805908ba047c186c0e30dc102e667a87770d66015c02c805d0172101c3c485590886117418684310742104c2088037078609bc06880230bf22b340bec17d0af117e60688037025a0ce404280910176043c0e08b14861b1acc02b805b00be016402e830d0bf20fe43a383770f612b6624f80228ab316042ac8c3c880f160402d805f088a337c20345f997122f1456c8b03078e00cc068812d081e0e945f68115036e17e2186c05b00b20f04218843d087e2b645818033010a03440488110817313a467a877706e2017c02c828105c61d1c684830d061200bc1cf83c7053a10c421f8c1515b602e40424d0985c61d1c67a83f90eed156633e8bef0b4215643d84d07888a101a67ac3e51a0633d43c44d0598a61b2a681c05b00be336c1cd86431a0318dc1d94cf587ca160467a83710c6a0ee41408d01186a1d8267fccff187934061ba87b099ff160433e8bef0b4a33f6128823e99f70f9467cc581187933de0fc825c99eb19fc61e46558ca6195431a8681076615b461e4cf382c6119a678c1bb03bd33be14084ae99db127c24e802299d70dc42304cdb883a336a674cc7f04c5059e0b481670151317662e858899cf08340ea4c5d8a0a13ec3a387a107fa3172672c05b00be106421784370f12336c3bb4ce383761492670c1bb0479337e3218cdd8d0230f266dc39b08113366219841686af00d4042403d807a0d5c2ec80ea8ba7174c2de4cd78942148a311c6230099335666a8b9f05d22e4a66ac2d305ba2e5a22ac455074e1042669c14901aa043a668c5450695123604a84a118cd121e2468599090d333e1d3842f089a1042653c53b194d)) (q (ReplayFast.packedGroup 6 0x2df42388ba096fb01246b58b9d05de2e7a5bbc09f05b20b745bb84711ad62e9a5bbcbab17c52d760238b5d05b20b740cb8b7f08e22dea5aec049008e065c5bb847116c92d461bb804900862d445ae8b6514d235ac57d4b5d80862d745b8ca6f008e010c53f8d6b03222a525aec043008e0b5453e8a6d1ad62d6e0c88a9296af16d463244f59aea005400584f4878b005400583c508720aba5a8c2cb0142023c5a8839296a72acc1678aaa96a30dcc1bb874108e211ac3494afb83222a3a19dc01500160cec1e282ae95731674558c33d07250dde1b982cb06ee11dc30fc47d097302840478693072511a61e18b5086ef0ddc2348d6b0c3d11a61b9837715622ae4165846908de12e41668afa96a31d546bc4afb808616743aa8771955614ec28a475587862d6a25ccab106ee010c1b98ab9157611bc23482cb0b3a0f2425c428385061d54142877095730b2c021801500160b5c1688aa715720f0c1578b5b08de35e2558c37706e60b2c0248043002a002c5568ab108de2bec1718b5715492bee021837700922ac41e4837700860124559837315620b2c57d4b2d883a348a57dc46f08d2167425cc579097214521bbc37306ee0fdc16982e5059602840478049008a2d44236847f08ee11f457d8b2d01e21b042ce8287072615043634b518092011c5b98b4f83262d4a1bbc37306ee11b4237846907ee0b2c02480470b3a2d6c5a882d916de064c5a74b51808e2dc40c98b5096b7005400582b30a820aba591cb2105b22c8a5abc3c309eb0acc15785411af10dde024804706ee2ddc0c98b5686ef0b2c16c82df06ee11dc23e83f70142023c27a8bd10b3a1d6e1c985410a2913d600a800b056632841574377808e2df40c98b5c86e70ddc6c983771b1e0dcc3cb879d09ea2d6c16580a1011e010c3ad8d9d1b291d6e1b982cb0a250dce5ad82cb191e0ddc6c78b5b1b32364c16580431b163594553879b06e61d6c6cdcd9b0a29362e5ad82cb00920ddc6c78d9909d2364c1f0879d0142023c0238043059a0e543cd8a7d0b1a1a142d88da10932139c2a38d8b0322158a6cccd930f3a0b2c050808f008636746cc8d9595560b341ca8aba96b735d46c783770f3a0b2c050808f00861db41f48b5b1b2a2aa41668395156d36561bb879d0eda0fa40218b5b008a0b2c02482811aca19ac2c6867f0c6a0ed41cc83da96b70ddc3ce876d07d2363c16582d916b5363e6ca8d8f06ee1e746cc8d9f0092010c5598da1859614526cfc04900861e741658d991566028404783950f362ab41b9875b1b3715046c14d998a0a1e6a6c7c3770092010c6cc83711b3e0f0c5b28d8f1b35367e1b8879d0092010c3b683e91b3a366c5b24d9d8596323a6cccaf91b31363e1bb8d8e9b330b2c024804700862dcc5568c8f1b31366e5578d99832636625b2c049008e2dd45b28b729b332d541778b529b2f365c17782f117bd365e5eb82f317b536561bb8d9380961b126c8c0a1011e0e4a6c7c6c507ea1e726bbc5b30b0d2be61658d6486ef116c57c8377059602840478049008635dc1ca8aac9b1b0b445534d7786ee2be46bb8d8b859602840478043072a29b26bbcaf90596028404783951aed362624c84c09b0f15dc1ed4d798026002c60780e69aef0ddc0218d791aee2ada6c2c4cb0aae2af26bcc04306ee0b2c6478aa705a22aec6bc8a931afa360e28a8513093213126bec09f011e14542a182189af3010c023819114f92be61bb82cb15f235e46be82d3191e02840478047072a064c5b84d7d8142023c0248047072a064c5b94d7985960ddc6bc82d30142023c024839516a535e657c82cb191e0ddc050808f072a2d4257ccaf905ba0ddc1658b5b8142023c023839516f6064c5ad4af99af20ddc16580a1011e012457c4d7787de0f8c6ba877c95f30e545eb437786ee0b941778d7d059601240228d771ade2be46478af701e22c826c0c5810b4135ee18a852286ef0ddc6bcc3ef07e21b3a1bbc0491afa010c04e808f06ee05bc52c4377859601246be8043155e0ffc1bb8d7902b635ea6bfc54501020d326bec37705aa0b5c16687b90b1a19fc31a8d7d0ef2108c1dc4d7d86ee0b5c16a8d790f721634343865718a635ee07186e29a87094c626461f808e010c5408a7103222a5a2dcc42308c50a3e013804d051e187c2dc4b2b8a6e350a57cc049008a0b6457c80f1165535e63628d7786ee1b325b1c21104cd2cd659a819d16c52d96024804700860b541778a7a966f011c0218a7d166e06745b24d738322064c54a4b138142027402480451ae61162576c047008a010c53f8aed01e22c4a571c047008a010c53080f515c535d60248045073e0f6a5d5ccc517552e866628ba09ae70e9c1ed4d7188661a4a6b7c09d011e05ba6b6c2610c361aa26b5c09f011e08726b4c4350b39359e24c84e49acb02840478394962315dc0bf4b0f961e0b645884d6386723586137831a8d1704e4345427d875209f42bc4d5f811e02341378037004535760b18ce999d216326adc047031e00640544d598cfe19742574d57873e15e26aac02f00a5354e18a834a9a8b12646a24d518b32165c18883489a9f106c22284029a9b151404081dc9a970a5415280229a9314dc12581810412075a658c06700ca32c26a3c2010abd19ce32c86729a8b143425f4d43830212da6a0c06700c610d420a4d3f99be) (q (ReplayFast.packedGroup 6 0x5343b043bd8842313a1ddc4a50045035e06b840f18b5028659a819701410ec629e84a70626148a1cec1bb03b50dfe01a808285ef14d425742f58b06124c6ac8588857728fc0c88a3c843710741cd83b0843316845f88c3c83c72a0c54c819114e5059666f846682c30834125826681d303a417282eb17b503a65de82f1178502b621983488143064c5a24007800e11ac10c84430596012402283ff077a0f7a009c0a1013e155a004ca5714b60b3452c40078012001c2358219013e02740248045008600e422d80e902ca004c0568aa514b2291423f8c99027e2ab43418351146e016401580af065a306454781e306fe19ec2ad81c9156a146454440ad80260b2c02180ad14ae11fc64c82070ee102b602180ad08fe0b4452e847d00260b2c2ce844302c102b613482cd06b2028404f809d008600e410d8a5b027e1a0c51c8c19152602b431482bb09923612056c05903c602b42e841658012001c235821905960124021801302ca2a9417b8ab305ea054c221861f0086012451b8aa509162ab42cb832d069a35ac3b1872103c22a3c10686f085eb054c22182f50916165c6c142f588fa0bd42ce42f7808601241718aad08fa12e217ac0a1011e0d041c942838092011c27241658432110c0a9801302ca165c245853d05963642009c013001610dc21d80e682cb11ac00380090086167423e820702c9086e022804314860b34523420785ae36320b2c21908862ae4003800908d60fdc262821b02ca081a10dc2cb0086360c555420785960a0a0b2c21908862ae4003800908d603a42ce847d0026002c1fb84c501ce027c04780431afe086c0b28b5b14d9059616582cd0a2a2aaa0b0c5970b36059424540e98012001c23582cb0092011c0218a7b14f20b341688a7d040e2a0a004c46b05960124023800901d20b94175816116e62de46b28207840e11f40b2859c82c311ac0b082f505ee0de623e84770b390bde57c82f582c203a417582e50012001c16580491b062f6a103c01300160f04073843b07fd058607482eb00120584024819316b1058607482e500120b2c6be816102cb0284047875a82c3012427a40e98012001c2358219059601240b08bbd05e22f0c0b280e9164211e4240859d0092011c5b78d7d032e2e4a074c049177a0d440228af701e203a20b2c049177a011457b8d6f1646117407886c482c30b2c050808f072a01240038009008e2dbc0cd8007001201240228af708d611fc59080f106e20f8417a862b0d9e1a142c6400980960b4c16f821908d6110c00440e9827e0f8422d83f70d9e1b042c6867f0c6a0ed41ce839b01d2112c32885da80130f84024804507be0ef400485b30d9d00261f086c115720ed41cc8578800f08642218049008a11ac16580150016001c15783bb07bd001e165846b0786002c00a82b30eaa08642218ab90982323c17b828107c211a42d7816509fe05842828009000d05860228043026e04fc51d40098bd611ac1f083c30026002c00a82cb05661d5410c8443157213042748c8f02ca039c2208ab108d20bdc0248047008a002427385470452094462f80430f721cec1bc816114b5002610380a1013e010c2ab85d7099600222ebcabd016a297a103c047008629f405a8a52800f0d6401c820718d631a42eb85f1000e144a004c7b30f121dd2003c047008a010c26482bb000e00240758187147d081e2748049008e192c12885790a260e64273854717ea1ee439d877d040e0ed431c863d0d5716c430d855f0b220982325c047008a08a22f5c219059611ac3aa83c30016005415984431572130464784e907c213fc1408049008a1da22d7c6b50d5a1aac2c0858b09fe1aba0b2c2f7002611ac1e1800b0596086464780e708b604641ac828107c216bc058804b026e14140b284010bd6192c22545af85ee11ac1e180130016039c1658c8f08d211045588d6b05b201240238b0f032e2c6a1bfc5af06fd0bde23582cb002a002c1e182af191e13fc23583c30016005416582b30eaa0864221804915721304274828107c2011428282f70ed31e3c3b485810b1219fc31a83b507320f7a17bc46b0786002c00a82cb05661d5410c84431572130427482f68b6716cc2c64ab9809201142bb83de85ef11ac1e1828107c22ae43be841d07720bdc31c4ab988d60a041f085810b121a1417bc62b00960bda282c6c10d9e1b34361841d077216042828d7695632ac46664469802a002c157846909020ffa27ac19717390b6e16d82e7154911ae1b98218878b0f145df82f317850f1617482eb17bd0dde16982df05ba2f3a19dc2dd06750dce221874086770b6416f8be484330b2c04f837306ee2d445ae833b05b20b4c16e83c509ea086460c848e84330b2c16c82d305ba0f145ae80a1013e023c10c8392878b0f145e6846b178d13d65a8833b06e60ddc5ae84f509730b2c25c44f585ba0b640238b7b032e2e9a19dc37306ee2d445ae804906762d9427a82ef169d13d602482cb17ae0b9427a8bbe86772d441bb80490676011c5ba819316a92ac6050808f15610cee5a882e906e60ddc19d846b16ba0b2c050809f011e01241c98ab916ee335410ccc1b04312dde0248047032e2dba55cc08f059602841c9837306ee2d4419d846b16ba0cf42ce433b96ba0b2c050808f00922f7417482ef17822f6419d8ab896bb027c0248b5d16ee) (ReplayFast.packedGroup 6 0x36c0114d5d88861eca5f4c0811a750f8e5f48975131e0f8c4ce4be99aba0fa41f2896e8083094c5f44001816601040004ddf806e33226eec14504b9270e2208cd089eb13d44e184f7138d376e21a84109bab14fc6ea4407888a101a6ecc2530f1d375e1d784129bab077c0ed80750c49374e2988dd18852304263dc53118f5372e0dd840d1b96373e29f81bb1b9b02040ef4dcb893614fc0dd85250a520dac18d826f09891ece3d98d8091bb23741f483ed0fad237646e83f50fb536361cd841d1b191bb600386ec9b93042420b4dc7835606043344dc5889a0c32095c39b083a10ec07e840519b6110c187848702560d126e1c443090d36366c6868e9b83370420e841f13a537064fb842913b936fe1438503165536f61c583830151128e2bc83bb89460eea636cc6d09c136ee1cd8c098cfe19f43208bef18121012523c581148d2d565aa84b09b7313f450d4db79332092c4844db58ada0eda6d1cda304c1193e1d48c0a8c9b193c1bd444b85120a1c4d5405180a219342254db38d2e18040c08209043e30161258c048cb3196435a4db1888631d23d8c7b10b4936be61f821a9b5708446d54dad841636ae27e855e9b53108c5f84da78c0a19926d2cd9d04c1368e30985ff03a136864c9824b12052b6e1c08ada9b3f060446843f187e226d26cec5b10c2d2a0e20e839b150613121c8c0a50721366610485951822181410fc251043e07420b2c57f07ce05926cbc211119535b629984f10a9235b215fc3a9057e09fa68cc20d04963462203c41b080d365610585649b27082c2af4d91875215e26c7c37519bb141c351c20b0bd5190e22284230b020f9466e86430d46302468b4d8d8c7e1012620cc410435362e321863704353616111823c9aff08242af4c938c5a324a261c49909852eae0b1826693df2eac4f74407880e353a619cc33187935f60078021055d27be4f78425083627224f7c9cb083e27ba6bcc4990af1345e1cd8d16937b26f46ac4d7787ca0fa41f6880e937b0f9c1f589bc9adb082c69945b3841607421dac5b3076935766ae89869acb08241304d5d87de25b26acc839102a0f8c41446bf800e1afa52dc42314b52b462bd8ad08483018c03282409aa7127c0bf4d3f847a14742bc4d3d9ada168a699ccff18c934ae2a484f10ab92ac62a08ab08ac3167c2b04d238c5a184c1334d0984a23042683c15b1a7d33d6019808299bf056c09044ed884e13b2666c4250836275a651c4a50af1328650a841b143d283e6508a0f084222aa650c41b084e229263cc57718f12dfe5bf80d104850aa621e82a882cb092c0b242a980fa0aa41a64c9993be107c5064c8f90e6106c43a4c798316139a63bcc79187931a621883a1078e09bc158c0370561314621288a8989f06dc0ef4c478bce311a626cc4d112610944554c4d885a109c4f14c1b98361094213888e984b30944bd842d10e93096212842710dd306e4ef842d114d302662680fd19f930161048c1093e727cc20f89ce97e323d420d88f697c72f8c20d8421112d2f8e4f7842711292f7e29b862c8cc734f43314bcd88562f325eec44118a12f6620e842913ad2f3620e8423113d185632c86149787054c2434655873619525e0c28906612eae20e8429084627525d0c06b024d2dfe5a2824295b310a434b46678cce19f2263c4930b0631da155c4c709820aac56c4b7d84a2312a0b2c16302c92dee1d383d68cab15fc32a4b7980d2049a5bbc0fd02412dd616283d696e705646414b6f87320eca5b2cb6516de2224212889696df109c21689ca96cb10a4211842b11192d7644e842d13a52d6e4bb842d10e12d660af869096ab30142c64b5184a2098209fc535027d2d3e12d823c968f16042c28a26968b08f40a581108e87001c3a14b35984a12c258dc15f02b220ca36dc6db10ed0e5e23183970b0d1d4600387508e3f001c38f4b0f83f2052c12e44078c82101a57cc01d18b52bde14f86c095b70e240544abd8752008a2e0c5c118792ad62788a790f671ecc3514ab1853e351206ac14901aa0442544c4fb0abd2a0e14083b694fb057c0934a798b0a15242d04a6b8736353a25cc02307570eac2bc433b867612e252fc44516ad296e1f283b8948f16d461e4a4584a6259a521cbef0f1d28ee14f84c494730e2451bc2a106991ed615584c48f671a04632478f8a9234323bec14301511dd6316867f18c91dc629785948ed307bc10e475b8cfe161a36dc15b1009141600386da89db057c09042f587e6357209fc4ed05e900f609f803c878b0dc428243bd84920ef21cec53f0739081e16f820686ef0ddc1e2435b8866354a15cc35b05711d560578ca28e43106c683446588361192378c4371a551ab621a86ac8d8311046bf46b589d63422186c43506191abe29c8d3283ef07dc60446ad82121052341c36f0cd707ec05446518ca229ac0cb8b468ca306440c98a908c732ffc0ea462387f20f1a002c5ff03a9000e27781810a6e1ed2000c00300020014311462b8936189e29d84c08c3f33d429245eb8aca33ec2c644798a8e11e22ebc36f029e11622d7cadb048a0924438455b883a10ac214888a8a0b0b6407444f58a0e13cc4e2433b867619aa25cc33b1576189c55f433b8676365a240c5090a0e270223eca09051227aa23cc52f096e11ae339855e88d3205c4e5815b1111103e1d084128783)))) (q (q (ReplayFast.packedGroup 6 0x27e2522ca4513452cce4c4825312951e6e1e585788f2f1e5c3cd4a61886a3792183c4410685078e29c862c83370c1c0cc4195832a066c53a419983c62984599819903c629845998a649c33063c1144a6183c6067c0d0819514ed06660cc8a6090bb0934122885c94c7046c6a447a985b20b34555478384a635d2233c37508cd1d76694875c887b150421e475d9c861ea4531443d887a0a9c70c47598f061d7420d87588f07107c21287829c8b165430d8dea8f53141c3d44e438a02298a71cc429083e38e2720c53f196138fe2a28c0e9a4714bc69487ae9a0714cc68140e989d20b7c0744b338336068c0d08b32946b026404b8e3e9467109c124815f1a4528be5198e41145e071c51a4e418392072c5324a639a52298a71cce390f0138fe59f825c8a57026c04c806700ca14aa01ec0cd007938f61cf83f707b538ee1e182b294c71ebc27e87bc946728cc53181cf150d38e669087928557150415544bf8a8212fa71bce37084210744304e3790c610ac4a349539c6e254c21388629c6f108420d8864991f323c213842113210436011810d047d38d6212842d10c938ce0dd839d1c63077c05e80849c5f093c213862c951314bc5444c6786d6319a3afc52f0ebd0cfe19f83569a3b124c68e4e278166389a4fdc9fb07e62092716c3e507da20d2715c4e309ce0b1428a4e298a7e372625085249aeb09146084d6f861e335a66cccd91a2b0f042084cfb86621d6a671c1b7048532560078c9498ef092c1304c638a8636225cbc54309812dae1728b9696770c543564acd829a2b320f1c1e31676065c0c98b4a96772cec0ce8b6a982f084447e4baf888a36023cac43f0f292e9621b83f7174700dc1e34337866e00cc0434623873e188a5cfc135016a17425cec57f085618b25cdcca50aad2bc627b8af084d309a42b244f789ee14042838a2495e32bc451484f3144d2bc627784fd1455140e2818a28947b28f407b80f115e128f65cd8a408d6328f407b86b0973703cc54a4a3d94de03cc51e4b6d8aaa06f42924b19829608ec0894af588020442577c4d30af1237e0658392809b009402648a98a6614bc46f4879812202941c9462180d61f9a2e2c6210b890c1e06283068f9f22a43e7816310f11aae2a4878f09e6084435286ab0d5107d60fa8c91182d2b9e180851295a30d741a984608d8b14ec36247db862a33623cec3ed08562b423cbc7970fbe0f943ed479b91fe24441f387e68f2f0fcc1f688f68f2b0e941e3476d863210423a1c2490c591cb62bd8249085a1dd21aac53d181d0ade0a1810e84d70d5413582b68d8b126c292440f8862103a358c0f115cd189e25081328b5b16b40c345878c12184c6f54563884a18b22a5c30f0a45132e1698bc8851f108c1f28c7684d333ec2c440139a2a161a000c0130f2a00042a3879b0f3a1b143968dc907c20fb46ba876c830b09446704013802606142868742830b004c24c86268027004c000413d8a0e082c2998d32826714fc67140019c521e6c3968211011e027c10e86b10f2e13cc5d18269030a1e7428785130b0612ac1658d270d0a19f434485b117de186c0998049008a010c53c85490f1e2e9457a8a9b0ac604f41ac80f5000109a63cb879b0e5a0844047809f043a011c2a48b6c8267001c10884f3174601240228043007206141348b9f151e2bbc5d283051ade0c042a58b9d16322e4c059813301e2009c6314269800e2e8c02280430996157c5d7856315ea2a6c2c88531060202cc1338b9b01e209a41474ba38092011c5d88ba309962daa714c049008e389625084e69c1b084412282609b9314bc2838e25042233fa276c24d09d9270e04089c297c710d46e44bcd979a2f8a3dac5450f6908e62a0823886b714f41ad4777885e1dda6ebc4351bad342e2a18e0c8e6b10c439a43478042342a1a2c3470b360d12713c2e5004e01325efc57d17bd3896280858c9c4715f43164e21883e1a52618c0371862039a70fc037055d38760af842708c516d62da858c9c37094c69e4e1980c2019c1a54e1780c6019c20b4de786ee2aa46f38abe9c2b01dc1a44e13893a0a6c25f4e099c1225e4214898488ab10d422a4655883a1952708c39b076d376e0a7825c88ab376c20b8455029a02a2707ccf7028a052c0984e0d893e1302705c023020a08fa6c5cb5f157e064c5c04a6b9b1629aa5c2c13101b22e123bbc44d0eed382620e841f12ed381e0d58e0581fa08da701cbef0ace1692700c56f0b492e160318022967f018c032824295f32be44ff842513a52be6211842913c52b4e57c81c284df019c1374acd829e08fa564cac9170a2b4c0e58b4895932b240e381cf15992b2656481c9167d08d612982349bff233c21188d29bfb108c2334dfb88861dda6fcc423084a25da6fbc08d013208526ebc1071bad37d61d3857880a707bc0fa8524806300c4029439181220e426f9c2510b9537c610481a884f3327413c475580561d52137c26f004537be1f287ee9bdb09ec18d49b1893626c26b2c24b1ac934de2bd8d369bd7091412982629bd32a4c5ca82d31739379e1688aae9bcb040c2094de38a72075a6eac98f04a625426acc4c1093a127c4dec0d900450f361e6857893633754292480f83fa063a406c80f101a0fcc4d8480f87da0f944074231971a2eec1188b048433160410c43f1937a35641f889fe9bc3) (q (ReplayFast.packedGroup 6 0xee61f683b894ff011c0218a7e8e6f0204399c54503c11b8e10886e28cab14d432a472988421d0a38fcb070aee2c52141c049008a0a0c000871f0886111439483a707bd1c7e39b82830e3e0f84399471f96261d02141c7370e3e0fec1414a7f83221cee0ce8a7e8e671cec2c08c3d0cfa2fbc024804714f21684399877d8a8e3892141c049008a1d046c384430e760a0c55a873285070124023828309ce13a4733450b892613ac25744cb8382090a1e2c3a117d90b5e16b8abb09962f6a16bc3c505ae2aca281c0630ef9120628185010902142c4df45039d32140c4e34e9989fa12026f6ca15088a287a562c2b3055e15046c4440b80b2017c562436988160da46f64e97847a316a74acd871d1d3a4e104821112393a462be857f14093a3e6c884b89d1b15e4745c3af075a008a605c27b18153a2627e850113d911661ee83a708b13a1e2a28e5e86d7141c50e41e9970e0dac09941af926a0fd43fb417782ee07a40d74e858a7e12a40dc85249d0706ec5f94c7d8af631f2341c0650d053a061d383d8902f10b440b4b5d96ba10ac21488929cff0c5c217844f082939f60dd86c49cf713b421385f886ff0d241bf83429cf339e44f48539122d39e629b853511e539de298868e9ceb0c547254e73837212a40bf4e718c560a7c2894e6f80d20492736c57d0a5e1d0a11bc1ab046d2abe2978aae9c03014c6624c4786ea15921decc47077936a61f28b2c9b1f14346c44d7f84a6345a5e5c4991ca51a9e1408e528c930dac18d460d8c92191c30686a71795346610888b49a2f098c63fcc7f18c907660c7817903e2076266ec9430a6a2592661c52f0a6224fa3ccc39f0f3130ee2688cc296b3109c5ac4bd384a62f2e7008234964f24f4213885e88bb2f4c593845d17952f0610e81d8977f057c6f54a6194c233e2440c81b0a5e20721e0c86d02c6220215bc3c1056e121a087c10f082d2ef62998d7e974b14d45e047a982c639b216bc2d70f512db62a28c3a868f12945b6404d81560132088c129022105261cf8ba4822f052408b433f817e0cfa00dc01b068d28e62998d188cd714e46c745b38a66337211ac24504690fc622d8da886af107468b407380e628e216ec5230a520db433540bb81760d5a16ac5b307e20b7416a82cf154d16ce2d98bbd05d20b845564bbd977a0bbc55245b38b662efa6dac0e101b60eea67dc6810c6e36d42c44655884a0a241f28cfa864b1a6432a8647064a100a736cdeb18fe175a735c30f060d119e21284669cd308041b885649ccf151c3d94a858a622a122dcc16307ce16e2732c18b02fd34062bf8d0099ff33fc2c44e3b8a92172a69cc1591bd52f062148bc08eeb15ec3ba4bd78a661a52557c24d0d29298663f8dea8b672abc5eb44578a6616ca22ac455062e02a422b8a6097ff093c035842d17fe075a235c20b08d5336618a8cd9075e039c62ec03700660d6a611c5290a462e6e0fd85568ce7152433945c980ba1722521c0371c751c160e0817e8cb7290c32d467585361c5a2e2c4931cc10a3629d8716805700ac14685c500dd1896248856b1a7214922ebc3f319f1112e22589b3050a2742267c6750b4d12360ff814f0bae04c41b7825d04761234023804919522e6c04782510a8e13a431284cf184607641e4850d0b96011c02280430f561c1436781810d622942611c5cb0ea112366548c23091a15e42eb81ff029e04c4031825d020a08ec3278c5d01be008a62ec18b1621175e21a843b0bad308e0a781ff06de308c62e8063196d216e1d0831519b11d161ec83d701da1d120a6c14d108e0914422414d8496091c42d410f821e04540a684109cc7003c00e80e69af700740108d7d05560aca6b1c0df01b20eea68ac0371959305601a8cac8d1b3054185835f06350c9618f83250d1934460198130957b034c55e4c6f9a2a31ba678cced1ca5050e12485f9077904460688143022102160198084970714e429a8902961b106c2228d1108092c2629481df06d6358a583c53d1af5294e01081c303f60ec2528ca5114a629540c98b0c94a706740c88a5294a32c245288197160d11ae27e85330a9211ac0014b3d8a7e33c2542c3750ab906560ca8b8316c2064c5614195832a2a140d08b3c9cc30a2417b45998b320d32716c15904c6186c21685949b4b056467440f98b1a03e42ee86868ccb0e1c36045f78a02060429b820909622d54332861b0bee320c07b81a895ab36942af4acf849a09144314acb841a31da43fc42b10fd27ee48e891106ea23ca0e4ce2d13f5071e0e48ad51596071c5674e5f870e05c272ec9db0a6a284a72dc14d18b5396640b881907ca207a72bc80f0a492abe1f882e5155d39562a283928ce714bc27584930aba19cc2574e538a8613126c6c5470d8932f629d81c11a9632f26a3c53f1c52076c2a38d4697d3092c5ef4b878a7e06ec2944b41862a32fa041c5990b2e0d0c1a580bf0105073e2bf8d8c839715145f441c983922e1c0e58b4a8393073c0e48b409ca3155c1b585289c9f018403e8e0a9c9b0c44725c53d19ad171e6b585c698ab31540c74d778a7e07822ecc4dd0af109ae07585d904d5136e26d857898f331e465140c5818a0152406c093012a155a1f8c3f115520b645e343f1859a0b4c55b43ef87e220346bb83f507de2082724c7e11c8f14e440d4e438a6a1f626f2c3ed07e6) (ReplayFast.packedGroup 6 0x81c55282e315592bb612788d4925b24b4122824b118d24b646c824712592bae215842911212406122824b11850fc61f88bf1083a240225fc299097d07c60bc81f095cf0eac0734ae580461b1c6c846238b2e188a571ce510d892b7e2a181e095b7127456d40cf819e08a20f8c18f03e2076a1b5c36b074b13a431542ad89320ab41d2483589360eaa3e7c1791cad1a6e3e7815902be20d20a5c14b0d352b6e24f8a54957b092c12688529573235412389289257235c123892a906720cc1f2882294ef0a4c32845638a6a158a0a6c14d14ee092412788b6956710b44e64431874210c46374a87874215e21d2c3a50af12a0612c825b015129fe12588c08037004400d4a5581ca29521a1c343182a0d2253bc24d029929b62bb83d109c1188e2cd848e8777160420d844518650dae2808af10902141c1b5875d09d20fec1628a6d107a284c2c0858b140610dc31181491c7a0a4c076802307762942538c0ed0ec529b62268b7a94cb14e45ff4a5581ba008a3a2c2091901175e215841d11410f6e2988e2086d70dac57885070bae12041ed8a0313421d1441e4a51831613923a2c1630b021ea41478965088611141868a1287b70b143ae84e9073e0fe41ed8b750e8a03bc6fa8c6c8baf0dac28388af134220f40af824d07e616042eb85c10d0e068c61c4a478ea2128a51fc24d17390ea61d484a281070c4c0414a3184a218924dec329165526be2508d56923f14fc0728e329153151c6f9488382b2204a1b9c0df0aea04141b9487f8b520d523ccc3f70f3121f62268e8090db0204220813090bb03f420748498b52303a3dcc52f0ee90abe15787b910f90d661ac88a9137d1ee62158421135d1eae2a9855501511e9613b86768f2b109c63e477d84a20bd23bcc39f09450d3e42e834f123d1db673486c08ed3076c66081de84e309c448f824b11711a0e44180031091000600086828a070004281476380023a523adc0011d191d460008e8a8e97000474742dd80020b723a2c0011b69115600084548e83000465e4701800233c2376c0011af51b8e0008abc877700041dd46cf8002358a366c0010e89128e00084a28d930004727410d80020432363c00119d912e600084b88d8700043ca46bf8002382a35bc0011ab109be000826e8cc700045c2465180023782325c0011b7918a60008ada8557000415545db8002352a00dc0010035059e000816686c700041b145cd80021732054c00101510e1600083848047000401143a580020e922dec2110b5709340ac82668a0b13f459544e380fe077a239c24d1c590dce075813286b314dc29788e2869f0914124886c860b060422b41138226105215dc429051219542b5856d0cc60bda15ccba50eb509ee1f6827a855f107443f42838a8a373213dcba51a6909c61238245119509ae29082428327070411e4089806602220bbc36f192d05be29e83151682149c2508ca882732c5459d857708660c545a08b19082904be0008e8b0eda008a094c57901d7000464f409d81be0272066c1611b3a2ef2063c1ab1b19027e0db84410102027c138827b19a1027e00080d300450276000840d160606dc745408f852e315a024c00101be26f2023c0c70ed101160c584e2808714d471040398a7e1492014c43b0d95002e2c18c7c800f0b4c594400185061adc00080390ea21ee4108850d0f5614bc2748049008e001c30b85b10efa157a003c283005200043a887b90422192c128837300860992000c6b70052192c12883e109d2001c141858d0cfe1a2430d8d65000233a4132824d04221c043a5828304221adc014803907c213a418283010a1a1e9437186c10ec62e94071877880030a0c35b80290c96094427483e10b1a1a2430d8d6506e6058c000800b07f61bb2005c02905060dcc0ac800b0087058c1fd8000802b0844544400b813e023c10e80390d6e005400585150a0a12640718737055e394a01cc6b700522b9c146850e805300a40218b710072065c6b58192807300a41b9809f008e2bb459c8c1914fe2d9a014c373013e1afc60c80290326065c0ce8ae28053027c35f8c19008e0114021802905762902014c09f0d7e027460c808f02d604bc094811902de0dcc1418049008e010c01c80cd14ee29ec5268a3115c6083c101805b027200a42de85f3069e2a042398b36819b027c35f809d1832023c0b5812f0252010c1ac8191149e033409c804300922a3c00380eb04d617542ed865118e218a415c8a9b0a3e28bc0bb8a8686b3027c35f809d1832023c0b5812902de0a0c024804314d22994525820f0406016c09c80cd0b560d641a78a7108e629b235fcd6b06e6011c02280430d63294451e80f701e61ac40c88a3e82df0dcc141809d011e011c021800102de058c6b58a508d7b295456f80f51639064e1b980470d7a03d45a4819316cd1af6023804515ca064c57546b7813e023c0238043043a06621b9c37304a2192a1b9c6cf06e61b1c2808c650d12186c14185cb1aca151c35b86cd04221aac64086c90c4e1af21b9c3730d9e011c022822904a21afc2218b1307c2291a35fc373008e011411482510d9e00043a08ab907c237d452384450d850dce35f8ab30d9a027c047821d008e010c36785070b0216240cc867d0a1a2fbc364837314f12ace1fd86be82cb108c0b2440188020c6a540c049008e010c540835914f5))) (q (ReplayFast.packedGroup 6 0x2142553caa7157d2b4656885330a6e2682568c8d90a5e235210ccad1088e08625e7c5350a6e23aa455c5391c41115622083151c2a1152218cc69086100265e7800902c622aa5c1c98f049623fa4ebcb8313ad2f9629a8537119927365f289cd11b534762be8d1c964703ac54349cd97ca2732004c80b179e21ea003c00916460b940034bb58fa2109c41c4b49976a20520bfc49b02fe2d22709c42913cd156614085589c17110c6f9c5470e3d379e125899a9bc700dc01981709bc310b403586389b9b16a40b3813095a714f4220809100ee30dc1a4831515a536f64218d0310152ed641f828710512ece55d891d0a5e245a5c9cbb50fa12a8e6b18b92953f14e44474a9d95462a7c54e82df17652a7e17582d1153d36d60088ba69b4b14dc297890e9b3b0e3424745178952145a553caa70a5e1f826c3c52f0a6e215a28bc0eb0a2e01945544d7b8a9221026b9c2910a7a0c4c1c383069ac7091c125892e9ac3202c12287f89793042421a83ad0632105a5c9c8c9048a236a5b8c9a9048a25aa529cbc91ac228a228eca5316d5145e075851d0a2e02645c94b3796e22cda4e6c24d10b10af64e685350a6e239a13fc31904fd09d613a82bd18453586297853513d932a671881da939b23e429c89cc97a3358c4fb8421113921c66548870903320645e84171870e14f40b84c998a6e391a5f2c24f049621ea5e7c15b02b226725e4c5310a5e27a25dac83902be202a550cbb515420bac5dd4881910214c429a883c93ab109c4ea4b358afa2cd23e1cc990f85020e14b808319712f1e18c8430972b07fc728452b8a561d2a5c9c4a7155230a42ab4b6b862632fa5a9ca03165a284a161c2c30942187a476cb530a6614c429788ec96a72d4c48a853913cd2d4e29a853711e12afe55387e4957714cc29b8a28954f14cc29b883c952732c455b42ef851a1452170caa705c20ba41778b9485c32a4c1708a8c954f2dac54a4a2f867214a2413c5130c5513e628484f914551de641e8287104d0bce127806b1bc50bb6268879a85cf0374072877885c728bc17182f305ce0bb45534377893614ec16e42db9bce0ddc16d8b52956f12841d4c3ab0752008a555cd6118450b6617282d9172528be1718a2f05d20b8455d4a2f95560bbc5e443eb838e0bcc51742f191ba23fc1f587e6803f007c15942e385e22adc17182e5157d2ade55b82eb17c92d9e0c08a6496930a341378ca6967339442924aa98a4a149c03380ea94df2cc455f80f115f90bc65e78bc705e22aa239dc73b1ae629bc0cb8b488e772d9c39d8b389ad700dc5734ba7806e0aca5b5cb6b174d004600f801101cd0b5e59f875a859b2a341668a8e81d303a416b4b5386ee2d4a6b1c42b083a229244dc9f50842226a6acc4350dc1199e33385889a97109420f842d113d3506426842d11cd34d60b38d109a17342c216841f109d342e425842111d12ca6594842d083e218a594c93b0842217a4f8cb2912f21084437487190e210844c245d78bae27c421088988dbf348436f84210f0d33c6210841f111933b64bd8289130d1ffe3ff83f307da261a57bc38715ed336632e8635095e15c41db4cd187ca37f2654c42b19512ca6216841f10e529fe594824514fd1d666908758999b10a44754cbd884a24e2654c41d10e52ca659488d2993f176c7294c99849a092c3df480397b6204a3ffc7ff07ca200a637c2a30f9931b61088c8098af056c46942658932355a0abc15704c9011e39b8047050531461268da4987b1b0413781ca8edb1db439b4b71848a092c45d4b37919a091c4904b1b9a5e150c35b4adb88562dc240cc24d0496213235bc0df0d6d10f60af8159103108e611c843d15b5222e59b888a8f9b037407287008ddb34bc2a18e131a16295236dc7cd16361b6c4cd4373967e0dca04ecd4101390aee1f282ba897f006437642ab897e0aaa022c4a50089142e297850a897f127425f440b80b6102a61cc57b1d212c26584852490b710cc66c4455874e11523a0c0650e811bb600786ec848310cc42d410d848204324d8c53f1c65229e29f89b08e0334bc38047cd90ee1f340b188a69867092c12287d292db25b41f683e90ff525b63ff83f512d9305660a88cf048e248a60ac24b048a22f25f0cbe1049a09143e047c38f86093c3ea4be18f8609243f44bd1919e093c4384bb9977221bc12788cc9773092c126884a976f2edc490824910dd2ede126824510bd2b065e88be105a62b02551cbb915460b4c5db4bff999a326215ac03705692fc62bc8273077e387a5edc3e907ea209a5ecc20d19012e961498a54878f0f1c5c2c3a314a92dee2e3823c96f3229c127890a90cf2de4433824d12512dbe5b7857896f30914124887696b70fec5ad4b75987a170433f82010bc22de40f04b7188521f125adc3a7089a2dd259bc41b11192bae57589d1085a226a566c105004524ae11f823d020206fc054410b82162b3420a48c59256092c12288c496272f644e6841f13e12ae64a58429127d24064808ab895672c4c5594aed93160fb44034ab39566226255ecabd15da21da434c86910aa09244624869849e091c43448339bca20ca594c247124d2c7612387d496332d6c215842910dd2c4e2158429111d12d62b884b48e8f0ff43a34aad885a3142552c9ab085a2212103c2071122107c4514207885a10844ed40e981d2) (q (ReplayFast.packedGroup 6 0x35fc3a285cb157e151c7428a54860b21845b5868310c239a420f842d06d6319433f85ff1d1e2dfc427820703560c12341c68315b7039406e880f1aad1a0e1b58c650d12186c33f865d085a14d45948683167212ba341c281050a34841d08b230de2328c341486186d621847348adb16322aac2c0818104122bac29a826906521d7a430c36b16d610b42148b1910c23194344861b16f332041088aea96d714d45b3c36b0ee92ce62488a86961712842bc4b09977239a45db4aed8356010256dc5350ee9277e4ef85391215278629789e0902f082c5b347c795b6205c3e347d98f7e10b43ec4a9f953e214a555cd41085210ac425470589521c12445cd4b11150dde694837694f712947324a69883633c21d1c4a716d5023e1d1808e93af10746dd43bd84920ef24b6c24d1cf5027e032809e825f25b409742b781a20ada351c6a314d2275c222890a94d32f3c29a844511d11a8e29b89d7088a1a8a4d8c52f19b9252e2c5883c900716044a5456b8ad631f2351cc1b13be2de4401466d87da3962015c329016600aa2fdc1831c5506c663286850bea19fc2ff820b027a1a8c22b81a90a9a153c0d8866d0c6617ea4b6c06300ce105246ec2bd07da0dfe7248c991c850ab675c890a8537126414d8a8706fe0ab21d2c3a503e1152e2a3854a900714e43ba476986d2148a247c0a718b102860508a7b14d1122e0c582288603394c1808b968793122c1e4848e8ec30f5411444bb83122ce224ec2a5052a1afa089c315160e10cc5c38c2306de029408943db83762c221bfc1b91d0a329c2a9831a806b26c401a8b3c83df0c545838c23101a0d941bf400b80160bb46e581ee874b05e40c4876883df002c17680df1a5e026c7298b1b01c607bc1d2850d19910e9600582ed1a5e0bfe04d8e5301b22c6c28982ff0bb507be06f8d2f0136036422080810e6e13041418047026207bc662821d0946072c04880d685ff06e445342ed85da0a3217cccd3190e1d82176c49b001600dc2a18d2f172e0bb428682f904723a6c73342f99d6630c2176c00b172e00dc69785130dda0c0417c8e6314e2039a005c28d17ea002c17f82ec8607200c5ed83ed13650bfe59f809b04e601240c5870485db2fd400580d9167e026c571862b0e0a2c2a005c00b051906be47e8745129d002e5fa80d90016037c07183a51a5218ac09482730a1a01240c582ed12da237463286850d1216c430d82090e8a35940d782510a66157c114854707aa31e2176c00b0c5614346aa821709320bb20e4c53b1b1d002e005828c8137127424f804880170e945fa80df01b2085c04d84c101c60c0c5f88df507c20a042bd8d290c5614ec09482ff1556029c0528b3904ba05e411483d300160fb40e48e0910121fa43fe88010faa33ec12383da839330cc25d8c7f0392121c0a98c8316c61f9225dc57b0b1e37a467d87d90fca0f6c3ee400b87c23aa460a8c7f001612ec0a98487039327bc0e444bb9906305c133400b95da3824005409b8976026c36343038c560c0c2894bf59c6a32a2176c73b05da0f34114825117e92b8e0bc8d848607126c315853b06020c0c10b873b02f21f3c0c48ae29c6b38d41464e4f8a26066271ac2650546209a594c9f1165235946854b299c9e2ca26adc29f05190fa61f4821a918724fc29c88c2964f38d45934d3785460a320e4c1c91a6d026e04b808d0132026c6ad8c1d983a066275cc3e511f13ade29f8a9298c331840cc4eb59aae12a452a41c980160722759c541093235ac262408581260212654c49b178335ac1464afb80ca018404680991781203e29f80eb00ca32a2060c0c11aa913062a08eb10981136e13982b487b3136c40740d597da03541ec4a7b81422bec53d4b59849a2d62491ce9313523a4c4914da38496368a758ca3b0a253abe212842311cd3ab650284fd141537be1f98dee9d57278429889de9d533aa44e8853911f93aa6299853111cd31be1f687f29247082c46d46ed98de144c37646559242248c493865512513a9e298852f12f93a964b584fd12cd224e75288a5083e224a752c42d08422772748c50d18c51cd66908ba50e69070e73181c29d1b060459a42c385820b0a738c5770a45362e738828c970314d429789429617176c28940c397022d7c6c5819101862eb2539cb0b15d203c45394d9d943e22c40af89a2818303046ce8c1c9c3f3a344798531123937a629c85331039170610885c09b4b3a4443d8249125d0b666d28e1e859b37a416c82cc9d4706ec5bf434b84fa0d2a750c8b1084e287a0a1c4210285196632c86949d3f22cc21689ea9af735ec4214e9d870a0c2a13fc27f00453a6e0dc8ca89d330a043784e95940a0f9c50f4e91849a09144354e8f81ba03944f94e8d8a7214cc4f64e8b8a420d12740c575025a2cf2734c9b100662cf24f0ca1d0a6a2782733c29b14a9395e01980e699df1244677427f8ea209fa727c25313e11476075851d0045391e075874a96472f1c52a4abf82c62afa4f9cd21164527664f9841d085227622b5c56b166938f624984cc9c670dbc6114e31944a14cc4894e2d8a5e14dc48c489b913610ac20e88a2909b2134215842111e93896712852f0a6e231a712c8c30a66259270fca1d0a66242a4a5c7f51296162c4aa484d909a10744274e1588522522041cb3f01ca295429e808298d305640904abf82b2) (ReplayFast.packedGroup 6 0x36b23e7c27f1342082c46a46df8412241a32cc97504a624da2ccc5970b310bae2cb82171916171c0ef42df80c2019c1a440f381e603d452e42d185be0b441758a588c4b14bc32c4573800205da0f7c6df14f1044e219853d022607ba21ec533049e1f3c0d8c1b11801042e2b98aed0c49000621a853d062a10f459d810b0aee304c00048099a4a2faa3e7c24f0f891ab62bf8ad8865f15f429c865d0bfe18b4595832f03ad0cde04d85411475027e21981091606090c35681311a22027c19b416f8cfe19f43208bef02dd12ee0bc84bb0f9d1f9640487d5042208243f2496f92de084410588ce92df23f4104898c9013082c10488088d631ac439d48dd836a077a447c88f151606845a148c38412368a447c19f0346299a16fcb2105be295a445c217198a032c445488d814e3242445c0a71ca9007e006801e911315045fd43c18782056c0ac896e90ef2354622890a90c30dac2e5481b9a461ef213fc209188509d613a827e901f0824532480382be37f2262c5db036e354a24fc543093e13123ecc5e3187e2cb23e5c2811cd50a8e15186f08e8f10ac210842d140a28543a389e8821f10cc18a810e8f8f151c24d8b068f5714cc27985490f551f1629987ab9a26364a3d0c4610f4229e20a4c0dd073e052409443cd8af20f341ea830a8f3b085c306c4810a2a2d2a2b1c57d0ac50c161298445060a03fc306478987362c323bbc6c103960a041878a6a88ab14f422a41ad892206b2183c311060d1d66510842513d5196e32d850a8ca30c4c4e1408f811e038432847318a8e1122377c5491a3d1b7e639850a8d873abc66688f68d47352c351445d8a7a2c5418a845c8d5f0c3c65f46a3911629a44ea468386222a0233dc7ab035919b60dc812e8bf7019403081dc8bbb14fc6058cd68ba701fc1508e868b6b10a44c342a994ee1b0a14bc53d05520a5c1ab454b8a7a0c4c1488306852f14f414b8313060d11a6220807d146d01de0dc8282800314f46108523197e01dc0004467820a090a22ece330a450e26040853d0882011c1418737026206d40dc8cc501a2087469d8d5f069905de21e857702ed04be21a8dd7025d0afe1898291094e0afa160c38917b909d6160827488930ec40d681c1004510f618a8be282ef110418a8b0716760424085817687d337bc6378948872f1894258435783261afa195c5371d190c1607f835685f3317c70585b4857b060460042b589fe0092156cc3506b60e2467a428b892217ea10cc07f05420d6a0b7cbaf0a96353a09cc1bb19c205bc09c420787422c1c58a85471ab906c62a381ab0359048629f8ce1037628c2067c28707d100960058025002225f4447824d06d63194344861b103605645b189e68023009400580110362355c1038121019d081e6ab84a70dbe3ad20d8c02500162acc1b580cf1cd2219c3ba40cf86d62af43ba401180220e7c2bc80cf0243039406e880e819f0e7c2bc84a70d5e3ad2008c52d0b220484012800b03620dac00886db1066398c674858d04a21a2430d8267040235dc0ed8033036a039c549818f019d00461b585390b1e1644090802500160ab454f82bd13be16340af85810d0e345c6bf83970cae094446184430d46167c6fe83a706e20cac0b68011056a34fc22e41b18a7214c4090802500160dac0d88207043239a42c7859118ca200c33f868904a635fc2f0861b02b20984416820101fe39bc6bb4219857a240c3c487e0840f14b43bb8df5095212844768e6903e20be20d8c025001622ba090c00b004a048440281b10db6266c1f9836b18ca1a1c32b8467134106c6005839f0e62052406e812882430094005812110ce39a455e4121801600942c0898910ee20143ce8531134100960908b0900490486012812101ca03741cf81291aae2cfc407814c824300941b581211cd21f0c13d881882432f8413d85ae81f71e646778d5681f30a241db407182b22d8a012c02500e239a4341830506d631943ba867f0cba17fc07c8e8f16fe342c6e3820680e30c141b580710d0600941828adb06d63194344861b0cfe17fc32e877501f203ec6bf811b02b235243ec40fb8fda2dcc45d40f993e223340c08b39096101c6437885f18ca1a2430d87ca804b06c45b2836b0eea14dc0d88b650eb20c141b5800b18ca19fc34386890bc218d432b861b004a39a45f282bd179e1bbc1bf88dd02be387410c8a5b05ea16ac093844905160954107867a804b0dac0d88b65060a00944bb893908d235fa012c36b18ca1a2430d85810a6e14b4336802500e210f45ba40718a6e22ec5df8bce804b1a1c32b85dd0cfe17841b5897b0ffa056c07d812701f204846fe8025016601c42e9868a8eb30c141b5886f111a31943ba86890a6e186c425875910be1ea43e241b1860a0dac34181b110c239a463287750d122c6455587c70c362dca430c36b18ca1dd43448b190856186c5bc893883631a0c22d830506d621bc4448c650eea19fc32e886110be39a455587c515d6060459583ed0bee125c0d8486186d63194344861b10de1f2e640821111211a0e182800b0a5e22443418e6911d91a0e1b5800b0f9626c434188808f9714bc4c0475999c22df41ce468382b235fa182c36b060a2dac632867f0cba21846a583a1084a10b43e587590d0639a407280dd10a2128c0018aac8d073194344861b0eb230945938bc704a6))))) (q (q (q (ReplayFast.packedGroup 6 0x385449e4233884632f2107c53f03c230bc03d866c83ab22f421188c083672d945e681378b5235c2090c04710da034409041338882072c2e684108243048424d87b51a5201dc011412185321942085cdcb0265023e047810b12d200d4090408f944e0484515852f134e023c45981b3141210ac2bf824d021625a409b82111a1208f20d9c10b12d204840d9808f039b06ec09c8b7e83670484047810b123e25a2090c08f116604842158a09084228641d08e9f0f6e039406e80eb08b9048648d89a7011e22cc1268209024227ac0358539042e06cc309862d011228b20d9c9a70412023c10788b28243246c0908a27134e082404788b3049a28ac299823914122e74309820e835b14cc6818bc5180104864d38209011e22cc255857d0302299418189ea811f023c5108a2b03aa27ac1ba8121035a269c48d820d049606cc513852f0afa07320eac08f10fd073657886b2824306cc513808f0b520d5409080e308f90486515808f144206cc5788a270a5e269c108810b12d216a41aa89eb188e19bc5f786710cba048417b41b39456042c4b48dcb123614cc4d3824b093614ec0478a210b52332c2ce8355141210644f5857f0d2e0dd42d88808835b023c510810b12d21d6420d81771431023e08589690f6e023c06f81ad01b22c6c380851315c613120d6c08f0f6e246c0d689eb0a82026c75886b6835b042c4b48a2b0a66269c0d681ab047a090c12881091432107c0ea8c04835b28ac29989a70366038c0d68a090afe30120d9c10b12d228ac12881cd047e286407e81b303ab15fc0718a088367107c29989a7049638842ca868f0c6e181431f80e319ce28241938e10811f269c513857d011e27ac29a81b3035604dc48d824b030208244618c03039a28620d9ca27011e27ac29a857d021625a44d387b7047a090c1288109020a286420f8c051236037c1b9853f01d62e52047ca27134e0d545158af10b2e14bc04782510366246c0c08d651186184c30881ab0cba2fbc1cb41b3850604de08581bb12d1023e08589691456289c4d387b708a208f411f8a19035607040828101011e282420e81d51236037c0d9813683ab14bc108857d04960af2047c7b707ee023a0e6c251021611444b441ad821625a420f8dc51431042e4d387b704a606b40e688b30216246c0c08a2701c6026c504857f1456340c21484c113d5042e4d38253048a042c30982328217073445981d5144e0d642be89a704a6091432e86090c5a28ac57882111892185c30885b117de159429f8389021627ac19484ae86b314bc51541d5839a22cc3db82fe839b04640e68e9f06b2184c0ea891b145610f47368a2683ab0d643088bef0c2617fc08c81cd1d3e27ac0d689a704a609140c082090a7201ac513874303aa159c0d58d8d0b450d664d38253048a08ca0e6c9a704a609140e68233989228aa0e6c1cd144e15f408c822b0c2608cc50480dd145614bc3948a19021f0e8408742338c260734513842b1cda28aa0e6c1cd087a246a0e6c1ad134e094c12287450302184c3088a270c122fbc11c8a09173a073408e823301fe15bc50c87c70b4506b60d683591166269c12982451456312430986110cba18245f7843d144e2bc42978e6d09623a7c29e810a887b269c12982451456312430986ed14122e742988d8b13d50d664d38253048a06b421e8a2b0422112c58d83590dda144c5048af71ba627aa225c9a704a609140d68a2b189218445f786130c1219745138af10a5e12c429f810a887b06b44d38253048a288451585a9042231243098635087a289c2be852f0ac630444f584190d2510f63db85430dda356404d8a09150628620d6c91b134e08243a286130bfe094c1228a2b042e19a429981ab03ae01a40d686c5194e319c56341ad934e1d1430985ff145619a40d585330412185c2d8865d048a289c57889b1065e12c42a381ad13d50f6e0ad8462864f0c9c66d43598afe1bb450443318afa205a181ca2b041614cc1278a2715e2060459a84910879083e2d58840829314cc6c9409f938e0dac04f8972826f192c61e409f8fb2027c4e38c650d12186c33e8bef0e9a1d241818935190235fc6a182530406083c09b886106ba1744307855109920522181c9bf0606238c0c082090f390c0e4ef89c706b222141b9854710c1027e3a789c718ca19fc2c08359110a16442c983db049624d4471800b137e204c41a89b306060cc4140844b0d822ff42418471013e162c4db48358cfe197407d474f938e0d6444289bb0b520d5400589ab137e0aec07189b286b3271c4b9824d106a26ec213815f0e9e1dd43ec8d1713be0d6241ac9c706d620d44e38973049a04643ba8421154a13fc4db4835938e25cc126874f0fb20d644ef88831a2d1f6600589c68e9f271c00584808267126c09c81bb02662e1c11e8c670aea2d3c5f68b0a87b709144b940358a86126c6e581bb051a0f6c5a0803488c70f9c3ec41498a92144c27a800b137e05244d5813f0896038c00841498b0215242c4867f0cba1d3c0a488e3000626fc41a82aa8293204c3a7854713be2d5c221871f136e11144dd814913660c0c23189311109277e4b9825104a6338449a49319d0a0ec43a7804888c716044b985890d0e195c33f8635165a31440ac842b136e167c129846309fe04e449849c59a0a2712354c6a913ab186c62449b18a6e) (q (ReplayFast.packedGroup 6 0x13bc19540f7949203dc570456f9cc215c407c42f785ee2e6a2a8c02d03c1147672d83dc832f065c52781911499141e04f820b1b2d08c61268c2d0b5505d60ba87bf0faa057c3ef4175957e315c42340c3849614dc2ff8a631c45018e0318afd044e030a031c06115ba01945c68063160a1a2c2ea8c710186088c5dd823103d605d45af44c1847e01340fb8230886f15f434f43c7886e2e941e3404d809a1fd400587f8809b141c071851d0a0e01341c487d2809b1fbc3fc84c118ca19fc32e81811b7e01343f4451d8a0e1fe42608c650cfe1fb428b80e30fdd145e29a842905123362283c7f9004a2f843fc87c1098216042838c7d0f2a108400984ff0fe1141e29787f6898313ec3fb4461842213020eac1d51ac90fc61f8809e809b092c02643f1902a1fec283821118ca1a2430d8c81017a1faa168c98d0a5e13f429f845b013a1dd42d48c650d0e195c16885af181e35a44bb898506ea11143ff846085a3319433e8bef0d0a16c42978ce1037609443c78d471315005e16883f0801b003400b45098a7e237207cc42901f1120e1258482899f129452844c5883a3842172c5531c990a9e1c58ad285370a9c14d402b85ca00aa060c02f018113062988c46895f093463444838a66339a23ecde51d2911c6250851685e30b2c1784463967e24aa22ec60915d911561b58c64876b25c405e8933048a094c04f89c10b020dac2c489d50d110e762b38d3c86b7151c26742e98c6a2cb216bca6100250a1e14a8d4484cb0e841ad8241025a1f6a088c9e11d5502f605e839d0221020e0718082822309940058265022202f428a8d550332088c571818b08a2128416b8c5d004909966aa80bd124609943f388e5123a012c2848a99050e1452132c923017a0994143c49b022218ac1468513006e0ed416b42659aaa14542408a990c1a06044e0804b107d044622a81110a2a09941438b3f05d209cc02483b583161c12002cd650496001430942e985de0442143c49917810996088851504ca11520cec5450e6e395c0f0411188aa02f4250862b073a15e4240819d0732355459f8199044e088c0c5823f170a044468a82e912de1f943e783ed076a29cc0c082871196084404f42e996962a645798b1f173203c4553845d05d20b942f5877888bb20440c087d6833b18ac2408455094215e405e839d1aaa2cfc4918a990332089c111818b033a08fc5c281111a2a2c7c5cc80f1169111566aa80bd0a262b8c0cc40bd842e2cfc645888d08aa02f459e445595022dea1f4c88d11bd004e493896108aa004c4af404d8cfe08240268bde802725841b58c650d12186c2c082110a5e112c4ae84a10af20e643f985ab10ca038c08d809d07d2004a22ac00b12b5112e2a484f11a6510f612989a8846702bc11943f1965e2c941698a5c80230c74008439784221e0a1b6c05319810be640f86210fa10aae464825311b509fe15582b2826304c46888087817e021a0cecae9033a2bca0e5c3ed165906f612982f8830b0e6c0b7410787162f72056c107062a14f405681cb08aa01f4075851d037a2d02038c2531891000629785330a5a164403886fb154e23b447c83ed0b02349c33f86890c6a190430d8ad104fe17046248c810b5621dc1288e2510a608f411f8001020206fc07e89030c96336c3e5821a80e314c4297859100e2160469386890c3625f41088c4919020944670893e80e30e24038407793860c4c03b804880e30db4038839719f21a2430d81850b0214bc2c588a113260564297859116c6264a0c2c52f19f21a2430d88050a5e16441088c49190206121cbc52f0b220fb42c08d27100a1a24108861b190209840c2c1850fe901c62978591104622642c08d270d12186c038898886db2db427f85a886b3160c33384cc868314343a042fd80f6077217dc25310c1046e4ff898705fa0dac1ac8949068235fc04e8775023623dc29a89cb046e0bec44b43598682046c47b853f06d61dbc04e81bb19c20944632877510c21a242a3861b1cfa149c13089f9040214d474189cb00f21a0a1a0c11b11ee0934122889712920dcc67083278a8e09444304309894e364208dc11b130d0bf600589f885f70564410411b849602744fe853316ce27fa026c5370cfe1a14344865d0bfe0cbc2fa861b1656075c0d48c83004e046c02641a3887210ec012419794962bfc0cb8b00834306840d18ac3033a2d820d1c1a3033e29d20d0cbb1153606845a642f786da0d941844017802e0074538429989e6282a043c3411caa021a055c36105f619da026c04d015616ea119c32d0c9a1d520d9c2fd07961e92063c0c71a7902760d9887f0139075630a8002813b0a6457c809d041227bc0d9836b18ca1a2430d8c771902094422882328267020418a8545160e149c2bb81b50fb604cc6bb409d8366075417b832715f227bc1ac845104a22d5c221809c86b30754193823305320bdc129853f13de2be40d9859318ca2d5c2e586890886151c30d8e8504c204bc100807b03c10ca60dd840c864f07542a28849036508de6328d7f04a619fc34481530c12186c4368261040203f411b8d4c85ef06cc1b58af90a8a21220eac2f703660fc4361817703aa37fc1298327088637cc430432785ee06cc1f886c302ee07546ff825306070dac5ab42f791fe108c4884107820e0ebc3ed42999bf216d44bd42338466) (ReplayFast.packedGroup 6 0x9840e88bc5009900ee01f803b034d015e06780570cfe115202bc24100ae017c344861b0bfe038c067805b00b2002c3d34059839a016402e80b880b7073402c805d00b602e624186d50b7a1ae202dc1cd00b23524381405780b606ec02f80570aea03945a78e8101ba0f14094405b80be178405c80dd039a033c02d805901c6009436b810f049a081c09240b98c120fd40e6405f819e073402f81170cfa2fbc08f860900b601742c0811d0e1e33840dd825101721dea02fc117023e017c02d864119b618240e680cf00ba04cc012875706520992099c05f00b6190466d8609039a0174099811d0e2606ec7408b7e826704e41c4885a823f0aa42ff81cd00b2047c0998d490de904ce08f85ff039a01646a4805f00b6190466d8609039a017437986f7023a1ba42b987030daa14bc51f411f8bfe073402c805d0df2120c3d34117819e07342bd8117023e10a4099800b0df2092c0f1413380be016c320811f19b60c7430481cd019e016c02e800b004a1e14194811d0e29047e067800b0ee5045e067836b0c3a047c29a86410c12073402b805b00ba0474387811702661dd421686dd06072f240848285848607040244133839a092c12686f506521b7208bc0cf0a6a1a040e6857b0ed63884125824d0dea3a04099400d822e003428e424188aa033a08fc05f00b214d408f40b98b461e3c2a38e2901710736067805900ba1ce40e686eb0a66082c22a867f0bfe074c0c08284839b033c1b5873906061b640e6870b0492002c39785810a5e31f4396842108561c8c39582410e49073639c80cf19c2094443085470a920732181c0cf08aa19fc31a865d00161cbc1b580e307121c942b787228553002c067428580161cba103c6d708421c4a099c05b00be336c07b86dc824715f43b840cf82661b9410380cf084e10b43cf84ff0ec9033e39e87bb02661b94126805b00b2017406787070906180c2f38122819f081c3dd873d02661b9412682a9050a033c38d840d0c12184c03842a980ae15f42bf87ad0efe1bb414d87cc850b1cf409986e5049a17e439e81330dca093402d80590245081e09986e50e7a016c02c87910842093409187bb0e7a016c02f805900ba17942ef86010c7e120c66d850d0e0d048e09181590da104ce0998791040e17f431f805f00b6336c071877e8267081c30086170bfa181c39e81330e0e092c02d805d023a1c6c3dd820d16a21142103c1330e0e1cf402c805d060504ce099832908161d94099830b00ae017c02c87910aa2107c322862f1b9606ec29287ad040e14d403d8333050a0a243a9877f07fa0aa2103c5510c8a18bc2058765083e017c02c87bb0a620ccc0718d2d040e1dfa205cdcf02671cf402f80590e36103430586470aa21e4412985870eca020418a813315ae052c20545878e7a1034303824501ee1dfc2bf84291cee1eea2a8c05b00be336c286c0f70efd103639e83f580b6017408e430b86161c1c3cf873d00ae016c02e86d102c60fd43c8827d0e36161c08e427d8212103406f80d9036e1d44286827d17c50fd63cf873d0da2016c02f8721088a190432980e30b721dfa185c73d04961e7c02c805d0da208245d586130bfe0c0e24187ba857711c45c342b98aa20c2a132c11d0e19081e14487ac839b189c05c40cf82721d9429a80350f5900ae04780cf001600aa067ce81004a3a040e6402b8056033c21a8451021209446fd8302819f115401586890c36081c01280cf190613fc34d40cf8fc621542de891880570ae4103845504ca1a2430d867f0c6a1a041b582bb00561f8c1fa88fb0c86033c1f6890d11c20fec2878217123208445d643f588aa1a1c32b867f0cba0dac1038caf11c20fd424a890d1c5a03ea24ac1630bc500ae10384550d021a2430d8265057619fc32e836b049606145ef8537083a108407d86850b6217d433f85ff0cba209450385f704122cac0c08d4917d6125401581a8857715ec489883b0412092c2d588ad01c62804512841d17ad0ae6103845504ca1a042bd82b91226279412588aa8573081c22a867f0cba0dac15c82bb01f6038c0c2801111dd0aee4ec8be911de145c47d42b98a6a14dc47742658d12186c33f85ff120a2844104824b1aca060429b821e840f081c07b898b100e023c1b5858100160fb42c5899f0572265409c897e840f023c46b836b0016267c0c089a50a1e085c1058b4a830b061407184550cfe197429b858106d60aec0e2814d18fa061410380110b1a21bc64782651655163622a86890c3619fc32e836b030a1d145958953164e0996140826485770aec0c28025195e02f215dc0e3030b081c0e2859d049616a40c28875002220640a6886f0c8635c443941858b3a092c3ff836b0a6e06045aa84911bea14dc1b5859d04961ffc255824703022d54248858d038a160415d8a7f182a249432a853d03090aee1b5859d04961ffc2c6867f0cba16a4595835519da0aec4c6866b12ed0aee15d864312f116761b5809d0ad714dc3ba4207830204641b5824f0a6e15ac04e802518ca19fc344865d0c3612c424880c3040e323a061c0c31905162669485431d36008a2c1caf11a391496010853f095206e41ec450d99c6008a1ecc5250c9214a20bcc17907b2149a07bc39f0af2039429f80dd08e100260048b9281e729bc07980f689df0a94162850d0932133c1d4432b8926))) (q (ReplayFast.packedGroup 6 0x3c00b8d5505a9005e0038019001e031401e82da800f006400783ff01c603dc0b68d550062005c003803d9b360e3a018c009001600fa00cc019001e00c401e8499044e359c27384bd1af209cc05e8bf1077e35ac09088491a52012453d81fb05ca0a9c07780a8807b1454018800f0032089c65240318032089c41385110062003c1398d1514860ac4071833b067a32e419f85a907060e2c1758198803300642898019007a012c114818b09a60152022c2730089015601b851515f60eac572404b806e28d41118515093239cc14d827300922b9a022ca551a2900f610b800f0032011407184c9006209cc68a800b000a02f44918d290092062c63c8a7b091607fc28f814b1bb6012c0508a4115222a5c01e8196808b00dc0228db501ce12641d54045806e03741df8aef045228d4251403f801200860ba81850db500660078019099e0084139803f006200dc56280e3078629540328061011a025c6fb816b038e03cc35d403f84e6318c68a82b114aa15146984021803212046c484990a822fc200cc0190786006400784bf007e08a40c78099004100fe25f8a3500430ffc01b86e307be11bc68a88891bbd0066018800f0676006451a822307ba0d8c0cc4019845200fc0c78019004205ec02a83bf0af100fe01b800f013206243b1401f86d613e2007c087001e00fc136801f00c628d40224063807e09b405e800f010e0254164822900c613746ab826d059200dc562401f817a007c04ac0a7091e0b1c70c401f84da0eac1648499003d021e04383d50af1021e01f800f01da021c61d826d059212642bb85d900622e9c07b8a551bee0662043c26d006e30a2007c03f006209b40078019003a021c252817b0d8e0b2465680a7012a03dc10a8e4e810f007400c800f017a09b409480870592062c4d780c70f360f54159848b006205fc00581f91bba09e40028923147a1af2043c019012a02941b3837705ba14f464a401f81ba007a02ac01d001e09fc6be4045806e008a01fc277017a00fc043848f01960b2201fc03f008a021c11180ab014602440528145029e015433b8487073e0fbc10e873a815700fc02280871aaa145428980bd1796002c644892305c1021e05583cf079608a404382c9014e3152055c03f008a018c163851280c7018c16440459aaa0b8a01fccc7007e018c0438045031a03241144087879e1e6c26e822880c730ac26c8760808b02ac1b0839501aa1e6466380ab06c2031401f8045010e165c2cd8063015203bc229822910fa307c24484df0a06059c11f81c30c3d018e3cc806500c21d74099806281ab331c055836101aa32c405440d5998e00fc04b80ef0452062c26e85d9075637d41d483d101be11ec0a880bd0229021e1b08e550bf602a40778229031613741d4803301a9011602280991989011610b803f198e02ac022857907aa08a40c6821c808b222c6638361094a137411480ed01de008c2e384e307d100fe0558cb5015601141b08a351502331c01f804914f633dc707844108760e4201fca35007e088c66380c505ce2b9c2688198807f02ac1128223018a037c5f3803f0d62021a06ace5503c1021e002819905da145201fc223007e066a022ca350446331c06280d5008a00cc55b404586c2331c0078045010e360a06accc709aa0662065c4a10f3503261ea8b0a8157032406280bd0196327411483d501560662064c0cb019202fc0488093011a0314663818b09b2137426f85d90446089c1d48d571bea1e6c53680df01aa08fc6bb81c302662b2455082ab06d603cc260413387d60bc2092cdc9011d047e08f815b02b2264208fc80102be20aa08bc6df132d043e27981488217082c10888d0818f062c0dc8b1080b32e5c64f8512807f0d840d94005807e01344058d6104a6016406388291086312430d8005106213fc0854005807e013440582531ac2210c62486130c6a1aac04784a1018e20a4002853f083a10dc541883e8217207c29880ce818f03dc0024059800a03dc4148839101600fc02680590fa20c14418857f04a62d6400288430b5214c45b6881e80b315fc08580050a7e202c01f804d108621241cb8531103d001602c88290afe202c3f3803f009a094c6de800500b220a4085841d09fe20c202cc005101600fc02687e70e8a184c12980e30fa2016441f857d030214dc0ea87291186023c41881ab09422d0202cc239000b202c01f804d0fce1d1430d86130412094c6b0881f0a72016441f80cf1052038c3e882f9085a1d0c0028567018d033e2bf8caa80b3207c405803f009a1f9c3a2861309562fa402c84291051017e125832a80b320fc07187d100b21f9a01fc84300be20fc29786d300f21f9c235808f0942033c05e810f0216378c405803f0cf20eac3988daa821f017c41f884300f21f9c235808f019e12840c084fd0a5e15f4087824b1015043e10581b10f89042e5da80d181c60272067c05f107e1f9c0c08843041615f440f8a650fa2038c414880b0852092c0d6407999c206ec6178e81167a07cc10e80791cd1017e02f80350fcd017e02f80b98a76363c05e405f9086082c02f86d3011e35ec279855f0cde2fbc6868251047a08fc0e0828d017a03442ed405f908614cc29887e70216207a02ec4fd05123364338846080b70ba43bb865319d5016640f8331108500fe0c085370496082430d86050e8a) (q (ReplayFast.packedGroup 6 0x16a45fc8acd186d039e140852f06e20cd42ae86730a8e392c04740cb806a14bc3b6890901ce070406585470a920ec404782e501d20dc46ca40e9818a165c3c980350b322f7454086c881cf03142cb80d58192032e5de89988193151c2a48124818b0d5401a409f8a5e14cc481404b81fa12ba01fc289096a03e201ac03f133200fc0258a150afa22940078035018a242429b81810412203c4ee8caf17a2027c600825303562dfc4ac40c5807e001407b803f114a012c50a8bd1002e286a05fc1811be102de0858116809702fc2a1804b0472037433a80e50b11012e01f8a1b009602be6ad800e8097003c05780bf007e00d474880c50c5622943c689f713ba023c2748b9d0afe16142a486ef0ce2324c34e8a850abe0d4405b8141040a012a062c53113b902fe01f8035001e242450d8d3717a227dc2bf87ab0392023a057c55b139210b444a407192aa240c3a28992807f01c401f80be8157002c4814083995e003a038c025007e020c22a800f0d12031430d8caf1c6e1d14438403f807e02ac29784550d12186c04189570192228c69c882e807f020c01a8b67007e03dc71b403f806a2d9c055803f00e203dc44d407188aa1a2430d806300e2265201fc025006a2d9c20c84550d12186c01f80af113601c443840af801e0e1c2a282df07fa015c14e403f8016020c22a86890c3600fc4aa88a1141a2efc4c9403f81ee032c22a86890c3619fc1b58083006a02743ba84370a6a02bc08f8deb007e004a057c863113e1ea43e4403f88aa1a2430d86870cae19fc2f0800f05960dac2c08bbf02be13b453e8711128e099c68b828f19a204ec0578203007d032e007803501922d9c04e8caf0d450326297899681073a8c22a867f0bfe003c01a8b7f0356020c05f858f018a07441058116818b342c657884c817f02ac22a867f006a10dc5ef8906810702ac5bf81c108aa19fc31a836b006a367c0128083017e1dd45f484ad0fba0ee447a40bf83022132055c0ab0b02002c45089931a4e0844344882d0c3616aa055c00b142500d601a824d049e02ac03c88d0806b21cc45280351142115434285b10156092c42788a3002a018c2a38627005500d601a80ab959e24941248872806b00d40558035049e093446840ab909e092c43940a7927615bc4a3401180222ee200ec4a9003a07042658b41168902962788e3a80a706d40298bf280b70f9c02d40a1848a391202dc44500b5027e2be8537180900fe223803e80f7083470d407580ea01ec6708a810aea07a408280ea80cf079405b803e80cb01940338cbe8133018420e88d0812f1084316409584e60d2a030c98f0016262404a80610236263c1688086812b0234012898e80c310ec043898d011a25dc298898f08aa1a142d8836b00c2262c00783fb058a2d6c04a8d330aba1ecc1008371088612142cb84db05710256030898b001e021c04687270a8e128429f85250bba148c26d83a9005e1a32046c98f010e01844c587270016003c4c484a105a215e408d80c70ba62ada043c08713122634467853300c2262c4c7845506d61a142d8820b029206042c08547180e0a2c642408780c2262c39380858a7601540074061931e01844c6898f00c7152427584930a5e0d642258191098d0186005898880af031c5c2405589de3512028cbc304c5012e02b8050808b015c5cf403f80ae0df201ec0570be500c602b8c6a803f015c2e7401b909a3594438400f817a006c00780310a2614fc739800f003e3ada018c00704e2003c01884a1135e37d404f85150a0e002c4ba88e50cb226d44dc85330afe3392018c513001d006e007803103ee00f400d4031801e00c401ec4d70a2500c629f800f1a623a140f88ab7003f00dc6c1401b8d8a145200bc52f0afa0844118400f802e003c6aa8007017a027c57d84f500360d3c00f8031033207d40ca862b076a271463280250cfe0ec421b8a5510b60aba018c3a503b2063c2a28084803f006c00780f71cc5006e00b800f003639cc29f83a48037003c06c80df15f603ac00780df15f61d2a00bc00f15f6005c00cc0df01b21b3c25180c70e95005e0078c630902001c1f8801701ee05b41e083ff07de2cc200bc00707e2003c63183b50afa02f404f84810a5e005c0d1800707e20ed42be80bd013e12042978017004a151400d8afb09420eac2bc80c7008a2954011819d006638041a64017869e25d44438659126e08440ac8ad508e6050c2a389ad1cea26e2007cd55000e0fc405e82170a0e06641138223001e19641b5800b15322d2c57983b5030203d407888cb14c222e2007c88f1721001e003803d003e005c01f8379111611b46aa8019001e144c560853f006206640d082230b3e2a72018c365006100f600b8007007e0de429e801905de00fc43c800f002e001c1bc80bd09420eac6fa8c5b111611dc23f8d550032130c27284e10902088c1b28a9d072604c429f8519017e009401e403f9aaa006400780e90a2a360c00585431246085c166403d838e0aaa018c2170aae07f40cc40179aaa006400782d505b6005c01e8d830b2e166c4458031151900f600c800f05b60b546c185970b36222c66a80318a2a002c3708922802f0064007801705b60b546cd8d830a2a0fa42a1800b1246335454740178032003c16d82d505a60b3c6cd8d830a2a0fa42a1800b12462a52003c0070032) (ReplayFast.packedGroup 6 0xc8423240b781c60e9c41f8a05143e1ebc2dc84431bae037c094405b81c601d44b38a1f016e20fc6f5805b0c261844018860917de03c203ac1330262287c3d7811700ea287c08b8133026204944f48e79084a03a409dc2630d22380c3084125943e045c09981310a7a15cc0188ca1024a098c30986110c822fbc2d385a50a8e15b45a38d6f080504960748a1e80eb0ca42ba8075006203f47418125189504ce41f80e3140a09144b38a1f022e164c09881630b7211f432987b10c6a15b41d9413184a2291411f80fd08a200c450f883f02c6038c502847d0f11049630986110c822fbc5fb412382421ebc040854503760e8c6278048824304842cb80290242165c6e2803113d2107c5298a291346040408280fd021e10ec48b8d03041a092c128862d0c2619c40b081531d2e146c6ab8579140a0f240e783710ac104866e28031024633f409041239452268c4f48dc50062107c529810f01fa041408080e3140a0e6c091840519b60c3c09289170496340c10682510b3e28e474b8323035618e2092c10503760aec5c3852705fa12840fa4123934627a4018841f0f5e191c34c824b122e037c2928e46824328a44d189e9083e043c6818575122d043e0718c38821b245c087810d11622ecc08fca0502b6093c22d847d084630e41ed811f0b2a00c422185e916ee343a087ca291cf2281448b810f13d1047e1278d06822f116c221830d1bd904561cd8423064904365028115021a27a208acbb31452245c087c37502ca268a086c45b10fd016e22d809d140a0f6c02d88b0821732041088a2881eb28a412286110c362fbc6ec808f0942333c18a89e914a6033c5438a0481e700c44d1825311620ef4077c159107d03a60b1883e801b268c129822b001e0fec00682c5011e1aac51440d19346094c125845b04123594309861117de03a44f480ef157628cc31680d1116103c61d387db162a03f42218bd281df268c1298567187216941cf8443162a37b2074c61117de184c304861b1346094c125845b0a721094067862d140a159c2b485a5046a110c42e8dec81ab15f455740078596001a05bc163000902be657809c8157018c4a740a7886600c204fc21b00610256104821111e101f612880a480ef064c086407180ea2cf202bc245046d00d60c0832e806301f401a845506d61a2430d803100ae002c4c98a13042232044aa8ce111520dca02bc0b7006201f422a86890c3619fc2bd803500ae002c07180df13261e1c0388a131b4231dc04f813d0c5a09442a38b1307620d5a02bc0ab00f900c603e84550d12186c34285b10cfe0dac01a803100ae02dc6cf80e301be036464080950a2e01dc29e8d1b08e2060448388bf0e62005204ac18111e901de0c088e880af01f41b584550cfe00d41c48057006a01f422a86890c3619fc31a865d06d6038c74080af18da029a02bc03513b6038c28b89f4806312ac03e84550cfe19741b58035001e00c424986b5098e12cc03b852d1cba0a043328848806300d403e84550cfe0dac018878b142e12842bc80770a7e037c02b80c713ea145c4ed84411092020417280950cc6032e029816680ef265c344861b0cfe17fc05b8907190214dc63b824b043e255a018c07d0b02003c22a86850b6219fc32e836b0a5e1d7c2588491092e01dc05b8a890aca151c2a6854f006102ce11981d6806301f422a86890c361a142fa867f0bfe0dac01a8119007606a40d280b30306061c2f785f10bda16fc01885b70eaa389c065899511a2139c0e981ab0585032e12b815680ef01f422a867f0cba0dac29784b1092200d457d80df00ee14943a540af80fa2004030827b12f101f603e8035015e038c6e040af8196242406a8959048e02bc50a818100fa277429a857d143636e41058123184e1acc302832d03ad035601a80d5015e28540658909030201f44ee85350afa10a44cc8db71b31032e0658e810069032e01a80cb01ab038c4fb40cb92b2286c03e89dd015e285429a84290afa0352057c07d13ba1e4c01a80af01c6286c4fb8dc10a6215fc065895901ab0e5c4cc40cb813603640078e91193e06dc5718d52815f02bc4ac89991212286c123800f0392023c2a4858500f502be007849b0a7601f43c980af0382032c1438d45054a12e2065c07d015e070450d808f0a9224243c98035021e19bc5f7878f04a2127414640af893614ec65386c507b20a1c633823c80fb286c03e80af14290316540892a80fb003c01a80cb12b203142cb807d01ce0b0406a846281cf0e0418340d5819625640628597006a01f41608793150101f6150807d0cba0a04285808f0f26032c4ac80d503822ada06ac4a1006a090c65f810514f609ba065c00f019603544844077896e0a0403b40cb8a7a01f42ff865d0a5e00d41238c0f1b7206041058b2b03ae0a0403481710b5101f66dc8793006a032c03b890900fa256430987451331032e03e89590502032c0d580d51212091c0c08b2b1b4e115a06ac3890069032e338852f006a032c48480810a8a077410080c90abd032e338853d01dd01f63388035018a165c06580d500fa0ce40738cbf08ce11c2073c793006a070400782910091035606580e7018a165c01a84410f2634ec0748d5101aa06fc05481011b9903560628597167a035448440e9967a242418980c50b2e1e4c01a80e9038203be06489b081d3)))) (q (q (ReplayFast.packedGroup 6 0x94c2808c650d12186c130800f195e305c3f283ed003603cc0de80308077003c1658501000e004425588c71c4a1b9c45b82110b0231941348cff0eea1a242a6854f0c3631245b1845f016a01143198c8d00050086008818511a6115446685630cfd000e001801b01c61154344861b0d0a16c42fa867f0bfe197428080030232004400782cb0042018428b87fd119a260410589b107da15340c08b2b016616ca010c501000e008401d8517035d00ee4a180951901008600782cb000e00440108027041a2ef45f58acb02c20d4c05a837b03da04d4318803b0079009e45d82530181008632e8007002215ec28b862d01b626f45f5401b895623b400384ab08aa1a2430d8e2515a2003c2c08c81195e03443f2896f0b1600c2001c021001e000c65780248007003c22a867f0cba0dac00d80970006211c0288b2b0ab22c62001c09708aa1a2430d80070022000c42282531892215a001c4550d12186c34285f50cfe17fc32e836b0a6e06045958d650006320c10480bf1a9212c419781d1034a009c058806f092e07ac2e18186812f1154344861b0cfe025c061801b012e1154344861b000e035421580db917a25bc64040d5800e025c22a86810cfe0044255857b01aa18b446380d188aa19f45f782fb1a86151c221871f11d9025e22a867f000e01842158051116e39b446c405186d600442b5401b80a2001c22a86890c3619fc0088097021a38dc129801a812f21c45ef884680a300c400884ab022e00c4210800708aa19fc340801117d2035401888c708aa1a2430d867d17de19fc304836b01fe0bec6bf8d43190208d408e835d03ce05540ae82210dfe1722010c36b000e0044255818511a6004c0108d7e800f01440c28007013a025c0688851085a020c47540d180a20614003809d0b1e115434080110af60344018808301e9025e04e84250836109c018809701a3036c07089f2812f020c425400780a21154344861b0d0e195c1b584ab030a004404b85350a5e034407d8d8715a22a9c37f8bab07e6314c67982f506a20504003806681f7014404b852f030a243a068c0970a5e01440c2890f012e12ac553809701a200c459f84550d0e195c33f863506d60fcc07d8be50776297c1b88b2d04a20a5c03040fb87e61252068c05106d60044255817708a22f3c5f2877d06fd025e1b580110ee9014628080510b1e025c2558455167e19fc32e80fb0216039c13980d10091039e29e8b3f0876041c062838301ce0c441a1410b812e3714028858f08aa19fc32e80fb0062107420f810a80a3004402884fb0f71014600783fb012e2cfc25580e31b8a00c40088455021e045c33f86890a7a0e1c6b98be90c3611a447e835713ae094422180508217239c08589d0822f2b440798060812f025c3cc8273167e3ad2087c8ed16cd025e15a803108aa19fc31a8011095615ec0878421012e10dc5ef8aa7039623f2087c2b5006200446c38b6701e62134085889a821b0dac6c3877482171154344861b0cfe17fc0308acb04a2371c11e40f59976388447540f3883a2d9a008c0f300222314031892c802300440798c1501ea0fb40a684550cfe0dac28b8b370882160431a859301be03642c583b300620e6470b84a281eb01346198b1c81e7004407788190f860fb42c8836b08aa19fc2c98011103233641408517177218d400782ad165a00c2078c3fb1d3903be06c8b3f01be391c068c0d1032503a61e6822881a3088c3824011801e32bc07180108197003c65780e30049030604a82608117322467b8c2e80eb0f84007808b058a1162035c2d71335016e1fd80c0801b268c02d806b1162034400681230ae9003602d80d100d622c403a80310f5e259c522824514523124355853f0c36023c25080e3021e0034502841d0b2a294c040886d05ca032a02dc06b1162016c068c9170412092c03588b100ea00c40718005140a30e4086841d0736287c0688bb31a021a3c34a8c1107c218fc31b8251098a08fc140812102560e1c05e40d180d622c407180750062281420e8c39122e08244b38a45176635d2044c24b17663662035c11900ea00c4002815901a201ac04440d180ea04640798ea312cd02264b38a45077901ae5148917157622c41278005017a03440188b7f084206ac0358caf023e30e47318a1f0f5614f46f18a93011d01ae48b8a2904162aec458824f13d202240358de1042e28b2068c9a300eb01d445880ef01a203c407480751162093407a86130bc228fc50280f7122e003c3a38caf174227a207ac075116209345b18a2881e303c41288a1f074e01d445880e9047a08fc007817d01fa25b461c83f90e6903c603a8ea11b3a287c458824d04c6184c2f080e916b204ec61c8443081e001407e8cde81a3259c07a891701a203c450f40f592ce01d445880f1143e2efc30980f5147e03dc50240f592ce03c42d48b6d14a501d64d1807500b61ebc03a827d12ce268c078c0f5021501d607889e91346245c73c8075049608244b3845104a2038c1308a050c36033a078c9a301e228a410885731346259c07a8c8081e3268c02d8a1f122e05dc068896681d32ecc09c8a52816f2d0401840759346245c1158a4500ea038c61c8d03145101d64f4842901c6281202dca1f01d2016c4f480e3013a30e4502807512ce287c6f580a10c2618643208657016e00c46f6839b0806) (q (ReplayFast.packedGroup 6 0x2c016850f10920e1c00187cf042e009c480802b1a361154344861b06d602b41fd8031175a045c1f68b3304c1009e0058026805700b400180511075009e0128b3f00e200ac0128b3f004e07041848048805700b4012802b0876143c00785970a7e085c571805b033100ae012802d000600bc296853f0a7a1f3c015803b17fe043c22589150496268201dcb3f060500be01280df005a0094740802f004e0704295402f804a3a0401381c1167e129c024402788aa1a2430d867f0c82000c0128243047a03f4082810904a200c443085470a4e2aa418780e119b623e46b28086804b00940078caf063a11541658003005e002c01d809d00c628743d188af1406009c4d0403b8b02003c657802f0016000c27f80310bae00ec031c00b08aa1a0401680030af6000434a8867005601f4670402f801e32bc22a867f005a000c2bd802f005621a4031809d0c5a002c7184063801e32bc031402f801e32bc017806380c6002c018858100062af42eb8b67000200ea031c53d042e003c1c3802d0226002c18a85770952143c0bc8c61184100be0078caf063a115433f82cb005a000c2bd802f0226002c18a84330aee10442218ab5122a28743d188af140638bc0138ad0805f16040078caf08aa19f45f78031005e15245d78063023500be0078caf0062000c017800b143900be001802f0016280a031c02f0b161f7c6b6883680a3000c3f08d6d1079013e29e84690a960d5a026c4a100ca024c05181bf0cf5010e49f892908c22592016c4a10af2115434386570016000c6ab8df5006200b40328043001e031c3a585d301be20cc03c86db0bc601aa021c4a11aae37d4005802d0af20e64026858106d6010c04e804f05b231f2021c00f058a010c2508df50062002c001802d0af20e64172853d00ca11541fd83870f9e01442c98abd1202059c6e18c0880a30e1c1fd84391bea00c46ab857908aa1a2430d811704c2099c1288153090e114c1e980a9091601cc3a5404d8a7a1284018816f08a900b62508df50062355c2bc83990016000c589802d009a23b45b3804f08aa000c2228c091201013e00580031bce242a026c4a11bea0132016c4a11bea00b4026ce410a4a1d2c06f8024805b002c2508d571bea000c0078b1311da2d9c26d82c500860fec6c88abd12022cfc022831b02ce0314048838d01e2188c243802d009e335c2468356808b0b142508d910aa631e40244043894215540c684e6807b122c6ed83dc8077252c50140398006091464087750422384c501402f87ca33e433f86351b51005629f81db06da077a003ce99001d000e00380f70005001e003800306d60054017853f1a3600e413d802500e2013201cc02f002a000c29f8d1b0076001c4a18063128212845c084550cfe248451f885f0072149406f83a88073001c4a18063128212842bc800312422e0429f8d1b08aa1a142d884351ad216a401e8e7f1b56151c74280390ea206d469a403d894215e4490810301ae335c2a38daa8077000c29f84550cfe19040038ce1037615d412880fd10c2151c293830f19b600c41948024805f005422a867f0c6a19741b5856f000614fc68d801508aa19f45f786850b620dac003802f0b26163c20c841d006200ec58c898100c625fc6a3803d037236042a38cd70632012201ec4430006115434285b10cfe18241b58d47041e06ac0da81b9040204bc5448c191a22167c702403b80061154344861b0cfa2fbc0038d431902110c100820f004900be22a86890c3619fc003857b005e091431684370076224469c881c8077001c25584550d12186c640867d17de350c00182010886160410780310b162202017c22b08aa19fc001898100c610dc4bf8019176d005600a800713a200bc49c84550d12186c01d8e0d00c100ee00a800713a200bc49c825300c100be03189cf000633841938626802b00bc00a8e810005005601784550d12186c01e801500c20914055803a802b037c22a86850b62000c0308245129e00542a3853f1d0a2a4a01ec02f000611542bd8681008600c406f800f0a7e2bec01e84c9027e0a0406c83a501d639cc13a8048807b00bc22a80610af61a0402180310d12186c01d800301be2bec06c8a47018e128a01dca0718da2532017c0070049009e12686890c361a1c32b83e502be3874401826304ce0d440a0806680432d6c01840078006003c657800700370e247314007800601e400185451a36003c15f80070036008c07684ab0a1e008401681f10452022c64581988043151468d82bf0036008c07681f11aee142403682288037151403f82a1167a07c46bb81df0a1200bc6458cc504ba3a2c07440078006151468d800f195e115433f86410c6a128417285790732031c0038031003601fc2e982a11aee142404e802f191633141e68075068a2dbc1878d4f0235006e00185451a3600462508579018e2ada003c2190eb5000e003818508b6004400785010006115433f865d0bfe2cac6a4828100d205c2008c007030a004401884ff0035004600d80110956020c08b401b800e061422d8002800f001c008857b001e00ec00d845b08aa19fc34485630c3600840138caf013a18b45df852d1092361a010c01b08b61404007801109562b4401080af0ee9006e0078501002212ac00d8ad111b2234c3ba8003195e018c04c8b5b11ad006e00180110076) (ReplayFast.packedGroup 6 0xf9c011404f8832166c60685a70a8e35ba026c3e7000901163d5807c80070a242824001800600041fd80bc80073a04001807300b6015c0298045011e1aac128823f047a04040df800f0c52013a022ce810002000c039805b00a601341728167008a003427e80bf094214f405883ab001e0e1c243804f08d2110c128835b00c9011655880bc80073a0402d800108763a0402980030212043c142400380ba023c74080530006132c06f8ab680073a040298001001e015412d8259070a0174047831d0006003c1fd864f0122011431184011965015620f8e81001e017404782170a62015c108831d0002014c11f823d01fa040408281c1037e02641c2806300aa0d0400684db051202445c7825f162d02460078169008a140a02ac57f0422014c2ca862d1822073c30d86710b3e099c0568153001a01541fd862280bb3a0402d84f300ae0c7406380b10002014c2c285490d56157c128866f047a2fbc0e085a10886003c1fd80df018101662228c410f420a04091800e800316a400040239b5e16e2000ce8100a60d5406880a90122332c000839b00e6015c055805d00b2126c18785291b220eac0e080df0045034674080c680b301643cb840681533a0403980570a5a14ec02ec0e31d020164212800d00b6017403140019d02018c68d801b04160004047858508d6152400680d100c234f4128823d0382126c06f874a800302f40308e8100c602440548075083e363c0068c3903020002054c4a10af2006c7408063015201841068ab1070e003407080e708d2034c0c0828108f20192054c01b1d02018c048811b0942111410580a91092085c03a8375181615e40908369175102a674084a10122046c222809d00c6346c291854701a2006c05485671872168435285b11a4a0522054c01b0f8a13a435b80e08123042459f810b012202a4265810f0222043411f8243004607e469a4111821615e42bb826b023902a60888117023d024608580a90122045c08f811d06de39c2054c1bf04850246085810f0996024468880230486043408e8521075502460858091023e051c64b40918216043c26580a90122037c35f8023196e04342908578815302a40a2823e821f043c089811c82473514047411f8212042c08f4047807603d406281230c0e011c1418e0710d9048e308808100fa00ec64082010e6504861af8400806f00dc1464031882600c208fc4150061047620b803082330c540184117862e00c2089c31900610446227803082130424018410f875a00c2086c3af0061042e21a8030820f10bc01840d7874e00c2060c6e30d9900fe29a803e815b14bc6d5409987fa0f1a04bc57d0c4901960328448810716140474077947e184c07d4007813226bc04c80970106035c1d083f7199e113400382a30dfa0f5a003c08f001a020c06b8099012e106406080ad001e0e84003825107fa1bc45d1829300ed02b604180c1001a026406b83a1011e025c05683fd0de20a040f7867308860dc415b840e8107020c04c4007800e196a060c06b085a01ba056c09701ae02641fb84308133025c05684ff0181025e04c8137012d040e2bb8768802f005c00240fb8b560012044c159000900060008088801b000400640c980020322002c001000903d6000843c8013000400440f380020a62078c0010555023e000808e81db000440d40e980023a4a070c0011d59036e0008ea481af000444940d580023692068c0011705032e00089cc818f000470f40c580022dc2061c00114a503060008bd0817f00045d940b580022a8a059c0011ac502c60008922815f000468c40ad80022d72055c00113f502960008e3881470004691409f8002375204cc001141d025e0008c4c812b00043b3409380021e02046c0010f79022e000873e810f0004497407f8002267203ec001135101d600089d280e7000447940718002260a037c00113d901b600089e280d7000445a406780022162031c00111fd016e000891c80b3000448840578002236a029c0010e1101460008a22808700044a2403b800225aa01cc00112a100b6000871c8057000438c4029800221ea013c00110d50096000889c80370004505400b80020a04144800d1d22127c04d8058800708ec58740018016000422d85a90051000601c80030002266c33f8635001e00ac29f8025005a000c4cf89a1156a110c06f8805004e0204657808d1cbe006c1f68281025e027a013c02b004a000c016899f1342009c4948805156a110c05285810d0a16c433f80e312fa3a9c030842918f634ac22583ed045e080401d820f006100ee320863504360c7c66d4039805a13dc6324001804a038c344861b0056009c012802d00062bc4021803b00ae259400080388087009c0168003144a31b44b1403b8cfa2fbc02182531a86110c01d4043804e000c4b28cc3007100ee015802501be19fc31a800310c202942a38a03107a3a141f6812f16a500a6001802b004a38fc013802d15e2319434285b10052010c33e8bef0a7e35a4018803b088a2ebc6a18549133d00a6012802b005214fc665809d1c7e009c001857b143a004c4cd8111072d00ee013802d00062bc44b289a104a6297a01cc211089500be29f84a91d0a06e40298e508057002c01588ed01961154344861b06d6009c01680031202043c55c803911aa26846b6899e8057003c29e80250196))) (q (ReplayFast.packedGroup 6 0x64004819f0322001404785490b0a133471e84910ae2003435383b68013000406a8015000e004400c82010a7e15fc31686a10b2a17a4045801f011e152453c84f3012e347c221800d06e2003c24d8adf1ca6007418080690176049c2438008803f0004003857f002a1a5431b800480330004003857f002a18b433886950c6e2e24047800589420004003800f0af23a440028b6f15ce35ac1cc800d07ce00cc07c807f1d0e01c2008c57f010e015c05887ab011e128400881810027003429d8d8f001d00462bf868f0c7e165430282f31802004403881ab073603fc35784088023165430282f3180201c40d580b68007005451f8002801701840008025049a001c00a8039013e08441ce83968007184c10880fa800300bc0058015000600040088013016a09140078039008600b410880370032023c2a4855f0ce219742e2801f001900660168018802700440018001005e002c00a8013006201540108253042200dc3558ad5011e151c742802a8063004c0088003000200bc0058015006a00c402c8042806b004c0078011000600040058015012600e41cb801f187100c610886ad0b62033c30d8c81005a00dc2af85470a923a14047802b8bba0122009c01100060004017801500c601cc07880b10afe3742008c061005e01c400a80130852000c02b808b001e037c00f800d0512004402e40138016000c02b803701be003c0008087005e01c4030808b00261b2c00f85a9001a136c1fd82890022023c287865b0a9208b45ea82f71715007e74882fe800703bc00f8061005e01c400a80b30d5a1984214857f0116002c022808f010a000c006401f849600bc0058015003e03bc29d800d187200ac34b8d030cc2027c12980430512036c595402b803e14ec077824b00160834017809d005615240478031001a092c106803900ea2f6407080350c2500ae006802f001600540158429013e038456a402b8086094c7448ad4804300e42148042803f03bc12581c5005e002c00a8021007200ac021857f0852033c681861b0c0a085c00287ab0426023c2508579003e1f14274862b01b5007e12a8257049608340e285470192167c2a68103035607dc5b4801f03a205cc2d64021849600545ec86130c12008431685670ad201ec027804080432f643088bef1bb2023c04e803d00ea003c20f8020807b02745ec861117de37640478031883a0084007402f801e14f468d88491ae60124077853d001600bc68d800f10920e1c58582e5068e059c16283fb007a0f4c243402f801e14f4424838708d235cc68d80130d26362c0188081005e198c64d8475018100c6047850f15e2346c0588217009215245d884a9101a12ec60e400b803615fc03e808d0026005400780ef018a00ec07a800b00de011c02d80b1180a359404e841d0c260e1c2ff803103020cdc006403183ae01a429e81190691002e077803b01ea0314002807d0afe02342148d7501420804074816300a2012c2bf84290d3218ec356866101b2002c01f8030809708042bf84290d3218ec3568661033e0364005856f006300c4006812d15bd00de27484fd16360032018c3b7098a0e642b681071b6200c2011c0890141005601b80c7006e030c24d801501ae15e200ac02300f200ec00a80230035005601b80230a5a03b4061804d0936003c146801515060a5400281b90c7a012430d8d3900d500de01b80230b1e02fc03e8079008e001401d806b02b203d469c83bd0c26029c06b8119023a1784025401780f2005a01bc52d0e2e0a7c007401d803a00da011c023018e14bc0068d8b018e14bc0068ab1001d008e297800d0936028c2988079002a06e401b802300e2094c355808f1d22003a01bc49b0f6a0ea46c5401d8936127c0dc806c802f005c0478b3f000e007402d807d00be003424d853b006e12ec382874a803b005c59f80910afe019405f80c7093600dc00e874a8123005c0478053004a018c07980610a92020e04480cc80cb02c4047800701961a5c2d88b88802f005c24c8d790756035c032853b006e07045494017817e014c61c800d09420eac2bc80d700ca06ac00380cb0162020c0488067002e015a048c00701960af2041c05b1b6601f2036ca2f03bd01965a78af5048501760068583011d014e71a805280ab029404a4053801a03dc07180cb01c60e7c07b80e5000e03742bc89af01d6023c1958052809f06ac064404d80e214c403e4023808614c401d4013802611040268535001a34a4011404d8882025400980c30047017406340138216110421d843f00460154009804f00c201c4026807e80270154011843b021603bc21f84410086004c01c804d8afe013408a404f84a60154011810b087e013c2bf856700361aa42d2404f883231d4027808280b301d4037857f072d013e20c868f17de31d42b6804e80ab008c21d810b01de10fc2208419088a01fc03680130236094c2bf80550b2a186c624805080ab14c4028402381de10ec0858055088a03bc21d8055016a10fc220810b00b2021c021803900ca0034144802300090196016805d81b2026c0078065114d01662cd80ef0876015405a843f0882042c20c824501160184038805d001a036403e809b06ea016445383e300cb06e464f405d88820914038843f00c203bc21d805502161064144800507ce31041ba807c80ab01fc12280128047) (q (ReplayFast.packedGroup 2 0xe5c64085470ad230e4309845d0d89001600180610002009403c8063000a023c2a480f301050016000800700060184012824d00f2018c05c8015001a30e46d940038002001c00a857f000600a40578397004e01e40658067035a1eac0c08013011d000e2bf8001000e0054001801701aa1a5431b865f0022) (ReplayFast.packedGroup 1 0x14c00a8001000e000c00d807d00d615fc0028079004600ea002c0150002000c00d806b00fa03a403b40038002001c00a800300c2084400280390016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22409 : (runProg 6 (evenMask 217) (s22409,get4 s22409 0) p22409).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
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
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h76 h82 h84 h90 h91 h94 h96 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u92 := (R (R (R u90 (R (R Z1336 u82 82) u89 89) 90) u94 94) u122 122)
  have u74 := (R (R (R u90 (R (R Z1339 u82 82) u89 89) 90) u94 94) u122 122)
  have u124 := (R u92 (R u91 (R u90 Z1424 90) 91) 92)
  have u10 := (R u74 Z440 74)
  have good : Claims4 f s22409 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4830 u76 76) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1182,Z5774,Z1182,Z1182⟩,Z2295,Z3531⟩,⟨⟨Z293,Z4995,Z293,Z293⟩,⟨Z1712,Z6815,Z1712,Z1712⟩,Z2499,Z3860⟩,⟨⟨Z628,Z5285,Z628,Z628⟩,⟨Z1858,(R Z7309 u82 82),Z1858,Z1858⟩,(R u20 Z2681 20),(R Z4242 u120 120)⟩,⟨⟨(R u20 Z877 20),(R (R Z5605 u96 96) u120 120),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z2057,Z7628,Z2057,Z2057⟩,(R u63 (R u57 Z3019 57) 63),(R Z4584 u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4861 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1253 57),(R Z5845 u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R u62 Z2358 62),Z3641⟩,⟨⟨(R u71 Z329 71),Z5030,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1751,Z6852,Z1751,Z1751⟩,(R u121 (R u117 Z2544 117) 121),Z3882⟩,⟨⟨(R Z675 u10 10),(R Z5510 u96 96),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1927,Z7461,Z1927,Z1927⟩,(R u117 Z2764 117),(R Z4426 u96 96)⟩,⟨⟨(R u20 Z986 20),(R (R Z5640 u96 96) u120 120),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u121 Z2115 121),Z7715,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4675⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4896 u76 76) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6753,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u126 Z2394 126),Z3735⟩,⟨⟨(R u71 Z365 71),Z5228,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1794,Z6881,Z1794,Z1794⟩,(R (R Z2608 u82 82) u122 122),(R Z4010 u76 76)⟩,⟨⟨(R u7 Z725 7),Z5537,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1966,(R Z7510 u82 82),Z1966,Z1966⟩,(R u126 Z2815 126),Z4470⟩,⟨⟨(R u117 Z1067 117),(R Z5696 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u74 Z2175 74),Z7800,(R u74 Z2175 74),(R u74 Z2175 74)⟩,Z3375,(R Z4737 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4969,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z6793 u82 82),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R Z2475 u64 64),Z3780⟩,⟨⟨(R u74 Z484 74),Z5253,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1829,Z7200,Z1829,Z1829⟩,(R Z2660 u123 123),Z4103⟩,⟨⟨Z775,(R Z5570 u124 124),Z775,Z775⟩,⟨(R u71 Z2010 71),(R Z7566 u82 82),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R Z2902 u64 64),Z4535⟩,⟨⟨(R (R Z1128 u82 82) u94 94),(R Z5735 u120 120),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z2242,Z7830,Z2242,Z2242⟩,Z3452,(R Z4778 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4835 u76 76) u96 96) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z1193 20),(R Z5781 u124 124),(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R Z2320 u61 61),Z3591⟩,⟨⟨Z298,Z5002,Z298,Z298⟩,⟨Z1729,Z6822,Z1729,Z1729⟩,Z2503,Z3864⟩,⟨⟨Z635,(R Z5290 u124 124),Z635,Z635⟩,⟨Z1865,(R Z7400 u82 82),Z1865,Z1865⟩,(R u20 Z2685 20),(R Z4248 u124 124)⟩,⟨⟨(R u91 Z954 91),(R Z5611 u96 96),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z2069,Z7663,Z2069,Z2069⟩,(R (R Z3093 u28 28) u64 64),Z4631⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4866 u76 76) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z5860 u120 120) u124 124),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R u62 Z2365 62),Z3651⟩,⟨⟨(R u71 Z333 71),Z5037,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1756,Z6859,Z1756,Z1756⟩,(R u121 (R u117 Z2551 117) 121),Z3886⟩,⟨⟨(R u74 Z679 74),(R Z5515 u96 96),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1935,Z7469,Z1935,Z1935⟩,(R (R u117 Z2770 117) u125 125),(R Z4438 u96 96)⟩,⟨⟨(R (R u20 Z996 20) u28 28),(R (R (R Z5650 u96 96) u120 120) u124 124),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7724,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),(R Z4684 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4925,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u62 Z1510 62),Z6762,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u63 Z2411 63),Z3741⟩,⟨⟨(R u71 Z369 71),(R Z5233 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1814,(R Z6955 u82 82),Z1814,Z1814⟩,Z2613,(R Z4030 u76 76)⟩,⟨⟨(R u71 Z742 71),Z5544,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1974,(R Z7518 u82 82),Z1974,Z1974⟩,(R u63 Z2830 63),(R Z4501 u120 120)⟩,⟨⟨Z1079,Z5709,Z1079,Z1079⟩,⟨(R u107 Z2216 107),Z7810,(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3384,(R Z4743 u76 76)⟩⟩,⟨⟨⟨Z247,Z4974,Z247,Z247⟩,⟨(R u1 Z1663 1),(R Z6799 u82 82),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2481,Z3787⟩,⟨⟨(R Z515 u43 43),Z5260,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1833,(R Z7213 u82 82),Z1833,Z1833⟩,Z2666,Z4199⟩,⟨⟨Z799,(R Z5579 u124 124),Z799,Z799⟩,⟨(R u71 Z2018 71),Z7585,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2937 57),Z4558⟩,⟨⟨(R u7 Z1141 7),(R Z5741 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2256,Z3458,(R (R Z4813 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4843 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z1200 20),Z5823,(R u20 Z1200 20),(R u20 Z1200 20)⟩,(R Z2342 u125 125),Z3614⟩,⟨⟨(R u71 Z320 71),(R Z5009 u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1739,Z6833,Z1739,Z1739⟩,Z2507,Z3874⟩,⟨⟨Z647,(R Z5296 u124 124),Z647,Z647⟩,⟨(R u117 Z1900 117),Z7418,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R (R Z2715 u84 84) u120 120),Z4389⟩,⟨⟨(R u20 Z971 20),(R Z5625 u96 96),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2078,Z7703,Z2078,Z2078⟩,(R u62 Z3192 62),(R Z4643 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4881 u76 76) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1461,Z6718,Z1461,Z1461⟩,(R u126 Z2380 126),Z3689⟩,⟨⟨(R u7 Z339 7),(R Z5045 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1761,Z6866,Z1761,Z1761⟩,Z2582,Z3947⟩,⟨⟨(R Z702 u94 94),Z5525,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1948,Z7484,Z1948,Z1948⟩,(R u62 Z2786 62),(R Z4448 u96 96)⟩,⟨⟨(R Z1049 u53 53),Z5665,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2157,Z7732,Z2157,Z2157⟩,Z3335,(R Z4699 u120 120)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4930,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1553,(R Z6779 u82 82),Z1553,Z1553⟩,Z2431,Z3757⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z5239 u96 96),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1821,Z6983,Z1821,Z1821⟩,Z2642,(R (R Z4043 u76 76) u124 124)⟩,⟨⟨Z754,(R Z5549 u124 124),Z754,Z754⟩,⟨(R u7 Z1986 7),(R Z7541 u82 82),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z2848 u53 53),(R Z4506 u124 124)⟩,⟨⟨Z1098,(R Z5714 u120 120),Z1098,Z1098⟩,⟨(R u107 Z2226 107),Z7815,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3390,(R (R Z4749 u76 76) u124 124)⟩⟩,⟨⟨⟨Z270,(R Z4981 u96 96),Z270,Z270⟩,⟨(R u65 Z1694 65),(R Z6803 u82 82),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2488,Z3827⟩,⟨⟨Z551,(R Z5265 u120 120),Z551,Z551⟩,⟨Z1837,Z7244,Z1837,Z1837⟩,Z2671,Z4210⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5592 u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2030,Z7607,Z2030,Z2030⟩,(R u57 Z2945 57),Z4566⟩,⟨⟨(R u71 Z1161 71),Z5762,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2260,Z3501,(R Z4818 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4852 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5830 u124 124),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2348,Z3618⟩,⟨⟨(R u71 Z325 71),Z5015,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1744,Z6837,Z1744,Z1744⟩,(R u121 Z2535 121),Z3878⟩,⟨⟨Z652,(R Z5304 u120 120),Z652,Z652⟩,⟨(R u117 Z1914 117),Z7437,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2749 117),(R Z4413 u124 124)⟩,⟨⟨(R u20 Z977 20),(R (R Z5630 u96 96) u124 124),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2083,Z7710,Z2083,Z2083⟩,(R u126 Z3202 126),Z4655⟩⟩,⟨⟨⟨Z88,(R (R Z4887 u76 76) u124 124),Z88,Z88⟩,⟨(R Z1472 u61 61),Z6726,(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R u126 Z2388 126),Z3712⟩,⟨⟨(R u71 Z361 71),Z5223,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1790 u43 43),Z6875,(R Z1790 u43 43),(R Z1790 u43 43)⟩,Z2587,(R Z3983 u76 76)⟩,⟨⟨(R u7 Z716 7),Z5532,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1957,(R Z7497 u82 82),Z1957,Z1957⟩,(R u62 Z2792 62),(R (R Z4459 u96 96) u120 120)⟩,⟨⟨(R u117 Z1056 117),(R Z5685 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2162 u10 10),Z7780,(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3352,(R (R Z4722 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4935 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u91 Z1590 91),Z6786,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2451 u127 127),Z3763⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R (R Z5244 u96 96) u120 120),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1825,Z7012,Z1825,Z1825⟩,Z2649,(R Z4071 u96 96)⟩,⟨⟨Z770,(R Z5564 u124 124),Z770,Z770⟩,⟨(R u7 Z1995 7),(R Z7550 u82 82),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2884,Z4524⟩,⟨⟨(R (R Z1123 u82 82) u94 94),Z5727,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R (R u107 Z2238 107) u123 123),Z7824,(R (R u107 Z2238 107) u123 123),(R (R u107 Z2238 107) u123 123)⟩,Z3427,(R Z4773 u76 76)⟩⟩,⟨⟨⟨Z289,(R Z4986 u96 96),Z289,Z289⟩,⟨(R u65 Z1701 65),Z6810,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2493,Z3832⟩,⟨⟨(R (R Z569 u10 10) u28 28),Z5271,(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨Z1847,Z7274,Z1847,Z1847⟩,(R u20 Z2676 20),Z4231⟩,⟨⟨(R u65 Z849 65),(R Z5600 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2049,Z7616,Z2049,Z2049⟩,(R (R (R (R u121 (R Z2964 u89 89) 121) u122 122) u123 123) u125 125),(R Z4578 u120 120)⟩,⟨⟨(R u71 Z1169 71),Z5768,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u107 Z2270 107),Z3519,(R (R Z4824 u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4831 u76 76) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z1187 20),(R Z5776 u120 120),(R u20 Z1187 20),(R u20 Z1187 20)⟩,(R Z2316 u61 61),Z3533⟩,⟨⟨Z294,Z4997,Z294,Z294⟩,⟨Z1723,Z6816,Z1723,Z1723⟩,Z2500,Z3861⟩,⟨⟨Z629,Z5286,Z629,Z629⟩,⟨Z1860,Z7373,Z1860,Z1860⟩,(R u20 Z2682 20),(R Z4243 u120 120)⟩,⟨⟨Z917,(R (R Z5606 u96 96) u124 124),Z917,Z917⟩,⟨Z2058,Z7632,Z2058,Z2058⟩,(R u57 Z3020 57),Z4624⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4862 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u92 (R u91 Z1372 91) 92),(R (R Z5850 u120 120) u124 124),(R u92 (R u91 Z1372 91) 92),(R u92 (R u91 Z1372 91) 92)⟩,(R u62 Z2360 62),Z3642⟩,⟨⟨(R u71 Z330 71),(R Z5033 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1752,Z6854,Z1752,Z1752⟩,(R u121 Z2547 121),Z3883⟩,⟨⟨Z676,(R Z5511 u96 96),Z676,Z676⟩,⟨Z1928,Z7463,Z1928,Z1928⟩,(R (R u117 Z2766 117) u125 125),(R Z4427 u96 96)⟩,⟨⟨(R u20 Z989 20),(R (R Z5641 u96 96) u124 124),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u121 Z2117 121),Z7716,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4681 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4901 u76 76) u120 120) u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z6756,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,Z2401,Z3737⟩,⟨⟨(R u71 Z366 71),Z5229,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1797,Z6883,Z1797,Z1797⟩,(R (R Z2610 u82 82) u122 122),(R Z4018 u76 76)⟩,⟨⟨(R u71 Z733 71),(R Z5539 u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1971,(R Z7513 u82 82),Z1971,Z1971⟩,(R u126 Z2816 126),Z4486⟩,⟨⟨Z1070,(R Z5699 u120 120),Z1070,Z1070⟩,⟨(R u74 Z2177 74),Z7801,(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3378,(R (R Z4738 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4971,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z6794 u82 82),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R Z2477 u64 64),Z3782⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R Z5255 u120 120),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1830,(R Z7202 u82 82),Z1830,Z1830⟩,(R Z2661 u123 123),(R Z4110 u120 120)⟩,⟨⟨Z777,Z5572,Z777,Z777⟩,⟨(R u71 Z2012 71),Z7581,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R Z2903 u64 64),(R Z4542 u120 120)⟩,⟨⟨(R u7 Z1135 7),(R Z5736 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2253,Z7843,Z2253,Z2253⟩,Z3454,(R Z4779 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4836 u76 76) u96 96) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1195 20),(R (R Z5786 u120 120) u124 124),(R u20 Z1195 20),(R u20 Z1195 20)⟩,Z2332,Z3595⟩,⟨⟨(R u7 Z317 7),Z5004,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1732,Z6830,Z1732,Z1732⟩,Z2504,Z3866⟩,⟨⟨Z641,Z5292,Z641,Z641⟩,⟨Z1866,(R Z7409 u82 82),Z1866,Z1866⟩,(R u20 Z2686 20),(R Z4371 u96 96)⟩,⟨⟨(R u91 Z958 91),(R Z5612 u96 96),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2071,Z7665,Z2071,Z2071⟩,(R (R Z3094 u28 28) u64 64),(R Z4640 u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4876 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1447,(R (R Z5866 u120 120) u124 124),Z1447,Z1447⟩,(R u62 Z2367 62),Z3656⟩,⟨⟨(R u7 Z335 7),(R Z5040 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1757,Z6861,Z1757,Z1757⟩,Z2560,(R Z3895 u76 76)⟩,⟨⟨Z680,(R Z5516 u96 96),Z680,Z680⟩,⟨Z1936,Z7470,Z1936,Z1936⟩,(R (R u117 Z2771 117) u125 125),(R Z4439 u96 96)⟩,⟨⟨Z1023,(R Z5660 u120 120),Z1023,Z1023⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7727,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3322,(R Z4686 u124 124)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4926,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u62 Z1515 62),(R Z6765 u82 82),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R Z2423 u43 43),Z3750⟩,⟨⟨(R u71 Z370 71),(R Z5235 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1818,(R Z6957 u82 82),Z1818,Z1818⟩,Z2632,(R Z4031 u76 76)⟩,⟨⟨(R u71 Z745 71),Z5545,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1975,(R Z7520 u82 82),Z1975,Z1975⟩,Z2831,(R Z4502 u120 120)⟩,⟨⟨Z1082,Z5710,Z1082,Z1082⟩,⟨(R u107 Z2217 107),Z7811,(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3385,(R Z4744 u76 76)⟩⟩,⟨⟨⟨Z267,(R Z4977 u124 124),Z267,Z267⟩,⟨(R u1 Z1672 1),(R Z6800 u82 82),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2482,Z3823⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z5261,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨Z1834,Z7216,Z1834,Z1834⟩,Z2667,(R Z4203 u96 96)⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z5584 u120 120) u124 124),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u71 Z2019 71),Z7586,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2939 57),Z4559⟩,⟨⟨(R u7 Z1143 7),(R Z5745 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2257,Z3469,(R Z4814 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4846 u76 76) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1202,(R Z5825 u120 120),Z1202,Z1202⟩,(R Z2344 u125 125),Z3615⟩,⟨⟨(R u71 Z321 71),(R Z5010 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1740,Z6834,Z1740,Z1740⟩,(R u57 Z2509 57),Z3875⟩,⟨⟨Z649,Z5298,Z649,Z649⟩,⟨(R u117 Z1903 117),Z7419,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R (R (R Z2717 u84 84) u120 120) u124 124),Z4391⟩,⟨⟨(R u20 Z973 20),(R Z5626 u96 96),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z2079 u120 120),Z7705,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u62 Z3193 62),(R Z4644 u124 124)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4883 u76 76),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1469 u61 61),Z6719,(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R u126 Z2382 126),Z3696⟩,⟨⟨(R u7 Z341 7),(R Z5049 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1762,Z6867,Z1762,Z1762⟩,Z2584,Z3955⟩,⟨⟨(R u7 Z710 7),Z5526,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1949,(R Z7490 u82 82),Z1949,Z1949⟩,(R u62 Z2787 62),(R Z4450 u96 96)⟩,⟨⟨Z1051,(R Z5669 u120 120),Z1051,Z1051⟩,⟨(R Z2159 u10 10),Z7769,(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3337,(R Z4702 u124 124)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4931,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u63 Z1557 63),Z6780,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u107 Z2434 107),Z3759⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z5240 u96 96),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1822,Z6988,Z1822,Z1822⟩,Z2643,(R (R Z4044 u76 76) u124 124)⟩,⟨⟨Z758,Z5559,Z758,Z758⟩,⟨(R u7 Z1987 7),(R Z7547 u82 82),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u117 Z2863 117),(R Z4507 u124 124)⟩,⟨⟨Z1099,(R Z5715 u124 124),Z1099,Z1099⟩,⟨(R u107 Z2228 107),Z7816,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3422,(R Z4770 u76 76)⟩⟩,⟨⟨⟨Z286,(R Z4983 u96 96),Z286,Z286⟩,⟨(R u65 Z1695 65),(R Z6804 u82 82),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2489,Z3828⟩,⟨⟨Z553,(R Z5266 u124 124),Z553,Z553⟩,⟨Z1838,Z7246,Z1838,Z1838⟩,(R u20 Z2673 20),Z4211⟩,⟨⟨(R u1 Z814 1),(R (R Z5595 u96 96) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2042,Z7613,Z2042,Z2042⟩,(R u57 Z2946 57),Z4567⟩,⟨⟨(R u71 Z1163 71),Z5763,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2261,Z3505,(R Z4819 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4853 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5835 u120 120) u124 124),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,(R u62 Z2351 62),Z3619⟩,⟨⟨(R u71 Z326 71),(R Z5018 u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1746,Z6838,Z1746,Z1746⟩,(R u121 (R u117 Z2538 117) 121),Z3879⟩,⟨⟨Z667,(R Z5305 u124 124),Z667,Z667⟩,⟨Z1919,Z7439,Z1919,Z1919⟩,(R u117 Z2752 117),(R Z4415 u124 124)⟩,⟨⟨(R u20 Z980 20),(R Z5632 u96 96),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u57 Z2089 57),Z7711,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3207 126),(R Z4662 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4889 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1487,Z6749,Z1487,Z1487⟩,(R u126 Z2390 126),Z3713⟩,⟨⟨(R u71 Z362 71),Z5224,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1791 u43 43),Z6876,(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2589,(R Z3984 u76 76)⟩,⟨⟨(R u7 Z719 7),Z5534,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1961,(R Z7499 u82 82),Z1961,Z1961⟩,(R u126 (R u117 Z2803 117) 126),(R (R Z4462 u96 96) u124 124)⟩,⟨⟨(R u117 Z1058 117),(R Z5690 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2164,Z7792,Z2164,Z2164⟩,Z3353,(R (R Z4723 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4966 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u91 Z1591 91),Z6788,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2454,Z3775⟩,⟨⟨(R u74 Z473 74),(R (R Z5245 u96 96) u124 124),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1826,Z7023,Z1826,Z1826⟩,Z2652,Z4074⟩,⟨⟨Z771,Z5566,Z771,Z771⟩,⟨(R u7 Z1996 7),(R Z7557 u82 82),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2888,Z4526⟩,⟨⟨(R (R Z1124 u82 82) u94 94),(R Z5729 u120 120),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R (R u107 Z2239 107) u123 123),Z7825,(R (R u107 Z2239 107) u123 123),(R (R u107 Z2239 107) u123 123)⟩,Z3430,(R Z4774 u76 76)⟩⟩,⟨⟨⟨Z290,(R (R Z4989 u96 96) u124 124),Z290,Z290⟩,⟨(R u65 Z1703 65),Z6811,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2495,Z3854⟩,⟨⟨(R (R Z572 u10 10) u28 28),Z5272,(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨Z1850,Z7275,Z1850,Z1850⟩,Z2677,Z4232⟩,⟨⟨(R u65 Z853 65),(R Z5601 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2052,Z7623,Z2052,Z2052⟩,(R u62 (R u57 Z2966 57) 62),(R Z4579 u120 120)⟩,⟨⟨(R u71 Z1171 71),Z5769,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u107 Z2273 107),Z3525,(R (R Z4826 u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4832 u76 76) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z1189 20),(R Z5777 u124 124),(R u20 Z1189 20),(R u20 Z1189 20)⟩,(R Z2318 u61 61),Z3534⟩,⟨⟨Z295,(R Z4999 u120 120),Z295,Z295⟩,⟨Z1724,Z6817,Z1724,Z1724⟩,Z2501,Z3862⟩,⟨⟨Z631,Z5287,Z631,Z631⟩,⟨Z1861,Z7393,Z1861,Z1861⟩,Z2683,(R Z4246 u124 124)⟩,⟨⟨(R u20 Z924 20),(R Z5609 u96 96),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z2061,Z7639,Z2061,Z2061⟩,(R u63 (R u57 Z3029 57) 63),Z4627⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4863 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u92 (R u91 Z1373 91) 92),(R Z5854 u120 120),(R u92 (R u91 Z1373 91) 92),(R u92 (R u91 Z1373 91) 92)⟩,(R u62 Z2362 62),Z3645⟩,⟨⟨(R u71 Z331 71),(R Z5034 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1754,Z6856,Z1754,Z1754⟩,(R u121 Z2548 121),Z3884⟩,⟨⟨(R Z677 u10 10),(R Z5513 u96 96),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1930,Z7466,Z1930,Z1930⟩,(R (R u117 Z2767 117) u125 125),(R Z4431 u96 96)⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R (R Z5644 u96 96) u120 120),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u121 Z2119 121),Z7717,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4682 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4923,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u62 Z1504 62),Z6757,(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R u63 Z2404 63),Z3738⟩,⟨⟨(R u71 Z367 71),Z5230,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u107 Z1799 107),Z6926,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R (R Z2611 u82 82) u122 122),(R Z4022 u76 76)⟩,⟨⟨(R u71 Z739 71),(R Z5540 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1972,(R Z7515 u82 82),Z1972,Z1972⟩,(R u126 Z2818 126),Z4490⟩,⟨⟨Z1076,(R Z5700 u124 124),Z1076,Z1076⟩,⟨(R u74 Z2180 74),Z7804,(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3380,(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4972,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z6795 u82 82),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R Z2478 u64 64),Z3783⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R Z5256 u124 124),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1831,(R Z7204 u82 82),Z1831,Z1831⟩,(R Z2663 u123 123),(R Z4115 u124 124)⟩,⟨⟨Z780,(R Z5574 u120 120),Z780,Z780⟩,⟨(R u71 Z2013 71),Z7583,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R Z2904 u64 64),(R Z4547 u124 124)⟩,⟨⟨(R u7 Z1137 7),Z5738,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2254,Z7844,Z2254,Z2254⟩,Z3455,(R (R Z4781 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4839 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1197,Z5817,Z1197,Z1197⟩,Z2336,Z3596⟩,⟨⟨(R u71 Z318 71),Z5005,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1734,Z6831,Z1734,Z1734⟩,Z2505,Z3868⟩,⟨⟨Z644,Z5293,Z644,Z644⟩,⟨Z1870,Z7412,Z1870,Z1870⟩,Z2695,Z4379⟩,⟨⟨(R u91 Z961 91),(R (R Z5614 u96 96) u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2074,Z7683,Z2074,Z2074⟩,(R (R Z3097 u28 28) u64 64),(R Z4641 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4877 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1449,Z6057,Z1449,Z1449⟩,(R u62 Z2368 62),Z3672⟩,⟨⟨(R u7 Z337 7),Z5042,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1758,Z6864,Z1758,Z1758⟩,Z2579,Z3935⟩,⟨⟨(R u74 Z683 74),(R (R Z5518 u96 96) u120 120),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1937,Z7471,Z1937,Z1937⟩,Z2772,(R Z4442 u96 96)⟩,⟨⟨Z1044,(R Z5661 u124 124),Z1044,Z1044⟩,⟨(R u121 Z2126 121),Z7728,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3326,(R Z4687 u124 124)⟩⟩,⟨⟨⟨Z163,Z4927,Z163,Z163⟩,⟨(R u62 Z1516 62),Z6766,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u107 Z2428 107),Z3754⟩,⟨⟨(R u1 Z398 1),(R Z5236 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1819,Z6978,Z1819,Z1819⟩,Z2635,(R (R Z4038 u76 76) u120 120)⟩,⟨⟨(R u71 Z746 71),Z5546,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1976,(R Z7521 u82 82),Z1976,Z1976⟩,(R u63 Z2833 63),(R Z4503 u120 120)⟩,⟨⟨Z1083,Z5711,Z1083,Z1083⟩,⟨(R u107 Z2219 107),Z7812,(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3386,(R Z4745 u76 76)⟩⟩,⟨⟨⟨Z268,(R Z4979 u96 96),Z268,Z268⟩,⟨(R u65 Z1689 65),(R Z6801 u82 82),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2485,Z3825⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z5262,(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨Z1835,Z7223,Z1835,Z1835⟩,Z2668,Z4206⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z5588 u96 96),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u71 Z2022 71),Z7587,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2940 57),Z4562⟩,⟨⟨(R u7 Z1149 7),(R (R Z5750 u120 120) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2258,Z3498,(R Z4815 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4847 u76 76) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5826 u124 124),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,(R Z2345 u125 125),Z3616⟩,⟨⟨(R u71 Z322 71),Z5013,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1741,Z6835,Z1741,Z1741⟩,(R u57 Z2515 57),Z3876⟩,⟨⟨Z650,(R Z5300 u120 120),Z650,Z650⟩,⟨(R u117 Z1905 117),Z7430,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R (R (R Z2718 u84 84) u120 120) u124 124),Z4399⟩,⟨⟨(R u20 Z974 20),(R Z5627 u96 96),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z2081 u120 120),Z7707,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),Z4650⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4884 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1470 u61 61),Z6720,(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R u126 Z2384 126),Z3708⟩,⟨⟨(R u7 Z343 7),(R (R Z5054 u120 120) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1763,Z6868,Z1763,Z1763⟩,Z2585,(R Z3967 u124 124)⟩,⟨⟨(R u7 Z713 7),(R Z5529 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1951,(R Z7494 u82 82),Z1951,Z1951⟩,(R u62 Z2789 62),(R Z4451 u96 96)⟩,⟨⟨(R u117 Z1053 117),(R Z5670 u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2160 u10 10),Z7772,(R Z2160 u10 10),(R Z2160 u10 10)⟩,Z3341,(R Z4703 u124 124)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4932,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u63 Z1562 63),Z6782,(R u63 Z1562 63),(R u63 Z1562 63)⟩,(R u107 Z2438 107),Z3760⟩,⟨⟨(R u65 Z424 65),(R Z5241 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1823,Z6990,Z1823,Z1823⟩,Z2645,Z4055⟩,⟨⟨Z761,Z5560,Z761,Z761⟩,⟨(R u7 Z1990 7),(R Z7548 u82 82),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u117 Z2864 117),Z4514⟩,⟨⟨Z1100,Z5725,Z1100,Z1100⟩,⟨(R u107 Z2230 107),Z7817,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3424,(R (R Z4771 u76 76) u96 96)⟩⟩,⟨⟨⟨Z287,(R Z4984 u96 96),Z287,Z287⟩,⟨(R u65 Z1698 65),(R Z6805 u82 82),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2490,Z3829⟩,⟨⟨Z555,Z5269,Z555,Z555⟩,⟨Z1839,Z7247,Z1839,Z1839⟩,Z2674,Z4215⟩,⟨⟨(R u1 Z817 1),(R (R Z5596 u96 96) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2044,Z7614,Z2044,Z2044⟩,(R u57 Z2947 57),Z4570⟩,⟨⟨(R u71 Z1165 71),(R Z5765 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2262,Z3512,(R Z4820 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4856 u76 76) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5840 u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,(R u62 Z2354 62),Z3620⟩,⟨⟨(R u71 Z327 71),(R Z5019 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1749,Z6848,Z1749,Z1749⟩,(R u121 Z2541 121),Z3880⟩,⟨⟨(R Z673 u10 10),(R (R Z5310 u120 120) u124 124),(R Z673 u10 10),(R Z673 u10 10)⟩,⟨Z1924,Z7440,Z1924,Z1924⟩,(R u117 Z2758 117),(R Z4416 u124 124)⟩,⟨⟨(R u20 Z982 20),(R (R Z5636 u96 96) u124 124),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u57 Z2093 57),Z7713,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z4666 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4891 u76 76) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z6750 u82 82),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,(R u126 Z2391 126),Z3715⟩,⟨⟨(R u71 Z363 71),Z5225,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1792,Z6877,Z1792,Z1792⟩,Z2598,(R Z3994 u76 76)⟩,⟨⟨(R u7 Z722 7),Z5535,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1962,(R Z7500 u82 82),Z1962,Z1962⟩,(R u126 (R u117 Z2806 117) 126),(R (R Z4463 u96 96) u124 124)⟩,⟨⟨(R u117 Z1062 117),(R Z5691 u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u74 Z2166 74),Z7798,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3372,(R (R Z4724 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4967,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1603 u96 96) u127 127),Z6791,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,Z2463,Z3776⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z5248,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1827,Z7032,Z1827,Z1827⟩,Z2655,Z4083⟩,⟨⟨Z772,Z5567,Z772,Z772⟩,⟨(R u7 Z1997 7),(R Z7558 u82 82),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z2899 u64 64),Z4528⟩,⟨⟨(R Z1126 u94 94),(R Z5730 u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R u107 Z2240 107) u123 123),Z7827,(R (R u107 Z2240 107) u123 123),(R (R u107 Z2240 107) u123 123)⟩,Z3437,(R Z4776 u76 76)⟩⟩,⟨⟨⟨Z291,Z4992,Z291,Z291⟩,⟨(R u65 Z1704 65),Z6813,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2497,Z3858⟩,⟨⟨Z599,(R Z5274 u120 120),Z599,Z599⟩,⟨Z1852,Z7288,Z1852,Z1852⟩,(R u20 Z2679 20),Z4235⟩,⟨⟨(R u65 Z856 65),(R Z5602 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2053,Z7624,Z2053,Z2053⟩,(R u62 (R u57 Z2970 57) 62),(R Z4582 u124 124)⟩,⟨⟨(R u71 Z1174 71),(R Z5771 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2279,Z3527,(R (R Z4827 u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4833 u76 76) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1191,(R Z5780 u120 120),Z1191,Z1191⟩,(R Z2319 u61 61),Z3589⟩,⟨⟨Z296,(R Z5000 u124 124),Z296,Z296⟩,⟨Z1726,Z6818,Z1726,Z1726⟩,Z2502,Z3863⟩,⟨⟨Z632,(R Z5289 u120 120),Z632,Z632⟩,⟨Z1862,(R Z7398 u82 82),Z1862,Z1862⟩,(R u20 Z2684 20),(R Z4247 u124 124)⟩,⟨⟨(R Z943 u27 27),(R Z5610 u96 96),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2067,Z7641,Z2067,Z2067⟩,(R Z3092 u64 64),Z4628⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4865 u76 76) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u92 (R u91 Z1375 91) 92),(R Z5855 u124 124),(R u92 (R u91 Z1375 91) 92),(R u92 (R u91 Z1375 91) 92)⟩,(R u62 Z2364 62),Z3647⟩,⟨⟨(R u71 Z332 71),Z5036,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1755,Z6858,Z1755,Z1755⟩,(R u121 (R u117 Z2550 117) 121),Z3885⟩,⟨⟨(R Z678 u10 10),(R Z5514 u96 96),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1931,Z7467,Z1931,Z1931⟩,(R (R u117 Z2769 117) u125 125),(R Z4432 u96 96)⟩,⟨⟨(R (R u20 Z995 20) u28 28),(R (R Z5645 u96 96) u124 124),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7723,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z4683 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4924 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u62 Z1509 62),Z6759,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u63 Z2409 63),Z3739⟩,⟨⟨(R u71 Z368 71),(R Z5232 u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u107 Z1808 107),(R Z6950 u82 82),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R (R Z2612 u82 82) u122 122),(R Z4026 u76 76)⟩,⟨⟨(R u71 Z740 71),Z5543,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1973,(R Z7516 u82 82),Z1973,Z1973⟩,Z2825,Z4495⟩,⟨⟨Z1077,(R (R Z5705 u120 120) u124 124),Z1077,Z1077⟩,⟨(R Z2183 u122 122),Z7808,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3382,(R Z4741 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4973,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z6797 u82 82),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R Z2480 u64 64),Z3784⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z5258,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1832,(R Z7211 u82 82),Z1832,Z1832⟩,(R Z2665 u123 123),Z4197⟩,⟨⟨Z788,(R Z5575 u124 124),Z788,Z788⟩,⟨(R u71 Z2016 71),Z7584,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2933 57),(R Z4548 u124 124)⟩,⟨⟨(R u7 Z1139 7),(R Z5740 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2255,Z3456,(R (R Z4782 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4842 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z1199 20),(R Z5821 u124 124),(R u20 Z1199 20),(R u20 Z1199 20)⟩,Z2339,Z3613⟩,⟨⟨(R u71 Z319 71),Z5006,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1735,Z6832,Z1735,Z1735⟩,Z2506,Z3873⟩,⟨⟨Z646,(R Z5295 u120 120),Z646,Z646⟩,⟨Z1871,Z7416,Z1871,Z1871⟩,(R (R (R Z2714 u84 84) u120 120) u124 124),Z4383⟩,⟨⟨(R Z966 u84 84),(R (R Z5615 u96 96) u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2077 u120 120),Z7697,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u62 Z3191 62),(R Z4642 u124 124)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4880 u76 76) u120 120),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1450,(R Z6717 u82 82),Z1450,Z1450⟩,(R u126 Z2377 126),Z3675⟩,⟨⟨(R u7 Z338 7),(R Z5044 u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1760,Z6865,Z1760,Z1760⟩,Z2581,Z3943⟩,⟨⟨(R u74 Z689 74),(R (R Z5519 u96 96) u124 124),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1942,Z7472,Z1942,Z1942⟩,(R u62 Z2783 62),(R Z4447 u96 96)⟩,⟨⟨(R Z1046 u53 53),Z5664,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u121 Z2128 121),Z7729,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3328,(R Z4688 u124 124)⟩⟩,⟨⟨⟨Z180,Z4929,Z180,Z180⟩,⟨(R u62 Z1520 62),Z6768,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2429,Z3756⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z5237 u96 96),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1820,Z6980,Z1820,Z1820⟩,Z2640,(R (R Z4042 u76 76) u124 124)⟩,⟨⟨(R u71 Z751 71),(R Z5548 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1984 7),(R Z7539 u82 82),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u63 Z2834 63),(R Z4504 u120 120)⟩,⟨⟨Z1088,Z5712,Z1088,Z1088⟩,⟨(R u107 Z2224 107),Z7813,(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3388,(R Z4746 u76 76)⟩⟩,⟨⟨⟨Z269,(R Z4980 u96 96),Z269,Z269⟩,⟨(R u65 Z1692 65),(R Z6802 u82 82),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2486,Z3826⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z5263,(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨Z1836,Z7241,Z1836,Z1836⟩,(R u20 Z2670 20),Z4209⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z5591 u96 96),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u71 Z2023 71),Z7605,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2941 57),Z4564⟩,⟨⟨(R u71 Z1158 71),Z5761,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2259,Z3500,(R Z4816 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4849 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z5829 u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,(R Z2346 u125 125),Z3617⟩,⟨⟨(R u71 Z324 71),Z5014,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1743,Z6836,Z1743,Z1743⟩,(R u57 Z2516 57),Z3877⟩,⟨⟨Z651,(R Z5301 u124 124),Z651,Z651⟩,⟨(R u117 Z1911 117),Z7436,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2746 117),Z4403⟩,⟨⟨(R u20 Z976 20),(R (R Z5629 u96 96) u120 120),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z2082 u120 120),Z7708,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u126 Z3201 126),Z4654⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4886 u76 76) u120 120),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1471 u61 61),Z6724,(R Z1471 u61 61),(R Z1471 u61 61)⟩,(R u126 Z2386 126),Z3710⟩,⟨⟨(R u7 Z344 7),(R Z5222 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1787 u43 43),Z6874,(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z2586,(R Z3982 u76 76)⟩,⟨⟨(R u7 Z714 7),(R Z5530 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1954,(R Z7496 u82 82),Z1954,Z1954⟩,(R u62 Z2790 62),(R (R Z4458 u96 96) u120 120)⟩,⟨⟨Z1054,(R Z5684 u120 120),Z1054,Z1054⟩,⟨(R Z2161 u10 10),Z7774,(R Z2161 u10 10),(R Z2161 u10 10)⟩,Z3351,(R Z4704 u124 124)⟩⟩,⟨⟨⟨Z194,(R Z4934 u120 120),Z194,Z194⟩,⟨(R u63 Z1563 63),Z6785,(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R u107 Z2440 107),Z3762⟩,⟨⟨(R u65 Z431 65),(R Z5242 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1824,Z7003,Z1824,Z1824⟩,Z2646,Z4067⟩,⟨⟨Z764,(R Z5563 u120 120),Z764,Z764⟩,⟨(R u7 Z1992 7),(R Z7549 u82 82),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z2876 u120 120) u127 127),Z4523⟩,⟨⟨Z1102,Z5726,Z1102,Z1102⟩,⟨(R (R u107 Z2236 107) u123 123),Z7823,(R (R u107 Z2236 107) u123 123),(R (R u107 Z2236 107) u123 123)⟩,Z3425,(R Z4772 u76 76)⟩⟩,⟨⟨⟨Z288,(R Z4985 u96 96),Z288,Z288⟩,⟨(R u65 Z1700 65),Z6807,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2491,Z3830⟩,⟨⟨Z564,Z5270,Z564,Z564⟩,⟨Z1842,Z7265,Z1842,Z1842⟩,(R u20 Z2675 20),Z4223⟩,⟨⟨(R u1 Z823 1),(R Z5598 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2047,Z7615,Z2047,Z2047⟩,(R u121 Z2961 121),Z4571⟩,⟨⟨(R u71 Z1167 71),(R Z5766 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u107 Z2269 107),Z3515,(R (R Z4823 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4857 u76 76) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z5841 u124 124),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,(R u62 Z2356 62),Z3633⟩,⟨⟨(R u71 Z328 71),Z5029,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1750,Z6849,Z1750,Z1750⟩,(R u121 Z2542 121),Z3881⟩,⟨⟨(R Z674 u10 10),(R Z5509 u96 96),(R Z674 u10 10),(R Z674 u10 10)⟩,⟨Z1925,Z7442,Z1925,Z1925⟩,(R u117 Z2761 117),(R Z4422 u96 96)⟩,⟨⟨(R u20 Z983 20),(R Z5638 u96 96),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7714,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u63 Z3231 63),(R Z4667 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4892 u76 76) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z6751,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,(R u126 Z2393 126),Z3733⟩,⟨⟨(R u71 Z364 71),Z5227,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u107 Z1793 107),Z6879,(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R Z2607 u122 122),(R Z4002 u76 76)⟩,⟨⟨(R u7 Z723 7),Z5536,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1963,(R Z7508 u82 82),Z1963,Z1963⟩,(R u126 (R u117 Z2807 117) 126),(R (R Z4464 u96 96) u124 124)⟩,⟨⟨(R u117 Z1064 117),(R Z5695 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u74 Z2171 74),Z7799,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3373,(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4968,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1609,Z6792,Z1609,Z1609⟩,Z2469,Z3778⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z5252,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨Z1828,Z7191,Z1828,Z1828⟩,Z2658,Z4100⟩,⟨⟨Z774,(R Z5569 u120 120),Z774,Z774⟩,⟨(R u71 Z2007 71),(R Z7562 u82 82),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R Z2900 u64 64),Z4530⟩,⟨⟨(R (R Z1127 u82 82) u94 94),Z5732,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R (R u107 Z2241 107) u123 123),Z7828,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3451,(R Z4777 u76 76)⟩⟩,⟨⟨⟨Z292,Z4994,Z292,Z292⟩,⟨Z1706,Z6814,Z1706,Z1706⟩,Z2498,Z3859⟩,⟨⟨Z609,(R Z5275 u124 124),Z609,Z609⟩,⟨Z1856,(R Z7307 u82 82),Z1856,Z1856⟩,Z2680,(R Z4241 u120 120)⟩,⟨⟨(R (R Z859 u82 82) u89 89),(R Z5603 u96 96),(R (R Z859 u82 82) u89 89),(R (R Z859 u82 82) u89 89)⟩,⟨Z2054,Z7627,Z2054,Z2054⟩,(R u62 (R u57 Z2971 57) 62),(R Z4583 u124 124)⟩,⟨⟨(R u71 Z1175 71),(R Z5772 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2294 u76 76) u124 124),Z3528,(R (R Z4828 u76 76) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22409 ok22409)
