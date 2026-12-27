import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s33899 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506533) (lf 57349) (lf 57349)) (node (lf 123705863938193) (lf 8043735265026314502172) (lf 123705863938193) (lf 123705863938193)) (node (lf 1044949476249747592) (lf 8855491107652069310536) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15638241481) (lf 882787996242837526) (lf 15638241481) (lf 15638241481))) (node (node (lf 1155211) (lf 94560953106443) (lf 1155211) (lf 1155211)) (node (lf 15906250925) (lf 1053959967663112232) (lf 15906250925) (lf 15906250925)) (node (lf 6107619411) (lf 9150666042126304673878) (lf 6107619411) (lf 6107619411)) (node (lf 132507191877809) (lf 882793493800976416) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403111059) (lf 1008916276754251848) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322647) (lf 8855419034664868462636) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765561280206010400794) (lf 891813890416492552) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 17249018081) (lf 891809489148756016) (lf 17249018081) (lf 17249018081))) (node (node (lf 1286173) (lf 1053967664244621323) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 119859653066816) (lf 13624713411) (lf 13624713411)) (node (lf 12986944728738600517664) (lf 1071933684510818316) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3440941) (lf 999907975236354118) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335431) (lf 3391859) (lf 1335431) (lf 1335431)) (node (lf 15369347235) (lf 8412724189696705167388) (lf 15369347235) (lf 15369347235)) (node (lf 5436465227) (lf 123159932829786) (lf 5436465227) (lf 5436465227)) (node (lf 131407411962059) (lf 127553415872534) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 385055) (lf 900814492534374444) (lf 385055) (lf 385055)) (node (lf 12819243183) (lf 7896026213243641315372) (lf 12819243183) (lf 12819243183)) (node (lf 102762974726248130400632852) (lf 9150666047623862812768) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974947) (lf 882806693175001126) (lf 974947) (lf 974947))) (node (node (lf 1286293) (lf 15301640203) (lf 1286293) (lf 1286293)) (node (lf 1556650) (lf 9150449851752004452406) (lf 1556650) (lf 1556650)) (node (lf 6241869909) (lf 8191246156226359771144) (lf 6241869909) (lf 6241869909)) (node (lf 3227913) (lf 1071961177267748926) (lf 3227913) (lf 3227913))) (node (node (lf 121506572230805) (lf 1053928081825529884) (lf 121506572230805) (lf 121506572230805)) (node (lf 117111478853765) (lf 8634040102376557953088) (lf 117111478853765) (lf 117111478853765)) (node (lf 1859683) (lf 7305793440084505690132) (lf 1859683) (lf 1859683)) (node (lf 3522881) (lf 130857453863000) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000343173) (lf 3506557) (lf 10000343173) (lf 10000343173)) (node (lf 162730472685576) (lf 12214255656) (lf 162730472685576) (lf 162730472685576)) (node (lf 16040714443) (lf 8265105231896812109908) (lf 16040714443) (lf 16040714443)) (node (lf 15906726117) (lf 792718202718519322) (lf 15906726117) (lf 15906726117))) (node (node (lf 1695903) (lf 12214919222) (lf 1695903) (lf 1695903)) (node (lf 35737416605713) (lf 109962706092076) (lf 35737416605713) (lf 35737416605713)) (node (lf 103367511432038939215151174) (lf 7674512142180183867400) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147447) (lf 828759099868315690) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282224791) (lf 1026937269984591883) (lf 12282224791) (lf 12282224791)) (node (lf 12953575583) (lf 8043735279319965663286) (lf 12953575583) (lf 12953575583)) (node (lf 6510338135) (lf 8191029985643268849676) (lf 6510338135) (lf 6510338135)) (node (lf 3195157) (lf 130857454469230) (lf 3195157) (lf 3195157))) (node (node (lf 4228112411) (lf 7379517370382741323804) (lf 4228112411) (lf 4228112411)) (node (lf 13490512067) (lf 117661166649416) (lf 13490512067) (lf 13490512067)) (node (lf 15638241507) (lf 828750302432985110) (lf 15638241507) (lf 15638241507)) (lf 3211601))) (node (node (node (lf 1368199) (lf 819740897712504843) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 14630469672) (lf 1417261) (lf 1417261)) (node (lf 132506252353743) (lf 9150611997831264501844) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192090831) (lf 828753601639006240) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 11879456909) (lf 954868683179196480) (lf 11879456909) (lf 11879456909)) (node (lf 1080969475564880016) (lf 7896161321232462676012) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 48934106603593) (lf 828750301493461000) (lf 48934106603593) (lf 48934106603593)) (node (lf 140754200477880) (lf 1071950177185234986) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 101165808402580) (lf 1008926169741606919) (lf 101165808402580) (lf 101165808402580)) (node (lf 141300197744817) (lf 9150593966940080570422) (lf 141300197744817) (lf 141300197744817)) (node (lf 122610245099679) (lf 909828289194442764) (lf 122610245099679) (lf 122610245099679)) (node (lf 3490077) (lf 909834882774548548) (lf 3490077) (lf 3490077))) (node (node (lf 35736342749213) (lf 7822320292945868685340) (lf 35736342749213) (lf 35736342749213)) (node (lf 48933166948361) (lf 8412679177889687191624) (lf 48933166948361) (lf 48933166948361)) (node (lf 15637995687) (lf 792716003695263766) (lf 15637995687) (lf 15637995687)) (lf 3440987)))) (node (node (node (node (lf 548869) (lf 3457387) (lf 548869) (lf 548869)) (node (lf 15101075617) (lf 8855392004271011168284) (lf 15101075617) (lf 15101075617)) (node (lf 12175328513094792527882) (lf 119860995244116) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136905372803301) (lf 7674737329858134196246) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1155085) (lf 1105960) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 1053962166686400552) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 9150593986731289870426) (lf 14295916739) (lf 14295916739)) (node (lf 141303419314385) (lf 1044943975939096608) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1220629) (lf 1080973870792310856) (lf 1220629) (lf 1220629)) (node (lf 1107986675685179542) (lf 8855446056262632734764) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 121510733373595) (lf 127555697967112) (lf 121510733373595) (lf 121510733373595)) (node (lf 17248821441) (lf 909823887658270768) (lf 17248821441) (lf 17248821441))) (node (node (lf 18143888187405) (lf 1117018060974129252) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161600707) (lf 131954281152576) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212065) (lf 828753600833699860) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244337) (lf 1071984267951456326) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597579) (lf 3424633) (lf 1597579) (lf 1597579)) (node (lf 15369347205) (lf 8634103132980131954716) (lf 15369347205) (lf 15369347205)) (node (lf 5302214727) (lf 136354072559706) (lf 5302214727) (lf 5302214727)) (node (lf 1071986469458690218) (lf 6493974574551758274586) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1187979) (lf 954857688062918700) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 8855256905078282829868) (lf 16040452267) (lf 16040452267)) (node (lf 117112149942421) (lf 101166210785318) (lf 117112149942421) (lf 117112149942421)) (node (lf 679987) (lf 101166210547750) (lf 679987) (lf 679987))) (node (node (lf 1745045) (lf 15704612970) (lf 1745045) (lf 1745045)) (node (lf 4362575917) (lf 8265042165009354391606) (lf 4362575917) (lf 4362575917)) (node (lf 6241820701) (lf 8191291192222633558024) (lf 6241820701) (lf 6241820701)) (node (lf 3178765) (lf 127556503666756) (lf 3178765) (lf 3178765))) (node (node (lf 121506840682637) (lf 7084324429206577840156) (lf 121506840682637) (lf 121506840682637)) (node (lf 954873085387358340) (lf 8412697187890150195264) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15369789635) (lf 891794095985967124) (lf 15369789635) (lf 15369789635)) (lf 3227973))) (node (node (node (lf 1155205) (lf 3408255) (lf 1155205) (lf 1155205)) (node (lf 10994466657705893576714) (lf 12885426216) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8781650092566125297862) (lf 9150548947436481200212) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906676909) (lf 127555698114586) (lf 15906676909) (lf 15906676909))) (node (node (lf 1140957193) (lf 981884783385329718) (lf 1140957193) (lf 1140957193)) (node (lf 62125695639569) (lf 8412616112101741101100) (lf 62125695639569) (lf 62125695639569)) (node (lf 118211661586583) (lf 5682272789415183171592) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130775) (lf 101166478983210) (lf 16712130775) (lf 16712130775))) (node (node (lf 7896026205551422750854) (lf 1080980466318344203) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 864796144030826654) (lf 9150539923744552026166) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6376087639) (lf 8781343810401557757964) (lf 6376087639) (lf 6376087639)) (node (lf 3227927) (lf 1044943977952362558) (lf 3227927) (lf 3227927))) (node (node (lf 6375858207) (lf 9150404801462079504412) (lf 6375858207) (lf 6375858207)) (node (lf 14430036163) (lf 128656283091016) (lf 14430036163) (lf 14430036163)) (node (lf 15906709733) (lf 720658409657204758) (lf 15906709733) (lf 15906709733)) (lf 3375445))) (node (node (node (lf 9740205138888510980100) (lf 954848891969896476) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11068316686594672508940) (lf 16107044904) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 132506252353681) (lf 8412697199984778100822) (lf 132506252353681) (lf 132506252353681)) (node (lf 16040943823) (lf 792721501253402656) (lf 16040943823) (lf 16040943823))) (node (node (lf 14026940553) (lf 981890280943468608) (lf 14026940553) (lf 14026940553)) (node (lf 1515669) (lf 8634031084182186917932) (lf 1515669) (lf 1515669)) (node (lf 66526426882121) (lf 7305658325498614562824) (lf 66526426882121) (lf 66526426882121)) (node (lf 892989) (lf 936849889374634032) (lf 892989) (lf 892989))) (node (node (lf 1269787) (lf 1053962168632688730) (lf 1269787) (lf 1269787)) (node (lf 141300197695649) (lf 9150666024534118629430) (lf 141300197695649) (lf 141300197695649)) (node (lf 1008928926708908190) (lf 127555697999884) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244321) (lf 8781587035567761784900) (lf 3244321) (lf 3244321))) (node (node (lf 10625612834976808796176) (lf 8633977032190565351452) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 110514274869385) (lf 8265123239698251857992) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577847495) (lf 855785094336987158) (lf 16577847495) (lf 16577847495)) (lf 3244383)))) (node (node (node (node (lf 548883) (lf 3309935) (lf 548883) (lf 548883)) (node (lf 2886000675) (lf 8634040082585348653084) (lf 2886000675) (lf 2886000675)) (node (lf 129207314800843) (lf 131955623329876) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925227) (lf 8781541974282720559126) (lf 1925227) (lf 1925227))) (node (node (lf 9887652997286160605194) (lf 117656804573224) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3154468903) (lf 1117015860944044072) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 8855491117547673960538) (lf 14430134419) (lf 14430134419)) (node (lf 9445818464107210014928) (lf 8191291205416773091360) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1243039678052057092) (lf 14362402902) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16711622839) (lf 9150611975841031946284) (lf 16711622839) (lf 16711622839)) (node (lf 120410684874907) (lf 7305793433487435923464) (lf 120410684874907) (lf 120410684874907)) (node (lf 3318163) (lf 999895880608448560) (lf 3318163) (lf 3318163))) (node (node (lf 85837127663781805736280084) (lf 1117024658312331376) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8338874188302428700867) (lf 8265096213702441074752) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709890896033) (lf 7010555462912068419604) (lf 123709890896033) (lf 123709890896033)) (node (lf 3424567) (lf 127556905533514) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7158066364012550996100) (lf 3539321) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 864785690750451752) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449731143) (lf 136354475212896) (lf 7449731143) (lf 7449731143)) (node (lf 1941613) (lf 8781370839695903424538) (lf 1941613) (lf 1941613))) (node (node (lf 1695889) (lf 981879282806915083) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 7822284272944942678060) (lf 1450033) (lf 1450033)) (node (lf 117112082825364) (lf 7305541231908302716936) (lf 117112082825364) (lf 117112082825364)) (node (lf 1859795) (lf 882796792335859750) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 16643981323) (lf 1237015) (lf 1237015)) (node (lf 35738356211759) (lf 117659958689846) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101305045) (lf 1071931485487562760) (lf 15101305045) (lf 15101305045)) (node (lf 3326221) (lf 1071965575314260038) (lf 3326221) (lf 3326221))) (node (node (lf 990878240020267148) (lf 7895981168451274506268) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1026937276696404100) (lf 8412724209487914467392) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1859747) (lf 936830092259754004) (lf 1859747) (lf 1859747)) (lf 3260743))) (node (node (node (lf 1613957) (lf 3539327) (lf 1613957) (lf 1613957)) (node (lf 129204361732267) (lf 1026926274868150312) (lf 129204361732267) (lf 129204361732267)) (node (lf 62128917192777) (lf 8855419056655101018196) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856929871) (lf 7453376403172240179226) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 2214731785) (lf 1026920777309929483) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607919) (lf 116559775957036) (lf 132504104607919) (lf 132504104607919)) (node (lf 135804116066455) (lf 7453160220494521352200) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577650871) (lf 891806190613872682) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416458903) (lf 1008923973335646294) (lf 12416458903) (lf 12416458903)) (node (lf 1441187619047702576) (lf 8634040096878999814198) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6376054815) (lf 828753600296828940) (lf 6376054815) (lf 6376054815)) (node (lf 3162395) (lf 999903577189843006) (lf 3162395) (lf 3162395))) (node (node (lf 14966595743) (lf 7896071240443822080028) (lf 14966595743) (lf 14966595743)) (node (lf 44535120453701) (lf 8043735289215570313288) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040927459) (lf 828753600967917590) (lf 16040927459) (lf 16040927459)) (lf 3490133))) (node (node (node (lf 13490004101) (lf 981870486713761803) (lf 13490004101) (lf 13490004101)) (node (lf 11068532865973856059404) (lf 1008922871206674472) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1080987069898670224) (lf 8634085150467459645526) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129856716849) (lf 127555698163744) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7674638256168252833928) (lf 1053947873035026443) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 34638307581975) (lf 8265105209906579554348) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769417) (lf 828759097586614280) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105565) (lf 1071957878195994672) (lf 2105565) (lf 2105565))) (node (node (lf 10671595675) (lf 1026943867054456839) (lf 10671595675) (lf 10671595675)) (node (lf 1153027620231119008) (lf 8043681241621995257920) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 53332690051161) (lf 891789697939456012) (lf 53332690051161) (lf 53332690051161)) (node (lf 3211559) (lf 7674755370644922777670) (lf 3211559) (lf 3211559))) (node (node (lf 123705863954589) (lf 117658213859356) (lf 123705863954589) (lf 123705863954589)) (node (lf 128107132035269) (lf 9150566955237920948296) (lf 128107132035269) (lf 128107132035269)) (node (lf 1108016365787955398) (lf 101165136805910) (lf 1108016365787955398) (lf 1108016365787955398)) (lf 3408225)))) (node (node (node (node (lf 1204357) (lf 3441009) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 8412697168098940895260) (lf 11476983971) (lf 11476983971)) (node (lf 1053962173398212746) (lf 125358687682646) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 13355938164705535279146) (lf 8191291199919214952470) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 702640716170477700) (lf 125351036780555) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7449468967) (lf 1117024657037197352) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 8855464099248444571744) (lf 1744981) (lf 1744981)) (node (lf 9445818464106941382832) (lf 828755801064947750) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10537312403) (lf 15033491552) (lf 10537312403) (lf 10537312403)) (node (lf 16711688377) (lf 105565330604086) (lf 16711688377) (lf 16711688377)) (node (lf 990912328639266970) (lf 1044942874816839688) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3514795) (lf 891817192172601406) (lf 3514795) (lf 3514795))) (node (node (lf 88521223397525) (lf 954848888546983964) (lf 88521223397525) (lf 88521223397525)) (node (lf 117111478853827) (lf 9150539929242110165056) (lf 117111478853827) (lf 117111478853827)) (node (lf 1153045214564941984) (lf 891813891221798932) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3408193) (lf 1071971067906162768) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409392645) (lf 3391869) (lf 1409392645) (lf 1409392645)) (node (lf 12282355879) (lf 981879282806915112) (lf 12282355879) (lf 12282355879)) (node (lf 14966989007) (lf 131957099724906) (lf 14966989007) (lf 14966989007)) (node (lf 7584194661) (lf 765696604954247194) (lf 7584194661) (lf 7584194661))) (node (node (lf 1302663) (lf 1053936880133685292) (lf 1302663) (lf 1302663)) (node (lf 62125695688745) (lf 8412580083304722071596) (lf 62125695688745) (lf 62125695688745)) (node (lf 52232775721031) (lf 5903624711100845686792) (lf 52232775721031) (lf 52232775721031)) (node (lf 958549) (lf 1044943976341749798) (lf 958549) (lf 958549))) (node (node (lf 84023517546408279781031942) (lf 981901276059746388) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228309023) (lf 128655075131446) (lf 4228309023) (lf 4228309023)) (node (lf 1826911) (lf 828744804203675660) (lf 1826911) (lf 1826911)) (node (lf 3260687) (lf 122058139484248) (lf 3260687) (lf 3260687))) (node (node (lf 2214846487) (lf 8633850931400998748188) (lf 2214846487) (lf 2214846487)) (node (lf 12027664485213765386246) (lf 9150611986836148224064) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 13134604257418382426180) (lf 828747003898052630) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3195211))) (node (node (node (lf 319495) (lf 85770966990876) (lf 319495) (lf 319495)) (node (lf 11745452195) (lf 963880277192015912) (lf 11745452195) (lf 11745452195)) (node (lf 12396716473473078771728) (lf 8855446078252865290324) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7449960527) (lf 936833390794637338) (lf 7449960527) (lf 7449960527))) (node (node (lf 5436088337) (lf 12885426183) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607889) (lf 125355869110316) (lf 132504104607889) (lf 132504104607889)) (node (lf 1108003719927611542) (lf 1044917586049024008) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1693419988264583256) (lf 1044946175633473578) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12416360585) (lf 1053959967663112203) (lf 12416360585) (lf 12416360585)) (node (lf 1441187618913386528) (lf 8634058111277509328950) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 123710025195679) (lf 828759097855049740) (lf 123710025195679) (lf 123710025195679)) (node (lf 3375389) (lf 891820484265033796) (lf 3375389) (lf 3375389))) (node (node (lf 12819095703) (lf 8633941003393546321948) (lf 12819095703) (lf 12819095703)) (node (lf 44535120453641) (lf 8855392028460266979400) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040927431) (lf 7010555464011580047382) (lf 16040927431) (lf 16040927431)) (lf 3277145))) (node (node (node (lf 106507) (lf 1053928081825431563) (lf 106507) (lf 106507)) (node (lf 11611234445) (lf 1117009263874179112) (lf 11611234445) (lf 11611234445)) (node (lf 5839167571) (lf 8855464093750886432854) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792527724592) (lf 8191210140623480274976) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1812127763) (lf 954873081494143048) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091751) (lf 9150548925446248644652) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909840411) (lf 792708307113869320) (lf 52232909840411) (lf 52232909840411)) (node (lf 210014640652350) (lf 7674728336952530599984) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10671579283) (lf 1080987063388209163) (lf 10671579283) (lf 10671579283)) (node (lf 4765294659) (lf 8855337980866691924032) (lf 4765294659) (lf 4765294659)) (node (lf 53332689952801) (lf 936825694213242892) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162411) (lf 936857580050448454) (lf 3162411) (lf 3162411))) (node (node (lf 10805813393) (lf 128653330300956) (lf 10805813393) (lf 10805813393)) (node (lf 1044949476249747652) (lf 9150593976835685220424) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1108016365787725990) (lf 1044939577221431318) (lf 1108016365787725990) (lf 1108016365787725990)) (lf 3375461))))) (node (node (node (node (node (lf 90117) (lf 3359083) (lf 90117) (lf 90117)) (node (lf 123708011454621) (lf 8265096193911231774748) (lf 123708011454621) (lf 123708011454621)) (node (lf 1044949476249731208) (lf 9150639012831959007304) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16712081641) (lf 8191237156723686408214) (lf 16712081641) (lf 16712081641))) (node (node (lf 1269899) (lf 100059182333963) (lf 1269899) (lf 1269899)) (node (lf 15906218125) (lf 1117010363385823272) (lf 15906218125) (lf 15906218125)) (node (lf 5839151123) (lf 8412724223781565628506) (lf 5839151123) (lf 5839151123)) (node (lf 132507057856721) (lf 8191237162221244547104) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14161207443) (lf 1008916277022687304) (lf 14161207443) (lf 14161207443)) (node (lf 855785096552431766) (lf 9150566939844758159404) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 12765570287405265141786) (lf 936849886690279432) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 17249018049) (lf 8191246178216592326704) (lf 17249018049) (lf 17249018049))) (node (node (lf 18143888236565) (lf 1080989262411497479) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161584323) (lf 123158187999296) (lf 14161584323) (lf 14161584323)) (node (lf 12986944728738332016672) (lf 6493929535256949604372) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3457325) (lf 127556637098054) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 1876131) (lf 8634085118581622439964) (lf 1876131) (lf 1876131)) (node (lf 5436465223) (lf 125358956118106) (lf 5436465223) (lf 5436465223)) (node (lf 131407411765419) (lf 1071939182068957206) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 647199) (lf 11543085063) (lf 647199) (lf 647199)) (node (lf 16040468655) (lf 8043600165833586163756) (lf 16040468655) (lf 16040468655)) (node (lf 102762974708232082422267924) (lf 9150639028225121796196) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974931) (lf 891813892429758502) (lf 974931) (lf 974931))) (node (node (lf 14295474325) (lf 15301959780) (lf 14295474325) (lf 14295474325)) (node (lf 1556634) (lf 109963377180726) (lf 1556634) (lf 1556634)) (node (lf 6241869853) (lf 1044943974328483848) (lf 6241869853) (lf 6241869853)) (node (lf 3260681) (lf 891820490707484740) (lf 3260681) (lf 3260681))) (node (node (lf 121506572230797) (lf 1080949679992406044) (lf 121506572230797) (lf 121506572230797)) (node (lf 125907571875973) (lf 8855401031261475225664) (lf 125907571875973) (lf 125907571875973)) (node (lf 7181475939) (lf 7674728321559367811092) (lf 7181475939) (lf 7181475939)) (lf 3547567))) (node (node (node (lf 1122437) (lf 3539325) (lf 1122437) (lf 1122437)) (node (lf 1333091880732508168) (lf 981884780365135912) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 14966972615) (lf 8412679184486756958292) (lf 14966972615) (lf 14966972615)) (node (lf 15906726061) (lf 909828290133966874) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695919) (lf 12214255627) (lf 1695919) (lf 1695919)) (node (lf 62126769446957) (lf 7822320301741961707564) (lf 62126769446957) (lf 62126769446957)) (node (lf 103367511432038939215151126) (lf 666607517547266056) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974935) (lf 7010555475006696325162) (lf 974935) (lf 974935))) (node (node (lf 14429708439) (lf 1053958870097805396) (lf 14429708439) (lf 14429708439)) (node (lf 106115691372703) (lf 8265096208204882935862) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690001951) (lf 8781325796003048243212) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227925) (lf 7674728344649111994430) (lf 3227925) (lf 3227925))) (node (node (lf 6375596059) (lf 100066027552796) (lf 6375596059) (lf 6375596059)) (node (lf 13893181639) (lf 119860189937736) (lf 13893181639) (lf 13893181639)) (node (lf 15906676963) (lf 7231844335302459260950) (lf 15906676963) (lf 15906676963)) (lf 3244369))) (node (node (node (lf 1630343) (lf 864776894657298443) (lf 1630343) (lf 1630343)) (node (lf 33538393350187) (lf 15033172008) (lf 33538393350187) (lf 33538393350187)) (node (lf 132506252353737) (lf 8855491114249139077204) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192090799) (lf 7674593220167616217120) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14026940557) (lf 954868679756480523) (lf 14026940557) (lf 14026940557)) (node (lf 1080969475564863632) (lf 8043735273822407524396) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 66526426882133) (lf 7305631303900850290696) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905708339384) (lf 882806693846089776) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 101165137297544) (lf 1008926169741606923) (lf 101165137297544) (lf 101165137297544)) (node (lf 141300197744801) (lf 8855464076158700388406) (lf 141300197744801) (lf 141300197744801)) (node (lf 1008928926708973774) (lf 936849886958714892) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3522845) (lf 936856480538820676) (lf 3522845) (lf 3522845))) (node (node (lf 53328528793629) (lf 8043681221830785957916) (lf 53328528793629) (lf 53328528793629)) (node (lf 48933703852041) (lf 8634040106774604464200) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040878279) (lf 8191147084731138834454) (lf 16040878279) (lf 16040878279)) (lf 3473755)))) (node (node (node (node (lf 155659) (lf 3506539) (lf 155659) (lf 155659)) (node (lf 123708011454609) (lf 9150539909450900865052) (lf 123708011454609) (lf 123708011454609)) (node (lf 99740291233317385788735498) (lf 123159530176596) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132506789388489) (lf 891795195497594902) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 80999653353768227677749252) (lf 327691) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 1080983764853276712) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 8634103167064992415834) (lf 14295916691) (lf 14295916691)) (node (lf 141303419314353) (lf 8781541979780278698016) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 46731190509587) (lf 1117002667811340360) (lf 46731190509587) (lf 46731190509587)) (node (lf 1107989974220062870) (lf 9150593961442522431532) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122610245066955) (lf 7305766411889671651336) (lf 122610245066955) (lf 122610245066955)) (node (lf 1157561459784024256) (lf 936845485422542896) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 33537319477269) (lf 1080992560946429963) (lf 33537319477269) (lf 33537319477269)) (node (lf 15235342531) (lf 136352327729216) (lf 15235342531) (lf 15235342531)) (node (lf 141302345490641) (lf 7305658332095684329492) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309873) (lf 936859779073704010) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 1876101) (lf 8855464061865049227292) (lf 1876101) (lf 1876101)) (node (lf 6375989323) (lf 125359358771296) (lf 6375989323) (lf 6375989323)) (node (lf 1071986469458493610) (lf 7305631313796454940698) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1187975) (lf 963864884028997643) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 9150404810258172526636) (lf 12819226791) (lf 12819226791)) (node (lf 121510330671253) (lf 101166881873968) (lf 121510330671253) (lf 121510330671253)) (node (lf 13651122103079349665842) (lf 999900283486847014) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10537312389) (lf 16107233392) (lf 10537312389) (lf 10537312389)) (node (lf 4362575901) (lf 8633977046484216512566) (lf 4362575901) (lf 4362575901)) (node (lf 15101305051) (lf 1044949471886704648) (lf 15101305051) (lf 15101305051)) (node (lf 3195149) (lf 936857586492899398) (lf 3195149) (lf 3195149))) (node (node (lf 720662262378037388) (lf 7379472334386467536924) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1026930679425286276) (lf 8634058116775067467840) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15369789603) (lf 8191246162823429537812) (lf 15369789603) (lf 15369789603)) (lf 3162439))) (node (node (node (lf 13221601413) (lf 3441023) (lf 13221601413) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 954868679756480552) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 8265123246295321624660) (lf 1712209) (lf 1712209)) (node (lf 1080994218402152620) (lf 7305793443383040573466) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 2214731789) (lf 981884780365135883) (lf 2214731789) (lf 2214731789)) (node (lf 91882494649641645491191824) (lf 8633977040986658373676) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 135804653068487) (lf 828744803935240200) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130743) (lf 127555698245674) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805764245) (lf 1117009264881107028) (lf 10805764245) (lf 10805764245)) (node (lf 1581121) (lf 8043744286519220420662) (lf 1581121) (lf 1581121)) (node (lf 6376087631) (lf 828750301761896460) (lf 6376087631) (lf 6376087631)) (node (lf 3277079) (lf 936853182003937342) (lf 3277079) (lf 3277079))) (node (node (lf 10805829787) (lf 7379562406379015110684) (lf 10805829787) (lf 10805829787)) (node (lf 14430101703) (lf 131954818023496) (lf 14430101703) (lf 14430101703)) (node (lf 15638241477) (lf 8191075027137100775446) (lf 15638241477) (lf 15638241477)) (lf 3391829))) (node (node (node (lf 79791760605864921497911300) (lf 954848888546885643) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11068532865974057410602) (lf 16643981352) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 1080987069898670280) (lf 8634058128869695373398) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16040943791) (lf 8781442900588476366880) (lf 16040943791) (lf 16040943791))) (node (node (lf 11879587985) (lf 981890277923356683) (lf 11879587985) (lf 11879587985)) (node (lf 1507476) (lf 8855392013067104190508) (lf 1507476) (lf 1507476)) (node (lf 53332287332425) (lf 747672310840082440) (lf 53332287332425) (lf 53332287332425)) (node (lf 761917) (lf 101166881636400) (lf 761917) (lf 761917))) (node (node (lf 10404098780955983101962) (lf 1053962166686400523) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 141300197630113) (lf 109964048269376) (lf 141300197630113) (lf 141300197630113)) (node (lf 1008928926440472734) (lf 7305793435686459179020) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3277089) (lf 999906875724726340) (lf 3277089) (lf 3277089))) (node (node (lf 10625756950164884652048) (lf 8855337961075482624028) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 128107132035271) (lf 8412697192288196706376) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577847463) (lf 882806692101259286) (lf 16577847463) (lf 16577847463)) (lf 3277151)))) (node (node (node (node (lf 548899) (lf 3342703) (lf 548899) (lf 548899)) (node (lf 1368227) (lf 8855401011470265925660) (lf 1368227) (lf 1368227)) (node (lf 129207314768067) (lf 136353669906516) (lf 129207314768067) (lf 129207314768067)) (node (lf 61030211084363) (lf 8191264178321450680342) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 95118293082253) (lf 119852807553035) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243499) (lf 1053967664244621352) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 9150639022727563657306) (lf 14698569923) (lf 14698569923)) (node (lf 9445818464107210014896) (lf 8781587015776552484896) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10537312403) (lf 14362001419) (lf 10537312403) (lf 10537312403)) (node (lf 12953526455) (lf 9150638997438796218412) (lf 12953526455) (lf 12953526455)) (node (lf 999920078253867210) (lf 7674728314962298044424) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3350935) (lf 127555160703024) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736280076) (lf 774704900767809564) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1613893) (lf 8412670166292385923136) (lf 1613893) (lf 1613893)) (node (lf 141302345375905) (lf 7305703368091958116372) (lf 141302345375905) (lf 141302345375905)) (node (lf 3277119) (lf 1071967769371279434) (lf 3277119) (lf 3277119)))) (node (node (node (lf 872488965) (lf 3187075) (lf 872488965) (lf 872488965)) (node (lf 10846892702916925472774) (lf 11543085096) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7449862223) (lf 128658162139236) (lf 7449862223) (lf 7449862223)) (node (lf 7584194667) (lf 828753601236353050) (lf 7584194667) (lf 7584194667))) (node (node (lf 1302667) (lf 1008900880973791243) (lf 1302667) (lf 1302667)) (node (lf 26941189365801) (lf 7896071249239915102252) (lf 26941189365801) (lf 26941189365801)) (node (lf 990909030104334484) (lf 7674476113383164837896) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16510632146) (lf 7674737338654227218470) (lf 16510632146) (lf 16510632146))) (node (node (lf 10256632915856606773254) (lf 16644137080) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356211743) (lf 119858981978166) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101304989) (lf 1044957168468213768) (lf 15101304989) (lf 15101304989)) (node (lf 3162383) (lf 127556906319946) (lf 3162383) (lf 3162383))) (node (node (lf 990879889489035404) (lf 8043555121041219354652) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1630279) (lf 8634085138372831739968) (lf 1630279) (lf 1630279)) (node (lf 15772442819) (lf 1044949472692011028) (lf 15772442819) (lf 15772442819)) (lf 3293511))) (node (node (node (lf 1105927) (lf 100064618266635) (lf 1105927) (lf 1105927)) (node (lf 11611234467) (lf 1116998268757737512) (lf 11611234467) (lf 11611234467)) (node (lf 53331750363153) (lf 9150566961834990714964) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856929839) (lf 7674737332057157451802) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3288473609) (lf 1080963973643681803) (lf 3288473609) (lf 3288473609)) (node (lf 106114751766673) (lf 117659287601196) (lf 106114751766673) (lf 106114751766673)) (node (lf 1108007568553951430) (lf 7674521149379438624776) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2039929) (lf 1044943976610185258) (lf 2039929) (lf 2039929))) (node (node (lf 12416376969) (lf 1008923970718318603) (lf 12416376969) (lf 12416376969)) (node (lf 1441187619047702560) (lf 9150548930943806783542) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 105784551419033653416149022) (lf 747674509863337996) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195163) (lf 127556100227134) (lf 3195163) (lf 3195163))) (node (node (lf 10671579287) (lf 8043645193033766928412) (lf 10671579287) (lf 10671579287)) (node (lf 48933166964805) (lf 8265096218100487585864) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638225095) (lf 6494019608349008805910) (lf 15638225095) (lf 15638225095)) (lf 3359063))) (node (node (node (lf 13490069641) (lf 1008892084880637963) (lf 13490069641) (lf 13490069641)) (node (lf 11068532865974057410572) (lf 1026937269984591912) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 8855446076609906933904) (lf 8855446079352376918102) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1657386792662171728) (lf 7305766425083811184672) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1204243) (lf 1116998269764829248) (lf 1204243) (lf 1204243)) (node (lf 11437260579116744491030) (lf 8412679162496524402732) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12691792317210438565960) (lf 7231916385199915925512) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1941725) (lf 7674701315354766327856) (lf 1941725) (lf 1941725))) (node (node (lf 10537361555) (lf 1026943869403299936) (lf 10537361555) (lf 10537361555)) (node (lf 1153027620231053472) (lf 8265042170506912530496) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 53332690051105) (lf 8781541968785162420236) (lf 53332690051105) (lf 53332690051105)) (node (lf 3309863) (lf 8191264204709729747014) (lf 3309863) (lf 3309863))) (node (node (lf 12953329823) (lf 119857237147676) (lf 12953329823) (lf 12953329823)) (node (lf 114912455598217) (lf 8412724213885960978504) (lf 114912455598217) (lf 114912455598217)) (node (lf 1108016365787955366) (lf 999900282413105174) (lf 1108016365787955366) (lf 1108016365787955366)) (lf 3440993)))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 8634058096983858167836) (lf 15235080355) (lf 15235080355)) (node (lf 1053962173196812426) (lf 128657222615126) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13355929156955920744490) (lf 1044949472826228758) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 774698310208405636) (lf 125353654517800) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449600047) (lf 7084369473998944649260) (lf 7449600047) (lf 7449600047)) (node (lf 51133264076869) (lf 9150612004428334268512) (lf 51133264076869) (lf 51133264076869)) (node (lf 9445818463007429755056) (lf 828759099599880230) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 117108525670547) (lf 15033171979) (lf 117108525670547) (lf 117108525670547)) (node (lf 2039993) (lf 7896071254737473241142) (lf 2039993) (lf 2039993)) (node (lf 999919527894007962) (lf 7453376393276635529224) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3383707) (lf 936853188446388286) (lf 3383707) (lf 3383707))) (node (node (lf 88521223397517) (lf 981870486713860124) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907571876035) (lf 8043744292016778559552) (lf 125907571876035) (lf 125907571876035)) (node (lf 9445746397716005126304) (lf 936849887495585812) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3440961) (lf 8781650092559614853200) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 4630618117) (lf 4630618117)) (node (lf 819750800901554310) (lf 1008900880973791272) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040730831) (lf 136355146301546) (lf 16040730831) (lf 16040730831)) (node (lf 7584194605) (lf 828759098794573850) (lf 7584194605) (lf 7584194605))) (node (node (lf 1433735) (lf 1080958476085461003) (lf 1433735) (lf 1433735)) (node (lf 62126769446959) (lf 8633941012189639344172) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232775720983) (lf 6493920521460625080328) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023543) (lf 936839987864404006) (lf 2023543) (lf 2023543))) (node (node (lf 10671546515) (lf 1008922873824018516) (lf 10671546515) (lf 10671546515)) (node (lf 11732417495893667069982) (lf 131953610063926) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332690034775) (lf 7231799293808627335180) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293455) (lf 15570763864) (lf 3293455) (lf 3293455))) (node (node (lf 4228128799) (lf 8855211860285916020764) (lf 4228128799) (lf 4228128799)) (node (lf 12027664488512367419398) (lf 9150639008433912496192) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1603345246266892386) (lf 7674539171474529533974) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3244363))) (node (node (node (lf 581639) (lf 85764591550475) (lf 581639) (lf 581639)) (node (lf 15772016811) (lf 1008916274136809512) (lf 15772016811) (lf 15772016811)) (node (lf 101553901350691461298454544) (lf 9150593983432754987092) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7449960495) (lf 8191291202118238208026) (lf 7449960495) (lf 7449960495))) (node (node (lf 5436219409) (lf 12886007872) (lf 5436219409) (lf 5436219409)) (node (lf 864788446912544912) (lf 128654404042796) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1108007568553853078) (lf 7305604282303086018568) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 206716307144792) (lf 936842186887659562) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 12416458889) (lf 1080981567373705302) (lf 12416458889) (lf 12416458889)) (node (lf 106115691389105) (lf 8855419040162426601526) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025162959) (lf 7010555458514021908492) (lf 123710025162959) (lf 123710025162959)) (node (lf 3391773) (lf 8191246189211708604484) (lf 3391773) (lf 3391773))) (node (node (lf 14966579351) (lf 8855301932278463594524) (lf 14966579351) (lf 14966579351)) (node (lf 48933166964745) (lf 9150539933640156676168) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040927399) (lf 7231916392896497319958) (lf 16040927399) (lf 16040927399)) (lf 3342681))) (node (node (node (lf 221195) (lf 1080949681536499740) (lf 221195) (lf 221195)) (node (lf 15906218155) (lf 981902372551442472) (lf 15906218155) (lf 15906218155)) (node (lf 6107603027) (lf 9150611998930776129622) (lf 6107603027) (lf 6107603027)) (node (lf 141303419363561) (lf 1044939577892519968) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10134659219) (lf 963880280480464968) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 8265123224305089069100) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765570287955625001034) (lf 1044931879700398088) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 210014640521278) (lf 882802289893998640) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 14698143899) (lf 1117015861950873696) (lf 14698143899) (lf 14698143899)) (node (lf 5033730115) (lf 9150485886046581620800) (lf 5033730115) (lf 5033730115)) (node (lf 53332555800609) (lf 8191291194421656813580) (lf 53332555800609) (lf 53332555800609)) (node (lf 3195179) (lf 8191291226307494019142) (lf 3195179) (lf 3195179))) (node (node (lf 12953329821) (lf 131951865233436) (lf 12953329821) (lf 12953329821)) (node (lf 936859236700815496) (lf 8634103157169387765832) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1108016365385072806) (lf 8781505945485701529622) (lf 1108016365385072806) (lf 1108016365385072806)) (lf 3391845))))) (node (node (node (node (node (lf 155653) (lf 3391851) (lf 155653) (lf 155653)) (node (lf 12953329809) (lf 8412670146501176623132) (lf 12953329809) (lf 12953329809)) (node (lf 1663051) (lf 9150666034429723279432) (lf 1663051) (lf 1663051)) (node (lf 16175145161) (lf 8781532967083465801750) (lf 16175145161) (lf 16175145161))) (node (node (lf 1400971) (lf 109960223064104) (lf 1400971) (lf 1400971)) (node (lf 1062946280693907596) (lf 1008926169741606952) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430150867) (lf 8634085152666482901082) (lf 14430150867) (lf 14430150867)) (node (lf 132507057856689) (lf 7674737335355692335136) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14161240211) (lf 1026930675263766600) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974287311014) (lf 8412724198492798189612) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 122610379350219) (lf 101164197281800) (lf 122610379350219) (lf 122610379350219)) (node (lf 17248952545) (lf 1044943977012838448) (lf 17248952545) (lf 17248952545))) (node (node (lf 18143888236557) (lf 1080989262411497483) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235326147) (lf 125357211287616) (lf 15235326147) (lf 15235326147)) (node (lf 12986944727638820388896) (lf 7305631310497920057364) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3506477) (lf 1071965570348023878) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1204363) (lf 3375481) (lf 1204363) (lf 1204363)) (node (lf 1417349) (lf 8855446047466539712540) (lf 1417349) (lf 1417349)) (node (lf 6376005711) (lf 128657491050586) (lf 6376005711) (lf 6376005711)) (node (lf 129207851638955) (lf 8781650060673777647638) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 647215) (lf 11543085067) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 8264961094718503436332) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726246480931749908) (lf 9150666049822886068324) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974899) (lf 909828290939273254) (lf 974899) (lf 974899))) (node (node (lf 1220741) (lf 15704342535) (lf 1220741) (lf 1220741)) (node (lf 12752076954) (lf 7822320307239519846454) (lf 12752076954) (lf 12752076954)) (node (lf 6510321749) (lf 909801897425715208) (lf 6510321749) (lf 6510321749)) (node (lf 3293449) (lf 936856486981271620) (lf 3293449) (lf 3293449))) (node (node (lf 88521223348365) (lf 1116978477548240924) (lf 88521223348365) (lf 88521223348365)) (node (lf 125908377182341) (lf 9150548936441364922432) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876195) (lf 882786896731209748) (lf 1876195) (lf 1876195)) (lf 3178821))) (node (node (node (lf 13221568645) (lf 3359103) (lf 13221568645) (lf 13221568645)) (node (lf 162730942472200) (lf 1026920777309929512) (lf 162730942472200) (lf 162730942472200)) (node (lf 16040714439) (lf 8634040113371674230868) (lf 16040714439) (lf 16040714439)) (node (lf 16175177957) (lf 101165405241370) (lf 16175177957) (lf 16175177957))) (node (node (lf 7600842271574581133446) (lf 954863185621057590) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35737416572945) (lf 8043681230626878980140) (lf 35737416572945) (lf 35737416572945)) (node (lf 122609976631495) (lf 8191020976244990836744) (lf 122609976631495) (lf 122609976631495)) (node (lf 974903) (lf 7305703380186586021930) (lf 974903) (lf 974903))) (node (node (lf 14429905047) (lf 1053958868151468043) (lf 14429905047) (lf 14429905047)) (node (lf 12819292335) (lf 8412670160794827784246) (lf 12819292335) (lf 12819292335)) (node (lf 6510338127) (lf 7305604284502109274124) (lf 6510338127) (lf 6510338127)) (node (lf 3162391) (lf 7674737351848366751806) (lf 3162391) (lf 3162391))) (node (node (lf 4228112407) (lf 8043600157037493141532) (lf 4228112407) (lf 4228112407)) (node (lf 14430052551) (lf 123158724870216) (lf 14430052551) (lf 14430052551)) (node (lf 15369789637) (lf 7305631311597431685142) (lf 15369789637) (lf 15369789637)) (lf 3260753))) (node (node (node (lf 1122313) (lf 10469212171) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 15301640232) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085524113) (lf 9150639019429028773972) (lf 123709085524113) (lf 123709085524113)) (node (lf 16175194319) (lf 7010555469509138186272) (lf 16175194319) (lf 16175194319))) (node (node (lf 10805715081) (lf 963875882433953856) (lf 10805715081) (lf 10805715081)) (node (lf 3691405347) (lf 8265096202707324796972) (lf 3691405347) (lf 3691405347)) (node (lf 53332287348809) (lf 720650713075810312) (lf 53332287348809) (lf 53332287348809)) (node (lf 140754200363192) (lf 891813893100847152) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 101165808402568) (lf 1026940568519524359) (lf 101165808402568) (lf 101165808402568)) (node (lf 106115288670369) (lf 9150611981338590085174) (lf 106115288670369) (lf 106115288670369)) (node (lf 8265145767599913156766) (lf 101164465717260) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3178785) (lf 8191291225207982391364) (lf 3178785) (lf 3178785))) (node (node (lf 53328528777233) (lf 8265042150715703230492) (lf 53328528777233) (lf 53328528777233)) (node (lf 114912455614661) (lf 8855401035659521736776) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040878247) (lf 1044931880639922198) (lf 16040878247) (lf 16040878247)) (lf 3490139)))) (node (node (node (node (lf 548875) (lf 3539307) (lf 548875) (lf 548875)) (node (lf 8265006124671624773776) (lf 8265105201110486532124) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 120410416439491) (lf 125358553464916) (lf 120410416439491) (lf 120410416439491)) (node (lf 136905372803273) (lf 8191246163922941165590) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9887580933094851559428) (lf 116557292929064) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4228259887) (lf 1117012562409111592) (lf 4228259887) (lf 4228259887)) (node (lf 14698602707) (lf 8855464095949909688410) (lf 14698602707) (lf 14698602707)) (node (lf 132506789224625) (lf 8781559994178788212768) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1243008891726479364) (lf 14228185172) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12953526455) (lf 8634103141776224976940) (lf 12953526455) (lf 12953526455)) (node (lf 122610245066907) (lf 7674701293364533772296) (lf 122610245066907) (lf 122610245066907)) (node (lf 3187075) (lf 1044949474571059248) (lf 3187075) (lf 3187075))) (node (node (lf 51129505521677) (lf 1117021359777448042) (lf 51129505521677) (lf 51129505521677)) (node (lf 14161633475) (lf 7896161332227578953792) (lf 14161633475) (lf 14161633475)) (node (lf 123710025113761) (lf 7305676346494193844244) (lf 123710025113761) (lf 123710025113761)) (node (lf 3359031) (lf 8191291228506517274698) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597587) (lf 3473785) (lf 1597587) (lf 1597587)) (node (lf 125355869618308) (lf 9150666010240467468316) (lf 125355869618308) (lf 125355869618308)) (node (lf 7449731147) (lf 128657893703776) (lf 7449731147) (lf 7449731147)) (node (lf 1062978719843958954) (lf 7674566195271317061658) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1302673) (lf 981879282806915079) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 7379562415175108132908) (lf 16040452263) (lf 16040452263)) (node (lf 120960574963908) (lf 855780694075883568) (lf 120960574963908) (lf 120960574963908)) (node (lf 2023651) (lf 127555698212902) (lf 2023651) (lf 2023651))) (node (node (lf 117108525670533) (lf 16107044875) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094009373) (lf 9150485880549023481910) (lf 4094009373) (lf 4094009373)) (node (lf 14832853205) (lf 999873890375893000) (lf 14832853205) (lf 14832853205)) (node (lf 3244301) (lf 108863999901766) (lf 3244301) (lf 3244301))) (node (node (lf 990879889489084564) (lf 94568469331996) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8412670170696942895236) (lf 8855419045659984740416) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925347) (lf 1044943975133790228) (lf 1925347) (lf 1925347)) (lf 3211591))) (node (node (node (lf 1220741) (lf 3473791) (lf 1220741) (lf 1220741)) (node (lf 10994736874783047434250) (lf 963875879145439272) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 53331750412361) (lf 8412697198885266473044) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 7674728324857902694426) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 1008906381149601846) (lf 3288473613) (lf 3288473613)) (node (lf 91882494649641645491159056) (lf 8855337969871575646252) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 122609976533143) (lf 7231799291609604079624) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023639) (lf 7305793452179133595690) (lf 2023639) (lf 2023639))) (node (node (lf 10134659209) (lf 1117009265149542484) (lf 10134659209) (lf 10134659209)) (node (lf 35738356260897) (lf 8265105215404137693238) (lf 35738356260897) (lf 35738356260897)) (node (lf 6376087583) (lf 7305631306099873546252) (lf 6376087583) (lf 6376087583)) (node (lf 3293463) (lf 8191291221909447508030) (lf 3293463) (lf 3293463))) (node (node (lf 10805829783) (lf 105563585773596) (lf 10805829783) (lf 10805829783)) (node (lf 7896134315035445444742) (lf 136352864600136) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906676933) (lf 1044923084546768918) (lf 15906676933) (lf 15906676933)) (lf 3424597))) (node (node (node (lf 9740205152083120300038) (lf 963856091224653852) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11068532859376786292748) (lf 963886874261880872) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1008921229322158224) (lf 9150566962934502342742) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1080995317913600174) (lf 891813892027105312) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 14027071633) (lf 1008911876090232843) (lf 14027071633) (lf 14027071633)) (node (lf 1499191) (lf 9150539918246993887276) (lf 1499191) (lf 1499191)) (node (lf 66526963769429) (lf 7305676339897124077576) (lf 66526963769429) (lf 66526963769429)) (node (lf 1711431637323710524) (lf 999900284157935664) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 85232590831888008332066826) (lf 1117012562409111559) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 869299194036617376) (lf 7822320312737077985344) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1004422578034032798) (lf 882782498684698636) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3326241) (lf 127556502880324) (lf 3326241) (lf 3326241))) (node (node (lf 10625756967207516225552) (lf 9150485866255372320796) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 114912455614601) (lf 8634058121173113978952) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040648871) (lf 891813891356016662) (lf 16040648871) (lf 16040648871)) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 1106053) (lf 1106053)) (node (lf 1400995) (lf 9150548916650155622428) (lf 1400995) (lf 1400995)) (node (lf 981897982089117834) (lf 119861129461846) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 61030076604459) (lf 1044946174291296278) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95118293049477) (lf 123154362794024) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468971) (lf 1080989262411497512) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 9150666044325327929434) (lf 14698569875) (lf 14698569875)) (node (lf 8892402629997261095088) (lf 999887084515426336) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1220755) (lf 14630469643) (lf 1220755) (lf 1220755)) (node (lf 16711622839) (lf 9150666019036560490540) (lf 16711622839) (lf 16711622839)) (node (lf 999920078253867162) (lf 882780299661443080) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3449251) (lf 1071953475720118320) (lf 3449251) (lf 3449251))) (node (node (lf 85837127663780156267462668) (lf 864776894657396764) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 55531042054213) (lf 8634031095177303195712) (lf 55531042054213) (lf 55531042054213)) (node (lf 1153045214564942032) (lf 792714904183635988) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3309887) (lf 999913472794493008) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 1409359877) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 954857684640038952) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14027448523) (lf 131956697071716) (lf 14027448523) (lf 14027448523)) (node (lf 7315742821) (lf 7305676349792728727578) (lf 7315742821) (lf 7315742821))) (node (node (lf 1433739) (lf 1026915279751708683) (lf 1433739) (lf 1433739)) (node (lf 35737416622125) (lf 8043645201829859950636) (lf 35737416622125) (lf 35737416622125)) (node (lf 120960574849172) (lf 630578720528236552) (lf 120960574849172) (lf 120960574849172)) (node (lf 991349) (lf 891803991590617126) (lf 991349) (lf 991349))) (node (node (lf 10256777031044682629126) (lf 963886877550231636) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362592311) (lf 123157516910646) (lf 4362592311) (lf 4362592311)) (node (lf 14832803997) (lf 5903633720499123699724) (lf 14832803997) (lf 14832803997)) (node (lf 3211535) (lf 114361558040656) (lf 3211535) (lf 3211535))) (node (node (lf 1302559) (lf 8264916049926136627228) (lf 1302559) (lf 1302559)) (node (lf 98530627489893313900199942) (lf 9150593972437638709312) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772442787) (lf 999880487445659668) (lf 15772442787) (lf 15772442787)) (lf 3342663))) (node (node (node (lf 73735) (lf 109960223064075) (lf 73735) (lf 73735)) (node (lf 129204227498147) (lf 13422362664) (lf 129204227498147) (lf 129204227498147)) (node (lf 12396644407632502259728) (lf 8412724220483030745172) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7584211023) (lf 8781541976481743814682) (lf 7584211023) (lf 7584211023))) (node (node (lf 5435957257) (lf 900825487650652224) (lf 5435957257) (lf 5435957257)) (node (lf 132504104607917) (lf 119858310889516) (lf 132504104607917) (lf 132504104607917)) (node (lf 999917328870719638) (lf 675614716802023432) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1693419988264583256) (lf 8781541985277836836906) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10805747849) (lf 1008923973604081750) (lf 10805747849) (lf 10805747849)) (node (lf 11806208975238779502624) (lf 8265123229802647207990) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 123710025195735) (lf 7305676342096147333132) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244315) (lf 1071961172301512766) (lf 3244315) (lf 3244315))) (node (node (lf 12819095707) (lf 8265006121918684200988) (lf 12819095707) (lf 12819095707)) (node (lf 40136939708425) (lf 8412670170690432434248) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638225063) (lf 1044928582104989718) (lf 15638225063) (lf 15638225063)) (lf 3490135))) (node (node (node (lf 900799099506311300) (lf 1026906483658555403) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879686315) (lf 1053958868151468072) (lf 11879686315) (lf 11879686315)) (node (lf 1080987069898621072) (lf 9150593984532266614870) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1657386792662171696) (lf 7674701306558673305632) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1543675923) (lf 13422878792) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578646) (lf 8634040091381441675308) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12691900407449987498056) (lf 7305703361494888349704) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 17181802716) (lf 855780692129726512) (lf 17181802716) (lf 17181802716))) (node (node (lf 120407060603027) (lf 1026943867054456843) (lf 120407060603027) (lf 120407060603027)) (node (lf 1153027619828400288) (lf 8412616123096857378880) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 53332690018385) (lf 8191264172823892541452) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457321) (lf 1044946177512521798) (lf 3457321) (lf 3457321))) (node (node (lf 15100813471) (lf 123155772080156) (lf 15100813471) (lf 15100813471)) (node (lf 128106595131529) (lf 8634085142770878251080) (lf 128106595131529) (lf 128106595131529)) (node (lf 1071984269831225510) (lf 127555698081814) (lf 1071984269831225510) (lf 1071984269831225510)) (lf 3490145)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 8855419025868775440412) (lf 15235113123) (lf 15235113123)) (node (lf 8634058124478159274122) (lf 131955757547606) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407546245323) (lf 8781587010278994346006) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 774704907278172292) (lf 136348502523944) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11879702699) (lf 7379517379178834346028) (lf 11879702699) (lf 11879702699)) (node (lf 48933972254741) (lf 8855491120846208843872) (lf 48933972254741) (lf 48933972254741)) (node (lf 958563) (lf 792724799788285990) (lf 958563) (lf 958563))) (node (node (lf 14295408787) (lf 15033524320) (lf 14295408787) (lf 14295408787)) (node (lf 16711688377) (lf 8043645207327418089526) (lf 16711688377) (lf 16711688377)) (node (lf 1810525) (lf 7674737322161552801800) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 104465953390654) (lf 3178761) (lf 3178761))) (node (node (lf 121506840682651) (lf 1008892084880736284) (lf 121506840682651) (lf 121506840682651)) (node (lf 125908377182403) (lf 8265105220901695832128) (lf 125908377182403) (lf 125908377182403)) (node (lf 1153045214564843680) (lf 101165002588180) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3473729) (lf 1071984268622544976) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630683653) (lf 3441021) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663433) (lf 1026915279751708712) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893198023) (lf 136355548954736) (lf 13893198023) (lf 13893198023)) (node (lf 7315693613) (lf 7305703371390492999706) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695879) (lf 864791188308672523) (lf 1695879) (lf 1695879)) (node (lf 35737416605737) (lf 8855301941074556616748) (lf 35737416605737) (lf 35737416605737)) (node (lf 48934106488855) (lf 7231790284410349322248) (lf 48934106488855) (lf 48934106488855)) (node (lf 991351) (lf 999890383050309670) (lf 991351) (lf 991351))) (node (node (lf 12282159251) (lf 1008922874092453972) (lf 12282159251) (lf 12282159251)) (node (lf 12953575607) (lf 136351656640566) (lf 12953575607) (lf 12953575607)) (node (lf 6510338139) (lf 7305586270103599759372) (lf 6510338139) (lf 6510338139)) (node (lf 3326223) (lf 130854232637528) (lf 3326223) (lf 3326223))) (node (node (lf 6375612447) (lf 9150359765465805717532) (lf 6375612447) (lf 6375612447)) (node (lf 12027664488512300269574) (lf 9150666030031676768320) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1603345245797105732) (lf 8781343815899115896854) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3342667))) (node (node (node (lf 1122439) (lf 774704907143184412) (lf 1122439) (lf 1122439)) (node (lf 15771984035) (lf 1117002666804314152) (lf 15771984035) (lf 15771984035)) (node (lf 123709085573321) (lf 8634103163766457532500) (lf 123709085573321) (lf 123709085573321)) (node (lf 13503521126143666798638) (lf 8781587012478017601562) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 9731940489) (lf 12885426187) (lf 9731940489) (lf 9731940489)) (node (lf 1080969475564880044) (lf 131952938975276) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9076798001593970114710) (lf 7674539163777948139528) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140754200477928) (lf 1044949474168406058) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 828750302433935496) (lf 1117010364392734806) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 106115691389089) (lf 9150566945342316298294) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025162911) (lf 7305703363693911605260) (lf 123710025162911) (lf 123710025162911)) (node (lf 3440925) (lf 1044943978355015748) (lf 3440925) (lf 3440925))) (node (node (lf 14966841503) (lf 9150449837458353291292) (lf 14966841503) (lf 14966841503)) (node (lf 48933703852101) (lf 8043744296414825070664) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577798343) (lf 7305703369191469744150) (lf 16577798343) (lf 16577798343)) (lf 3359067))) (node (node (node (lf 352267) (lf 1080949679992307723) (lf 352267) (lf 352267)) (node (lf 130303739125901) (lf 1008923970718318632) (lf 130303739125901) (lf 130303739125901)) (node (lf 5704933443) (lf 8855491115348650704982) (lf 5704933443) (lf 5704933443)) (node (lf 132507192074449) (lf 7305793446681575456800) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10403094675) (lf 963880280748900424) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 8412697176895033917484) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765570287955625000986) (lf 855785093397463048) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 210014103650366) (lf 7453376415266868084784) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 14698111123) (lf 1117015860944044043) (lf 14698111123) (lf 14698111123)) (node (lf 5033746499) (lf 116561118134336) (lf 5033746499) (lf 5033746499)) (node (lf 53332287299617) (lf 999876089399148556) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309867) (lf 1044949476047454278) (lf 3309867) (lf 3309867))) (node (node (lf 15100813469) (lf 136349911810076) (lf 15100813469) (lf 15100813469)) (node (lf 8560226109437932765320) (lf 8855464086054305038408) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175145189) (lf 7305793441184017317910) (lf 16175145189) (lf 16175145189)) (lf 3424613))))) (node (node (node (node (node (lf 286725) (lf 3441003) (lf 286725) (lf 286725)) (node (lf 15100813457) (lf 8634031075386093895708) (lf 15100813457) (lf 15100813457)) (node (lf 12175256455500754599946) (lf 117661971955796) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16712016073) (lf 7453376400973216923670) (lf 16712016073) (lf 16712016073))) (node (node (lf 1663115) (lf 327687) (lf 1663115) (lf 1663115)) (node (lf 1433647) (lf 1026940568519524392) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 8855446081551400173658) (lf 14698586323) (lf 14698586323)) (node (lf 132507057660081) (lf 8191246169420499304480) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 945840594210685075) (lf 1053952273028038728) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1107989974287310998) (lf 8634085127377715462188) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 122610379350171) (lf 999900281473581064) (lf 122610379350171) (lf 122610379350171)) (node (lf 17248952513) (lf 8781541988576371720240) (lf 17248952513) (lf 17248952513))) (node (node (lf 15944730714125) (lf 1080989264223535204) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 128655746220096) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212113) (lf 7674566191972782178324) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522861) (lf 1044957172628963398) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335435) (lf 3408249) (lf 1335435) (lf 1335435)) (node (lf 1876141) (lf 9150593952646429409308) (lf 1876141) (lf 1876141)) (node (lf 7449747535) (lf 131956025983066) (lf 7449747535) (lf 7449747535)) (node (lf 1071986469458690250) (lf 1071984264730230806) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 81605370723245044590002182) (lf 11543863340) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 8412535047308448284716) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726248130400518164) (lf 9150666053121420951658) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 811091) (lf 936849888703545382) (lf 811091) (lf 811091))) (node (node (lf 14295408773) (lf 15704342539) (lf 14295408773) (lf 14295408773)) (node (lf 1392794) (lf 7896107283534492270646) (lf 1392794) (lf 1392794)) (node (lf 6510321693) (lf 936823495189987336) (lf 6510321693) (lf 6510321693)) (node (lf 3326217) (lf 107764488273988) (lf 3326217) (lf 3326217))) (node (node (lf 121506840682645) (lf 6715389547731715719196) (lf 121506840682645) (lf 121506840682645)) (node (lf 1026937276696404162) (lf 8265123235300205346880) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15772459235) (lf 7674737328758622568468) (lf 15772459235) (lf 15772459235)) (lf 3195205))) (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 1116992771199516712) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 8855401042256591503444) (lf 16040845519) (lf 16040845519)) (node (lf 16175177901) (lf 999900282681540634) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187857) (lf 963870384875814966) (lf 1187857) (lf 1187857)) (node (lf 62126769446953) (lf 8265042159511796252716) (lf 62126769446953) (lf 62126769446953)) (node (lf 122609976631447) (lf 1044916486537379848) (lf 122609976631447) (lf 122609976631447)) (node (lf 2040055) (lf 792726998811541546) (lf 2040055) (lf 2040055))) (node (node (lf 118209782145171) (lf 1080980467862077524) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819292319) (lf 8634031089679745056822) (lf 12819292319) (lf 12819292319)) (node (lf 6510338079) (lf 7453178237092054122508) (lf 6510338079) (lf 6510338079)) (node (lf 3211543) (lf 891817185730150462) (lf 3211543) (lf 3211543))) (node (node (lf 6375596055) (lf 8412535038512355262492) (lf 6375596055) (lf 6375596055)) (node (lf 118211393151171) (lf 125357748158536) (lf 118211393151171) (lf 118211393151171)) (node (lf 130307766132933) (lf 7674566193072293806102) (lf 130307766132933) (lf 130307766132933)) (lf 3342673))) (node (node (node (lf 9740061023700435124228) (lf 10470121500) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 33538124898317) (lf 15704342568) (lf 33538124898317) (lf 33538124898317)) (node (lf 132505178546321) (lf 9150666041026793046100) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175194287) (lf 7305703374689027883040) (lf 16175194287) (lf 16175194287))) (node (node (lf 11879456905) (lf 963875879145439243) (lf 11879456905) (lf 11879456905)) (node (lf 3691405331) (lf 8412670155297269645356) (lf 3691405331) (lf 3691405331)) (node (lf 66526963769431) (lf 828753600028393480) (lf 66526963769431) (lf 66526963769431)) (node (lf 893021) (lf 909828291610361904) (lf 893021) (lf 893021))) (node (node (lf 101165808386184) (lf 1026940568519524363) (lf 101165808386184) (lf 101165808386184)) (node (lf 141300197695665) (lf 9150639002936354357302) (lf 141300197695665) (lf 141300197695665)) (node (lf 1008928926708973726) (lf 999900281742016524) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3211553) (lf 1044949475913236548) (lf 3211553) (lf 3211553))) (node (node (lf 53330676293661) (lf 8412616103305648078876) (lf 53330676293661) (lf 53330676293661)) (node (lf 128106595147973) (lf 9150548940839411433544) (lf 128106595147973) (lf 128106595147973)) (node (lf 15235342503) (lf 8781442895090918227990) (lf 15235342503) (lf 15235342503)) (lf 3539291)))) (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 8412679153700431380508) (lf 1335331) (lf 1335331)) (node (lf 129206509461699) (lf 128657088397396) (lf 129206509461699) (lf 129206509461699)) (node (lf 1117024664621449416) (lf 1044943975268007958) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 9887652990688889487364) (lf 116553870016523) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449485359) (lf 1026943867054456872) (lf 7449485359) (lf 7449485359)) (node (lf 14430134467) (lf 9150612001129799385178) (lf 14430134467) (lf 14430134467)) (node (lf 141303419117745) (lf 936836689329520672) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10182981046450943836164) (lf 14227767307) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1515703) (lf 8855464070661142249516) (lf 1515703) (lf 1515703)) (node (lf 122610245001371) (lf 855758701897170952) (lf 122610245001371) (lf 122610245001371)) (node (lf 3285391) (lf 8781587024572645507120) (lf 3285391) (lf 3285391))) (node (node (lf 85835946946058649289785356) (lf 1117024658043895920) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 15235375299) (lf 8043735284817523802176) (lf 15235375299) (lf 15235375299)) (node (lf 141302345490593) (lf 1044928581970771988) (lf 141302345490593) (lf 141302345490593)) (node (lf 3408183) (lf 8781587038866296668234) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597603) (lf 3506553) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 819749693805658152) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 131956428636256) (lf 6375989319) (lf 6375989319)) (node (lf 1071985919098699946) (lf 8191075029336124031002) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1433745) (lf 981879285827190828) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 105564659515436) (lf 16040583343) (lf 16040583343)) (node (lf 120960574963860) (lf 7231754255613330292744) (lf 120960574963860) (lf 120960574963860)) (node (lf 2023635) (lf 1071957877524906022) (lf 2023635) (lf 2023635))) (node (node (lf 14295474325) (lf 16644104312) (lf 14295474325) (lf 14295474325)) (node (lf 1564735) (lf 116560447045686) (lf 1564735) (lf 1564735)) (node (lf 14832853149) (lf 127552476348424) (lf 14832853149) (lf 14832853149)) (node (lf 3260685) (lf 127556637884486) (lf 3260685) (lf 3260685))) (node (node (lf 990879889489084556) (lf 7822194192156302082076) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1026937276495052932) (lf 9150566950839874437184) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1859779) (lf 8781541973183208931348) (lf 1859779) (lf 1859779)) (lf 3227975))) (node (node (node (lf 13221666949) (lf 3506559) (lf 13221666949) (lf 13221666949)) (node (lf 11745468587) (lf 981890277923356712) (lf 11745468587) (lf 11745468587)) (node (lf 62127843434569) (lf 8634058127770183745620) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211051) (lf 8781532969282489057306) (lf 7584211051) (lf 7584211051))) (node (node (lf 5435957261) (lf 1008906378532012043) (lf 5435957261) (lf 5435957261)) (node (lf 132503030849709) (lf 9150485875051465343020) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804653068439) (lf 7305586267904576503816) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023607) (lf 7674737340853250474026) (lf 2023607) (lf 2023607))) (node (node (lf 12416376981) (lf 981902375571374166) (lf 12416376981) (lf 12416376981)) (node (lf 35738356162593) (lf 8412679167994082541622) (lf 35738356162593) (lf 35738356162593)) (node (lf 6376054863) (lf 8191075021639542636556) (lf 6376054863) (lf 6376054863)) (node (lf 3326231) (lf 1044949475510583358) (lf 3326231) (lf 3326231))) (node (node (lf 12819112095) (lf 7822284264148849655836) (lf 12819112095) (lf 12819112095)) (node (lf 1646665) (lf 7896161336625625464904) (lf 1646665) (lf 1646665)) (node (lf 1062977070778040516) (lf 8781370837496880168982) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3473749))) (node (node (node (lf 9731907717) (lf 963856087935844363) (lf 9731907717) (lf 9731907717)) (node (lf 90673421238059478307651596) (lf 981901273039798312) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1080978823360086160) (lf 8412724221582542372950) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1974385) (lf 101165807894560) (lf 1974385) (lf 1974385))) (node (node (lf 14027202705) (lf 1026926274868150283) (lf 14027202705) (lf 14027202705)) (node (lf 34638307680279) (lf 8043744281021662281772) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526426865737) (lf 765686709349597192) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105581) (lf 127555698294832) (lf 2105581) (lf 2105581))) (node (node (lf 87421711769747) (lf 1117012563415990362) (lf 87421711769747) (lf 87421711769747)) (node (lf 1153027620231119024) (lf 7896107289032050409536) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1843297) (lf 7674737324360576057356) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 1071964470836396100) (lf 3162407) (lf 3162407))) (node (node (lf 106113677910173) (lf 116558702215196) (lf 106113677910173) (lf 106113677910173)) (node (lf 128106595147913) (lf 8855419050058031251528) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577519783) (lf 909828289865531414) (lf 16577519783) (lf 16577519783)) (lf 3342687)))) (node (node (node (node (lf 1138821) (lf 3408241) (lf 1138821) (lf 1138821)) (node (lf 1859747) (lf 8265123215508996046876) (lf 1859747) (lf 1859747)) (node (lf 1053955576127045770) (lf 123159664394326) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13355938164705535475754) (lf 936831191771381782) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 6346382602072256233604) (lf 123151745089547) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 1117021358502264872) (lf 4228243495) (lf 4228243495)) (node (lf 8043744303020015894674) (lf 8634103170363527299168) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9445818464107209818288) (lf 127554086961184) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14295408787) (lf 14630871130) (lf 14295408787) (lf 14295408787)) (node (lf 1581241) (lf 7379562420672666271798) (lf 1581241) (lf 1581241)) (node (lf 999920078253801626) (lf 8191237149027105013768) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3482023) (lf 882809992917844030) (lf 3482023) (lf 3482023))) (node (node (lf 85837127663781805736230924) (lf 10469310492) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11953940559313576148996) (lf 8855392024062220468288) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1013431976714698912) (lf 1044931880505704468) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3350935) (lf 127557308186704) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3375485) (lf 4630585349) (lf 4630585349)) (node (lf 12282290339) (lf 963864884028997672) (lf 12282290339) (lf 12282290339)) (node (lf 14027448519) (lf 136354743648356) (lf 14027448519) (lf 14027448519)) (node (lf 7315742765) (lf 7674611231267590848538) (lf 7315742765) (lf 7315742765))) (node (node (lf 1695883) (lf 1053936877918584843) (lf 1695883) (lf 1695883)) (node (lf 35737416622121) (lf 8265006130714777223212) (lf 35737416622121) (lf 35737416622121)) (node (lf 1761367) (lf 5534689829625983565832) (lf 1761367) (lf 1761367)) (node (lf 958565) (lf 8191246172719034187814) (lf 958565) (lf 958565))) (node (node (lf 10256777044239291965446) (lf 963886877818667092) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4228309039) (lf 125356540198966) (lf 4228309039) (lf 4228309039)) (node (lf 1008927827197329564) (lf 6493929530858903093260) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3244303) (lf 127557308973136) (lf 3244303) (lf 3244303))) (node (node (lf 2214846491) (lf 8412490002516081475612) (lf 2214846491) (lf 2214846491)) (node (lf 12027628456416746422278) (lf 8855464081656258527296) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1876069) (lf 127553281654804) (lf 1876069) (lf 1876069)) (lf 3162443))) (node (node (node (lf 188423) (lf 117656804573195) (lf 188423) (lf 188423)) (node (lf 15772000427) (lf 954873077803057192) (lf 15772000427) (lf 15772000427)) (node (lf 12396716465226540187664) (lf 8634085149367948017748) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7584210991) (lf 7674755346455666966554) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288604689) (lf 900825487919087680) (lf 3288604689) (lf 3288604689)) (node (lf 132503030833297) (lf 123156845821996) (lf 132503030833297) (lf 132503030833297)) (node (lf 1108007568553951382) (lf 8191029983444245594120) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 206716307161204) (lf 7674755355251759988778) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12416458901) (lf 1026938369496236043) (lf 12416458901) (lf 12416458901)) (node (lf 1441187619047604256) (lf 8412697182392592056374) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025195727) (lf 1044928581433901068) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277083) (lf 7674737355146901635140) (lf 3277083) (lf 3277083))) (node (node (lf 14966579355) (lf 8412580074508629049372) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852103) (lf 8634031099575349706824) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577847529) (lf 8781415873493153955862) (lf 16577847529) (lf 16577847529)) (lf 3178841))) (node (node (node (lf 1138699) (lf 1026906486276390940) (lf 1138699) (lf 1138699)) (node (lf 97318390292621) (lf 1080980466318344232) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 8634103164865969160278) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510795824) (lf 855771896036704288) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1812111379) (lf 954873081225707592) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503480342) (lf 8855401020266358947884) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1794139) (lf 7674638242969750470664) (lf 1794139) (lf 1794139)) (node (lf 210014640652382) (lf 7305793455477668479024) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14698127515) (lf 1026943869671735392) (lf 14698127515) (lf 14698127515)) (node (lf 1597507) (lf 8633977051981774651456) (lf 1597507) (lf 1597507)) (node (lf 53332690018337) (lf 1044946173620207628) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522857) (lf 8781560015069509140550) (lf 3522857) (lf 3522857))) (node (node (lf 123708011454623) (lf 125354795368476) (lf 123708011454623) (lf 123708011454623)) (node (lf 128107132035209) (lf 8855446071655795523656) (lf 128107132035209) (lf 128107132035209)) (node (lf 1108013066850189478) (lf 7305766419586253045782) (lf 1108013066850189478) (lf 1108013066850189478)) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3359091) (lf 1204359) (lf 1204359)) (node (lf 1417379) (lf 9150566931048665137180) (lf 1417379) (lf 1417379)) (node (lf 1695823) (lf 136353804124246) (lf 1695823) (lf 1695823)) (node (lf 131407546245291) (lf 999881586957287446) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 253969) (lf 819749693805658123) (lf 253969) (lf 253969)) (node (lf 11879702695) (lf 100067101294636) (lf 11879702695) (lf 11879702695)) (node (lf 102762974726248130400632900) (lf 9150639026026098540640) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958547) (lf 855785095410728998) (lf 958547) (lf 958547))) (node (node (lf 10537312389) (lf 15301927012) (lf 10537312389) (lf 10537312389)) (node (lf 12819194011) (lf 8412580088802280210486) (lf 12819194011) (lf 12819194011)) (node (lf 6510321755) (lf 891787498916200456) (lf 6510321755) (lf 6510321755)) (node (lf 3211529) (lf 127556101013566) (lf 3211529) (lf 3211529))) (node (node (lf 86322065875085) (lf 1026906483658653724) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377215173) (lf 8412679173491640680512) (lf 125908377215173) (lf 125908377215173)) (node (lf 1153045214430625952) (lf 1044939577087213588) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3506497) (lf 127558247759960) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9463472261) (lf 3473789) (lf 9463472261) (lf 9463472261)) (node (lf 162730942472230) (lf 1116987273641295912) (lf 162730942472230) (lf 162730942472230)) (node (lf 14966972619) (lf 8043744303011894837332) (lf 14966972619) (lf 14966972619)) (node (lf 16175177963) (lf 7674638252865355120666) (lf 16175177963) (lf 16175177963))) (node (node (lf 1433759) (lf 900819990092513334) (lf 1433759) (lf 1433759)) (node (lf 62125695672361) (lf 9150449846254446313516) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232641372183) (lf 7305577260705321746440) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147479) (lf 127554489614374) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642899) (lf 1026937272333533268) (lf 14429642899) (lf 14429642899)) (node (lf 12953575599) (lf 7896161326730020814902) (lf 12953575599) (lf 12953575599)) (node (lf 53332690001999) (lf 7674521151578461880332) (lf 53332690001999) (lf 53332690001999)) (node (lf 3178773) (lf 1071978769453793374) (lf 3178773) (lf 3178773))) (node (node (lf 2080595991) (lf 7084369465202851627036) (lf 2080595991) (lf 2080595991)) (node (lf 118210990497987) (lf 116561655005256) (lf 118210990497987) (lf 118210990497987)) (node (lf 1603345246266892356) (lf 6493974572352735019030) (lf 1603345246266892356) (lf 1603345246266892356)) (lf 3178833))) (node (node (node (lf 1237127) (lf 819740903148535836) (lf 1237127) (lf 1237127)) (node (lf 8633859947400709554314) (lf 14227767336) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 132505178595529) (lf 8855464092651374805076) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194347) (lf 999883785980543002) (lf 16175194347) (lf 16175194347))) (node (node (lf 10805715085) (lf 12886040640) (lf 10805715085) (lf 10805715085)) (node (lf 1080961229026328720) (lf 136350985551916) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53332287348821) (lf 693629115311538184) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153058410315186360) (lf 127554758049834) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 87970997764232) (lf 1117010364661170262) (lf 87970997764232) (lf 87970997764232)) (node (lf 106115691323553) (lf 8412724203990356328502) (lf 106115691323553) (lf 106115691323553)) (node (lf 122610245099727) (lf 792710506137124876) (lf 122610245099727) (lf 122610245099727)) (node (lf 3473693) (lf 8781541999571487998020) (lf 3473693) (lf 3473693))) (node (node (lf 1318945) (lf 109961632350236) (lf 1318945) (lf 1318945)) (node (lf 44535120437257) (lf 8265105225299742343240) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798311) (lf 7674638250666331865110) (lf 16577798311) (lf 16577798311)) (lf 3391835))) (node (node (node (lf 614411) (lf 1116978478555529244) (lf 614411) (lf 614411)) (node (lf 11879686285) (lf 1026938369496236072) (lf 11879686285) (lf 11879686285)) (node (lf 5704933395) (lf 9150639020528540401750) (lf 5704933395) (lf 5704933395)) (node (lf 132507192074417) (lf 7674728328156437577760) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14161191059) (lf 1008916274136809479) (lf 14161191059) (lf 14161191059)) (node (lf 135802505322663) (lf 8634058105779951190060) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765570287955624935450) (lf 882806691161735176) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 17249018097) (lf 7674737344151785357360) (lf 17249018097) (lf 17249018097))) (node (node (lf 8043492070650799079562) (lf 1117015862219309152) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13356277955) (lf 117660629778496) (lf 13356277955) (lf 13356277955)) (node (lf 12986944728738600517712) (lf 127552744783884) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391789) (lf 8781587036667273412678) (lf 3391789) (lf 3391789))) (node (node (lf 106113677893777) (lf 7896161312436369653788) (lf 106113677893777) (lf 106113677893777)) (node (lf 1044945627757707400) (lf 9150611991234194735176) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16712016101) (lf 7674728322658879438870) (lf 16712016101) (lf 16712016101)) (lf 3457381))))))
set_option maxRecDepth 524288 in
private def p33899 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10c03a50fd888617ea39cc60500e9029e39c80a6a1f703bc21b80c4a1f303bc21c80c4a1ef12fc60a47b38f66023a87ac67108ad43ce0e290e0a1b31eac38e471380aa01fc38990d8a17742ec0f64fbd8d6a3ef2878c7ad0f7320d43dc50ef810a0a7406250ed85ae0312875c05521d51e2e053878b026943ae034800907691076043841ca1d3018414f80c4a1cf0f7c22a50e5a12a07b2849c1c100f6424a871c8490ded43861788230a12703e41789092a1bf02c417050dd8066023a86cc42100aa0df486c50db80aa43661ec83b6a1af1efc22b473d8e7a029a86ac0550269420e2bc90cea0c71c843e147338e66029a410d06304651aae41d88210d5541ae34682e08f131c843c4477381a208f414582308e9b0c3c18347258af2116a118c0550e4a1fb43b98231001e001c835472580aa1c943a690828f27203c3c950d38d1a0b7a3aac7490ea91df63f6877c8f53208c3d450d18cfe3f923dac7970f691ece3d980a68e6b1cd40534fe3814e3f8c22a50cf814e116c7f1cfe30e65433615186908e831d0408650cba16a0d62864c39b1f99431e84a81e8a0ef084c83b50c58e421cb229dc51f090214ec27e505b80c2416a124c07d0491430e11f90c18eea20b2854c6b5215142fe19482bd06b142f618782eaa1771d243b450b98f8e1e5c398508d8102038413f908ca16f08242cf50b590521e6a388c7110f8d42ce14f823aa1631b5c857c6ed104e20ec41c4775903a1dd2856c14f02960dc2855c31705d51c6638c87d0a0b70a7c82d447588ea1602854c6bd0dad429e42487df90761f7a852c3eb08dd428e1638350905320ac414473b8e76029a850c10905d51f2e41d87caa13f0484175509d862e0dc284dc20306e5426636185410df5417e06f905e908b211c422904c8e831d0441a871ea12f10ec062477990661de284ac7690e43208c3904fcb80b208f47e5509380ae029c3c581388833021c20c4fcb806a019a395c8350e55207e35586ed1f96207a848c6fb0dda3f2c422471b8ff21c6c42286faa11f3ee43fc508d8092025a3bdc8350ef5422e1018374a11306dc0c29079814e02343d9c73310661ca23b7c03f008206c2389c7b50e23029c389873c8e1b1dbc3b9870d0e221c743d990788e6f1cdc0535079a0f201aa843c0a7076e1cdc3d7c8230f5d421607c870ea107019c0028132a103010c7f642cb8596029a83fc08720fb10d4062507b8f16029a387c70f014d1d2641187488f171d2441187368e1f1c3c39c42cb8e760b2c388878aa0f300241db505f8102069482f474590661d1283bc2ab00c20be411d4757901e1d5a3a5c3e507551c3e387874b026541d60df8132a0e720cc3b74753906a1d4a3d5c8330f5541c63b281eaa0df035c0f49061814e41843b2506d815a0b6a835c13300ce41a63a288330e39419e41a8740a0cb2124402c83b1009418e3b980a70e221cea830c8330e65417e0238096a0bb0184155905b842608ea82cc84d103719d438bc71710353eee35e86f91f761b527ebc0451fad415e221856c9f7b1af47de505589e21144810421b84361aca829c6070db91c6638c882ea0a30514184504f8242057a826c6bd0df51c5641487150f360d427dac6cb1f6940a637f9028a0971bac1a950499ffe00c2823c5810d7211e43f987cd094141161638b0ea0870854024822ca0831b1437d503f824240ea3c6c8470f1940f6084903b86360baa81cc1f9024606b281bc485206b14d4819c123095d40c618b902f82520baa816c6c90e060c6437047cd90561f323eec8470fb940ae3ee8847104940a630186dca04f03ac16d460d8c1a1b723e9c8470fa5409616c82d10189408e152825e902b21144238814a0431b542bf8475905220ac3f9446b88d602c423a501f8d72138423c849ea03b0854193501b86460c9c80cc085042a0a9c12f44db870e136a80bc087087a0e1c20e50158e021b92809c7010e0a183a808c0ad016215a2807c3d71a45403603186cd0799000600480050002108c1eb84bd076a04d4805c7b12013203c3a550078ba617743595005816e02f401850038d6e16fc800c6ed0ffa20ac41e4fff842e1aca7fec063087a0f327fdc6c70db93fe6348869b05463fde22380c49feb1c0c3724ff38d8e1b8a7f8c42108b10e161c183850d653fbe05580b904193fb602e83f700e93fae21c84729fd302fc1064fe780ba039c03a4fe581d60d941704fe390661efa7f0c115043e00c226dc087087a105226ac4db0d5e13527efc5930b221bd27eec58b1fb7161c37a4fd9815a15a27eac6cd09ad159e04383811fa9158e2b380c10ac53f4e21b8fd29faf017407483f300e93f5621a84149fa70fb42394fd1891e12447e64fcf8dda0d4441c883b0f313f36115822300613f2e42388369f931ad436b85bb1f8f209c3fdc83b0ff53f1613586ed0f06207441f4fc38d5e074c0ea83069f83152c281842d0ded3efe28f84fc88bb117423280c49f7b1b5c37c8fbb904a3ee642388449f6f1c047dac3150dc13ece082817e9f631ac435785f70be20ab411d4c739f6231642718c729f63139c2768c468db31ad436086d89f5f122424580309f5b18ec16186789f573eac27384e916e53eae5b784f117393ea67d48b2709e22d327d4c4e709d22ca27d3cba5176a13945bd4fa5858618ec13546d58d6a1b527d1c4511861) (ReplayFast.packedGroup 6 0x152428146198c66186290fc4870965487630585cea4370d74191521982ee06c290bc145242b1b4426e5213873e484624284b0a41f15042738580a41b0e7c25a520b8e121652904c70508c6167a17ac33505e9481e41f88090c35481635885cf00a20e0c1d45203890a12ba900c6d1028a0c1a8ffc829215147f612b8326a3f720a436b46198c9e18628fcc5a70c4d47de19791f582ee0c8a8f9c6d1028a135a8f8c53d09fd47be8df87f2a3db1af43e891eb905e1b528f4c7cd0941479e1978322a3cb14bc8f1c1770a29478638386f4a3bf1fc43f987cb1052128435186d4a3bb16ac2d48030a393149c8e450ed859e43b28dbc521236d42d685a8352a3b708040f880c4a3b30b0c13751d7862e0dd28eac2570c51474e28e86f4a3a342bc36a51cf84ae0c828e6c21504bd46ee03f807d2375472e4148806a39301ec03c91c7865647160f38192a38714ec8df87e0a383077c1b851bf90521b528dec43908d203128ddc5a30c3546e638486f4a36f11ec28051b580fe10b439951b3809602628d8c72b0f5946be1db90d900d5356e147829b1ab546ae01c8057019646ac41591ad8e8a1ca28d5c189011546a62d68626a32703348c951a7819a00ec3d951a58a6606ca8d1c03707aa0edc8d0d0d900d1467e77d8f0107c23bda77dc3d507b63bea2cec50d1f65165e2ce86f10b2d452e045914b03d546767fa90150419431e1a781bb218d466e0e282f102654666246852b0aaa144a8cbc37f099a44f28cac0cf232700ec04751478c82451a8c8c2df018611ba7e5c1dd0ad53e362da8fca9ee73dcc212842f1ee13dce7c684231ee5178e2f185e90d65463e27b856ca31b02040d8518b8a6a1bd21c5c38b07121aca884c047221146261b586f486c30d8437a518786ce1bd28c2c2a101d60d7c16d515f81c2457a8c1c2df0e0e0dc2835c0ef20d546062128732a2ff017c0ec80c4a2fb00cc1ef917b80d245e6862808ca2ef1a2c37a5175808e026a885c153221545ce2d385cea2e30a8c16d510580be44128b7c03f013145b6346846ea2d71a3c34386f4a2d303ac236846f0d0e3f7a8b2cfdf08d9457e024915e8ef30a4c3a8877922ca003c1265167808e02628b2c1c102d5458e1768348a2c30d0406250f98542077487c515f84fe026a8aec1dd1fed456e33691598b5a18b28abc57d08a945561bc83b4a2a71984062515181f605228a7c1eb229b02348a5c72b0ecd45261c283ac9fef0abc7fb51478b4e18b28a2d067021d450e31f862ca283418c22a513f87c615f4036909503d544f622183cca27703e40b54fed81d23fb289cc03300cd44de21b83cca26b15f40f55133886e11b2898c6890d061bd2897c37f075144b601783aaa2573ffc1165129826a1d1439f50718e6641c286bc73321ad449e09a875502d94496390806aa213069406f80989f4b034c1f18fa4a1f70de41db50e78f421bb286ec4630d35436e3df8454a1ab037c04d50938b960eb2844c0e30135403e37687a106a53f86024828301353e9e0e187329f4b19c42138456908f0abc1a446e58dfe1b923d9c0790f65208602c88209087032c844471388521c4a386c05b0e1920ee0928fe0907303548734725884a1c9241ac297212520ce7d58fa6905706e4884473980ba1ce2411c06321f520760dc90d48ee706e43b948138846436a408c07921b9203e1f1900e80d70154035406780aa019a034c05500d101b602a806c8b7b1adc2de416b80f605aa047c079011d092e03e824a82db01ec0b643b980b60ee21dbc05b076d022e03c808a881301fc20443b580b60ed21dec05b07790eee02d83ba846b016411a423380b208ca09cc057027104d602b8134826f015c09b413380ae04ca203c07f080d023603c808c812301e404844a38d72128a253c6b9094d129635c84a489431ae4250424d80fa0932205c07f08151b5e35a86d68db71ad436d449f8d72127a3fec3291f4916fe35b85be8b731adc2dc45bb8d6e16ea3c8c82b0f211fde41587fc8f6f20ec41c477f90761dfa3adc83b0eb51d0e41187428e6720cc39947a390661eda3d0c7a30f411e1e3d187868eef1e8c3bb47638f461d8a3fac7f70fe91f963fb87e48fab1fdc3ea47d18fee1f423b0c7f70ec1202640e88088fff20743ff4803908e200a3cbc79710251fbe3cb87ee8fb71e5c3ed47c78f2e1f1a3f6c7ed10211fae40787ea8fb3203c3ec476b901e1daa3d3c8350f4d1bb642186ec90832104376483990721bb241bc8370dd920fe41f86ec907b20f437650c781a20154863512381f241d602b9074a07314d481c511b836e446a859c0612165448636486e0a0470214811460d8dfe18327e9c0e91fa510560438414813b020404e409b8102026a11dc0610475105e04384168837021c20d425f810a097a0a4c05f029102660408098812f020404b407580ba01d27d9c0831f6505fe041817e879b018c1e6511f8d8e40a27fec3871ff93f9e0218fe6a10303a4840511d8ed207a2863d0c700cd446e03d80f7030605aa7e5c5b300611d0606987411f951e0e40e8782a233034c7e551178b960eaa88ac1d10ad9444e2b4856b2223123428c510f8c860a123cac7ed0f294436378836ea217053417547bd8f2e1ef23a8c8330ea1442607a8132a20f03f40185105839a031209ec13d020d440e109822ca2030f1426c50ff80ba)) (q (ReplayFast.packedGroup 6 0xf3c011801507aa4cdc88b8da2a6e311341e780bd01564dc42368f34a6e3018c22683cf017a02ac1ed846d1e554dbe79d936d87b63cba9b5c05f00ba0592792c3d51e494da61e79336a127008c00a9092a6cf008c00a9116a6cb144c0bf529f8d7a1bda226c5c707be0f8c22683cf253d4d86178829720f54a7e0318023002a3e0c88b8f588b8f4d0c2e3883589e224ba2e3c44d00ba018c68f444d88a224ac22685c68cf7008c00a86450755171e1ec805d07ae34ba226c3d907ae02f405c805d089a15ac696444d889a0f5c1ec85c70cf64d8441a848d096e13dc02e93390a1e34c494f8d24a673018c02f86cd09b94a7e1be929f21e2101a41ac453089a0f5c1ec85c70e0e017469680b9017a15ac25b80bb00c2017c02e8cd519d64ce466f86d1106a4d8e1a48d0ea6c302f405c805d0ad234b22e3c3d107b20f5c02e85c71a294d7e1be8406a53b06fc94e535d804600541d445c7804600541e783a9079e171c1eb934b017a02e42b4935b8a5a1bd22e3c023002a171c1d55359a69a34028d7c7cb0fe2004e2928580800f004c00391aea6af077c0ae53558c8a173a9a9c3970f4e1c7a9a8c2d506e94d3e031934f07b20f7c6d0534f80c6017465f83d11979256e301895aa69b0f641ef8f22a697018c02e8d2d07b23e029a4c479093d4d0e9a1934786321c0c9a2c6c70dc14d0e02f805d063605940b181211fdd4d06365831126494cfe1638358a3470de48d1533d91ca0b1c4ad533b80c6018402e83d707c633a299cc0bd0172018c02f856b267215a27cfcf9f20d63c4299cc48d09b14cde05e80ab08d94cd611e8eeca6670cd4820933186a24cbe3d08850a65b14bc0bb81aca65714d41d4532984ea0b6a993c52f0de94c96030805f06114c8e0318061264316942fb531f80c60174680823d1dc94b8605e80ab25c14c7600d823aa1d71c8c3d883d921d5208631186250be11c36145882084671c34119531b86f20f4c1da53198a6a12b2892c455224a1f0a98bc01d004600a40178faf09614c561c084148437086c11d531380ae071c39d5311891e4c3e1c786b28d33143c26d4235852208d234ac6950dde1a62893c1bf01f2060c893530d81ba01d2962d2c50cb94c2e85a86da8c431acc2208621071e105a984c05f00ba08240af5307890a4c1636886b2a60712241d55301872a4a0297fc6ef21354bf60e79262a49b149492651758de606bc8ba81aca5f7169497252f98b9e014491852f78a3e14f427d52f587360e8c01852f38c7a0ca415e8272a2b3021c0429158a5e3339c75083d51d454bbe74c8ea50c2a3aba976c7f710314bae1cf83fea5d3099c6b452e79d9635a41328eeea5cb18042e752e3810e020c2978516a5c319f423952df84120dd296ec20906e14b6e3e8849ea5b3191437a52d78c9a1be296ac65f0d254b4e3db88270db54b468ef8580a59f148c48b52cd8102021416a92b8a5971bcc14252c98102020c29a812f03614afe0408083257d44063669100a58f14c490152c58fda1cea961c0b70166021c04191110ad6145a858c6b521614b062d185baa57f14cc10181aea567021c04286370c7a4aca95ec47b09414aee04380830a5a121c28c45d18ba21aca95cc6470509206e40d883ea56f202430b52b5a2b618aa959c929228e248a856c6f121594ac67f38374a55f1f4441786d8a55b14f427e5111810e020c88850c5806601a48628810a5570204041853303fa06ba38cc71909414aa605a80a905bd47a68f4883ca45f48bc24f52a78d6a4742722cd9d1c8a061c6b250b381d6084c85986cf053e0b6c1af82eb02960c1a952c04b01350876359821d064d4a8e1c18485075e18041d452a181d60d9416d529f885a0df41de529d81f21d5294dc07f08561cca94cc5770afa34a213bc04704ed3a0e94c85750afa3a0a94ccf6b0af23a0213bc0e104ee026a94bc0eb252b073c062529381d6074406252919e4e0f7c79a528f8c7e189a946c68d251710dc2374845908a2092944c5a31f914a1e2df92859f8e1b5a941c3bf00610bde02f82f6a3c712348f150338a66121481952818b4616e293fc051229149f693180c501060c9a93dc6b5215f1b6419490aea4f30ca41618fcea4ef19d493ac717105946868d083b4a4e7429c27e47db882a18ba352c4f50fb61c9a17bc06309a90bce17986a505ed49c6019808ca4df13e4203526d8c2a1022935c72f011944ee0df913aa4d30a841a452678fea2102932c58d08d9498e04282a701891e2e155823a8eab015c3c5416b81ea061c0df816b0eaa04d2930c0510061497e2d7925d8d9e1aca92dc0b1015e19b292cc1d30202052283dc1b920f604da92bc32f05c7091c19042dd85c602bc16e5255867a0c822a5c54b0cb21bda929c6eb24a215043e491c19f721bda823c6eb0a824934823832f2381411e37584df208d494623c84df0941493623c924ca49f1fd4427524d89be426425087cd1095492e29886f4a49314c425652478d96182437f86dea48b193c37c52438fce1d8c920d03d032948fe1538348a47b121c256523b8c7e1bd291cc6490de948de3fb88068763191434d43a7874e00741d85235907e1c5c33c5233809648c61c083a8a45f1f44420522d8e021bd2915c31b0dc148a629e851f0b01489e2968487095d489641390a8a37718d48dd522384ae48860bb83268a07) (q (ReplayFast.packedGroup 6 0x4da41b3423184620d9e33d82e9198108c61e780bd0156017c345823107b60d9c4b98e2086cf0f3c22683670d1608c41ed8cb70a720bdc9708cc31e2532de05e80ab00c225cc75f4231879e02f4055806300c208c44b98eb884630f3c05e80ab00c6017c11889731c1d08c61b3868b079e02f405580630462467c7c086f51e0a1a24237423185161a2c11e80d3089a071c65f93690a720bdc11890e105da32dc0318da91e8e32f405d80b90e120d2265fc68b00c60d9c226853905ee018402f8cbf1e5a37c47548eeb198712fc11e8890997f018c226853905ee018402f83db1bda3a8c98f8cb789762242345c3cf00c6017c02e8cb71a0234141e98d0919fe3e0434583cf26e132de9b4844d196e14e475b8705197b055c2cc4cb786ce113429c82f7079e018c02f805d197632fc65b8cc3097e0f4c6638cbd1f0233946cc8da3a67a22426ccc023002a17f41d54d17879e02f4055847312a219bc278895b12b9339605e80ab2372368a1b3c3cf017a02ec055806300ba0d9c6608ce5197e330c1e98cc7197a1a348358f81237211ca672c36719820f3c05d8ce507aa0f6c6db8da5266e41ac7c091b899cb330405d806300be01746cc8dad02be0d948354cc180c633046d88da907c6369a660c06300ba330465f4367879e02f4055806300be01741b3867b1a2e340468283d322d633fc67284729a2f19ec1e780bd0156018c02f805d26de1a342398d171e5a0f846728f229a2f19ec1e7805f00ba0f541ed8f2719cb3e04345cfdf02c919ee031934f0cf60f6c1ec8f348cf73cb41f18f2a86cf1134031805d0cf60d9c67291c10d161dcc6628d228ee701742c5877307ae34aa672c44d0cf60d9c05d80ab22d60b8265ccf5d07c23e0a42bc3d507b63db233dc539079e018c37a81570b324cdc42b91c10cf61a1465c8cc51a2d32e665c858b87b6162a65cd38119c9215e1e7933700ba0d6c7ad885719ca0f5c18e93731971339629c82f700be01746728d2719aa15e425f895090af10bc29c82f700c2017c02983d907b63a3c75d8e171e96034425f885726c13d6e1e7933700c6345c662831d26e5345e29c82f700c6017c02e8ce31a3e4a6466784bb12a132e61ed8d2a8ee70174697458b87b23e5a226c3cf1972113468b877307b20f541ed8f5b0b1543ce05e80ab22da3db27adcd331ed6161c7b1458b9a2e1dcc65c844d0b163d6c1ed83d5079e02f405586f51f0225cc7b64f5b87b60f649be8f348ee732e42268d170b160f3c03187731eb60f841f18f5727063caa7adc063079e3cb47bc83df27063d623b9c0630ee63d6c7c147739a2e0f842268cb90ee6161c2c583cf00c63d6c7ae8f9f8dea3e0605e80ab0cf611ba7adcd17089a32e43b9858725c13ade1e780bd015611ba470c8e10586251a6c5c4e909c2252a3b9c3cf017a02ac0318f8107c20f8c7ad8f871ef634cc4b9458b8176018c38487050ee6362c75b858b1e0641ac7c34eb780c6470477f83e31e01362e382870901760f641ed8d8b0b1647047854d8b9f3e3e523b9c705079e02f405580611b160f641ed8eb70ee611bc7ca47738e1202ec05c805f0b1e162c7478e170ee60bb417883491e953ade75e858b1d75362e031806121e63adc2c58d8aa1e70a2c11e938701a643cc380938511394e1e031805f1c1638341f1858b1c11345e65c8d1705d24d3a9c2c84521514e0e699937d82ae167a9a7c06300ba340468283d71a05345e2268cb91a2e4d3c05583cf017a11bc9be83cf015602f4237867b1fb94df69be938180c601749bfcd2307a634629bec58722614d3e05583cf017a11bc2c3805d226234ba99dc6470de934a60dc81ec9a2f0f3c031805d1a5a34841e98d171a5234ce011801509560ea2694c05d00c634846968d3307ae34a4970c3cf017a02ac4b951c1817602ac1704db58a424af26d5c68308dd25ce898846e889b36d422648958daa4704412444d9b5611349a1897b079e02f4055805d127613bc44a92e11a2a0f441ca8d271a5e25cc2fe8472a5c30f3c9ae4895889a4d0c4bd893b09de36ac1e78023002a0ea41ea83d9079e02f405580611eda3d8c75884730d1a225477d4eb38da20c2a6d5c44d197236d49a1897b00c624ec2778daa9b6b04a465c4dab85d23cb26c5c06300c23ad499d8eb2998b3df41f18f8299730f3c0318023002a32e46628da7269e445c6d64cc580ba018c65c8dab00be33142268cb91b6a01740318cbf00c2362c1e780bd015611cc34688951b2536d60318dac997332e41e78db5266e36c244ac23d112936c61ed83d91b6136d665c83db07b236d49708db0a6f3489c2b652e180ba017c662c58d02bd32e602e8cc700ba331465c9379079e4b84660537980be01749bc815ea5c30184031805f25c21b342fd86b109b14dee0118015258e0ea29bcc58d1983330c1eb8cc099730174662805f196e11349bc8cb919860f5c25e8cc10b1a25429bcc05d00be4dde0ef815ea6eb1ec43d790090e6e002c09a444d8ade1132479c5a30c6a16ea2fcc6b10d5a1362226c5f926d2113241ac87f03ce23ca226c44d2686017441a8d26a6e702ec05586850c1e192416f5371817a02ac6d14843851e01ec4214da3a26211ca2fcc5f905d24dc22fcc44d079e02f40558da308da36ca2fac5f90d5a17d26d1c44d079e02f405580631b4611b46d34da3889a) (ReplayFast.packedGroup 6 0xf547008f811fbd007e02f805d02120f3c66a83d707a6334c6668cd91a423e046688853198e3f7417b8cd70972007c916895c803f017c02e8cd50172007c2778d33129e057c27c81fd02fe3322429c8cd197e345a3b9c52108f6127a3a0c7f10b0919ee19a93848b8f1c5436d4593a4ce16122b2c4f70ac91166287817e82d706e406b875482230c7c1b9410f846203d466d809f02120f3c030805f00ba043c1ed803507aa0f640b585930ee63aec7b18cc702be116478591190e3e419c0884459817611622c9c2310212017c02e815f0b2605ac2c682f7021e027c1ea83db079e01847588f6b21e6330c77d459382d616442c983cf1f3d05ae04f816b079e043c1ed83d504620f6401a80f519b6042405c80ab00c2017c02e934302be4da43b98ebb1ec6214c10685c7030219ec3a08f0a90a7018475d83651e1608f444e45c7817202ac0118015265608320b5c3cf017a02ac2368231021e027c1ec83d507b604241e787731ec605ac849845380be018c26a80bd0172214a0b5c09f021e0f641ed83d51ec61dcc1188109079e02f405c816b097e3e542b29227212505ae118810f013e0f6401a83db01ea042402f805d12a21b6c0af882f03be1fd42c1858506ce149429391450e8d043e04f82310212017408783d707a612f42298d1302d623344a884f10b8d23361e780bd0172018c02f8023002a13541d48853a44e15a22e3c18719b505ae04f810f07a60f5c02e84531a261dcc11884bd19b604241e780bb198e05ac2e387010b3e214c98488e512b6224433782c71fca33da429d2c72125171e084937b12b905ae04f810f07ae114c11884bd021213bc6998109017202ac02f805d003e00540af81fd02fe33740b580991965114e118810f013e12f466d810900c2017c65881df26d216442c6930903fa0bdc472886d06560c6c4ae84ef126a12bc357829706a60cbc185835d866a231a14bd1ff0f35061e18d895c821f08c4084805f00ba057c66d809f04620f3c02e81870ee6349c1e884231a2a337c14b8cc706ba171c22980f500ba014c099870f0e8e01e40019067021e32d22e3c05d0176036c67c8459997a1162229c3cf00ba027c0c38d2707a2345414b8cc70462042405e80b9038e33b49a5435d80ba027c0c38d2719b608c407a842306ba018467580bb01720bb41789362852f02e402e823119b603d404f81871a4e108c14b8d0f06ba02ec8b18cdb013e061c3b9805d1a4e08c407a842306ba114c05c80ab041a214c66f80530e1e071c2e3830f1199337e030805d19d602ec145829919f24344698429780ba02e4055835d041a214c0308ceb00a60a5c17881c50e1e114e229891890a701e403d8cb50336337a1aec06100ba33ac029836506ba33e4687828b01b60bc40e2870f0626214a0c3c3cf017a02ac118809f030e11b23f7c7f50f3d061e07a80b90156017400f80150ade163417b8d2d038e10bc25f83670e9e07f43f7886d0aa613dc0bf8cdf030e026465a4ceda6ba489c901856c99c70cbc9c2436386c61bd266dc05d04620424660c05f02c50d9e0e384bf0269027e118805f013e01740848162813f330404f83cf00c6008c00a8ce319b60d9c88b8f0486cf336c660823106ce027a087c0ab0046005404c83a90302043a1b3cced01a604241e780bd0156018c030805306ce33146908eb91eea0a2c88c871d24ca346c7c34d21804600542b392270751346e0e3929a8223424c24c811099db018c1e7805f26ce383a66dc09f00c632e4660809f00c633b466d4d0b85860ca41ac4ced879e02f40558dab079e02f4055916499d33d741ef8f7c99c7018c1e780bd19c645a46624ce386ca02ec83583cf00c6008c00a911719b7336c1f183e11ead336e7ac83df1ef1043e24c810e999f1afc26087d523d533061188cb18212339204fc06300ba08c46808cc1013e347a39fc1890196023204fc05d00c60f3c0118015013e126424e83a91a21027e02e806300be042405c801f1a66027c658873f19b605fc0cd815e8e7f017403181091a66027c65880ab002a026402e806300be333c07a81bf026a1d1c8338753013e32c408480bd0302043c0b6803d1a224c5468d84f91a42057c0558fe1017a02e40d486f50b1e15a204fc05d00c6017c66780f5013e336c0df91291b15027e01c805d00c6017c66780f500c233a405d80b9003e05fc0c0810f0e7e1d0c3a2872d233604d4685809f03720c7c0458ce319da098413292a119e934ce031805f244e24d426a8555268624ec278894a998308c402e806300be333c1e784b71982347468f84bb07ba34846998d109b1700e40c3810e9a67042405e80b926f24d72663c023002a14c41d44cc1846233040848cc719cb017402f815e998f0174031805f199e163469084bb1a3d330602e80631a3e32fe27284e9268625ea65ec6851fc932de03180610d9a17da388c5a50b9d19ee9b98459a30e45dc8e0444d8e2211621b3c3cf26cd08c61e780bd0156008c00a823106ce113433d8cb7075214c42364cb780c60174345c68b1a020f84791468b87b60f4c67f467b889a08c41e7806300ba36746828f2d1a660f54793444d8462113429c82f70cf614ac29889110d16152449c468b889a14e417b82310a3a19ec298868b0636244423c84a10fa220bc49789738d7e1b52345c31b1b1624d4277895c8cf7)))) (q (q (ReplayFast.packedGroup 6 0x147c64d54318a9214f463a542f90a60c82a11c6b10d5e508a9f2d3e501fa0c9aa16c32706460a9c12f542b96be147c5ab54299706147c5c054278a3e266aa12c9d30a3e2752a11c2370bf550862a48c6ea83f0e4c259541d87264a127e3cfc70da9506e02783aaa83319142d285fd0b9d505e36686b2a82b18d431b89b6a7c718d49f1457b93fa149c6184571866a15cc2bd857128270d4c99790408ae70cd436c91eb104a15cc7dc9040a82330ac29389f6a81f2e0c29389cca81b14b4243940b80a2013425954098a7a1f844258f47209b4134a03c16923cd501619a8fcea8070af47e754018c6a30328cdc64723354ffe9ff851f0a46280a9ffcc4b0a4e280238ac7150dad4ff61a48320a7f719341588696a50b18d49429280a5b718f43db4801872a3e7c96d8800a73f14cc9cf4a178a52285a9fcc52118454fde11d85faa7eb0e545e453d38dee4f4c2bf53f38a42149464253f189d60e5424f4a178a42149450b53ef8d7a4fb619491d0a7d70ca442053e98a42149461053118da24c429f3c4ed16bd4f96193939902fd4f8e31b8ab8a613118c2cb50cd8a821bda3ead0cd0d351f463fa87d50fa21b0c23c854126114f863678308a46b150491a53df8a221aca917c6b9245d4f7619f927ca7b7180c36f53d9a4ae1be29ebc4ef0db14f5636683c509a54f4e225864d0d214f463268696a79f012404e53cd88f21282987c38d261d4f2e27184ed18dd4efe31a93bea79303bc16d53c788c61a429e2c2b108961a6a9e1c33d06454f06619863d15b54efe31b8ad8a77b007c45f53bba77627bc2938c0aa777149429489f48133012404c53b983ce403a9dbc33506a5471631a8b8486ab1d8c3d081e706560c9c1908169065e47141aa808905620a129dac63518554ece31a8c36a763038c04c53af9f8e1b6a9d6c63513ed4eae30285f4a75310d42208696a74f12540be8514a35f15048d78db098f7326c26f8c7aa74b1b342f853a3871a105a9d0c387087a105a9cfc17f064d2d0619a8b40a73b11ec23c8c68a737138c5065399868e0c829cbc4e318e14e5619081d502fd4e4e2d18635272340042dd538f829613529c6c6c70bf54e2e36685faa71332142738c6aa70f1b0c2a49090a49f493c2bf538381820d228f7d1ef0b01441e04384ad095e0e0488353818a8231a29bec6bd237d4dee40387f725014de627884e918e14dce00f890a91ab007c46a51eb866a47aa849c6bf21254dc60748074a6df05a40d7536988a219ca865d0cb0da94d9e0a284d4a6c71b1419a86f8a6c31b0436b535d8fa220028ffd1ff10954d3e2488030a6970c1c0e9c1d3020205fa99ec4e323a14cde220866ca657209c36b531f82d20c8a388c5ff0e214c361a38306987f14f42a08c3e979f139c2788bcea05711ec97b86bd20554c2624f84c107a215fa980c03125db124435952158922051c90a52e18a7a4e1294cc6f10d354a5e7dc8e8ea523036c86b528da5223412933c635176140ae81586d6a4cb13b4253525384660592422c8450da949463278894a46f15042c05235a132493c00952078c9e3eea8fcc4eb09be2f8a8f8c809109a1be28f5d0b50db1478e0e580c4a3370b544a8507b80ae41ea2c9c1e70b25461e1898302a2fb18e437651778b46452a8b7d2370b7545b63198ca4a2d313ac2768bfea2cb1af4858516389d613b46015151858e48d28a5c6bd1f9145161548694a27f472c30c48f7803e23da894c6b721a544960f38190a22f139462250f385521a4a875c4eb09da137c5f350e18396083286ec6330c6a3262869c6350b46481a868cca70c72328a863c2a90cd9424e27391d0a0d7035489250578196452a811c0d5227d332606a8cc8919b11044664ff781aa43aa7f2c0d103d5335e36192528e270354389436581d60d92666c44b19ad32e60408ccc90af215c65c4f9f8c6a4c027c3c0cf01193e06077928c9eeb0a8494b4f5b81de434a281c4810a053d1e28f91f09e831c1486e4efb819e45f2392c0d90e49346e2968d1a9277108449d4ebb83ae1162229d2c708a51cfe01c873e9d731c1c9a84eb78c6a4a02747c335208136c629292509b5b14bc8f1482b80ae20aa408c0c9102136ae32091f89b531c048904d9d824242f26ccc03f261916760eb859c9b17106420b8487070212ca699cd33116a190445b4d338c92190c4c04d2180f601fc23b84870a02258a68dc1771979345e109823a86cb0d941064d0f8cf249d436d458383be160a67cc71d00d10ee601a90c6846b0de41dc4233a2a2059a003c00704650846108823499bf148466f4ced9e663d0430a8eca99d333a46768639186533b661c8ce98c6618d461a4cdf8a5227ca66ec531095d336e07780eb0b2d33663f087e50fee213c2dd86a10df5335e1ec8ce899ab1b3c2d285f0998b039c170480f864e09d480d458b8b1634ac4078d2e8b17162c6624cd3898a415a668d2ed0ce9333602e80dd1fed33261f1857d08b5331e06e916e997f08541164cbd890e1452659c6b3070a32c62d88030912b1af444a495b86fe44da4a8c7070d2d24ee1bd8406919b188c20b48538432408a17bc53304631c1499d410f83b20d2204fc09f1276139c49a409f89da138c4a8401f817a02ac02f83cf0462027c087801f07b60f6470b846d021e027c118805f00ba04240af83cf003e0f6c02f83d91c2e) (ReplayFast.packedGroup 6 0x440a8b7c2c70ce9098e2d1867504c645bca614cb382e6020c0978cb30965531639a87b9127547c68f894c38b46185a10ec21d28594a06297817723ca1464a298bcea003400494054bd8a4a147c62652b7907e168c95b54b78f321dfc13554a597520ca457e548386523f3aa3fc02f092d51be3ee853aa8db0e141d553bfa77e4f02a1bc6b727254fbe26b84d9088615a29f5c3932439470e058856aa19318dc9f5435b86b63fd60bb901a9e9b1ae429292d2954b1afc8e14969818211b249cc2bd11eb1bb47e7878711930cbc171826a8fc30b1c556435b86b61f8446489191e9923261ad948111ea521c7fa86bd11922c1c858832922c62eca464d16306b6520447a94871fea30bc3278d9d11922adc55288e9866a3ef2464c6bd0d6a47ec41e8329170522be24783bf07210d6e7fa87e111ea521c1ad88af1e9a250c9f68968915f51244578c4f15fe13b446491631755232635a90af296d22bea2486b527da2ba48b18b9506521edc424943686b723d4a438ff5045651bc3f090c90c1619147a6901b0042008ca368321065e51fca4189390d7a13b4457870723c249540d088c905d61b641ad88250d263ee496b48af915e1ad49f788e8a8ff4fb448650c991ea521c7fa9449219252943278ad528fe298293ad2750cf152966288b0109da52948b18baca94b1ad49f750c9a89223d4a438ff527da458c29e86b51822518c4248ad116fa0ca43db4ff5a19252923f8c7f110923fd2a5cc2c3057e293a864d0c9207e30c29b4d163176943268649163862e427a864c8f5207e304c35c903f28be14f428f94bc9e9b51bc1158f4d203648740b990c88fc31f8461291630fc223d461693ed181d458e3f0903f18751f868b187e129724da461054bb857e19d29b4cbc32976520c27886db105a1c5c9b48c26a9731f84a52d03f185146fe24786b29a1f0afc68747e18fc252e265bc64f28ad2066a6184a08fc323d4a4394c51816520435e946f08f62f1427791bf0fc22064a52901b02d205cc27e85490bfa32dc60b54a5985e193ca528674a98b1af4115946f11ea14f49f694c509e2406c0b488f70daa3d3441387df09fa14ec23b9417180d531647a93ed177d530e08490aaa973458c81f88f5290e52e461854bb8e0e191437a94bb203552e647a8c13203605a495687df0fe252e438386450dea52ee0d090aaa97314f45e684eb0afe114461e54379b3a50daa5bcd9d16b1513ea0392aca7db14f429286bd09da46fc3f0884b209a4ab28b1c8f522c6302c47a903f290e458c5e286b9290230c45c18ad70d7a13bc9f6516391ea521c81f944f11ea521c81f86b9296e458ca5c8c9329062eac9f78afea973458ca618827297152de47a9487207e52eca4194b6a97723d4a43903f0d7214f4a5d84eb2986209c36d945f2979530e3ef94c1a55a52fe0b4901aa97b2b7c5c58329106e3ee47478d9d167952ee5e68b6b15821af4276863706524a9aa27d48f177e2df46098ad10d6a513aa5cc6db187552de35c8bc3170230a456a944f8652513a65bc5a50d9a32dc35994b5891e3f3240dc2c3103552ce18882eaa9631f7427e53d3a8de00c4a3680bb27f93fd6361854127a50c7618e8ff4a95f0b1c51c54ad809606c2a55d2f50b9d52a63279362a86f313c5ca9437168d48fe193923f0645529e1618674a94b2b5c15f8a62a9470af499954a1842617daa4fc64f0d8a1bda871c7b721c5527621f8416a9371694a49521d8c8a4872a48c6cd29215266156823aa92f0f142005495842a519aa49c3c527494cf635f933ca9230f142fb5487a7d2521aa47cc0f0c6e2b42a46c47b1f7d43560d690d503613ace0a28eb2a917193c3395489803600bc1d454879816147c60454858b4a4972a41cc250c6e2b52956c47b25595206616863715ad3d362d585a91e994da63279368a8ff0afca2b547d857e09aaa3dc6cd0ad2131422385faa8f32d842758b2c9fab052c7ea54778a4a148464450eba1d62e42a3ac2bd06a151ce644847b18b543ae2788b6c98eb2d0c2778b28979f10fc2b544e598ea43ac5e784e4a4cb14949324c75a8ea51cc63a546da8da3d32a3acc4118b613a45e9547389c613bc5ef5471879a17d2a37c083004e50b263acbf909c231d2272cc4909ca2f6a47ad45b074a0e7c1ce8535025e46341118f4d003e23d281cc535024640e495281b0a8db02ec12f4f51810602141924f4d806239e60b9942c9ceb39d47a6857d1cf139d62bb85751ce93d2e73b8f4b0af23d428c6c083231907e60fc81b301ba057a58dc6c10d7e2c6aa35c0c301620b7aa34c51f1665519e14e825ea8cb0e0420b54638c9e4a7aa24d4490c6e18cc56e508580ae4212a30d461192218dc58054618c6618ec57f545f987618dc56f545d8bfe1b8a927c54109ce493c94f545b8a6a048c25a5331a6621be2a2cc33d06260c12a2bd277215151562fb85f3088b11141e6545383ba0c8aa28c54109ce22523c0c5490ded09be3c0879b06a20d6419781df064206cc123808904dd513e27892d2a35f137c8d7544d8a4a147c6275449a89230e2a25c52713f1512631d8ada812f011c04b54478a7a4242a22c51f1849510e293851f143544962939124a883139c2788be2a87f28a431e89b8a70314f49c0543d8a3e308aa1dc335213150e6614851f186150de29e8e8ea86b1b3c7ff5433991e)) (q (ReplayFast.packedGroup 6 0x49ce2908c249f7f4f0456d8b870d6e0ca493986bd1f7e3092939cb87065205dc19382470d7a1b544138a670efe53228e8c6bd16814326864826ea2d70d1c93e50c98d7a2d1a7dfc52123a12e6e360928496c31b3c2f94b5f866a0d424b7c47b08f22e6a36ec64f24ee1b6a137c26f0dba30ec939826f0dba4b044b78bcd072a3efa4b7c26f0dba0b9484c8b5f16c21c24299896f26ba432423484610e12080c29986f522d645d497f817127b94d7613786dd05ca42645af8b6126671c2410185330b3d4b06172826f0dba42645af8b610e12080c299920921912d869df86b715be2e2c1948b61107949ce13786dd1825432632586f4a13315546d646dd85ca14cc380922d0c961b2436e91311feb07f42cf4fbfa6ba1dca668c6c5066a3efa629c0d10852468a624c64f19a109be9df903f22c609bc7fa8c290d6e2b7c60f8b8b06524262137c6b718922bb45cc83291fea2d7c1378c52a15f52c441b50998a4209ba829c2e51e9b1c147a64fbf8c9e0b0c9984b538d861b145a94f4d8a661bd2659c7b90f81327e363870120a531de3618549090249cc37b4b65816215b25afcc290a42304a1adc39517990b96066835b05ca30aa2b9c535095d09be2a4826e8a9703341ad82e5192e2c1431b903f19361ad48b18d9d17622d7c5478329057a5012172c0cd06b60b942a58573191640fc651901b02d22a9481b8c768ae714d424381771a36146421f812f193d152e1ad903f019a0b946518c5d1fea4fb464542e5a2c615cc1729037019a0d6c7fa94bc85cb0b9481b857285cb0b94066835b1fea32cc31b8d9d16ca3d342a58fbe99672b9c9f68afc8a971b0435a91d109da0cd42a545739b3a15ca5b2cf4d294a0ca49f68ae68ae70b94066835b1fea2d94375942b0a3e2ea42b98c6896cb3fd417280cd06b6406c0b48b6519664f8c31b8aa715e62bf4849c33529a132ce6c58c69173e32cc5a7504d89ce310a7dfcb4527da2d5a7a6cb9327da2ea26c5c6b521252d96a528aa5173e0ca457942e5819a40fc1ad901b02ee50cc6478169162218dc1728329196636745b24cb38a7a1b147478335109242443ef869f1f7d32c6383902506e915ce2738572993f14d46c54c5b8d9a1acc420c5af196109be2408841270e1f94197931f09f9033613780cd18592eeea1a8030819b168c31a914b01992ee62a48af09743148423d8b958a922a5a5b3c6c116812d4602883ab151b00bc11640cd84de40fc066901b16a205dc644816928722a325a8c12f0a6a25ec24284b300a21b346594a8d819a14d4097903f193e2c2c3c39431151a4da25a5d1ff28c52a8623d8a97904e20943ef8fb9209a13f2422c6bd10892a069d785ba92fb42649be884a8f1f139c2768ae08cf705dc6d68561247d09be13780cd0f1e458c4be426f825e0bac18b826f203605a454b8aa50a7a367481b8a81154219ec5594a818d7a2d2c5408ba116a22d6619494a2969718f49444a9784de406c0bb86b71b3a40dc54b8aff17562d649c4863d065215cc8574b478c6a537a552c4e715492a5e81b8a97168318d49444a978d7e1b045a5426f825e0bac18b826f0a7a40fc5a08bbb16262a5c19482bd266636745b34b418a3e40fc3c3901b02d21adc2d185bb27261fe43ee8b46951b1adc19490c9107a1f943fb84fd1d6e11dca0f426f825e406c0bb903f1682324c5818baf0f0e14d454682bd04de2d863fb92c0968f14ec81b8ba506522be25a0cbaf06522c0a4bec4ed1fea4fb44be8aff175618f41948f4c92fb18d4276881f8d7a537a3c7d1631fea538406686bd0d6a1e3c6278b9515d2513429e832921220cd46ce8b468f1f53848bb80cc8e1b1814a6b454b8d7a1ad4a2386b5171e2d04a7142e786920abc15585f4819b033481f835b186d0b968b18bb8819b458c81f80cd193e168c585878718b61adc5da94b728ee3224a3982e51b3a2d82172c3290f6e21243c7897d0d8a0cd47479363103e152c7e793870a9a196c17282e7057a0b04386875505e552de81f80cd16162ed4194878702ee0c8c193832f048e2a4415e94b706a1513e3bf8798819b458c06650d38a7a14947dc87dd289e410283cc48f0b5e505a131c64f04c5033681f87871b3a03324b6c48f24bd1e1e31e86351625033662d903f1fea03345818abf15560cd4a5f94ea819b40fc62d8ff50a4a1adc0668b2116ce2d7486487e52981033629286b7019a2eec19a94e4819b3fd429286b7030253b4191832102d2091c3628b8b06520cd43db86ed107e434c84894eb10921e1c3ff807f0a8e15144b6936304e209ac75b865b019a00ec83c54ed9fea149435b832f203605a4a758baf06524e4aa75c5250a7a4ab4853904098b7458c81f8c5b15da2e6419494e10d6e3fd4629851f0a7a1edc4248e8f1b3a2d22a74c1091b61539e85c84548e2b0b0c38a47198e321b6a131c63d0d6e098c9c954e597760ca47e782bd152d098e13194dd102d4dee9bd94c2a9c72b8c5c783291f9e0af453754e18c7a18d457454df8daa209ca6ec7fb2581536e1ca8bc4a6bb4d7475b54d9814e1fac2a954d7878a17d2a6ac31129a7181c7f94cd18c6a0b1c66892c0a9a31b0c240854924e61bea73cc02b1cf1533e2a48c1696ab0cd45aa54cd82d206b2a65c64f0dee423c9605065a986419437e54c9857a09aa9edc6ff0d960c449ed54c7809a) (q (ReplayFast.packedGroup 6 0x45eaa99c577037a3f928d6c1011d7520ae39f91ad1055431e31190c6aa63169c3144cbd8a5a32f2a97cea905e23c7230ec61d082d54b62d691d491cb1ec48048134890703d424184c286bb0d74472552b880a189a47dc01f11f5461e030805f230d54a623c84c0929f24642a0853d129d549e1cf921caa4b149427691eeaa470cbc8e755218c8e1c1c16a8692aa3f209c3e5934886171b3c18554478b4a018c0309446aa030afc31d9456a3ab190c8ea497b873e4bea04fc4b7013e252c26f897aa24b0cac8924ff788463fda7b9c5391ee5530e31f9500a5ff14bc97f53ff8c6a530a50bca1727fd32e60ee8cb89f030fac7c050d38a5e434a91ec52d24793ede3658fb68e1f015c387537580ae4dd28d0c3df006e01a240ecff707b2402440e8011000a468294ec07b253954760219048a5b71adc96d551b8d6e1eda93ad2750dad54661638fcea16b42d436b551785464a4aa8ac1e70a4e1602a89cc3b0c6630f2820c53d20815446025804f0355543e05f80c10cd9543642b8d2eaa17051c1845509879619949d2518d8062044c0b984912319541e06e809aaa0716a41ce85cea863540c5c053238da21362644c5eb0d652d2623d84a488db10d423645f78d9e17da592cb2516910676113819c988350c46208c88a40b073c0d551bf806205cc191518d827e041a875c6d1237d235619181cf247d06760ce94190bfa014446a8223025e12bc8c686af26463eba46ac8d521d6139436686450446506402885a50bfa0ea490283c9274a17dc333925f0475240647b801f09da2402a82c15105d52db65b684e309de2dbaa81c52116f953d603a815ea467048c91348d591aa43ae3228f4c91ab53d48b1819d246604bc0d988d5033a04bc8c6950323d60e9411190eaaa0747ac259848b1f9947ae1ce8489096523560ef88d511424dcc00f832923d6367445f55018cbe18a2a7ec637170d4bb636692eca9f7020c04283269dd7304c2928c309d933b2477582651ac953d617286450b4e17f432f854aa9e7021ca7e54f182e604640d854ed887215aaa6bc5250b0951c62928b7ca7fb02a405a82daa5ab17d49c48ffca1a705d49fe506d891a4c127ecd38928e13d2e06195009ceb0a7415186288a974be46d5419d8a9606748b18e7492d302b44b44f43865e3ef263ac0510b9d152e3788c750a3a14cc2a58e778c8a17f496a4d0d817e41b263ad16318ea0a84a7682da98eb458c297851d0a66152c29a8321010a085414e82db015602c4a818d9d064605cc0188fd906420a7416d80ef018e3f9c15894d7064605a42d3840509b60e041c686b30d7634345cc8e7729ea31d273bcb250dae53ec41388310fbe1e84a79832916bd343668694f51e9630c2686c32302d21b54413882510521f7c6868e7717060cd459a4e77a812434c19a8b329a1b39dc7de9385086634342bc94f1174e46dc5c84d0d9e8634348d18f44aa07169c322801d00a210542e7867f1b55540605882da9f0f00ec7c354ff9a5a3dac77d8f94a9fb0e0401854fba15213b4278882928122f42a7cc13500161ccaa7bc0f5026948ce8b192329ee710ac7b9424b8c2a092aa77c38d082939d6a77832298eb39d46184b2598ea13c459254b5a96a4c12919d233283153d65c58335167953c636d88270fbe53c4a79cafb236e2b92a78c6db10621e84194947514c5434e5c18b7d1702434c58c54ef839e367491f54b5a8f252d2a76cd9d219153961949474a9c73414775823d1d5153860ed815e96cb02b45b254338242058a9f1c49701fe0baa1dcc23d077133de67b8ef907aa3bfa983c52f092a05d4983949d0a314c1e29794330a2a105c0ba9004a46748cc1ce86451e9a012c040822705ca4a942d380ab015a02c498384150c5a097487553078a6a05dc2438515247e4c1c2b552338c8a3d3491993e304f20b94a6bc65f1b554f8e2fe864524663d34025914705ca024c110827f07524814a6b925f27c5537e52b924d14b52c965928b2909da2cb2a5bc69b296e1a4aa6bc5fd0d2a11b406184370bea335411d54c98612040c35954c1823200c2a5fcac709da2b0a969c6b525a52bb60259088959f2b3c58584eb15d952f60ed8164a96f10ec2364c6d887211b2620c54118d930fe61f8c40a963342477794a3847a3ab20b7c16f035551e636892eca1d714d47d78031023612ba828c6d120a12d26a3c8b48973343ac5bd8b9909d62ed2875d0eb09de13b45b9547783fa165a625cf1d1dd60d3c7374c419882152462541a983521bd2a39cbaf0a7a2ed2a26c0ff0d652d4e35e8b52a88f17fc36385f6a87307442b554338a5e144aa15c093035d50761638884a7fb125428a51ffa3fe4a7a9f1c327064205c442353dd866a3eea8b0c33f22c14f4e29991b885a7024c169828480470054011805d00c60ebc1fd53c1802a008c02e8063075e0ffa9d7d41d096923a632788e8a7274e4c27784e317c54e4e5eb84e918892db65b684e917194e2636685f2a6fb49640af5369a39a0c829aed2590359228600f88a0a5ff05dc28c52c182aa0fea864c0af015a0d2273cc46108d249f2137d16304de3674097901b02ee05c473c82e5206614cc66e84b52582122402890c8a58304bc80d82e52066496429984b503fa057c7eb8596a19315b49e980c3042a4ff2137d16304dd3efe2908b3284df09bc8648fbf181d) (ReplayFast.packedGroup 6 0x211426182ef0d56168c9f98a9719090b0636682c08aa3148454b454f95ca0b0461f9385065e0cd41908b9104ae07ec62b954516963162160c6af250103360668c0a856b30fc8b18b9116b229c2066c7cb2cba486c96d852109c61b6c41887a1104a3ee413096530d9a1b3c35780cd0c224a044b18961174e2d549b18e8f06a2153c2a882c3056a0b04962521b89c61b6c23c86eb065257cc08482eb172a30845c1817724364cb25d3d163174d59763668c16acb70cd4a725659872616fab2bd52d04ae1934190832f1f75595612b94c2aca71b3c59a5651813606aa5e7d453179d593e00c811921a9593632182570c59592e3568304ac9310940e48732a52b0abc94a553d81fa54f2b1ec0d72c7943de27c90f6ac8f1bc40d9520583aa48128c0c0d9230149b61bd926cac8b02bc11d564389ce13b45c6564186fe0f32283c50702fd588e14e9622ac7f416c2fe956aac7b0a3c39b5605855217d2006c42303720f5c25e963d001a5812b1ec3d7037212f4b1a50fb88460f4487d561b8376586aac2c1bd2535425e0779096a86b10fc2878414a017177cac245ef8bce17bc35941398272402ca9a4c898bca3222841c1bd2105508ea119434ac77109c14d8736ac73108422a50978546425ab1bc0d100d1092e14a824aac6b4dd41da563387a24552b18c74f0f8e1152b17c68108e558b6834806cac571d3c3da83baac53402c09b5627897e0eeab12d0bd1a2d588e13a82deac4307640a44293838a0a4a882c0eb2209587e210840986f61022b0ec37d076d586e1a781eca52319c4948561980e603c2841c425210553e63e187bf0e9253e2b0bc05d01ce0312b0ac1bb051a1cca149c07d05261cda930c38524c14ca614e93288a1710fc285429987d20112003c0db053208f41ec8006a02f143c80b4d27896e04d22ebc27f15d917462eb85d09a2b349c68a83d91ec5349e1e883d51a4d584e5d884ed1725372e6e385751b95584636884d6ac1f06e425e8136ac1b108c2be83d708b5582e02883aea18b03248625609aac218543e087b90811418e06a83e308b6418c034413b8276041a2c9c32b0b25581e36395518cbe5542b02c75526ea580e00883b4ac030864a6155ff864e075419055fd83ea165aafdc5ad271957e62b492c3018957de31f8e750cc61a4aafad4530ad54bce0c692f295872b0c29489aaab170ca419589aaa82f0f641e88d18808b011403a52f9a5f20e9a282c5052b1525562429416927b14cc0fe9208926f24dc27184ed12a924de49b84e7127957ce23c84e3094157c6382924aabdf14c49064917923a147c48b55ed8636557aaf5c52b0de957a63219158a4f318ec93c52b98102021495c55e7890213f22c9c5270b2557962958518abc706140f555978f6a565aaf0c64f2a01577e08b813f02c557765c88527139d3f1e7e38eb6a84b50942938523174d576eaec825306415766018817d064504460888284abaf169c016825723aa451c193844102fa1052a22d445185957560428087228d510ea218a230a463212ae9c633254d5746175804d2b71573e19685270f6d573631c8674ab9715542ca55c9a1d217ca943c639250d436686c9534ab8f080c2cc47a58f561e92a7bc1c529ed468606a91a0a2d30cd48b450018c6a40028b4c6c12169326e63091691935570e27795c2ab8b2fcc8b48bd4ab8713c462a55c188ce1a6aadfc3cb09a94e269c4938b078a183a847d245211e23caadec6432b7716b431455b984ae097411652478622491aadbc0fd1d75142e1c6850b083956d6a268030ab67019412255b184a60c9a896c01b225956be1948350ab5b089c16e55aba8f200c2a8bc4472a2d514e0eb9452a9df1234a7755a9837e06dc0e18dcaab4f01540698289014d569629e929eaa0f14ac299817e807f00fca8355a3809242228f9c48523e556867cf84ef1f8d567e3278616a7bf4f7c193559d888e5642a61c5ad298543d621390f4ab3714d425955998cbe46a29a9c6af06091e2e10982fd0f15001e218800680d700dc1bd9353019201aaacbc1bb01b21cf2acac6b90a521edaac9c2e906e95646157866c811700cc045558f862e0592ac6c0f90269562e21f9314ab1313dc0bf55878da6183aac2c5d50d65560e25e84f292b70f944ad558186fa10a41db557f806601a2abec63b0c722b22abdc6c10d7e2c9aabcc43528c955ce00c9572aaef43bc19042fb85fa0bec1b65575884e10c46b75573805a0eaa85dc1b9217604caab8cea305e23c62ab7c6490b9d44d6380859e854b036489a421984320a9411d556d81ce0a7c170556ba20655a61869567809a0baaa98c3ed00e9455e1eb91568def1904a9845458caa151437b5565a2c20c84877836eaac705140b255618842115aaafc6c90dc525f6273897caab7556c018555d8a62118c38285948e3311e42718718aab7045417555598c721adc95386a12721555e09484b0aaab04bc1755553887e10529dbc32b276d55462d685f2aa9f4ea43308626aa9b104c289554b8c9a466aaa4c30d05d5255e1138956aa8f193c7a183730562515aaa2c2d50e0e0dcaaa1c05129e54ade35b92b6aa3f138ca8f86daaa83017c1918101006154fe12d824f05c941f60e5808301da41f287ac0db21e954f60cf817eaa7710bc98d5539884612f498d5537810a0a94062553588520df41da517b87c2))))) (q (q (q (ReplayFast.packedGroup 6 0x2e9458d90c0ad8b05540ac8e70827312f409c56c38d9e33542d2838b2b692d2e0a68b4aad83167c0e88594a583482423192c0ad7f593422091d481e3081c0784ca188d21a5a639cc731942320426f8c66ad7b32642a08c78ad772de44f581e717ed58b632185b504aa18a2718c00d1c81373eb1681349b7b38c46e781b71b7938c60df81b91c61443e12b910ead73180466a56b782fa125408356b5ac0e46c68d891949f4f01ec7d356b389763d62ac2c42101b2561486d5295a21a0dd410292949c4338842be8e1aad6313bc2768ac6ac8b591403a55b580ba0104ada56af891a135ab56cc130a5227f2b55c15502b60baa8c1c41123054a462139290a30714ac2ab8516839b02fc05681d9039a460c68656a981be0262b53c6b305d603fc93056a58d6612a48a4411d80a2084c030808505d6498408e9148aa6b01f4144873688e703bc2394ff58de61bbc7fa50f1a6be43c4a9a56938c92182cb49822125e95a8e12b86f6994730dc31e8ade8f0f1e1c58886371945400635b9000ad1b5a3441356a189da36d2b4fc43b08e55a7607290fea7e347b49f8459388a2164ab4dc9d509da273ab4cc44108295a5e4d282c714590a5e14b8352ad275a4c2e756958c6a4592b49c22923b952ae11094aaad1f5a3c3b4569192c20aac6885413866a504ab47c7491eb144e60649138ad1b1f2c6da53b98a4e4ee2b45c0cb011d5a260f393b68dfb193c37e55ddabba14a429289d4a4cf303c3198c109767499c5d9567f8a722112b19c4511841049e08b812700614d660db9358a94f18eca53562f81da59fa3e8c4e10fa1425601b9094ac4f10bcb13400d81b20032b06c0d92c194fc629293f0a19b1b0c866559f8c66567aad3c07d2b4d553e31f954ea60f00ac983426f8b6e09ba8e3c527238d4d7e214935eab8f03bcb1752018e12571a5aac46516a90c5618a9200ac0f108cb19504384f2410aaf1c043220556663019606aaff0324abf50c78882431aa9dc4b92a7554de0309536839706640e551738c8245caac6c63f2b31547607191b2a9970174a8e533d8d724cf2a3dc48d28f547c631a91f0a0cb18d4832539f8c6a532a983c019260d343e31d8d0ea6f714ac9cf52ad8c6a4dea5f4c52125592f765ee854117d141260269048a6b3032caf14f59837e563268ec42b0af224ec6598838811709940454d1580960e041d5450783aa498a0d0c1d701fa06842834d138552188c8e64d118d5e0c22355c6ab1a2a0f6c1eb83d31a251aae3558d1107c20f7468e4d119eae0f8c68846ab8d563d62795d3591e555a1e68290811e6957068ce92528e970dfc3a553eb8252480a88ec4770d624fac24f414f829e44823a1c70705b2191430595c088eb11d44b944c3855a345a241c4790d7e13b429286d52a4a209c412882f0f961f4c3fa95f32692130c241857f007a06e408680d90e8644723e8c5250fa15a1632691fea65f079c99754cd824e0e842584583a33655142258582a3d31ae48f452bd9f6e052293bc3990959205693b86d689fb11ec95e84fd0212533233bc6f9102a19daae3c5332b8d5a0e3d08b5ead030cb431d883cacff10ec94a551986565462b3ec32b10794cbe747932f276d1aae3558f78a257121ca06912a8f371c1c3cd547d8c7651f236ec6330db958be21d962eacf71b3426c5679861e559caad5677837a06ec42256758a5e05dc86a56738d6e1ae45ea4fd59faa1662b38c21906420c9c15581d50691053e2429203095a013c1d5837f029e1362b37c14b06d959b610c966ba0ba0c82a63d4c705d548d626f9234acd3168435092d70c51592eb2585f2accf139c4b951439f1a450a37ed0590df95846383923a903b108c40e5283837207aa0a3d611242e051c9414ab7865a0cac55b526d885a49b2b32c38b0799598e0958119108159860279148acbf193c9ff565d89b60fecb2bc4350829594e1f59132a12b0f84a9990952c6d49be215926ea8eb06bc02381aca7e7013402481b0a6a31c1418b820926a12eee92f8bbaa7d303f40bf41cb81fa072c0bf530d892a124c7e652db8e0a48ea962c44126293ba66788ee907be3b8a95bc02b003208b290dc635256d208631f95992986136c41050c38dae0b1c86152018d961b8a8fdc1412619454e383864705aa1a6a860c6d721820902859c66322a51f6e2d6801d003617ec11d821901861f6a75ec30f24010f2624783c909b1347e026804302c531660188115217930fe1879050974f0f149904ba18b4a52d25cac30d06de0dc4859830496ab081c2cb49e38a52278a5a5c6cf060d258635783068f370b541b746ab9a2a0f7c68f4551873e12c4358921c8a9f193437b42b589022e52066c6af206a1b3435792810a9e033436682b518aa4f2c2a886da856b089c3669653056a1aac2a793e90d5a547c1c985cf0c820b9215ac2b515c91aaeb29854f019a1e6c35586cd0d5e4a0461046ab8d9a13dc2b186aa8f371b3436384e509c6180462a46aba15220943e985df0d7612042a4884509860bc475e455198aa2e84641454f8d9a03346378a7d0a9e089c578454f8d9a594c8b18b9d066a1aec194947505df47ec3cd42c18c82097497a9172819b1aec99586cd2ca603342a78c170582138c23c86db05de2bec2a4855085df138cb2986bb2cae0bbc2a48b4719090bbe27186db104a1f4c23c86b50d76) (ReplayFast.packedGroup 6 0x58ac09a42359ef63e547b28e5b1c2a12f411a80f911c9382e71e8e311c51381e2bc9584885737240ac842b017e345c36791fa8857010c21591031c0e191c6e4821302b6048408a807300ba53ec01883c107f2117ca9b90e9198e0a12703c2ad0262084c0ad966d1a7e1b3c021842b2206372408a805d29f621047038dbb2c99381e420803107820fe42f8843b2b2110ae0ad842b25f641743208227285d10ae0ad82131b92055403982ad026234fc21585ed29f65b0a215d2fb0de61bbc320941907f25ae421d842a9c032d942cb4def9e023c4478490f71c8135d687d87ad0f5e1cac3e191952ac235d26f5c0571dfe35bc7b88e85051e10b40dc91a69b9717e45064dc985d641dc2cec2ad026216726cbc2bd058e2c526cac6b70d7231826a0c03b18b3108422a90b9011d2e963238f4094fb14c425a4a179f5e12ca205c3790815283687595aa8e9b357c73491ab1b291a3e5d28e6a8bd712f4b5a42ada2160ab42cecd3f142d102e02d8431210d0ab615682130b3a010c02e907720ba102c1e094fb2ab5102ea7d8db2855b056c2ce868f00e6010c02e85ed055a17ac1fc8d1708760c3c3a682eb02aa102c97d91730dde1bcc215c4712b3a1662205c5eb0e9a17b41fc843b055a084c881840b2c460a046dd915a8817098418783f908760f3ca7d915d18b203141bb81d50cda18443218dbb22b6410c215840b1b7110ae5068e0708563832506c42f0852384a205cde51c4e37ac3d68def0e561ee48c9840b09f23502347c59d02b6084c021805d141a0fb434785f926aa440c70f93a50d024ae2347c15b00e6167450683ed08be118c109804300ba5064881864714fa0aac83b905d05fe3f2c175909f0252365c340868f1b6617c437a8dbb01061ac428d85369b2f4ae48fd80c494fb084c69f905b04760ab453e4d3f8d9e1d3253ec15b283228341f6859d0086440c02e92b91b66285e10c8320941b16740ad8213008601741fc85ed0d2a416c1e094fb18b11ce60a690bc890312045c7459d80e617841fb815b079e010c109805d0bbe1ce430386010baa442cb3690bd02aa04a42ce853909aa165c69f8a0d1c2e382c700842521f61ebc3e1845501b23722506cc73141a25fc7128c40941b0c3c183832f1b3a1ad449b8e25142e365c5068a7d18de18e419e95191739365e25c8dec9a7f14e469f85771b9534fe7178e168b3b59b48858213008618042ef90bd0252055411c91030bb6175430380730e7217841fb815b00ba167469f808104fe387c71285631b2d36fe6ef8dbf0afa378269fc2130086056c1fb85e10bbe18042ea85db2206442cb368239217a0554094859d1b3a0c3c02e8d3f0dde0a04321827b06ea4eec73d88df10ce248c4948e89865650da73dcd9d1c4a4f9269fc2130086056c1fb85e10bbe18042ea85db2206442cb368239217a05542ce8d3e9b77021c70d96789a7f59b488588438426010c3008d9d217a04a418785df060e08e488185d50c0e01cc39c805d067a331438582850dea021471285368b3b0c3c1838d9d00e60f3c2cb81dd0d6616744218275064d210e1308843010a020496582850dde167a421c56f1b3a0174b3c80c506ee107c6638dfd1b8e38746ef8e091bfe36ec69f805b0076210a6fecdfd019e036469a4dfd8e5a11543e187c50f5e1dac1db8dd51bfa464c69e4e2f8af23722713c3b71bd938963598e21892a388270fd101091e4d3a6f1c1fd0a6606b26cbce1f1c32378c6cb8e249c43124c0184e1b871a497a6e2c4d5091a15a2396c72d0e621ebc3e383b708aa382c2be8dc49c2b04c40dc95a9038e38ba707c1b90265056e1fa815a9bf327bc4fe89f119be4cf258dcb1b026537567808e671c7a35742be93589b9b138c2768a7c9b671b3c10985f10b5e59e26cfc31706d9363e211842708423dda5d2c00d1e0d04e60df8138953310c4b15813685272a6451f82c314a5056e7eb829302b6386c7eb81531e6d2936223856c82b7293485e8ba5079e0fa452682931b1e056c1754d978ce231ca0adc21304760a1c82e842300b6056c0a98dcd1c2a37e403f95972c392e96526821300860e046cb8ba5043208ec0618d9f220656f420b4d9f87021bdc20b4d97855a58926c7ce0f02a63cba165c4270ce2116a149ca4d07d23f5c1e7821305962e9410c905b0476417415682931d12056c797429380ae36cc2118dd51c4212f41dd87af1c4e363c6cb82931b3d389ea7b8e7b02b63c7a710ce9702b63cea6eac4230e9e1d243da8dd5097a0eea6d9cdb31f2e3d3c7ce84bd29ee10c4b154dd580ae3c4c76f8f530527036c1494b1b897a58aa165cfd707d237545d280d90372015c109821920b608ec82e80af050e0ab458d8e211f063b7c7a98fa1084601f41a786710596098413292a51afd388606c81b900ae15f40068ed31e923e2403e834f084e41846944dd5837229341f48fd7042636cc7cb8f7d01ea12f45d2821920b608ec76e8f0d050e0ab403e80d70eaa10c47ce4ba5a17a293608a805d04262934a7d9260949b1b3c5264b1b974a3c12526d6c502aa0fa47eb83cf042608bc032805d0432416c11d905d029a3ec414382ad02b20db4a699101149a389c70d8e0f1bf238846f28dd5084e0364338805b037601f48674a4d9e5e2c6c5d28a4d097a3cea5d2cf0d001a3c4a58dcf4f001a3d4a526c34f149a)) (q (ReplayFast.packedGroup 6 0x1b3c2ea80a102b602940a9823500f20edc6c38e9301ea10c438781c71d220ef67128a0d16c90ede03c81330426010cb2282ed00ea03a406383b708623e621dbc1b90e1e03d46cd423580ca0564b43415b8b965a9485e4153808604cc10996451b32054c85e81591ac9054e109813300865914b4e8075018e02840528079023a108c1768e8103721c3c07a8da502b23c9a08ed0fb023a1eb42db872b220609848ca411d80760f441bc90fb0f4a0e5a052c41d008604cc1099645217a05646f840a182663f9c0a980a11e020a3c7c240a182663f9c0a9815b008601d402e80a9042659146d985d5055a03a405880ad2d3a36641db8227042604c46e5815b04c202940508db30baa1b3c17690bd05d204746ce8dbb1c4a1acc7d9856d046a3dfc7af83dd0bd508d62cb828f046a38f477e8ef71e060f7427c8bdc876f054c0218133042659147f390bd029a38441478ddc8707084c02181332c8a1b3cb4e878b20ee0edc0b042ff815238943598a0d052b3ebc70084e482a701740218213026601d405496451b6617540a995e31fce0ab437b8294855b010c09982132c8a0c3caf186cf05d6214c1db8daa82a70174021813300ea02a4109964502a60ab417f81330086084cb2290bd02b23cf217fc0a501420bb425e81370e9e1ed41de83772cf10ab60a9805d008604cc03a80a9042659146d982ad01421b3c17680e91fce0a6c14782ff097a2a641eb83d31de63be483b85cb02390bfe147815300ba010c09980750152084cb228db3055a09842ea86cf05da02c40568fe72d3a366417f8e25141a1d341db831f0ada37ba17fc28f05363bd20a9c1331fce054c14d828f05fe0e0c3c58ef4870704cc7f38de085ff054c147829b00ba010c09980750152084cb228db3055a098405285d50d9e03a47f3969d1b320bfc6ec8ddf1b7e41dc35983d702c256d41bb8383063e37f217fc28f05360284099804300ea03a47f3969d1b321e2c0a68d5b1de639946c8857d0072062482b415382663f9c17f8de702a63bc217fc261014a0a3417f878b02a63c8217fc2ff008604cc03a805d0152084cb228db30baa1b3c07480c72d3a366470e8d431bf60f5c83b86b302c256d41bb83830e5a464c70242ff9c461e2c7aa42ad82663f9cade8295855a0bfc14a828f1d8d0bfe78a82891dc10ab6021813300ea175410996450d9e03a405880a91fce017415682ff083a375c1448de6883b010c09982130e72591217fc1331fce0a6c14a828f1ba61e2c76142ad814a028417684bd026e1d3c3da83bd07760ddc1be83d71c4a10747c782951dad04ce6e48121198e04ca0adc15b1e0e0a54762415b85120a3c76a413380ba010c1098dc902b210ac2f08133050e345c2ef85d50bb6180409082ad1a820f3c03983f70c0a1674881826105da0294050815502b60bfc5a585eb1f0a3dbc6c091b10f7517ae2f580f922462c6c3a38f5f1ae61cac8ca45eb9caa393c2f58d48969702940508295051e2d2c6a28d47097a2a626a3ce3d2c4638d26a2c0f922462c6c3a387490e561da46ea96231aaa46547664b4b9696448c3a787490f6a1da43dd8dd52c463b426a0c8430d652d2e72096231c711eee87d95811ec1167617680a50142084c359884316960a5414787bb2c463bfc785859d1c7d2d2e72e8f990b3a3dfa3ddcedb1c6e3b3c2cec0f916350bfe09982871a2e084c02e8dba8557071c25f96292c4d04ce6e48213085616742ed85d520ba0bfc15581330a7217841fb807300ba0edc224916a8d1f01e403f8d46883f01ec84243b7810e1acc1c695b4826710ac2f083f71b920554156815b00ba04cc1db868f083e0f3c10985db1f323dfc7498f0f1ed236ec25e81b901ae0de47c784292c691a3e2158dc902b20ab40988043042601742ed823b016a02fc06185df0baa387c712856d1e7d107e09983b7085617846e4815902aa0ab4021805d05da04c41e782130bbe17542ed81210d6636ec4218d8f1b7a1a3c06d841f1f263ddc0068e8c8d1f1a3c78a441f80fe015c39e870f0f6a03e4ac08e54876f10ac039905b053e1814662962324a904ce21585e11b9205640aa82ad02b6010c02e85df0c0a175409983b7083e416cab6833d1695107e1e782132cd6109c09082ed0d6636ec421841f0f760eecac090fb097a3d823ddc50b1ca2392c1bd87ba9087020c7e18e2527d11eee2138e0b1c6a394433880db2c11142e213805700f606fc07c92910e1e036473343b7884e372410980430856180488182610baa18142ef85e100e60554156813100ae056c1e7805d010a588c10c827b208656d41768d3f1b760ddc18f88430ade107c1db850b00f606fc07c92910e1e033c6ae450b9c1639447258d4501b6350220fc7b10f5e40243e1912321ea382a099cdc90426010c21586010242045488182610baa18142ef85e107ee01cc0aa82ad0262056c1e7805d02660214b118219208656d41768d3f1b760ddc18f83472a6e107c11a83b70f6240248918e592c1e38b211acdeb1ead04ce32682132b7a04cc0418e25272904ce11a850b037e04ca285ce591c6e394c72684bd08621acc1dd850b0f5a383472b413380ae01ec07c8e131d9e3d5c74286b30a163dc4216926d0f761ef43a4873d0266035c176905b1dfd384e21888e5097a3d8c76d86b306f2142c1db8f8b0f5a38363dc926c91cb) (q (ReplayFast.packedGroup 6 0xd760fe904e821b04a40af40f780c6017c991403d807a02e4055936b052a0484106403d852a04a41ae80f7007a24d42ce810c86bb017402f816503fa077c46d80f7007a018439c88690656177c4628303065e0a5a07bc03d0bd61ce44a5403d8bd600f449740f58a4213f201ec03d1232236c030805f00ba0a540b281090242077c07b810d09c625cc07a8df11d52209c17887cb0ca2217a086c29500ba017c0b280630e9a04343a784d506b91d3e1ae832f0aaa072c191474d8242236c05c806300be0cac43684d50aaa072c91f410d83be0a5c46d40f780ba017c0b281df052a048408488db00c20c0c2ce832f01ea21b4195829681eb138c4b9882710621f2c3d0904b2be500f607a803d09da15bc07b8d9d264a1aeca9280631fde39b402f8dc1097e043201ec4ed0ade00f407a80f7055a1d3c84f810d91b6018c030805f00ba3fbc4368dc11cda3984670832b1986432a07bc4ed0a4a018c02f84d5052a14e408492d081eb077c9b5403d89da149402f805d12e611e441387cb094204249ab84790a4a13b44b988270f9612849a4803d021220bc3fa84b70ade02e4055805f00ba1d3c2c2874d23421c7c833815d041a060477d810d01ea03dc69c819b1b711d3e15695248e9b018c02f805d199612fc68045df91b602ec05c82ed066a0d242ef4747aa5e37c239cc12905291cb6294951e8bbf017c2ef8de9097a3c72387c89110b22234328c5292be517ae9a085eb0c06511c387865111b6007c48489050c721cb49b1884d0e2e507433a472d80c60184326864f2bf6241a2efc06300c2017c2ef470fa77a194630385ebaabe02e4055805f00ba50ccae045dfaae237da2cec06120a1142e1a495b9064113e638284630d2d12a6031805d09da10042318918892f14c42ca44578c6a5372227c129244d10ae03180612d0a4e2a20fc531241110760ff942a877b38841ddc25d064d0ede02794ac8707121c7d942ffa8b24962156c6bf0d82231a155c5cb0c1d0a5602e8cc084973334a0b8d22846b19442278672838b14d425a415ba89a12a482441598f1e2bc42718ae482a7010403a41338106478a08ec52b0a62125a052c4e51e75003e21e94ef1ff9002e0218213026601d4b22800b0d9e02a402e838b2cf1002e10980430266591403a86cf05da03a406380ad01523f9cb4e8d9900ba002c2ed85e5001e0c3c6ce8e25141a1acc7d9841d16ca59e419396a71b760ddc052925b285a19bc13080a11e5a165c08e8f7317ba0aac29e8dfd1c2d04767ca8d751ed502968b995b881433db47c183d11f2d003e099804300ea002c2f285db04265914b4e86cf01d202a402e830f1c4a28343598ff30529002e10980430266591403a86cf01d2031c05880ad01523f9cb4e8d9900ba36cc2ea80a102b6029420e8dcb0016016c00783d702a6056408e8ddb1b8634ec33880792106380c712856c823b0f5c87d811d0f5e34dc69a87c30afa0b2a0accd43023a38120a9c42307ae0bb400684bd05560eec3d787c308aa15bc2b58d4f023a3a0a007c0a91b961b3c17680b1015a003c6e38e7f07a60aac0ac8e90801f02a46e586cf05da031c05880ad02a6003c0acc56b1f6e0bfa007c597001e12e42178bdf12a60f4c83d8dfe82a70bb42b785770ad6003e70c8f9b1af612f4218807920f5002e02e8043042604ccb2280750152029420e8dcb01d202c4056969d00163a14007856f0aee15ac7bd400f808604cc03a80e900163dfcb4e8e851fce3bfc02e80a9042659146d9841d1c12372c2ea82ed018e02c4056800f086610b47bd8f7107063d142b6834f0a1e42ec07c8e52801f0174021813300ea02a410996451b661074074800b1c125a7474281b91b3235bc03c80570142175436782ed018e1ccc387841f0eca03d472981eb1b4e06040ac8d4080170174021813300ea02a410996451b66029420e8d991fce1b3c2ea815b01420bb407480c72d3a003c69e8d4d1ae635746b58057037215f4aba83dd05961f0c3df87490e66002c707400f801e010c09982132c8a42f40a681591bd9003e03c80a5008604cc10996451fce01d4367805d015236cc2ea815b01420bb4063969d00ae04c40078e8b1cce39f4213867107ba00ec22b90d70a161f040e28e2b0e5639cc04690770d6606044218160801f010c09982132c8a0bb4415800f1b5e0564798400f8266010c03a80c70426591417680a11fce1b3c02e80a91b6617540ad882b014a15f40dc813100ae01e4213870f083e1ccc39d800f0e521d943df877d054a06040a98da11b260f741654153808604cc109964500ea1b3c02e80a91b6617540ad815902a60ab413091951e45054e0998159008601d402e80a9042659146d985d50d9e3f9cb4e8d991a7e35041c18e351baa3944132824a814b054c05281591e5902960a981331b3235c411a8153014a0284021813300ea017405482132c8a36cc2ea86cf05da031cb4e8079076e361474580f5084e1c3c0e383bd1d0d0ede11a8153014a015c0218133042659147f380750d9e01740548db30baa056c05082ed018e06e44158daf1b42364c213803b0f66098413282ad1b1908d60a98043026601d40748f7882a7010c09982132c8a0c3c021813300ea017405482132c8a36cc6cc80e90d9e17540ad81531ac6010c099807500ba02a410996451b665a7406380e905da) (ReplayFast.packedGroup 6 0x2ab223ec63d0c722b321b5cffd0bf50da631a8bc886b714a44ef42f98a5214944f242f18c7a18d456542ad8a42278a14ac02b28fd04aea06812f244659d205ec52f002605dc05e91e502560ef20aecbdb06b62ffa07bc0131c42553401840bd82ee4fcc8fe90d48177004c7c640b9844a027a055c2470a9d027e009922123ca094c710406385f2086202fc4bf2d690176009812b2981008638293c6802b08dc5b040138026005418c80150b3a4d0a00ac0150026017c02e802100c6194448c88910d7e139c36a88270f96027c0fd815d0212048c6d8888c813f0084328891900c6005444884e70d7e1b5441387cb013e0424094870e813f004c18b829480c702e4010406188f247a2029c3170e124b72011c53919c5008600a889c803f1c248454015802a4dcc3288021002a004c02f805d1232007c04f966711ee209c29284790f961284084831702c5007e00a88fb00420054009806300c2017c00f8901004622fc18991871a22485c197967e804724644808013062e1b6441387cb0d8223dc292801f10aa018c02f80532142128423b847f08fa4ce429c90212a4a211444a842701b20cdc19c963b0eaa1ebc1da8dec804340c40094015925e194400983170e72005448c84ed121900560098317052a042402e805f02ca077c39c80150a3a194448c806300c2008407b9187264a0cbc1af86bb296202ac36a882f0fea161422583fb0b96008a055c94b249a2572010c92f00260c5c14a810900ba017c0b281df0e72005428e86511232018c01084d50a7216043f988290db2477c4624021855a077c009806300c2017c02e94e31e5a3aa46f8835f1e3a47bc17884bf118d005630387390ca21d3c0558013017a018c030805d002a008405d870706d60da4a58850b045a172c23883fa8a17004c05d86510e0e089c05e80ab0a1502ee00983170ca202ac05e806100ba005401086f5017652c42e4822d2676142e2388022817702ec05582810a160b7a0aec31702b91d3e009805f00ba563a07bc01300c2017c1898d1101ed1d3629e95248e830424aa446518b3a181e18b80128b3b004c02f805d04120592285c6450b3a1a0c9e044fd858e573224ec52b25b5114e296921e88571e84a72435d8e0a4b62199c4f7082902e6031805f085500f632186f4802700f4187803d003e004c05c831b121502e600f8013117e02e400f888511b6228415e8329021b1b0436b9683106102e600f8013017222fc36086d7104e1fec00f8227120a23ccb2a89068173004c00f8909117e1b0436988db017602ac031805d0172241431c88850c1e0b841638f0519f649d421180d523464a1a05cc013003e242400f8013117e22149b08827105a20c43bf87750e2e1e8446d82c7003e21540298227048a2284194863b04e6529c7d694e5019e55fc19987212c75004e01e88c1002602e422986c105d2089c24e835d073e142c086435d80c601844a388a906ba18ec40a864d0c0217d224ec5511219114e009803d093a02e430084fc817300f418d892f002a0084116803d05d2004c46080b9121a191c91384532be2253c303447589ce11d2303c6c111b61b5c94b88248173230401e82e901720434285892b07261b04943891e8a17516c53e8fee817323043608015002602ec05c893f128e18e47e485a30a16250a27ec06300ba4baa254c6c12161043602f805d0219127618d894a86bb23844544013893a004c49e88c1093a194400986c1123213b436a882f0fea1494090849900be01740af81df0b0a112c2ce4013802624ac46d82c71111004e24e88c100be0174090801302be236c0ef81fd1232061e19a92348027004c27e88c1093a061c05e80b900c6017c4ae84d5127a19ec2b4418791b61b040c381df03fa246427686d510621e8419a8356830f04846724013830e127446080bb01560b84090803d0636126446d806300c2017c02e815f03be07f448c809f1e023a746f084bf05e2004c3f78356830f127405c806300c2017c02e835d030e13542fc91010242057c0fe947a830f061c01e435d9182127448886c100c6017c02e84d506ba14e402f805d123254940909376893b2304031805f093a181c254874110da10ae26a85f90a7210aa3a0c8db0d820cac3a082ef06b11d0601e805f00ba077c25344a9893a230427186070952470405d80b900c2017c74e8de105e20d2477a4607893a12a446088db00be017430385290e82077c1a7815f02121d3427192af2be51d366d1806300be135429c93848e83230424e88db0952181c1958297066a236a303c859058e21ea253c2e902bd127625488db09fa263c24e82c71139127625488c1007a0ba405d80ab05c2129c27e88db131e21fc294832b0d72007c02f805d02be077c1ac87990eb6181c24e874112ba1d346ed87b70c7237942e589888e9b236c0ef84bb28251d0646d806300be135429c94128c0f018c02f805d1b06364c65d8197032212f4abf85eba0d23d62253c6b9094e181c8e0860110fe263c4c4889d0a5218e446d82c700c2017c74e8de105e25462253c06300ba10041ff844b0726129c64f892e894f00f402f805d12323fbc292815f0212129c18d87cb106a1d02254c4fd125e230446d85eb0c0a12a2328c4fd125d17ae03180610c0a17d432693dc8bbf20c43d096888b3b018c02e84010c16008a27ec31b0079)))) (q (q (ReplayFast.packedGroup 6 0xc5c4348dd29bd30c5c44e4de78d22256c2fa4de5817e0d049b44de1870a23026efc647050a0bdc04c4ddd89d213bc6214ddb8e0a57aa6ecc1330645375e10182e49bab21042f94869862e0d0443d820510d1374e383836f06e207cc3aa4dcd809201340d94dcb8b4a4c841bf94548a2725cc2894dc98c9246e26d3c6071b4d371e1b885990efa167a6e1c2230456181caab49358c9224d26e0c0bf015a0b7a6dfc29f01de0b7a6ded4fb0e1d29c66e68a709b7753ec6bd4db3847219b26d7d25b2d3d369e0938cdc9b4b11a4230917e9b47169ca3c4da189da138c60b4d9b9afa397c0c28e94853b097c14e91449b272ad419689d29b230e7ca2d4d8f8cc24c520a0c141068e0c0a6c6c6cf0cce08e42f94b91ac862e742718b9082c751340b14d87a90213b4a474a03a736280a6c2c0990509360e08a870e9af7088c495492faa42454c497879a8b5716ac0934d75816203041064d7386520cac4db451b92e6146a6b7c02f003a08b26b5c70708761a04233813306e5358e10492089abb50846414d5b86e255ac0a5830282c305840b2804126e13556a208bf49a9f0b6434d4d4d8a4a298a6a4c0ad2385351e31f865f0d21351680d82e50705350e24386b29a83117c23380c498ab413462a4a7194da139c5384d3b868a34ea69ec17b068e0c8a69dc3470189217ea05885e97c301140af4bd597c2138c5ea4d3980ba06ca2f3c6b10bce13721b4c369178d34de35e851f0a7a408269ac6f30de21a4a691c33d26964f0a680c30d2aa9120e2a0848299f7042485e4ce5867a0dc2671c52b0b3e16642ac845c99c314a42908a18999b1b3c15082a32c95332e11b85f69963046c0184bfd8236278a5fbc52518192fce4b9890897df1ce485e4bd3a6c64fec5af4bd1865656525e1c48f121902765e386bd013a2f0c5a08c00978702748548bc70d7a2f245ddc8251f72209c402965f13c3495c922450b865e59a217cc2f917a6278204ecbbb08fa02748b2850b22c640c41ad49e7955a277a1adc35b177d02765dd850b13ce183c18b82eb2ba204947658ac1013a4ba25ddcac3178e42a441387fb11e62f225bcc87b06412b0e12b952d0c9a3d0c19049e7a2c6142e5b58b2316f2279c19a90a91f7a4e1441388310f422b0c4f5832b276e5aec2858bd90a624fac2278bc28a171934aca847d2a5a142a561d0a910621e8419a8fbd0c9a20a441386b50c72193c5e886eb16be0b0c1638ac3089e2eec4d5852315892eee5dd85232a5a2fb2561c6eb15862eecaca8a5697a349e4b3e89ab177754b44f449e797fa279c195833521523ef4418864d0c9e1e845fd8b5f2a5a0b0c5644b79977653ec5bc852f02ee48cc6654b7997a204bc5dd8b230d822fbc5f98b7897df2f445dd8b2317ee32c45f74bf7a15220947dc8e8f066a41042a48cb117ee40cc5f24cb1825e1b045f9d287072607125e8cbbb16462dac85488251f72209c3fd94fb26c619345e88bef17b214844798c0117d611f4566832922c92fae1128bea97a320947dc93630c9a0cd441887a10d8249145f98bed2a5a2b141948bd097e71b0419a88251f72491431c93630c9a20c43d088270ff653ec5f98b5f09520b1c2908a5697e70ca4560822517d62f5c9fa85be97d747f40b9854e97772c8c5ba8335177648cc5f593850a7a15246588bf297772c8c5ba833517fa53ec5ea8ccd17d614bc0bb91f50cf648fc5dd81dd27ba02f43278bfa999b2ff435a852124f22b247de864d0c9e54b45fd4ccba3ea331c33d923f1776077405e826e998f05dc8fa80b903ba48fa661c539090a14c47ea92c6998314ac8dc4bd385f2149c5e94cbb8e0a14c42cc4bdf8826189a5eecbdd0a7a15245ef4cb1a0662f8262dc21925a92ffe384909a97b71c2496f4bbb89ca04840fe81ac855b0ab45dd89e097a30b0c5af4bc397de15245f2447d88fa55f45fe4bbb8a52148c5e84ba1874e0e425b0c6690cd603121b5c36b23512d2e29390b096370c3c8174af18ff2200c9ff4aad8a462f0a259c4b309161224112821f00612a660578fe8942f42242cf4a0d825e071466e80512605279695b817e877b1afc858401380260ef20adc01302b5278e0098a168267004c099498f8026372a421c013108526260098e2492e7004c710495d802628324a7c0131b75252e0098e1e928f004c94a494380264122093c013024d24fe0099692926b004ca55492f802658ba283c0130a0d24ae0099678923f004c8a142c180260b0248cc01317412446009930c9083004c420490d8026316a485c0132cc5051e00981469213004c5dd4907802642ca482c01320fd2406009926091f7004caa148f78026425a470c0132bb5236e00995d8918f004c8ee48c5802657e2460c013260122fe00995769153004c83e48a18026559244ec0132ab522460099516911b004c8df488980264632442c01329e521fe00994b490f7004c8b0486d802639e2434c0131961217e009910690b3004c97a485580264bf241dc01321dd20d600992929057004c93147f3802649f23f7c0131ee91eee00990ec8f4b004c8ed478f802646f23c5c01322b91df600990f88eab004c812474f80263fe239cc01310751c3e0098fcc8ca3004c7e840c58026031222ec01308b900c600980308c0f004c7d7459d80263ec22a7c0bb23a9142e31a8639180111feac589cb065a) (ReplayFast.packedGroup 6 0x114e2588fab046a1b0435a86d5104e20bc2298b752bba2e344e887d1216218dc55e89a91562351439647d19e062adc3e8847e971b089c2294b758252503c7b782270fbe1ad44e88edf044e2adca7d901b02d214ec6c9852d02fa2dbe8f5870e88a71b042588fab08a61b5441387fb16ea2dbc5cf8f9f17192dd611a84532bba1b042588fab0daa20943e988270f962ff476f863517662dd45c9901f0a8254a41e8902088a71b0425882350252114c7d58f551ef5114ea12845307264a147684f7ba38a3b7a7aacb85103f1ba440f44b19ee208d42588b911ef6577436082271eaa089c7804f7babba2e4436086d7104e1f2c35a82271eae274485895dd1e064d246a2c393283112c67b88129073e089c258931709161c3c0598d449ef3094c7bac3272bfe4fa211ac2351ee207e6090853303fa06b492c81210a6607f47ba81b2838b14cc0fe81c503f22f82762ca7d043e3b127bbc1fd0a6606cc04a90352606071207ac54901e93dd60af8227007d3dce29981fd024648340d681c524b20e940fc94f497fb2db45fe8b849ee31b0436b882708ae2e127b7c2271ead08d611a8f09844e0b9211ac23517052ff65be8f0916d508d611a8b9103023da45c98483173d2366af98b7e846b1b0411a8fab11b24caa11ac2350ca6048c29a91eb0d821b4c5fe92a728524aec71b4bfd9eae3d3c46f8bfc91b3516c1c987fb1d6e236211acbfb0d82048c0e283931f8e236411a8bb091b336445c242358da6194c0ce82348ca73da45c242358d821b5441787f5105a1c5c37586e903022dac46e8b7f11b22e2411a845120aa19cc33c85850a86194c8374f698d822d1a7b2c52b04613d8e0268cbe9ec357844d4497992f2472443e4bfd8a6a067449f839f044208a45fe4abd8c6e18cc55e4f5f88a22b5a7abc637155d3d5685895d30c6e2af27a7c6331711380e31b8a9e935f0cac19489ae973b380c4e149a786560ca44d349d1956627445ce8f498c6e573a739ce7313e53c860648f20999b0a7c666409d8da602725f5d4fb17d5179e35685e6817b4b8c05e40b9a5c602e2650c70519410b2e06d82ca811703240454f4585aa58fa787c0d91e1d2076068881c9c234b247084f3f8c02526a5d3c601174d2fee9648bfa802b16c400a4f318a5e4862347c07b0d1d365635a8d94917f21ec45f483d8d6e20f21aac52706a9053e364814e9e47015ca7c48a1a9f62282790c03b22f53c7e358947a858302141604f1581ae5852788c1bd2301236e7a888da9e1f108c8ab4ae59ea25502567cae5159d23867a888e095cb52fcb5884f115c9280e50184ed09ce27fa785c32d15d13c2637595a10d46200254dcae706522e4a4dfc9bf065a2a6a55bcab713a93c1e559832d13a13c1650395f314213c0e558832d139d3c0677e89cd1dff0cb45574efd86520cac4d649d99dfa2aec19689d89dfb0ca419589b89df327bc1958b7c9deb2e2419589fa9de750f46154ee1844a51b2474c8e91bdd3b7e95384a91f513b7676292489db72edc62f8bd114553b5e888848d12193b5662b8527140d3b4e174941f0b7d3b464eb8527176123a67108e6d11d238b2240c48117193b3e4fc8ecd8a463092763d44b18593b161d083991b4d3b0e3038cdc9d3b48f428e89171d2b12b425a8489024d2e3e15a832f23ea2e3a749c87b17fd3a4619f8ce2813f14bc996921903be02542c08539013d3a36510832d16093a2e573832d14093a1e6da922922362fa2742cb85065627da741ca2106562ec2740c64f219939fe32793dc9a9b353452f4e7d974e5264a4d4e11825e566c1158e10931705dc91f4985931646ec4c24e7b82ca399cb104e799bf627da5a6c709216d2d0e246855527a92cfe59f8b4d16852cfe27684e7167d37e666f8df90a463022739c51f13e939b64fc8529181d37e63758df89bdf37bc6084e6b8412059a734c0e31b092d3e35f86c1169d399e0b380fb02c9399621d866c895f181c2574e5f83aa211a72ec3a1009a12d2257c4af24ee049a72dc3212bfe0d226aed3811ab939660b98030988b13b42738c44969b138c5a647bb8f7609d4aff4e57a8a648fa72ac73905d5394e1e28e518286514c26a4e4f8a6e1bd2726c467040a0b64b0c4d4f88ce353a725d3e9203539069fc8c0c9c5338a46064c55a796315271fc85924392fde5fb8c2a9c7b4e84abc83fe9bfb35cc6fe89d69bdb37b44ca8329132538e60be942c9c6f4c1c3874e35966a14945974e3183ba076426a416f84461c3c02e816e9c5f270c2938b349c5b2df429489cc8ae31bac2b84e2b94c6149c4cb4e298a5227da713c48313a13896a0a943e8b3b52842ce4e2386820c82710cb2f0a52270a70fca5f0a52265a5d3c6cd174d3876a7d8485299a440409f890c9c33079c85f4e17965618dc54e4e1581be0a12709c53127d53846111860697f714d4566c12f23d612bc245870e93d72b3419689ea95932b0431b8bc885e30bc4564863717f5383e4fd8e0d8a46309a705c5310461382607e923e9c0b038c04c4e038a462cca09dc179027537fe06186651e9608ec34a84370be937f61968ab89bf7148c6114df783ea057a600c1fd1fea2bb48d24acb9596300431b8acc959718cc31d8aca9bdf14a44fd4de1844653eca0c80510b4a1b346f042e78642406c0ea82e69bdb0cb41958a309bcf1a4c82d8de69bd7)) (q (ReplayFast.packedGroup 6 0x193401042358072045c17b87050c8e384c0c69401046a474c254423586562d9c5024231927a06720c6c2271ee1045e01c818d022e08c411a85431b0e4eec25445438a8613c4a4084a90a3a4faa2a1c12927d6147425493bf24262b2211dcf57095108d6360823506560ca436b89b5104e13c427687fb2b1626bc094921311e635ca11acab709e213b423f8f03090a04a4aab921307264a146fe423185ca045e0c68039046208d408b823b277612a431a8543044e30aa2a1c4ed044e500211dc6c10dae20c43d0822727d6147411d84a8822f08d41188039031a1b04a078117170613b45be41178252089c9088393022e2ecc8584117a002045a11ac231031a00e43608543065608d44fa832b09da2d9c1138a048a871b0411a8b67044e584a11ac12924220e4c11392851d09045e27890b11e9e2e1446f8b6b127e045c2a84231844e1b0436b88270ff608c44798c2a84631b0401c9037031a13b45a08c0c831b00e4360818d0db220c43d082310a863bf411a93bb254e18dca409689135908d636c882f0fea1b0409493eb24221bcc378851d046a4a9c31b9481289226b40f390cb0b0a172c9e2454385ca08c61138231046a063211dd3b52d124eb211ac6d910621e847b489f72d1230aa118c227046200e481b818d0d8208ec2a19487254e18d411a93b48a8719ec01c423ba802302c2b884a8846300e43608b470dd6048436c882f0fea08c46158923013e08d69f68c22846340dc606418d8d8206347ab8231281e3c04953423185ca06361138652807300e411a818d046208ec2588543114618dca4784e315a5228e11a8039031a08ec25882310a8621744e88b55095121761958329135e138c4d845438252489caf7885d0a8618dc56484e915a5217619583292b1613a44d845438952279c274848b93e2148c60a423b831a00e411a823b02b2361c19484a905ca4eea11dc231031a00e436082350dae209c3ef812917f621744ca8223073e154474e9449216108c60c680390d8208d436b8827277e08ec24584b104622af45b38e2884632f4411844b183fa14cc09091a50a8606b2245c129114614c49d7423ba77e1b04944823a831b089c0c6423189c627c20c6c18d0d8208d436b88251f72209c3fd88f3295230d20c6c039046a1b4c323818d1eca0bdcaf8823104df1b9c6fc42318d821b5c4138a0d09c627c45e886351831063601c86c1168208ea01cc23504de08c4258848b007214a436086d710621e840c68e7f2cb6268a0c6ce7f137500e6118826f091612c401c86c1046a1b5c41887a1104e1dfc5588b6f031a596c53b418d8dce1bac68582c3031a09ca5b7ce7f15d52ac673f8a08891712c4558848b16ab1c1428e92d8896308c41378235096251245aa44b1956208c4137848b007208d425886c10dae209c3e58abd16aa18dc5648ad31a8a407a5aac6c11dfa42c255ed48f135e42c2558c26f00722ac43608b471c512ac6118826f0d824efc40f4231844e122c558823104de00e447442318a3a08c2558c26f091600e436082350dae209c5588ce921620cac22b8e7f14552ac65068f650d821b5c4138ab117a218d461182b518312ac65a389f6941b1b04a008ef9216109be245826f122f07f409091a5044e08ac173c09b015e4734864832084df122c0908917277e00e411a826f05ce49ec56c4917891614cc360823504622d1c73f8c348bbf177c36b448b846a00e42458917044e4eec36086d7104a3ee477e90b10c6e52044edd43b15a5245e1728227091700e4360848b277e0b949dd881f9e0242c2245c81f024200e436082350dae20947dc94fb044a087c5a38917091605a4191923f064e09e4902448b98560cd4245491792e64a02245d43b188653ac6344039846a122c01c41c58a6204a40fe935d0389122e36081290a6212d41c9928519ba122c2448dbd114704a466e86af0a6212d422787b31cf253ec4518ec51dc1228e9df8d7321611ece2988129259207f450681b3035a3b142a1c03f26f914fe95d8916807308d436086d7104e1f7c4ed8f0910ba04a4113882f0fea1d6ca7d822b203659b41118169156242c431b9481135a2b4c45181e7238e5454892930b0b0a00e4067853f0a860cc43d94ab18da6147490691eb13c617142e685cb0dea1c2c6ff93dd0c9a3f6242ec129044e0cac194885d136226d480d816924b214ec4d9852d2d6e2dba4edc9db103f08d440f86c10dae20947dc8f69282242c49da943b1831207e19586c10dae20947dc881f141e50ec7414a4ba9ca2c124edc6c1046a276c29a92c902521b5c4128fb905ca12cc5258393250a31bc91993811d1d292e36086d7104a3ee429a92c9025212cc770943b0199276e964945b206a0e64028848b0062087c17249d191d212a24d4cc0b09ce301a4cac99509e213a460b49959782139c5e2496f988e13a45ec47d581aa01a2229cddd17a90b9e0fe932d1c8108ee61584e7183108d6360823508a63dc411d82e70dae209c1138abd0faa25bc77f959492df2e5c55895e114951f564ed8f6113290b9e298812919ba47ac2458dbc8477114c7b884b10c8a1c14a0c85fd1bce088c113866704be08ec6e585e905cd12c6322870508c6182c1138f4109621f549fe82db25421f465aa8ce316c912c6322870508c6182c7a087d51a1a4ff47a590272c2e494a240c96f0901) (q (ReplayFast.packedGroup 6 0x1f3e79b8d0907be3ca23e4cf2b107a3c9468146799f423c4c3388f968cef19e479344c1862e228c1048bdb00a60ac419788c909822f9c602864f0d860bac319867708962d342cb81a1101d130646484c11826138460f44c1862e08245ed805309820a842cd888889830824029831717b60a842cd88c9145a320463382eb08f213842948109022a12843e787c90ffe1f4c7cf84c11949166eace8e650b2d13064c88709062e2f6c02986c318ce11e41508209044e339447483b30982406c6f285392a0e208c2cd48e9a0363794b3695070bea17248dc48c9862e2f6c7db8fe7103d228e18b934709ca30f44518be717f2193c2a08f3d1e72543c223856a914730f4272864f1e7a36bc7d18f349113193c79e483da69a0f4467f4369873e08ac4bd86f305d20da236cc6d9170d1ece3d98be317ae137c5fa481f862e082473d80528f671ecc8fc84e118e11ece88b8c568db34d1c61d46799a0a0f5479645df88f2411c8f445b9993a31f49268c628b0b1ae441f87ff072a16e4353922e8a9b4a948448e008a8714c425a92490e0a118caae92c12d82334a254c7a528e912964d6852315a9115e5c08523139908d64cd8521133108c60918f76821733846268523140903d629189f4813326742918a84807300e459c8231007203d40858099122e3882118c039046208d422b84a9094a4592118c0f50216026401c86d30462388436980f5013208c401c84a9094a1532254c2270131115e04c891701e9042e04c80f50072042c2548227089e380c5ce9164846b18cc59d410ba06e3dca04cc03901ea026411a8e21024203d40fe8039013208d4996810a846b113c5ce8e130f65042e7df8b2e813303d401c810b013208d458f832b0652271c55382f716c6291432782c728ad08d635e85a301323f2207ac03901ea150c28e8e351c5e115c29f81230469150e2a180f50072089c2a6ce0322c9150e07a80391e1212a611384a481eb00e407a8e351c5e048c9138457a8d22cd207ac0390132459407a803908ad12964d389be88af2c6419589c2821702648b240f585ca00e407a94fb044a087c085888905cf00b45e1423ba7ce2d12085cb3f0db6209c22b8b3681eb0484964853509660e4c01c86bd250a2cda04cc635166d00e604c810b01ea00e411d8e6d089e3b3a11dc12103fa0b9c9969273181d026601c823b0d821b5c41887a10132596c53340998072026456d423b8072026455d94fd047627648b2423b8476042a173d2c71ee5042e01c810b1d8e0b9a1d5ced50a4a14a451143698446278a173c6c100720b9c36b88310f42042c04c836929022b6c1d589f886d300e404c810b06d10eae0f390bf14cd0b9e085803901322aeca7e8368846b47ac71b40f5813200e417389d901ea28a411a85290a4631742278c8a846b4efc25440f5813200e417380f504690da64ec84a881eb276436086d710621e84413877f0ff64efc07a851d06d20eac25294e5057a2322252c9a10a5229d21d5c1292cb212d21b4c9b90a52148c574844f15fd0b9e173823b813208ea173c6c1046a1b5c41887a1013200e408582e714522c3464b81e7217e2a4a07ac6c101e90b9e4ec86c10dae209c3fd82e72a361474a2183691daa2f442928a2286d340bc2438ed285cf1b0436b88310f4218f47129689160d042e04c82e481eb1b5c414883c813f05f41934099844e00e404f82350d821b5c07a89f905ce303c736832b0c6233a46198369185a3d94612847b0756042c3828925124e20c43d088250f1a3ee419a93631d1e4edc15a8b5f17a610cc147854d031258f40b5846908c61c84179809921fe0e9c9fa9119195d0eae38286c10dae20c43d088251f72209c3e58039094a4fd42318bd286d31b042ef42e7846a00e404f80f513f20cac736916481eb089c4fc82e7125203d2173c6c10dae20c43d09689185903d62988129096633747628489044a0eaa04fc039046a1b0436b8827024220c43d088251f721f7c0c0809f1bc615bc0b48927124a05dc61280f5206e0b9c60786e908f60cd49b18e8f1f8215345af835301ae0a3c83840f58072027c11a86c10dae209c0908de302d205dc61287df0f96306c07a8f73181e49cc84942e78d821b5c29981fd104a3ee441687171d1e14e42cc94770e0a112c61c8679058e299a07ac53303fa1ecc60d8c0f09c603d204fc2e7007230b481b8c0f0a4a13b449486c10dae048441787f5013e4fb461242e78d8208d436b88251f7200e4616943b183508d601c8b86831b079c8b441178c0239f201cc2350072045c0c6823b0a865124360881e847707f409091a500920b9a11ac11700720634382823506d208ec6f085848ca71b34a0c85a5070a014411188c08b0b1b0436b88270ff64efc77e84a911e639e211dc039022e063411a85851c2638b411d4585822e063411a8f0086d314ac8cc85552742166426a938f2a0908d638281fd0a6604842cf95a32349063611386c1031a1b5c4128fb90072045c11a8ce906d2150c25494a91de9150e70988e886d3045c01c81fd255604846f191a5012a05cc10f8bc3111108d6360818d0dae20c43d088251f72209c3ef87cb022e191c3828f6505ee08d466f8543095218d49d68c23276e4d8c5e9861308c646dc1b4818309de36d22a1c6c10dae20947dc88270ff60cac2a18e851f3e277a2a1d3630c0a) (ReplayFast.packedGroup 6 0x3c9a013c2fd081e42ac08a8125062e017c31f81cd040a07cc166846d120e009caea822c88db16a40428cbf0176152a207c05f05fa0c5c30a8205041207cc175804d022a103c31f865f08da5632207c3170c7e0b5433f85a9010a085465f883b081e227230ac3170e0e18fc8558eb906ea0dc402681150cfe16a40428215197e2274434840f881e36aa236c46d12a10c7675183d91d4d0bf617e81cd063a26d20e6d4fb00be0c5c175804d022a02ec3408223044e1c3c30a81cc8d03017c18b95d10642495473d4679813a2f3217ec31705f90c667fe85d91b550bf618c85c90b8208ac11194fb00be227417e825b0cf208140f980c50cd2103c31346798632088c11585c129f6227430a822703991856175925f0d9e210c9e1431980be183c18c85ad0d8e0bacae886b302125134b3083211c460c9c0bf832f11924f7c249846b0c5e11143e48bbf178249345e245b997ba3ce22d4c6290c56021c05d42fda28e1bdc17cc38d0ba1019e13c832680bf017c033829f862e1c1c47e4067862e019c14f820503e646744dc42cda59a24ba14fc31700be1c1c75c85a885171a042368cec80cf0c5c02f870711fa0c5c17582fd062e0be45ed84e500be1c1c1b7832f06ea08140f9834b021201342dc94e3059a417c80c836d0516228419f893f251a19bc33e88a9086e0a7c033861514cd0a2e02f82f9062e1c1c1b785b9059a406a033d19f0516019c01988a2859b04540268707062e0dd4102836f17b64b34113821f0c8e08f439c8665275216bc4d0919b059a17ea2dcc33d20b90be618b82eb00be3d1416a82fd062e1c1c2dc867902960be233cc3170b530dc419e81cc860701347ff86b3128616a411642f984120d7c27282f906061d1c5968a9d13822ca45938e17065a362a2eec0c901a2352a2dcc05f022a1a148f085b90bba588485645dd85fa017c34682d5009a0db418b816504120eaa2dcc05f05aa0b448e6925487571394946436d8b961ffa17ec60300bd0a7e14f8cea85c70d7c19042cd8d5a1abcb298ba0847b191c16a88551b09019e069823d059a1e24033405f85c60c5c02f8fe717b5017e171805f0f660db436c8fe721fe0bf405780b101d2329c336867886db0b8c36c860f0b4a017c3d983ab062e010c7f3800b2d3a43fc111822706da02bc058832f0cda0bac2ee81090bf616e435d8c3b0d6a1b5441388290f962b6cb408f048db30c5c4814473a72631fc63284e118050b8e1718473062e1c245ed80530412207c150834305be02a40588cdb1b8e14ac2b6447380be11cc3d9859a88e70c5c17582e3062e11cc30786d9039a172c115822300be0eac08485dd139a1aac5f188f997ae1c6460146d98b8208ac11183172a921b3ca428843203511ce02f834b0da61b62171d347044e183c4da8225043e098447c881f05c642341d3847291f30c5c02f860f136a059c733834b0d9e253c4ca966111f24e4c36c48f99a5e3a5c7c18f9118a63db23ffca8d07591b7618b87ce8bbb04544d044c1a0b641741b743918efa16621b0d19f047a0a7e75883d51d69017e260829f00be0bf618b86d3014b3f9c5ed80a480bf1304ac3829f062e1b4c0218fe70016172c87f9081044e088c5ed8d99015202bc05680b1239a13944d1889d0ad600b40a489a11d9237c479c8d651e5a3cd402f8f2685c70c5c73d8d9e853f0c5c26086d305fa0a7c4dc8227062e0b8c5ed805305421ffc1b042fb85f6165a171c31713610a7e17e822b0446089c18b84c10da6172c2e0829f0412139447c86dd139a264488693bb28921af436a92a7104e0b8c2ee94fb07162272171c8050456088c11383170d5627ac9288bdd258622744888391080a0b8c30c499189821b4c272822b044e17242e085cb04460d8c28e89910bba14dc4d3d4fb1311264619786ab2af62b2c953920713d51b7626086d3053e0824272820505fa17242e5822b0446089c18b82b113220b7c8c480b50a3a227435e802d13421aac56592a70dba27aa47cc29f04120bf411585c90b96088caa486cf134e52140848115132a0cbc1b189cd0d5614dc47c8910939b0824235429f85fa089c18b84c10da6073414f8bdb00a626441508361969a165c16f82fb8a562d920e6ce7b039a0db214fc2fd0446130436983171cce08ac27289a102ca1704367829f1b3e0bec19785fb0c9a3eea14fc6cf04560c5c11185c102ce1394a4288431cce26842e485cb044e42344c883610d560a7c16f80a91a9226245ee8d2d1f2a35f47b58d9b1df50bf618b84c10da6561c17e89b9841202924dac20909ca166e18b8f3a85fb130418b816502ce399c02689b517b6014c40f82a105fa0c042cd89b9045a0b7c0178fff01de26fe08e8b4c9373561c10f89950be926d618b84c12b0e26c636980a488e713946bf84731eda1c7c395919508d63e5a4d3d549029634fa42bc275292911ce2728f6d1afe34bc8d0957f1f2e215c21b847293475524a42814d1a2126862ee8995acca0e2c80241cd82ca07349294361844e1b3ca42830505420d8416f8537015224424c8c60f044e3d6c06182a100a611ca481c70311fb5a7495848f991f2240c92688fc927f537c52c461599de34c430a8d24922f33cc1e88cf491d303440f648a3806e35b2444c85726fd20f621c859890474db4684459d8d621abc2ce47ff81de46423e9c0c31a2d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc4c19e879a980f0c5c5ed4ba585aa2e924d1c9a321612efe900855d177d150e91e8542980b03a4a5b40f188ca01cc0784bff971a29925fec083010e145a45fc87b117d2fd6231852b2b952f9e5b28cda97cb121c92e4be383fa15348d24513910a144a3e8c7d109c6499a5efc0cf18b12f6631d8aae907b20f42cf4bd58c9a54aa5e4d3791aa92f0e2d386410c5a363c37b47d18fa218cc60d4bbfa57e117499947d1a4ce138c60e42dfa5521f4416f4bb3abc2387a185c633196d0bfe17f830a974315aca7684470d2d2e5e5cb8b3a94db0e8c1cd888c94af295c2748a6c973f08249844b978c762a7a103c32d15ad07d60fa8207120d22fe45f8bfe84b309645bc4b9589de1dca5c9c63d153d2e3631e8a3296eb40c47144391862e14749dd8b4d0e1208245ed839100a52dbe31f865f0c0a00825b1c65f2986563410c8b6189b617d255bd65d2b190a4e55b82928d171a2c33e86aa96ab05542004b45abaa1c3a59fc3852c152cc67d981d309ad2cb619593b886d716b41b54ab79b2e2ef46cb8ab684d70ca4135944f29c92c9e08a812500612c6631d8b11857e09b24efc63b13bd2bc657888f2960f50b405f8fb293cb0c9caff89e495a7181434a4ac9a7e6435255ec52f02ea593a55dc52515a12ade15f8abe9563191c05782cf054e3612549c9fd0a4630a218cc6010631251e18b894693d727ac6184a8d98f63182542c6b10c4d29e631c8b3a94ef35048cd4a71a72e315a511c223141527464e88a68846b08d4291852914dd28365388a911506137c53c4a0b918e38fa4f5c4df183d278e5138a0b09be28524efc2bf102927664d88ade93a318ec519481b8c76206a48bccf707bf0f7c48b49cd84ae3dd24dcd0d10c6a45b238dc71b11e526d6a7d89728f1311741fd415d8f1205722d9c6290c5616cc20a49b18c7630f2003cd811abe32d46bc8d71000e354a4d7c39d024d247e0188413123d25be2d4808501762f7c018485d92de138c2778be48dbb1b4c36e885d09c63c1a4d1c6a10891268632f89918b5a524a4a8c63d15ad24fe9d98c3a914718f455746d98db2228c55f492fa85a02fc9f448a38db2228a05fc0bf04be57fa05ec1771cae02f240dc32910350686a2981a1247d240e8e68e5a840b081458a8639162119de33b940e91fb52f492948c982ee14bc24984130a311ffe06193828d0f1a1c3ff8ca491535714ae18c9a914f081c0b2485d90ba0ca4451c32b13792226a2995fc814302844448f6707ae3d72450cc0d0c7a2b42444c3dd07a63df241dc3bf1ca11ffe31c8c3c8f131e243ff8c6090474acc45347ff872a30da3c4c39518251d567d18bcc8e8f14ac9d346dd935e3c0a36cc32d06522772343c639186d19e63038edc8cef0cd4717465196620cd45bf45f99c5a0cd4710446d8a4e3082224c6b727210f2e0bf923e86eb2d842fa4371926e25344bf84df12bd0d7e0e38e468607031422e83c308010b9e0b882d085c70b8c31d863915b10b8e61a863d15b90b461a08322840b18ec31e8ca4804f0c5c01340a5801630fa013c205004e36640fd80a50242591a013c205004e0b4402190ff04460b8a168c205004e0b44021821f21fe0b8e05482d985ce2272168c205004e010c03a88fd015a1bc41ba4205a2c6081418b8bdb040a082417194fb05b20b441028709062e009c1b881651b4a45fc2ad859685c7081418b8bdb040a0c0c13a8281237214ac171831702ca074c1934303840a0c5c5ed8205062e39aca7d8205062e009c02683cb05420d7c16f80ef0892194408a816519b6133c1814449997e4adc38486d9064d0f2e0298204878f456434243758d9a08b495b8fff203a3b5c7d94205804e0814145c33d1d790816013902d062e0bac1458205004e0dd42d2804d0446089c954868086eb40c4102860f0cf20e9c102846b0db90a2e18b82eb206208142358317004e045409294fb1082243434086510426183ca58858b0ced08163838317004e081416a828b0da22e541af956285170c5c01385f905160dd41e382eb024a0454802821506410dd62fc82050e0e0c5c145837120620b4416a802706ea157c29b923b26d10a2e2fc802707960c5c102802729f617e406082eb009a1a1c08a828b0abe11b49f480bb101d0a2e2fc8687051619942244687862e009ca7d85f905d6013482e8441022a1b3442085fa8bf3081416c94fb062e21ec6e9446d8182111c2af93e9251e203a1bad38f05d50a2e102868d2b8e1a1c16a82d1062e0bac0269031022a11b48e682d90d1a44cc207828b1791081618b870706ea08141b781cf004e53ec43482eb02961d1c1e5870709aa17e4223855f2a9e466c7254747a26631b426a46d98b3e165c2ae95068d7715742ad87548d5b0dfc806458b8b1644bc30a468b91125432342c5ad0d034bb45e1803087bf0f7c1ec8ef68c2b185434083e107ba34aa340cd1907c63d9a33bc09d14b9009e8b180268c2b3db47cb83df1a5d009e81880268b73197cac68c5b2985152e1969164881f208c79d42cd859a3ae218ec2190bb61bda17ec31d19cd0a7e12f80af017e030c45041cd8ac616e202fc68b0ced009e013829f00bd029618b88fc80bf009c02f86d9062e029202fc0270db2183c02f83192baa009c36c831711fa010c87f90810446172c3788709113a3524272802d01ee16e479a8f2d07a2) (ReplayFast.packedGroup 6 0x414c55d4c9b804e00e2014c0290d01325e38086e0988b1b1ca2e4be38c7652ea4b6c2190ded1d562a48bc08e730c6ca59875512da1ce25ecc31b205d1b7e36386de86d708641b54bb7858e193c82c94a8957329645db8a51057e2ae2545cb01057a2a2a4f1ca0313c51fc63ad87f097ab19146ed49eb93d6304a5d2c21512552e76068806c96c703ec1c28942956f136426a848d202120861949402882b10546ce86608fdf53ec484466186be00e220ad4c304ae001a14ec60508c6085420a829c82f305e416844158e0a118c6a341518c0a20843678b62800f054465f804d00923cc40a88007174a0b9465f804300a2007455b41aba7da2ec20b7c45f120d05463228f4d000e182c10a808505ca45cc1cd81512b46119c22f953f14da350442a816e82a3001c30582e522e608540428a6d05ca001c3058645010a08548b9885907360c7c0a88661082a1bc434d915f0fde01740d544158c1645ccb27885882a31a44378964e800f2e74172865f207e06740038cbf009a01247984007a07e067465f804900a240fc5ce82e5033a32fc0268043030235bcae885ad2b1a554c01384db2cae10547a5954f0de2591c6ce8151043256fc25a86ab09ca2f74a7f8006973b40fc0ce853317392f4e2629006974b14cc38292d9173b32fc0fe8dcc92a325446154b9ba7e632fa5cac12303fa46925c9c4c7099e3ffa5c6c4cb098a3ffa25fc42f196624ea141d5a305063f72215c827104a1f7c7dc842a885f108441c43678e8a1eac25f842f2c060d9a5bcc03700d246840688e6284d70af413541a18a5606842cb81cb11a92d9e06190de96834c3c20a4b3986420a8472d4adb81d60b8255dc0bf02fe50b254acf5f15b929e622390fc94ef3a8c2178eaa94e304a4af7498d810a33b44c646df8bfe1b7a52cca59057a411252cca3d05862a52463c22b022a231c9724a5783ce535a4d4ce151b0916ae368950a895b2f645c4439d8a62369c303839d095915b66868f4b0ad91546322860b2a4e1544a8185aa84e71dfc139498f80a200c211bc0272ad208da1d0d2330741241e31f89070d2125be3678d229217242c10f898892c31b2c453c6ff0dc120663278af08eab531c61f45938c72164a20dd30f083504b629a812d076e566a2c2c6390b091d1e55d8ad68e2b1d5461e446d9b4226a207ace7301ea11b211bc1452202252c11b8d108aff295c27184ef14b1092e125857e80e3051488083c512c23444b4893671c6208dc2ad898f018a01c445346779c3656322fcc90714ed0e86a2d8123206e0e845f145b98b5a16e20e2d037038915c67ff80308a97311453845438a5e434c07b435fa2c6081a089c173022606b20e1c1c306be36e20e1c1bf038637ca169c2d310f512960bb852f23ca51d4009449d84ae396a230c7a321b510aead28bd525ed026604c8527284d060eb508be9030648a2105c49d1f91081e10580391586081a205cfbd0c9a54b2105c42b08c21ba437585b7004e0f3c1038225043e082c35e90a91f92209c41785a10d4e168c3fd87f51252249c6168b390b7e1a0460d897d28a215042738337067215fc2c0840b199d11862db8207041611844d1854b0d7a42a42528fc888c3081c2db842b08c233a2215c2070b5a5934af485ad044a087c65384131bd1081e2db820b0a86081c78085f9134638bc33b940f215215c4418842b15ad17e62db8f01041618f44a88b93114606344d6454ba2ee3b1a103d0310b6e082c2a593bb13461af48548fc9104e1a9c3e582070bf213b440c45f995a20cb44f74207840e27d22cdd4fb004e325cac684111bd5152e013895105c6228430284ed0b35150e4cb8e2b14662e342a5450b84ae54b43358e5a894b20947dc849d8c86473c12b850a88c34b34013860522a654843338d410682115e6b582d087230c5c16642818cca0f0c9d5420b841600e414083912152548c2308831270a1e8422b853900721ba431c8a7913f62e249db8b5f03be0ac42cb8e05221d1186140821f044a082c01c86432a463ef49c2864d0a721d1c4b743918502082c1c844578d7a32d47e4441f872a2e521c8d65500710a0614082e304163c044d186bd0722113c22b84a51c1e2e7419a8714872338b46368def0bf21c52140c20b00720a0478091650a3a4b6a140c20b007218fc3828d6f1e02228c5c990a9104a20c47dc87a117a6118424e84152b19082e1058317180e0bac13a828119823dd2105d03104160b8c1c88adb29f6009c384805304123a4464d439184160b8ca7d83911345082e9a894fb174a009c65b8adb134614745b385432aba107c72e8393041632fc5bc8ecf17362e7256dc6bd16823f2419685a315b52d9e7108b671cd932de24e8c9a974b009c65b8605174932de3188cc119364efa65ac5a1194d32be1588c0696f3155c5bc4c6584123192653c25723fa310caff802d02fd32967858a06993b0bacae88f7499370c5cae889e4859b18141664c978c0a2d8a640d41122c931feb4686da96831af45a089f898fb1ad48734c7b8b5a4972638c129242131b6568852913592fd63828bf4934318144d040f58a3e03d2550c52115413196319954698c702b46ef416f816605ba630d4fb198d316606c908290d353ec43440f797fa03da62bc4ed27e1314e29e8ad4881703642054c47ad7e02ec0b991fc98875934b5f8414986b)) (q (ReplayFast.packedGroup 6 0x3a6c02d80e31d4e109407780c7011e1c7439387210f561f1ca9a881305963a641bb88cd1d5d023e06f8e61037a038474d805b01c63a9c21280ef018e023c1658ead1d5e0be474c953514ba1ebc40942f985f2233252ec0df1cc2037467380ef001258da409c0e31d4e03744098ce6811f037c73080dd19ce038c75380ef018e1f0c3d788ff01c23a6c06e8ce701c63a9c058828f05123abc74c8623082e0ddc40940739d56023c039498f81c63a9c21280ef018e45044c74a5b830a38ca4c7c0ef2afd023e0718ea7084a03bc48587c30e42023c74d80e101ce059c6a8408f851e023a48fd61f15e20e5a485c0ef01c63a9c063845480e73aac0398d5101ba038406f8e9b052a339c73080e31d4e03bc06388ff80aa1f0c3df87211e22000c034429581de038c75382cb011f3abc2ec8eac80e7038c7538eab084a03bc063807900e6374402b81c71fc501ce03c80e31d4e3aac21280c7016202bc05480731cc203948828ce700aa0a547d396491c663a7c67380331d3603bc063957f0e3e1cac047444d99ce00cc02a8e9b00f2038c753842501de031c5ef845504ca1efc74c8fa72c9238cc18f8e9e852b03bc0718ea7018e436a039ceab037a01e40718ea7084a03bc0638fe303be03bc071805519ce01cc2cb88fe81df038c75380b1079e3aa41f183dd07ae339c7508ea31d5a039c06e80e506fe176474d8d511cc20f3475786710afa0a3c14a8eab037a401c07784c900ae374214ac0e31d4e3aa41f18ce701ce3a6c1eb8ea31d5a0f7475085d91d5e0a3c21383cf01ca39842be80dd1aa201e433880c7232e374402b81b9089907a66c4810188b23a92077c0e31d4e109403c80c70899038e06380ef01c603a46a88ce70066040475781e900d244e414a94e283d3040475780e919ce07a414a8ea8869f07d4756429587b63ab42ec8ea283d31c7c39580e919ce038c6a8803301da39840778e9b018e07a40dd81b71d3e023c71941e98e461dac38f872b0e3a1d440748ce701da39840718d5101de3a6c06382951b1206240f4808b069e3a6474f831f223638ca22cc181030a38cc07e8458852b03bc74d80e31aa203a467381011d5e0a543a3d0c50bd309841328d131d310a5638f872b01d2339c0718d5101de3a6c75285e91d460a541f583e529623a848c9806b04c209942db8f631d310a5675285e91d460404757829501fe178a2f4c71d0f56560214ac7230ed61c7c39581011d5e03a467380ed1cc2038c6a880ef1d3602b42f482950ade11a49ac8fe511d22f2c7198181058605fc8c9919912b63a822f4c5d929450a5675481011d5e03a407682951d5239840b28a5b099a15dc75542958bb22f042f486e314b6139c52e4217863e38ca080c1011d51059eabf8ce68203040475080ef1d360a3c0748ce700aa038c6a8803300f203b473080c707c258dc38e81671d5610cc0de873282cf03a40718d5101da39840808ea119ce00cc1f0963702ce38cc0c28f2082cf1c7c395871d01de3a6c0748ce700aa038c6a8803300f203b473080c702ce3c5474f808f811e099418f8e9882cf10c42168ea30d323a92080c0ef1d360a3c0748ce700aa038c6a8803300f203b473080c70e8e3a8c2188ea907b658dc38e87ab1e2a1ccc74f81bd036e06e47558e331ba203a40768167020202a410b84b7099e131c1da83771285085e08080e901da02b40548233060224041c282171ffe056c28682948e8f256c25b83e501620dfc80680ef1d360a3c32680e31aa201e40768e610e8e465c6e8890b085a3a942b39579286a13dc2aa85ad1c6611ac2f991270bfa506c6c4490b896e0dfc054816b01e62e344c7474781d2339c0768e611d5212dc0778e9b051e01540718d5100f2031c0568eab0aee10cc0de907129b206040c284f7166238ca069c7bf0eca034c2be81ed058e3322011d1f5004602e2135c7a12145046608c8747173e3534a4393bb0dce2f0c135824724411d1e8b193ba8233242c3a393471dd6247ca4393bb0a3a4b0cab49549043e04645f9491f86be247a485cbf7290e242c77587472776488c01c490b92161d1a5fbcd9d2775242e4859486978747dc9dd4b9fa8e22e0a48fc22717ed242e48f851d25864eec36594b3009a242a48fcc61277522fe0dd87328f0318ec93c92571f8912ce29a812f09651a2e3058bc322e5198e0b9806729e1185612782848b1705f448f44659a82454a173d333240210e401382e708ca22fa157c49d239e0abc5f54497800e530a1d3c6c30c9e1e020fac5cb074d06863828595092e07d47da8027034240ea0fac1f5092e162c5e644978e0a165437984970e0a181434d44978c2a1c1424b867f19b62e7c200840322e20dfc0288227075d1856b5585968b171c1424b8597079e162cb4e86148b170f3c38284970b2e5a7411585fd0b1518561e7868b074e18520fac1f5173e009a0fac5970cc607d2670d3bf22c9198e38285950c9a57f485e81152a0e3d0c19141f58072198c04281f48cc700e43318e5a8d170f3c1d3868a99bf1c84abf468b8bb21a2a669c4b907a654ec3d887d909e9333ea8896508ea71d9c3a987690e9203e47ac816d096e13dc2b14cc7918e0b9265bc37f22e532d60c28d6883ff07fc06248c7a4aa53ec18688c72ba132ce186896e918f495412e86412786009caa480fd10b2231a653c02d005e) (q (ReplayFast.packedGroup 6 0x39840a58dd11d4e339c8d0871d0e8a1e8c01a8e331eb212dc21742a58726054c1528dd103b605341fd8443099a15aa152cea71d5215f406c8153079e0a9417c8e3301fa075c75d844d02fd0be615282f91d4e3aa42be935907df3544180c00322cd0be6753815305f2339c75487690f5e54e475183ef1d590a960dc8ea71d52060415287670e563e1c6a8819f0ea638ca17cc13103be0b860328164859703642bc83670eca4a0a132d1671aa105ae14382bb05c23a6a0a9cea90252054c1658ea104ca339c1f0816b1152000c0138b9905f204841038bf913da079c73090e111a90be609481531d5230fc272416b82520b2c0a982651d423aa467383e109ca04646548027044e30fc5cc8acf164a0cd493c94191795054e1658ea1000605ac18082f91d4e054c217c56309ee339c8d0871d0f4624ec752843f287252f42b5430182d61b4c75482cb1d42000c25b91210dfe1c0c7f58ea707ba099467391a10e3a1c8c3d587450fb2581c27a8ea30afa13347308dd103a23d6410681991c6505ae36980031d560c0489086c90dfe05ac1a7c15319cd05ae7558ea902d615d42358ea682d73aa475584b705963a8401b83e1069e398427a814b0fae3744b57874502d50d3e2bb86a52c6d0c063698ea905963a841a78e61223e0c021a7c1550296339c6e883e109762f02180c2cb1d42000c2bb8cd31d463ff4752830119ce0f845ee84f71a3a44cc753430185963a840a68fd31ba23a9c25d83dd17810be621c94ed2872076c0b042cb82520d3a14ac04502c9099600181528467053467340739fee01cc8048e6102d73d640e58e3281df052c73040e3a2123542070c3db01bb4364abf40d382aa3982048c427084a3abc4488eaa811f539c7c34073897a207201ac1cb09ee143c49d8ea4802715f487296368007038c75380730026000c213842308423abc7518ea5098a132c3104003802603746a8808f1d42012c754809119ce037c73080e31d4e15f40708e9b0006418c3388eaf1d5a4a8c2e84003802612dc0478ea101ba354406f8e610122339c03980e31d4e02a400280351b12000c75780d31d4620746e884cf098e2d8a069c013096e03746a880df1cc203840488ce700e603bc06384cd0bb23744a5881b91b9d000e00280090006004c25b8ea901ba354406f8e6101c63a9c2be80e11d3601cc077828f059605ac3e18dd10f5e13341da8ea28027023c7508ea90122339c06e8d5101be39840718ea70afa038474d805500e603bc06380ad01520994751842300263abc14786710596003483187bf1ba2000c01a8f150e6608cc6c48e9f036e03ec1808e33070a250c286953c8027038c75382651d46108c06e8d51011e3a840258ea90122339c06f8e6101c23a6c03980ef01620a54b1b8b9d0006528c0698e9f16ca3f2c009852b0e0a167a069c05503763c54069429581c63a9c1328ea3084603746a8808f1d42012c754809119ce037c730857d01c23a6c03980c70e461c9c3b587c719923ab433780132c363a7a009c0a916ca56742e8850d002509960478ea101620dfc1e6810187ce3ab2047cea90122339c06e8d5101be39840718ea70afa038474d80ef011e2de439387c7052903760808ea1015202c403980af01ba398441a8e9b0122339c75480ef01c63a9cabf90c50e3a1c9c13082650f461f1c74c8fa5239a3abc30886232c3e3a92080c0a9016201cc05780dd1cc220d474d809119ce03bc862826104ca3a6402882f881bb024467380331d5201cc07780e31d4e15f4b1b871f0e4e1cac3e380ef01c63a9c06380ad0e7e023422a8d8908420402048cea900e603bc0718ea7018e02b406e80e51aa239842be80911d4210bc0c08189030a3624719845927d2113675284f70842118449d442f81ba35440718ea701223a8475480e51cc215f407780c71f0e1cbc398876b0f8e115405182a481230244751807301620dfc1f483cd17a63ab2048c0e31d4e108c0728e6101ba3544754807301de3c3c3e187c10f5e1ee4395873f1b12024400483b5056712f4144c14d1ba1024606e8d5101ca398439f8d89018e02b40468091030207a60c284f702cf4fa47194091818e02b439f808d26be07a2047c0dd19ce038c7538ea30846031c8d1407381c63a9c75580730aea3aa2039c0e31d4e3aac21280ef00e63a8c0478d510122398407280eb19ce3a6c01981671d4a11345ef82b320d5059e0728ce701d63a6c0b380e31d4e109407780c708aa1f0439585e91021085e0a58dd0812301e402d80e31d4e109407780c701223c4486d409182ce038c7538425131e339c0738e9b051a0a2474f8e9912161f043dc872b01223a941be926f042d024606380af0c464734130831f14b602420b3ceaf02ce3a6c0738ce701d6398402d80ef01c63a9c21786570e4a1f0c0778cde885f339c730807901c63a9c0778f1106ef1c74abf416780f2016c0718ea701de0a3c33882cb18b21f0c730872101ca059a047c0731d46016c75580ef01c63a9c07080df1d3639840478ea500fe0ddc757828f0ce231621bbcea506fa037c73080e11d360374673805b01c63a9c75580ef0c9a10bc1bb8ea0885f00dc21787c30f82381c3d487b90512247a1bbcea501be39840de80e11d36037467380e31d4e0ddc74c82890e250dde025827905f332fc2e58eac811f037c73081bd01c2) (ReplayFast.packedGroup 6 0x40098d510006011c04d82f700da3a8401a8ea7034a39840cf8e33036e15bc0c080d903d61da439091a119ce1db43e387af0eca0f742cb80371d460accb03403788aa109c2108eaf1d4a32e486393a11d3e3a643088778806b01b475080131aa20694730819f1c6606dc0008533030215bc001803519ce00dc06881eb0ed21c840348ead079e4bc4898928a806b004c6a880470002000c01a843707da026c17b846e806b3a8c0368ea11d52004c6a881a51cc2067c71981b7008e0604000800301360bdc13f856f00063a6c06b81eb0ed21ebca9d8eab087200d4237406d802635440d28e61033e38cc0db804703020004001806d01ba01cc045cfd719cd01ce2b780d103d61dac57685d704f20a0c74d8e9914ee569a036c0131aa20694730819f1c6606dc03d8181000215bc75380d903d61da43b687210f8e01b4751805b084641c40398ce705fa2e7422d82b922be3a6a039cea700da3a8c21180131aa2069473080010ade060406c8ea907ae03ba036c00300da0a64673406d802635440d28e61033e38cc0db80010ade060475380d903d61da43908533000601940368b9d1fc23d34916915f29620f9c155406d81163a9a009c18100e6339c0518e6100263a9c036808b87c63aa2009c0d31c66028c730807319ce004c750804f00023aa404180c9030215bc00180dd1d460f6cabf871f0e461cac3b581eb2a6606ec7558e9f0872141c3be8e9901163a6a06ec3e512b610dc6d4874b033a11ba069c0a301120004299936e814701cc0c081991c66085c0518ce701921ca493840a38ea244ea039c0d301463a9c00080131d4201cc0018ea9030215bc0ef859701ba3a8c1eb842301df0a24071c1b9250612f4008876481bb0fa48cb82948147004c750800307e605340aa829480e7032c0fe8e608027004c06480cb01a6339a009cea900e637440098233011b38cc000856f07c255fc391876b26b203ba009c0731ba206040468ea307a600ec0098232811b0664730808300760604000856f00060234394872f0f461dac0f580a3037a06ec7558e9f08861a64283878b1d4a4bbc204407380760604000856f00e612dc25e84bb1d463aac06e81991cc2453494140dd9c6603e40df8443000200ec0c0856f011a1ca439787510ed605b494184f7222a3982039c03b030249ac0c080010ade40243b58f59250638cc0cc8e60802755fc06491788003048400191670002054c0098ce7006b0fdc75640338eca0adc0f640139aa201e40008033086a004c7508153079e000c02a957f01921c7439087ab1d5a0fac7548ea32a763aac23886830d1a1a2433e8e9b1d5e0a3c2188737263606d425b8ba080673aa47568033029a339c0098ea11d4a0dec0008153079e0fac7518429006a3544abf80dd0e3a12dc25c87a31d56101c21c81db0ac900d6752815300020fac751842900263a840018033029a339c01b805500fe0f3c0408301030206940cf8e611c660344b1b9095036e1c7475587330872076c14380c480673a940008153079e000c6e88ead07d60fdc7548ea319ce12f401980dd04c900ce0098ea1006e054c1e781811e4235440d2819f1cc238cc2f59636802700040a983f11d5900067538ea9000215f4730814b1ba23a9c75480010afa39840098eab006a3a840a983cf00663a8c25e810107ea339c0398ff720123d64719850f1d4a037407141019ba23aa401981531d4e00042be8b551cc100ce0a98ea7006a3a840008ea90afa398408080131d56110c09b84b72871000601a8ea11d4e054c019814b1ba20004080c423020100060098eab00663aa400084b7097a3a8c2219438800300cc0098eab02a60f3c09b8ea3000206fc71980fd0332072c75d84f721e23a9209bc0131d56074401a8ea1009e3a9c0a9800306fe0fa42218ce729f603540628287253a38cc07e819921c2096401840019d523a9c0a983cf0002004438e81370faa339a09bc155006700d47508153006604da09accc51d3500463d58745076a004409a41379d4e398406c80131d56054c1e78ce702420c046a8957f00da059439381db0f8e1164b1c8ea480db0364abf871f0e5649c2009c0351d423aa47538153079e004c0c0806d1ba20534673816b1cc206f4a999023026e1da425c87211d4655fc1f38d5122be52c20b5c06d042d04dea99876b1fee0402036cea71d5200d47508153026e01b467341378026060475380351d42054c1e783e91d460b2c06940139d4e3aa401a8ea102a6004c730814b1ba20a94036c3cf00da04060808ea280db03540e3800106ce33e2009c0351d42054c00981df02ca00ce1fa8eac802706f475380d91d5215d401a8ea102a60f3c001814d19ce015403687250cde46cc6a88079006655fc009871d069605ac788406d837a03643e187c511fe1c843b5957f00da23a46a882b7211a3a6a01acea91d4e054c1e780351d5615d421282f91cc204dc6e8814d19ce0cde8d087270f8e20e209bc1bd01b210942ba84bb085e154c27b81371c6658c4b59413781fa11340bf845503aa1f0c7918e9f0e920cdc09b444d8302067c0478d50885f03643f587c508a90be675380351d56109475485750296374425d82f9038e38cc0e584f70aa605543f48ce70e42468217cc0351d563aa4753814b1ba25acc804872323420a960aa8ce6806b0a947308155054a)))) (q (q (ReplayFast.packedGroup 6 0xd7a099c5a72a4d03e61cf860122e50386463835e805319146ed8028806f21ec69d8038805317f411586450e0a00a407c85990a6200dc2d285cf01c2089c65383a88203392465a8e70806f00a407c93088053089c2fe8029006e15b432287051fb61a6a01bc101005253ec5b2878b0e0a03e484e4029a9f6156c2ae86450e0a17f42d286cd00521e3c33380370d2500a636694190b4a17f42ae86450e0a1d3c34d80e7292e00a4963950302b500a602885a5075252240144101804e1914305802081ff4f2434840f98c8a1c141ae85910b12068434b80e110ae089c8c2832081df18dc8b240e181c21c1473b40e18e0a03bc2d3867f0dee038430580270c8a39d412b86f505b614ac5f340efab1a169c32285cf01de00845ea92c481df563432285a70b9e1c1492592f881c70d041b940e1844657542d3822b0d0103760158e3881ab097ca3390f281a70f1436684dd0d621a02068c5111f65032e2d3964d044208a4aeb841300610326127833f0649028e23d842a812f16cc3ff91ce81234ca459c408d812a0a12045c64d266101ce195900080db19345f5406986520af419a933080b72e9ca7d85a5042621fc08b404fa4ba086a023c00b174d009618b802d004a00ac44e4041964e0baa01bc0af0546572201ac6030dc9004e1c3843d1ffa40340098ebb2d5e05fa009c387087a40347fe80870056006408284d70d0a405a000c00105d5000e7f383b08003000c00980371d42011c75180011ba203ec0208ea7029a339c03680351aa210942108081012e3aac752814b099a0e1c5f788fc808301040008dd1006e3a84754814d19ce0f8402d4041808e3a8c21b8041009e3ab40008dd1008e3a8c1e684c9200d013e020871d008e3a8c21b80011ba200dc7508ea90026000c1c38ea5029a052c67380271cc201541f080d11d5a459c8528f811aa219f474d8f211d5e0a3c5b581e1236901060238ea307d63ab2000c115006e3a84754800300020f3c1f0834e800304c40278e33037e01a41708ce7008239840238ea3006e3a8400980010ade000c03a83ed1d4e03648b38d51007606148a740698026000400180691d561634753815519ce01b41324069809e38cc75496b320121c8c152805b802601a2027c057006e3a84754804f1d5612ec0e3805b02aa339c0398ea7084a00d2039c01303960554673800109ee011c751856f000610dc0998287009a4ec47ef8d5100f255fc064871d253653647528433070e1874757405b809e04c40238ea30002000c2cb8165008254c2027c0830262015c0238ea3006e3a8400980030886075c75d93e9018a3a9427b828700fe013c73081650372010403a83ed1d4e108406c94c4809f00dc75080010ade16340aa8ea7097e339a023cea9006e3a841e980130006459c6a880471d4a013c6e8814d19ce3c84abf80e10e3a12e43d1814b1d564d7c73081db03d1013e0238ea50852000c00991671aa200dc750803b06f23aa41e980010ade12f48aa90f10f5a1ec427b87a720121f641cb8f5909ea38cc103814127d1011e001801322ce35440238ea707663aa4000856f00b6374425e804f14ee163473080732b6e38ca039d68f26b1016e75480371d420f4c009814d19ce55fc38e87ab2a763aac8d6808c809f000c00991671aa2011c7538ea9006e3a841e984bd22aa1ed4393957f19ce420475640479d5200dc75083d3000215bc21180cf006a115467387c3029a1ebca9c8dd0806f3aa400080370a56011c751804f00b63a942b385051d56165c53b84b90396052c71981c31ba203e4472404f808e3a8c75483d707b6022c7534047806e12ac027837f008e36f41d7405b8026000c01b91b31aa200042958ea90ade10a41be805b19ce05346e88155097a39841da81b90196038c3d89375030a40243b58e332c1e34a49f4833103aa3a7a02dc4290026000c01b91b31aa23aa4000957f01c21c9c25c87c71d5601cc2c38ea6806f3aa400980010ade000c01b8ea300b60244753951d1aa201e40518ea50852034c06a8ce72afe0324070871d0e4612dc25c84bd0ed63aac6e884390b1a076c73088fd26b238cc04180c51a760a1c45f8e9e81ab034c01b8ea301463a94214801301223a9ca8e8d511d5200042b783f3029a05546e88e61097a032c0718bc1030a466426a855d02cd034e01b8ea301223a9c75483db0115028e0488ea7006e3a8c7548fd719ce0f6c0488ea71fae339c1c08087002654746a880371d46013c754957f0e3a1c8c3a2876b0fb2028c24c83af0e1e03ec07e8dd11c6612f47ac40a39d52004c000856f2b0613cc6e884b901f6052c7558ebb0145024601b8ea31d52004c001842307ae02443e187bf0e42459c6a8957f19ce05340aa8dd11cc212f40dc8010812300dc7518ea907ae108c048807319cd028e71993591cc1024601b8ea31d520f5c211844b000215bc0a681551ba22d34730859f097a00340dc80d92c1a1c1414380110eca34a415d813480e700042b780d508a901a6abf83ee806f00dc0348ce6806f00dc75383e5086e013c00080030e960d742374037806e3544023806d9d520f8cabf87270f8e1c8c3b580c9002600042b78455084a109c2108eab1d5e3a9475d80870e8e38cc74d935901223982034c04f00060fa403a404781fe401c75640378006004c8b34035800215bc19b40139d52) (ReplayFast.packedGroup 6 0x20343b191c910c90f9e1d788dc87c340fc49843dd8a5e05dc91082250cc6094c4b9812725fe4c4494043db866a0f4e03d807f1e8e429c82043cb866a232a1dec61b0d3a1bb21dcc05d03610ed62d6964c8767442450b42d3ad7e190c12b82d28763193c5f143afa68e24c21c3c52710c90dce04c8207070e0dcc56b83af0a72346c62943af81320d7c1b98a9f0d821b5c4128fb91d1e2aba1b9c207070e0dcc330835f0b6e0e6498c9573225a23ec1d4c2570c86473c8fe8e5f0c550e6635884870912310a1c3c37302320e1c60594db166a2f149eb84ef104e0e5e3fd87cb093e1a9c2de438786e602641cb838715810e5e1cb839518ae1a9c27686db104e1fec2de43978cc2081c1af809906f10dce1af8397073202641d48aaf0cc2081c1af922306e62e021d4c39706be2e0a1b9c37315490e661af810716fe0e5e08386bd0dae20947dc8099070e2b5c4ed8a9e86f30abc568437382d247f2083c35f0cc2081c04c837317062abc0838b7d09da1b6c9118b810a7a2a821b9c207206e0dcc04c820706f20e1e103837d8cc20d7c1574379953e2b4419a84ed108a14e429e8dad15a90dce330809915ae2cd419a840a813302641b98b1b040d0dce04c86bd0c7a1b5c41387fb0b7e0e4ca2d409986fa0de404c837306520e1c4ea8e27139d0e1e1be837306522e0c1be837906e60ca45c886db023202645bf8483171e25f21bec35f04c20dee2db9569197e49521bcc2610b6e0de41bd830d2ad641421bdc09906f20dcc194837b0c7a2a042d0906d06e60ca45c18b7d27da2e021bdcd9d2d350de61af837306522e0c103835f16fa4fb433d8b8086e71af408c863d216102660c0832d0c7a268c08c9031065a18f410389a32152046431e882710621fec3d085bb0b4202641148be5284908a611490be813304645f2809886db0cbc5d2832086cf50441b2cdfd22c90d760428087016a02dc95a41438252050a0edc9fd1716079c6184143a422041c24281db06ba03040a184d50d5a135a0edd22724224b1c083901106ba076c0e88be086bb489c58d9037020e4844ab983ca869f041c013414f820e48e40a743378c8e0b544d48eb8820f1214083955684ab00bc32185b504aa0cc2083c10707321214a669037064623840e9910082ff05fc093d5b10061041e08381291c6240dc58d92c7244e049c26a81d3206248fa093c56920621ffa083c3e9020e073c0ec84a702c9041e1f4839929f6087c24294cd206e369c2578127006204fcaef815f020e5aa41b2831f25950cc631496990c590c0652989a5165a2a4217ec4910bde16aa17cc60508c90b86028804307f50b7e2e5927e859716b42ec84db0c4d003e2d6800f0c4617ea159c4e127990aaea61860e854b0a94091c2ab09c6048c60691d10556138c60742ab9836474460c812385660b2c2778bc1055603bc01487d10246089c16d86dd22c90b6e3848209180e014c15082de85970acc15580ef00521f4409189ff22ca0cb41138ae0856703bc01487d105660aac09182cb077a089c36e82cf8e123192165c4e305560b2c1138ca4859703bc01487d102460ef2159c0ef00520aac09187d10566138c504822715d60cb41de42b380523072155c1f901dd05669da8c2c81df0a9407786d30a9624dc2728a0d055600e43308c55044e08ac0ac80252bc206fc63942ab9b3a42a45018827065a1fec0ac88f3044e3152077c12301de089c152854b2d2a3152077c2a50246152c0778158854b04a481890bd0071048e09181b59b3a458c01c4123836a048c369826e82470aac0da8123054a1afc7679285072604a453e42a5836a0a9415585a30dce452a155c1b5091606d409184e309d20aac2918c09155a29c46fd42ab93de279c5388e78854b28442918c6a836b1b4c0da82a5089e11ca152c6e722ee06d40918027089e15fc5b68453043600a442e41b5889e048c1558e6d1c5200a46f7864f036a00a46f7851d007238846e482a51c3d06d62d2851d0d9e47fc29c8bfd036a00ac00c898885571b9c8bb8e6c854b07b463641b58c0237bc73685a5126a2ecc6364123824603d42278118824704649198123023206d408c8d9128b6511435e8393250a30aa0dac51f09ce48cc60a412381ea046428e8bc9024612d415284f103690a9635e8393250a04645fd8c2a85471d545f8429994560b1c4eb429599563f3a144ca5517960afc3f04287aba2215a13fd3472b59099651982c31491097e18d94d284b34b2425942338d8e325a114c3290c7a1dfc979951a82b71c1c322815b20a5033e9ed80ce84433764aa2421b858e0c2a10bc32106460bac10a817d009a2fca0fccd9d03f1032eaea80ca80d31b1403441ed8d82277a0e1c329038507166ce81c483d716c466541e98a422d220f0c53f0231075e025854c83ab1bc44a341cb9b3a12c20e3cbfd0a25070e31d91d8837f08ac511416180a20db20a4c7011b5240547db91350b3223f41fb8fed02c200640ed814883771694324822118ea1a020dbc227178d06d62738bc0834b53ec72c942c83330abc8e78ab1093906262fe85b8830b1b5c413882d0efe1c5c0b6c7fd0156529a0b5c39b25f5059e167861482b718fc0ce8007264e1a2a0aacdb71e263afc6978d7f1ea63a5c0c483b882a71ae4a02414186361b92067d6012b31023e067808e826f350456941359a02)) (q (ReplayFast.packedGroup 6 0x261128606800b366487f80a9015e02b405880c701d2039c0728f371dde003403782eb029a001413092e7042a473465f8cb7164d001600f8e711bea06e402b8f3b0afa35a4002818102024fa400984f71e66108400487670f821cd469482bb1fe100263dc872b080e0024b4540058372415c941800500761da479487491a4e5902006cf2f21fe03a479b842301ca39c40738eef018e3cec2be83d714aa0bac0a68df5097a00340dc80110065063e1a0817101c606b40d782770649053e38285331bae4afc9999201107a1aec2348e92826353ec1cf8dc2812f095c2c591fc80fb05dc003832680f30d3c0a140778a4e078c2a38580807b016402a8242803f00f49128131104a3ee400f8077007a1af412b8194803f22943bf801f00f201f41948269057a222a03bc077124d01fe1c9825880ef01dc04b803c80ef249c0a7892d124200f400f834b00721b3c03f807900fa16942fe8d8d00ee106c76c8d7704f2473203bc03d003e0d2c01c80771222521206ac6330f6d007e09888dd007a209c402801f01aa24848dd80e1124d035606a892c82b7232438740d5807a08ac1118227004e1b4c03b807900fa1c1c32291e102b61d0c0df860b0136063c0c980d51aad064e01481330a6d063e016870700ee05f406e88db05a21a3c19f8905120d01ee19e925510ae0c4c1b7401f91ba007c413807b031e00f41af819311a226044128fb904ae00f43608195a39e0cbc37c864d2b79064e113807a831f201403f807d0c3101ee45288270efe18ec0c7888a803f209c3bf88dd00f60984186801e80f7237441387fb032618e440291bb032a01dc03d807f00f255a41869549043e16ec2d086cf0d6606ec7218d61033e210a0ddc6cf289a386c0184195807a038445b4193904e1dfc0c9830d044e229400fc07900fa18ec0c7826d04e20ac4196885b003e331a0c9c77f00f201f444c8b19029e2604aa481092ad222d4699821f03260f1c4ab41938fbe1f2c03d807f0a06259c66089751b6240c44a0418f80f201f4588414f807a01fc03e913f215104c6854803c81970abc1034097a152472c8dd403d87ce0ef401e89310656025c440831b0196227c7db88b32392079c3b0879f267e258445d40cb807a025c498831b077a01ec19a80cb03be079c4598da9029222ac28e852b29a222c2065c3bd065624c403d807902624eda04bc3bd065600f403c807d0196025c0ef81e7112e053c3af8783038629a40148bff04e1053e49883bd065601ec03c814f111e14a4920414f926214c418d8148812f032c1de832b00f601e404b8193031e148c29481091126489c44740978ec21e7c065809711064edc1de41318f3240ec3ad8109031d032e1de82bd065601e403e8269012e24c4065831b02621e0c3ce965a826300d446940cb857a24c418d803d075e19bc16e83e100f24f3c6ac4097877a0cac01e893107c20ebc03b807b00f201f436580970cde0b0c0e182dd0f061e741a8832f062238ec183821703a5025e1de832b12620f8403c807d012e29a415e82690f0a1d847db8978812f4f6c498403d8376032c49883af00f601fc04b803d11da258c291814f181606543ae87590f221f7428184ff0a0234844a985390d461aa43648b1b09ae233c09882f4832b24c40dd803d012e0ebc476807b00f20cac06589630a4649020a7c9630a460ebc476832b00f601fc03c8195236d00f61f7814f012e0f9c291807b00f20cac01e81958fce1d8c0ca8109207624c201ec07b00fe46dc4988701007a14c4487414f92621c0404b80cb00f601fc03e83cb10161f941e983db07de148c8db8503029e0cac8948920829f24c438083af11c6053c47343ef819624521edc0cb122a00a432480cb012e24c438083cb10161f941e98803075e01ec03f8523236e140434f924b11c625241958633106d0f4e03d807f12d6148c8db850309fe25146618958879724c403f807d044e249c30c911f1309025e0dd83e100fe01f443983d30fc6202404b88790c3246ec43e802910e9025e1f081bb10e60f4c3f188090fca0f2c04b43d392621c0406583e110e201ec03f91b70a0621ac437814f8a62053a04bc3e110c2190c1d788630196213c9b182570c9a025a0ddc0cb07c20ebc03d807f0376218c4388f4707b61f8c43088090797032c49883e1044e0c4443a8c9d237621e20ddc0cb12620f841d7807b00fe06ec19588eb1e8e1f8c40483cb11e2473c4e6832f29660f4c45e43cb875e46ec11388ee8377149c0658931075e01ec03f8079037623ac9218f468377149c065893107c201ec03f807d2392079c3ac87610fba1e7c7a381bb044e0c444b38c9d225225aa0ddc3cb06a5032e1f381bb01960fba1c3c2570c860e1a1f7d65512590e1e8fe91cf0a120cbc96b862a81970e1c1de91c90ec6149c19581bb07d6032c49043eb8d6e45f21dec3e110c90e1e0dd86431262246c38095ea83770f841f381bb070e249c03f807d0c32202442694a91262246c7db88c2870f0e1c4938633077906ee1f389270376246c7b2892c837724c40dd86ff125906ee1f0838703760fac1dec86500fe01f419591c90ebe1d8c40483bc87d70f841c389310c6218d49ad8865121e244c49689212392137c30487f0837724c403b83eb0c6a24b4490860903750fae24689310d9201fc03e83eb0c36168435943eb87c2) (q (ReplayFast.packedGroup 6 0x201c42593d92cbd04e65e3813906e503ee27780fa839b11b44f541c79fda0fcc8b941c3800e1a2a0ddca9d13565a2456341418c12050205bc69b1cd20a12059c0b3016e15aa0dcc5f5088e57d2087c10f15c9067e9d381c6832b05f428d4193909a1c5c8b7416396360dca00ac0db084a0052079c0f306750586380831b0dbd05262d2896d0be504e67a6820681ff03fc34940038c8a00a47f38c050005048e36788c727860cf492a885305fd0446627864f18a104169e191b90e120414a8381f70221047612b96bf2c9a4f7c5a0410380120c3c00040fb89e2302a079c7950029007e00f907081df007cb2440a7803e4c4a052c01f21ad01ae00f873c809f007c0534015803e1cea000c04f0c02169400085f71e5e00541e7800b1a1201ac21d80a528ca3cccac087b50e4e03bc040957f1ad103be30080011e5e0f3c00a806b0876013c05294651e6656043d890090b4a07ac42c80f324b902962d29355032501ae2d28601000217dc0058400809f03bc000c0150b4a1b3c1e085ed29922d14300805b002a1b3c2d285ed29923fcc000893312690006035860107d234241e780150bda0004176805b27423ccc027839f1e763fcc1e283c10786169405280291b1a28348e694b11d96457c1088d6920e60dda052cf3b1fe61b3c2d294c9014a3bbca588293141a26fc92e40a5999a19b2035c601002a17b41e185a50d9e4d54ac88304809f17b430083cf0b4a16dc1f683e51fe63424ab793551e52568c6b4806b296224cc6e088f6802b016c30085a50d9e17cc66a80150472013c9d080a507ca3fccab793551b7e568c42992e719da2c4a027c5a50c0217cc32095d51b5631d4027897309b5029630085a50be64e8407d83e9014903ee30085a52ade173c42986ef19da1b7c61d40a58b4a18042f98ff30806263402788590206058a02dc0a50c02016c79d40f385da03cc08181051bea41d472440ef8c0216940f586cf2baa45cc42c944d05d5016e30085a50bee016c00582391e5e07ac1e786cf05da0a941ff84012baa0e6c1d1804f10b226240798103020a595c6fa8e4902723cca052c60100b602942d286cf078217b4a648f3b168a0a92052c5a50c021b3c2f98cd5002a002c0528f3b054a100caea8dab0746262426d40a587ca3cec8b982a480130c3cab381490012084ca7d80ef0d9e175435989890c0e4f8c05281490012176c10994fb0d9e17543598607131203bc0dc930f01f60cbc09182eb021204745e382271b3a24ba08ecbc1023a0a8c60186c30e35048e0a486771b56183a08ecbc10d7e048c5a38bd718fe2fb207dc6cf0012052410994fb0baa262436782eb23f60c8c6ce93e881df00240a480ef043e08942ea94fb12b903be175800929f601341098100801330fc6ce8027029206e407786cf29f64f8400480a505d62c6c0928115029a052c0b0890901f6088c0148995129e0b741448ee719e23b9477193cf085217748d140fb8292183c6b79013032a047437a40ef85d636740528027001211fc0268109178206e40a4812909ca04640e680ef044626d4a4240ef978e32fca1b82ab11f100260dc8149014a295401382eb044e01345e3860f043e1b3c9f0830501f653ec0ec803117e62424420838b0cee41e400485fb029a367433f867d149a0ab4a7181a101de067a0dcc1b9044e53ec39c86cb03720bac02681bb060a53ec10f830901f6076400080a514aa053495e8d9d17e6158c5ee93e91a0e47f4407933483773edc36581b929f6087c00581490baa0294175804d13122574130856317ba367468390c51eea09e46b341b98d96009c0dc88a705b906e605281b9178e295401382ed05d6013465f822d2206083c000896117960a24760821105221dc43bd8249049a23cc3fd8817076106e6a7d8919004e491c16e80a50512052436580a50456088c2e089891f6e158c5ee8eec833f2dec4f68e8918050656052802708fe18c43228bc7032a268c5e64195814a0d6c4f386cf2255052618782eb022a013458d80a502922f2c18a8d9d14aa009c0028f3b1a120654130821f033e3bbc16388d716f621044ae8b6c833f42348628d68832b0b741448eee82932c6c18782eb0d9e0c5479d8195043e089cb308f29129e563458d830f05d60134a7d8149054a05720cac30f1e760bac08a804d16361b3c18a94fb029221042728029220635bca2a41938d9e17dc6d985f0814b0c3c0524149987e084c16c40a58292029402f800b05d605349f041498292014485e81290d9e45220a4c6cf070a36ea052c0a529f60dfc495837f0056006ca7d830f205e1c3c1d640a5814a0e2492f40a5861e0292080c6810b4a08b2052c6cf014a44dc17e94fb05d6250c02686b1099223041098308814b040487f80b1014a0f32080c7cf02024f6c80385e11a22132489e902f05d6052c2cb83aa820304043e785d90d9e009c2ff90070ba61784a64935327c253ec0ec84c92cca3ff495e903f1caa2f64a3581191dd20bac55c804d197e18bc94687b31e0250da080c7cf0d9e183c2d285e1299236f2020c5af008103a616d802681cf307c609924d1861039611e8eb880df01bc1b740c796a24842054d0c9012101be143832080af40548408da92d3a43fc17d81488077064c96c401980320092019cf75042a1a02009c1bf04560092008ca8b17590036a5c94af1569) (ReplayFast.packedGroup 6 0x74c69f403b984600ec11380f9041604cc138420b80d6518450e8e0d22c904ce035802901ea459431b8c2481f3088c113892f05d62c1c0dd94fb0da601ac337946122ca5214b368ba706d209ba01dc03b0266082c10b8cb300d659b407c86bd0dae209c3bf882d0e2e02ac1138ad481f3089c51c863b00d603e45d38a6f046a4cf453d420b807604cc10582ed048659c4113800d048619bc35e86d300d61b5c41880f9174e1e841378b5f095a4592105c03b04ee082c64e427784ee040c58e42778d7a089c0c28ad482671af4004802702662d5c58e8227030a2a8a099c0270d7a090c1138133149e09d60c28a388267009c1218227001a1af403586d710621e845af8275156900ee01d8009004e04cc1218b568267009c004806b044e0624086cbad151604345ad403b842e04cc01d8c26826753ec61385a7044e00a490e81bf02660e4c53080f5215220c460487a12a3e30546d18b3313e609d455a968915f509d6b2d8b80842f3274069824304170c3c5ab406b84fe082c1958275175201ac069c317193901ae13a827f04160cac5d48027065a2bf40358391191901ae105832d04fe09d457e821f044a085c6478a87215220947dc882d0e2e209c40287cb0dd2322c1958ba919662d5c01386bd12ca53ec375830b0c9e4914339946305720b241978339084a14e4035832106461ef412381d32b3e186406986a712760a946ae849f0cf2313213ac20b06560cb410b94fb04fe09dc5818baf004e32cc5ae86c505120bac64e804d1eea3de46498275113a2f6c83c82cd18824e7c64a428984ee085c105832b062e2eba13bc20b065609fc1038289193a25bc13b8baa85130c3c103420b842e09fc50c8a1f040e082c65989d284170ca44d98217143e09fc50c8207215220947dc86e9041609dc50d420b8d7a082a10bc6c7042e0a248148a1c8513085c9a389d30da60a2414686e9051e0c4428589c5176e286a147c27f042e28649a389d3051a32746248a1a842f085c9a3827f06562ea436982890a162c745d586c5223e2eb40ecc64f03b21fdc479428d949e0cac4cd427f844e0a24146899b044e26cc13f8a1b0652274c013803b143a231c4e281ed2cda19346d5860116c10a36113827f065a0cac57f8ab5118e1904013828d160659b407c92fb174e2b8c1c9872d15dd00ee383803a851b0cb4195828c84ff089c13f828985120cb41958b03051b4d1c55a42899366287c194934713a509fe30882270456088c55d8b07290a009401c4277a152209c3fd88f304ee28641958cb3175109de308822704462c1ca42427195aa089c611426b918e089c135426d861a00243cd8ab1065e0d0c7de8d412a9509361268269118e09ae61a8ce884d30934a7d863104d2473c12b832f1f7a193431591d5071e2fba134d0a9104e1fec47986bd02b227e45c381e7216a501c85488270eb633ec892424da9f618f435e8d6f12a24efc4d688c71146079c1b690b48493081c5c240a9a19202a46c2424385da081c5c280d7866a0bb410380390d821b5c7de9385104a20c4326878d0f42035c1a8952d1ae5035e06b899f05320af4b2a89b681af0a3c21983350c220cac9db81bd01ae029c32e90a314c9029e3cb87ed00d6029c02c82f28347191c19391e105aa0a140d18317066d08f60148ddb1e9a279211cc1310011085ea6a800884230864add40ed81da2152107cc55151905be06080b102dd03ae075820c83eb190430092fb02d60b04536805d03d705cc86487ff10aa333a0f1c0bd05c9027678c808b03ea3c5c1e883d51e36420467e408b813a022c0dbc70106364d120a4ce7b0645022e004808a81b7193469a408b804e022c04e8b7311ae05240db8bc701b600ce83c903b06362c9c8908125022a16c43788ed70065036e4e58527162e1b1404e8bc10a82036c23f911f0a162f2c9cf8b7681b72f042a086b7162e1b1404e86c701b6078c5e5863921c619343278b7706d656ea0f1d11f013906de06d809d0bfe169463a808b11ae06dc1138223020106de04e80db0e2217fc363966d1b95052681f809c819f4cfc3d083ea8117022c1a5809d019e089c81f847e819f027418d80351796022c195832916461b1419a834b178e0bac09089ab0a16423c4f4408b96460cd4045809d17b20c6c52a8119006a2f2c16382951f9e09fcb39408b813a022c0a48bcb0282033c5e386351655052631c863b178e089c54e408b8dd20d2c04e86c7066a1b140db81e308fa2b2c2ff8289011605220f1c09d0282033c17841b7844e02743638bc70c7240a45e540db813a1b1c377922a812b024c04a91cf188e34ea04ecbcd0d7a06dc0f180db0dd6009c00480bd013a190411582230dae07ac194820f16e107ae06d81b7013a2f3401381eb0d7a1b5c00482230456078c32080bd0dd62b14107c2b5078e2f0204ec009036e078c5e68bc7013a0dcc31f8f4c83d7002401381b7055e078a0dbc0db179a009c004847f040e06da0f1cbcd0377009c004803881b700245e680db193504e632781d881b72f340dd80db0012027206dc1bb179a18fc0048138814b0a3406d80a481572f8c055947c8377009c5b58bcd14aa089c00481e3179600a40ce90a910621e840dd81eb217e0cd459481e7138107de00485b883d753940dd41e394aa42a40f1826b1061078e11380090d7a0cd40c28a9c83b3))))) (q (q (q (ReplayFast.packedGroup 6 0x5846258027011613a43284161844608ac0dd8641078d040632083c70631033e01386bd0116012c5be84ef0daa20b438b88270efe028c0dd81890376089c0138a49155e2e24055909f1e01028e025822b0376089c01382e92152209c416877f0e2e028c00680cf028229245578b89015659d478040cf8096088c11581bb0146003485488310f4220947dc86d3044e033c080819d00520584b2d81812d122b5a0b0ca9f1386386459a4101819e028c00690a910621e844128fb9105a1c5c413877f0096089c0dd822b04461af4099816102022f440c08a9f02da2cea0c0ce8f2cb614e42a189ac82031ba45af8b96819f42a441887a10096089c0dd86bd019e29a407cc1851465033e02586d3033a00a452089972d12298a051d0a90096089ca7d81bb0456088c35e86410b4e1b4c04580a30202033c534819d005203ec07c8a628203028c025822703761af4080814102c330440c28ad08283012c0c481ba8203028c854882d0eea209c3e5804b044e06ec01386410b4e022c27787730726173c18e818909ee022c16e82cb026604041224133857a0b1c56e410187260d82051c4f72152209c3e5804b037619042d3802701162df4a1884ef0ee6028c1c98b83149200a402581bb0c82169c2e790a9105a1dd4111822b29f6089c013808b05ba040418c814102c204cc15f95b282c30ad45594141856a2e8a099c2bf07be343a07cc82f0fea028c29e95151331033e85488251f7206145178e8f0a92040451b404b80d60dcc10381c5011601ac85488310f42209c3e5804b040e009c01c80cf083e0432067ca5f165e596c1bc404b80d6081c0259233011601ac0138b7d072a13bc1b9804b0d7a081c36a88270f9607f484c8b7f08f2128c084932c8097022c0358027001a012c5be84ef23da107a025c06b040e04bc0358373040e009c01c9035172a516c955823118021ac468a804b0c5a0974761406b804e2e140138b3701f2033c19a86c10dae20c43d088251f72022401c835100d64104086c0bd001903e6067832915b1033e0138039055e02261218b3680db090c85488310f421af44e38b1f0656291401c90b5217e548c553406b94b218fc7a68a4b151d015e2d3864118ea1bc48b987070052067c0be9453247e368c2b5403d8c82130c108403b8f92022a008c19326c50036008903f00ae00f4008800d185200ec01c806b04c201145d48b57066a18fc7a68c8312fa31a4a61865f235216b4366953f04ba136c9fb406b80d630a402b803b00720abc008406b807a30a402b803b00720034008804515f900f60068c2900ae00ec01c863f00223d341b9401f8dd60d3491b400d9852003402b803b00710036614803b001a290c3608057149e01b4035822704e90036614806d00d6169caea803b00ae004400f8b1d0d824d844168775044e003416e8ab50456088c122823f03da18ec032822f0c9a49d437b8dab089607d496a808b0b9604047fe8916803f01b4614806b007642a4413882d0efe1c5c00f822702da2a8a00fc06d058e30a485488310f4220b43ba803d104a3ee435e801103020cd49b18e8f16be0d5c32a86570dd206f493a8579003d01b6035803b00ae30a45d6822716020ca4086406b8076015c614801100d62eb45348b5b0d821b5c41887a12cb60abc580406b8076015c036806b001901b601d8089019e30a431c80110d7a01b440a40cf80ae2e045998c2906e61af431c88150cae1b5c41887a1104a3ee493a84270ade00440c083351d1e56bc1ab81bd115a007e06c801e811300ec02b8c2917522d5c9b088310f4201aca528b5e80d700441578057a2c60042022c1c3033900ee6ce8010806b1934add401181f2308c09980110d8e18340998011193e03d49a3806b13e629845c08c271842079c0674011807630a404580f900d62f6418d8011008a1384275803518d236a46414035863600d40458395063608cc08c8c870c72400a022c31b17b2009c04580f900d629bc6268b7d0d6e1b1c01a8c9718a20464605863908a24542008c31b17b2009c04580f9002231345be8a010d6e1b1c01a8c9718a2164c605401193e6022c008831b17b2009c07c806b0a52011404480570a520e549db83970f3102260048b32808b002459985290116004418d8bd9004e03e4035804500af015c8908481100232745d540578dfe16145d6404583be14a4045831b03ce0cd42c28045224236a437f8c86808b022c1ca831b004e002478e8f272192011473d401186362f64013800901f201ac50c8b571752042c19a801103be079c64180571b5239ec78e4011804e2ea40048b570636022ca0993b70a721e643ad87cb207a0acc0cb8191094231a4044816908ee1b2472284d7029639ba006c00d002104ce01d8c2881f3089c01d8c2904be03e401d8c271852009c00680f905ba022c2ff816108d658cc78640f980760504614403b807616dc10380f902230c3c64e40f98076081c85488310f42209c3fd8cb301f223cc57f8a1b151208a45d540f98076081c854800929f61af403580f9004204445dd8e0f2d29044601d8207215220b438b8827196601ac50d8a891756324431c84fd2b2a2c6c08840218c8e18147a080210cca1eea07cc03b040e32cc035813303a6286c64281e7052e0cbc07c41d3807601ac07a9694826701ac5d594252d2903e601d82070646) (ReplayFast.packedGroup 6 0x16dc67490a9104e1fec08880e10b761b4c2db8ce9215220b438b8827007e168435085a3125230e45c38bd113f204140118a67001a13f486182b50c9a08bc9c48c1a820b02e493940e1807e038413d925481c342a441387fb014a044407085b719d21f2c01f88f30b76168435392550d9e04e4359827910ae041461684ed0e82128209cc51d23720462088c0a518221af48548829007e04e45618c0e814b02946ce803f2152209c3fd88f30b6e303c0b18c0b1eca04420b1c163014a2df46ce89ef06561af42db856f049a2d2a052cd9d013a0f3c01f821f044a42a441387fb11e6058c337816d02fe02940c2886727da025c00641858ade42a441385b7065609a45e840a593f22494052417f82da149401f8163043e089446f809d2152209c3e5817e82db36740b6417fa17a058408488d882db42a441387fb007e23cc0bf89f902da27d20bfd0a9104e1fec01f821f044a02744798529030a3d940bf800d12520ad40b08c1a830b14a404e90a9104e1f2c48e90bd02c20424af98c1682ff00fc0b6cf650b6e0442052c32b10621e8441787f509da079ca8a8a5706a60d6421281c90149058e383803f05aa4b343239549061a564c3cd8363034e09b20b0c145129500fe01f837b06bd04ce65e800c820f1484006408f85c6459203ec00d0a7a2ee201fc107007e081c85488310f4201f404785b7061e2c6cae88b7d06420cbc45089a318da539470f4107807e081c85488310f42209c3fd807d16362df44798a0715d208a453a403f811e01f42db8107007e16dc08c88a122c9041e0b18099a06e07f4919945b03ae2e5203ec08f0b6e01f46ce866106e602f429992db001a0b8c29089a280fb023c2db8207061e0bac0928cbf13ca0c84197807d0c620b8c6ed824c80fb023c24c90a9104e02643fd951b0b7e147408c8e1f25b601f204cc7fb11e616dc9df8e6d2a35023e0478d9d1e01023e10383730b6e00fe09081fd0396469401f815f009208b4ad18b930b2d01f62db82e300fa2abc047856f013101f6099807d0b8e126c63e408f8b6e0b8c1ca8b89155e3ef415f90a90d7a459432a9275104e14a4047827280fb04cc1a8405d8736169caea864104461c3c02e8abd066207ac536404580fa011207fc6b5066a49e45d380ff044e547c51a40ff8d6a0cd493c8227146d015e3208dab0dee104412d805701fd03ee176803902320bb4a7d80fb0ab2262a07dc17723064884252825b0f49012e0258071828a0c3c61f800b02c9012e025806d061e0024a7d807080db01b402581450da2041c0b093e1051647ec6ba820d01f62adc2f08f3a82c30c3c025410d908241b40bf406d8096051436891f3090a074422793ee8097077c083804b0412081c036404b820e012c1038b372062090a025c107040e05844bb804b021a092418b81f30d9a0f140c4967b09aa0f2478f8e551a3e440a0b0c1df020e012c0868249062e05840f9811902da0f140c2818982960baa0c2c6cd09b203ec26a87d31e3d05b636086d5105e1fd42c092290a720034025848d27a905861038b36821b081c0ef834b00d9041e0ef81fd206e07ec6ce816d0096041c01c8161021905b60fd8d9d009607f40838039206e077c0c4823b0d820614177816c830b061401c418983f6367402581fd020e00e481b81df0db620c43d0816d030b0ca4157818195362c149f681e3001905b61a98359065e548c52c8007064105865be86bd0e9a2ec207dc0fb011644041e28dc482ab0cbc98f95e682831a1c49f8ca304ae47f410f82250b1502e62978177244247d463080b9049e0f742ab87a5285634ea09fc6311e9a1a1a080c31700dd03e6308803901f2248c32786b5112a481c36d85390a7a0cbc413800d091a36b44fb8f4915b20c8c112817d121903e62769031181903ce32794511831033e58d8c5e803f3264854882f0fea31e435f898305da5af44be9451241e408414d801f0cb20364b3b80f2814f1aac1fd808a8147364404ec009000901d6358895c80bf04fc2688570800b012c0dd81890096001402f81bb0456088c013808b020202740518075014d02ae15a800c814f089c55740758d7a1b5c4168775044e0b7452482bf00e9028e045804b004e06ec002805f013a028c35e81848147022c02580270376001402f809d29f608ac11181010b96384411380a31bda28bc4c9818d073a28ea051c22705ba0b1c03a8777106242a204ec22b0446040411382dd0b96384430886bd14d21b5c416882510621dd47dc878d0f422e2403a82b7057a0b1455489bb066a3a3c9b193b7086619740de80a680eb172c8cf824480bf001402581bb29f6089c01386d303ee1af436b882d104a20c43ba8fb90f42017c03a8b890456088c8b98641004e0b744d7808b013a0af4a7290bf048a08fc19781df00ca08bc761870b08d61bd4786853507c64f3c0aa409d8b4e2aa49b1864d0dee316c6d540758116012c01381bb000a07dc8b994fb0c82540c387805f044e08ac11186bd0dae0b744d78075030a0b1c761846b152a3c3203ac82d0e2e209c3bf8aaf22e602ac78081732071017e1138a4914d21af407c40058146012c0dd805f0456022c8b98005225e103a02fc04b0376028c111822b0116172c08080751fda017a03ac04b037608ac11181010b96089c013814105ba033c051808b0f925a7403a90c9013a)) (q (ReplayFast.packedGroup 6 0x3746f2807b009d014e08c80230d6a014c85488270f6e0a2c6fe40538232008ca7d91651d1a0cb4586807f001a123406e86cd043a05ec0278097161d013e366809d078a41e42468605167e59b4a65870d07fa199c6a0403780164efa012cbf50139007e00581b50046007c01b93bf004900de0918dfc804b0a9496980231c51007e152800b036a008c01c8b4f06961b5441387cb003e0464670802180463a347458021065a028c57940218046120c507401f80b60a940118b4f0daa20b43ba8039002b207c603806505620912005c023186606d40058015003e027401190a9104e008401c8b1b019d008601189870e12014c1048317180e42ac19f8ce3050e3dd200fc00b215220947dc882d0e2e1af40da805b28c60c2c319948b248a086c16482b9084a072400f833b059e090a00fd0a9105a1dd4027401580160274a7d8020801706d401180150c8e002c4bb801f00d600e438382d50c0a454ca908d4f016e117c154803708ae031200fc023144250440ac9165065630d45d8400b803e149c00a90a9104a3ee441486bd004a30d4005800d2b4a4b84a0482b5065e184c5a5832b1d7a2dfa005c0cb002a007c01282ed0a4e42a441787f500b601b4197832110ae002c152805900ee1504a28920f2a2a196c32c81e500a9002e190824f04a60c8c0be817b29f642a441787f500461b4c58d86d11d6612348368145120204dc005900b0bce17bc04588a90a72092a036c015004a25f402c806d00e1032e00a8025215220947dc864d1f7a5144ad2832f001a016483685e51d6501660118c18804b00e4966802300d6191c0da80250c9a466c22f84671c0a21ec0b38220804b00e43838fbd065e040200fc015036a008c43b801f00d600e430291532a425044225864d0cce493c17c8e53141d007e0da93ad036a00540118c81215220bc3fa86bd0046007c9c291ff0c9a009458d8a04804b0cbc01184ed2a4a160c1a689d6803f008c43b85390a8214f4507800d20f2027469e8225078a48540864015a15220947dc86bd036a016c00a802505da007c2a294630616491410d854705920ae402ad0a9105a1dd419d804f8f26013c02c80550481007e0da8015004a42a4413802301961264276801f019f33a476d401f804628ac29386bd04d62d2c145801e819700540da8023019e009685488251f72008c01c8025001a56943278a2b00fe40c462f4025812e008c85480391456209c8188c5f130e1f2c35e8ce9044a087c5a58973014631e4012890c8147149c2a08475031657ca00ad0a9104a3ee441687170d7a008c02d897119324374a31830b2916491416482b9084a03bc3df801500d60f3c22a4015a15220947dc946300b60c2c15c802312e21af492281c9105a1c5ca4580150f2a086c176833a812f008c07c80f280b7025c113805a80ff13b436d882f0fea209c3ef87cb0305016e02d80a309da1b6c4138825105e1f2c3ef8fb90fea01fc006853d1d0e2fa48158d372b4a48a44228757038210b414d80d9110e013a03fc05b012e01fc2b7899705ca2af4aea815a814701fc4cb80970146297a03fc09d012e032c37480d700fe297a06bd0a9104e1f2c06b809701962744305882300b6149c276911d037e00b40be80dd22e60e4c9328109027a038638790ab02fa04ec91f40d780b6003406589d11046025c2a893ed14bd032e065832d1465032e02d852722c901fe04e805b0ade028c715822722ca208c2a889d080b7008c04e805b00fe00e40658a51151e291406b8335127a29a4157802314a21ad451e83a124f229cc07d81068197016c03f8a63013a00a45348a71007219041118227019628c45178117007a4bec0e58c6d072603fa065c09d005229a453880390c824bec31d8039044e027402e8e1f1bda1ad45208a4904ca501203fc09d0032025c113822b044653ec5058a69007e28ec81881190d6a42a4414968122c6267201fc01914160c5c01f80e880b7008c6ce830f00fe40c4aa4810900b6226c4cf8a73046e14a438c8a7e80b70c3c02d809c814b00a4074407f804601fc53240978046299203fcd9d013a089c6f68a6314e200a44e88e1f22c900fe0148019113a014c6038859077e20ec150946b2c2e1e22011c03f2062008a01fd0a9104e1fec47980a5007242a441387fb004616dc01f8143054a025c31c8b8700fe27e419585bb2ab21b3c2d08ecd044a087c4d3407f804616dc01f8143014a306c35f8097004600fc03f9286814b008c2db86d3007e050c04b866f0c86095c0528b7f0196305c85488310e160d548c589f0819700fc04b86bd01c2032a052c03f00461afc052853101c2081c1d49223073215cc98c940b04aa046c44240e18cde00fc321802306ba14c412b939923fa03841cc817328162422070c02307064a1c1c99248814b00fc321866f00461b4c8e7870b23fa0cbc9ad918b01ea05a4a68800c812f029420a8023014a025c09a8b88814b02941034097812e0d2c01c80a59636008a04bc34b004616dc01f81430c86095c8e791fd065e4e147de864d2c5a475431586b1014a038404b800d25c2533a04bd4fb281a025a070cc1d12fa30ba052c53110bd008e011820706fa00fa011c02302221af401f8643215220947dc88270fbe473c12b91fd065e05a47de93850c9a14e4b16862b080a46dc006838702fa089407b4023814a) (q (ReplayFast.packedGroup 6 0x1438a410d800a0572085c00513b1041e0028686820b00141024103800a1e1a07fc005052503ee002969681f30014b5640f7800a328a07ac0052a2503ce002947281e30014a2f40ef800a15ea071c00513710386002893281bb00144bf40d9800a257a06bc0051299034e0028bb4819f00145de40cd800a304a065c005167902f60028ade816f001460f40ab800a2e2a052c0051879028e0028c30813f00144fe409d800a289a04bc0051459023e00289bc81130014590407f800a2a4203ec005162901de0028b0a80e3001455f406d800a2aaa035c00516d1019600289dc80bb0014535405b800a2be202cc0051505015e0028a3e80ab00145234053800a2852027c0051391012e0028c66808f001461d4043800a2c543278b12807f434c0064037890e0032016c0bb05a50096175830f11a9008e111892b004300b40df8d6e803f55243838d5a8033169caea81bf0e0e182c3a1816f2bee05e40624015964e057a005c63f053a08f2002c00b000a008c00c806b00422dbc00f85ad0da6005401286cd078a2d0c01b803f271219a43358bbf0a66396ca7d8cbf0f4a3732012c021003e072c00ac00b004600640128b750016006400f8005004601ac0108b6f004a16b4b368015292203a2012c02301110056005801f000a008c00c806b00422dbc171801500460d9200ac00b004600640108025169e1b5c4168775002a016a012c00b003e0014011801900d600845b7966d29f635bc17185ad0da60f145a1895527122794b05866b22ca32fc30f8dfd00860b848dc87090f1216447ad80e28043007c0058023003201ac00285ad00421b344d082e3004a012c359848d01a500968b18024807f440c2ed87da806f0f142d6899129221674644402580420064005802300d640dc08c801f000a2684171916500462a6c0c080bd065206ac00640218016006400f802100462d3c0128037007e31bc06686d7225602aa01fc01f001600940108535025e2b240b4805912fa2a94197803da3ea003201bc00b00420094002802302563bca012c01f0016001400c803705c600840119411004a4592010c01f0046002c00c80050da6046410786db104e1f2c01b82e3007a0d2c9698021003e002c0028019006e0b8c8b1803d80461b4c10786db02322d3c01e92a7153602f49ce800d1aba2a5a01ec0231bfa4b4a01bc0230b36125c044401f9586001200cc03d0016006400f82e3006e00fc023404b80460d9a023c0231b3a37f4a088c191b1630aa01fc8c7000900de01e801f003203a4005801f004600f417180050b5a1b3c85488270d6a36746fe80371a8638a43db4037804637f473c808e803f00640058005003e2dbc04e401f8d9e16b4359958d080a11dc85488270fbe008c00f8d43001a3bcc01b401f8d9e16b4359863f08ee42a408c801f007e181404e403fab1a16b436786b30a22530caa8832320ee574201ec0050b5a00e6367811c803f20947dc88270fbe008c0068d5d09f6101400f91a8806f357427d401f8c9a4a7a00cc04b0017002c00286410da60274113897b25f6040c00f8019006e01743858e4e806f088c00295d50456190404e816b1bd100660028641013a05ac113801f0b5a0cc412d95d50456088c08180310016006401e95d50c8205ac97d860104460b7402e810f279e227417480f1006e37dc18140378c824bec30095d5038e0fa44448374803f08ac00295d50c8202740b58223006218043428103007a244400f85e3013e188c0be95e50372065200fc09d000a08acaea864102d6088c0188103007a4bec300800b0bea0fa400c80052baa2444113805b05ba52c417480e08017001432095d50b5a17f4a0c94c30cbe563463a8215070200c4005809d020605442cd80568017197cb514005807240c400582270016011c01c801f009e1af436b88270f96027401f82a5044653ec00282e5194a00dc1c988590ee60374006403785ca32949e782230c02046497d86ef062e42ac6b4829f02123b2c38c826715e9001600f805b05ca001401b404f813a42a44128fb90d7a007c00282e50072002c023834b00b600dc01f804f2bc24914a31832f00fa3d4406e86012cda0c8438791cd07825812027d0a9104e1f2c027832d15d62c240518af6809f28945048483142500fe08b8213174d001600f82e50072011c0058645000a478429b94fb007d011e081800a807f03740df401f803e00e601c800a806f512401b91648073040c01c401f8016027401f852b1982172400f85552332011c71e920a803f002c00f80a4807f1af402d800b036a007c0278029289242c401f89fb065a2b7201fc00d0d7a016c00581b5003e013c014809d289242c4854803f065a5404af0864d1e7e0ad4508403f8016007c04e822b044632bc18588b9007d013e111822b013a00a401b867925764b3c433403798da37bcaf08e6c803f089c005c037003e002c0da844f00464efc73c9164806f007c00581b5004b008c8188dfc803f008c0da800b004a42a400f805b006e013c04e8e8b16861b340068aa10a72394c598901a804b00dc00f800b036a016c029916500b606d4005801f006e013c011810b0a5228a44db95e1004a28aa029c04f00462b9c62e91652bc2042c0128c5e809f008c08c804f1d164592027c1190046014c5108877145226dcaf09165145637f438393ed001a) (ReplayFast.packedGroup 6 0xf60b380e4805b0c8c00a803d0106458c8fe804705ee0774ace802d29f6019c35786b1064e48fc1298075231e29e4031816716ce05bc7784067802a00f404185330cc6019a041c1dd22c653ec29994750ede0edc100858d247e34ec22180a680cf458c01e81dd0fde48fa01ec03d206a00540fe8067002a458c29981af035a0424041923f002a089c09a802d05ee00140408327008e091c2d18087100e1f340f480cc810f059c30b4083802a019ca7d8227021a020c1a2845d0b2d020e0339163247d019e00a81f1002a14cc03381ae807b47f40238327005a005417b8227007a123c0b38005008e168c07182470c2e202442680a5074e02da01ec01529f60c9c12982790a660ee2016c01529f614cc19182250cc60c9c093824f026e0564006815103ba1e94a1587f2802b00b409c8015005a046c09c811f019210740a1803d02b605640598174807b00f401681390236047c064841d2786020c04393a1266e21ec0a8843f028a00fc35786b1024e4c742fd403d805a00f208fc02d023604e438586f50646020c016811b027205b4129827d035e06c446a81cf02ee056c0ac9113026e04bc08f41778d9e4c3ca4e8417007e047e08f900482db04e41934083805a04e48fe402d805a0054052802d0106028c023864f044e001429e8327048e479c8324083a3fa00b60518d9d02ee05cc0b48083044a05b4157802d239d05b629e8047019605e442487df291a14ec0b641798a7a527c052417782d202c40b180a3015605dc6ce80ca82ef0cd4a7594d102d905d609b812f044a049a0a2c11b019210740a18159179e00320a1c0f90286003200ac01506450236046854e8287050c0a288c482df029405582c700b905b605b9037019903d631880f5044e414a0adc1390236056a07ec2eb044e03f4002824704ae206402340fdabfe0c9c07e958882cf193c052408b81163cda0b1c51f0145022e1ec808a82c313dc29b415f89ee15a20aec4f70831003628a800c82b7145c00641598a3200320abc41100190556209800c82a3103400641478aae00320a2c55f0019050e2b0800c82831554006413f82fa003209cc177001904de249800c825f1254006411b8a5e0032080c52d001903e6246800c812b01d40a34033a9f600ca020c5b100810206040809481e707bc0c740efa9f60b9a076c5250bbd03ae4f0959e803302f402e8799003202ac073c123217d006600c802681bf1c1c0138e4d020259b4140887a81b70cb435c805d127202aa05cc0b70d72029405e96810f9a03a485594e9014502a608d844f01f1028600a91ce8127023c0f3807080e7009c091402587f202840454015804a2c6c06d80250126089c0028047002a01cc058864729f602a412c80b9064e0e4c00681691d6e1fe4051946f016d036e01280150162191c81b80a88127009458d80b1033100960398119002a0cbc05894fb064e089410f8169004a02e40b9800d0062534483c80b6804b0054039832f0162191c05480251eea42f2012c2271b2a02c4a7d81390156028c596809e802b095c42b80730162005412b831f054e091c012864700120d243ff822703ba25a400280e7001a024c13c9205035e04bc37880de8127011c07780db0125039e65e80df0de2145c9d1851481b714f405580cb265e027a049c5a30c6a034c04e80918656112200ac025063e00543028093054e021406d80908127191c0498467253206ba06dc0c10cca04da048c32f04ae011c00a8227000a181418f8085048e009469d882b1ca609e45a981af01b647c200ac0730162095c0238253063e0a9c0428247004a0cbc3238227000a181404884671a82117c69d917f2ce20054729864d16a647c200ac5f507da0f0400a40918d2a03bc123864d2436419429c86050d361bc404885170a2a0e344664091801a14f4079832b013901ce3238029000a024403984f90c9a039c123825715e2011a073c6471e9a2ac46ed80b11eea42f472d4073812201cc07386471e9a382c6ed8029021a03ac6c28ca1064e3ecc2e840eb812201cc3238f4d0e0a2ac40148005048e095c023886d27a24ab2073c6471e9a1c14558886d0d3501ce04886471bb600a40028e0b1e9a1c140588c63048e095c06f8463021a01ca072c0ab26c6032a039c0470236027c03980aa81bf011c002869b0d2e193495686050219024606f834705ae02c404840df8c8e376c7a68ab1005202c40728348804b02c40e7802524d2009432380df00523d346ed80e5861e42f414393e481bf073c01280b11b3a03aa012c0e7016200940e78647061e0d2446a819b02cd009607280e7039e02c4323820d01be055c142831f0049039e07281cf065e02c432392b9213e083406f8285043e0c7c17588d5044a40bc084800902c2039a072c7050c8e4cec7ef858903421a5a058c02705aa1c1c0728047016203b4128813f0282073c8eb414181ca011c05880ed04a204fc0f99544827f4b342fc40ed85aa02c432391631b0902c607280472c224b3416a87070c8e119c34b80b103a9039609f83172336119c22f82d50e0e191c3cd8eb901ca03b40d48284827f193411380050346091c578413d82ea003209dc54902aa4e1a002c005186d04e60028140826b001409f40e7800a039a095c0050601048e00281da823b00146cb411b800a2a4a08bc0050db1044600289b0821f)))) (q (q (ReplayFast.packedGroup 6 0x191400980a90f6e1e64073401b805e006c00386ef25b1004e014807700360034047805b0a82004c0388093265e46bc67d806c8033013c08580f70052028c05e80cd01e2169c411863100ba006429e801d02c201448f0921d073602ac5ac8d7b0195006602780f71046042c00c811b033a06fc09e964e8033033402780f101ee169c085802900a248741c980190f96003402440518146002401380cb0156048c0c3800d016d013e02780b10055013e11381068093033408c81cd269202da021c04500220b9201fc08b1a1100f6463833d24aa0c34aa488570d9e59bc183402b844e00ac00280470b4618d400880a9007a0244055403d8022027a015c0a1001f0044007802b23fa095c9cc83b501a231ea015c0632192004400782570c86361400782571671003e00780110055003e00780a5044e001402385a301c61adc00880a9107e20dc4048fb92b3e091c00880a9064203ac19786c5009e0224a8c80548057027c19580aa801f0294a7d801117de0c3c92f80fd026d0036007804505ca03bc007804505ca0074379800d005600fc0418007003a191429086b9008a011c07a87b7109200f401680088057000c066400d81f2050409c800c801f003c2d292ed29f641e4387400f801e02a400180051b2a041402480470056045c41f80510e2e098c02b804309fa01c2015c04920f21b34a7d802b0d6616c459390aa8057124401580f88093003c08280031b2a41e436685ad25da1acc07c8049048e574412e831729f602a408b80ff00ce01c4a02805e80cf02a408b8fc480a329a403e8939019d003e02886cd2b1a26842d694c30d66002410c800e8027004c013405f925601b2028c04729f6194c0028051022e02a4a1b402ba03600ac05f958880a353ec013870700a201ec9e780de80a3000c01492d902c2406c09f81be80070144001807880a3000c70e8129018d000e113812900a22f6470e92c70006043c235802701fe0b747864003800601462e58c70800704a490883a502524b1c70e92030de204042e280030d9a5424028815f03a25382028ce1d0c8a540c2428b1b09ae134c02f8085016a009c72d402b8056407410a95ff2b110126aff9589064d01160038641003900be379801c805b36748b180070456004400e864105ca01d491f85cd0b86240c1118139018606940ae88af03f100768b1803f010600b400a80cd0d72148401f801b005e033c31d88370fba0074003822b0276088c1e38b7e805f006c01f811100363674017806b002203fc0168015019a148435c8781007d00be00d801101fe00b400a80cd0a42054a00ec02d002a033429086b900220b949e98045003a20fc38b8047003600bc067864f007303fc33a402f805a00540668521003636740238045003a1ae4376803f005e193c40d402f8f4201acb2d8a68803b004417293d3008e006c0168015019a1484003803f065208ac06782232036193c0d2816918ee41e45bf401b802200e4003401781fe3f3a00ac53529f62b34003c01d005a019c00a9163007e001431e86b70022005c066847b000e03fc0418fc5048e0c84193832f02d23f3c857853d01a5001e00e802d002e033423d8067002a458c008803f000a18f435b800706420c9c197816900360ca449c90af0a7a01fa00dc0d30a7a33645f44017805e014400b801b0a6a3a5200ec01100ce0b9431f86f3005e007400b801b002a458c01f80050c7a1adc0248d3901fe077c0408083865202aa040c6ed0f420d64055402f8022019c17294fb010200b4017822c8103004403382e522c618fc07f8015007e001431e86b7197e0c841979483015500be015802f0b6a020a00ac11900220b940b181e1002901d605681f102e245d2033c0670dde14cc0fe81211fea166414181b280cf019c008807502e605c49e9802d0a6607f40404083806209742d4862d08820cca040cdcd197e16b42d483210c5a211c2208c7b071a0cca03ac53300222e6c19340678022019c01686ef0c9604e429994fb06460c9ca1682a7003643541d981af03e21e9443681470b29019e0028011007e18f435b806701560ca402e89390a4202640664067a7a61c243258533040648040a780f3107a463a022c01101ea040a01fc0110179005609c8037025a14d409c8015077632c486a4039808a414a016c13929f6046c37a802d007e019c1dd8015007204bc191832700620a9c2544039823600541dd800d0b1e00e2033c011203500fe9e980110182051c0ad8157087a110491f9423285900b608d801105ca00fc016815702b605642238a84807f54fc193402d823600441728015077600b401cd475022600c2016c11b005a056c0e89112805b0044172802d023600541dd803927e6223401890c9064e00fc0978625260a57d201cc0c5039e0c8a016c1ef03fd005609b815502b1004600a82f722c614cca7d802d02e205cc033831f0022011c03a83450102443c56d8dcd017600e203ac64329f649a4423808c8023458c113800500ea020c31a864f019602ac008805c8107005417b80a480eb005417b80a5002a458c113800500ea18d4033832f29f60bdc112800902de1bf429c821f012901d611380050c6a019c197802d0272005417b9163014a02dc0b785490df9019e00a82f722c6018e1138005239e0c8402380e3048e168c0438805102e05bc05281670ce9) (ReplayFast.packedGroup 5 0xc37082df0792265437f846b00824e3401d925b21fd001e01982eb029a052c92c8148800b02bc54c90ff02c9000e3638001800a089c002800d0052028c0008003000e150405b40078016001c0558005000208e419a80ca800f00140068029000e0004001823916a604c437d8851109e1e843fa8073000a003401480070016045c05480010262000c1a980d310661602006c0bd0216002c16e80ff000e045c0548001000a08e400180ab016e017406580a516b2334419a8069280a14e42a48047195a04cc320831f0069001e00a8000800b001c005802b00160034055800b01ee045c05480050d6e24e402e400d80160034038833500da2c6c000400d801a003c00580ab015203dc00286b71042002c08b80010006016405480050d6e20840058001270e00dc0948cdd0255003e07b800b022e02a400286b70002000c038805b011e403c3618b2d03be424403b85391975003607b800b022e02a400286b7001a005c038400d814a02a435b800b24f202aa005d0310003002c00980470c9e033435c800f0002004400c800d0036007402d86c30a82438c855810919ad007600d8001004e00b4008800d0026011c06686b900320074ae7809e803b002c4248e81016d006e0008011001a002c33780e90145004e0008027005a03340078011001619bc000800d01720004855810900220034005866f01d20c5ca7d800f004e006402989e3013a0184076801319ae1bbcae88034802719040b58d82801f003c0544011800200f4065800b044e001410f822501c21b1400880a903b2011c12b864323fa0f1c2d6862d006a05a405b8c7702aa04fc018400b814a004c0008027016253ec010800b044608ac44e400b814a0004009800b0e0e01bc000870700361304013828110d1006e00080b100360cf400f401b8002009c058801b2a92042401180010e0e006406b80dd06e203b406c401b800202c4006400b802602940148001004e02c4175800b009a32fc95b8de526f6358a009c3170001003e000802d004d000601580190026006c05480010096025c03e80cf06561ae4534811d11e900060668013003602a435c800100ca03ec00781170f02023a000c01b0026006400080a9001e036c03840018d72006c05480130032003ca7d80012a321ae493c805680030cbc00e832104ba004c00780ff003602a400c832b0d725014065800912560c3c0008d6e803b033402380190026006c32780a90d72003c08b80d5102e00e200dcd9d0022011402180070456240c09081fd015e026c8d24013805602ac00c801b022e02a40098d9500ba24e405e4013819a006c02e8019015600a408b86b929f6)) (q (ReplayFast.packedGroup 2 0x4052005c00100060c6c80a8001223e11aa003d03f00010016000831b0002000caaf800105d601340018027001259c4a7d86c70716599422280c11c123752001c0010012000c18d903f000d000e000831b188a000c0db80008007000418d903b022a049481f8bd9004e0024b3894fb000a396c10a95d1164e) (q (ReplayFast.packedGroup 1 0x14001802700120c6c175804d001a2f6408a800f21fe02b46a48ffb0dc6009491f86f10d5e48c49b2400f80020c6c0028003007e3cba006c0010006) (ReplayFast.packedGroup 0 0x106360004a698001000657b4000800b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33899 : (runProg 6 (evenMask 217) (s33899,get4 s33899 0) p33899).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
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
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h38 h52 h63 h64 h76 h82 h84 h90 h93 h94 h102 h108 h115 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s33899 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3782,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z799,Z5013,Z799,Z799⟩,⟨(R Z1869 u108 108),Z5702,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u115 Z2695 115),(R Z7268 u108 108),(R u115 Z2695 115),(R u115 Z2695 115)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4123 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u82 Z1115 82),(R Z5161 u84 84),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u57 Z2095 57),Z5814,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2914,(R Z7464 u108 108),Z2914,Z2914⟩⟩,⟨⟨(R u65 Z424 65),Z4486,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1386,Z5289,Z1386,Z1386⟩,⟨(R Z2320 u61 61),(R Z6841 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u126 Z3302 126),(R Z7714 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z652,Z4679,Z652,Z652⟩,⟨(R u65 Z1692 65),(R (R Z5600 u38 38) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2477 u64 64),(R Z7033 u108 108),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3530,(R Z7827 u108 108),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3835,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 Z897 82),Z5036,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R u7 Z1981 7),(R (R Z5725 u38 38) u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2757,(R (R Z7288 u52 52) u108 108),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z314 7),Z4206,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1163 71),Z5213,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2159,Z5850,Z2159,Z2159⟩,⟨(R u57 Z2939 57),(R Z7589 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R (R Z4531 u38 38) u102 102),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z5441,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R u62 Z2354 62),Z6866,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3353,(R Z7740 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z685,(R Z4917 u84 84),Z685,Z685⟩,⟨Z1753,Z5621,Z1753,Z1753⟩,⟨Z2507,Z7145,Z2507,Z2507⟩,⟨Z3619,(R (R Z7851 u52 52) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3878,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z5091 u38 38) u84 84) u102 102),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R u71 Z2019 71),Z5754,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2803 126),(R Z7349 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4326 u38 38) u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1196,(R (R Z5247 u38 38) u102 102),Z1196,Z1196⟩,⟨Z2210,Z6743,Z2210,Z2210⟩,⟨(R u57 Z3022 57),(R Z7633 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z525 76),Z4567,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u93 Z1582 93),Z5465,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u63 Z2407 63),Z6914,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3413,(R (R Z7768 u28 28) u52 52),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z719 7),Z4954,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u115 Z1794 115),(R (R Z5654 u38 38) u102 102),(R u115 Z1794 115),(R u115 Z1794 115)⟩,⟨(R u82 Z2590 82),(R Z7192 u28 28),(R u82 Z2590 82),(R u82 Z2590 82)⟩,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4063,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R (R (R Z5140 u38 38) u84 84) u102 102),Z1076,Z1076⟩,⟨Z2064,Z5777,Z2064,Z2064⟩,⟨Z2854,(R Z7413 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z363 71),Z4430,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1233 u84 84),Z5268,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2244,(R Z6783 u28 28),Z2244,Z2244⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7684 u108 108),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z4621,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1641,Z5492,Z1641,Z1641⟩,⟨Z2440,(R Z6995 u28 28),Z2440,Z2440⟩,⟨Z3456,(R Z7804 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z761,Z4992,Z761,Z761⟩,⟨Z1833,Z5674,Z1833,Z1833⟩,⟨(R u115 Z2649 115),(R Z7244 u108 108),(R u115 Z2649 115),(R u115 Z2649 115)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3806,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z803 76),Z5018,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1894 u38 38),(R (R Z5709 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2703,Z7273,Z2703,Z2703⟩⟩,⟨⟨Z247,(R (R (R Z4146 u38 38) u84 84) u102 102),Z247,Z247⟩,⟨(R u7 Z1132 7),(R Z5168 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),Z5821,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2921,(R Z7472 u52 52),Z2921,Z2921⟩⟩,⟨⟨Z440,Z4502,Z440,Z440⟩,⟨(R Z1391 u89 89),Z5295,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2330,(R (R Z6846 u28 28) u52 52),Z2330,Z2330⟩,⟨(R u126 Z3306 126),(R Z7719 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z663,Z4686,Z663,Z663⟩,⟨(R u65 Z1700 65),(R (R Z5605 u38 38) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2484,(R Z7097 u28 28),Z2484,Z2484⟩,⟨Z3547,(R Z7832 u52 52),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u82 Z909 82),Z5043,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R u7 Z1990 7),(R (R Z5730 u38 38) u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2767 u125 125),Z7296,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z318 71),Z4214,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),Z5219,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2171,(R Z6409 u28 28),Z2171,Z2171⟩,⟨(R u57 Z2947 57),(R (R Z7593 u28 28) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z4540 u38 38) u102 102),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u62 Z1515 62),Z5447,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2367 62),Z6875,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3372,(R (R Z7746 u28 28) u52 52),Z3372,Z3372⟩⟩,⟨⟨Z693,Z4924,Z693,Z693⟩,⟨(R Z1760 u102 102),Z5626,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 Z2541 121),(R Z7154 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3635⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3882,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1044 u29 29),(R (R (R Z5116 u38 38) u84 84) u102 102),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2024,Z5759,Z2024,Z2024⟩,⟨(R u126 Z2816 126),(R (R Z7360 u28 28) u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4338,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1201,Z5252,Z1201,Z1201⟩,⟨Z2230,Z6748,Z2230,Z2230⟩,⟨(R u121 Z3047 121),(R (R Z7648 u28 28) u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z545,Z4579,Z545,Z545⟩,⟨(R Z1604 u127 127),Z5471,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u63 Z2413 63),Z6931,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3425,(R Z7780 u52 52),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z725 7),Z4964,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u115 Z1805 115),(R (R Z5659 u38 38) u102 102),(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨(R u82 Z2599 82),(R Z7198 u108 108),(R u82 Z2599 82),(R u82 Z2599 82)⟩,Z3707⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4082,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1097 u18 18),(R (R (R Z5145 u38 38) u84 84) u102 102),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨Z2076,Z5790,Z2076,Z2076⟩,⟨(R u115 Z2863 115),(R Z7440 u108 108),(R u115 Z2863 115),(R u115 Z2863 115)⟩⟩,⟨⟨(R u71 Z367 71),Z4438,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5273,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2250,Z6811,Z2250,Z2250⟩,⟨(R u62 Z3192 62),(R Z7692 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z599,Z4634,Z599,Z599⟩,⟨Z1651,Z5506,Z1651,Z1651⟩,⟨(R Z2451 u127 127),(R (R Z6999 u28 28) u52 52),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3471,Z7811,Z3471,Z3471⟩⟩,⟨⟨(R Z779 u12 12),Z4998,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1848,Z5680,Z1848,Z1848⟩,⟨(R u115 Z2656 115),(R Z7248 u28 28),(R u115 Z2656 115),(R u115 Z2656 115)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3824,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),Z5025,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1911,(R (R Z5714 u38 38) u102 102),Z1911,Z1911⟩,⟨Z2719,Z7277,Z2719,Z2719⟩⟩,⟨⟨(R Z271 u38 38),(R Z4154 u84 84),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u7 Z1141 7),(R Z5176 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2125 121),Z5832,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2925,Z7480,Z2925,Z2925⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z4518 u38 38) u102 102),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u90 Z1424 90),Z5301,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2339,Z6856,Z2339,Z2339⟩,⟨Z3326,(R Z7727 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z675,Z4724,Z675,Z675⟩,⟨Z1706,Z5610,Z1706,Z1706⟩,⟨Z2495,Z7119,Z2495,Z2495⟩,⟨Z3575,(R (R Z7838 u52 52) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3864,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z938,(R Z5060 u84 84),Z938,Z938⟩,⟨(R u7 Z1996 7),(R (R Z5736 u38 38) u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2772,Z7306,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z322 71),Z4223,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,Z5237,Z1182,Z1182⟩,⟨(R (R Z2186 u108 108) u122 122),Z6724,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u121 Z2961 121),(R Z7608 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z493,(R (R Z4547 u38 38) u102 102),Z493,Z493⟩,⟨Z1558,(R (R Z5455 u38 38) u102 102),Z1558,Z1558⟩,⟨(R u126 Z2386 126),(R Z6880 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3380,(R Z7753 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z703 u94 94),Z4928,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1764 u102 102),Z5632,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u121 (R u115 Z2548 115) 121),(R Z7163 u108 108),(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,Z3647⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3886,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1053,(R Z5121 u84 84),Z1053,Z1053⟩,⟨Z2047,Z5765,Z2047,Z2047⟩,⟨Z2828,Z7377,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z339 7),Z4347,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1217,(R (R Z5258 u38 38) u102 102),Z1217,Z1217⟩,⟨Z2235,Z6758,Z2235,Z2235⟩,⟨(R u121 Z3060 121),(R Z7669 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z578 76),Z4594,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5477,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u63 Z2420 63),(R Z6961 u28 28),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3441,(R Z7791 u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z740 71),Z4982,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1819,Z5664,Z1819,Z1819⟩,⟨(R u115 Z2640 115),(R Z7217 u28 28),(R u115 Z2640 115),(R u115 Z2640 115)⟩,Z3713⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4091,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1101 u18 18),(R Z5150 u84 84),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R Z2080 u102 102),Z5798,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2888,(R (R Z7451 u28 28) u52 52),Z2888,Z2888⟩⟩,⟨⟨Z386,Z4455,Z386,Z386⟩,⟨Z1358,Z5278,Z1358,Z1358⟩,⟨Z2259,(R Z6829 u28 28),Z2259,Z2259⟩,⟨(R u126 Z3202 126),(R Z7696 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u93 Z628 93),Z4649,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1655 u94 94),Z5590,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2455,(R Z7018 u108 108),Z2455,Z2455⟩,⟨Z3500,Z7818,Z3500,Z3500⟩⟩,⟨⟨Z788,(R (R Z5003 u38 38) u102 102),Z788,Z788⟩,⟨Z1856,Z5685,Z1856,Z1856⟩,⟨(R u115 Z2660 115),(R (R Z7253 u28 28) u108 108),(R u115 Z2660 115),(R u115 Z2660 115)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3828,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),Z5030,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1921 u102 102),(R (R Z5719 u38 38) u102 102),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R Z2743 u61 61),Z7284,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4167 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1148 7),(R Z5190 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,Z5840,Z2136,Z2136⟩,⟨Z2929,(R Z7568 u28 28),Z2929,Z2929⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4526 u38 38) u102 102),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u90 Z1433 90),(R (R Z5432 u38 38) u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2346 u125 125),(R Z6861 u52 52),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3337,(R Z7734 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z679,(R Z4911 u84 84),Z679,Z679⟩,⟨Z1740,Z5615,Z1740,Z1740⟩,⟨(R Z2503 u108 108),(R Z7130 u28 28),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3615,(R Z7845 u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u115 Z961 115),(R Z5065 u84 84),(R u115 Z961 115),(R u115 Z961 115)⟩,⟨(R u71 Z2012 71),(R (R Z5747 u38 38) u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2783 62),(R Z7339 u108 108),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4240,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1189,Z5241,Z1189,Z1189⟩,⟨Z2194,Z6733,Z2194,Z2194⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7616 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z519,Z4558,Z519,Z519⟩,⟨(R u63 Z1572 63),(R (R Z5460 u38 38) u102 102),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2401,(R Z6907 u28 28),Z2401,Z2401⟩,⟨Z3386,(R (R Z7763 u28 28) u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z710 7),Z4933,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1789 u51 51),Z5641,(R Z1789 u51 51),(R Z1789 u51 51)⟩,⟨(R Z2581 u52 52),(R Z7178 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4050 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u93 Z1060 93),(R Z5129 u84 84),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R Z2054 u38 38),Z5771,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u63 Z2839 63),(R Z7388 u108 108),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4425 u38 38) u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1228,(R (R Z5262 u38 38) u102 102),Z1228,Z1228⟩,⟨(R Z2239 u108 108),(R Z6762 u52 52),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7676 u52 52),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z586 76),Z4607,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5484,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2431,(R Z6982 u28 28),Z2431,Z2431⟩,⟨Z3451,(R Z7799 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z748 71),Z4987,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1825,Z5669,Z1825,Z1825⟩,⟨(R u115 Z2645 115),Z7239,(R u115 Z2645 115),(R u115 Z2645 115)⟩,Z3729⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4107,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u82 Z1108 82),(R Z5155 u84 84),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u57 Z2086 57),Z5804,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2904 u52 52) u64 64),Z7458,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4476,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1372,Z5283,Z1372,Z1372⟩,⟨Z2310,(R Z6835 u108 108),Z2310,Z2310⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7707,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u93 Z637 93),Z4663,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u1 Z1663 1),Z5595,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2463,(R Z7027 u108 108),Z2463,Z2463⟩,⟨Z3517,(R Z7823 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z5008 u38 38) u102 102),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1865 u108 108),Z5691,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u115 Z2664 115),(R Z7263 u52 52),(R u115 Z2664 115),(R u115 Z2664 115)⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3801,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z800,Z5014,Z800,Z800⟩,⟨(R Z1870 u108 108),Z5703,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u115 Z2697 115),Z7269,(R u115 Z2697 115),(R u115 Z2697 115)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4131 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u82 Z1121 82),(R Z5163 u84 84),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u57 Z2099 57),Z5817,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2916,Z7465,Z2916,Z2916⟩⟩,⟨⟨(R u65 Z428 65),Z4488,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1388 u89 89),Z5290,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R Z2321 u61 61),(R Z6843 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 Z3303 126),Z7715,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z653,Z4681,Z653,Z653⟩,⟨(R u65 Z1694 65),(R (R Z5601 u38 38) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2479 u64 64),Z7042,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3531,(R (R Z7828 u52 52) u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 (R u82 Z899 82) 90),Z5038,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R u7 Z1984 7),(R (R Z5726 u38 38) u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2761,(R Z7289 u108 108),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4209 u38 38) u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),Z5214,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2160,Z5858,Z2160,Z2160⟩,⟨(R u57 Z2940 57),(R Z7590 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4532 u38 38) u102 102),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R Z5443 u38 38) u102 102),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R u62 Z2358 62),(R Z6867 u52 52),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3355,(R Z7741 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z687,(R Z4918 u84 84),Z687,Z687⟩,⟨Z1754,Z5622,Z1754,Z1754⟩,⟨(R u57 Z2512 57),Z7147,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3620⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3879,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5094 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u71 Z2021 71),Z5755,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2807 126),(R Z7356 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4327 u38 38) u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1197,Z5248,Z1197,Z1197⟩,⟨Z2212,(R Z6744 u108 108),Z2212,Z2212⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7634,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u76 Z526 76),Z4574,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1585,Z5466,Z1585,Z1585⟩,⟨Z2408,Z6916,Z2408,Z2408⟩,⟨Z3415,Z7771,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4955 u38 38) u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u115 Z1797 115),(R (R Z5655 u38 38) u102 102),(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u82 Z2593 82),Z7194,(R u82 Z2593 82),(R u82 Z2593 82)⟩,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4071,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1078,(R (R (R Z5141 u38 38) u84 84) u102 102),Z1078,Z1078⟩,⟨Z2073,Z5783,Z2073,Z2073⟩,⟨Z2855,Z7418,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z364 71),Z4431,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1234 u84 84),Z5269,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2245,Z6786,Z2245,Z2245⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7689 u28 28),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4623,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1642,Z5496,Z1642,Z1642⟩,⟨(R Z2448 u127 127),(R Z6996 u28 28),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3458,(R Z7808 u108 108),Z3458,Z3458⟩⟩,⟨⟨Z762,Z4994,Z762,Z762⟩,⟨Z1836,Z5676,Z1836,Z1836⟩,⟨(R u115 Z2651 115),Z7245,(R u115 Z2651 115),(R u115 Z2651 115)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3808,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z804,Z5019,Z804,Z804⟩,⟨Z1897,(R (R Z5710 u38 38) u102 102),Z1897,Z1897⟩,⟨Z2704,(R Z7274 u108 108),Z2704,Z2704⟩⟩,⟨⟨Z268,(R (R (R Z4147 u38 38) u84 84) u102 102),Z268,Z268⟩,⟨(R u7 Z1135 7),(R Z5169 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),Z5824,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2922,Z7473,Z2922,Z2922⟩⟩,⟨⟨Z447,Z4506,Z447,Z447⟩,⟨(R Z1393 u89 89),Z5296,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2332,Z6849,Z2332,Z2332⟩,⟨(R Z3315 u127 127),(R Z7723 u108 108),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z664,Z4711,Z664,Z664⟩,⟨(R u65 Z1701 65),(R (R Z5606 u38 38) u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2488,Z7100,Z2488,Z2488⟩,⟨Z3550,(R Z7833 u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 (R u82 Z910 82) 90),Z5044,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u7 Z1992 7),(R (R Z5732 u38 38) u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2769 u125 125),Z7300,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z4219,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),Z5220,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2180,(R Z6493 u28 28),Z2180,Z2180⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7594 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4542 u38 38) u102 102),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u62 Z1516 62),Z5450,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2377 126),(R Z6876 u52 52),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3373,(R Z7749 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z699 u94 94),Z4925,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1761 u102 102),Z5628,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2542 121),Z7155,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1046,(R Z5117 u84 84),Z1046,Z1046⟩,⟨Z2030,Z5761,Z2030,Z2030⟩,⟨(R Z2821 u102 102),Z7370,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u7 Z336 7),Z4339,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1206,Z5254,Z1206,Z1206⟩,⟨Z2232,(R Z6754 u28 28),Z2232,Z2232⟩,⟨(R u121 Z3048 121),(R (R Z7650 u28 28) u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z573 76),Z4582,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1606,Z5473,Z1606,Z1606⟩,⟨(R u63 Z2415 63),(R Z6936 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3427,(R Z7787 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z733 71),Z4979,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u115 Z1808 115),(R (R Z5660 u38 38) u102 102),(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u82 Z2602 82),Z7199,(R u82 Z2602 82),(R u82 Z2602 82)⟩,Z3708⟩⟩,⟨⟨⟨Z164,Z4083,Z164,Z164⟩,⟨(R Z1098 u18 18),(R (R (R Z5146 u38 38) u84 84) u102 102),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R Z2077 u102 102),Z5792,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u115 Z2864 115),Z7443,(R u115 Z2864 115),(R u115 Z2864 115)⟩⟩,⟨⟨(R u71 Z368 71),Z4439,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5274,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2253,(R Z6814 u108 108),Z2253,Z2253⟩,⟨(R u62 Z3193 62),(R (R Z7693 u28 28) u108 108),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z620 u29 29),Z4635,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1652,(R (R Z5587 u38 38) u102 102),Z1652,Z1652⟩,⟨(R Z2452 u127 127),Z7009,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3472,(R Z7812 u108 108),Z3472,Z3472⟩⟩,⟨⟨(R Z780 u12 12),Z4999,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1850,Z5681,Z1850,Z1850⟩,⟨(R u115 Z2657 115),(R Z7249 u28 28),(R u115 Z2657 115),(R u115 Z2657 115)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3825,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 (R u65 Z840 65) 82),Z5026,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1914,(R (R Z5715 u38 38) u102 102),Z1914,Z1914⟩,⟨Z2722,Z7280,Z2722,Z2722⟩⟩,⟨⟨Z287,(R Z4159 u84 84),Z287,Z287⟩,⟨(R u7 Z1143 7),(R Z5179 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),Z5833,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2926,Z7482,Z2926,Z2926⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4519 u38 38) u102 102),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u76 Z1426 76),Z5308,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2342 u125 125),Z6858,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3328,(R (R Z7728 u52 52) u108 108),Z3328,Z3328⟩⟩,⟨⟨Z676,(R Z4904 u84 84),Z676,Z676⟩,⟨Z1712,Z5611,Z1712,Z1712⟩,⟨Z2500,Z7121,Z2500,Z2500⟩,⟨Z3610,(R Z7839 u108 108),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z940 u51 51),(R (R (R Z5062 u38 38) u84 84) u102 102),(R Z940 u51 51),(R Z940 u51 51)⟩,⟨(R u7 Z1997 7),(R (R Z5739 u38 38) u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2774 62),(R Z7322 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4227,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1183,Z5238,Z1183,Z1183⟩,⟨(R Z2187 u122 122),Z6726,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z7613,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4548 u38 38) u102 102),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1559,(R (R Z5456 u38 38) u102 102),Z1559,Z1559⟩,⟨(R u126 Z2390 126),(R Z6881 u52 52),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3382,(R (R Z7757 u28 28) u52 52),Z3382,Z3382⟩⟩,⟨⟨(R Z704 u94 94),Z4929,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1765,Z5634,Z1765,Z1765⟩,⟨(R u121 Z2550 121),(R Z7165 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3649⟩⟩,⟨⟨⟨Z88,Z3915,Z88,Z88⟩,⟨(R u93 Z1054 93),(R Z5125 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2048,Z5766,Z2048,Z2048⟩,⟨Z2829,Z7378,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z340 7),Z4359,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1222,(R (R Z5259 u38 38) u102 102),Z1222,Z1222⟩,⟨(R Z2236 u108 108),Z6759,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3071,(R Z7671 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z580 76),Z4595,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5479,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2423,(R Z6967 u108 108),Z2423,Z2423⟩,⟨Z3443,(R (R Z7792 u52 52) u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z742 71),Z4983,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1820,Z5665,Z1820,Z1820⟩,⟨(R u115 Z2642 115),Z7227,(R u115 Z2642 115),(R u115 Z2642 115)⟩,Z3716⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4095,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1102 u18 18),(R Z5151 u84 84),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2081,Z5799,Z2081,Z2081⟩,⟨(R (R Z2899 u52 52) u64 64),Z7454,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨Z387,Z4462,Z387,Z387⟩,⟨(R Z1362 u28 28),Z5279,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2264 u12 12),Z6831,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 Z3207 126),Z7700,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u93 Z631 93),Z4650,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1656 u94 94),Z5591,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2458,Z7021,Z2458,Z2458⟩,⟨Z3505,Z7820,Z3505,Z3505⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z5004 u38 38) u102 102),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1857,Z5687,Z1857,Z1857⟩,⟨(R u115 Z2661 115),(R Z7254 u28 28),(R u115 Z2661 115),(R u115 Z2661 115)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),Z5032,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1922 u102 102),(R (R Z5721 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2744 u61 61),(R Z7285 u52 52),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4168 u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1149 7),Z5209,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2147,Z5841,Z2147,Z2147⟩,⟨Z2930,(R Z7578 u28 28),Z2930,Z2930⟩⟩,⟨⟨Z473,(R (R Z4527 u38 38) u102 102),Z473,Z473⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5434,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R Z2347 u125 125),Z6863,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3341,(R Z7736 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z680,(R Z4913 u84 84),Z680,Z680⟩,⟨Z1741,Z5617,Z1741,Z1741⟩,⟨Z2504,(R Z7132 u28 28),Z2504,Z2504⟩,⟨Z3616,Z7847,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z964 u84 84),(R Z5066 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2013 71),(R (R Z5748 u38 38) u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2787 62),(R Z7343 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4243,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1191,Z5243,Z1191,Z1191⟩,⟨Z2196,Z6737,Z2196,Z2196⟩,⟨Z3018,(R Z7623 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z520 76),Z4562,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1574 u29 29),(R (R Z5461 u38 38) u102 102),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2402,Z6909,Z2402,Z2402⟩,⟨Z3388,(R (R (R Z7764 u28 28) u52 52) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z713 7),Z4934,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1790 u51 51),Z5648,(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨(R (R Z2582 u18 18) u52 52),Z7183,(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4051 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u93 Z1064 93),(R Z5131 u84 84),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2055,Z5772,Z2055,Z2055⟩,⟨(R u63 Z2840 63),Z7389,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4426 u38 38) u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1229 u84 84),(R (R Z5264 u38 38) u102 102),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2240 u108 108),Z6772,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7678 u108 108),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z589 76),Z4610,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1637,Z5485,Z1637,Z1637⟩,⟨Z2432,Z6983,Z2432,Z2432⟩,⟨Z3452,Z7800,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z749 71),Z4988,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1827,Z5670,Z1827,Z1827⟩,⟨(R u115 Z2646 115),Z7240,(R u115 Z2646 115),(R u115 Z2646 115)⟩,Z3732⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4110,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u82 Z1109 82),(R Z5157 u84 84),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u57 Z2089 57),Z5805,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2909,(R Z7459 u52 52),Z2909,Z2909⟩⟩,⟨⟨(R u65 Z415 65),Z4478,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1375,Z5285,Z1375,Z1375⟩,⟨(R Z2316 u61 61),(R Z6837 u52 52),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7708 u108 108),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u93 Z641 93),Z4666,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u1 Z1666 1),Z5596,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2467,Z7028,Z2467,Z2467⟩,⟨Z3519,Z7824,Z3519,Z3519⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z5009 u38 38) u102 102),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1866 u108 108),Z5694,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u115 Z2665 115),Z7264,(R u115 Z2665 115),(R u115 Z2665 115)⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3803,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z801 76),Z5015,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1871,Z5705,Z1871,Z1871⟩,⟨(R u115 Z2698 115),Z7271,(R u115 Z2698 115),(R u115 Z2698 115)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4142 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1126 u94 94),(R Z5165 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2112 121),Z5819,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2917,Z7469,Z2917,Z2917⟩⟩,⟨⟨(R u65 Z431 65),Z4490,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1389 u89 89),Z5292,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2323,(R (R Z6844 u28 28) u108 108),Z2323,Z2323⟩,⟨(R u126 Z3304 126),(R Z7716 u52 52),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z654,Z4683,Z654,Z654⟩,⟨(R u65 Z1695 65),(R (R Z5602 u38 38) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2480 u64 64),Z7075,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3533,(R Z7829 u108 108),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3858,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 (R u82 Z907 82) 90),Z5039,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u7 Z1986 7),(R (R Z5728 u38 38) u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2764,Z7291,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4211 u38 38) u102 102),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),Z5215,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2161,Z5860,Z2161,Z2161⟩,⟨(R u57 Z2941 57),(R Z7591 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R (R Z4537 u38 38) u102 102),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5444,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u62 Z2360 62),(R Z6870 u108 108),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3357,(R Z7743 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z689,(R Z4919 u84 84),Z689,Z689⟩,⟨Z1758,Z5623,Z1758,Z1758⟩,⟨(R u121 (R u115 Z2535 115) 121),(R Z7148 u108 108),(R u121 (R u115 Z2535 115) 121),(R u121 (R u115 Z2535 115) 121)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R Z5096 u84 84),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R u71 Z2022 71),Z5757,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z2809 126),(R (R Z7358 u28 28) u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4330,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1199,Z5250,Z1199,Z1199⟩,⟨Z2226,Z6745,Z2226,Z2226⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7636,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u76 Z529 76),Z4575,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u93 Z1590 93),Z5467,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u63 Z2409 63),Z6925,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3422,Z7777,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z722 7),Z4958,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u115 Z1799 115),(R (R Z5656 u38 38) u102 102),(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R u82 Z2596 82),Z7195,(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3692⟩⟩,⟨⟨⟨Z141,(R (R Z4079 u38 38) u102 102),Z141,Z141⟩,⟨Z1079,(R (R (R Z5142 u38 38) u84 84) u102 102),Z1079,Z1079⟩,⟨Z2074,Z5784,Z2074,Z2074⟩,⟨(R u115 Z2857 115),Z7435,(R u115 Z2857 115),(R u115 Z2857 115)⟩⟩,⟨⟨(R u71 Z365 71),Z4434,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1250 57),Z5270,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2247,(R Z6789 u108 108),Z2247,Z2247⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7690 u28 28),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z4625,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1649,Z5497,Z1649,Z1649⟩,⟨Z2449,(R (R Z6997 u28 28) u108 108),Z2449,Z2449⟩,⟨Z3469,Z7809,Z3469,Z3469⟩⟩,⟨⟨Z773,Z4995,Z773,Z773⟩,⟨Z1845,Z5677,Z1845,Z1845⟩,⟨(R u115 Z2652 115),(R Z7246 u52 52),(R u115 Z2652 115),(R u115 Z2652 115)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3809,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z808,Z5022,Z808,Z808⟩,⟨Z1908,(R (R Z5711 u38 38) u102 102),Z1908,Z1908⟩,⟨Z2709,Z7275,Z2709,Z2709⟩⟩,⟨⟨(R Z269 u38 38),(R Z4150 u84 84),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1137 7),(R Z5170 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2121 121),Z5825,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2923,Z7478,Z2923,Z2923⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4514 u38 38) u102 102),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u90 Z1421 90),Z5299,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2334,Z6851,Z2334,Z2334⟩,⟨Z3318,(R Z7725 u52 52),Z3318,Z3318⟩⟩,⟨⟨Z667,Z4716,Z667,Z667⟩,⟨(R u65 Z1703 65),Z5608,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2489,Z7111,Z2489,Z2489⟩,⟨Z3572,Z7834,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3862,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u82 Z913 82) u84 84),Z5054,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R u7 Z1993 7),(R (R Z5734 u38 38) u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2770 u125 125),Z7302,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z4221,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),Z5235,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2183 u108 108) u122 122),Z6497,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u121 Z2955 121),(R (R Z7595 u28 28) u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z484,(R (R Z4543 u38 38) u102 102),Z484,Z484⟩,⟨(R u62 Z1520 62),Z5452,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2380 126),(R Z6878 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3375,(R (R Z7750 u28 28) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4926 u38 38) u102 102),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1762,Z5629,Z1762,Z1762⟩,⟨(R u121 (R u115 Z2544 115) 121),(R Z7156 u52 52),(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩,Z3644⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3884,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1049 u29 29),(R Z5118 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2035,Z5762,Z2035,Z2035⟩,⟨Z2825,Z7372,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z337 7),Z4342,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1207,Z5255,Z1207,Z1207⟩,⟨Z2233,Z6756,Z2233,Z2233⟩,⟨(R u121 (R u115 Z3058 115) 121),Z7660,(R u121 (R u115 Z3058 115) 121),(R u121 (R u115 Z3058 115) 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4584,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1609,Z5474,Z1609,Z1609⟩,⟨(R u63 Z2417 63),Z6939,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3428,Z7788,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4980 u38 38) u102 102),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1813,(R (R Z5661 u38 38) u102 102),Z1813,Z1813⟩,⟨(R u82 Z2605 82),(R Z7200 u52 52),(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3710⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4086,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1099 u18 18),(R Z5148 u84 84),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R Z2078 u102 102),Z5794,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R Z2875 u127 127),(R Z7446 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z369 71),Z4443,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1341,Z5275,Z1341,Z1341⟩,⟨Z2254,Z6822,Z2254,Z2254⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7694 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z621,Z4641,Z621,Z621⟩,⟨(R Z1653 u94 94),Z5588,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2453 u127 127),(R Z7012 u108 108),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3475,(R (R Z7813 u52 52) u108 108),Z3475,Z3475⟩⟩,⟨⟨(R Z783 u12 12),Z5000,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1851,Z5683,Z1851,Z1851⟩,⟨(R u115 Z2658 115),(R Z7250 u28 28),(R u115 Z2658 115),(R u115 Z2658 115)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 (R u65 Z843 65) 82),Z5027,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R Z1919 u102 102),(R (R Z5717 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2735,(R Z7281 u52 52),Z2735,Z2735⟩⟩,⟨⟨Z290,(R Z4162 u84 84),Z290,Z290⟩,⟨(R u7 Z1145 7),(R Z5180 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),Z5835,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2927,(R Z7483 u108 108),Z2927,Z2927⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R (R Z4523 u38 38) u102 102),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u76 Z1430 76),Z5310,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2344 u125 125),(R Z6859 u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3333,(R Z7729 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z677,(R Z4908 u84 84),Z677,Z677⟩,⟨Z1726,Z5613,Z1726,Z1726⟩,⟨(R Z2501 u108 108),(R Z7124 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3611,(R Z7843 u108 108),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z943 u51 51),(R Z5063 u84 84),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R u71 Z2007 71),(R (R Z5740 u38 38) u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2777 62),Z7336,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z325 71),Z4231,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1184,Z5239,Z1184,Z1184⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z6727 u108 108),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7614 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z515 u12 12),Z4554,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u63 Z1560 63),(R (R Z5457 u38 38) u102 102),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u126 Z2393 126),Z6902,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3384,(R (R Z7759 u28 28) u108 108),Z3384,Z3384⟩⟩,⟨⟨Z705,Z4930,Z705,Z705⟩,⟨Z1787,Z5636,Z1787,Z1787⟩,⟨(R u121 Z2551 121),(R Z7167 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3927,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1056,(R (R (R Z5127 u38 38) u84 84) u102 102),Z1056,Z1056⟩,⟨(R Z2052 u38 38),Z5768,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u63 Z2833 63),Z7382,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 Z341 7),Z4422,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1223,(R (R Z5260 u38 38) u102 102),Z1223,Z1223⟩,⟨(R Z2237 u108 108),(R Z6760 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7672,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z583 76),Z4596,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1630 u64 64),Z5481,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2428,Z6975,Z2428,Z2428⟩,⟨Z3445,(R Z7793 u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z745 71),Z4984,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1822,Z5666,Z1822,Z1822⟩,⟨(R u115 Z2643 115),(R Z7236 u52 52),(R u115 Z2643 115),(R u115 Z2643 115)⟩,Z3722⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4099,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u82 Z1103 82),(R Z5153 u84 84),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R Z2082 u102 102),Z5800,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R (R Z2900 u52 52) u64 64),Z7456,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4470 u38 38) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1364 u28 28),Z5281,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2267 u12 12),Z6832,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7701 u108 108),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z632,Z4651,Z632,Z632⟩,⟨(R Z1658 u94 94),Z5592,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2459,Z7024,Z2459,Z2459⟩,⟨Z3512,(R Z7821 u52 52),Z3512,Z3512⟩⟩,⟨⟨(R u76 Z791 76),(R (R Z5005 u38 38) u102 102),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1860,Z5689,Z1860,Z1860⟩,⟨(R u115 Z2662 115),(R (R Z7255 u28 28) u52 52),(R u115 Z2662 115),(R u115 Z2662 115)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),Z5033,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1923,(R (R Z5722 u38 38) u102 102),Z1923,Z1923⟩,⟨Z2748,Z7286,Z2748,Z2748⟩⟩,⟨⟨(R Z298 u102 102),(R Z4182 u84 84),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1158 71),Z5210,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2151,Z5847,Z2151,Z2151⟩,⟨(R u57 Z2935 57),(R Z7584 u108 108),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4528 u38 38) u102 102),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u76 Z1439 76),Z5435,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2348,Z6864,Z2348,Z2348⟩,⟨Z3351,(R (R Z7737 u28 28) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z682,(R Z4914 u84 84),Z682,Z682⟩,⟨Z1746,Z5618,Z1746,Z1746⟩,⟨(R Z2505 u108 108),(R (R Z7133 u28 28) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3617,(R Z7848 u52 52),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z976,(R Z5067 u84 84),Z976,Z976⟩,⟨(R u71 Z2016 71),(R (R Z5750 u38 38) u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2790 62),Z7346,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4319,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1193,Z5244,Z1193,Z1193⟩,⟨Z2198,Z6740,Z2198,Z2198⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7627 u108 108),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u76 Z522 76),Z4564,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u93 Z1580 93),(R (R Z5462 u38 38) u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u63 Z2404 63),Z6910,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3390,(R (R Z7765 u28 28) u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z714 7),Z4935,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1791 u51 51),Z5650,(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R (R Z2584 u18 18) u52 52),Z7187,(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4056,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u93 Z1067 93),(R Z5136 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2061,Z5775,Z2061,Z2061⟩,⟨(R Z2848 u51 51),Z7391,(R Z2848 u51 51),(R Z2848 u51 51)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4427 u38 38) u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1230 u84 84),(R (R Z5265 u38 38) u102 102),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2241,Z6774,Z2241,Z2241⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7680 u52 52),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u76 Z593 76),Z4614,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1638,Z5486,Z1638,Z1638⟩,⟨Z2434,Z6985,Z2434,Z2434⟩,⟨Z3454,(R Z7801 u52 52),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z751 71),Z4989,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1829,Z5672,Z1829,Z1829⟩,⟨(R u115 Z2647 115),Z7241,(R u115 Z2647 115),(R u115 Z2647 115)⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4111,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1112,(R Z5158 u84 84),Z1112,Z1112⟩,⟨(R u57 Z2091 57),Z5811,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2910,Z7461,Z2910,Z2910⟩⟩,⟨⟨(R u65 Z418 65),Z4480,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1384,Z5286,Z1384,Z1384⟩,⟨(R Z2318 u61 61),(R Z6839 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7712,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u93 Z644 93),Z4667,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u1 Z1672 1),(R (R Z5598 u38 38) u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2472,(R Z7031 u108 108),Z2472,Z2472⟩,⟨Z3524,(R Z7825 u52 52),Z3524,Z3524⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5010 u38 38) u102 102),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1867,Z5695,Z1867,Z1867⟩,⟨(R u115 Z2693 115),Z7265,(R u115 Z2693 115),(R u115 Z2693 115)⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3805,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z802 76),Z5017,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1893 u38 38),(R (R Z5708 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u115 Z2700 115),Z7272,(R u115 Z2700 115),(R u115 Z2700 115)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4145 u38 38) u84 84) u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,(R Z5166 u84 84),Z1129,Z1129⟩,⟨(R u121 Z2115 121),Z5820,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2920,Z7471,Z2920,Z2920⟩⟩,⟨⟨(R Z436 u89 89),Z4498,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R Z1390 u89 89),Z5294,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2325,(R Z6845 u28 28),Z2325,Z2325⟩,⟨(R u126 Z3305 126),Z7717,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z657,Z4684,Z657,Z657⟩,⟨(R u65 Z1698 65),(R (R Z5604 u38 38) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2482,Z7077,Z2482,Z2482⟩,⟨Z3534,(R Z7830 u52 52),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3859,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 (R u82 Z908 82) 90),Z5040,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u7 Z1987 7),(R (R Z5729 u38 38) u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2766 u125 125),(R Z7292 u52 52),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4212 u38 38) u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),Z5216,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2162,Z5869,Z2162,Z2162⟩,⟨(R u57 Z2945 57),(R Z7592 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4539 u38 38) u102 102),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z5445,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R u62 Z2364 62),(R Z6874 u108 108),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3359,(R (R Z7744 u28 28) u108 108),Z3359,Z3359⟩⟩,⟨⟨Z691,Z4922,Z691,Z691⟩,⟨(R Z1759 u102 102),Z5625,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u121 Z2538 121),Z7153,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,(R Z5100 u84 84),Z1023,Z1023⟩,⟨(R u71 Z2023 71),Z5758,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2813 126),(R Z7359 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z334,Z4334,Z334,Z334⟩,⟨Z1200,Z5251,Z1200,Z1200⟩,⟨Z2228,(R Z6746 u52 52),Z2228,Z2228⟩,⟨(R u121 (R u115 Z3046 115) 121),(R Z7639 u108 108),(R u121 (R u115 Z3046 115) 121),(R u121 (R u115 Z3046 115) 121)⟩⟩,⟨⟨Z535,Z4578,Z535,Z535⟩,⟨(R u93 Z1591 93),Z5469,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u63 Z2411 63),Z6926,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3424,(R Z7778 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z723 7),Z4960,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1802,(R (R Z5657 u38 38) u102 102),Z1802,Z1802⟩,⟨Z2598,Z7197,Z2598,Z2598⟩,Z3696⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4080 u38 38) u102 102),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1084,(R (R (R Z5144 u38 38) u84 84) u102 102),Z1084,Z1084⟩,⟨Z2075,Z5786,Z2075,Z2075⟩,⟨(R u115 Z2858 115),Z7437,(R u115 Z2858 115),(R u115 Z2858 115)⟩⟩,⟨⟨(R u71 Z366 71),Z4435,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1251 57),Z5271,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2248,(R Z6808 u28 28),Z2248,Z2248⟩,⟨(R u62 Z3191 62),(R Z7691 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z4627,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1650,Z5504,Z1650,Z1650⟩,⟨(R Z2450 u127 127),(R Z6998 u28 28),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3470,(R Z7810 u52 52),Z3470,Z3470⟩⟩,⟨⟨Z774,Z4996,Z774,Z774⟩,⟨Z1847,Z5678,Z1847,Z1847⟩,⟨(R u115 Z2655 115),Z7247,(R u115 Z2655 115),(R u115 Z2655 115)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z811,Z5023,Z811,Z811⟩,⟨Z1909,(R (R Z5713 u38 38) u102 102),Z1909,Z1909⟩,⟨(R Z2718 u84 84),(R Z7276 u52 52),(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4151 u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1139 7),(R Z5172 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2123 121),Z5826,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2924,(R Z7479 u108 108),Z2924,Z2924⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4515 u38 38) u102 102),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5300,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2336,(R Z6852 u108 108),Z2336,Z2336⟩,⟨Z3324,Z7726,Z3324,Z3324⟩⟩,⟨⟨Z673,Z4722,Z673,Z673⟩,⟨(R u65 Z1704 65),Z5609,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2490,(R Z7116 u52 52),Z2490,Z2490⟩,⟨Z3574,Z7836,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3863,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,(R Z5058 u84 84),Z917,Z917⟩,⟨(R u7 Z1995 7),(R (R Z5735 u38 38) u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2771 u125 125),Z7304,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z4222,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),(R (R Z5236 u38 38) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2185 u108 108) u122 122),Z6723,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u121 Z2956 121),(R Z7596 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4546 u38 38) u102 102),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1553,(R (R Z5454 u38 38) u102 102),Z1553,Z1553⟩,⟨(R u126 Z2384 126),(R (R Z6879 u52 52) u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3376,(R (R Z7752 u28 28) u52 52),Z3376,Z3376⟩⟩,⟨⟨(R Z702 u94 94),Z4927,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1763 u102 102),Z5630,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 (R u115 Z2547 115) 121),Z7157,(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1051 93),(R Z5119 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2036,Z5764,Z2036,Z2036⟩,⟨(R u63 Z2827 63),Z7376,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 Z338 7),Z4343,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1212,Z5256,Z1212,Z1212⟩,⟨Z2234,Z6757,Z2234,Z2234⟩,⟨(R u121 (R u115 Z3059 115) 121),Z7668,(R u121 (R u115 Z3059 115) 121),(R u121 (R u115 Z3059 115) 121)⟩⟩,⟨⟨(R u76 Z575 76),Z4590,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1614,Z5475,Z1614,Z1614⟩,⟨(R u63 Z2418 63),Z6943,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3430,(R Z7789 u52 52),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z739 71),Z4981,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1818,Z5663,Z1818,Z1818⟩,⟨(R Z2607 u122 122),Z7201,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3712⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4087,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1100,(R Z5149 u84 84),Z1100,Z1100⟩,⟨(R Z2079 u102 102),Z5796,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z2878,(R (R Z7449 u28 28) u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z370 71),Z4447,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1353,Z5277,Z1353,Z1353⟩,⟨Z2256,(R Z6825 u108 108),Z2256,Z2256⟩,⟨(R u126 Z3201 126),(R (R Z7695 u28 28) u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z626,Z4642,Z626,Z626⟩,⟨(R Z1654 u94 94),Z5589,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2454,Z7017,Z2454,Z2454⟩,⟨Z3498,(R Z7814 u108 108),Z3498,Z3498⟩⟩,⟨⟨Z787,(R (R Z5002 u38 38) u102 102),Z787,Z787⟩,⟨Z1854,Z5684,Z1854,Z1854⟩,⟨(R u115 Z2659 115),(R Z7251 u28 28),(R u115 Z2659 115),(R u115 Z2659 115)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3827,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u82 (R u65 Z847 65) 82),Z5029,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R Z1920 u102 102),(R (R Z5718 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2741 u61 61),(R Z7283 u108 108),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z294,(R Z4163 u84 84),Z294,Z294⟩,⟨(R u7 Z1146 7),(R Z5188 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2131,Z5839,Z2131,Z2131⟩,⟨Z2928,(R (R Z7484 u52 52) u108 108),Z2928,Z2928⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4524 u38 38) u102 102),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5431,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R Z2345 u125 125),Z6860,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3335,(R Z7733 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z678,(R (R (R Z4910 u38 38) u84 84) u102 102),Z678,Z678⟩,⟨(R Z1735 u38 38),Z5614,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2502 u108 108),(R Z7126 u52 52),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3613,(R (R Z7844 u52 52) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u115 Z958 115),(R Z5064 u84 84),(R u115 Z958 115),(R u115 Z958 115)⟩,⟨(R u71 Z2010 71),(R (R Z5741 u38 38) u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2781 62),Z7338,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4239,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1187,Z5240,Z1187,Z1187⟩,⟨Z2189,Z6731,Z2189,Z2189⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7615,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z518 u12 12),Z4556,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u63 Z1571 63),(R (R Z5458 u38 38) u102 102),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2396 u102 102),Z6906,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3385,(R (R Z7761 u28 28) u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z707 7),Z4931,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1788 u51 51),Z5640,(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨Z2560,(R (R Z7168 u52 52) u108 108),Z2560,Z2560⟩,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3939,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u93 Z1058 93),(R Z5128 u84 84),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z2053 u38 38),Z5770,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u63 Z2834 63),Z7383,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u7 Z342 7),Z4424,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1224,(R (R Z5261 u38 38) u102 102),Z1224,Z1224⟩,⟨(R Z2238 u108 108),Z6761,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7673,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z584 76),Z4599,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5482,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2429,(R Z6980 u52 52),Z2429,Z2429⟩,⟨Z3446,Z7798,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z746 71),Z4985,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1823,Z5668,Z1823,Z1823⟩,⟨(R u115 Z2644 115),Z7237,(R u115 Z2644 115),(R u115 Z2644 115)⟩,Z3725⟩⟩,⟨⟨⟨Z194,Z4100,Z194,Z194⟩,⟨Z1105,(R Z5154 u84 84),Z1105,Z1105⟩,⟨Z2083,Z5803,Z2083,Z2083⟩,⟨(R Z2902 u64 64),(R Z7457 u108 108),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4474,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1366 u28 28),Z5282,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2295,Z6834,Z2295,Z2295⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7705,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u93 Z635 93),Z4652,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1659,Z5594,Z1659,Z1659⟩,⟨Z2461,(R Z7025 u52 52),Z2461,Z2461⟩,⟨Z3515,Z7822,Z3515,Z3515⟩⟩,⟨⟨Z794,(R (R Z5006 u38 38) u102 102),Z794,Z794⟩,⟨Z1863,Z5690,Z1863,Z1863⟩,⟨(R u115 Z2663 115),Z7258,(R u115 Z2663 115),(R u115 Z2663 115)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3833,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 (R u82 Z895 82) 90),Z5034,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1977,(R (R Z5723 u38 38) u102 102),Z1977,Z1977⟩,⟨Z2749,(R Z7287 u108 108),Z2749,Z2749⟩⟩,⟨⟨(R u7 Z304 7),Z4195,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),(R (R Z5211 u38 38) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2157,Z5848,Z2157,Z2157⟩,⟨(R u57 Z2936 57),(R Z7588 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4530 u38 38) u102 102),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u93 Z1487 93),Z5437,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u62 Z2351 62),(R Z6865 u108 108),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3352,(R (R Z7739 u28 28) u52 52),Z3352,Z3352⟩⟩,⟨⟨Z683,(R Z4915 u84 84),Z683,Z683⟩,⟨Z1752,Z5619,Z1752,Z1752⟩,⟨(R Z2506 u108 108),(R Z7143 u52 52),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3618,(R (R Z7849 u52 52) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3877,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R Z5071 u84 84),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R u71 Z2018 71),Z5753,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2800 126),Z7348,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4322,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1195,Z5245,Z1195,Z1195⟩,⟨Z2207,Z6741,Z2207,Z2207⟩,⟨(R u57 Z3021 57),(R (R Z7628 u52 52) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z523 76),Z4566,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u93 Z1581 93),Z5464,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2406,Z6912,Z2406,Z2406⟩,⟨Z3412,(R Z7767 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z716 7),Z4953,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1793,(R (R Z5653 u38 38) u102 102),Z1793,Z1793⟩,⟨(R (R Z2586 u18 18) u52 52),Z7191,(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4062,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1072,(R (R (R Z5138 u38 38) u84 84) u102 102),Z1072,Z1072⟩,⟨Z2062,Z5776,Z2062,Z2062⟩,⟨(R u115 Z2852 115),(R Z7392 u108 108),(R u115 Z2852 115),(R u115 Z2852 115)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4428 u38 38) u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1231 u84 84),(R (R Z5266 u38 38) u102 102),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2243,(R Z6775 u108 108),Z2243,Z2243⟩,⟨(R Z3119 u122 122),(R (R Z7683 u52 52) u108 108),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z4616,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1640,Z5488,Z1640,Z1640⟩,⟨Z2438,(R Z6988 u108 108),Z2438,Z2438⟩,⟨Z3455,Z7802,Z3455,Z3455⟩⟩,⟨⟨Z758,(R (R Z4991 u38 38) u102 102),Z758,Z758⟩,⟨Z1831,Z5673,Z1831,Z1831⟩,⟨(R u115 Z2648 115),Z7243,(R u115 Z2648 115),(R u115 Z2648 115)⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4114,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u82 Z1114 82),(R Z5159 u84 84),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u57 Z2093 57),Z5812,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2911,Z7463,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z422 65),Z4485,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1385,Z5288,Z1385,Z1385⟩,⟨(R Z2319 u61 61),(R Z6840 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u126 Z3301 126),Z7713,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z647,Z4668,Z647,Z647⟩,⟨(R u65 Z1689 65),(R (R Z5599 u38 38) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2475 u64 64),(R (R Z7032 u52 52) u108 108),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3528,Z7826,Z3528,Z3528⟩⟩,⟨⟨Z798,Z5012,Z798,Z798⟩,⟨(R Z1868 u108 108),Z5696,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u115 Z2694 115),Z7267,(R u115 Z2694 115),(R u115 Z2694 115)⟩,Z3780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33899 ok33899)
