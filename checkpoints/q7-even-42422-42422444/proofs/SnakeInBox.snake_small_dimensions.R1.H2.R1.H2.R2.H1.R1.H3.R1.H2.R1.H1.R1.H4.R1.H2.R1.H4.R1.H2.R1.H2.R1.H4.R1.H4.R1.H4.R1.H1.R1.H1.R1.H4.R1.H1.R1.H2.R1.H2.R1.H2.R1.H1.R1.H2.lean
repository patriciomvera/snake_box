import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s35036 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441009) (lf 90117) (lf 90117)) (node (lf 864779649745649808) (lf 1080949679992782876) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 99740291233317385855918090) (lf 9372026976508780085344) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906676909) (lf 936849887629803542) (lf 15906676909) (lf 15906676909))) (node (node (lf 352267) (lf 1026915279751708683) (lf 352267) (lf 352267)) (node (lf 1400875) (lf 125356540198966) (lf 1400875) (lf 1400875)) (node (lf 6107586579) (lf 5903633718300100444168) (lf 6107586579) (lf 6107586579)) (node (lf 2007219) (lf 8191246169420499304480) (lf 2007219) (lf 2007219))) (node (node (lf 11879587985) (lf 139647037456460) (lf 11879587985) (lf 11879587985)) (node (lf 12953460909) (lf 136354877866086) (lf 12953460909) (lf 12953460909)) (node (lf 69825498701911) (lf 5682263784414951669772) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293449) (lf 909835988728627270) (lf 3293449) (lf 3293449))) (node (node (lf 10537361555) (lf 15704342552) (lf 10537361555) (lf 10537361555)) (node (lf 4362477601) (lf 125351037157452) (lf 4362477601) (lf 4362477601)) (node (lf 195719848296484) (lf 972862191839690772) (lf 195719848296484) (lf 195719848296484)) (lf 3227975))) (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 125355869110316) (lf 15235063971) (lf 15235063971)) (node (lf 12248998395249496195084) (lf 1103490769484300296) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 110621361574202983892762670) (lf 8191291199919214952470) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 6346382602072256233604) (lf 15033171979) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 24741897609229) (lf 139650862661696) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510599237829) (lf 7305631303900850290696) (lf 121510599237829) (lf 121510599237829)) (node (lf 8523800679) (lf 7674737337554715590692) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403111059) (lf 131948912230411) (lf 10403111059) (lf 10403111059)) (node (lf 1466515) (lf 1144014369366573110) (lf 1466515) (lf 1466515)) (node (lf 1144037465621479582) (lf 7674521151578461880332) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3293461) (lf 8191246189211708604484) (lf 3293461) (lf 3293461))) (node (node (lf 88521223397517) (lf 1026937269984591896) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235326147) (lf 1117021358502264908) (lf 15235326147) (lf 15235326147)) (node (lf 15504007367) (lf 828755799856988180) (lf 15504007367) (lf 15504007367)) (lf 3457357))) (node (node (node (lf 2483134469) (lf 85763786211335) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565637) (lf 981879282807177260) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027448519) (lf 134704671359024) (lf 14027448519) (lf 14027448519)) (node (lf 9372026984762366017710) (lf 891813891624452122) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1187975) (lf 864791193073483830) (lf 1187975) (lf 1187975)) (node (lf 1062946280693907620) (lf 128657088397396) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 136354476007636) (lf 7305676339897124077576) (lf 136354476007636) (lf 136354476007636)) (node (lf 25233924214) (lf 8191237165519779430438) (lf 25233924214) (lf 25233924214))) (node (node (lf 116558702747794) (lf 1144037459110920203) (lf 116558702747794) (lf 116558702747794)) (node (lf 100617327796375) (lf 8855491097756464660534) (lf 100617327796375) (lf 100617327796375)) (node (lf 123710025113761) (lf 828753600296828940) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211553) (lf 972891882277961802) (lf 3211553) (lf 3211553))) (node (node (lf 6375612447) (lf 1080989262411497496) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182403) (lf 9371972926716181774420) (lf 125908377182403) (lf 125908377182403)) (node (lf 16712081637) (lf 7674737328758622568468) (lf 16712081637) (lf 16712081637)) (lf 3440987))) (node (node (node (lf 73735) (lf 128651921014808) (lf 73735) (lf 73735)) (node (lf 1368229) (lf 9150566939844758159404) (lf 1368229) (lf 1368229)) (node (lf 7583965201) (lf 7674476113383164837896) (lf 7583965201) (lf 7583965201)) (node (lf 16175194289) (lf 7231916398394055458848) (lf 16175194289) (lf 16175194289))) (node (node (lf 2214731789) (lf 954868679756480523) (lf 2214731789) (lf 2214731789)) (node (lf 1433771) (lf 131956025983066) (lf 1433771) (lf 1433771)) (node (lf 122610245001371) (lf 7674728314962298044424) (lf 122610245001371) (lf 122610245001371)) (node (lf 17114718431) (lf 936849889374634032) (lf 17114718431) (lf 17114718431))) (node (node (lf 100066162565254) (lf 1035913683047514136) (lf 100066162565254) (lf 100066162565254)) (node (lf 368669) (lf 9371900858127027437632) (lf 368669) (lf 368669)) (node (lf 7181459523) (lf 7305793435686459179020) (lf 7181459523) (lf 7181459523)) (lf 3309867)) (node (node (lf 53328528793625) (lf 126454307012636) (lf 53328528793625) (lf 53328528793625)) (node (lf 126457193447558) (lf 1080989262411497558) (lf 126457193447558) (lf 126457193447558)) (node (lf 131407546245291) (lf 7674584207470803320854) (lf 131407546245291) (lf 131407546245291)) (lf 3506533)))) (node (node (node (node (lf 155659) (lf 3359091) (lf 155659) (lf 155659)) (node (lf 1008911880453079184) (lf 9371954881531346681884) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 129207314800843) (lf 9371981942711529554020) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826572574827) (lf 7305793441184017317910) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1400971) (lf 1144008871808172043) (lf 1400971) (lf 1400971)) (node (lf 10994736874783114616842) (lf 136351656640566) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 14698569923) (lf 7305586267904576503816) (lf 14698569923) (lf 14698569923)) (node (lf 1859795) (lf 828755800930730020) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 1035944471856726100) (lf 1204243) (lf 1204243)) (node (lf 132504104607917) (lf 139653681234026) (lf 132504104607917) (lf 132504104607917)) (node (lf 105785658228184424664121374) (lf 6272559594774731063308) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260685) (lf 1071965575314260038) (lf 3260685) (lf 3260685))) (node (node (lf 8043492070650799079562) (lf 1080963973643681816) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953460897) (lf 139646433149004) (lf 12953460897) (lf 12953460897)) (node (lf 15906676901) (lf 7305631310497920057364) (lf 15906676901) (lf 15906676901)) (lf 3408201))) (node (node (node (lf 1335435) (lf 3359103) (lf 1335435) (lf 1335435)) (node (lf 12013887651) (lf 136350985551916) (lf 12013887651) (lf 12013887651)) (node (lf 1695823) (lf 1103463281961631756) (lf 1695823) (lf 1695823)) (node (lf 132507192090799) (lf 7305631313796454940698) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 774704907278172292) (lf 15704342535) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3288702989) (lf 15033172044) (lf 3288702989) (lf 3288702989)) (node (lf 9003002018649834406084) (lf 828752500516749320) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986798647) (lf 828755801064947750) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161240211) (lf 1008926169741606923) (lf 14161240211) (lf 14161240211)) (node (lf 1396146124410372118) (lf 8855392018564662329398) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1843297) (lf 7305604284502109274124) (lf 1843297) (lf 1843297)) (node (lf 3277079) (lf 8191291225207982391364) (lf 3277079) (lf 3277079))) (node (node (lf 88521223348365) (lf 125351037157400) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161633475) (lf 1144050653250650188) (lf 14161633475) (lf 14161633475)) (node (lf 16577781959) (lf 7674638249566820237332) (lf 16577781959) (lf 16577781959)) (lf 3375445))) (node (node (node (lf 4630814725) (lf 1105944) (lf 4630814725) (lf 4630814725)) (node (lf 56628540137507) (lf 1144008871808434220) (lf 56628540137507) (lf 56628540137507)) (node (lf 14966972619) (lf 16443441336) (lf 14966972619) (lf 14966972619)) (node (lf 9372022478413690945710) (lf 7674737332057157451802) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1302667) (lf 100064618528822) (lf 1302667) (lf 1302667)) (node (lf 1433647) (lf 14630469718) (lf 1433647) (lf 1433647)) (node (lf 136354476007636) (lf 7305703361494888349704) (lf 136354476007636) (lf 136354476007636)) (node (lf 16711884985) (lf 828759099868315690) (lf 16711884985) (lf 16711884985))) (node (node (lf 30238247673875) (lf 1080989262411497483) (lf 30238247673875) (lf 30238247673875)) (node (lf 12953526455) (lf 9372062982216054931510) (lf 12953526455) (lf 12953526455)) (node (lf 123709622460577) (lf 7453250294686092181516) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195173) (lf 8781650092559614853200) (lf 3195173) (lf 3195173))) (node (node (lf 10805829787) (lf 1117024657037197336) (lf 10805829787) (lf 10805829787)) (node (lf 125357547602052) (lf 8855491114249139077204) (lf 125357547602052) (lf 125357547602052)) (node (lf 136355549855972) (lf 8191291198819703324692) (lf 136355549855972) (lf 136355549855972)) (lf 3277151))) (node (node (node (lf 1122439) (lf 10470088732) (lf 1122439) (lf 1122439)) (node (lf 1368201) (lf 8486529189186280128556) (lf 1368201) (lf 1368201)) (node (lf 131956429430990) (lf 5903624711100845686792) (lf 131956429430990) (lf 131956429430990)) (node (lf 16174948529) (lf 891813892027105312) (lf 16174948529) (lf 16174948529))) (node (node (lf 3288473609) (lf 1053947873035026443) (lf 3288473609) (lf 3288473609)) (node (lf 1958063) (lf 126458870415456) (lf 1958063) (lf 1958063)) (node (lf 999920078253801626) (lf 7453376393276635529224) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227907) (lf 972885283463266352) (lf 3227907) (lf 3227907))) (node (node (lf 18143619768329) (lf 954857684640038936) (lf 18143619768329) (lf 18143619768329)) (node (lf 2089153) (lf 9150566950839874437184) (lf 2089153) (lf 2089153)) (node (lf 15369789603) (lf 972886380558991372) (lf 15369789603) (lf 15369789603)) (lf 3244337)) (node (node (lf 53328528744465) (lf 139648446742556) (lf 53328528744465) (lf 53328528744465)) (node (lf 4765294601) (lf 1144042956669141078) (lf 4765294601) (lf 4765294601)) (node (lf 131407411962027) (lf 7305658333195195957270) (lf 131407411962027) (lf 131407411962027)) (lf 3457383)))) (node (node (node (node (lf 548883) (lf 3506547) (lf 548883) (lf 548883)) (node (lf 2885984291) (lf 9372062967922403770396) (lf 2885984291) (lf 2885984291)) (node (lf 1053962173398212746) (lf 9371999958209550696550) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 69826572574799) (lf 8191237156723686408214) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 80999653353768227677749252) (lf 12885426187) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15772000427) (lf 12885606464) (lf 15772000427) (lf 15772000427)) (node (lf 186922681647172) (lf 828747002958528520) (lf 186922681647172) (lf 186922681647172)) (node (lf 2040053) (lf 882806693040783396) (lf 2040053) (lf 2040053))) (node (node (lf 1812127763) (lf 119855827861590) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607889) (lf 864791189114060854) (lf 132504104607889) (lf 132504104607889)) (node (lf 140202833862875) (lf 7305577262904345001996) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211535) (lf 999913478834339920) (lf 3211535) (lf 3211535))) (node (node (lf 15944730714125) (lf 1116998268757737496) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 1053965465221333068) (lf 5033730115) (lf 5033730115)) (node (lf 56631493189671) (lf 828752501322055700) (lf 56631493189671) (lf 56631493189671)) (lf 3162443))) (node (node (node (lf 1597603) (lf 3473791) (lf 1597603) (lf 1597603)) (node (lf 1315075282931302404) (lf 819749695953223724) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 7449747535) (lf 1103489670777962516) (lf 7449747535) (lf 7449747535)) (node (lf 140203773485287) (lf 7453223280784909303834) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 385035) (lf 16107044875) (lf 385035) (lf 385035)) (node (lf 97318390292621) (lf 16107044940) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002018649834291348) (lf 972867688592605192) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16712130743) (lf 909828290939273254) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182728842672787832836) (lf 1080983764853276683) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12416639155) (lf 1035927976699150390) (lf 12416639155) (lf 12416639155)) (node (lf 1585320401457250336) (lf 6272613637970259607564) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3490073) (lf 7674755370644922777670) (lf 3490073) (lf 3490073))) (node (node (lf 720662262378037388) (lf 139646433148952) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5704818755) (lf 1080980466318360660) (lf 5704818755) (lf 5704818755)) (node (lf 131407143297191) (lf 936849887495585812) (lf 131407143297191) (lf 131407143297191)) (lf 3490133))) (node (node (node (lf 13221568645) (lf 116557292929048) (lf 13221568645) (lf 13221568645)) (node (lf 10847144912192639614982) (lf 8634031084182186917932) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16040845519) (lf 1103496271203270726) (lf 16040845519) (lf 16040845519)) (node (lf 202317723713584) (lf 7305649331493499338784) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1433735) (lf 1035927978913873974) (lf 1433735) (lf 1433735)) (node (lf 3154468903) (lf 15704342614) (lf 3154468903) (lf 3154468903)) (node (lf 1558297154224275530) (lf 891813890416492552) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 16376496348) (lf 891813892698193962) (lf 16376496348) (lf 16376496348))) (node (node (lf 47832447000599) (lf 1117019160485757030) (lf 47832447000599) (lf 47832447000599)) (node (lf 136352328261814) (lf 1008911876090331200) (lf 136352328261814) (lf 136352328261814)) (node (lf 1013431976446263456) (lf 828759097855049740) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3211559)) (node (node (lf 10671579287) (lf 100066027552796) (lf 10671579287) (lf 10671579287)) (node (lf 5839052867) (lf 1026940568519524438) (lf 5839052867) (lf 5839052867)) (node (lf 58830516477995) (lf 6493974572352735019030) (lf 58830516477995) (lf 58830516477995)) (lf 3408225))) (node (node (node (lf 1122313) (lf 1116978478555529244) (lf 1122313) (lf 1122313)) (node (lf 12416491657) (lf 9371981911925203976236) (lf 12416491657) (lf 12416491657)) (node (lf 1080987069898670224) (lf 828743704423596040) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 974899) (lf 1071957877122252832) (lf 974899) (lf 974899))) (node (node (lf 5436219409) (lf 123154362794060) (lf 5436219409) (lf 5436219409)) (node (lf 62125695672337) (lf 139653010145376) (lf 62125695672337) (lf 62125695672337)) (node (lf 14832853205) (lf 8781541966586139164680) (lf 14832853205) (lf 14832853205)) (node (lf 3482023) (lf 8191264192615101841456) (lf 3482023) (lf 3482023))) (node (node (lf 1261021641035644936) (lf 12885426200) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1499311) (lf 9150639008433912496192) (lf 1499311) (lf 1499311)) (node (lf 15772442819) (lf 7231799298206673846292) (lf 15772442819) (lf 15772442819)) (lf 3359031)) (node (node (lf 87046201075363972919787536) (lf 9150449837458353291292) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 180325276221448) (lf 8855446081551400173658) (lf 180325276221448) (lf 180325276221448)) (node (lf 1071986469458493610) (lf 828759098526138390) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3457387)))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 1138821) (lf 1138821)) (node (lf 6644097059) (lf 116559775957036) (lf 6644097059) (lf 6644097059)) (node (lf 44535388921869) (lf 1103463281693196296) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076833839) (lf 7674755344256643710998) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 86321394720901) (lf 14227767307) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941055131685) (lf 126456722931776) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307530437) (lf 972862191034384392) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523817079) (lf 7305793448880598712356) (lf 8523817079) (lf 8523817079))) (node (node (lf 10134659219) (lf 125353654517846) (lf 10134659219) (lf 10134659219)) (node (lf 1499315) (lf 8412580088802280210486) (lf 1499315) (lf 1499315)) (node (lf 140202699612367) (lf 8191020978444014092300) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326223) (lf 1071978769453793374) (lf 3326223) (lf 3326223))) (node (node (lf 2214830101) (lf 123151745384472) (lf 2214830101) (lf 2214830101)) (node (lf 97322144410151951708749891) (lf 1144039658134208588) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 13208400242012121219142) (lf 7231871355800711905300) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3342667))) (node (node (node (lf 1409359877) (lf 9060319243) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565667) (lf 7822284272944942678060) (lf 125905692565667) (lf 125905692565667)) (node (lf 6375989319) (lf 134704671260708) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485231) (lf 7674611231267590848538) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 647199) (lf 16644137080) (lf 647199) (lf 647199)) (node (lf 97318390243469) (lf 119860995244116) (lf 97318390243469) (lf 97318390243469)) (node (lf 12618104422856248672326) (lf 7674593206973476683784) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1144050661371723958) (lf 1071957877524906022) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 117108525670547) (lf 1053965465221333003) (lf 117108525670547) (lf 117108525670547)) (node (lf 16577405111) (lf 8855446061760190873654) (lf 16577405111) (lf 16577405111)) (node (lf 123710025212113) (lf 7674566187574735667212) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277083) (lf 8191291226307494019142) (lf 3277083) (lf 3277083))) (node (node (lf 990879889489035404) (lf 1035951066443415576) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 6778626117) (lf 9150566961834990714964) (lf 6778626117) (lf 6778626117)) (node (lf 1892581) (lf 7305793440084505690132) (lf 1892581) (lf 1892581)) (lf 3473751))) (node (node (node (lf 11074183301) (lf 123151744958475) (lf 11074183301) (lf 11074183301)) (node (lf 15503646887) (lf 1053936877918928940) (lf 15503646887) (lf 15503646887)) (node (lf 6510223437) (lf 6272523563778688778248) (lf 6510223437) (lf 6510223437)) (node (lf 16175194349) (lf 7305658338692754096160) (lf 16175194349) (lf 16175194349))) (node (node (lf 1695919) (lf 1116992772206690358) (lf 1695919) (lf 1695919)) (node (lf 11879702695) (lf 123159932829786) (lf 11879702695) (lf 11879702695)) (node (lf 122610379350219) (lf 999900281473581064) (lf 122610379350219) (lf 122610379350219)) (node (lf 210015244697694) (lf 7674737340853250474026) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 84023517546408279781031942) (lf 10469212184) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12013887643) (lf 954868679890862144) (lf 12013887643) (lf 12013887643)) (node (lf 7181475939) (lf 891813890684928012) (lf 7181475939) (lf 7181475939)) (lf 3326247)) (node (node (lf 14966579351) (lf 10469687324) (lf 14966579351) (lf 14966579351)) (node (lf 6912925767) (lf 1117012562409111638) (lf 6912925767) (lf 6912925767)) (node (lf 1630361895557480490) (lf 7674566193072293806102) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3375461))) (node (node (node (lf 79174032212100) (lf 954857684640038923) (lf 79174032212100) (lf 79174032212100)) (node (lf 1515697) (lf 116560447045686) (lf 1515697) (lf 1515697)) (node (lf 6107603027) (lf 7674512142180183867400) (lf 6107603027) (lf 6107603027)) (node (lf 1666396739890462770) (lf 8191237162221244547104) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14026940557) (lf 131950455947340) (lf 14026940557) (lf 14026940557)) (node (lf 11879702701) (lf 136354743648356) (lf 11879702701) (lf 11879702701)) (node (lf 14832803997) (lf 8781587002582412951560) (lf 14832803997) (lf 14832803997)) (node (lf 3178761) (lf 936856486981271620) (lf 3178761) (lf 3178761))) (node (node (lf 85232590831888008332066826) (lf 14630469656) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 2089119) (lf 1053958868151468108) (lf 2089119) (lf 2089119)) (node (lf 195719848542276) (lf 8191029990041315360788) (lf 195719848542276) (lf 195719848542276)) (lf 3350935)) (node (node (lf 106113677893777) (lf 1080949679992700956) (lf 106113677893777) (lf 106113677893777)) (node (lf 58829979623499) (lf 9372026973210245202010) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726117) (lf 972874286601994262) (lf 15906726117) (lf 15906726117)) (lf 3309935))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 155653) (lf 155653)) (node (lf 1008894837821505680) (lf 1116978477548617756) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 99740291233317385788735498) (lf 9372063005305799114848) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080994218402152620) (lf 118759605059606) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 614411) (lf 1053936879865249836) (lf 614411) (lf 614411)) (node (lf 58826892337187) (lf 126456051843126) (lf 58826892337187) (lf 58826892337187)) (node (lf 14698586323) (lf 6493929528659879837704) (lf 14698586323) (lf 14698586323)) (node (lf 2023651) (lf 972891879459389472) (lf 2023651) (lf 2023651))) (node (node (lf 14027071633) (lf 139646433067019) (lf 14027071633) (lf 14027071633)) (node (lf 11879686289) (lf 139653412798566) (lf 11879686289) (lf 11879686289)) (node (lf 69825364451415) (lf 5903624713299868942348) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178765) (lf 936857586492899398) (lf 3178765) (lf 3178765))) (node (node (lf 120407060603027) (lf 16107044888) (lf 120407060603027) (lf 120407060603027)) (node (lf 175926222913568) (lf 128649974693964) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789637) (lf 6493974571253223391252) (lf 15369789637) (lf 15369789637)) (lf 3260743))) (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 126455380754476) (lf 11476983971) (lf 11476983971)) (node (lf 1495239061920104460) (lf 1103496267042521096) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507192090855) (lf 1071975468637208598) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 702640716170477700) (lf 15301640203) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3020251149) (lf 14227767372) (lf 3020251149) (lf 3020251149)) (node (lf 121510599237781) (lf 7674566185375712411656) (lf 121510599237781) (lf 121510599237781)) (node (lf 8523800663) (lf 972886382169604132) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013723795) (lf 136348502523990) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 8043735279319965663286) (lf 1499191) (lf 1499191)) (node (lf 9371954918371161129118) (lf 972859992279531532) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3162391) (lf 8781541999571487998020) (lf 3162391) (lf 3162391))) (node (node (lf 86322065875085) (lf 1117009263874179096) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624729795) (lf 1144042956669141068) (lf 13624729795) (lf 13624729795)) (node (lf 16577847527) (lf 7305676346494193844244) (lf 16577847527) (lf 16577847527)) (lf 3490125))) (node (node (node (lf 4630618117) (lf 85770966892568) (lf 4630618117) (lf 4630618117)) (node (lf 1026915284114751620) (lf 1008900880974053420) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966989007) (lf 134703329247300) (lf 14966989007) (lf 14966989007)) (node (lf 8855513644349823500462) (lf 936849887898239002) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1302673) (lf 100064618446902) (lf 1302673) (lf 1302673)) (node (lf 1062946280693907596) (lf 131955623329876) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15034163412) (lf 7453250292487068925960) (lf 15034163412) (lf 15034163412)) (node (lf 3080313) (lf 7674737338654227218470) (lf 3080313) (lf 3080313))) (node (node (lf 116558232961156) (lf 1144037459983581280) (lf 116558232961156) (lf 116558232961156)) (node (lf 16577388695) (lf 9150639002936354357302) (lf 16577388695) (lf 16577388695)) (node (lf 123709890961617) (lf 7305658327697637818380) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244321) (lf 8191291228506517274698) (lf 3244321) (lf 3244321))) (node (node (lf 2080595991) (lf 1144040757645852696) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182341) (lf 8634112170965712289876) (lf 125908377182341) (lf 125908377182341)) (node (lf 1974501) (lf 972886381095862292) (lf 1974501) (lf 1974501)) (lf 3473755))) (node (node (node (lf 188423) (lf 131950455947288) (lf 188423) (lf 188423)) (node (lf 1450151) (lf 9371927868729675431980) (lf 1450151) (lf 1450151)) (node (lf 101553901350691461298487312) (lf 972854494452875272) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507191877809) (lf 7305703374689027883040) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288473613) (lf 105562176667712) (lf 3288473613) (lf 3288473613)) (node (lf 16040452267) (lf 136354072559706) (lf 16040452267) (lf 16040452267)) (node (lf 120410684874907) (lf 972885280778911752) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204243271902) (lf 118759605272624) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 819742003734659206) (lf 1053928081825431576) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581239) (lf 1026926274868330560) (lf 1581239) (lf 1581239)) (node (lf 15504023779) (lf 7674728317161321299980) (lf 15504023779) (lf 15504023779)) (lf 3391789)) (node (node (lf 35736342732825) (lf 128653330300956) (lf 35736342732825) (lf 35736342732825)) (node (lf 126457663250566) (lf 1144039658134208598) (lf 126457663250566) (lf 126457663250566)) (node (lf 130307900334283) (lf 972867689532129302) (lf 130307900334283) (lf 130307900334283)) (lf 3359079)))) (node (node (node (node (lf 286731) (lf 3391859) (lf 286731) (lf 286731)) (node (lf 1008911880453062800) (lf 9371972895929856196636) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 129207314768067) (lf 8855491123045232099428) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856929871) (lf 7453367393773962166294) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1663115) (lf 12214255627) (lf 1663115) (lf 1663115)) (node (lf 10994736874783047434250) (lf 139650191573046) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14698569875) (lf 7674521149379438624776) (lf 14698569875) (lf 14698569875)) (node (lf 1859763) (lf 972870989006585892) (lf 1859763) (lf 1859763))) (node (node (lf 1543675923) (lf 1053958868151468043) (lf 1543675923) (lf 1543675923)) (node (lf 132503030833297) (lf 136355548954736) (lf 132503030833297) (lf 132503030833297)) (node (lf 105785658228184424395685918) (lf 6493920523659648335884) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3293453) (lf 936859785516154954) (lf 3293453) (lf 3293453))) (node (node (lf 1286173) (lf 954868679756480536) (lf 1286173) (lf 1286173)) (node (lf 106115221553312) (lf 1008926169741606988) (lf 106115221553312) (lf 106115221553312)) (node (lf 15369543845) (lf 7674566191972782178324) (lf 15369543845) (lf 15369543845)) (lf 3424585))) (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 15235113123) (lf 139649520484396) (lf 15235113123) (lf 15235113123)) (node (lf 5436465227) (lf 1103490769752735756) (lf 5436465227) (lf 5436465227)) (node (lf 140203907735783) (lf 7453205266386399789082) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 139275) (lf 15704580202) (lf 139275) (lf 139275)) (node (lf 3020201997) (lf 15301640268) (lf 3020201997) (lf 3020201997)) (node (lf 9003002018649834406036) (lf 7231862342004387381256) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986667575) (lf 828759099599880230) (lf 7986667575) (lf 7986667575))) (node (node (lf 7748434236364146507923) (lf 1026940570868416602) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1396180759362289702) (lf 9150539923744552026166) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 53332689952801) (lf 7453178237092054122508) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293463) (lf 8781587035567761784900) (lf 3293463) (lf 3293463))) (node (node (lf 121506840682645) (lf 128649974693912) (lf 121506840682645) (lf 121506840682645)) (node (lf 15235375299) (lf 1026937269984608340) (lf 15235375299) (lf 15235375299)) (node (lf 15503777959) (lf 972874286467776532) (lf 15503777959) (lf 15503777959)) (lf 3391829))) (node (node (node (lf 9463472261) (lf 100064618266648) (lf 9463472261) (lf 9463472261)) (node (lf 56628540203047) (lf 954857684774584364) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040714443) (lf 1103490773510832196) (lf 16040714443) (lf 16040714443)) (node (lf 1974385) (lf 7674755346455666966554) (lf 1974385) (lf 1974385))) (node (node (lf 1433739) (lf 981884783385329718) (lf 1433739) (lf 1433739)) (node (lf 3288719403) (lf 15033172054) (lf 3288719403) (lf 3288719403)) (node (lf 1794139) (lf 7674638242969750470664) (lf 1794139) (lf 1794139)) (node (lf 1121531563521802424) (lf 7305703380186586021930) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 47830433718291) (lf 1117018060974129252) (lf 47830433718291) (lf 47830433718291)) (node (lf 136902151184567) (lf 954868679756578880) (lf 136902151184567) (lf 136902151184567)) (node (lf 1013431976714764496) (lf 7674611223571009454092) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3227941)) (node (node (lf 10805829783) (lf 1144050653250650136) (lf 10805829783) (lf 10805829783)) (node (lf 1026937276495052932) (lf 9371999948313946046548) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925227) (lf 8781587009179482718228) (lf 1925227) (lf 1925227)) (lf 3318163))) (node (node (node (lf 1237127) (lf 10469212171) (lf 1237127) (lf 1237127)) (node (lf 12416589989) (lf 8855464070661142249516) (lf 12416589989) (lf 12416589989)) (node (lf 123159329751184) (lf 6051198663690790535176) (lf 123159329751184) (lf 123159329751184)) (node (lf 1085498367919390896) (lf 936849888300892192) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5435957257) (lf 1116998269764829248) (lf 5435957257) (lf 5435957257)) (node (lf 1450033) (lf 128657893703776) (lf 1450033) (lf 1450033)) (node (lf 990912328639266970) (lf 7674737322161552801800) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260675) (lf 8191237171017337569328) (lf 3260675) (lf 3260675))) (node (node (lf 18143619751945) (lf 1053936877918584856) (lf 18143619751945) (lf 18143619751945)) (node (lf 17114341559) (lf 9150593972437638709312) (lf 17114341559) (lf 17114341559)) (node (lf 15772475619) (lf 972891878117212172) (lf 15772475619) (lf 15772475619)) (lf 3309873)) (node (node (lf 53330676293657) (lf 8855256896282189807644) (lf 53330676293657) (lf 53330676293657)) (node (lf 5436399625) (lf 1144046255204073558) (lf 5436399625) (lf 5436399625)) (node (lf 131407411765419) (lf 7674593214670058078230) (lf 131407411765419) (lf 131407411765419)) (lf 3359083)))) (node (node (node (node (lf 548899) (lf 3252619) (lf 548899) (lf 548899)) (node (lf 3422855203) (lf 100067101294636) (lf 3422855203) (lf 3422855203)) (node (lf 1053962173196812426) (lf 9372063008604333998182) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 69826572574767) (lf 7674737329858134196246) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 81000833945388945089052676) (lf 622603) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15771984035) (lf 119859653066816) (lf 15771984035) (lf 15771984035)) (node (lf 186922681647124) (lf 7231817306008113594376) (lf 186922681647124) (lf 186922681647124)) (node (lf 2007269) (lf 891813892295540772) (lf 2007269) (lf 2007269))) (node (node (lf 3422740499) (lf 123154362794070) (lf 3422740499) (lf 3422740499)) (node (lf 8855301943827497320592) (lf 7822284278442500816950) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123710025195679) (lf 7453151215494289850380) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244303) (lf 1071971072872398928) (lf 3244303) (lf 3244303))) (node (node (lf 1946378261) (lf 1144019866924613656) (lf 1946378261) (lf 1946378261)) (node (lf 5033746499) (lf 1080987063388209228) (lf 5033746499) (lf 5033746499)) (node (lf 65428391780423) (lf 7674584206371291693076) (lf 65428391780423) (lf 65428391780423)) (lf 3195211))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 8412535047308448284716) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5302214727) (lf 1103490770289606676) (lf 5302214727) (lf 5302214727)) (node (lf 131407411994831) (lf 828753601236353050) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 647179) (lf 16107266160) (lf 647179) (lf 647179)) (node (lf 130304007577771) (lf 16643981388) (lf 130304007577771) (lf 130304007577771)) (node (lf 47834326425623) (lf 828753600028393480) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114783975) (lf 936849888703545382) (lf 17114783975) (lf 17114783975))) (node (node (lf 83418980732527781374738436) (lf 1144034160575987723) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107957911) (lf 1080963973643943990) (lf 101717107957911) (lf 101717107957911)) (node (lf 1585320401457250336) (lf 828750301761896460) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162395) (lf 972888583474593862) (lf 3162395) (lf 3162395))) (node (node (lf 990879889489084564) (lf 1008926169741606936) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 6778560579) (lf 1117009263874195540) (lf 6778560579) (lf 6778560579)) (node (lf 9076870067985174806694) (lf 118759605043220) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359063))) (node (node (node (lf 10000375941) (lf 9060401176) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912193109417990) (lf 9150539918246993887276) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8781650092566125297862) (lf 134704671539270) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1657386792661942320) (lf 972867690203217952) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1695879) (lf 1053942375476805643) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 16107044950) (lf 7449468971) (lf 7449468971)) (node (lf 1558297154224275482) (lf 909828288926007304) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 2089087) (lf 7305793452179133595690) (lf 2089087) (lf 2089087))) (node (node (lf 47832447049751) (lf 1080992560946429963) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466539) (lf 1080969471202000960) (lf 1466539) (lf 1466539)) (node (lf 1013430876934635680) (lf 7305703363693911605260) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3227943)) (node (node (lf 1302683) (lf 105563585773596) (lf 1302683) (lf 1302683)) (node (lf 6912794691) (lf 1035947767908483158) (lf 6912794691) (lf 6912794691)) (node (lf 1630363545429098570) (lf 828750302432985110) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3440993))) (node (node (node (lf 1677795333) (lf 11543085067) (lf 1677795333) (lf 1677795333)) (node (lf 1515685) (lf 9150638997438796218412) (lf 1515685) (lf 1515685)) (node (lf 131956429430928) (lf 7231790284410349322248) (lf 131956429430928) (lf 131956429430928)) (node (lf 811091) (lf 7305793446681575456800) (lf 811091) (lf 811091))) (node (node (lf 9731940489) (lf 123151745384459) (lf 9731940489) (lf 9731940489)) (node (lf 11215908654132681342992) (lf 126459138850916) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14832853149) (lf 7674755336560062316552) (lf 14832853149) (lf 14832853149)) (node (lf 3514795) (lf 972891880533131312) (lf 3514795) (lf 3514795))) (node (node (lf 1261025489527668744) (lf 622616) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1499295) (lf 981901273039798348) (lf 1499295) (lf 1499295)) (node (lf 15772442787) (lf 7305586274501646270484) (lf 15772442787) (lf 15772442787)) (lf 3408183)) (node (node (lf 106113677910173) (lf 9371810766343270563868) (lf 106113677910173) (lf 106113677910173)) (node (lf 1663051) (lf 9150593986731289870426) (lf 1663051) (lf 1663051)) (node (lf 1062978719843958954) (lf 7231916392896497319958) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3506539)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 11543429164) (lf 11208532131) (lf 11208532131)) (node (lf 42336231399437) (lf 1103464381204840456) (lf 42336231399437) (lf 42336231399437)) (node (lf 110621361578709332567834670) (lf 972888580253368342) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 95117487743109) (lf 704519) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288703019) (lf 128655746220096) (lf 3288703019) (lf 3288703019)) (node (lf 119311307530389) (lf 6493974564656153624584) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147495) (lf 7674728330355460833316) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094675) (lf 126452897726550) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 8855301946572114755638) (lf 12282388643) (lf 12282388643)) (node (lf 140202699612319) (lf 8781316788803793485836) (lf 140202699612319) (lf 140202699612319)) (node (lf 3178773) (lf 7453376426261984362564) (lf 3178773) (lf 3178773))) (node (node (lf 2214830093) (lf 125351037075480) (lf 2214830093) (lf 2214830093)) (node (lf 13356277955) (lf 1080990361923141708) (lf 13356277955) (lf 13356277955)) (node (lf 13208400242012121219110) (lf 7305658332095684329492) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3375437))) (node (node (node (lf 2483101701) (lf 9060401163) (lf 2483101701) (lf 2483101701)) (node (lf 11611185285) (lf 9371810775139363586092) (lf 11611185285) (lf 11611185285)) (node (lf 7449731143) (lf 134702523793446) (lf 7449731143) (lf 7449731143)) (node (lf 140203773452495) (lf 8191120065332397817882) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 647215) (lf 17046683655) (lf 647215) (lf 647215)) (node (lf 130304007577741) (lf 123159530176596) (lf 130304007577741) (lf 130304007577741)) (node (lf 12618104422856248672278) (lf 972868788104249352) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2039929) (lf 7305793449980110340134) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670533) (lf 1080987064931844192) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107859607) (lf 9371954895824997842998) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025212065) (lf 972865489837752332) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293467) (lf 8781587036667273412678) (lf 3293467) (lf 3293467))) (node (node (lf 1302559) (lf 1080987063388209176) (lf 1302559) (lf 1302559)) (node (lf 5167947781) (lf 8486511196778003169364) (lf 5167947781) (lf 5167947781)) (node (lf 16712081639) (lf 7674728321559367811092) (lf 16712081639) (lf 16712081639)) (lf 3490135))) (node (node (node (lf 13221666949) (lf 125353386082328) (lf 13221666949) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 1080958476085805100) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7583965261) (lf 828739306377019400) (lf 7583965261) (lf 7583965261)) (node (lf 132507192107217) (lf 972868789714862112) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7600842271574581133446) (lf 1144014369366392839) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1450159) (lf 125358956118106) (lf 1450159) (lf 1450159)) (node (lf 121510733373595) (lf 1071957875511640072) (lf 121510733373595) (lf 121510733373595)) (node (lf 210015244632158) (lf 972891880130478122) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 819742003734659206) (lf 85767007469592) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11946770586) (lf 8043735284817523802176) (lf 11946770586) (lf 11946770586)) (node (lf 6778806339) (lf 909828289194442764) (lf 6778806339) (lf 6778806339)) (lf 3162411)) (node (node (lf 1826975) (lf 119857237147676) (lf 1826975) (lf 1826975)) (node (lf 98531217821735768159698950) (lf 1035951066443415638) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13355938164155175485482) (lf 972865490508840982) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3391845))) (node (node (node (lf 1138699) (lf 94567060389932) (lf 1138699) (lf 1138699)) (node (lf 1450121) (lf 12214517814) (lf 1450121) (lf 1450121)) (node (lf 6107619411) (lf 972858892499451912) (lf 6107619411) (lf 6107619411)) (node (lf 2023669) (lf 8781532972581023940640) (lf 2023669) (lf 2023669))) (node (node (lf 10805715081) (lf 131948912148491) (lf 10805715081) (lf 10805715081)) (node (lf 132503030849709) (lf 139653278580836) (lf 132503030849709) (lf 132503030849709)) (node (lf 1826911) (lf 999917873659625480) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 118760410644548) (lf 3211529) (lf 3211529))) (node (node (lf 10404368998033136959498) (lf 15033171992) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 17114259615) (lf 1080980466318344268) (lf 17114259615) (lf 17114259615)) (node (lf 195719848542244) (lf 7231817312605183361044) (lf 195719848542244) (lf 195719848542244)) (lf 3440961)) (node (node (lf 123705863938193) (lf 1116978477548535836) (lf 123705863938193) (lf 123705863938193)) (node (lf 58829174300739) (lf 9372063002007264231514) (lf 58829174300739) (lf 58829174300739)) (node (lf 15906726061) (lf 8781442895090918227990) (lf 15906726061) (lf 15906726061)) (lf 3342703))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 286725) (lf 286725)) (node (lf 1008911880453079196) (lf 9150566931048665137180) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 120410416439491) (lf 8634112179761805312100) (lf 120410416439491) (lf 120410416439491)) (node (lf 1957999) (lf 999900282413105174) (lf 1957999) (lf 1957999))) (node (node (lf 1155211) (lf 1053936877918584843) (lf 1155211) (lf 1155211)) (node (lf 10994466657705893576714) (lf 128655075131446) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14295916739) (lf 828744803935240200) (lf 14295916739) (lf 14295916739)) (node (lf 2023635) (lf 1071975469308297248) (lf 2023635) (lf 2023635))) (node (node (lf 14027202705) (lf 139647305891916) (lf 14027202705) (lf 14027202705)) (node (lf 16174686381) (lf 131957099724906) (lf 16174686381) (lf 16174686381)) (node (lf 69825364418591) (lf 6051198665889813790732) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195149) (lf 118760544862278) (lf 3195149) (lf 3195149))) (node (node (lf 14698127515) (lf 16643981336) (lf 14698127515) (lf 14698127515)) (node (lf 12953526449) (lf 131948912230476) (lf 12953526449) (lf 12953526449)) (node (lf 125909316706469) (lf 828750302298767380) (lf 125909316706469) (lf 125909316706469)) (lf 3293511))) (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 12013854883) (lf 128654404042796) (lf 12013854883) (lf 12013854883)) (node (lf 1495237412451287052) (lf 134704671031304) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 140203907735787) (lf 6272613645666841002010) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 774698310208405636) (lf 15301959780) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288703013) (lf 704588) (lf 3288703013) (lf 3288703013)) (node (lf 119311307415701) (lf 972865489569316872) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523800631) (lf 972891879727824932) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161207443) (lf 139647037456470) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 8265096208204882935862) (lf 30239992635415) (lf 30239992635415)) (node (lf 1144037465621381278) (lf 6272586616372495335436) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3211543) (lf 972888583340376132) (lf 3211543) (lf 3211543))) (node (node (lf 121506572230805) (lf 119852807929880) (lf 121506572230805) (lf 121506572230805)) (node (lf 14161600707) (lf 1117024657037197388) (lf 14161600707) (lf 14161600707)) (node (lf 16040911047) (lf 828759098391920660) (lf 16040911047) (lf 16040911047)) (lf 3244369))) (node (node (node (lf 2483200005) (lf 94567060045848) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 1080958476085723180) (lf 1368103) (lf 1368103)) (node (lf 16040730831) (lf 134703463465030) (lf 16040730831) (lf 16040730831)) (node (lf 9372026984762365821102) (lf 118759605092378) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1433745) (lf 100060658843659) (lf 1433745) (lf 1433745)) (node (lf 1062944631225090188) (lf 136353669906516) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16644776148) (lf 7674611221371986198536) (lf 16644776148) (lf 16644776148)) (node (lf 16712130777) (lf 972886382303821862) (lf 16712130777) (lf 16712130777))) (node (node (lf 954848892909928580) (lf 1035953267949748324) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135801968320663) (lf 9371999931821271629878) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709890961569) (lf 828755799320117260) (lf 123709890961569) (lf 123709890961569)) (node (lf 3277089) (lf 999917878491463760) (lf 3277089) (lf 3277089))) (node (node (lf 6375596059) (lf 1117021358502264856) (lf 6375596059) (lf 6375596059)) (node (lf 125358554259650) (lf 8855473099850629562452) (lf 125358554259650) (lf 125358554259650)) (node (lf 2040037) (lf 8191246162823429537812) (lf 2040037) (lf 2040037)) (lf 3490139))) (node (node (node (lf 319495) (lf 136348502523928) (lf 319495) (lf 319495)) (node (lf 12416508041) (lf 8412724198492798189612) (lf 12416508041) (lf 12416508041)) (node (lf 132506252353743) (lf 5534689829625983565832) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175177937) (lf 972874287273082912) (lf 16175177937) (lf 16175177937))) (node (node (lf 5435957261) (lf 981890277923356683) (lf 5435957261) (lf 5435957261)) (node (lf 1433767) (lf 139652607492186) (lf 1433767) (lf 1433767)) (node (lf 999920078253867210) (lf 8191237149027105013768) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162371) (lf 7305793455477668479024) (lf 3162371) (lf 3162371))) (node (node (lf 18143619768341) (lf 1144000075715018776) (lf 18143619768341) (lf 18143619768341)) (node (lf 1581231) (lf 1053947873035206720) (lf 1581231) (lf 1581231)) (node (lf 15772459235) (lf 972885281047347212) (lf 15772459235) (lf 15772459235)) (lf 3178801)) (node (node (lf 53328528777241) (lf 131951865233436) (lf 53328528777241) (lf 53328528777241)) (node (lf 1035941177349128326) (lf 1144040757645852758) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130307900137643) (lf 6272640665065582018582) (lf 130307900137643) (lf 130307900137643)) (lf 3408231)))) (node (node (node (node (lf 548875) (lf 3424627) (lf 548875) (lf 548875)) (node (lf 1335331) (lf 8855473069064303984668) (lf 1335331) (lf 1335331)) (node (lf 981897982089117834) (lf 9371999957110039068772) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856929839) (lf 7674728322658879438870) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1155085) (lf 12885426183) (lf 1155085) (lf 1155085)) (node (lf 11611234467) (lf 12885524544) (lf 11611234467) (lf 11611234467)) (node (lf 981901281160872082) (lf 972859992011096072) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1728691) (lf 828759099465662500) (lf 1728691) (lf 1728691))) (node (node (lf 1812111379) (lf 1053958870366240852) (lf 1812111379) (lf 1812111379)) (node (lf 12953460881) (lf 139654083887216) (lf 12953460881) (lf 12953460881)) (node (lf 105785658223678075989245982) (lf 828743704692031500) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326221) (lf 118760813297738) (lf 3326221) (lf 3326221))) (node (node (lf 18143888236565) (lf 1026926274868150296) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 1026940568519524428) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 972865490374623252) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457353))) (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 819749695282135084) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436465223) (lf 134704671064076) (lf 5436465223) (lf 5436465223)) (node (lf 140203907735759) (lf 7674566195271317061658) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 385041) (lf 15704342539) (lf 385041) (lf 385041)) (node (lf 11068262641749675245580) (lf 15435874380) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 9002984002601856041108) (lf 7305649318299359805448) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114800375) (lf 882806693175001126) (lf 17114800375) (lf 17114800375))) (node (node (lf 1220629) (lf 1026940568519524363) (lf 1220629) (lf 1220629)) (node (lf 1396180759362289686) (lf 9371900852629469298742) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 193520556818512) (lf 7674539165976971395084) (lf 193520556818512) (lf 193520556818512)) (node (lf 3326231) (lf 999917877686157380) (lf 3326231) (lf 3326231))) (node (node (lf 121506840682637) (lf 131948912230424) (lf 121506840682637) (lf 121506840682637)) (node (lf 8338874188302428700867) (lf 1035944469373567060) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526599) (lf 882806691967041556) (lf 131407143526599) (lf 131407143526599)) (lf 3424597))) (node (node (node (lf 10000343173) (lf 105562176487448) (lf 10000343173) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 8265096202707324796972) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14966972615) (lf 134704671522884) (lf 14966972615) (lf 14966972615)) (node (lf 62129856716849) (lf 972891879056736282) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695883) (lf 1008906381149601846) (lf 1695883) (lf 1695883)) (node (lf 3288719399) (lf 15301640278) (lf 3288719399) (lf 3288719399)) (node (lf 52232909840411) (lf 972874285662470152) (lf 52232909840411) (lf 52232909840411)) (node (lf 2007277) (lf 972874287944171562) (lf 2007277) (lf 2007277))) (node (node (lf 30238650343447) (lf 1144039658134208523) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622839) (lf 105558888251456) (lf 16711622839) (lf 16711622839)) (node (lf 1013431976714764448) (lf 972870987395973132) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3309861)) (node (node (lf 1319071) (lf 94568469331996) (lf 1319071) (lf 1319071)) (node (lf 1026937276495052932) (lf 9372026969911710318676) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61030076801099) (lf 999917874464931860) (lf 61030076801099) (lf 61030076801099)) (lf 3342687))) (node (node (node (lf 1368199) (lf 10470121500) (lf 1368199) (lf 1368199)) (node (lf 11879620745) (lf 9371972904725949218860) (lf 11879620745) (lf 11879620745)) (node (lf 131955422773392) (lf 6124985639985762959368) (lf 131955422773392) (lf 131955422773392)) (node (lf 974947) (lf 118759605141536) (lf 974947) (lf 974947))) (node (node (lf 3288604689) (lf 9060401228) (lf 3288604689) (lf 3288604689)) (node (lf 62125695688749) (lf 131956428636256) (lf 62125695688749) (lf 62125695688749)) (node (lf 999919527894007962) (lf 972886380290555912) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3318163) (lf 7674737344151785357360) (lf 3318163) (lf 3318163))) (node (node (lf 10330320810210796666888) (lf 1080958476085461016) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 17114341551) (lf 9371954901322555981888) (lf 17114341551) (lf 17114341551)) (node (lf 15504007363) (lf 6493929535256949604372) (lf 15504007363) (lf 15504007363)) (lf 3326257)) (node (node (lf 87045020344130017658339344) (lf 8412580074508629049372) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5436383241) (lf 1144050653250650198) (lf 5436383241) (lf 5436383241)) (node (lf 1071986469458690250) (lf 972868789043773462) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3391851)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 105564659515436) (lf 2886000675) (lf 2886000675)) (node (lf 8634058124478159274122) (lf 9372026982006338224234) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826438324327) (lf 972886381230080022) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 81000834017446539126980612) (lf 1138764) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8633859947400709554314) (lf 123158187999296) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1531270608053633044) (lf 7305604282303086018568) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007253) (lf 936849888569327652) (lf 2007253) (lf 2007253))) (node (node (lf 5570224147) (lf 123151745466379) (lf 5570224147) (lf 5570224147)) (node (lf 1466419) (lf 864791189785149494) (lf 1466419) (lf 1466419)) (node (lf 140202833862863) (lf 7674512144379207122956) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260687) (lf 122060287705182) (lf 3260687) (lf 3260687))) (node (node (lf 1946378253) (lf 116553870311448) (lf 1946378253) (lf 1946378253)) (node (lf 5570617411) (lf 1144037459110920268) (lf 5570617411) (lf 5570617411)) (node (lf 61029808136231) (lf 972867689397911572) (lf 61029808136231) (lf 61029808136231)) (lf 3244363))) (node (node (node (lf 1089541) (lf 9059893259) (lf 1089541) (lf 1089541)) (node (lf 11611185315) (lf 8633895976193365557292) (lf 11611185315) (lf 11611185315)) (node (lf 6375989323) (lf 1103489670912180246) (lf 6375989323) (lf 6375989323)) (node (lf 131407411994799) (lf 7305676349792728727578) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 385031) (lf 16644104312) (lf 385031) (lf 385031)) (node (lf 95119232770189) (lf 17046683724) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232641372183) (lf 7231871349203642138632) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783927) (lf 118759605190694) (lf 17114783927) (lf 17114783927))) (node (node (lf 10182981044251920580612) (lf 1026943869403299936) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12416639143) (lf 1116992771199778870) (lf 12416639143) (lf 12416639143)) (node (lf 193520556703776) (lf 7231844329804901122060) (lf 193520556703776) (lf 193520556703776)) (node (lf 3195163) (lf 8191264204709729747014) (lf 3195163) (lf 3195163))) (node (node (lf 990879889489084556) (lf 1053962166686400536) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55530505150531) (lf 1144030862041071700) (lf 55530505150531) (lf 55530505150531)) (node (lf 16175128805) (lf 999900282278887444) (lf 16175128805) (lf 16175128805)) (lf 3408215))) (node (node (node (lf 11074117765) (lf 119855827861528) (lf 11074117765) (lf 11074117765)) (node (lf 12282290339) (lf 9371900847131911159852) (lf 12282290339) (lf 12282290339)) (node (lf 1712209) (lf 134704671621200) (lf 1712209) (lf 1712209)) (node (lf 1657386792661942320) (lf 828753601639006240) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1433759) (lf 1080963975187660854) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 16643981398) (lf 7449468967) (lf 7449468967)) (node (lf 1558297154224209946) (lf 936849886690279432) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 1720444884563640414) (lf 7674728333653995716650) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 84022336846697872777953286) (lf 1144046255204073483) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1466523) (lf 1116998268757835840) (lf 1466523) (lf 1466523)) (node (lf 1859683) (lf 972874285930905612) (lf 1859683) (lf 1859683)) (lf 3260711)) (node (node (lf 14966579355) (lf 10469605404) (lf 14966579355) (lf 14966579355)) (node (lf 5839118407) (lf 1053962166686400598) (lf 5839118407) (lf 5839118407)) (node (lf 1630363545429098538) (lf 7231844335302459260950) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3490145))) (node (node (node (lf 1677860873) (lf 11543863340) (lf 1677860873) (lf 1677860873)) (node (lf 1351817) (lf 105565330604086) (lf 1351817) (lf 1351817)) (node (lf 1728595) (lf 7305577260705321746440) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 7674728328156437577760) (lf 811059) (lf 811059))) (node (node (lf 10805715085) (lf 125351037075467) (lf 10805715085) (lf 10805715085)) (node (lf 11216124826914795126800) (lf 128658162139236) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15101305045) (lf 972891877848776712) (lf 15101305045) (lf 15101305045)) (node (lf 3547567) (lf 891820490707484740) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 14227767320) (lf 1269787) (lf 1269787)) (node (lf 2089143) (lf 1008922871206674508) (lf 2089143) (lf 2089143)) (node (lf 8634112179769926238370) (lf 7674521155976508391444) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3424567)) (node (node (lf 123705863954589) (lf 85767678951452) (lf 123705863954589) (lf 123705863954589)) (node (lf 50033081294923) (lf 9371981937213971415130) (lf 50033081294923) (lf 50033081294923)) (node (lf 1071985919098699946) (lf 7305703369191469744150) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3162479)))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 119858310889516) (lf 11476967587) (lf 11476967587)) (node (lf 44535388872717) (lf 1103473177297993736) (lf 44535388872717) (lf 44535388872717)) (node (lf 110620845065368920025317422) (lf 8191264178321450680342) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 95118293082253) (lf 704523) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131661) (lf 131954281152576) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510330785989) (lf 828750301493461000) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147479) (lf 972885282657959972) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 128649974693899) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 9371810780636921724982) (lf 12282388627) (lf 12282388627)) (node (lf 1144037465621479630) (lf 828744804203675660) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3195157) (lf 7674737355146901635140) (lf 3195157) (lf 3195157))) (node (node (lf 1946329101) (lf 126450682920984) (lf 1946329101) (lf 1946329101)) (node (lf 13624713411) (lf 1144040757645852748) (lf 13624713411) (lf 13624713411)) (node (lf 13208400238163494748198) (lf 7674593213570546450452) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3391821))) (node (node (node (lf 4630585349) (lf 123154362793995) (lf 4630585349) (lf 4630585349)) (node (lf 15369347237) (lf 954857684640301100) (lf 15369347237) (lf 15369347237)) (node (lf 7449862223) (lf 1103490771497566246) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452463) (lf 7453277323980437848090) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 81605370723245044590002182) (lf 17046757502) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130303739076749) (lf 125358553464916) (lf 130303739076749) (lf 130303739076749)) (node (lf 12618104419007622332438) (lf 828755799051681800) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 25233924214) (lf 7674728331454972461094) (lf 25233924214) (lf 25233924214))) (node (node (lf 85771907383428) (lf 1080987063388209163) (lf 85771907383428) (lf 85771907383428)) (node (lf 12282388647) (lf 9371972910223507357750) (lf 12282388647) (lf 12282388647)) (node (lf 123710025179345) (lf 7231862344203410636812) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326235) (lf 999917877820375110) (lf 3326235) (lf 3326235))) (node (node (lf 2214846491) (lf 1144037459110920216) (lf 2214846491) (lf 2214846491)) (node (lf 6778691653) (lf 8855464092651374805076) (lf 6778691653) (lf 6778691653)) (node (lf 1974503) (lf 972885281584218132) (lf 1974503) (lf 1974503)) (lf 3359067))) (node (node (node (lf 13221798021) (lf 125353654517784) (lf 13221798021) (lf 13221798021)) (node (lf 12416508069) (lf 8412697176895033917484) (lf 12416508069) (lf 12416508069)) (node (lf 62128917192781) (lf 7231754255613330292744) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107185) (lf 7305676353091263610912) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1187857) (lf 105558217064459) (lf 1187857) (lf 1187857)) (node (lf 16040468655) (lf 126458467762266) (lf 16040468655) (lf 16040468655)) (node (lf 122610245066955) (lf 7305793433487435923464) (lf 122610245066955) (lf 122610245066955)) (node (lf 17114783983) (lf 882806693846089776) (lf 17114783983) (lf 17114783983))) (node (node (lf 86871553228934) (lf 954848888546885656) (lf 86871553228934) (lf 86871553228934)) (node (lf 532525) (lf 8634031095177303195712) (lf 532525) (lf 532525)) (node (lf 6778806307) (lf 936849886958714892) (lf 6778806307) (lf 6778806307)) (lf 3195179)) (node (node (lf 1318945) (lf 123155772080156) (lf 1318945) (lf 1318945)) (node (lf 113263053914246) (lf 1080987063388209238) (lf 113263053914246) (lf 113263053914246)) (node (lf 131407546245347) (lf 828752501456273430) (lf 131407546245347) (lf 131407546245347)) (lf 3424613))) (node (node (node (lf 106507) (lf 981879282806915083) (lf 106507) (lf 106507)) (node (lf 1515657) (lf 119858981978166) (lf 1515657) (lf 1515657)) (node (lf 5839151171) (lf 8191020976244990836744) (lf 5839151171) (lf 5839151171)) (node (lf 2007267) (lf 7674737335355692335136) (lf 2007267) (lf 2007267))) (node (node (lf 11879456905) (lf 136348502523980) (lf 11879456905) (lf 11879456905)) (node (lf 12953460911) (lf 128658296356966) (lf 12953460911) (lf 12953460911)) (node (lf 53332690034775) (lf 1071975467697684488) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227913) (lf 999906881764573252) (lf 3227913) (lf 3227913))) (node (node (lf 10671595675) (lf 15301640216) (lf 10671595675) (lf 10671595675)) (node (lf 1144019870683611294) (lf 1144030862041055308) (lf 1144019870683611294) (lf 1144019870683611294)) (node (lf 1603336999258325028) (lf 7305604288900155785236) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457347)) (node (node (lf 123708011454621) (lf 1144000075715411996) (lf 123708011454621) (lf 123708011454621)) (node (lf 99739700883462732043010058) (lf 9371981940512506298464) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177957) (lf 882806692101259286) (lf 16175177957) (lf 16175177957)) (lf 3375473))))) (node (node (node (node (node (lf 548869) (lf 3506545) (lf 548869) (lf 548869)) (node (lf 8265006124671624773776) (lf 8486511165991677591580) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 129206509461699) (lf 8855473108646722584676) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129856929895) (lf 1071957876451164182) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1269899) (lf 1116987274648551468) (lf 1269899) (lf 1269899)) (node (lf 90068884478223274941366282) (lf 131953610063926) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916691) (lf 7231799291609604079624) (lf 14295916691) (lf 14295916691)) (node (lf 2023603) (lf 828753601907441700) (lf 2023603) (lf 2023603))) (node (node (lf 7674638256168252833928) (lf 116557292945492) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106114751766673) (lf 136355146301546) (lf 106114751766673) (lf 106114751766673)) (node (lf 105784551419033653416149022) (lf 6124985642184786214924) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244301) (lf 999907981276201030) (lf 3244301) (lf 3244301))) (node (node (lf 14698111123) (lf 17046683672) (lf 14698111123) (lf 14698111123)) (node (lf 12953526433) (lf 136347495612492) (lf 12953526433) (lf 12953526433)) (node (lf 15906676933) (lf 7231844334202947633172) (lf 15906676933) (lf 15906676933)) (lf 3342663))) (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 15235080355) (lf 131952938975276) (lf 15235080355) (lf 15235080355)) (node (lf 1495239061920055308) (lf 1103503963624030216) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507192090831) (lf 7231844337501482516506) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 774704907479523466) (lf 15435874315) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 26941055082509) (lf 14630469708) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510330671253) (lf 8191075019440519381000) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986798679) (lf 8191291207615796346916) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013756563) (lf 139646433148939) (lf 12013756563) (lf 12013756563)) (node (lf 65424633159703) (lf 8486457137089800208438) (lf 65424633159703) (lf 65424633159703)) (node (lf 1144036915530023070) (lf 7231817308207136849932) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3227927) (lf 972891881875308612) (lf 3227927) (lf 3227927))) (node (node (lf 121506572230797) (lf 123151745466392) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235342531) (lf 1144046255204073548) (lf 15235342531) (lf 15235342531)) (node (lf 16040911015) (lf 7231916391796985692180) (lf 16040911015) (lf 16040911015)) (lf 3342673))) (node (node (node (lf 4630683653) (lf 196615) (lf 4630683653) (lf 4630683653)) (node (lf 30239724199971) (lf 1116987273641558060) (lf 30239724199971) (lf 30239724199971)) (node (lf 13893198023) (lf 134704134553680) (lf 13893198023) (lf 13893198023)) (node (lf 9372026984762097385646) (lf 972885281986871322) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1695889) (lf 954863182198259723) (lf 1695889) (lf 1695889)) (node (lf 1062946280693858444) (lf 139652204838996) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16644833497) (lf 7231916385199915925512) (lf 16644833497) (lf 16644833497)) (node (lf 16712130745) (lf 972891879862042662) (lf 16712130745) (lf 16712130745))) (node (node (lf 116558702747780) (lf 1053967664244621323) (lf 116558702747780) (lf 116558702747780)) (node (lf 9076626847213796245654) (lf 9372026953419035902006) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709890896033) (lf 7305676342096147333132) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178789) (lf 1071975472529522768) (lf 3178789) (lf 3178789))) (node (node (lf 6375596055) (lf 1144042956669141016) (lf 6375596055) (lf 6375596055)) (node (lf 116561454579844) (lf 9371981933915436531796) (lf 116561454579844) (lf 116561454579844)) (node (lf 2040049) (lf 972891878654083092) (lf 2040049) (lf 2040049)) (lf 3211615))) (node (node (node (lf 581639) (lf 139647037456408) (lf 581639) (lf 581639)) (node (lf 1515687) (lf 8855446056262632734764) (lf 1515687) (lf 1515687)) (node (lf 132506252353681) (lf 5682263782215928414216) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175177905) (lf 882806692772347936) (lf 16175177905) (lf 16175177905))) (node (node (lf 2214731785) (lf 1008911878707740736) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 125359358771296) (lf 16040452263) (lf 16040452263)) (node (lf 999920078253867162) (lf 8781532959386884407304) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195139) (lf 7674728336952530599984) (lf 3195139) (lf 3195139))) (node (node (lf 13745439023113) (lf 11543085080) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581215) (lf 8412697187890150195264) (lf 1581215) (lf 1581215)) (node (lf 15369789635) (lf 7674737324360576057356) (lf 15369789635) (lf 15369789635)) (lf 3211569)) (node (node (lf 53330676293661) (lf 136349911810076) (lf 53330676293661) (lf 53330676293661)) (node (lf 5436399685) (lf 1117021358502264918) (lf 5436399685) (lf 5436399685)) (node (lf 131407411962059) (lf 828753600967917590) (lf 131407411962059) (lf 131407411962059)) (lf 3424615)))) (node (node (node (node (lf 286739) (lf 3473779) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 9150638988642703196188) (lf 2617548835) (lf 2617548835)) (node (lf 1053955576127045770) (lf 9372026978707803340900) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 69826572574823) (lf 972885281718435862) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 42334217805837) (lf 12886007872) (lf 42334217805837) (lf 42334217805837)) (node (lf 129204227498147) (lf 116561118134336) (lf 129204227498147) (lf 129204227498147)) (node (lf 1744981) (lf 8191029983444245594120) (lf 1744981) (lf 1744981)) (node (lf 1108019663920054450) (lf 972874287541518372) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 3422724115) (lf 1144030862041055239) (lf 3422724115) (lf 3422724115)) (node (lf 16174817457) (lf 139654620758136) (lf 16174817457) (lf 16174817457)) (node (lf 123710025195727) (lf 7231790286609372577804) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162383) (lf 118761215950928) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236557) (lf 1053947873035026456) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 1117012562409111628) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 8191075026037589147668) (lf 1892455) (lf 1892455)) (lf 3490121))) (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 7822239236948668891180) (lf 1351717) (lf 1351717)) (node (lf 6376005711) (lf 134702523645972) (lf 6376005711) (lf 6376005711)) (node (lf 140203907735727) (lf 972865490777276442) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 647185) (lf 15704612970) (lf 647185) (lf 647185)) (node (lf 97318390292645) (lf 15704342604) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002017000365523092) (lf 7674584199774221926408) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130791) (lf 891813892429758502) (lf 16712130791) (lf 16712130791))) (node (node (lf 46731190542357) (lf 1053962166686400523) (lf 46731190542357) (lf 46731190542357)) (node (lf 1396180759362191382) (lf 1026920777310191670) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 193520556818464) (lf 972862191302819852) (lf 193520556818464) (lf 193520556818464)) (node (lf 3424537) (lf 1071975471724216388) (lf 3424537) (lf 3424537))) (node (node (lf 121506572181645) (lf 136347495612440) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613893) (lf 1053958868151484500) (lf 1613893) (lf 1613893)) (node (lf 135805726941383) (lf 891813891221798932) (lf 135805726941383) (lf 135805726941383)) (lf 3473749))) (node (node (node (lf 11074084997) (lf 9060319256) (lf 11074084997) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 8486457131592242069548) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040714439) (lf 1103503967650562116) (lf 16040714439) (lf 16040714439)) (node (lf 202317723713616) (lf 828752502127362080) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1302663) (lf 1008906378532012043) (lf 1302663) (lf 1302663)) (node (lf 7449485359) (lf 15435874390) (lf 7449485359) (lf 7449485359)) (node (lf 50033349713947) (lf 882806691161735176) (lf 50033349713947) (lf 50033349713947)) (node (lf 1941725) (lf 882806693443436586) (lf 1941725) (lf 1941725))) (node (node (lf 47830836387863) (lf 1144039659006836836) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711688377) (lf 981890277923455040) (lf 16711688377) (lf 16711688377)) (node (lf 1013431976714698912) (lf 8191120057635816423436) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3162407)) (node (node (lf 14966595743) (lf 9371720694350722990108) (lf 14966595743) (lf 14966595743)) (node (lf 125358554259588) (lf 9372062998708729348180) (lf 125358554259588) (lf 125358554259588)) (node (lf 61030076604459) (lf 972862191973908502) (lf 61030076604459) (lf 61030076604459)) (lf 3375457))) (node (node (node (lf 1630343) (lf 85770967285788) (lf 1630343) (lf 1630343)) (node (lf 1450149) (lf 8855473077860397006892) (lf 1450149) (lf 1450149)) (node (lf 1080987069898670224) (lf 6493920521460625080328) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 974931) (lf 999900283084193824) (lf 974931) (lf 974931))) (node (node (lf 5436088337) (lf 119852807847947) (lf 5436088337) (lf 5436088337)) (node (lf 62126769446957) (lf 136354475212896) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101305051) (lf 8191246156226359771144) (lf 15101305051) (lf 15101305051)) (node (lf 3350935) (lf 972886382974910512) (lf 3350935) (lf 3350935))) (node (node (lf 1261025489527685140) (lf 1116987273641295896) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 17114341535) (lf 8634112159970596012096) (lf 17114341535) (lf 17114341535)) (node (lf 15504007331) (lf 828744804740546580) (lf 15504007331) (lf 15504007331)) (lf 3309875)) (node (node (lf 87046200935750735069642768) (lf 8486367050803601473564) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 180325276237892) (lf 8486511200076538052698) (lf 180325276237892) (lf 180325276237892)) (node (lf 1071986469458690218) (lf 7231889371298733047830) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3441003)))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (node (lf 3422871587) (lf 11543347244) (lf 3422871587) (lf 3422871587)) (node (lf 44535388921925) (lf 9372063010803357253738) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076833871) (lf 8191246163922941165590) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 81000834017453136196747268) (lf 14228185172) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1417261) (lf 125357211287616) (lf 1417261) (lf 1417261)) (node (lf 186922681532436) (lf 7674539163777948139528) (lf 186922681532436) (lf 186922681532436)) (node (lf 2023543) (lf 118759605174308) (lf 2023543) (lf 2023543))) (node (node (lf 3422773267) (lf 125351037157387) (lf 3422773267) (lf 3422773267)) (node (lf 1378131176212152338) (lf 8265006136212335362102) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 140202833862815) (lf 972858892767887372) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293455) (lf 130856380727406) (lf 3293455) (lf 3293455))) (node (node (lf 18143888187405) (lf 5771984920) (lf 18143888187405) (lf 18143888187405)) (node (lf 6644359235) (lf 1117018059967332428) (lf 6644359235) (lf 6644359235)) (node (lf 65427854647335) (lf 828753600833699860) (lf 65427854647335) (lf 65427854647335)) (lf 3293515))) (node (node (node (lf 872488965) (lf 85770966892555) (lf 872488965) (lf 872488965)) (node (lf 15369281699) (lf 8855256905078282829868) (lf 15369281699) (lf 15369281699)) (node (lf 7449731147) (lf 1103490770423824406) (lf 7449731147) (lf 7449731147)) (node (lf 140203773485263) (lf 7453250302382673575962) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 385055) (lf 16643981323) (lf 385055) (lf 385055)) (node (lf 130303739125901) (lf 14227783764) (lf 130303739125901) (lf 130303739125901)) (node (lf 65426780905495) (lf 7305658325498614562824) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781943) (lf 999900283486847014) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182981046450943836164) (lf 1035951068658057312) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12416639127) (lf 8855419040162426601526) (lf 12416639127) (lf 12416639127)) (node (lf 123710025212121) (lf 7305631306099873546252) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244315) (lf 972891882009526342) (lf 3244315) (lf 3244315))) (node (node (lf 990878240020267148) (lf 1144034160575987736) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5704884293) (lf 8486484175180238897236) (lf 5704884293) (lf 5704884293)) (node (lf 16711999717) (lf 1071957876316946452) (lf 16711999717) (lf 16711999717)) (lf 3424599))) (node (node (node (lf 13221601413) (lf 123154362794008) (lf 13221601413) (lf 13221601413)) (node (lf 15503515811) (lf 1026915279752052780) (lf 15503515811) (lf 15503515811)) (node (lf 7583965263) (lf 5460866824533992112136) (lf 7583965263) (lf 7583965263)) (node (lf 202317723467824) (lf 7231871362397781671968) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1695903) (lf 1080963973643681803) (lf 1695903) (lf 1695903)) (node (lf 11879702699) (lf 17046683734) (lf 11879702699) (lf 11879702699)) (node (lf 1558295504352788506) (lf 118759604944904) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 210015244697710) (lf 7453376411968333201450) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 84023517438318590189256710) (lf 1144046256076603504) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1400987) (lf 1144019866924712000) (lf 1400987) (lf 1400987)) (node (lf 6913040483) (lf 882806691430170636) (lf 6913040483) (lf 6913040483)) (lf 3309863)) (node (node (lf 1302679) (lf 116558702215196) (lf 1302679) (lf 1302679)) (node (lf 6912860231) (lf 1080983764853276758) (lf 6912860231) (lf 6912860231)) (node (lf 1630363545428901930) (lf 7305631311597431685142) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3514795))) (node (node (node (lf 9739988966106397196292) (lf 94563100622859) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416589961) (lf 12214435894) (lf 12416589961) (lf 12416589961)) (node (lf 5839167571) (lf 7453151213295266594824) (lf 5839167571) (lf 5839167571)) (node (lf 679987) (lf 972885282389524512) (lf 679987) (lf 679987))) (node (node (lf 11879456909) (lf 128649974611979) (lf 11879456909) (lf 11879456909)) (node (lf 11216124835161333678096) (lf 131956697071716) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 15101304989) (lf 8191291192222633558024) (lf 15101304989) (lf 15101304989)) (node (lf 3383707) (lf 909834889216999492) (lf 3383707) (lf 3383707))) (node (node (lf 10404098780955983101962) (lf 704536) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 2089135) (lf 1035944469373550668) (lf 2089135) (lf 2089135)) (node (lf 1876069) (lf 972859992816402452) (lf 1876069) (lf 1876069)) (lf 3522871)) (node (node (lf 123708011454623) (lf 1026906483658948636) (lf 123708011454623) (lf 123708011454623)) (node (lf 50032947060803) (lf 9150639022727563657306) (lf 50032947060803) (lf 50032947060803)) (node (lf 16175177963) (lf 7674638250666331865110) (lf 16175177963) (lf 16175177963)) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 123156845821996) (lf 12013838499) (lf 12013838499)) (node (lf 1495239061920104516) (lf 134702523547656) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 110621361578709332299202606) (lf 972891878788300822) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 95118293049477) (lf 14630469643) (lf 95118293049477) (lf 95118293049477)) (node (lf 3020251173) (lf 136352327729216) (lf 3020251173) (lf 3020251173)) (node (lf 117112149942421) (lf 7231844327605877866504) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147447) (lf 8191237164420267802660) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 131950455947350) (lf 14161191059) (lf 14161191059)) (node (lf 1466531) (lf 1080963973643862070) (lf 1466531) (lf 1466531)) (node (lf 1008928926708908190) (lf 7305586270103599759372) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227925) (lf 972886384317087812) (lf 3227925) (lf 3227925))) (node (node (lf 88521223397525) (lf 131948912148504) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161584323) (lf 1080992560946430028) (lf 14161584323) (lf 14161584323)) (node (lf 16040911075) (lf 972868788909555732) (lf 16040911075) (lf 16040911075)) (lf 3440973))) (node (node (node (lf 1409392645) (lf 125353386082315) (lf 1409392645) (lf 1409392645)) (node (lf 15369281669) (lf 94563771973676) (lf 15369281669) (lf 15369281669)) (node (lf 14027448523) (lf 134704671277094) (lf 14027448523) (lf 14027448523)) (node (lf 9372026984762366017742) (lf 882806692369694746) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1187979) (lf 17046683659) (lf 1187979) (lf 1187979)) (node (lf 792728653582860428) (lf 126458065109076) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 136904298930389) (lf 7231889363602151653384) (lf 136904298930389) (lf 136904298930389)) (node (lf 25233924214) (lf 972885282792177702) (lf 25233924214) (lf 25233924214))) (node (node (lf 954848892909928580) (lf 1117015861950873696) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12282388631) (lf 9371981917422762115126) (lf 12282388631) (lf 12282388631)) (node (lf 123710025179297) (lf 972867688861040652) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178785) (lf 1071975471858434118) (lf 3178785) (lf 3178785))) (node (node (lf 2214846487) (lf 1035953265466703896) (lf 2214846487) (lf 2214846487)) (node (lf 55531042086981) (lf 9150611997831264501844) (lf 55531042086981) (lf 55531042086981)) (node (lf 2040039) (lf 8191237155624174780436) (lf 2040039) (lf 2040039)) (lf 3391835))) (node (node (node (lf 1105927) (lf 126452897726488) (lf 1105927) (lf 1105927)) (node (lf 11208532105) (lf 8855419034664868462636) (lf 11208532105) (lf 11208532105)) (node (lf 7584096337) (lf 7305541231908302716936) (lf 7584096337) (lf 7584096337)) (node (lf 16175194321) (lf 828759099197227040) (lf 16175194321) (lf 16175194321))) (node (node (lf 1140957193) (lf 954868683179196480) (lf 1140957193) (lf 1140957193)) (node (lf 11745452199) (lf 128657491050586) (lf 11745452199) (lf 11745452199)) (node (lf 122610245066907) (lf 7453367386077380771848) (lf 122610245066907) (lf 122610245066907)) (node (lf 17114783967) (lf 891813893100847152) (lf 17114783967) (lf 17114783967))) (node (node (lf 100065692762246) (lf 1026906483658555416) (lf 100065692762246) (lf 100065692762246)) (node (lf 532509) (lf 9150539929242110165056) (lf 532509) (lf 532509)) (node (lf 7181492323) (lf 118759604977676) (lf 7181492323) (lf 7181492323)) (lf 3244331)) (node (node (lf 18144022470681) (lf 125354795368476) (lf 18144022470681) (lf 18144022470681)) (node (lf 1035941177349128326) (lf 1117015860944044118) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407546245323) (lf 7231862349700968775702) (lf 131407546245323) (lf 131407546245323)) (lf 3457381))) (node (node (node (lf 221195) (lf 1008900880973791243) (lf 221195) (lf 221195)) (node (lf 828759099600830600) (lf 123157516910646) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5839151123) (lf 8781316786604770230280) (lf 5839151123) (lf 5839151123)) (node (lf 2007251) (lf 972886381901168672) (lf 2007251) (lf 2007251))) (node (node (lf 14026940553) (lf 139646433067015) (lf 14026940553) (lf 14026940553)) (node (lf 132504104607919) (lf 131956831289446) (lf 132504104607919) (lf 132504104607919)) (node (lf 69825498701915) (lf 5534689831825006821388) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260681) (lf 1071964475802632260) (lf 3260681) (lf 3260681))) (node (node (lf 120407194837147) (lf 15435874328) (lf 120407194837147) (lf 120407194837147)) (node (lf 1581121) (lf 123151745466444) (lf 1581121) (lf 1581121)) (node (lf 1603336999258325028) (lf 7674539170375017906196) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3211591)) (node (node (lf 123708011454609) (lf 8855392004271011168284) (lf 123708011454609) (lf 123708011454609)) (node (lf 99740291179273090748661770) (lf 9371999954911015813216) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177901) (lf 891813891356016662) (lf 16175177901) (lf 16175177901)) (lf 3408241))))))
set_option maxRecDepth 524288 in
private def p35036 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5ac01c818d207d3f560328fd4a0fb06f483e504d88824132815c1cd20553d8e0378f629ee7040c7b9440d81161032054c0850151029604280a4881f022c20744138116104a12dc06d04b50a56044829489571a54255416380d6058a050c0850141029e04280a682bb01ac0ae458d8d261632258c695096112b634a84ac89531a5425444af8d2a12ba365c6910d9504a604381288313021c0c443e180de0f821f1c06f07c53e261d18f88a10301447bb422380da088a83fc2e9205d07b63a181eca07f40fc03b507d80fe04340c68176a0f715c4019504f8232057e035815ea04b03a48124fff8396058603581608ec303d4051c08501451d76143875d0ec220943e587670e160bcc048837f209d3e4e7ff875c82b701ac0e5815b003601ac7c94f7d8a823df203cc04b00d201e283cc58b07910f7e010802f07bd41de2a48470a0eb15143685073839e14fc10143e580de0f92838c6c9098d41be29f81cf0a4941b67ca8524a0d717ec1615069820611b23ccc7790f311cce4118732a0cf01f407182a700820242832c10b02ca0552831c08703aa4162830c02f00360f2a82fc03107993d9e0288f66a0bb0b8c3244715854e038c7e9424f80ca093a05ec7150179416e082844101b5416608290578886036a82ad0170129414e17e80daa0a31cd43bf504f83160802826c06d0b560f8a7fbcff701793f561688fd4a0971dfc3c9c8250f251046045841086170c2c06d4ff9817a3fe40ab441581161052824c4430a4d411e37e875e8e331c6405e500580c205a40ab470f8e1e02f27ebcfd7049d202e413880b0cf13fa6030803b00ed1cae0b480e7059a1caa3abc0611fc91cae030872b0f961d5c126800f000a3fa2395c0610e021cac8024ff79fee094a822c7270e6d3fbe00a80bd1fde1b9a821c06b03b20572820c11920591e1e3bc8786a02f405c05e47118e2202f281fd02903d940f637e8706a07711ec27e84d2850b020414250398f4e1de438650378ec21f2c38550358d3213fc37a5021810a03dc15c90208ef720643bd46ef8dde1e9a379c6f30f6111ce239852ea06720b43dfc8270f7d206640d88188e2f1c5c05e47ab904e1eaa818c6a30a021b62401c0f5100520a641588291f951c7638e88250df540be22280daa02703cc809502d80d6075c19b815aa0570e1c07d82008eb7208c3ad475390261d4a814c7430dfb204c37e502580ca40920acc063017a3fe40ac5027820615241045025807201da382c8250e091d963b282f4a0473d5c3ec4fdf8af619e47ef87d8a0430154050500d8102019410a900d050e1d4480fc8250eb93fde7fb8752a03b07f41c5501b80ca403280cc1bd031e02f404990178e1e208c381501581c60a9c17a5013810a012c0505011809601340db46ef817a1bbc38c47138e2602f23c0c8130f01403e3ab87cb0f09403610a824ea0170e4c25a83daa013036c013815ca00f01347bb500580ee000c0aa500381220bcc800c7051fff20943b34ffd81163fee21f80da8ed71dac05e472790261c9a7fcc7271fef204c389476b8e2a1ca40aa46ed8dda1daa7fac6151445200e04281a910051c8e41187229fe7018c01d80e702d23f9603b8f59817a3d6437c47398fee1ce23a7cfe50e9d3fc6411874e8e6b209439a4fef904a1c427f6c73f03dd3fae07681ed017a3d6439f4fe982aa01dc7f3c7231fcb208c37c4fe38e823f86412871c9fbf20ac4044fdd81da3f4a7edc6ed0ead3f6641687ed904e1fb27ebc757017a1bb438b4fd5842a09327e9c2f30ecb02f43b28f5990461c3a401c05301411bc6378880280f303cc03c47778d323d6237ac45f1f4d089e37a8776844b0894113868e9fa31ec436086f38de6207a37bc6f710513f3e0f2852e9f9b1a6c35e4fcb8d321b6237bc6f7102a1b027e4c6a707b212e21a5c6b10d220d2c3654fc78d321b027e2cf8b00653f0e3d684929f831a9436c4fbf8f9e14ba3b8c82b0ee13ef629687ab104e1f427ddc1510659203640686788f5b206c3d647318de61cc27dcc385070e19ac36786c90aa53ede3d487bd90561ef27dac7bd105620527d9c1fd0aa53ec625c87b38f520c4641587b285ff0c4417f80da9f5f19643684fad8d563eae0a884ba9f531b54327882910561ff27d3c6bd1f4b14b4239c81910361f4a234c469018e11ca7d1c47709213e8600d802f078d3e7e6b282a71dd1087e10f821d06b53e761ad8089043a0b8414a4f6d87463db27cdc08b088e0e8c20a4f99823204f27cbc74f10461d927cac0c701ae080a1eec06f07b93e4e07d80788e531fdc3944f9187be3e3e2d085a90d1d3e3606680d300653e2e10f82210d1d3e26037844707b93e1e36484c89f0b01a408180789f0703ec0e582009f03114406d4f7f823e12327bec4431ef7073c28f4f798856118a7bbc0fb041701a403c42058416030c1024f758d221ab43654f738a823dc622184709edf0b743234f6d8116111c2064f6b8a8e1b427b4c5390da13d96045839d1ec91486037839b07bd147629080d70a393d9e03480ff00f13d9621f840c9ec711041ee4f6187f2175a7afc6bf0af63d7640b87db904e1f6a7adc3f909ad3d6635f86d7102a3d5e41588289eab1a743604129825206227a9c69f0d813d46242848700650b7e17786568447088c16f825a9e9f13f423d84d09e9b11647a5c3d907dd) (ReplayFast.packedGroup 6 0x2072338d03309a50cbe08180f51a290ca61948671065d46fe14c8284a37b00dc20c8092a37713341fe51b987da383a0bbc16702ed46de02c8142a1a3070c86851b5a0ca1c1a81ed03d012146ce04482e101b546c60748076a08b042c0888d009ff3018c7fc4177821606440e18177208a055a823d047050946be14e91ad842a0a128d5c0c7018a1b843224f9385960bcc7c98284850f0b2c1088299050d46a680082f4a34f193417b51a583a204840b15179888e45e28d1c7c510661f0c3f586090ba6468633686d4a33f0aec07b80a4a33b1b3c0d9853f09cd46668cc838aa33711747d45199a192154a8cbc5570af5465623b8492a3271f343ec518b88ee462a7efc5571fbd46462809031231f14bc8c6c7d51065462e818849323131eb4417518786020e2a8c2c4f50da1051e27a84a88283051c00d8140a307182436b518185c20df28bfc50f081d45f624184a8a2f717dc368517987460f928bbc6010da145d62bc91738fba1fba1e7c10304110f161e2801f079d45c63e187a1084945be2788483095545b63d587db0af219cc248516b877e10928b4c483095d459e34986d0a2cb06140db51638f3a1f428aad1550bad45863d68490a2bf1fac2ec515d85220d6a2ebc6090bad456e2b285eca2b31a04368515789e6453a8aac7e30f35454e3d5850122a31f44296514f830a139a8a6c4ff09a9447e88f87d29f8701fc041911708f23f0c3e0514b8bf61b428a4c30f0715451e40b86c0a28b07ac29a51438ad2159c01951418906139289fc68509c944f604180810bad0c2e17d830aa27719ec368462f8c5e18b406d91352273119c2a751378c5e036a89ac1fb03ea036a899c2910bdd44c63d087c2a25f0c24335512d810601f4892512b8106020488c51298d7a449e40c87eea24b11742115123a07644863e0911f90321b0288ec4432237119c06d51198ab2176288bc47909ad1e1603287850f023f6c88ac7130016093a889c083086e1c3a888c08501ea036a887c0570145415e0e7810320ad44360cb8090a21715ac2f6510989ee06e2883ceef220b0fa477451038096028a880c4450c8543fe04385150a22036c0108188a1fb137c094503785a2085481b50bb8bf242ea87dc0d908d943e60e68208a1ef075c0ae50f58a861b4283dc57320f53d0e265851e9e6b110c29245af8b5e10bc21c8f308b5f3d0c2168f348b5b16b42d7868ea1e715d4347465d8cba0c4a878c053014543be34a86d0a1db13e436850eb839a0802874c3a7074a1a3a873c1ad0145439680683c6a1c706b4368508b857602927c1d08b1f05438631686e28e9f083c7f4874f0499437e217870ea1bb0e6c7b150db80d6075c06d50d98c6e1b8a86bc64b0c3943562fb86250be1434e06f803700ed43460888176a19f15247c350cd86fa0c641ad50cb86ce036a864c2db03b641627c0c1db1f01431e07e820aa18b191c322856b0be5430e31380daa0ff075c035907ea183057485fc02f07b942be0f780930e0a1d023b7c451215d0e661cc876e9f030ba47c050bd889a0f8a85dc5650be542e638f8706a16f17dc2f950b582320572814d02903dd42ce1cd90b1889a0f72857c6e1213542b620e8092802b055c3948014a153429c85450ab888211aa854c0f508d9429e33286d0a14b03e40d780a2a11f0b2c8479024a1470e6c1ee50a187360f1a84fc0310791423e84786f8a13b1a443684fed8e1e3fb284dc2e90c8d423e10a908e8ebb03a41658081053a00dc3ae5099866e425e0eb8160a12b0af436850939f16090a848c44f0a41423e3ad828a809f013c105508d8232058a845c20909ee06da844c6e105d20df2843c58b079542163dd8678a1071ef426850658dfa01da82dc0f9014941562c5839b079540de0489037050d40667f38076a01b0e841cf868ea0171f542965005828613e40da5003859a3fde0718041054e209a7f9c10308d53f5e02981a90ec13e463a8901f051520ae14b80a4904f01f4801471580fa1c52412c07d20a9208e0328fd6903701947fb481381c24062408c06f1f21203e026820a901b06fc7f94809886a402a402c1bf20c91fee037905a8ff306fc802472b837e1caa3fbc2d1201901de030807682ef01fc0bb424d80ca093204ac07d0129025e03e8096850f0204143417980fe05e20bdc07f02f5024603e809087ff020c1ff43db80ce0f6a128c06504a1094e032825282af018c0ab415580c605521fec08307f910060418400812701f404947f588ba107a145c0810515100e04184028513020414447f1903620323f3c81b0fcd1ede40d87b68f17206c3c5477590361dd2397c81b0e5d1f7640d87dc8f3b209c3ce4763904e1d8a374c8130dd11d2e409874a8e3f204c38f470f90461c3a372c8230dc91f5e41187f48f23208c3c847d58fae1f523e2c7d70f891eee3eb87ba8f631f5c3d847a38fae1e8a3c7c7d70f1d0e6640283988fd720143f847e9900a1fa23d0c8050f411e36402878c8fbf20143ef46eb90561baa3f1c82b0fd51f3641587e28ef31de43fd47cb8ef21f323d3c7790f4d0c5e3e583168f931f2c3fc474d8f961d323bec7f70f911d163fb87448dcf20943734749904a1d2233cc8110cf11dbe40786788dd7202433c43998efa0e6218bc76f062d005637580148dd31ba400a46e78dce0052372c6e5002940fe03081bd01d2)) (q (ReplayFast.packedGroup 6 0x4b5c1f68e5b08b2117c42f806f098e3c7c012801711f24b862e183c8a5bf05a473952dd8b0e1b4296dc06f00d6375c0b38d88a5b31a6436a52d780de396c03492c119d94b56241851e9cb7117c72d845911f14b4e1c38208a5a3172413c82730b1e331c65592cf841e4a22966c025002e17f41e452cb894a132272dc3e707d601a472d8ce32583217c263529981a60094460529387260ff28f2c1c323c9396e01280171cb6170c1e54e5ba526034c0678695253237b495f851e87ef01b40348cbb00be33f472d82d507ed4afe27886d0a5334a4c25090eea52b1b44949c025002e42e62c383c8919b024c85c8132918317dc207485f819e0304034885f11822334364929504124a641f583e7199e129446892930b764a5a94cc6c925324afa94ac06f00d2009400b92952582334294ac069004a005c1f583e725294b2695e8cd0919b233495f885ea58f155c2bc52c586120e2a961c3ed1c114b062e283cb25794afe2e39292a52b4a5466752b980d2333a46ac06f11aa4ac61f583ed1b712356037806918ea0f9c63948d180d601a495848cd86c62304364885f257223341f583ed00de01ac6ff8ef502ce12946d748cd91821b2442f806f00d2233422f92c1257e23542dd88d107b2334295fc151257d4b062e3891ea57f2304364806b00d23212466c8cd122601ac0348151190905260a681491fdd4af61f583ed1de94ae626188c0a56b0fac78348c190be37b495a834f069a23026f6c06f00d2246e67d83eb1e79230606780c1041201ac03485bf0b8e4a4c6f692b9191a329446081512112396c48d52b980de01ac1f58e1502d239fa949c85708be218a125cfe90df2092c3874e5b80de01a467e859519d9394e067806f1e6e16548448f4690bf4a4c95e92b901a6033c060806f00da01ac034820904f209cc2df85c708e233d470f8ec71e6e3a947418ef302d20b3441a885f07ae20326f1cde3196205a47294ded80da01ac0348cbb1bda05a472d52bd869e4ae295dc06919f54ae694992b51e294ade06980c108e23d1295ac0d3019e1b2c3568524a5634abc9588c7100d601a4959c16519094ac603592af00d23272957d2af02d205ac6b752af9b0a059c6e952ad9916059463c52ab82ce3802737c1691cdd4aa6060846aa54f0304069846a9b1f059c0b48d8ea54b0d3c10452a399b238140b38db4a5431b6494fd00b10654a4e3649292a53b13cc0c281b2918323340f588c0a5174a2c7d6525582d205ac6ba471d82661c7403b4849a4aa212294dc4f30da14a4e94980d3018201bc03580690b7e171c2388e011e06335494b81671b621294947529980de01ac0348dff19a205a4734529790be0f64429529381a6030401280170b8e11c494992958b8a0f2a949c06919aa01bc948cf03251f0fa477c528da4824542842c6a7210a3f22945c3110f9d487606980c124394a261668822a50f1a24346822ca50b07440ae5283841e4a0616a824ea4ff13e4254527d803e009401580311ea212b293dcf8d07c949e622783e4a4ef031c06286e10c9149d61ce840ca4e704340c88178a4e30b3c0718712a4df13340bd526d80c6071c38b526b87561a3a934c0c1017e0e7402d8032a4cf13847b6526580b60f22931c5950106173c10a8823049e1fdc3ac82f10ef21872930c3c300b2163292fc44b0bce0eac207525d8d3a1a7c1ba8b32a4b744d492352598fd61f0a92bc97d13be04bc55e525590d204bc44b500980d64022929c8170fb615e270dc1511a46387c20c8e1aa4a318ac927c6b30dc54936358834d0d95492e1de92498ab215e2923c4f70a9d49161dc8578a48707348d951a389fe468c339866f0ba63f6436a51a389fe468c91a5241877a45b291fc6cf247b06d40d98053014948ee2ab8579083e48e63d187e0a46f15648bad1750ba548d627f84d0a467181c2af85d2a463015c054522f85d61942916ceff19b60fa4784522b99663ab4914c3e91d5d489e7548eb10b9e3ae2400c7dd1001489618884ba9a8b0a9c6a25223825a124a910c45b0c9d487e045808709e613a290ec65f08e1486e7ab86d6a4330efc33cc679242f1ec4248521587f23d3a909c5f30bea17dc32352118c0a1b5a905c4ef2415483e042808906122082904c085010e48221fbc61f0f921c5a1fac3f507ee3fba906c5590af5482e04580870a2213a2904c4f703fa06d2903c3f909a1481623c8492a407022c04384f123fd3eee3558fba8f671aac0a8812f09761ecc249520187f21762802c085004e00640439005036147fe24184eaa3fb1b3c0da51fb90661f54298459f8b3e1a3a8fcc6f10c9d20862ff82c2844f1a7c19686c1044e20828fbc81f1ea534b60cb818d1a5947d60c88d3aa3e73f9c0aa51f180ae0292115c66d0ce612e2114c22904561a3a8f7c68f04560d6a8f6cf4f09fa1efc3e8852ea3d702041658716a09710cc1c983db2096100a8f4c065041e1b928f3c437072616541ed51e582223fe28f1c20f0461478607b82b10149477e2e58294a3bb1a8436b51db820247660e680daa3af073c06d51d59df60fb478751d3889e0f8a8e8c669088211b2414c8291029473e2ac8f5ea39b29cc8e5c35d16e147262c091c79eba1afa530ca6116d147165298b5f86ba2d7a8e1c5590afd2d768d980db010e0d6a528cb5d06ba2942530c35d14c1470632890338de2) (q (ReplayFast.packedGroup 6 0x1a40378cef02e6144436c88bc8b23219442988670d3a12ce7e388151eae1b6210bc173043201bc035821707da0fa463f8695097e13d44438f391c2614fc73e816910ca214c34e86bd102a3d5c18884b908f6215428886d910cd0e5e06980c1045719942364217843205cc05989350a7a14fc63b85370b2231fc34a84bf094a214c36888650d3a20d4073806f00da01ac1158f1d1c1a3af41ec83d509661af440e88150de2085c1cb82d5059a3cac329865910c508ae34e83eb0d7a205c40a87db062208ac2bc885b0b1231f263fc021002e050a63ec0d10182005c01185fd0c0217e44278863014a211414a845b1ac63b541508e9a98ef01bc012801711e2313a636ce6b07d639a2627ce7307d639d249ac025002e24d462783eb11e231ae79485491cf1313e0378025002e23c4790493580de008400b89351e4212940a1493581ce1644036806b07d624d42a18c4f097e1294429883510ca384477e8ec107b20f5434e84b30d7a205410b8397059a31a613c8eea989f034c060893b189e165a49dc025002e0f1a49ac0e700d6008400b8f291c4212940df9087027e3a9c0c590291fd1164601280170b2223c625283c68b2301bc035859107d63c84704853f25bd16462c88f291c1a14fc0b48e748b2314f42a48e1102d239e22becef90a7a3bf20b9d2c10afa02cc42f893f01a6033c037806d0b220fac49a8c69126e244c34e86bd102e20743ed86f102e623c429286b30b661814315864f127523c62de92b68b2315f4059885f127e034c067806b00d233ec646859118d224dc4898525096e1b7c35e83af00de01b440b881d0fb61e340b983f10b6618ac4784c6987b2244a2c8c0d3018201a467183e70b2124d61f483eb01a603040368f271d7e4bc449a847091e324ec22d88f08afb4b04037806919da15f406980c100de3c7c1f692ec8afb02cc2be821898cf033c060806f040608240c581a906fe400c6b4457d81a603042358025002e0f1c25283c90afa23c24a5c06f00da3b122bec06f0b8624ec22d8f36843302cc0378025002e08642be8dc111aa252c632c8f10792116c2e1893a92970864037806918ea15f46e08dc31b8a01ac6b9853f1b1205a446a8025002e0f24427845b0b86218a2bec06f043230cc6e280d301824a9c29c85968a6714f42354219843202cc29992a70af924d62ca85bd126d15f61f580cf018201ac6ba8db110ae05a49698d8a8a6708641f483eb00d614cc2be8db11b8e1b2429f8d8b01ce49540368d9d00d635d4429883510ca0f6425984b707aa1af440a8217072e0b546e587771b5115f606980cf00de01b403585390a7a15046de8d771b1a05a494b857d22de12ac29386850d121b842d9488781a603042cbd0a708d915f601280170b720f2a299c06b1b9a37246bc8dbf0a92363c06980c1004a005c23683c90b6a4a5a1cacfe70ff108660348c7d0432217c2638c7a843301a40368c6d00d6319463880d30b2e31a40df8c7b0a7a31e446a842d07ce03bc364839507b212cc25b82190a660e5c041807f18ee319c27092748a6701a40368c6d059a09e4637421980d231ec63886c900da31b41078219042e31ac3ec88150b1615f435e894a872f06fc41142178432085c375439580d201b4636806b18ca017c41d8923002201a42998c7e8023165416a87130f020f6c0088397072a05641938325106f1af437588148b2f14fc63d45338eee1b844924173875e15542c18579126902ce06980c100d214a472d8887016611ac63c40b38a52221c72d806f00d202cc9538cea816705cc72d8887016601a49538273195d05ce42f888700d2131c66b40b3910e217c72d80b30a661f4c397817310321b0c432459188d633d2059c0d30182221c23580b2822b1e3c40f40b39cb601a467a80691cb633dc66a885f259633841c78049022a02cc13c8cca816701ac0348c8b037e01b465c820f01da02cc089411580d201f403f883518c2325c0f281a3106d044e166805f0e221c5c94486e71fb6165c2c88113022a09343758149102a1af443240b380da01a465c82cd00d6322c06980cf00be02cc21d83d7086633e41278cf30ea21b9c0888c9709c24b963708522910f4b04443481380fe204a443ce5b25ce221a729c2791de5254612783231ca5221e44392e51cb6217c06980c112a211c41398ea504f23bcc43292ef80da3b1c166806b1c3e033c06081691d06080c104818b03520dfc7fb8d6a92a34bbc42f85bd12a20f6449152f19e4e487479752ef910e396c42f80d3019e03040378f3718a611c497392ef1cfe080c0d590a6a5df01bc0358e1502d22192976c46b1e6d36a63708866910f396c06980c100de221c2358dc0910f4b9472d8025002e0fa49538dbb110e0f226c9c0cf01820822443c06d1b3a217c06780c10aee162c6c9803b041e221c14b82330e961d243b486fb04f236a407482cd05e601dc1bf81eb0412362a443c0c1002e029468a8887054e09e46d44887910e4b9e7d286c29863009400b86950d260f2c61852e59cb6034c06092e508d636c2972ce5b25ca396c06980c125cd4b9642f806f0992129497252eb9bfa05a473352e99c0605a473652e788d63c3a972d2a72521421e0128017210d4b8e41582f49c53030400b80a2919b065c4664d299a5238a40c88d369a53065c0c68d28a5af1b0c3798fa29cb7) (ReplayFast.packedGroup 6 0x115477a83ef0d921e344328923903a1b0a1facd7102d2361a1e9c4b510a5044e13c8ee680230fac1f482490166034c060806b0022214c94b84b51c1a16f423640118166085c12483e907d60f4c61886c9098a128c1fa80d3018201ac00885971c19004603a821718621b2426383eb07d202cc21c824900da071c25a81691076248c139827900223af474d8ee7041e044a008c0d3018201b402f846d0cbe152472b80111cf530c61f583e90492085c06980c100de01ac9488dfd186211ac0b485491ccd0f4e0358d71096a0f4a618c3eb07d2092405980d3018201bc036806b252237f4756846d195e19a476e43d38872034c060806d00d6017c6188dbb1ae23664953846d038e15242a1866911c6361c6d38d0f02d201f4001411382260f4c9444cad859a1d9263fc543214d092600b80250792161c10b83c7094232b2089c2cd01d2017c001871300e61e0408983db001e09240ac46ef8dde118a633c20f049931460d080a29227183c2cc46f38de61b0a480c60f23b920f6953854318fd045608a83ee877731c46d783eb1b61085e41e80250042005c10b84f709ea0f1c09f83ba842f4a9c10b43bb80de01a463d8dc307d236f210bc83d016601bc01280171192314410b81731e6e0fb41dd8f1e842f2404489806d00d6085c1f58ec71c3e3a0c0b48caf1ca5244e06780c10356080a480c021002e13dc27a813e907b02cc27d890112262324628883d02e6152c06780c125a6085a41ec8c91ac601bc4a584fb00d63cdc7778e15085e0b341398ea30a96319c73f852b107a20326b1c8c909f601b403583eb1d8e387c7798273195e3a942a592ee9227358c48983e9124a221a6b1c06f18a6221a673cc53214d32be21c805f038e12d441d800381d20b343878ff90df2000c03b493580d230943684913926a244a656c86f0da124d649a83f5214d31fe4378c2698a301bc489891f9b860fac6e3491380d231ea480c0b300d209e466b88c901a60304037866908e23c14464806b07d224947018efb096a308c7b592e910a5232603789011e0a16461f58f0e843331441f68c4a842f01ac0348ca519ea323429584b5122505ce037806919d902ce10c8173042e232405983eb07d2164448f4c7d84f23bea2c8c5911e5a14e4793491f919202cc10b891e98ef0854411491f87d22494443891e924b21bc626491f87d20fac012801718aa247c79340b38432085c46480b300de009400b8f3718a60fb44928f1e92570b4480d40b39192085c035806f1c2a05cc49585411cfe05a40738f05016631dc78f803d00ee01ac0378e150a8239fc0df816901ce01b476280d301a2033c02f80250df21bfc3a281f106fe09e477782cd0e560c8c1be90890a223cfc889840d1e6531de10b806f02e624ac62988f0984f1b44611c0d301824b3423649358182034c236492b80de3cf2464c217043201bc03488c919da01a40128017184a33d41f38ce3124b164448fd0b90da124060348cd6919305cc10b92bb0182034c464846c91fb1d243b348f18182034c23692cd1ed123ae06080d308da005c01292e0919314e446490a691c7005c82d88d98bfe1b42464c069184921ee48f88e305de21ea437c025002e1a5434983ca8b23009400b83bb894e0f1a10bc173042e0eec29e854300d2309c44343bb842e08640348025002e16441dd8cf707ce23c467243bb843205cc10b85910a7e14dc1dd83e700d2009400b88c910de23c466748c980da01a4012801711e232d2437c8c910aa000421680c100d601a400b886f190e327c36481bf01de21c465f88cb25a218042c480a51956010462e48cb85a201a446548c980d601a442a886f190e327c0df80ef0d92230e216806900be21c465f808105a21c3c38188c311924b44465c6592532199c6738cdf24c6331a464c0d3018201a401280170c021624052840f1956317466f82a108320252461c5f70bf24b42438c0d100d2008c43882950bee17e42f292d10106337a438c6010bfe0adc968807d18b921be252893a87eb008400b83f490ab008400b90ef02850fd634a8142877705cc29b821700d2308c368821700d208640b98cd510aa1294670849b0d9214dc29f83bb0a2201a40108017027a0fd443784e1034633cc20d8c6090df034c060802509d648fc2fd840e87eb23f432989008777085c034821902e6335442a84a519c214fc651806b1916034c06780250a4e1034679886f10e201a40698025081a33cc041806b191606fc0368cb90182017c00b83b90776106c63081a3233e029464b8ccb057a180408882cd01da32bc495820f07e921c642788ed02a20dd4461486f81a2033c0608069002e43fc0518c9718c2063c20d886e90ab1b24262459190e2164410b806900de33443648cef00d6322406980cf0a4e2154432815106ea236242ac69d0d7a205418884b908f621540a88375119521c62c8821700d201bc66886c919de034c06788710646149c1b4835090e321c41ba88c890e3034c06785268b23085c034806f19a21b240b98cef0a22164449189250ca71a64259459180d2085c037806b191201b465b8cd102e633bc29f8ca1037e1b2428885910996052c0a8865311b224d447581e310e209e41398cc9195a0b34107824d0ea2061439a817b192924d6034806f06923342329c2170d3a1af440a8f570ca522f613c8cc88ca7)))) (q (q (ReplayFast.packedGroup 6 0xc940518d42864b06fc008810b031602cc1f68843032e05ac073803900de017c7148d5904f2354c45e90250e561be437d8327064a1c8c1ab87f91a8e0204847883f0e1e11f41fd8561073122f603782cd05a20d5c7654843831601bc0608017014634a2401d025059a3d6229cc1bf1ac5142e0df80e71ac505ce28581bf00d601bc0e08e17186e02cc008816b025a4a9c29c817311c606e4421450b81a6030423580b3002205ac07380390a1641943a1450b8a5202cc008816b01ce07bc0b9c0cf03160084037801102e634a40c484ef032e142c6b4853d1005142e0378c2b0da105ce0c58e28816701bc034801100d630846688c89021605cc676850b194205940df81570e4e1d0c05988bd19d6150c46a80e11ae523562a1852900d201bc0358c89037e059461081ef032e35ca45ec52900d201bc0358c89037e042c0b281570e4e1d0c060801701de23540f7484f8a56396a41dc197107520fe04082150dcd20ee07080928a17142c32ec3871b25142e034806f00d632240858ced0cba14a40fe85490a7e33ac677883b117a01a4037806b1912071c217806d196e0344067805f059a03c40ac871906461f2c28586d306f9197606780c1070e08020b9c06900de05cc67644618e3e1cda124c025002e13d41e3417380d201bc0b98ceb016600440358c89021601b465b8cd11842034c0128017049205440b2814f1942151429f8cef085e1b24368865d0c0217fc2fd83c9081e3374674883f082e09e42e488f91992163c23082cd10351976217806d00de01a465b80d10182213c60c82cd05aa33241c3865d19e1306660c806d00de01a465b80d100be008c05e87130e721d4c7ea8cc1052a1794674926f06ae325260cc0d100de01a401180810106330467485e50529213e060806f00d2005c07280a518bd0926059824909ea01a4037817319d63084368884f08b6218c966929919ba105c67448d58316065c0518c5e919b065c857424990a201bc0348025002e213c1e383b719b905ce06980c102e611b210bc03f01c223320b9c06900de02cc6108c7f02e502ce034806f00223344034806f00d6322406780c119da131c42f92a719d602cc9528ca08167059429588568023034c06080b308d60044124806f00d2085c6688ccf07ce3352465c06f00d2230e64f8ca310e30f9c6504217842e02cc83846ef87ce32e21cbcc6107ce3172059c0110492085c05980d100de01ac034805f004614a41cb8c791af2306461e887119ba32846448c750a921b440e38ceb1fae10bc62f807d0086039420e827919920b3437788250c9a0a5c14e8cf11982178414a4871987a30640358069087223546398c87193e071c2a486d119c23f5c3648c5d00fa03944618871008232fc65588cb0b124b4246ac8d50a9230f460c8d7491ab0e3c1f38439187a306429480d301a201a402f88d51866328c0e384b50da23f5c63082791996363c3c387cb07b6142c2c785950da633e432c86469b1f01f416680e30e3135e663c80110492085c037806919a2333c64e83e70a9233526bac4fb110e153a6b9cc5f11c7034c06088e308d931e610b80b309f607741248011187a153c60c8886987b008400b854309ea13dc09f88d4986701ac0348c87183b0f9c64548d580d2235463c4c1980d2008400b869502863062483d0330c9d215648383b711d9200e06980c10d9a1b3c2cb854e8ebb034c060806b00d2306c64383e71916150c2cb43978022092410b806f00da01a465b8cb507ce32e42a1806900da30744434011842e034c060806f00da004440183ed072e3abc6cd8ec3187a1b243ae8596872f004410b83971ae635d42a1806f10aa30cc3684d7581a64aa46b9c39710060fb40088249042e01bc7818dc104321b243ae86d09ac705a46b0d02900ed1d760108017094604fc27b84c8872f200c1f6801100de35843ae820f072e09cc7504d6190060fb412480d3018201bc115929090f71be403b475d842e1b2405980d3018209e43ae822b0d9e13ec2a784c68ebb200c1f68011042e01bc6188eed10060fb4035801100de085c6188e13016613ec069802501d20b343ae887b0b1e16e41278fdb107e49b421a843d0b5e3cec2ef840e98970a9c04a4c318a924a9a41fc83f077220e23aec0d1019e03040378017004619942fb85ff0cb24a643ae487b81a6034406780c100de009400b80230b9217e4300846d081e190c3aec295014a3cc479d8ed90eba359a401c0110492085c059806f00da01ac77a8db91896382475d81c718623c74075842f0d9241c46b18e730a8a1b446b98d6104f235d477282cd1006093c2c785c9070e180443d4d6180de01b46b08eba9ae702cc10b8249002201bc77a8db9186241c478e8d631ce6151462586d1085e03ac0358e09038e01b475d8d7302a209e477282cd100609346b0c20f04e63a62401c06f00da3aec166805f0ea63f6c38991eb00fa3b4c6b082b7100535d6037806d1d76034406780c1002e008c33385f70bfe196494c8ee5052a02947918f1b1da6358410a875d8b9e1d726b9c249002201bc05982171dea30c48388f1d1ac639cc2a28c4b0da203440118d730bee17fc32c929910c20a547918f1b0b9e3b4a6b9c86308b6213a6b1c06f1dea1b246dc84fb03ba1314251854e9863034c060846b04920044037806b1c12085c2a48e7302d2) (ReplayFast.packedGroup 6 0x1d1425a92bb01a211c490e85250c961b4c1fb40d181a2033c06080690a5207c40f7837f031606341be90ff19310c9641a81bf00d2042c02f83830ed603b4192422b82e6008c007801100d208ac67a83e7085a338c1c183b1064e0f44085806900be05543b5872500fa00047f083fb18c50f461e8837500d2003c1158cf507ce338c008812d01a6033c0e38ded127645bc29343d1876205cc42543b1819e0c8c011801102e601a41158cf5001e0e1c068806d06fa0ec41f38ce30492152c36f9089025a01bc94b85b312761a2425543b18cba008a1c1c06d00d232ec1668324864f01a4078832584f23332115c173001e034c060846b00d215041e98cfa82e701a40078011025a033c0608165194a05cc67183e719ea08ac10485470a8212c467d84b510a908ae09692a70a8e12c4193417380d200440b28ca50046033c06092d30492009400b90b91269008e0088069004605cc115816719ad08ae0b9806b1c0505ce008812d00462344034800f00d605cc64283eb18624aaa0b9c0110046059c0b98069002204b401188d1001e4ae41f38c3119a905ce0128017078e0f24250858700d2008c0088167183e1b42011c069004608ac4648cd5001e0f9c6678c1f02e508ae06980c108d601a40358023190a003c4298cd7096a14f466c40a19846034c060846b04921b42011c02301ce03a406f800f07d60fa40508ee11dba35441158e5e8143034c06080a10cd211b2050c06f001e0fac948802301be3574008806b1c02042c0368eb3007209bc74a820f0182009400b83c9014a0fec2bb82970e421d341194023802200e403b802301422324123c86f02e7009400b8135878e02de1e484a125b9028601180a101a6030403580b7064a380a05bc0d301820c9400792a70a820f4c78a40a18df21c8c37d80110072003c096806d00d6017c41a80b7107a39b47018eb50a7220140df810b1e1a10cc1c980a0816f004403588350df21c8c37d800f07d600e4036805f1cd638047598805037e042c0ab83d107aa028605086e68167071c25a81568143091c38740238df21c8c00783eb07d200440358efb1df237f408580230a9215f473384b50ff1008e00783e900da3ab41f58ef90e021bb437c87d71fe2034c06880c100de01a40118471243a192c334922d1dba10ec2ca82cf05ea406c30e829723be3b3a007c0d3018201bc059800f014202dc09a92bd064a3c0a09ac0b7002201ac03780a11bfe02cc0b3800f007230c478180eb10f60284059806b00de37fc00780b718623c0c07581350a7e3c1c0e3842f0a8a31141c18edf071205cc368438380de01b4757805f059a0ec209ac0b3014201bc008800f00d637fc0b380b718623c0c075806d1d5e017c09a8f07038e10bc1c18edf059a409437c83b18e1e020403f8ed106ae39021c1c0a101660044035806f1bfe059c0858039001e02dc6188f0301d6033c0608389040e062c1c1848f0e390e0e0128017079617142604135814201bc00780b718623c0c27d885f1cb624fc09a806f1dbe07741c488e707061dec361413581660044035806f014237fc0b38039021601b4757806905d6409437d827f1fc2421c2478134816f01bc78280a180de09e40508eef014202dc00880b300720ec40b3810b08fa252c81286fb1fc20fee0608025002e028c1e3818b07f514e601280171eca45bc1e3447d8762059c01c806f1296409437d874904e63a8c6b4820f004a005c15382330aee0f221d8c06f00d63852115c86f01a6030400b90e72151028605b800f10de009400b838721720282113c2a7012108661c38350816f003c059806f044e02dc36484c7016601bc0078227016e08642a286d1001e0e1c00780b300de004411380b70a8a1b24115816710ca042c01c812d019e0304100818b109a1b0c40a83b10622214409984af0e3611d442987230d3a12e40e3815506460d421d8c6c3102e1f6c1d8835d10890ec630085fb10b6492c430422b80de01ac9618e12844f034c060822b044d0c9e0fe8848844f4a9c2a3806f044e1b42192c54908d5089e34a90cf18a505ce06880c1004a005c96683130c020f2205bcf1f07da3cda050d0751b25003e037800f1cd2028413c8e6281430044037800f00da3964734812d01664b6c81282cd0df21d6c05b80a11a6e34a41ab91af1cb9028600880b3001e01bc73480b7031604b496d806d1cb2409438086ed059a03a4060801701420a5c1af82f2816f01bc0358dd7021604b496d806d1cb2409437c86fb1fc200e4099848f127639cc1db83b104e6394441c91e8801f0044059803900de01b4035816b02e60c94193847d016e06fc6ff8de91c2637d41f690251c12385437c86fb0d923fc47f0893b091e04cc007810f049a089c432447d816600440b580e7007201bc036806b08fa3b0c7098eed0216409437d8d631fc214a4099848f09863cda23ec0b3002205ac0738039073235821fdc48f02650c9e19280b301ce004401c806f00d60c9c1cc82790a7237fa1ccc529109d0c9e0b9806f04f23c0a192c173016600440b580e7018201bc03680170316065c0c683251d86359c72480a1052e0c9c81082b11d423b647f4820f05a2411a193c06f00da3b0c77688bd204a1be43ad8357235a3b62192c011032e062c03780c100d6005c19280a31a3d0c960c58011032e01bc060806d002e)) (q (ReplayFast.packedGroup 6 0x23460208c4a919b18248d148cb838a49ba464c03b23c522f607290ac914304148e8488785b6476a3d9c4770f6521be01f910c9013019c404483589e620d238ec4f10e39089e0ea822687ef07541fb483b807e20ea433c1cb02b92196090928490c7076c844486181f2422a402c0631009217e2fc915a90b7075487e485780a6429242aced91daa0fa466248538bfe17dc4288853018e029c052882b003e104a429c5ff0bee2144208840f1056007c05448518ff2210c052484f80aa090a426c5bd07c9212e208840f090621261ce84ae908b104420783a9229d210e00e801f107f0a5406c840e907b1b3c371868506ae139a41cc67309ad20d60c284e890571b3c401c18509ce1a341ad47f9818a031c14a8031081d1f5e17180da8ef71174296475d810624747a7892e8e9b1d3444085f911091d3630085fb128d1cfe0fe92468e3b06141cc44d589aa224a380c4bf0d95135638088730e3a22c426a874d11460ee439f474d810601f438e88b108b6108c3cd87e30bf222b491985b9114d1cfe041807d08b6108c3cf87dd054a1602380c08300fa18042fd87008e4344847a7471d810601f438e44d5810601f426a88b10e3b17dc2fe8701915a224c451912b0fe61e8c1dc842489ab1c744568701114e135489585b91145135638088a70e3a22b403f80830fe61fb43e287ff0ca2181430488bf249e13ec26a889f0a22228439088928e031c7445680830c0e1c04919471d912617e445183b90e391c8622e912d0cae1e8c403471d80fa224c2fc88a3010610943cf88190fba15e43368557114e16fc35e88b68e031fb43ff86508def195c81986c28ddf03e4053465d88a2076c972464180b2051231fc3bf238518ae23b84bc8ac30d845144327864e47d4717453989ea12aa25bc6a70d3a1a8c60943fb86b60abc7ce43d387722e72115c03704550ec607991028733120c27343838ade00ca192c6990a71092676f90dd1dc1091e2d292788457037c81e8076844f1124270852284370484816413589ee2362067c039236102de10d825a814318fc06c864080db0a44160405f80fe04440e18fee8047014410540178d36155c92986be80231654940400f8022017c007806b002e0fa470783eb11d6387a00bc06b00d23232008c06b00d2017c011800f004a005c067801100da306c6408c31014202dc7c3406d81a60304012801707d208ac235813501410046067805f0046003c008822702d6039c1f5803900d6034c060806d004a005c23580a11bd60f242bb858b04f237846fb820f1fd21bec3828749022608cc4158d20844f01a402f806b019e003c95380a119160e64012801718c9044e0cb8226819f017c00780cf02260fa41158543110d08ae035886f1869044e067806b00d2017c0078c1b21ea308c3ae40cf801e017c050824907f502860358c3307d20fac706405f801e01bc0508247019e0fa41f583250706017c627853f07a631aa02fc023001e033c1f483eb048e0c940368ebd0022059c02f822b02250e0e050800f019e00440b383b0864b02846188011019e059c00780a1076200440678167106a003c1f48039048e0284085802300da017c29e838307a63b04115832487a70044067816707a6003a1c1c06d00be39e472b81c7087212d413c80031cc1033e008812d001e008c0508247070605940679070872f0f9c67b40cf8d9201a4262869509ea12bc24184b7119614fc06783e719ca12d448883e701a603040348025002e23b42068cdf083213341cb8c511925033e29f80d3019e01a4012802119ee338425a891111da103467984cd0836325c1cb81a1031112de03485490a7a35d465343838142003c1c183b18ac2131a1c1c0a100460e0c3648864870714a441a82470142003c008812d00de01b403486bb10a64a5c26284b5096e13d425786bd0d0a1a2440e88150b661bc47ab86050daa219c31588630c9e194422a83e7070633941d8853f193d15f623c849082e705cc40f456187a6217a29cc6f70da90ec60b282cd076111f601f88cc848f091c05043fb90de4a521d8c0ef037e042c02f83b1070207c21fbc4e103110f56294846a87a306fc0768ff887631d0c39f87270e1e0f540ab438380da01a43778cb4864b039c4759019016631a2115c1bf01ce042c81282cd0df21bf43918ff10ff20f641ea911481a3123434740a18456003c06883eb07d2028479382490022059c01183d31e8a154c729806d1d8e059c0749025059a1be47f882731d4a1d3c107838712a1028600880d102ce214c00880d102ce003c192883507d201b402f83d501423afc63e8e77220a039c0df88028143003c115801101a2059c1e980a107d224944784327832e063469740a1801e0fa449280a11e590c96192822b0a8200440688167001e0fa40368ebf1e5a31f46579104864b08ac2a3800f01a20fa44928c26845700440688167001e0f4c11580d10022059c42f88648457034c060846b001e03441f583e91e4e004409680d3019e009400b822b07b212d425b8f450d7a147c40f916f0faa0f2c29685b9126d08ae00880d102ce214a0b9c7d50a690346007817301a20f5442940d182e601a4008822b106a3294011800f064a0c8c0688069194a003c67a83e70732338c42b82490aa503460df806d00d232ec08580d3019e030402f8279199a0b3407680bd1ff2) (q (ReplayFast.packedGroup 6 0x1e7e4478f1b0bfe1e7a78dc88f0bfe433c78d910393c63e1e2ff8f589e3b3c743f04f1b911e17fc86785fd07e63e1c85490ff077e3d7488c82a3053e3c6a7aec3bf1eb943fe1b089d4a1fb0d745464f879f0e223a873c5010da9433e367883f105542e61b089e0a15b17f4854c36113bd3e1e2fe85ff07e6288450b8a2b0ab20efc7c383bf0b763c8c5144f878bfe17f451085591f0e45d2852c3d90d8220743f48598a11f155c34d8f5ea1171fb488c50898abe185463a50878d6e0d1a83cc4e30d1d41d606a8200a0e30d7454d503d86ba28827fac30f0cd53e1e7fa8a2a923b1ab4371488f911e24747c3903d06d2411e4e6835d13a540f62798cb7108940b621292390afd3e1e447891d0f3f0da4421408f955e289457a8afd077e023c2ab879f08493b467e68aac995f288450b8ed11445247648e8803195e275c657888f1f0d40a622a90218c0a19aa657c91d1006223c6579020a04b451c3ed9248a04327342e183f313c632e64ea89df077e156465c8f0d8af20a8c786480389e6200a657c88f195e3d6280cc3a924d53ede1878c7c995f223c7db8caf0b821582657c361145616d46578a229fab157c30a85d29f6f247444783f31faa406426d835b06323e742ac83610ac228ac50986a51f6e185480dc5bb144540667ea888f213a15827eac88f1f3a156479883bf06c23c8c5154fb78dae3f642e9479f8f3e3ed63ee85789f3b0d845104f3d8e9608c2798c361142d210e1af8f30907f20fc42188511e793e1e1b08a189ebb1fbc3f987dd0f4618fc15584249eb30d845124f3d830a050c0db4f3186c2285241fc02d005e20fa775c0550145223e2e38eeb1d7a223c1b48936911f3bac75e891d111e24da796c30505813bae48e8ebd1e5a3cf49288f311dd6279a79ecf2d123a0da4928835f1e623cee54f8a97151a3b4454c4f2d9d7a24744478f311e593cce00f80a2911f0c2463e82c10586015405180c501f2223a798c3051d4d3cb675e89351d7a364c75e8f3113be27a479689d49e630d7c5508a97151a3cb62ac8f2b877e3c8e2bc8f5d1f8d3c763d884969e3718fc786d23908493bae4ef89d51da2278260dd16d183524762e1891c9d8727541af8a8c992713bc3684c7d887e324a618c48b030e139a609c45911cd247648e8369182630c41f98281158244643f787dd0ab249145514c319d7a31f44f18b09155e3b0c583909d09de30c276cc50115a13b5621f840e9d870efc34c83f3228e1e743d58ec298fb0a041f98c7c98270fcc5558abd15f6304c57c909d09de2b9c76a85bb15e53b5657a82810c2a176c35087eb10621b54769c5011599304e57d8af505020fcc34c83b718253b461df80169d970efc7d1491d87e63af41408937126a32e41af8a8d152e2a441df911908ee247265cc9d513be0efc65c4ec3892e06742124ec18746111c2074ebd89e631760c28c5c9d770eac6104ea7847a0b02610c39d18413a860c490cc9d373ed488b4e9983a60622447c88f225d39ee435835f112139e621f854a9ceb022c7a884a909560e7409c80329ce733c43bb4e638a061342730cf53151521260458033027a212272ec0d706f9396e88f852e9cb3182428183249caf13f437a4e538a022f42728c7ef0fba4922724c11b027938a622f85349c431efc8a84e11805e383e00f814281a71fac88c4025804a034a6fbc305058d35d65858d7515dd37d63f187fc9bdb1a9436b4deb8a062b2a64acaf9161e32545774de98cda1af2069c0d30829378608181b49b9711543274dc58f621f826d4c6b30b65347e55c8d1f1581369e34d9129246536768908ce89b3727841af8a989a5f34bc4ed4c27984e20ba6ccc1d1024206226bcc4790fde1fcc3d687c51af1364e4f3835f153d363e268850315a5347e68f8ac69af3445c0c984929aeb2b8c4668b0e992b32546744d7390321b0a6b1c8170d8535863f687ff0c9d354e3648c9c9a87117c32749518602254269bc6a10c1e1b5268fcac3119a2aea5e4cd1f179134be1af8a929a4336dc3268db09a3f183c5e14cfb8c1218545e24177896a05da678c6090c2a2bfa674c4792469338623c92350d32448266fc6ad21c131f62ac8c7d2495330623c8cc1222d337656f8aeb161211e491a8cc19f6e124265cc55918fa15e265bd13b21c12f6e2818bda996b18541924caf8c2a1dda655c4ff0ca532867ab8fc0992f475466b4c958ab2457c3e14c93889619aa645cfd1092d320618382c698ff03541044c7da2e6176263cc607178d31d61ec85988bb7157c30a85da98d718241924c69843a1632632cfc70d7a1a7456b4c61877a3e8a62fc301058d3176273867f0da131463048776989727941af8a9c987b2c2461bd03115a130d62eb860918671fac41886d698632bac4f18ac116122b448c58199232130ae4f4835f1541309e40c8fc6984713142a54c21847a163260dc8171f8d30668b9857a9827451c3d587ed092219cc2ec4951847a0b1a4a5d1270bad24fe54b893b86be277a49bc9d706be2a3a49ac9e306be2a6a497c1eb12b124960e48206923b45843f7491385c61912488c6990d3e2a2a47cc00f01b5223e2de864890d321a41af888e91e3017483c482781c6209a089c0ed022511f6070847c91db1a8448948eb80fa49c2473c3b92475238e07891a691ab03fc407462b8d3a18aa036c5fb00d9) (ReplayFast.packedGroup 6 0x21147cec36919562c2279cc4f912693aee2ff8f591d7533de7948f3907d233da7acc08f09e21c74609869522061b42729cf5913c534f627f8e529827171c04786951f3a0094609868789ea32e42a784110826036406b8031005e007c1d4839d22be2124257819f0da217fc14a9161219a1a1c8704c139a7a0fcc890925115662bbc58085c318262be2890cf9d1a7a0fcc5718aef161e13fc42985bd160139d678d8a9e9af3140c27f8bde9a7b3e740478411082610fc01883a9073a35e492890e10d0e0da469e84f50a9e4484257819f22c217fc65b4d3d882600bc208869507e639d42ac8d3d09f21b442ff8c951f9a205c76887db0f7e1fb42bd9119053e28748bacf4f143534f606b83f303120d6c14091191a7a366a73ac69507e639d427c86d10bfa25f45738adb152e2b340f591ec9ceb0e741d5802f01ae06242ed85ff06b631f4157858d127d35e67ce84130752007c0178031082210fc012808f1af2457c73a8411089610fc79d83f30b7a45447ea90b9a172288a8a8ca2b06c227a26bccf9d08260e741d48031082210fc06b80d9011e1a548a88f9d0826007c0188025011e35e473ac4f9098e39d28b9c1eb1cb535e61f98c2b1af216f46cd516186b60b8414a515f89ea1cfc424515b9ea6205c3ed9244a2a313d42a79121095e067c36885ff052a43328a7c4590a59448606b84f522413e76047869509e21c7436885ff1f3a43fe2b089e69f3b023c27890ff0d2a1b441b485fd0bfe1c747ce89cd13d2277c1f98fb69f3b43fc04784f10d2a1b441b485fd0bfe3e742ac914f06c23a7c50b514f8bfe3d2289dc3b9204944be2788483095245bc894c39d24c943fe87f808f0e3a176a890c0c7087e08042a750ff811e42b634a85ff257d411e2788483028b017402c84ae811f051456085c7011d3f5630a8fd51fb247727d2c69106321ac43474c6998d20a52795cab9158e2aec7958abe9f3711ec5254f3b8bfe44ba795c4ff10a533767d28fc6811f05145628f2b19ba05149288abf0abe023c55c83f31f9a205c3f691190ba60a0430286e30d0e2adc23d8aa31f9a205c3df8f5b02ea0d6a795c14519ba15640a28ac7158a2a8c74fc3b91e4535e67ea8d3d8fde20647e64cdd8b862af2657c35d1431214e7ea8fd9111d21168388a2490870ef43f9d24b242e1f820a2c5c30289176e4219046828b0514928808f0822337c1b484111e76176c1ae8cae8bb717fc3f94145811e3e6c0a285fd08260e7442985bb0bb62c2456f8af515fa2b441de850307b23c822edc08f028a21144298411087e16ec1f985ff0bfa448466e85db0e7e43fc8568f5d06c23f544f04853811e05143678845082210fc6114845828a17f41f988530b76065404781450822112c42985bb0bfa10fc1f988448bb728742ed8a2299bb36742ed8c9595320d745114853811e05142fe83f310a62bd41de8cdc90a70fcc04781450bfe214c2fe8413073a007c018824322523cac69e8aef156628a45718c9509fe0efc14f8e9e9a7b156489d8d7919c22aa41df8f5d22320a7c1518d3ca277287c6708a1c9e573cac57c512987e6448655a8afb14562b941df847909223d743d791190fbe0a7c31f4f4986c228aa0a2c5c70289065657a8aeb155e304c57e4145828a06547a4808f224232e44f18a250e7e41c2634c56918d13d2604781951e913aee75d84129e930fcc5848adf160e338457541958b8e06522edc6150d42176c74dc82d0dad211674d8f49108a1f6492548458f7a1f8c4224f4995ce2aac56d8af309fe116430a8f489d372bc457d8ab518262c0a0cac5c3032932e621f8410832b44840ca8145011e0fcc2088413018e10fc017801f014a44a489d8cb913ce28a4923835d03fa2a7a65cccb909ee050c0db8fc702ea3a6a65cccb9139944ee4ed873f1b3944a64f4873f13ad448604784110fe70c1463e45db8abe11e43df87ed1016445c3f985da9da33b4454a488f8c2a1a8436a41958b86023c0ca888ea23f1b0488ac817221b1f6c92550cf877e45b27dbc5591f8e205c3ed87ed0af60a7c88c4f2b95b63384573488f911e023c1f989d71b3a3cac54f8ce115293cae7688ce11e370d745144ed186ba287a6ceca931a5f0d7450e49d794560d74550488f93ae023c1f98d2f15f22acc4478ae29a5f34bc5738aa9111e2b62697c6991a5e15646ce8d799e562a9a697c6991b3a2b6a447c479111d275e04783f315f62b9423c8ab5111f0efc24887af0fbe1e843f5863f084a4464117808d05020b120a2c88f028a3d62447c08f0316104421f844b225e051449a47f385021fca41ec12f130d0516047819502891fce0ba831506b506567db8410828b023c41e818b07e6104420980d9018e035c017801f073a028c0a2819505023a820cac18b22321fcc697835f0f8a445c5468193032a0efc687483d811e20f2422cfd515ba33a4574483d87e6062c697893f185616d46cd8d791fa9023e44785ff219e023c3cfca1906c2275a047c88f0bfa17fc1f98f1b24a220ac3cf808f13c51e7e4478f1b0f3e3b42415c6cf10562114225883c9da31b3c1b486cd221a49442fe85ff07e632bc768908b86ba2a7a768d1131da20d747ae89d322320a044154ed193aa3b4441588170502422a889c35d152d32be6578a28a21b1ab466f86e3081e497c1d484e706aa1a3a882c2812231))))) (q (q (q (ReplayFast.packedGroup 6 0x1b4447386030b762a62660d03d152d146e247851b1b3a4aa4970884495930fe41df857d19821ebc0ba87eb220a0d6a28dc18509e62b24973915709d6458428c851b0642103c70791ec845345841ad802d04514c663de87d8845300c42468228a62f37142c05315877e1fca70ecaf114fe2b2c4bd81510a063872973c01d005a4b9a989c3b71e4e3c9420c8d64a623116c20f530f836606d4986c05302854c2e56b8987151648547d65107a20e3332948d29109d54c2626186caa60f11748a25305876e125a46fc35d11bd38a60f58e28a2471a74891530385520a9469f530181ae11aa97fc60509f6247297ec12502bd4a2e945852ca5f7035c23752f9832a3d3a97bc449082144863049120a5eb0fcc88b52f3948e4bc61ae8b54a2a7454c7d152ef881e007c973c14325b53ef61db84591f7a15f2960c34f22914ade2808d36959306142798ac8a53f4b6c8fdc057036d47de3048deca30346041ad51b185de1942634c01d005a4b02564c68d0916458400e92c08f5b1f343fe416d8b8a2b24514816d0d0f0da4845416d8f5a05b48fb8ac916162bbc559845d160e2c3c34384fb18d20d8c94f8a8898d339d4564c16d0f5a47dc56491b106ea0da49538c6909f64adc9544c69830a13cc27384e90d1a20ac63451b1959205b43d6818523ee13cc349868709f646c41b191fb25ce31ac55a8a8b08ba1a7c7d352e786c62abc04792e6a3f7194c58651b189f61b4497781dd13ae2114954928508ba47ec8d852ef83b648fc976c0c70a492b267688369159220bc40c83631ea629fa564c16d0f5a47dc5768aeb0d0e2b24578529fa53e4ba630486a50da94b9e22e8fa6a5cb1a6437a51f789e63d62881c449081d31a61ad82e118d13cae1db8fa28d0f0614279868709d132d627d8834959313ec8d84a7da20640cc7e6475f93ae46b4954428584221ba43af82848f5b05b43d68f2b14fa2acc5628ae325c22c1a53ec16d0f5a3cac9728cb5154e29f41db8f53102e1eac7d18ac8996b32d423c83b725be15f41fc87b123ee2a1265acaaf14ee4aa465a8369156932d634f84ff0dea2ac42da8cb515594b960b687ad1e562a8c55c845915820fe48d38ab69c4313fc71092349e572aa453f8aef15763cac56c52e188f24b8296fc3b708b24b7a970c3b708b20fe496fc491083e4b763d087ae9e570edc34f8f2a9fa30edc795cfd10af9347e1db857c99d31a6427f84591f4d1eb61ba8d1f1e561eb41b18d9c8f5b1eb43e0836313ae211495483f919d11eb63d6857d06c60edc9544f2b86c63b4268fc16d15462ae456083f91a3e16d479552db836606dc07a80a4a5a311e47ad52cd88ba4b2e304864e98d331a414a92c3803a00c41e34ce187f23382657ccaf151d4b060a1926ea4d71a6c58151eba0623f0459a51df8a3a3c5270cc0870052458259fc6990d3e1a6c59f4d758ad208dc2c6416da4d635d48ef84f91eb211a41ba8e1909061c740c2851b095e13ec2758369211a04b41f98ec10b6e4b0494291eb08ba14b43e887d30f3a1fb439787f5084602340da81dd25864b2c0b6815115a248cc567416d82da384e1f48e12a5972604919897ea5872a149198a82a3d72a944b98a77155a117c0a891eaa58311a45658aa915da29fc4bd8ae902a2116c8f5c3d91c2538666ba84f923be0dd47ac92bb1c320da48f592a908ba4a5c6ce84fd234e14b41fc87d30f6e4a528f5cad315622b8458283f908b2469a70cc46909f22b645658aa915d62bb453f897b07f2054422d8e1923d6057c09c84aea577104495cc449089624728f5c485090e104c0af8e18a3bf13e48f5848323bd4ade35e881f0faa14b422e9284a52b2b444c08a85252a11ec7d652ab87f24aa687e8a16a3d713e46ba8f5906d20dd48f58ed0a533157c30385d4a3d74a645838ae316162acc8f58ad4a5334a9c94292990de94a9e34f869d14f54a961ae8a12a5334a5c27e8d9ca52f286c1ae8a90a52b2b7c8edc4fd15a135d627c91db1ae94a4622485249aeb17146ba52159cb22b9427e8ad69cb3140427f8ac8920f116c4834d75a19a35d472c8c65102e20543df8f57187a4a446288ae5156a485456b529195a640c45865285944e0d7454e5281a2c206cc0db801d03f20292938c4f9098e12c2937d1ed039a06ca6bacb0715c62acc1fc8d749cb32b645658aeb15e22bbc72c8aec9caf1a7472b526b89f2498e34992dca00b02fc06482092009494e0c09160a4770c7c1908032a45b021c04281b6a43b1a7c34e8b14a42f13e48ef51f593560fe44cb51ed836606dc07a8208a3d7117c1fc91a6a3d30b5c14a51e3875a00ca7f1c1331fc607ba8efc4c70951476e241871d030a4756275844903b614928e8c69f0de947061ce840ea363182496c51af8d260c7c2b4868ea35b0fe446651a789fa38847a751a38c2a47728cfc41f22c614b28b9c60f1f51457e0ba8f5aa24347047e351038c1e193a866c4f91eb317f48b34f39920e3f1a75dc9070d8132de23d8e6290a313cc42881b6968b04b40ee81b2907f1404296468789e620fc40141958f6e1f02047c6990d3e2d12012c08f0d2a3d64012868718260fcc75d819518263d64208844b087e433479d85ff15d62b7c047910316123ce465b510395361a6427f917313013aee75d90cd98260fcc2e190cd032b2c1c2dd8194a19b304c7ac8aeb15be) (ReplayFast.packedGroup 6 0x485495384b315c914be06983190ada14bc3f892a70ab20c5497c929708f620da3f8d1a1143914be06983190ada4a9c069868d030a455c27984eb07e613ec2b6868102da1b4430185bd192a3f348e78817103e1fb43ea91190a5e0a7c50a81eb12cd15b628d80d3062a0c642ac908b0d1a0e0c5448ad50d562b8c27e847b10161ed47d6898487070da48ea41178ada0e0a069c11715d6402c5a291ef022e287c3f880d317a931ae9228aa881a72b643698acb0a3a11ec2818c6b15da0c3c6098aa907f2134477887c30536034a886cf570a061b62805c11715d6045c55d87f123162f527e5c50310513c6e34c818509e60d6c1408fca97ab045c5a2836915e12d1608b8ed08fe3045c78d473b8c122f5208bcb450fe232ac08b8363022e1cec1b48a8a8e771fc408b8b450e760da4730cad7130e398423d92528e77132c1b49214822f045c4224317a21a2a3a08bcb450fe2402c1ba83230ab2132c90a89d70d324a5c23d818b0ce240c40ba882d105e458440587b7041a045c25d83170e764342805cb450fe2402c8d0ca1b142613f423d8f53102a0c447d68966a0174a9c1ae929515213f669228aa69c1f3f1c40b916d077e2a9a5a2cb450fe2383c8f78369242a2b9456f8559143a2a9c7db8fc71e46207c20b900a9c1f12447ec921515be383c55c4fd98fe23f640c291a106b5309e6139030a343061414084f30d3246847e5c6c1102e20543f68f5722323f2c1f984fb09d12d168f58b44a323489440a4b45a5023674369818509e64c5450d8a1923222d149905315830a13cc1ae929720362a3a940cfd923d747bc6ce47f1a1160d8c3f8851b262a47ac0ba867115a947ae27f835b050247ac41687ed160e156494085d8a62b422c28d8369161d1fc63f8851b15c647be0c2869509061c748ea86df23dd462e34c911e9fb312447ec918b16121fcc572518b89223f64584849123aa11d44214fd989222b1a3f8d3150a362bbc7ec849123160c6418a868d0a362c3c28d8b071512156435291d515c611e427f87f10f821344940c3f91565462e8458fd90a3612448c583630a362c3c28d8a8915c613fc7e0882d0f564c7a8c5cb0f030a13cc940812d23162b52845c51b211628a2889c68d23a9422e28d908a948f2b245234fd98a362b125e8c60925d23f642ea449186d21242249c493232a11e45e84491892205b4510816d0922444a98ac51b02da2be2985c0f11f25445688a8f52a5f30d745494f5d8f221c0a491c7df12453c361ae855916d22d541fc83bf1eba3c342ec4bd597aa1ffc3ed87ed241a0a7c99152ab86ba2a3a728ce5126454966078864d059e1d9278dc51b15dd12461b48caf24b2124478d5295a5561c82248c37506ba284c50d8f5308ee205c3d58491077e4aa278dd2590a363c6a92cccaf15362a4454684772629494e7d683111029486e3558e1ca3870ee400b5083a632470a70ec151187918fe6e2863e987b4964269488fa262107a428d0830fb1146e428851b02da2b9a429d21b0ff9214628d885115d5141e05e877d0a0d2146447851b10a20da428e8af115b2214c012836315520fe46a18e1c90a70d8c56c8a1f15962bb492985030c120a7c4298c3ca4a72b2c2818c3d105a1f6c2df919715d119c6351847b0a0619c436c518f805a494a5bfc50316fd3c660a883d91c2930f653f8af125d22bb2447c18510a20da499448539fb24c8a428c51b1da11d7e0ba81b28a631e3c3f0451b8ebe146c0b6853115f6214469e8adb06c62b3457a8a8112fa11ec7d687b50f7e48d41fc8aaa90a305b43af8363264e146c8ea868d0906122c0c29161003a0d6c279930f02860774428883509f63c62298c75f0a364cac28e853110a60d8c447485386c630f42e388529e33463c36c4d43a34a057c016832122c130f65848ad7156a11ec1fc92f92615223e94a87bb106630f2429c4ff069e16fc0508cf11e311b6e811920c8a63146c995875f15ca396456f86db15c2287455385bb15ba223c4298615105a20cc3ed87ed0faa4c8c14f92c12386077420b85308db72b9472c86090db620c43788d42a657146c0c2932989e64754346848325cf4b9c8b051a195a22b0480dd191168a462a60cd1a10ba91d7e28d875f18324cac954932909fe0d74422928507f2214c80d532b95422a34422929707f23d3c3e28c69906640c260ccc691b391d7e28d8c6918321d7c995466f8cde134a3afc35d0ebe2892995c51b18d234bc60cca930ebe2a6a5eac5590ca20a6c1528c1926451b6e8188bd50c121b6a994c35d14552f5e27f850117ad4c9e35186a5165d4c9627f8501134930ce61993238ab21752634c51b23aa1a342418c68a3df47bc8b051d589e606148ea915698d313cc0c28c68a64328ac8c58a1aa63f0ef42be531d9002195a946c45f25191fce1de84790fe531a66349160a63700740168142a4b3065425d51ff8892147a5b3cb6706ba29728cfd2590ba540f6018848c8a370da428d4e0f877a287455384590a5a1f443ed879d0c7e0aac213451b8a36239e0b68cc08a37211428d816d11ce40f495483b908b20d746ce8a19030a13cc2418e0f0e3945d627c818523fd44168b1841ea07b2a3c5498a8d09f2120c38e818508b20ee4707c4eb09f60fcc8cf48e791ce4aa422c83b907f2107c3cd87bd06ba45d2473c691151e2a3427c845907f2)) (q (ReplayFast.packedGroup 6 0x237a297c0c30a5d192617486489bdf12d48f24ccb99963b9c1f48eec98db31b464e4b5b89e6122c0c18b5b1bbf440c2754b5b89e62d6c273840f03063e326a1c17f09cd34f609c818124dd31d61a38c6b824a1a3a60cc31b183130f602b905a98430314063864898330c740194c13888611aa001c06500052fde22c853497b314045ec44d789ae2b925eac4f91ea200cc09c84aa977325e428189769367116c7a549a7a64a26cc28189a6936f26dc27e89b0976713dc84e4b61823a047c34745d18d3217425afc0c701ae08225adc4f309c92d663648ef8968b02740da4b438916139a59ac69b17c92cae35f8fc724d52b2622c8ab089af2b5c23d84d694e702741614a598bf62964531c6932535296614885650bf617cc2f7844b18421032523c365219527162fd896b89ee1b4245ac09d060e0b0a3fcd157106a15b6244840e896718247d44317804e2712047c0d309ee023c34a83170da21fe4301836309660da4953856d0d82205c40a87db062225ac2ac8a85116a2b7a4b5d2a71fb225ac9228a7692d74914552873b12e515b65848559238e15b2259c36901a613dc34a86d103fa120c0c2871d146a294c0d9923f036a13ec0ed831f06423b04934846701e6057495384b315ae2a2c4c38ab502a20ee442748b593021cec568484f9c1a321c1f58e088ff3034c27b808f0d2a0c5c3688603109e0d8c3fc484f81a648240fe84f70aa61534232846703b60d9447c47f9862e034c27b808f0d2a1b443018369241207f425f8d43160e28a445a8ad5130a2a245598b0f02a20ee40ca8ae30906061438e896b146a143c529923f036a076c252831f05fe1fe44278ddf1be60a646f741958d5611ec1fc85030e7606542684317862e0c6452c8a4694c34bdc6094317811e291c5308a35108a319440a88170fb615642b68fd9248a0c5c5524a6186ea296252fc5592489296642292a70d7a205c3ed8559248a4aa252ac6990d3e2d1a529c18509d5291e73a85c7148d2946153822a948f28f473a4a3581a6120c0c29161006228d251ec0d309ee180c84e4a39a1063d6a51ac4f70e3a45fc275496b830a4672473c0c501860df246fc3ad2475225e1cd83e08fe711942338b5c892315642e943178d464432114c0d312d60c84523408f862e0d8c248822911ce2b0404786bd2482205a39dc50311bd19e659f86bc8923034c18b8491064213dc0fe8355261d124618b82290cf2034c8c7896b06d212443f98e0f15c912465638699241207f427b8897261e05f43608365102a3d5c36c84fb09221cfa33cc31712d608a44738a350e761fcc33c473b86c628d488a8a8b0e762a1a51aca1914a62b0a473c369062d19e652f8c5114c50c5e4228caf062e0c6418a8229146a156447392a9077e0d7450e8a1308f21a7c33c48e7952629d454684790d3e48621c1c1511c050c5e4228a3912d60c5c4738a1c862f0d74114838313ae1a643608317102d28e61c182290ab228e41ae8a551d3e28f251ccb6114722d2c78d8b5b07f23eda517c2db06f90e0e5178845070629645288d2e94b30e0c5498a5195924aa2517ca5106ea08a49558559147a456c5174a538e762b1a46fc47b1f5508a60698229062a0c8418c88df1cea0da45628a4715662c1c5448ae3161e0efc2ac84790d4a19e2523c1fd09ee06149874a3586421a3406984f7030a455c275850f25dd28562dd8afc938b00640a1922c934714448ab498b8c0e31d2415d03908c5146e7cf8e9c8453034c27b822911be262c0fe851b12d6268c5f38c1717ee140c1b18b43105627124d1cab315922b8a28dc22911be262c5d98bcf142a05d40c28bb90a36140c1b18b2b2436268a50ac0d309ee4b9a4c5d1c512d629849798ac9239925ae06984f7030a4b9a4b4c1fd2581237e06984f7213a171c3014883898a1532415c4770d56054490d84bb02ea1ed40d987ab2445174635186a51669173623d921a8a5f031c293449188ca446a114c369070608a435684910b9a0e0c35691cb1e1a2d7a114c5d1045214bc2e6ca53148e29ca297c5d10452472c2e8822916be2b24978422981a613dc84e86030d220dd41c18229234a05f40ba8e19105614bc46f8883146a29642e686ab12d613ec70e48df878a0dd41c192bb11be239e5648a1691bf28bc5258a3d07720fe44b481511c1520ae422882b08f211ec1ae8b589057034c27b909d0c060e0c348822902fa05d41ba8e1910562b2487e482b905613ec46f85cc90570d745898b590d5630f40a8898a8ba30e0c6ce45cd89ee18bc371452f88f23e6a28dc47908f62eca248c6ad14c10e0e06984f70a2220d44158c5c82db13e425540d381a605b4573816d01a62bd40b6852f09220c54346851b01a60e0c1b48adb15f62b3434c8d3d0d8211ec40b88150f7e1fb44058f571e9e17442e68c18892305b4248852f23de146c0698adb159a1a741b484fd09662bea248c0d302da239c28d849115f634f432948e782da034c248818509e62bec55e901b159914be06988e68a3705b4069851b15f1034e2978aeb142a14bc069831914fe1a7c36088170fb615646354a158a362bbc297c52f0a362c1c5128a1506ba2a6c7ce8ade942b034c889852f0fe120de1b48a9a8fe328941b490708c1b18347ee456da48a2ad2297c0d30d1a14bc1c18369242a0c642b692a70fe212cc7308a8a8fe3) (q (ReplayFast.packedGroup 6 0x21d2193c3271b0125463008950a727483c0448d5501a60da4345874924254e3e00c8029271d4e46078932aa71f0c14121519f87f2467c2684e77819a032404580871ced208604280891041431686285f0a71b032c064938706f935f606680c9240612fc28f4d299a5235f29c5c0bf0032082a9c4c52509de13aa9c3c3191aa9484e06680cb011602249095385831e07ba828c02b00320f22766c0cd1d992026404905111954e0e03c82c6a70317fc84e537f8d3a40928b3c60122cd4df62b2802f05220c8486590bb06b6112c0c3840ca6f7022404590baa6f30a4403682c501ee028a9bbc6930cfa19ec34885c904c616ca9bac44b21354db69b68ac4809f03ec027537388be2b4a9b8c6910d2a13129b7c3eb18a54db61df8ab2a6d713847bd53698fb616029b3c0f9087e11b29b2c1fd0a994d8e166824ea6c31c1441d535f81f211b2237c52908dd26f63408d54936f1a4c34a83c4934f269c4db89bc8db71b6c8c1535d8bf64d6e2b585eea4a7181c92992328c431f2431050ed8d2a43b21d4c3a909ba105263ac34703ae31d40ae4b5996b23c9a9acd16d228d4d5e146835aa13f007484f535581d23fa29a9c63112394c7698e858098370edc60d53518d26438c30091f0a69b01849a6534f81d203b40788ca2a69b018c0338c88a697018407482cb01794afe34a92bea5b313fc96c4fe3821606fc7f1534989de13dc0c4522589f24892778c04b1de14d1e02a905a90a311e42ac83bf0af20fe4428520780b612a27d8cfa308ee3ec283cc47b240d175630485d49c3341e41ad464588a219123a4c56b1c3108c63a8874904614d16029905a9c4f046c08f84e69b1b13e425746d588820f8a337c4ff1eae1ef433786d4865b1dd43db832d1b1319dc25e4d358a96040c2a64d279a4e06440c68d349a4f349c0cb8e269afb35f46884d819a2e36040c78d8c9af735ec0c78d869afb36240c78d7ca06740cc32b464585d219129a1ccd702d2380a6fccccd02d237e29a0c02d027943be27a90ee82af00dc04841118222055a99ed33d1bb541f63a0873520f94cfe1b18c82a67b13d429e81d90956121c0ae533b8996062299cc3a107914cde64c81691b9d4cd61e4802f02794cce06180d708d935b621f91c0940f006c5034c8383b20582637cd6d190631ba998c05d00660f0496e532f810201fc692532d8e6a1d022c2c58525b94cae10882991f25281e01783c893df05946864961940e25840f589eea65325ec4bb8501130d47b68f69327839606ca7ccc04d1f314c960268142a64303ec104531982c2057c06193158036082a006c00d261f004c411496592ca2db44c981e513e525964b28a0903c626f24b2c1eb03ce2592980c43d086214b28c7c5f9231d4be621e8620a5e701e413f52f18bfe0b02977c4ef0a22139a73cc50f1cf21392973c4e709d6112452340b785ce02da96ec05d04854b0627d84e487571a2427384eb0756440a959c4f321394abe224840ca557116c1dc92958c9e20042bc5281839a49ae07d8202a4a7105c32752259ea212a263ecc7d0c4e17b2911c7e91061045608a86bca4371bc42bc88ed07ce193a90cc30100d947e620584e4a3df24048f5d023232d4796078842f1fa543f62ac87df0fd643f42bd4d619ac2174a8e6c05d1a99472e3fa92dd1f453fee0e4808702063fea3b6c7a70ed9471e08681bd02f10fde09083f68ddf10fc37780a3003e0154036840ea38b03fc8d0c53d182546762f589129adb05ac0b48d6ca31f15942f7518b8c4a17ba1ccc4f1073145fe3d58788a2fb15ac8654e6f8d0a1b7c8ab447f821611fc25d4e059c0a39bc66c515b87e617b289bc5eb081d12e623b84b8905313fc4145133845e465a88dc651206740cc35f51159d5e12d475b51138d161a0c1a3510d9966165466850fda64608bc14082c0a19717ec8994113807e044a471c2cf11c541c60b290708b5f13ec2d74e198bee3862529c4f314a5234607188d090df03844374b4389e62d0a845c4f122f9420e08c886684970194125414980c605223b5c0630ed5403e2ca91e7201e094a838c1bf1c1d1d563aa86ff00ee00141274fb789de3eda09fc05b1f4204fa81fc6ad05d21b8a81cc695098a312280dcf2b23f21eba805c22f05020afa801c6050c9d3f7628b854e9fb318b489b436f86de0db406d4fb78a22153a7d5cdb319ae059c7014f9d89fe3f02640c09d190105de7828e031abe335c7228db302ee3c527cdcee31d2e357c8018eb49f1b17f478dc69312d53c36043808b09d53bc607980a49ddb07f48a44c8382d6059464145698ad208dc12a831b04593b9e39a86fa9d9b03242924ec983fa442269ec4f91a7a00ca74fc0c518fd35e60dc81b5023646da5f9c05b02852f666bc8bd917e52cd60e681b0896f12dc59a4e8f957615f456c4e8ba55e32749598c709d130f0424284ae9c33188c2f74d55810e02241ad4d459d9235147444d4d8116386269fcd3f1d9a35541508e8e9a7f34fc14c82a71a9934fe69f829d1d152d0e0c18b429cef14942744e6185ae0b742f74e4781864c0270ece971abe0a9c77148bd808622f270cc39d0065376e6ed8d8d18f605a46bb4e0f8216055a706c309058d376e7068c8d02d6376a706c16502ce3292705ce7719c63ba46de903f1c8d16be21a85ae9c130ea42064df3a1ee0d1a46fc68d0d16) (ReplayFast.packedGroup 6 0xbfc15785ab1a0d0abe1458cff005e0abc0e390b11a310abe0178027051633fc16c82d105fe163c1ef85ad0646000c68685e91a160e143fd8d15279e0df4031833f1a120d5c680807f10461c5c10787c91a0a0abc1ee45e98bd2113c85f45e985a24f241ef82ff0b1e0cfc6848d1b0bd24ebc03f93b08bd3346c017864d1ec634522d6c2db05c2342c68493c9067d0f7e017842907b90cee010802721910cd61ab8d0885ff00bc1f042d9805e0f8485f844d1a320a2c67f8429038e110468a93cf05a2111c689808300c61c5c7ed858f0b56094c683428b85fe0a2c16bc2e91a350a2e17f833b1a160b5c16c8d091a0e0a2c3a883350b1e24aa19ac28b0ea20bfc19d8d0b05b2341c16b8d09042a4e7c17f80d907bd0a2e0908d0105fe0cec68582d71a120b646838215066a03641688109005e407c39a828b02f6172c2e784cb082a344a19dc33b1a0e0b9417f4343a792165496793aa867700bc19d93c9066a0484680807f05a20bfc06c802f00060f74688859510360c8c0b0433585fe036406281211a020494091802f038a34649ce8c57066a34441f593b91826345219acc2910210bfe01791ab05fe0f7468842ff85fe346c0138021000646ac06d80dd066a341c0908d0105a2165421d86de85ff0484092812318524f5417f85e90d1d0bfe98791ab0b5a191c32580030242048c9ea93d71a26009c01080db01ba3404168810906860d6c1be837f05fe342c17b87670e6a232c9e945ad98520484091812527aa4f5c689858f0b5a4eec68853d78bd60d6a9ead30f23560494091802f185219242c785ad1a224eec2078d12a777009c01080032356036c06e83351a0e048468082d108661b7e9dd81bd0dbe340a9ddc07f10360c8c84b530f804e008400191ab01b6037419a8d0700ca0484680807f024a048c1688109005e30a436e86e10d1e34640e293bb1a2610d498753bb8bce103a987c0bd0e72232a8d5d1ab00064f3c68a939d18ae03a40738d0b1a060e248138d16a35746ac9d18d0ca357006c9878447087e344468a80c723554c3e0908d0100fe0b4421483351a0e019405e8739018e042400d8d131196346422684431a2234548d5c3eb0416315a39bc021004e000c06e93cf01b6111468a4403a61e0f6a19dc431087634547b18d10866b0cec001816085a30b242018d1b005a0b4419a85a704b50cd619a82d088074eec16843fb9196344a168c0ad05920424017801b0042009c01680031a0e0b5416682d11a36342c6848737110e036c0348d0318ae48ec1ab8d0108060a541fd830b1a0a46ac3218d1927aa04942458cff082a05a46898fe91dce232a9eacc290b3d100e68382d11a120d5c39b82d51a36000c20193d39a324e2637093890916149a201cd0705a2342416a8d1b0bd6344c2e583571a0202ec084802f099a232c39e879908060e4c1238d108e6f341c16a8d1b0896344c2278d110726114468c802105a234241668d0b017602d40588109005e006c013923b06ae340426688cb0e6e1cf43cc84030b960fec682820f0dd200ec9e353a3866e4e8a9e5c431087610dc68a8d111a26022c3fd502f85ba40ba001c00318ae4f2c68880d701864f4a001c0031a2a4f2c68880d727830fb49e053d387ba4f4600f820aa79f03ac9e353cd84fa27ba9e5c003276b3454822c3eb278d06ee21c90451a21000e9e393a51a0e01940dd81cd03a6076c9e58d031a023464073807f000634448228d0d04f243746858d0f059a00f47f25045887a10d49da400383a6340403f81cd1a06039c0ed8d1903ae33fc82293cb274a341c0dd8439096a02cc00187291a161bfc7f4826f1a094f2e0e681d71a0605a467f53c981d24f1e9ce8c56a78b099c68353c389ea12ba9d0c43b086e4e82132c26518ad4eee16793baa783428c68753bb84c6342a132c2651a1923f647e8232a75b342c7cbc2791a190a6632680f105920b941708d071a124eb4682892b1f2e0a620f8d3bb03e131ae0918c6aa77f0fac68a53bd870a218a9ddc1690c3546fe16591bea713076c37085eb2712149a17ac64d05e94eae9d58d0480d301a407e80daa7730fac68a853d1a2d4ede216842b086234449dacd131a3616948bc53a7888a1b8429e8524a7434e9c6884c77a1d23d8a36fc4df065d186e0b18cfe89bf0fac1f38c572102343a14cc29905e90cee19d8d0c875311241d44335866a3432157c3530da6031c17082af07f60c4c2e586370c96186c68d433f810231da035c05d185206ec0e081bf037a346467f8d01088614f403580870242149428f91a50dbe137c19f8f8b27414eb61f593aca767020403f8d0927630d5c68053af859a019441187170eca083410a87c9052e342430e83570b960d4c8b053ad98ae4eae1388d0ca7533e2468853a79f12344a9d2c2671a194e8e0dd8160a7434034019539f802234429cec27d1a194e6e2ca838f08760f6a971c0f10c9a4b8a15cc2b91879167e2d1859e9fb3036c7ec90e1088619aa793d39b19c60fac793539b87ce0fa467a4b3d9ea62cf24e6c967139a04bc50c4d4389e6350a9ccc47b233d4bae9758ccea72f1454870536fa6de31529c7d38f05894e560e9835a907b20f44f445e98d1617a41ad5189845e01b273bc5231cee036a82fd1890af9360600e905e90eb21d4436490d88ba14d2484c089121a1d24484487586c2)))) (q (q (ReplayFast.packedGroup 6 0x1104001806f236634242e793a51a0e08549d682cd1f2224aa0bdc58f0da902e600293a880d74e8468d80051a2200362d291d2800b0034001806b01720012035c00d000601ac191861b04ca4e7462b8003038e06fc68c8d031a1a4ee4969414d86460034001814d0c3501ae13290451a2a4e7462b93ad274a341c166817b0012346c1f48d0f04a61d643bc806b03e2403c689843f1ada11b42e590d683e30034001814f03e101ae9d28d07208a34540bd939d18ae4eb416682530eb21de413293c90012346c1f48d0f1a2e0034001874f1a0a01ac681815d19fe071c68c84431ee641bc32586d30c3d09960068003000b0574002417b8b2a05ea002d0451a2a00140bdc0091a350016002858f275a4e946838cff208a345416693c9000610ec0bd800f067e12d46848d19088646ca002ccff275a4e9468382cd273a315c9e4806104ca346c2ca843b02f6229c411881b0e1e00140a8887a84cb41140048d14837734349d181c719fd060e3e4861e817715942c640099f2e342c686818304ce341c1398d1701fe315c68280c50176340c32f84450d9206ec13280091a2109962d28521048e190c2e483a70bf21632004c2cd27920034001826507b2057467f8169101a3fa4004839484cb083c16693c9001a000c1278ff10df23fa40b481f182ba33fa0ddc00d03763464009904319fd060e68693c51f2e342c686827d04e6315c6828d17059a02ec681865f088a11c429e8d190376056467f93b310190566006800302b902ee68b80af8206197c222907680d30e6c1234021820a40ba009c00f0042000c00982dd20b100860068029003200ac0458d13086634442d2927a8027342c6818c570026341c214800305d21b842928003223a169c3b7401385d205a405780b901760034001872b0646218c1bf80130a5244740f8876f0e8a163c3aa40138dc210a4292400d805e0abc68880131a02003421484390866099468c400d802634041458cff05a204240108027000601a468c818304ee003468d815908a2036c1358d15065e418c07f8d031a16315c0b483d084d709dc0348d19001a346c0ac826b03060abc688828b19fe0b4408482991a0606fc1f58ff9279a315a14cc2af09be3442132c2d91a2500361578d1104ca341c2ca80691a3209dc1358183051633fc1688021004e00340df8d03273a415c9df8c5684ef060c1328d07055e344413b82e91a36165416d82e11a16342414c892b1a2a1d643c391e72736344c7b28d0e84ef0b5c0098d0100d234642708d130996060c1328d07055e34442ca904b0b9e0b84684418380d234640c193cf2792345419d8d0a83070abc688828b19fe345c0348d1900263404010802704ee06fc681939d18ae060c82b93be830714fc06280d920de3dec1b68183124909de1578d1107b2099468380131a020b4419f833484cb0b9413282af1a220fac13b434387d6344217fc44926d50b66270840c84ef01a468c826b002634041458cff05a200bc01080270006345482b84431a06036c0df80ff18ae05a468b853d0a3e138468980830eae00f401d8d0f11e23412135c021004e000c06e93cf01b6110c68a406980d208669d28d0680d309dc68180691a160abc688826b1a3616541458cff05a2343416c80e704310b660e384b5001909de0098d01030201a46858101000634341c2820084d701a468580131a02000c0ac826b1a060e240808181040105660098d01005e0562135c0691a160b7439b828b19fe071c1578d11096a0b440848ff902d227bc10cc27718ad01a603493c682f716540064069a7920a2c67f81c7055e344425a80131a020b44017800d0b2a346c03481598102020c6848d13089617ac0c3841480d30a2c67f82d1038e34341578d11096a04247fc815902d2345c1918d030d920862006c785001a0f6a009c2af1a220a2c67f806305a201fc0e193a51a0e01a468582ff2792163c0098d19096a10e438c87870805004e01380210686004c68d8175055e3444017801b0dc205ec219842d1a26345432f919d05b105ee0098d1b0dc2009c0348d0b04d6008400193c90686036c1458cff038601fc03182d102121c4439a817b099614ba034c0131a360a2c67f81c300fe0abc68882d102120084013800305ba1cdc1a180db00d204040828c571a0634540b4842d1a1a37bc3b58d1906464ef21a1c0131a360abc1a18d1085ff004c68d82af1a220bfc1a1c44527690bfe0ba802f0036008401382d9055e34441458cff000605d40098d1b1a1609ac1a18d19096a009c01080db2792070c168807f00c60bfc38c87cb0e221cd4084802f07be1b4c28684cb099a344c2f5841487bf30842f583fa8687009c01080db005e006c93b923b27120d6a17fc26b0026346c0ba82af1a2200bc00d8021004e000c21484390866036c68c8d1324ee17ac16cd23b06b509ae16b8013a74a341c1458cff03860abc68882d10b2a10ec2d682af1a224e946838595051633fc0848021004e000c00980dd279e036c68a8443087e34644048d1280270abc688843b274a341c2ca828b19fe070c03f806305a21c5c38c8fdb0f0e0b641358d0b0686004462b8013000a0f6c0a88fe484d70a2c67f93a51a0e34341578d110876070c168807f00c61c5c7ed859504d64a0c68242d9855e344421d828b19fe070c168807f274a341c2ca881a855f) (ReplayFast.packedGroup 6 0x12ec281850515be1c548a083f3084134262fe8b0903ee2c144b48b07106e29f42dc8afc9a0f21143008aaf219e2bd2673c5bf15f9337e27b93648cef07dc58285fd161225a458386990d7e207437888370cae0b7c40b879d0fb619dc55785b915ea2c1c1af83b9248a109c8e4855d20ce010479e870692d316fc33bc8370bfa2bf40fb8b051612053e30786a11669052e0a7814b1fdd17f62fe81f7160a19dc58384bf123a2b043028ad1106e406c55746778cee20de0fb8b0508b62aba33bc67706ea2a1233bc6770c0a1a7c0fb8ebb160919de9278afd1f9a20543b8831113022b4434f83230d76054484b83291f7619dc25e859506d20d4470345fd906e17f42a5854d1a6a22ac4578a1512d224745834969915e22ac2fe8d350a9a152c4b48a15888a01aa4b4c6bb0bfa15340e6837f0dc61ad45688a8513020d440b083828bfb13dc1b7c9e306be20da0fbc8ab142a2abc0fb85fd06de2c1c66f903f123a170432f854b0aa213d427781cd15820f1495d911126250dbe2fe8a1503ee494457e836f0a962b4436a83d919cd17f64b48ac10d2a17f48c2496992d228962e38b0692d3123c35d84c483ef260458481f71a1234345848aaf12d2341c5834969961207dc684869112d624d20fbc96903ee1b3c51241f783ee2c1c3488aaf0da246142778ac115be0edc2be87a906222b44351873b06c62a1260dc3c51b7928964f181f7160e1a44512496983ee25a4583436f942a13d42778ac1155e2b7c1db857d0f62207c7e68afd24a2342a0fbc1f718362c220fbc1f7142a2abc9288afd0d3613d42778ac11fa22b7a0fbca150bfa494457e836b150a0dbc0fb8d131302152c56886d502c23c621b7ca15115622bc2a7846508ce0dba689d3710da1306e2fe85c315ea2abc60d8d0c8bfb17f42ff8af51f0e023c4f14d11877e3b2c687cdc50af134368778ac0944b0d8446c8a249a173f1c5844d079836170c57a4a158b8e2c1c68388170fb6170c2de8af515fa155c2bc83bd158243bc27d86cf0bfa2bd45578d0b1612343456886a31a222c1c68783b9097e2b047d883d91429344655785fd15ea2c241dc8f230aae16f457e4d0f8cca154a686c5ff108a17fc51281fd06c2278a685c3691a1317fc4224d079eaa2b42135c26b1e6d3416512836101a6278a681c5111239340630083011d4d33fe69a846d0a95315e22f8f4a985339c4703816919b508c610782a7008208c25fcc55f0c2a166a5f8c1c10ca52fbe00f8f6297a7155c69b922311d90b8e2f985ed05c6191a59ac8530c9d27be307824a92cb12943a8492b8a923fca492c1010411223e149822c90f7016c2528fa10285208e72a8de702d232ca40dc27f05cb0b9412d48118aae0d0a404c22f211d02ee2fc80ba8ff7155433692110bdd1f2e27c81b88f0b41ec85b442b885610642004779861a0e2a3b5c13b094a478a3b3c1850a4d1d660b48c628eab06fc0f7463b8d66145431d86e28ea3016c70883ca8e7343a41ee4737818a41d2395c9e1157e04bc4bf4719a5d21c2681192488dbf1824991466f887212d41ed461f886a46ea30dc1b500a606ca2f4c05900aa06da2d8c061059a3f922d6c5fb2139169e08d81888a4b046c0e481888a4343a41f0451392ca0814736450d89fe19bc7df44dfa6e62b2a223c5f70bf60c4a201cbd918050fee22c910517ed0f7e2898d4287a317ec14882c4874f117432743958bfe08ec6fb436d8c52430a1a1c3bf0af10cfe361816f0e62207a19dc02f003e04f219acac3025e2792197cab9025e276a17fc08b0892475a16cce011b62059c66a42d789fa2faa168cbd30a022fba157cbf117ae2fe214cc02f08190a2e0ea91fe84ef0b3c7fb426b9e4e0fb467642658ad615942e442538bfe11b2125c557252908661fc888f20f107c62fb885f267217b20ddd3431cd905ee303864e82b318042c641558bf64d741608605245d05362fd82910be501ae17491d8807b05047454007885e039420c84cd02f21cf439c87990e120ff400380928027074c59a400981de437a002c0a10c8e112c2f940038432343400182cd04f2342a001c0050012000c9db832e800700249ce8003000a041c0098d13007a4ea2009c15919fe4e7421b84350025000e0358009000a031400181052796345468d842f1a324ef4686406b80120c8c0358d07276e056467f8005273a315c68a832f020a340c3958d0a80d700f4688806b209a3452035c03d1a2210bc2188d191a3616c485e403d82b233fc002939d085a10ec21c8d15065e004e68d80131a31002610c939d18ae00f4682820f000a037403586f91fe209340a6875b0012342c8df8d09049e056467f93b306ae092c0e18d00829b00f4682820f00d61be47f8824d000a03749ce8c5700c205349d9870e80d700f4682939d18ae00ec0ac8cff000a0374063806b00ed00f61398d0c80134ecc0ac8cff000a040468181bf020a345406e80c7273a315c0308fe5007a002205cc53f05fd01be0aa8fe71fd101ae0b48d03065e0fb4004cd0f21460d0a002c0051a2201ac004844d03763462004c0091a2a0014688939d2782315a035c0091a2a4e7462b806b07da343a035c0051a220e6c0028d1107ba002468a806b000a34449d693a51a0e4f2422784471a36344c326808307c2163c9d7400980120014688817b0172344c68d80051a22)) (q (ReplayFast.packedGroup 6 0x276226dcf1f0d22432c0a682910bf645749ca82e90da20df426d86ad02521a3a78fc691029a0a447d286b106320dcc70c812922b93a8675080d7081903061dc931081370c0c75d809b00da030405f840b1a2648ec0c3915c8533031c06180c505323a8278cc4670cd53b9e5e98ee71c19375e0de81c31bad0a3e2fd8573051e17ba76cc1c723c93aee148906a9d4f112c89b4e8d81864bea6f5cdeb15e1174e20b85d29cf33f3489392989cb700945834e1b8a22493a6a2c33513050a7e6a2829b053e3a32706c03901ce05ac03b471381020b2c38948af9e2e3a5c7878f05115e3ad26fbc291231d37be1df8f1d068537a67d1917f07dd371611e81589b7b155c92245b38e7216ca36cc6a109fe1b626b6c45d0cad350e46890012029346e318910a9a33112c2064d17810a0afa41ec83d158d1c6638c814a9a2b017482a4d13846a08ec019432f865e25e2688c0f50401343e4c289e7025e2b1212dc22304b60b9c8c74d0da4be1392685c5d10d562d22298c53107dd2fee5ec8bfa9717117c22d8b8a944b06f45124a15820628525fcc6a117f134260ed93a69a0f1a8c8734d0581024d2a377c0f90ddd339e2778e7898fb17dc63e4adf805a2b7a047c577011d32d621992928ebf13d43af47b98cfa1ee262ec1cb204d191690493928b0b1b8432242218442161261bc30925e12f4e0c691c696b717dc8c544b78d7612da584c5ff1c192c1e27891408a4b067c2924b0580fa4cba57ec0f9221d18be27b862e95eb10c492c4aeb8d3a429202fc06300bd2b7e00d8b5a8e771a8c39d44b78d3212da568c39b074a12ba560c44112551f5e2f685f3089e1f5a557c0f5221d0a2e270828a953701647e24a2581c24e124c0c13d0282016c8454111838604421a2c02f02be0d041a290e882af0a740ab48af930222bc6af4981841e00441f58cd7046209ec77148af841e00441f38efb00ae1d4c3b482d507d622bc66b8ee301e64b8a4b4c057073a0f22457c3eb04f6335a456c1d32365024607191a9012109ae793826b1e3d22ae9648f02915313d425f854a8f731a0c3458520822f04ec09c81168b3b0efc9ac422ba29e1f443e987db103237a4922414b84562c1c0a58aeb0b3a1b0c40f87d517ee2aba2cec14b15d6167454d81eb13011e2e22e85350702195a115c59d02962bac682893504562bf43c587b915822abc876860115ea155c1dc8ad1248a20de2988f4c8f1708ac57e878b160a052c575845f16121a843078ed91f511ee63c58b05029622a4575478b8b3a24d40a58d0515d617fc9598aaf21da2b7c56091db1f790fee2ab8d10845708ac2dd8b048457167454d8935029634145758837155e11744558ac109f243b43008af507722b441158adf22ea1ee41f9865707020fea115c14b0b3a2a6c55783b915d611741ae835f09fa11ec29687d10fa60dd43ce878b0f6e2a1421383f11f5a08aa455c14b15d620dc454caaf08ba0edc4548adf1f7a15f427d87af123a1bc480148a982961a442ce8935155e0edc6828aeb09e61b44568860123962bd41f98cb5251920de0a58aeb161220dc560845f155e0edc8a98ad0906f052c575845f161220dc0a58aeb0a5a1f3c7ab8c36906f167449a814b15d613ec27f871d15bd201e28092a08fe317fc876459d8b3a2c141b48b090fe22c1c0a58aeb15a2140435186f48fe30da45848ad10b3a2c140a58aeb0a022abc22e852d0f9e3d5c95b8ce68f730ee40a58aeb08ba1ffc403879d24821f543fa8ac10a5a0fcc24192c0867f054419f47b5861a07e41c5447388e63d522cecad102962bac2ce89e306d22c24280903110661f547e789808b3b052c68285ff0b3a2b7c27987b509f631723dac14b1a0a17fc9598b07215a2b040c58ad106fe07b457546118a3243822cecad1029634142ff837f15d613f4512818b02962bac0f690ed158111fe3078b3483db11dc34e86c11cb6205c40a881f0f560c443ea91951f4612ec23f852d008e06fc0b2813101de1c7c0f641f78d9239aa0c9c1cf20d9052e5688193160e052c27d8611115207dc584851115be11ec41b8afd0d4e0f642e28af50aae26043da90851f922a1418a87b9069a1fa41a382450b391ed657e86a708f6064c583814b09f605443f884bb097e1ed49208ac0906f064c2df8b0683ef064c58385bf03262c1c0a584fb03ee20dc58248a983262c1c0a584fb03ee2c1435686af161220de57e83d917a6171457a47f195fa052c5688611217a3c623afc4bf095519de6878c608c2318440a581d90cee05840c9924d160d19de27b814b0a7e219482181190365184649a933f029515761b1816089a713dc8cc436fa3221af20c9c55d16120dbc0a584fb0aba2c242888adf15a211ec34e86110d7e205c3df84d302ea064c56084f50a2a10445578517115622bc1ba8a850cee06d40db85410a7e423470d89808cef02741bb80da8c2315743f88b0883272abc0a5855d1612144456f8ad108f61a7427d86c1102e1eac3df92051d96134c57a81930d26278c27b86110da207f4683467389ee3eca308c479240a134c2fec12d0ebd15760a5850589f6194a0a5c5fd161225a45838699130220dc0fb8b05115222b433b8fc7102e207440a87db0f3a1e3437883110cae193c30886131a122bd455790cf158213d456883b9248a47241f886730ab6157403980750296) (q (ReplayFast.packedGroup 6 0x1f8c99151279e4a12aa88ec6cf058d036e06d86e2a1f7031487d42f985f20c0c47c5111818e035c100510f867a09fa6add10f1ab6106420b8d569ab73bdc20e8d5aa21f3574785841b1df1442e89791749e7b13e40c291751e7a3d344254e658906268a6fccdf91cc9306606d891c868f30641a35105a25e2c1a873c86523d916ce344868d0b65438686f900311f203e4884506d819203548365053861a414a404c0d30bb5003e00788088ffb003c3fe46ef801e1bba06dc00f01b52a6e0078a9a9a27003c68947d7801e1f5a08bc00f022d28560078a14915b003c45644d3801e134a3c2c00f0f091dae007876a85ff003c17f50df801e496a1b6c00f06d93ff60078ffca1b3003c8e64021801e0082035c00f00d53f660078fd8a1af003c8a14e77801e39da829c00f20a543560079330a19f003c91250c9801e4b9a7fdc00f1ff5237e00788de9a7b003c69e4d4d801e3532523c00f148d2f560078bd48fe7003c3f94c19801e3062861c00f247521260078848a17f003c92150b7801e46ca5aec00f16b9221e0078886a0c7003c8885003801e44d2317c00f0c5d3e060078f809ea3003c8314033801e00ca792c00f1ea136fe3128291200536e61fc8f248517189486582910d161a0c86a835b05161b8a6b8cdb91b7e12d46b85003a0061b8a852c4f7026a42368bd808e8ff314443fc508b8a22200a842d02f219541ee27e84728adb1444977856d09d141de31286e30d0a1a0c273835716b541d689f900ea0df189480785e70d0a2d6c1ab92eea0db003c06b933324b503de07b81b4a00743548018b5aa0d70efc1fc885125fe48da6e5c00f249e18ec30282e91b96496a81ec02d2079358e8678d629c131a1470484dd21b141661e19261095d415e054923100aa02ea82ac68d14a53e467c8916ea09b003c37791f90065179e27785110d121a0c27285e7201d200e41a8ebd0bca200a822c6ad09e212fc811502f801e41ea811c00f0a22482c06d900ea03712d428350158c6245f2807c5110dc5400e2b892aea003027475d4fe78a2215327f2c00f1006455c14686ee9fbf18c49274fdb8392067c100406f81d201ba483c9070d7931ae635815c9317157c4c54fd189f6337a64ecc9d19b214ac66a4fcfa2f6034a7e2c5fb0bdd37be0978dee9cfb0fa473e4677877a155c33b4fbf89e245a27cbcf9704013ef630391b09f67132c2064fb18c0243b27d4c69b0c0e446a7cbc60117653e4629f929c897711ec25d4f878aae0f642bc919311d936a627a854a968b15ac3188da883f307e45a24f7b85260d6a7b7c05b23f53d362fd915922b93d2e8548a209e7b14641cc4f2387e63d3a305c60b08ae193a78bc4f90961174e2e9864e9a7334e40c8818f1b1534e6001818d1a713a8655e8deb876e2aaa56cd2151bd62b626a8cea11aba03c46a84ea181c603947704d2b80fa020c69544dd89ba1124704486d8c122ea2434c08100fa020c6a448099ea212ba3fec68f0ddf122c24480328c533c5c3268ee289b304041c48312862b154c0e7854a8617157c303919e81b7153450a854a8137026c06d856b062a312c31284d881b7026c2ed829121962d6c318830a8137176c04d80c301b60c1475d8eeb00d9036e2ed829101b6432c314814d0bf6312c79180048137176c06d90cb0c52026c1be46298c6a18a4185c3151895036e04d85db052217ec345856b272a0c541be8c4b05d20bec2f88ebb0dde19aa04dc5db052217ec436886906e60dc404d806d07a203dc06d82990ae215ac18a8c4b06da0c2c2f84299829a112c865409b8bb60c641b8837310d21ff40a690cb08962d742ed829101360a623fec22f0bb60a4461585fb0aca15ac4ef89e10d421ff42f8860523d61b5a3fec56b062a312c2f384d98b8e27846c983151896176c14885fb10da21a42f8918f2196277c34586830ae24e5426c89d106ea0dc4404830b852217ec036830b08124de400d8ea089b30c8c847822f00da0c2c17d844921c20df218ac9e10bb60a442fd886d10d2192c18a868b0aca45749ca89df09b2364c3fe86050c1e17c46158377211e08bc03683d101ee036c2049379003606223fecd930bb61a6c88d84dba11e0bac8c444d98c960c542ed82910ae219f44f085fb09b6181430785f118564ae448e86d109b2103226dc5db05221a2c2b289df272a15544f0886d09b61944175806d045e47bc8cb8c2b0fb20dd43e689d10d5216644f083d913b1136e2ed82910bf621a43ff87fd0fb63d5c8cb91dd045e30ac03683770606036c95c86370be10c564e985db029a432c225860513c217ec625886d10d23c7c4ef83150ca21ffc3ed9197045e01b41e88e611ede03dc1bc80da862b176c0a6886905d63aec0368055045e423c6c984db062a102c91d4f238bb60a448be86310c0a30ac791831913a237b441886f102aa176c8be863118561814791831913a237b441788190d4a0c842b589d30116176c43486bf1a26364c20583149e47176c8be8631185618142b584db0eee364a78fc5db047a398e03683d1017603dc88743158bb6136c18a835f1e3e27448658605029a17ec4ed88631cc64d4c4f086a91e46007c9bc89d9045e11ec7ef85c513bd3c8e2ed8d19a19634640a64e6386be276c4e883f3185637b441687bf1cc627747a789d89cc70d7c4ed83f3213a13d449b84791cc6) (ReplayFast.packedGroup 6 0x5c636188170fb6043c09b8a7924962a0209bc95311363d4c40e86f10fd21a7c08786bb098a0d4418b85b9026e05046d98d450e563ef444a89cc826f226c18b85b912a63d4c40e87e9026e32541ae871a826f043c18b895302e218047a9881f0faa2054188881d0de21aec2628351189225ac35d8351098a11a409b8f0f1c06137c0af93190c563e84793431792a6043c34f86bb0b920c5c239495382e21a7c08786bb098a0d442e1898f12a628ea4c7d11f23c9254e08786bb098a226c1a885c3189205c409a869f0d76131488f895315cd05c60878caf021e1aec1a8898f1ea620743f4869f02e216e411e8ac3048a2afa0b8c10f0d760d447a988170fb61a7c0b889d2931f043c2e1898e93a71aec26289a10b362eaa4c7cf53102e1f6c34f81711579262e5998b311f7a28c2497c35d12cd226e90e810f0d7a205c3d5889b16262c547958b1091372a4408786bb098a0d444b8859b8b364c641c147f982c2469482793268ed70a6c7c9459b8706058482781cb2365043e2cd876b0ff2043c4f986bd103a1fa444d8a7b0976170c543489b93e61af440b87db1502297c53b47f98b362a123b5c59b021e2a0a2cdc76b0b3613e408789f311361fe464a8a9114763d6435e881d0fd2262a44dc59b09f2263c7ac889b125e1dac08789f30d7a20743f4898b13e61af440e86f10fd22b4c7de871a931f1dac51d859a931712ec942492f8ed6043c64a489b8ed6211244ac23d04891fe64f986bd102a0c443b8898f16ca226c5b7476b8b361fc408789f30d7a20743f4814b0ff21dac3fc86bb021e27cc35e814b06a2225440a83110ee2226e1ec8d88912b2b4c2af86bd103a1bc43f4860702f609142cc8907045e08f41f391c917011fe608789f30d7a205c3ed859b029613e434a8aad14be45dc579478b85820b1c11192f28b37166c2ed476b930612ec4bb471b943612ec513459b8d760d442cd8205098e24bc736459ba3f61aec1a8871b021e27cc49a8c4b047a1af440e87e91b3609162af8e790c0e3ea4140859b05d60afc12292f28e631804877471b821e1bde35d85c88deb0f841d284a88c7b482c31e46eba43e3f92372c69d1a15055e06f8156823f127c08f46ab89e6459226cc2db09b11a9e0178ade8c1b01fc69544a38356128c0a045b189361daa2bccf0d21910cb607485b0838b1aac196400983820022003c1c5000d156e2fd9378897b03d49a844bb8d4e262a239c6c3103e1f5440b87db029605c457b897d152e38a45734317a3fe043c35d84c50b7a16e427b83170d3e1b0c40e86f1102e1f6c35d8351029605c457b897d159a1bd41c18c831b9505c652f911f154504de09b8a9102a225c209bc137130625cc3c5897a826f05445698aa5260e2b2a087c5bd0b72052c8ff86c3102a0c4440e86f109f24a9c09b812d021e48b457b86f5150225f45668a9708e6054425d8ae6826f4a9c361881f0e6220541888771026e2bdc540897d159a2a5c0a8833f02e20e046c483eb0ded04de36188170fb6297c53b8aa5151a156c4b9833f03d62aa2087c12d102a0c4440b87ed0fb6123c0c585592492483489583b3075e01246c684750dd6084c08781370e361b940318067097a226a25dcdcb1cca13ec25d8ada8ab71b0c40a8311103a1bc44b992a71562183444a8aa50ff2372c0a88aa709f612ea1d9c3b30ab615e2497c92f13a625c40f28a94925f0d7c49789dca40f116c16f51ff8b7224d436188170fb624fc52f8ec28deb2bec6288af68c1b2ac46288ab48c17117c30586f50c9e195c29a81c10c1916ce34285b2a3f717fc87751f987722de28f6d39506f9437e346835525dd0f3602d83cca0f70ef41dc89949b1305446c48fba93ff0de41bb8b5c84af27fc8ca8a00845b095c116495392fa1aec1a881eb159a39b47ff838288e707ac566847320f613ec38e8ada8ff318ec3fc417f818605fa31ec5110c76493c31e90de9293254c8958948845b0a3411650238d66408a8f5c3bf25ad30263048c0881230b340484ee7899a3b9a8f3c09f072947960a092571b652f6e01284e893e71a6c8f242d185a213fc5ed49cf939e27ca51dc08f1981273e1af89ce93e727cc1b08a3a939f0d744e751e58d3a1a7c5984d0d89de34328ddd1bb058134363418d0c8a5f14bc2a74a55a4ba29528f1c1410005476e2be8ae0a37f46fc5134eeb8bfe4e5416082c30d0204d47754bef97de082a686c6890a22343480751d9a31e42ec31b840ca3af0c0480e51cd94460d8406989e0a38f289c06991bf86c227924dccab102960fe45704961847e08dc019411f823e2fca0f3c96103c6079c4dc51bb9dd60b0a8d9ccd71b6605ac7364c2198423e028d5c4fd17f902a6054810683e70c14036417f83e613cc0bf923ca353030c976519f8d2a120c347519d809a12ba8ccc37106e623e28c9ce0102d2335289cc8f9269244e28c8d2070955462e34c84ff1f4d462601284e4a2d30d7c4ec41ed8a0207b2811c4ef204527b68b489ec880b143c272873f080a102476a517f827200ca8b4c35f152d1de60ff87788c5318a4787515983ca24328a1c22f243145063028776a27f17ec8764fe382ca3f8a7c8cf910e393f466418e0289a707f490484d319bd18d67e886528c6718cc31a88f8a26f074c1cc4fcf8fe21a5427c8fce9cb741bc2888e5aa26b01b40a5512f8fb2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18042e1869319261cc46a28a550d7a205c3d58ac3240a2b82398cc5701a2180468085b902e60a443498c9305021b0c40b87ab029639e43958abf240a2b720b9c0d10b861cc452589e515622bb44c186c308b207940b94a4b98ae03442dc8d010e62292c5fdc281029639e44bf8ae913c22ab46bd86c29497315c06882911a01288e02883c681a3170c068495992ce0d844ac49e384b61b0c40e86f1144627744f192cd13d1288e12b8f488cf327741b08a1e81a346fc2dc80d084af31440a540d181a227cc35e8817103a1fb4378825704b619e40a5925313c119e61b0814b24a6288a12bc9f304ae096e79889d484af1af440e86f1102e1e7422d8657084e0aa40a5817b1445034612b85c301760ebc2dc80d10d76372c35c8bfb0cf2292c26090571d2e0aac6af42578b8602ec1d785b901a21aec6e586b917f619e452588170f5613044f9905704fa096c3028dd106c2351412b4bfb8bf215949bd869307820f0c8618bfa81a317e43498c930b8617e42b28dcb017630242dc86930d761ae47d080d105c603641a98004981317e4349918484b717e42b280bb0b72302435d84c10b8611a4961825b13e60ebc82b86bd115e09e45258beb055233326e8d3032235292e40e878d102e1eac51389cd092e292a6e5c36918af043c05d85db178b156c02b83d0949f17e4526c6931925292e5268a4b18ae293a5d8cbc507b22ec25fdc68f233e2fec171829301b200126b4c2a71ad10046107823100211fd63fa83a707e6181442f4dc19bde19b42ce4dbf89de139a6ddc15d079e06ea6c4c09d1bc12dc68068d8886df1a741b74b69a07a0892328d12f241904a68b0865102512d6e1488b5b1b7d2d565aa8b7107f22da26c4cf8b21e518de31c863711f11f762ac87c10f861f743f5920d201617626c1c3f91ac10bee2ff80c505f60b848dd4d7b83ca207c3ea890c9a1713d47444ccb823237ca5eecccb1a162f72591c45f16450346068858c9aa740fc3214d3b9eda22aa695c44b0dc527de4fb80329a4f47641ce90ba99f7349c6bd800299cb49549564a39877e28e25adc68316b532ee1f0826a993717bc2f885710819101e20386370bd931be2ad805307a1313e6378d831936059c6e840d1a01a03425cbc36d0bdd27de3778b9693e30edc1de89f68f0b00cc205878483c726440f189f09187230c62783ed1cf9194606a8295272915be9c88650845b15bc1164c7987be23e2604d179212217b25a4c7b9197521b64368ba093972fb44e5815116912ff684081b897d733946314be987b23c125ecd1a519060e625e6d21f0dde139a5e4c18509e6122420584ea978f036472e4bbf88d213241354473977e33ec5e4425184a2185423943ad8d0a1a0c1d64313818a031c32342dd85ba0c4a16bcbeb05ae2fa25dfcbcd18f22f2a168c2d117b12e5e20583ac96d74db45df83b7077a2e5a239c473178d078e0f281e316d52fee34492131e492fd685e88aa97cb171c2634bbb88d222aa201c51d08052ede3038c0894db4a44273440388063c52505ca0b06c229b2239c47317763e745db42d185a22fd427e8be497b30b445fe440397b2100c5fd84fd17d92dd61dc83bd16e933966728d6a827f129409f47d78aca17e43eb42e3a4ea0b8a691d2b11b760fa46e04ceb887210bc6754d0b87da0fac7724cf983b641b2646ce1f23723232666cccd1de60fac77747599a461d6469d4cf389f20f12664c45b08be33245ca4ce587d635a24ddc4690b21266667289bb08b626622f2c5e506b532ee7c48cba994b3e2460ed1d310bd2f5e6528cb2971f059c6ff484f909e2f5c60e476d8eda118a5c3cb871752140c5c74c1d983a3222672c45908be267a664c2af1716117c5bf4cc7878a325a65dd1d30be91646782859119ad329675783eb1d65001600285ee98073e242d2885e872f33941cb8cee980317bc2f8808b205d2f7e1e2826a938f037c0738d32936b2f7c65d49ab935626d428189c697bf3afc1f48ec497bb331c1f38cc897af0fb470945cf99f233cc2e78cc49787110c2a64b658c122cd2455c8ab16ca4a3c66a4bab841e08c49b142d78c12181c5f242af85ae0aba5b7d0bd23a624725a5cb4b1df515b6277856c9423300c0f28a10940726bc5ef81e514050abe5ee8c010a060aba16bcbd705ae0aba5b2d2bd07ce333a5a7d2b51e212d2e66b83e91e092cce1de931718c12cc678e92c6965b381c700864d1be12c9622d8b24964f354c6524b25876e2c8e1ec8de8962b0c546884895890622541ce84ea962713bc7f34b1189e606141d54aeb88ba0e9c486877b0cae4c0416781c11fd52b7e117857a950b022404282c494eb17fc0448085271e0b0a51dc2a9206528c65a5857d169d274e3008a62850b44ac248911905a60a124c7c4f722cd262e86f868e92a71824910489b86b64e542d348958906377c1cc478b86be25623b5c35f13b91c6e09d813921ad18ae55d859d155111ce5928b27165a1b645914317a54a29d2128cbc31b7a2de2122c45f1485085622d842682e3117c0bd4137842a1daa087c14b026e043c35d889b06a21b0c40e86f102e216e42e1824513162a1c361881d0fd212ec54142458b7227cc2e185770d8620743f4823d0c02094459982451661094635d84c51d2e0a5c3c5827b04c6335c75a803b041e08cc3a38ff104a2319c2af861915d5) (ReplayFast.packedGroup 6 0x27945588dc1130518a63cf8f4b1ac6096a11ac5bd01a208d41b486290c0a2cfc35e88170fb61ddc5058afa892712ac8c8933509510ce692b8493157908d61b48338845b08d411645738ae6223a5e6c4f317991f5e9bd87d6912b13c444a44078ae2101a68cc087227131e60318ed88b6304e42d84a7181863baa0f3c37f03cd05660ac904c900f1a8c403432f83160cba43ac37523a918a62ff830f241e3cec78c8465148d0ce6314860510ea0ce4538915098df1f6c5054a71967e1af440a8f570cf24b6447e433981a218a443a83391e962cfc35e88170fb6282c30286bb064a13ec263910490eb03447a58b3f0d7a205c3ed8a0b1a3231ba314c875167e034435e8817103a207c3ed879d0f1a1f5463c8f4b0c5229c4329867909fe29545204c79967e1af440b87db10ea03447a5862914e22cfc35e88170fb61aec32984fb096e1a54241839906aa1ae43478555248a290c6138a3e8c532cfc35e881f0faa20743c688170fb6282c3ce87db0c52295412d4a7198f229c219ccb3f0d7a205c19c8f4a98f336f45244a0b9af62c0a43acb3f01a21af440b87db10ea1a5427a917b18f121d659f86bd102e21d43ed8ff50bee31bc5058c111af60f4a43ac46708ca21d45234d19a1de17dc68c4d7b9b7a2ad2608d249258e304268ccb3f0d7a205c3ed8c799e96394c52f825a98df12dc7a54c2389de308a5e2c5fb07a23204042809f148e0a64345902f03024572202d20909ee101463c455b8ab62f14637801b003e3efc68c868b1d3245726bac35723f92c7e34a8b1e8c6717ec14890cb272a18cc0024d3d954e333696c902923152fee3ed8bd594be052a5cfcfc7102e1f6c40e85ff061242b487e86050cd6115452f8aa923162a9a0aac06d05d60a447e3881d0de21a64576911b02aa2fea594cb9f1f8e2074378869900da0a441758b2900da0bac1488fc7103a1bc434c8bd5223605546b68bfb8c1e2ba25eacd6315852e7e184806c8ba718242e94b299562055488d860f15592c7e2fd918494ab36f42b349d3955a0efc55f47318c1e4882314c36113b9159e8a784590772297c27f8501083e412c1f7450f99520fa47494505877e160225bcfc7102e0ce6920879e866f141475e4159810e022c274412b967e1af440b87db0f5604ac963916d157d04ae56d857d157903462dc8b9f0a1e2ca4068812b09f2459c069412b965208a4068c1590a1e2ca435d85c3096e20248028601099211a4068869306321b4419c858d1aea1a242b38629058e027c03c81a7035e00cc09583370f721642314c27b04f2325a19cc1591652143c35d85c3096e20244e980a10d86205c3d584c908d203441d7873114aa225c19c827b04f2164219cc3390c511cc628781590d86205c3d580d106322ca42e1880913a6180434983af21ca027c16382eb163e295225bc50f096e1af405d83af0bf22ca42e1869325361cc2287c50f173f0dd40684b418dc64404923450f965213dc8b38b4102b212dc35f850f13ad2e6e5c28ba7173e42245cd450f902a3d5c42291a3192910262878409160d2f0e5e18552968317e478d8b28967748849888b398c0a456a594c15901a22ca436188151eae0dd449a8c2b2346366a594ce6316512cde70485ec965305642ed471b8d121c6c6c64b1f82963ea48908b0294c707f427b923c8a5f13d42974a4b87d6335a0ecc1d9073115e64cc8f0e82ff2abc1c5415986c603460688a4b021e0564866817f06d215e2525c0d102b208a62fc90ec82b308a40ac83c186d2043a0acc17f0452292c2e180d1021e298c0ac83c116522d0458f8b39168e338459b4a63845203440698a4b8452043c1b4822917f605fc2bcca870783052c6288a8a8453034452c817f062e0da40bf80bb075e35ec11485c3150e0f043988fc687832cec59087f50d8505fe1e0810f06d215e4325817f0782043c2dc8d010502052c7398e79160515e61e0810f06d20f042e185b9029639cc58641598c0213cc6408185075605647b78895078e0e7c2bc43c181a229640bfc17f01a2034c0bf80d126f602ec5318a4b0452349c5ea83c307820a4c69e4bd5817608a434f817f0b861afc1d7873094c70da4525c2290d3e03442e1817f0d7e02ec1d7856526f617e42dc82e301b200141498a4b0e63205c3d58e8f0e621fd452a4a4b89f20f0c1e08bd50066129450ec181253d08a606885f914c506569038ab482ff05fc3008ccc82ff35ec08783691af62fec0bf8195029628746288ab507f2369c2fe419582fe35ec5fd8ae115622c340a58983032a2b4a0bfc2291af61a7c35e881d0fd205fc0a58c5115ae12ec2fec5b9160505fe06886a7021e05fc0b18f1b03fa2fec27b898315a6061494e917502a247f444a8ec1268a3bc4427422981a235ec08781fd17f61a7c35e88170f7e1eac27b82291b2a052c5258a1d18a217f455a4d9595c22ac456185fd029508a60688d7b0452043a6bdc5f9199b3c6c0684c578bf23c6a5fdcf8d01a129568ed8ac294972b0c6288ac68bfb4b442fe9204943b2b846288ae48feb207437888170f3a1fd247eca1d06c2276a398caa30afa2a9a17bc0fd058d05ce22d8ab481a3315c1bf85770d76034414b860118be34042dc83010762088c2e1817302821cc423484c905222fec6a28c7b1b8e367c6d58d9501d600ec10782cd11fa0bda398c17301a2)) (q (ReplayFast.packedGroup 6 0x22d45238b390af508560c28483112a485a0aac98b022e3f1c40b8155102a3d5c3ed8c510429055606a8ab11f8e205c0aa881f0faa20743c6862882ab01d406a8fc7102a3d5c40b87db022e2bb4628814b0bf6055414881f8845b207c3ea881d0de2205c3ce912d15d508560a58bc5052217ec0fcc22f0ff615ea08bc0d500ea262c10a80d500ea262c7e38653102e207440f84fb0fb61e743c687d5022e1c740fc84ff14aa2a9a08bc0750ca613ec34c898b0c5613fc0698803022d0856545869f0d7e205c40e881f0de21f5457880d30b961f6c55a88bf117628ac4c38b0d1ada0e9c48682ed05e20a9498081e10e2e465c31041f99f8e205c3ce8a1f15522bb410a82ab13d1045e55c8d63154d01d64c58337241207f427b80d504a22c7c876836500ea101497b811723fa07e40d982b7148e0d6c2f2844d0d160c7c2d88672822f2c7c4c58365080a4bdc27d8653241207f41aa85e50ce614bc5238911089a1af440b881d0fb61e743f483d3045a0fbc08b84d7075e492460a845b17450f4e60883d307722e6c5c484bb174517964c58365080a0d9c824440589ee06140fc812a80eb262c19b830104a22c7c90484f70e7e244403a8441148e02746c48357057e08bc4e94075866e094458f898b0e3a1cfc65c8cdf21da48240fe84f701aa01d430d91fd03660adc43d83b391be0d6a03ac98b19be244435e88170f3a1f6c58f873f0e3a32e422a86bb06aa01d41d983ef963e482411681171d92135c04683af2492109c5d143b38aee172203ac98b06020d541ab8b1f19be244435e88170fb60ecc40e878d0e7e1c7465c845509ee07f480e821b052e48241bf86530eee10142c7822d022e3b2426b8079075e160492483f107de26ac627807504ce0b3c179932b0ed21e043a9866f2506379208bc1170b61135e90484f7001e027c76444058aee1bda10dd041043606ca19bc635131648241b3825121da0cdc063841f0a4e262c2028cde883f3e440c28bc922ea04ec86185e4880b031c4c5869506ca0d9c90481fd09ee1aec39f871d21c2115407c8139093604ec0da902f02ea0d541ab868f0d7210141f9859f0be9101648886bd102e1efc26b89110d7a205c3ce8653080a2a9c2818aa4880b0ee420f433793160d941b3920901aa1aec5238a6306ae0cdc39f84fb08a2112432985f50ad62cfc5b64337888a3ff4132c2650be909464c586bb0bde35ea095c483080903561b4898b01aa1fc44c580d50d2a13e484640d59af6262c09585ff066e19f406a85bd1f8e20547ab88170fb61ddc92082508cfb262c06a8577025629d4852836706ca1a043f98f3b0e7e16f461040d58aee262c0958a750d7603544c586bb099217fc1848bc51d7609cc8a48c4921c503562ff830909ee07f409a867d18fa0354640809d1af1035627b80d511f2076c441412b825618d6047898a8bdf131431a412b93160c3c2de8b3f16da17bc7e388151eae17dc2bb833702562dd41de83b9199a2dca2f7d1410bdd2db663791468bdf17dc4b5867d0bde3c641ab8a629673155414c4b378642344a594c29123d9284e96c8b39246928265b6835f1411282e3e492f893db483c79d92c50c4f189c0ff806a9317262c53b869f13aa08d411786bf102e20543ed83611eae483450b814b0bf627b47af8291202a1fec55a49ed931608d4117908f1559026e1af809a93d30ee44918580931708d411792a713161afa4e9d1cf0295262e40b87db077216022b9c31f0ae5156e3448b36846b156c068893b046a03444f6855b8ab608d4761455b93160d7c2ad89d8931708d42ad8a90911f140c9cc455b846a176c1dc937f25ae24d42ad8936892b0efc24a45d58d2a120c686898a81ab17dc06a82e1172d0cfe27d8fde846b0da406885d515f617540688f4b060208d457b8c51226908d67e388151eae17540688f4b046a0cfc8568adb0bfe0c046668ae6842b2aa41dc82148bab175419f8ab513d20d84515855b06c6052c488913a8c531e743ed8a548bab0cfc2ea862904b62ac4628855b029518a67e38817046a18a4180806d17f518a67e3881f0faa20743c688170f3a1f6c31445d59f8e20547ab833f046a0c3c447825b155217fc2ea488f861e0cfc11a888f173e44d2447cfc7103e1f5440e878d102e1e743ed82350c53295433c45d5a15a34f219fc363067d12de2648db2867f244411a84b701a2223c35f881f0faa0cfc573897d155645644ef433f81a212dc3148297111e08d41bf833f0baa282a25bc911046a034435f881f0faa12dc573897d1556277c0f28bf6896f1afc40e830f1af612dc03685ff0296409487e86150b7a274a505cb29029526864cd83b7134112de25b833e846b0d8c11a433f958e2ad44f48dc1130d08d6505823501a20cfc7a58af7163e052c628836915f50cfe11a8a0b19160cfc58f8369254e052c35f88170fb6095c52f8ab4867f0da44ac8a0b04b608d4645837f067e4542309ca1b06c2276219fd2a70d7e205c3ce83b9120e116c8e486132066109c1528ff703360674509833f1435322e95391bf15621afc58f8bfb102d282e0688a0b1b2a367c92b8abd15562a0434f83b71915367e314829706fe052c1b485d58ab224446bd86bf1ebe18248908817103a1fb437885d50c9e08449854d9581a248643144d7b958e358c55a4a0b846a0344447caf71586) (q (ReplayFast.packedGroup 6 0xc8c0a886c91406270c13e8fff209e33b473f816b1b85280e0f1889707c21b54017815f1919270e3648e1493632a644bf81eb15d126ae24c83ca934f00749a048bb8e66434243ac4cb0a3920de01084510a9d201641e8db2900304ec79247b994b2398a391c23d01a11c4e1ba810e86630cc41a8470998b2351c1f58d4a824f1a3c7c5812721b1191e2ca843b251115e60dc81b502364c9228fc075021d144e5c68503170112be6698cd9099a32420bbc4c302ed10368ae868b0299100e2ac8f5b1f6a1f021f7c3b9244220042c042bda68e0af47b443bb902e20543df8f5714250d1e0718712868b40f47c5434196be0c4c63f8646867b1ce463b89aa86532d7c7f942afa0321032130d11120d1097e6c58ca302ce37620f1c3e307c2031c9e841bb906e0f82067c06100ce3342048cd211b4901be1ba80cf0d76131c0378c4909ae078c04886b7019e1aec263806f1d6a097c62484d706c608140dd83ef06762a6c11a4091819e1aec263806f1892135c1b181e30121097e191807904f609d46af8ee31d2e09661668b3e83c71aec2638875167107664e183d91361024635d85c90c96131c75a8065040a144c7368bf101220cec1f08f0503b201e446a827b04ea357c7878d511dc6387403e842d1959076619d83e10d76131c9328b4a812339b46d981bb00f209ec13a8d5f1dc6387401f8197012106ee6d98e6d0646335c8d980391c1a1be437d87231fc2201470188651c8a04340c68130819f0dd403780cf0376076418c832883b316fc2018c4909ae45bc6d988751a1d06ee067806f06c607640f181bb0806312426b887483c7033c0e141d98386100c6d9916f03c6343c78284f31175070e35886ca819f131c2df806f098e1c2435884c3019e07640e184c309f201e45fe8d8c83b3033c26386b100de0d8c0ec8f99009a0cec1a341d980f2176c0ec82558d9e09ec13a82c683b3131c26187090d6212bc18c8a071be5070e09c83191be5033e03784c70e12070c26180cf03b2444c7d241c38f723e92067c4c70b8e070a037c25900de1aec26385c9189209a466b80cf0d6a079c5a58f0507d63c3c32f86e3067a0dec221900d0a3e0f14932916e819f01bc35d84c704d2098c12c825506c6097c06782610ea238441f08b4a84c304ec09c90cf112e442c28e8260819f3b8c0678b3884c33c542c889a71c8e36ea12fc261046901be1ba806e83cf42f48e986e280df01bc1b181e7060a17fc12f85c7098e0c14771840304b2095415781bb23ce1bbc43a41bb898e06ec19d83e11e090abe201916f1b66343c067c4f3019d079e03785c706c639d20f1cb0107b22b520ddc4c7040a39b40f18a0307b2079a037c37504b21724358930906c609642e4826900de0abc12a813b1e4a21d412a836304b21724134806f055e04e409d803308d21ac43488b6d068a06ec455833d21d106ee358869112ca40341a081ba868b095409c813b006611a412c8b5f07c60c6480688aa855f1ac498484f921ce18ac234851d16da0b649518cc9055d01be130826304d211a412c806f06760f8493288aa80df0814234806f098646cc2bc406f840a1724348806f22f242f41f08345160e3a2c5b6406f840a070c0ec806e838711a40e1425f84be4e0a0e1c51d15b22d3c66c40cfa1ce2ce470180cf038606147224245848a116422d8a66848b0914522406f88d20eec1918c6d1d16266466a8ee11d2a380408581bf00dd143e2878e9096eb111448e4b6d8a3a11a44cc89a71e212d0e1b185da967f08c46334b398a3a2b6478a4b219d16256226bc68509ad033e7018cd706463eac6d980cf021647ca536ceaf08723ada38ac2cd0e29287e6d88dad07ce36ba4fbcd45107a183c39549d38416008c8ce49ab889a153a4abcd531239250e67d8d2907ce34e47168d391a5a35fa482d063058d0e5e67b839707d60fb479048ff867649f246fc2812531236e13a858c917742f48bc83e1074a1392380c6b10e0100162b28004916b1404296c52d231a34da44ac5830e35220e3078c0c86531adc194485387722cea421c6a10d462eb241bc33b15a10dce18c83050bfe3aec8ae8291013a0dcc4138b968c670c641ba915d06e2209c31983032001209e2b88181205e344c04f83d08f5b0b344134781a032104a3a9c4f902763dbc6c647098d621a4426bc6890d1a31d20ecc86503b2135a35cc3bd154519f67df813b027240bc4fb463f8c7e1252337c6090e121b5a31ac3b9106e36f2315c48310e90fbe18e811907dd18a623b88428c43116c98e460b90a646c22f7c45f100d17960b887ad097516c622c91528a5f2ea41df8bce85bb0c4c16e44d789e2120c536440588be27ba1f7c259210d0f4e994897b0ef625ca19bc05904850ca66659086863733c40a542ff980217cc225806a85e3022468b42ed805a0c6c128c2551be5056607090ae82ab06041ad411789e62d0c0ac40d585fe34aa03ac36901aa055408b829700ea262c1bf86c3102e1f6c17688ff172a24145d38b2112061a7c1288ba30d86207c3ea881d0de2182a176c0d500ea1b0c40f87d5102a1dc440e86f1102e1e740aa8117052e0dfc17682f10ef624346b6912d074e10f40e082cf01da3f4c03180650652236a178c98b0d86205c3ed894304a2297c5ff42ed8d86205c3ed898b12ae094452f8c1484a317ec5e28291045e) (ReplayFast.packedGroup 6 0x67c0d58e3310f63ab485381611a8210ec659803701be001c75980091ee211c475b843f022510f60918e55000e3acc21d8cb31b2e059c6f38c5d0246395421d8cb31b2e059c6f381cb0ab910ee0038eb3024610de72a80091ece3ad446a84158a92105421b9271099110de2a4842d8b8e11a220ac54904062f9474643a98416006c0ae41618752048c72a8161035a001c759840f98760fde85384688753048c72a800705ea3aca1a3c079196505860038eb302463954004816104060bd62a48eb482c301e465981231caa072c6f3816705e9001e003816107ed001e03c800682c3001c03c816085eb3f5c6cb4161996605841f68eac82c3001c0918e5518763f5c6cb81671bce072c04a816109ae3e3c44b400785ea3ab400380d721460fdc17a8ead0567002401140079d6a0bd47568347000e379c0918e55001230ec0118cb302ce365c16d8389040224947ed8a1312d600b408e844706b60acc8f440078752001c1fbc45517ad0ea60918e5503960584432908300120d8c7c14007824639548418d971a82219471981910396057408482f51d5a42cc7c48eb7000e3ac21c6c11914250d1e17a8ead08aa048c72a80091876008c6598bd704fe0e6c68a8eb5093212946cb81671bce02541a342f59a820394004841d07ce0fb47578cb304ea082c13d8e87003e3aac15388d1048e1c2c75c86ed059e0bd21a3cf8f07c10a1e4338de6824700240918cb3050e379c0b2880f1b2d0a1e0918cb302af002498a90f6824701c40ee882303ae01c40ee81568227291475840fd86a63aa204ac12310cd002675a8009001a00240638eb9012a428c756409582263adc04a8eb3086203741f68cb301fa03cc07d8eab1a823954326841d07ee14ac4154113812a3acc218800901ba031c06190b31f123ab475883dd07da020c20b802f003e32cc7bb80fd01e6057472a8eab1a82379c1fb82cf00c606fc80b4009812a3acc06e8bd71d5e03f407980fb00ce10b41f38eab1a823954756807d02261c140048eb9059e1c440de81bf008338cc4328de6801303f47558067012a3acc21680fb1caa03cc6a081130e061c343d387910eb6014406e840f050e3adc0048eb1072632d41ff84cb0b9619742c285290c963de2004c0fd1d5603ec72a80f31a8230ec1ce80411d5200241c6428781fa3aac0798d4100a2025475980fb1caa044c381875b081e1c343d3842d01ba14ac0e084630c960d1a020c5eb06a60ea42cf9276801301043ad807d012a3acc06382cb050e204c00485cb1c663adc2708414881f025475980c708323ac41ce8ea7081e0f2475485cb0b160a1c743411380a20fdc20c8eb1073a044c1e384a51b2d0fde468838d84ea3a1a1a3c0951d6610b40338347071a3ac2089c3c90226162c743438d81e6350403e80fb1caa03f475582751d0e0a9c1c6870310de419c6cb818b027d0e361ce80dd0e1e0b2c7538ea8868f01440798d4101fa3aac04a8eb3085a019c06e80c7018a30ec20c839304ea3a1c02088d1054e1c0c412879105960ffc75485cb1226190c1a986dd0b72167c80689aa812b03e407f8d4119660fdc86980951d7203fc0818e5501f235040828eab018e031437c86fb0dfa1e4438284371d6a10ec6cb843d1d6e0d1c86e8ead0cbe169412391790c860e3475885cb083610d41ff4347996601849158a6d094a0d1c754863f1d0e419c0c783571c6510f66848eb4886f10dc75a443b8df61c14154886e886f07046848eb687ef03fc65981031caa030c0ab409581fe2014915843b1d6e201475681051d560b3c07f8cb300c203e46a08037020639541fb8f891d6210dc20d88131c660254869443b900a041475582cf01fe32cc07c8d41006e01f40818e5501ba10f40e0922b0eae0fde07f8103018e030c860882282af208c0b5891e812b1bec38286f9100a3ab40828eab059e03fc659806101f2350401b807d0206395406e843b0e1e06fc6f3809508363ac41fb818b02ae23aa04ac095053a23ae1ab8ea8887710ec21b8eaf24ce3ac2402ceb521ba3abc21d81051d560b3c07f8cb300c203e46a0803700fa040c72a80dd0186201447586fd0eae3834411891fa16a365a402c1031caa07040de81bf1d6e38cc6f3853d234a0dd48d447df830a3d323c2c91f18f51d8622f91a68db709e413188ae8cc339848dd462387e60534413840c8adf460c41886f118661b6c2b78b648b47061c3c2454ba0be3e72289c349230d09de0738fec838709dc213415b8aa219840e1876102b6188c24a86610d96168c18987610aa2401c2a584f70762003427788a90fbe008c2e29375100a356c53392570a263732533ca671b9a35c428183bd16e5299e395867715451f7e36585a309ee0c4c1d8802326ea356c55247618cc200342c84661801a09f42e288a917bd188e454854b0aa2003427b8f75205617145ef44958a9613dc24a82351b52188c31fc58b0789188e2a584f7092a08d413a823504e6325a24ac5c714ce1984117854b09de36a45718ab3158a1d8423c84950c7e1ebc0a587df0c4636f45804a678cc2152c27b8af913ce0d8411e8a288ec336a42a584f71a1d19862e186611b520f142a584f70d9e171c5b58e9d0ec209ac1d882c71f3e28a23b0c54b09ee1544123801f0ec2152c36782c70a9613dc87f4a458722106c30f8f5d0125284e2528bf29387)))) (q (q (ReplayFast.packedGroup 6 0x2e475880e5086a070404180070012042c7f182171ff2062c6a084b51d5e3ccc7b140e181c211a2084c0e701da169a070ce471d6a02b40ab810901c248ac22083e30b761302070c0e107623502070c0b5015a3ab405c8eb101ca10d40e08083006e365c070819708360bd409f41099d5a02e475880371b2e001c0048fbf0312006c08480a30749055e7e780ad1d5a02e4758800702ae350420d899482af30ec0d390a681fb11845e940b581fa32cc05a800902ae2fbc757415781ca12d40ab40fd80e202b461d922b08820f8c2d285a91d721ce416980fc816b02b405a8de7035248ac164800908823d8c01590da835302d46f384e100120b2c1678ea91d72022483f40b5816a02e475880ad1d5a0e4401b8d97008e03940e08083000e042c8388015035632cc0f78d4104da3aac1ea81a884db012c1368e87042205e20d4c0b91d62002416582cf1d523ae40d4844508dd06ae39486ff03550f56334865f088d02b620a8de7006e365c072843d20e21c9c3a183d5000e118c05687550a5200240f78d41187a11a42358305088a111a231c0e5082a379c21e80371b2e042c05c8eb1086a070404180071ff2039c376443d896a10f220ac0b91d62039421a81c1010600dc6cb80071ece32cc01c80e7082a38cc0e88757010e002416488f9088a3ae416988ea882b32cc01b8d9701723ac477380e487ab00dc6cb818b032e2bf46a043a59a82085e20d8216827f4d8438840e59d6a3adc072813f0747010420a8bd6827f04fc75b4179a3c23aa2020c0371b2e065c020413f80124682072c009006e0394859844d07ba0e940bc93c3027d05e685e85bf098d0396226853281733e240728d410172395401b8d97032e01040bc8eb485eb001c42040e585ea03920abc1571bcd0bd605c8e551d6a002461d843f02f20e8c7b6936708c642aa05cceb505ea3acc1ea8ead01720582143c0371b2e04240858286817302e420acd410012012c10540b9801200dc75a83d51b2e02e471981910243105402040b980fa3ad401b8d97000e04846f3810b01723adc0e380e51ff60b247c48eaf14da12d47fc80df01c6169e65984e184f63aaa072c3d51d5a3acc1f380e487ab00dc6cb84e11a823e241ea8041032e39548408bd68243048443343d59d6a3e241ea44e180ae002405191f1073a0f1c7d88968875300240e583a888c72304649443da1ba3aba21dc66908d10ace27a83c481cb3e2475740419d66039401b8d97007e001c0208cb305663ac48da91bc85671384020c2b31d6600dc6cb803f000e3ab445e87070e3e04c401b8d9702160434020440f99663a1c0038a511d550f5621f81791256395217ac43f12550ae600490ab182644520f7c0371b2e042c0cb803f000e41c43928fe1026105e6757843f001230ec0bc81ef19664714236846b1d6e0ae46a0804b014a04d41d841ef806e365c03880e703561bfc3a281ef0316065c6a08afd245507be21f800908d6001c294853d03de070475b41ab806e38346cb417983ba00dc6cb8e33021a06340de81ab07aa1d0439a817905ea48aa1eac1dd035632cc07380371b2e38cc0de818d087e001c00483d503dd06ae719843f006e002423585430356350402581b301450bd62658f64857314a415c82f51ca90ae603e843900ce00dc6cb80070012070407081971fda07bc16487431ffa1c9c0e88de7096a383a0d5c0371b2e14a40038eb50a92395483e8a24835300240448f811d6e00dc6cb8007142a111472a88ad01da0704719818d099a07bc9968bd2827f04fc1cd8a231d6604fc1cd8f891d62063c65980eb006e365c01c8529000e06a47bc90650f4906a609f8d151d660e6c7c48eb1031e091c75c889707ba18ec06b8009078a1f5c06885b710d9063e20c83c700ae350209fceb51d5a3acc1f68cb3098a16fc0f14113809a04f201bceb5027e00dc75684a5081d00de0048113101e32cc15c8d41006e037c00381ab1d66152429e8e551d6e10ec75884350722106c0c78e33035210f43ca41a99d6206a41fe84cb03a6169a21ec6fd21a5063e0c78a4488773e2409f42b9801206a4878413f83520ae409f8eac857300244079229196506a60d4843d1d5906a62318d41035239540d18e33037a014c0c581130876437415c86ed9ece32ca15cc529000e30ec07381ef0e861d1437e82b91d0e4d547558eb5057b218487a42b9987a30ec15c82b5057a3aac7548a6d1a0910ee21d859785662f5a21dc0090876008c659443b88c635040d48e55034638cc0de81130a52001c0c58eb301de07bc3a28eb5094a345421d4463822610f475684630b2e1bb421e8ead022630ec75a84a521ea161c1e246eda48e42cc5eb459788c6062c089819f1c66165c8418de68b2f0bd445d8eb31966037c38191bd1d6213867c48bd688c710f4756800900b6082a223ceb9059e3aaa21ec3af022613dc0048c3b101e32cc1f68eb3245611042cb41138012203c65981131d5a10f41f68eb2887b044c46a8009215648aa089ceb50012008c08984c1087a0f145eb85c108d110f6089840e88771bfc07380071fd23a1a207c05b2141044e75a84a51d5a044c75981ab8012203c0b0c3ed1965044e0048113215623549154123a3ea2692089c4a7081d001e75a81231caa00240038eb30a92044c72382028227062c0918e55000e3acc2a48c3b087a) (ReplayFast.packedGroup 6 0x42ec10e80550dde294c8df405581c2034402c80550d5646fa075c3f3012e2bb45618ab115a611dc96f40e58aca053411c824126fa102c01940e195ee2b4c04b8ac31eaa205c3d58c6081bf11e41dd4097812e037c57b898b06c6312a06fc097046a08f48df809781be2bdc11480df15ee025c39191c681bf2b4c55883b9012e2bb47aa881f0faa20743c688170f3a1f6c34e8ab1002e02e457f8567229e0cfc58640b9a04a052a05ac35f13c9025e04b80d109ea1a54059c5890da1025e04b8ae109062bdc0598a870a3e262c7a988151eae422c5868fc109f6455a059caf70d86205c3ed809715c22ac492285550aae2bfc35b8319233d025e04b8b0d1f8e3f2c56940ada2ee46fa04bc09706d2312a04bc4f5012e02b457b80af86d601d2056c4f5012e07f48768ad308f62ac462b916702961b0c40b87bf1eb641e40ba84fb247e06d407c9246812f025c57b91672509025e54e869506ba289c8a5809586ea147a049c6050ca101de3048f3880d3014c08d81a3027901863bb8984809716fc4bf40479f8e20547ab86990296460c3bb89830c2a16f44bf40458052022400c808b048617ec2f94041813e0b0a01cd10d19b500de27987de802b400c004c2e9201d001e0038eb30012010472a8ac11d69001e0038ead002a0582003c009073601141ee8247112e010472a8c3b050e001c04a8fff09ae3e3a003c009089a3adc86e8eb30852163c6f38007038e005465980eb1d72018405c8eb101063aa491382d324da1c443e4879325f21874281845b0801001e004844d1d6e02e475880070df21ccc1ab88cb1c65001e00a8cb301d600dc6cb8039000e01da022c04b008a3acc05c8eb1001201a40038093008e11341cd8419031e3504583805703e2048a049c0451d66001c025845b1359012e0038996808f428c0044045a1ba002200ac0150082395405c8007210201e46ad8972802b010421b40098082395400a83a91876010472a8009008a48ac75a8549008e35040c584690cca19a4876863f081d011e2a481ad07ed01160208e55002a0ea45eb4009802a010472a81cb0012157410040159d5e010472a80091bce005402284b51d6e3ad4839818b00f2010472a9081006e00240908d40808b005402380371b2e379c08580b91d623abc1c9843300ce010472a808300961c943c98705196a0ffc26585cb008a3adc2668e33015a062c0d08d41007e024c07180970dce3aac14b820d050647a475440ad808239540e4818900363dda022ceaf01723ac41c984331bce011c05683db00961c943c983ff0b96163c02284510dc21922022ceaf01723ac41c984331bce011c05683db00961c943c983ff0abe172c65a8fe1002a00dc6cb810b00ce020c0038eb9244e164c303861504ea3a1c02286e7041a084c1ab8e33099e02d405780b2816b202c3b980411caa002485f82e106c60cac221829506d23cec5a340b3808239540e78009040e14fc75a40af831604c2025c0b91d623abc6f38047072610cc00a80371b2e042c0338083000e02cc0888eb71c6609d4743804500960ffc3ca86e9042223aa025c009010e3e0405c804a815b00dc6cb810b01723ac41c98433000e00243bf87830f261ca41ff80b302223adc71980871f02012e1ab9226802b02b401b8d97196600e40238de7021602e47588eaf072610cc03380411caa020c0038bd71d6a02bc75c804b1d6e071c05980150e4a1cb410687930f0e0ffc1ed85cb244e18647fc80e901be3aac6a082b123d102b60238de701723ac475784330082395425a8eb71d6a073c29f8bd707b23dcc7be8f350c96132c36980af07aa32d475c81830f2d012e0208e5500120382023c0b91d62011c75980ad1d5a106c6a0922b008239540258f84815b379c0238eb31d5e02d40568d4081c3150460940ad808239540568eb501be00dc6cb810b01723ac421980411caa020c00380090a9211a460982b91d6e071c1ea8ff8816b011c75980411caa30ec57e81ad1d6a15241fb404781723ac420b80471d5902b68408cb2808f11542cb4041808e01046a080ad00c20d1a056c0e5008e3acc29580ef01723ac421a81c1010600dc6cb8007015a06647f640ad815a3ab407080691d720b3c05a8eaa81c3011c1d140b5808e01046a080ad1d5a015c1698178815b011c0208d411d660fb41a34047815a3ab407281c101723ac401b8d97000e038402380ed1a82106c41d81a90e0e1c1427e8727016a41c47578de70882074486040ed815a03b403c922a808f011c05c8eb1015a3ab41c880371b2e039421a80fd1a8203b475780b50f260edc1fe40ed801230ec07640fd8722106c41d8f5d07f903b67b1801f0882039c855896b0145039e129905a816b02d405c8eb101ca10d40e0808300ce042438840e1808e02e475880ad1d5a0e4407280371b2e38cc2668bd30e7a1e641db861e808f00dc6cb80ad1d5a011c07280b91d62001c0708e33021a063426680fd0265038675a80ad1d5a03940e080b91d6200dc6cb80071876038429481a91a8204fc07380ed19663aac02582bc827f001c01b8d9701723ac407281c1015a3ab407085290352350409f8de700f2055a0d4c41b08f9055e75a85430a5202d405680b91d62039421a81c109f6020c0038cb300c209dc0c58d9909ca48ac2448f62827f038429480b5006e365c0568ead008e)) (q (ReplayFast.packedGroup 6 0x98c13485c90c86131485d80d101762f649b38b011d160afc4c889af139225bc1ec82ef0491068e1b4835102f2040405e8fb71626482c288865f0b9213140d18d0b1f7e00847b388f104fd068e89b84c482f305e42778511201e1a14272891d017a3edc089810116261724262906f109505e6288891d201e1a14977835709de139405e8fb702260404589918f03461312089c51109de10fc22290748203040408984830281044e08985e721be05e434886ad0d1d05e627781ab0226144427285df020202f483b85e71c4e05e409e90590b9106ae2778511022641dc48e900f0d0a4bbc1ab918f0b9106a60048643201d044e08084ef0a22389c05e8fb70352403c22281130ad906a67db851109de1a14272818d86763b52089c0bd0a22002480781d31a32190a080ce6f017a3edc27785111c4e002480784450202139497783df1a322d042ef896b213a1a4c2e44101830a19fc05e8fb7201e1114004851109de13a406a8b410bbe25aa06ad06f0ad902f6905851109de02f408081fb033e4bbc27486850012035400a4101817a13bc2888e27130213bc288818d0d0a13948bc80bd06ea0404713811306d215241a88a131155063605e85d5028104068228140817b0dd427780bd02021a447d78d02820302f4080818d01790406837851109de0404807418d839a0da4837810f24161444277862f06a2396c6878189985e3eba080c6852311039e687898b24ad02f60c481010a221b4c2778529039a063406280c701ba07ec08180fb01ea437c618816301ce1a4435690451a062dbc4ab934d0b96179c75d83c50d1e2f744278397017a0d5c2f584e8817b071c26581a909c62c140d580bd19d610bc6918d6710aa0a744e640bd960a14243e3877d0e6a02f41658e350e1249cc6d141ab838e10e425a8507059621541f383eb197d06a643485af0a121f1c3be8793017a0b2c384885508563b5c1f58cc281cf0da428884ef0a52132c1a881a9201e1a1434184e525de45e41ab934d031e432c087884b01cd063e1b485da81cf039c687807d1b6236846d28d6f1b6a36bc6db8431031d06a61b486431d76176a0c7c2cb038e406a0c6c1cd06d2482c288818f031a01aa0c7c1cd06ee403c34292ef06d2482c0c788f882030da49058101039a221c0d4900f1cde08020d4c1cd06d214440c6c44b106a08020c4c5c306d21444277818909d213943428009201e0d5c0c290bb2222190a0c4c189201e1a14977818d06ee3fea0c6c18906d2403c34292ef06ae463c0c7818d034747047df418f830a44420c6c5110312247461141898b86112c0c486430bbe29320c4c4ef22ce144481f863906d2043c73a4179898a2c4a0b0c34f0989055e22d8dbd077248e4213409595c6025456a413f8c6e421204ac1611565018679185ec8097012c030897c8097012c2e18982809704fc0c74047930e025402381a3097e06344c1898712e6116c0c4804a808f068c0c68983130a011c0ab897c827f04fc0bc41a3930e25d44b981a312fa0efc0c6898308b627bc4bf80470b7e26120d1c5c5130a261c34c8973031a260c22d813f120e01dc4ac86051bee052a0c6c5c30319063e2e28984812b25ec4b98459012906364be80470b8e26120c4c9770d4613d4325917309f62ee467f848319cd0256403897680c3011c0c78984808f1aec023818900c2261c0c6898306ea02520c6c18d00c2261c837828a831b06344c1806116b6261a030c6bb00c106360c680958d7601d4087809512e506360d186bb008d025604a818c83471aec1ba818d930e01840c64095930a02548e1897e812b261404a897523d625da04ac98512e202544bc84f10f1624bc1ba87df021d02560d1897b08ba26144b881a9012a45f449741a98c0a18c40a585591b05068e34a8971008e13d48a5892e831f012c0c78973077236f43f0878f136625da0c7c5c71305011e4c2851f008e0dd44c34047808e26120c6c985031324bc0c1897080c325cc030818912fd0186148935d0c0a01820c4d1c31309060e1b1807482f3034411e895882af04fc4b9897701a2116c7aa881d0de2195c0ab897106d225dc7aa881f0faa1a4c4ac83d30c0246120b0d079029504fe0b0881d0de204fa0b0cf5512ed04fe4b9845b01a2195c0ab8971027e052c4a98369130d055e177823d12cd04fe0c5884706fe315c4bd822d0d8504ce62b825682631ab4262412387b2270a090ca0f140a0fe44fd41118a8e14ec24a866a821b08f42ed41098a8a14ec24a40fd8bfe061427988d906ea39bc34083050c223af44ff88631b1219aa077c1850c121b7c248828107e603b682a835a81d718242b740e79a1e478a070c1b50c3603e407340df83b61d9a05ac0790af102b605a80e1015a052c11e87b8816b02d41b49284816b46fc07080ad029617e43498b0d12d603842b285f900aa2b8404b8ac315da037c7e340ad812e02b405a8aed158601545708ab119c20da458640b5815a172c361810f15da0154570882906ea2c32056c0ad153a0384942860101c21a4c4b580b4815b172c02a89b906d22c3434c809715862b8423c86bf102e1efc6c7405581c203ac57684ef00aa1a4c056405581d62bb4277805501c203440c2821f0bd22f3427d8511161a0c942dc831a81d7015407080d10a5208f48e3405580aa293c070405581c2034445980e501d6) (q (ReplayFast.packedGroup 6 0x1fcc2a38681214d029e1b182630ef23bb42e1852922920c3c1bf864b0b7a042436785ff0cb2029c0738129134e203c19b881a8253170c0dd909702523eac29f802508a6291c82888aa8253008c10589d31f7e007409440e79aa2050407383c51b4a36c46db80031b5a238c218841d0ed904262e190ef0cd6050407381090311098e77685c322920c3c2fb90ef0b8e05040738c2f053a3dac13143318282039c25b432584ea09a426180791f350bde57b8acd157a2c9455542f586be21aa175c0890116032c06690c481e7401c10580f30369097e672825e85cf420416c42e39b260b2e4c5893e859300cc8619356858f01e417b820a857b3c5c93f928710010ae6940838a853b30bc36842958ba21b945f6428b90b6464472484aa82db0d3c0b6426d8ad616947b685ec82df0b1c6ba82be82db171c1a5816d04da0a2c7ba834b02da2a2c0b7860f0aae4aac53b416d809605bc0b685bf1eea0d2c14a828715ad0a561a585bf02da05bc1458295050e05bc307855725562a9214ac16f02da16fc1a585c5050e2b32145cad302de05b42df834b150e012c143c15107b2280c70a904f1b850a0e79b8f470b2a3b1a13bcf3f1e5e0fa467e4263821219aa0b7c5bf0b8a05bc1318abf0d961a1427a84d3092505be14185bf1eea2c0c0d5816f15e617042f78afe82df16fc141834b15063dd45818263157e2ab40b781ab0a0242e413b84f123bd09de0d582831eea16fc581850104c62afc1a58a830d961a1425493810b5a0ebc38c8afe82df06ac280869109f2012c0b78aff22f64e048e642638b7e2b3c1a585bf0d961a140b68f7516062a0c13189e11506123c025814102a21ecc6bb84fb0a02140c8d281131b7e2b72131c47702da134c0d58501232a1ea41888fad009505b62df8f7504c609dc1438b030b8e2bfc0b684d30356012c280816f155905b613b85bf02da2afc14385c515e618a4599814b228642e20b6c5c704ee16fc7ba812d0d961a143af916f09561b3c256816d0d062c0c0d58add155a2bfc8d6814b05c60a6485c428784ee0a0e2df8ace84ef171c14182770d9604b434285bf156e05b43af84ab095a1b3c23488970b2209d41d88c5f0c250a0e09685c71eea16fc365868504ee17141418287095a225c5f4428795760a1c1068bc10c6a2df2143cb7b0c6a2ef2141c5c50b8e1b2c09686851eea134c29c8d4524ae085c7c3883c84ef09dc7ba8ad70b8a19dc57d4277850e09dc26985c70b8a0a0c4f289df077a3e1a143c27709a62764141c12f009509de13b81ab0b8e17145698acd077a101213bc263069606ac280804b02a23f4478a42638b8e098c365812d0d2e1a142df8f7506962a0c543860f04ee1d7c8b781ab14ee2b648cd4277869629e41a585bf150629ec33b826d8b8a2a02131cf7506962a2a124c1cd204d091e0cf81408483073499042399baa327c0b38d86800b15947e28005062619820b7c1130ef61f4c397845d251611dc23d8abf02de201c581416f95ba05441b48d9b192a26c40b7812d1e7903b60c280ec845b48340a54223869a01ba10ec3b90c4107260e48900822315140884217a4ae084e1dc86b88423016c19d813d24ca160c5b0420d88be22d2103c4f9090645d48ab8185073a440c7a6929e83e319fc2d940bda6f602f20f7c39f1355074e34e872083a30edc2d8411d823a19020d6c0ad161504a63468128822706ac57780d5031a044c57641ab835a06360c68ae90b7e035457781ab00ea074a0d5c36301ab06ac57481ef0296074457680d503a507be54a876b03562ba42df81ef15762aa40808aef1ac6296457341efa27e04020e9c5b915cd07460d585bd15d107262ab860f105a20bc41887db0fce486a0d5c1ab031a06b62e38aec83570404577869b03562aec35f88170fb62aa4408872315cd06ae0c68aed152a04043f8876a831b04040c68ae7155206a62ab845b077236f495587e10fb6181430387a30ffe052c32b85fb05220bac2f88ebb07e60234210418d831a1714577418d8e460402093c6a90c1e182a080ced106c60404577834f0b8a04045778ae703521b14025812715d229fc56583d902a206340f381a3a12e37fa0c6c12715d22b9c2ab818d03462bb20d4c12715d2155c0c68aed02022bbc7ba81a395e2183c9558aa8831b04042e38aee824f04042df8aee820304041b48ed0820304045748af1024e2bb40bcc60f0eed049e76881138306170c57341018b722b9c35d8ed103062bba06acaa901aa181c57485bf0ab22aa45778923248903562ac92aa817b03943dc40b79b621b246e34015a58e1f647ab8900801314440048fdf06d21c4c05b801506d2364a00ac0bd00121acc905863b002a4a7205ec0091c3602f486f81410d2a120c2cf40bd81aa02dc00490230c7a02f424184c481ab13bc2888b0709d206140a040bd801214447ef89a3031902de2df8009a416144405e8fb7022605e400486ad207e02dc32d866308ce3f640e980d4816f002405e8b130d92002405e8511207e3edc90581132666040405b88f901fe1a443568c6b01773a2c02540b7817a3edc08986830bce06a2004c179017a3edc089810116260da49058511016e0dec35a80210012343447c80ff098a1a542418399160e3efc8cf81270662443a05bc1a302f20b9c05b822306d20d4405e8fb70226040422a8b130cbe) (ReplayFast.packedGroup 6 0x20c03f87bf1132445c03d80130002034411a8037125901ee3df801300f6228c07280b080fb1e7403e88988027004c000814b010244aa009c0010026251c06880ab06ba08f444240138002004c040cd730fdd004e0808081114e069400985b91299069604088a7116216d44514081810602042af85d882030004055837f0e25002e00580ab800204040d28001112202ac03a81010b723d5448b41a59f9a229a080c891020206940d5407d810601f48b541ab86c6000403a88a2834b170c45840b180fe020c0584101912202ac00080750202228a002c291000904060008723000201d440b87ed0106020408085d7034a0da44a641a58002034411787ed0102020c2eb81a506d222220d2c7ed227a1e743b1808300fa0204156864d0846224a080c00100ea0404440874d0d26069443e8877010601fc40b87bf222e21e43ce912d230a21fa0d2c693102e1e7443b912d192621fa080c00100ea205c3ce808300fa228c26a869306c221ac4b58101224a224a058c899222e227a055c3631121004e00080830102252c7e340018002074473d4001916e07440f480011122002e1ae88728003074c00086910156002c35692b925760abc14883551609002e055800b03a60004348807d010202c400981a5160a353c1aa81ab08220abc75d86b1145d06ae000807d010210fc5af8d4b1a6214ac0d541a586ae0a440d88b5f082102c603f807d01024bdc11382911a4902ae000807d01060204055400b8002020c03e8081001602ae6a483570c19002e0e98001001602ac95c80b1082606940da84f91c2106960e981a5270208ac1038263054902c603d82910532209c58240ab80f6104475d8291160a05f417c400b80fe01f4040852516be34941488410800307840f6809d013e0a5c34880ab00160004058807b00fe020c04082ff06624aec71b82b7056a0ac414e90e31c6238f42bb8e2b04661d2c3b4838105e50a7603d81ed03c20cc414e88a28663027404f83790dd61464192c37711f10a7603d809f013a0bfc348807f0106020495d8e37056e43b4871829c85ff45741908379027d0a7603f808301024aec71b8e2b056238f41c088dd11ca238483588e883c307b403f808303c217fc3f892b3117e170414e88f511e623bc8a684ff0f861f143f5883322563f0447b88c50632457214ec8a300fe020c03e829d12522aec88b83bf22e10a7644f807f010601f48a684ff0f861f143d087eb1066109489583bf12163f048ae8319118d07860f0829d12820a94481429d83da0784192809d013e06ac03d807f01020a748ae85fb05221a2c1908469180238e417f8f811c4a14ac71d429d81060a7447788cd11ed0c9603f8083127a2554498914d09fe1f0c3e287eb10663f0446b831922ba252436c85b7114d07860f6832503c223ec22c84f308d2027404f807f010602047258e3905c21bac22481db1ced078604f84f300f600dc37586a7075613ec16484891f4a22fc041808103c223dc46286a51869078689681e10f363284469432589e607b404f8083010224f44a08325006e1bac1d5893909ba18242eb8fa50fd6233c4188dec864b01ec275848b09120b22152c07f010601f44aa8933124e4494898903a84c7098c14ec08300fa44940f0879b0f7a1d72131c07f126219c4490422b8d22020c0408939127a25042eb87eb106247dc46781850d620c643c04207810623ec48188f7119a061447741ed834e07b2101c009257507460e888b703d2074445b820309aa012c435909d025e13bc7e1889e8407074445b816d097e22620f4c4d5176507460f481d1116e227c03f8083113a11ec27e903b0f821edc7e488a70b761d8445841e983a207a449441ed89aa42720f4c36912820d8c467891500fe140c2e6885883a30da445b81ab09aa4afc45f88991126074444e41e1810601f404091552249074e34884d5253506ee4c5851f01ce1a5427c914b00ea3b440dd8075062e1a7c11584fb0a3e01d40e986bf102e207440f87db0f3a1e343ea8a5513ad074e1dc80171fbe32520ddc0af1316039c0dd8a4303a613ec38e8a4109fa28fa0e9c98b015e147c0dd8a2d1486039c34f84f90d2a3e9c8bd82448377262c07384f90d2a452c28f413d942e00dc5534129a24604f47a740e78a3e262c03a81130252039c5528037154e448c0e9813d82ea0fcc20640e7a54e1afc40a8f570a3e262c6b18ab7006e40c4563901516b6147c35d89f3035a11746b1903309b62afa057c0e7015e0a5c09e898b06c6273a09ec13d1f9e078405781bb1655078605785bd18ca06ee40e86f10226039c0578ab5161a35b417781831541039e0c180e7015e04f40dd8ad90ca506ee24191d48313081c7df413d815e060c14b89d703060d84089829706ba4a5c0f68cae825332bc084cd63255102be08481130d86207c3ea881d0de202bc3698361052e1aec1ae8809112222342e592a91ac62a3c34a84f922f606b41d38aeb0ef635b448682cf260207840f482a50e2e423c5054109815e039e14b85da814f029c2e384c70b7a171c05380e70b860d9c8a48363061e04247ca926b066204a484f8a071036058c02e813d1f5504a647f884d0b21042607385c3061e0dfc0c58fcf064a331a073c36722920c3c1bf81030406062c3228fcf0b86291c26183c508820c945a540a786ce0d948a485c7014e))))) (q (q (q (ReplayFast.packedGroup 6 0xbfc36188170fb6052c56d8a5f154d0bfe5708ae3065a3f1c40a8f57063e1ddc480860505fd0cb60998ae5152634bc09f8198801f08dc27c8e89001e28744b0431f8266367217fd17d15b904ce0998ae303062b6a099cae303320da42e18ae10266315c0898ae508be396466e413395c61c8c571836915ca066409980d2810318143078080833323f40cc8adb0b8a0bde3918ae28333276c1af8a9305ee2b8c0b6807b05fe2b8418f84bf02262a9c5c584690a3a2b641dc81991e5212946e4431f93b60bdc571835f152605b42bb8ab9077a0cbc0a083c50d9236b217fc2f70b8e2b8a17bc57713b60d7c56d818315250b2e1ba82ca85bf0c8c1654021804209f417b40218d261a5418f937105fe008416f85bd0da9008616f80210d9a19ac3488695001a0c7c262936e85bf0b7c18fd37118490b7e16f831f26e2315218fc3ed0d221a544db84c518990b7e9b88c2505be4dc461c93710d261a442e4858f063e16ac2208021188230fc5d5935f18590c7e349869505ff314c1f483c518990b7e13982f680430b7c3498695078a09e46218021114209e41f68c46804309e4622827907d6311c4de866926ee4ccc01042f78d2240e216fc27904f6307a0cec19d0c2a181c60742b5980a2edc603419d9106302a0cdc459076e066424b87af0f561e843e88427033614d20ccc459033206745fb9163084d001652c800484df07347cb90f884c7027404f83192332457414c8181205d02ae0558112848729d41b941a3905e460a0cac5b91a02237c580413182622adc02585bf03ce2afc1ec819506ea29e20cac32302a2068a0bbc17706d21c4a0bbc6bb06d2039c0ca8176843f09bc36d419586d2039c78f417786ea0b8a07bc31f1ef5039e16f8375032a08ec1b483c102620ad4121821f01ce1a4c2b2823f05ee05dc01780f7075e353442f8605250a1b0c40b881d0f561bc491082f5146103de1ba83c101ce159407b81950bf205dc20386bb04c616e41f18bbe82ef04c407b8375078208ec15a824305be087c07386930aca08fc17b85f906d21aec4b090c306f22d8434781251c12156c68d863724f21b840bb8ef120b60d442c588aa82ef06c407d835102ed0bde5e490c30ff90b7e16f80e705e708fc06842df856a0dd41e08087030240bc0c2819501ee04c4073869312c211a416f826304e60bcc1ac8d3b21750bce0ca80f70d7604c48748bbe85bf1a4c80683591a4d039e1ba80f701ce08ec17942b586ea03dc073823b06d20344660423b878204fe14885fb010a0b1475d8303047604fc206808b05fd04fe14885fb010a0b1411d8ebb0606021c09f4085810a027404f82ff027f06040be813e832b0dd41e0819506d203dc07385c31981065601b8b5a815f02bc0ca4109860a17fc5398fd881ef0dd415a80f7021213dc1e0901522ce1bda084c37507820ad462b82df06d20422179c369198103de15a813106ea4e5c27b8009078218942fb86e31936145c1ab90b703f603dc78c42b586d20ad42ed4243805200649bd8242856b0dd44c5872306d224fa098c2f3055e0da403082f30cf604c42fc896b0bb504c60988369056a04260848cc085eb0d7450b4131856a1acc3568b0102622acc56a83fb15f1043608680d085e71ab435a83c102620ad456a82f315f104c6356806105ea0bdc0988a2885ef28a44c78d9285eb1ab434342b5856a0b7e1b48cae856b0ad439182de826301844c786b50d0637144a88079212e2abc02581410262376a16fc6ad15890ad63568ac5157a018435a8369021e262c27b867b229632ba030c2b506d21ab403086970d821ad45478abb01ce043c3418abd0b8606b4551881d0de211743fa82df075e371450c40618d6a0ad407386b300c2192c17a82f715e50bd615a80610d2e0da436086b5021e044c17a8683154a2a3496b835d075e371450b42f5876e1fd2030c6b5056a039c0308369015a170c56d8a971cde24ea030c6ad00c2170c0d640618d6a0da408786ad0d2e1b0440b87bf15ce01842fb81ac80c31a0c0568acd0c4a0182157c683055d0ad635686b316022b5456282b515f20fec55942b58d5a0ad40d68ac515aa044c3598b010d060bd411e86010b1a0ebc59142f58d5a0bd215ac6ad056a0bd61b48e74856b1ab45628ad50b862be415a82f38c52052a15ac6830c4a432a158c0d321fd0abe36e90ca855b2da417242a5877214c46de429d898a19ca131c5f911b508ce85e8bde845701d47a5412f809627540978aa2844f33bc70b81691d01081e1a6870100dd07b61a780a683d32584068405586c616f42ed85b900aa288450c8195943647ac50b405586ea1b0c40e86f100aa06546288653029613ec40141e1915643d45a54195832a2a820e9ca2b12a6285a0e8c2df25962a82099c5c3015a04cc47e40018002191a0d5c0011fd906a60008c78834b0004196414980023fba094c00115e90406000814881cb000438840d580021d92058c001101902ae22f8ac88107145485b4081a6b62c0203ec6c9115501ee36985c715c201f403d8d2e80fb01f4549407f897e05b203ec36915c901ee55381a9002716fc56e400b8522168c8ae400180260dd4000800b102e1afc34e8fc7124d004e445800b102e3d4c000400b801601ec3df801301560dfc000807d01aa0bd401b889d0252227a03ecb1f002501ee449807d0016) (ReplayFast.packedGroup 6 0x13dc27a82c107620e9c0f885c70b8a0ea41c880f904660dea1d4d3330a2e0dea1c8c391216e145448e84450aa107c62dd863b0b6e0f149af863b0d5a09ac2d285a10b5607c41a9823a874f0c9429b891d0a8613dc1d884f50b8a0f1403e85a516dd0c962e38325097e17141a88079078a0e9603e83a38b7e2dba1cec01f216201f21c8c3691a210d4629e80f916ea11b2192c2f11832145c28a8351018a0c9409a838107073dd435685bf04fa11b40f3826a87033dd41a6819086a3418c47c80f90aa50c961788c190a2a05b419280f904a604f2192cb150aa506462e286ad032213dc192905101b50c960c8835103f607342e2851520a20c92100ca6914ae048c519419186a207340b686ad0402040c1bd821103210dee0ad891c86df05b42ed419186a214ec0b68f750b7e225c0e682010206425c13e91110e6e418c2e283c50516012c0c889d913a2048c4f0419197d61e140c88dcf02ce32621b5ca0113d6048c50643519eea1714159827d0d5a171c1e284f5178611b407c83510d5a06d40dc835506b3098c9324351940e057c108834b9bb6012a159c2b30aa50d1e18f8012855b1fb43ed85590ba64922010c02105590d160108b7084230084108433f804231da19ec02106790ce60108344866300848a5432f80422712196c02119250cae0108520863f008494d431780424292188c0210ff90bfe010917a85ef008470c42f58042438a171c02112d50b7e01088d8844b008411242c580424252136c021214d098e010900c848700847b5423b80421a3a0fcc01d003e15d20f0c02103c105ee1368f6d1839045622d83b71a3e3cac0bd904b022905ce059817703f201dc00b86bb035a1b0c40b879d047a08ec1218a2b156a2a2c0b983b7084e1a7c51d424380ee1aec0d6825704761aec03b81ad0d86205c3ce80170486098c302860f10be2ab41f9817a84c7008400b85f900ee1aec0d686c3103a1bc4910864f015625ac12d42438b72005a11dc6bb00ee06b4361881d0de202cc0bb8017158e2a8c39885b9157d05ee1db93108167005c0bd8c09016508ae11e81f882f707e400b823d002e02cc9bd81f9047e08dc792807702f6176c8df83690cf2454422f8cdd231613ec0098b07073213c40c38848816705ec0fc8077002e0f0411e80b313c646fa059c02103f2005c27a80b282f7005c0fc858b02f5003e1e1937b001d05ee03b801702f6315c23481f904e609d411588aa801f435409c800e82f7005c1e0823b02961b0c40e86f118a205cc0bd85fc847701dc056422b980632920fcc0d1002d0726379857c827b008436840778b86005a03ac45f00ed005e00b80750312063401081bb1316043c4e283170d3e0bd42ce8cae802f01d400b92a9002e06240fc81c91f8e205418880751316043c14b8a7700962a9439d813c802f06240fc81c91f8e205c3ed88150ee22074378879d0d3201d44c581bb09ee0ee400b92450b02155433a8021021e45ec04b8b3b08b617ec8198427062e2eac19541f98042062403a818d0376262c0878009138a004c94b8317125e4aa423d81510772005c1b7833f192907260c4807503921b0c40b881d0f3a1bc4010898b037613dc08789d722f6090c55a80970bf61a2c42941c980ea043c0c4898b0376070e901841f257d063603a8189004206ec90e898b0316043c4e286bd102e1f6c3ce8a8d077216048529285120e116c0e19032831301d40c48b6300ea062458c818d131a1aec1a884c70b35063603a8cc1004201d40c48b1905be2714087418995020d740e4807505be066c35d818d031204e40af8351098e2b341c1804a83130b7c7e7823b0312299452b8a6b1cae004a0a2c021028a424a0e4c02100ea0b7c08789c51981066e03a8cc100ea24fc540891100ea043c35f88151eae2b3401b8afb0026140c7e0418d80ea1aec0bb810f157a0b8c6608037031a004c40b87ab039106367e38b3c80eb008403a836915022bec34f819b15ee1af440b87ab03f231440a585fb031a271458f8c930671063603a8af7031a0da403a8afb1da6063403a91d1150107e60cd807515021a7c57b86bd102a0c441b48afb045631440a5804b0ca613ec566873b1006004a0cdc075033628840fc802106d22bec1b089df12d607f427b836706ca194c27d854f0fe611941aa80e083f328840fc836101a6277a0fcc5bd15e63f3440b87ab03f242a20cdc36900ea2bec7e38817102a3d5c162811306d22bec131819b15550b16010807506d22bec7e38815062217fc5408c930096004c39d8acc833700844ef85ff0f561b441628013215a324c55e819b02250b161b48afb1a3e2af427a8ce90225098e01083090bfe333494d801283f300842fb90ed25362af400981c99a3e2aaa073cfcf08d1004e0098adb0b8a039a03dc5fb0522098c0fc82c48027039c00980e70b8e2b8403d81c915c9090e14885fb23da2f1c1748c9a833318240a54135804204d2099c26307a1039e0cc8ae302660bfc1218ae501ce43343f88b6715c60bdc34d86bf102e1f6c6de8aa684870bfc099831f04860a5c2e18b6684870cb418f8ae30266090c087819914b22b6a196c31f05fe170c52e431f80422b8c0998243021e0bfc0cc81bb09ee45ea121cae30d8620547ab824323460bde56e85bd05fd090e18f82f702960bfc121819885ff2b8c18f872315c6)) (q (ReplayFast.packedGroup 6 0x3fc005801319562dfa005c319270e18ac0059047046903fe5c28c27172503be02a81bb01ab47ec056407b80f602e62bb801680f705dc02a86c3102e1f6c03d80d5017217ec17580ef0a0a08bc099823481df02e406a80ef00aa17ec36188151eae205c3df87db06320a448ae81750eee1fec30285f107e6445c009803715be08d2077c0b900f605dc02a85fb05d60d8c06a86c3102e1efc077831922ba05d41af89fd006e03fc97a8012817301ec361817701aa02e440c814b015a2ad4097c699034502e636188170fb60d0c33680b881df05dc0b780d481730efc05c40d581aa01ec5bd817716fa05e45bb86990d86206402a81a316f245048be40d580f62b0c06a8131025e004c0a581770d86205c3f680ef158d04be06a8131063205dc36188170fda1efc3ed8055052e04bc09a890f1796156492483f9240201241da8281050a0d6c240915e826b1b0c40e86f1102e0ab47e58bae825f03540978131863201549c386c3102e1efc3ed915d026600dc0ba80ff045e004c1f988390af503560c1893680f71b0c40b87db01aa08bc0c181350a0a1b0c40b87db102a3d5c02a85771d8604c453a807b045904d60c186c3102e1f6c06a822f241a015440a8f57232e24dc098890900f6052a06ac6c3102e1eac06a8013263e04d455d8aa30d86207c3ea881d0f1a205c3ce87db14aa04c209ac055026a08d206ac05501aa08d20b7cd6316ad04c60bb8d7a825f1b0c40b9369077a1f6c90691f926d104ae1b18c2a815f1394009405583060152047c399002501562bb80170bb6023c36188170f5602bc2ed84f7025605dc4eb8caf05fe4a140bc8c9500aa4c7c00940af825602bc657412b825e15dc00b85db011e070c0958012825f06ec2ed812f0c56004a097c1bb02570dd44eb8fc71f964a5a091c1cd110e241206cc2d30355031627b916706d2475c1a7837f03fa144c0c68af9018a0cbc27b829502460364063812b05be004c09784fb029604c45d280eb175104c61bf818d15f20a540d6845b026104be0628123018e0364095801309ee07f4289813d05be2f0c8eb834f06fe063414a8af9065e482439f81ad08aa32e4220812f02de05d40da81b30c360adc09c8a13076505be1dc816f0cde100c23d8bec82df305c3388be682630ee4337821917d904be5d08ba9170e12ca091d1d703fa0c04091809d04e605ba091d209148d03168eb84f703fa0c041a782df018a05bc04e812308da0a72091c4f703fa0d3c2628bc281ff209c0a640d58bfe0c7a042c08507a1020e146856880fb127c1e640219dfa3bdc2668e3e801b020c010800d01aa0e92006c5c70b8a0e8c04186c90042003429b853f01aa12fc03e8a1f016a085c025833516b2036e22d812e80fb02d40a0406b9ab6285a010c233010500362e2836901aa01ac00692470bb5003600480830d9212fc35683750b7e00842e3891d001a035403584d901b601f407d90eb2716073431b8a3c81b7420413f833925b9035606d800901aa020c25f8e111efe050429e891d088a1ab42a1854900d62ecc0708355047617744ab85630c050356041853d123a035407f865b05c503fe041854901aa0d4488440db810614f448e85430cb6427206ac06b031d020e1c0808301aa3dd403580ff0b8e16fc1a68279074609ac098844502464d7c06d412394de28dc52d812312d904c604180ff074609ac7ba8267136a09e4883834d212e16fc2e285c701aa01ac004891d04ee3df40c880f901b604c44b641918a2a171c1c140ff8b8a192c04180d51eea01ac07f8605123a426428a85bf069a09e413383a3070609ac07c8103220e26d406d804b026309ac22a82011bb6378c09683250b2a0a945168287147d03fe32580ff09ee020c1d1826b04ee11143708cfe81ff01ac1b740dba20e036c65882a718c5036e28d83e91ad23a8a041c27d1ee901ae035808301ab09cc7ba408380d609d425f806b010615242a182c51af205043648375212e02ea041c3a3010503161628d78810712fc062823d00d7020c181808300d609e47ba406b810601ac29b891d0a86036c22785c501a9036e3678a8505b60de447c406b81b6033428a806a81b712fc06d801900564e2c1ee83c700fa14f423686631239036e16d88f90a2e01ae81f891d027a459c06d88f900d6094c7ee40db923a111422780d584f612fc062c3c500f9020e35682f103e20afc88e80c50106036c48e84bf01aa1114227854f06d20d5c888826f036e0f14407807c81ab07c415f80c506f242da041c5170105031606a81f10322447411985c50b8e0afc09e85fb01f6031435684bf016a050410180ff018e1b242df813103ce190c1ab894313e2356c5ac8eff1dba19344fc4131897e04c2119c4bf03bf17141e2419181aa12fc2e283a3078a07c488e80d50b8e01f429e85bf018e16b44ab40d585e207c488e82bf1eea30641a6827d0b7e42f40c8826b01aa0d5c6c440d59eea09f41a681910b7e0bc40f8911d183242f4135810304ce26d464184fb0b8a171c0b680dd018e031415f82970012004c198864306ae09dc119849308ea0c2c6f18df9126a0b549a683250c0e165430b836b01aa375c0ef8e2e864b2eac3ac430b8012004c49a8325137e2704185899a864b0c941fc899d0c0e267a192c7dd09a108ce0a083271bb6258c4af895d10a2256a0f8c3250d9e) (q (ReplayFast.packedGroup 6 0x11605680bd055e028c022814d00f6102c59b40a385221a2c2b88d55014502b6056822f017a002c07790cb0c0a0fba056c5fb0c960bac148868b0ae2028e1ad81871a25027e2e38061013e0dfc08a409f8b8e0da406a40939cd21b2473f408986d20452030c061014601cc7e7810e80c302242ff8f2d0112028c039809306f20ddc03085c3021e29d408440938112028c04985c3012e1d2409c800b045e01cc2ab8133022615fc08787d9006e3d5c36c8012812701cc11780890126052c2e1800b021e16f409c80ad02ea061404f8012815b052c0568013012e3f541fc80ee815b156407684f307e606d47ea808d015a04dc816409f816603bc23c8a38813b0c840aa408980e6043c04e801306ae024c27980890369027614885c3014601cc0a584cb14c2043c7e7812f078a13246dc80ee81130a442e18353051a0d5c1708089014601cc58880fd09e61a9c04e809f1f9e2f6c1648311078a076c73b8449089a0eb2051c305014617fc17191fb065a170c049812f01ea0b0c16083b102220c64190811d04e6058c05d411186b6226c6cc8273017503d618280a30bfe0b8c17d85c300160a04148835302961fcc8108e5081470c142ff832d0b86002c8fd82e300e629c41408291025e052c92487d90fc64464090835f0261024e18280a300e63a7c41081110146073403985ff04122d7c07a812305863aec11782810296170c33580930015044605181cd00e60f3a051c5ff02220b7a039c5c3014604bc039830902f206340ff838b03120c242ff866b0c0a170c00582811ca20a440a5418d861217fc0bc866b0c0a170c05183c5025e01cc062800b241e46ec1408e510296189c1b689ed03ae09f4025811702820fd4639417980e6483c2328467148d01ce05183090b860dfc2ff804b099205e40c5813d025e0f1403982f5035e069c03c8e0a80e70c2477480a706fe0a5c5848d6504e209746718ebf00e61eb20bcc0a30992170c08b8141025e306a051c36323f6012c05383870312063458480790b7a028c0f983090bfe19ac30282810096170c005814b1ca20ebc0bc836920b905e685683090bfe19ac32e80130fe218b422788c3072e044c27f81788147012c053818d161201e41c387f10bfe03e409e88571c8e028c00d8163098e376a0c6c04b04e6029a0c4c273186d060e38e801282f716e409c400b80162be20bcc00b14210206005808082ef002c0ca417380160ac20b7c00b0529025600580948243002c090413980162c0209bc00b0a5d04d600590fe8267002c9b6413180162d52097c00b16d504ae00589ca822f002c6874115801639d2087c00b1b250436005856081ff002c45c40f180162b52077c00b156503560058a9e81a3002c54440b380162b12056c00b1751025e0058b0e80eb002c51440558016279a007c00b161e06640d6400b801e02b4005810d127d00960ce82b4802f120c009400f804a015403a80b3015a4e3403b800f090e12140f48016801f0154056938d00ea02cc03b800b0d76025c90b8cc100ea02cc02a80ad271a01dc06880ff001d025e02a80ad271a025c03a80b300ee005c06880ff0bf2003c139827502f6078204bc07501660c64241862b22ea06141ef8f9108120dc45ae8f8901ee04e4934867c80ab01d405984f900aa025c18c82df1469025e04b807500aa02cc35d831901aa1adc2e4409780ea1c8c8668025015a01d4361881d0de2025c0a5810f08b607440e9405580aa01d49c380b280ab01d405980ef01a208dc11f8f2501e2015418c823a80ab03bc391807501661b0c40a8f57015a1ad435b8c9500aa468c422410f815a4aa2078c07501a21c8c110871a81df004c005807501661b0c5668fcb06ea2bea03bc3730c65005e00b800b06c6330203ac07500ee002c0778363031103be005893e80ef1c8c03a879f01e2052c2fc8077065a096c00983b7039101de03a8b4301e201dc8df879f01de1a640898fc7102e1e743d5845f14fa045412d40f180ea2d0c07780770bb60dfc8df80f10b7242e2078cfc7103a1bc4965912101e21fa45fc81371cf103fe149856881df01d40bb915102ee01d40058afb025608aa03ac17700ea03fc39189d7015b0d8c0b9407580ea03fc0778c57021d01d607f80ef015a044c81a8013025e13ec08b80750295045e1798117046e0342097c0ad25ca044a07fc0ef02ee04bc1bf80fe825f002c57d810f114a3304319819a821f095c05640ef81de13dc16f800b0b862884660835d01ff0d8c0c640ef82ee044c00585c315f63f1c40a8f5720622b3205cc307148d01ee0a6829105ed01561b189d6804b05dc1ba80b2801702e402a802500f608d409986c3102e1f6c5ea800a80f701540128a850bf64e1c28f4025801608bc4f4400b8306002c012810f0d86206403d812f06ea2ad206acb11233d01ee0a5802580f601542fd8025169a0d7c87689f4804b009402a85fb21de01ea012c0550bf601ec0dd83750632457495f90ed02ea004c33891231411002e03d80550016009406a91fb03062d5c5a68c2716a103560c18b52804b002c03d8369004a2d4a005c00b06fe01ec056802580aa15dc3f882ca80172ad403d805501aa002c07f8fc7102a3d5c369807b004a194c07784fb23462c1c2de82d0804b194c27d802481df2e0c6138b90801701ec02a80ef0ca61ddc302828f163e) (ReplayFast.packedGroup 6 0x992033c369001e1cfc0338073001206b40a58455203a0d240b78b65012d01ce00780de80d3002409a80090009003e00480050012028c1b48009035a01a41a480d100ea01cc27d80670096025c04884f703fa086c62b814b001e16147e0882f0eea03c40a88fbb1bf619d414d8bd080e70da4004800b00d20d2427d809701a23f04416879d0f5601cc07793050772055c059808d084d0246004813480d30024033901d026a00240258067014e01cc8c3853b0a820cc40a5858522ce0da40d6800b06fe02441b1904f165a04ac0b780ea80cf002407780ff00ce09e417e830d060204d403e84d303020d8c7a88155148e284c22480691ab5019e1b48009012e026413c8363212e0024187830d0096019c27a854f08da10fc090827b1c0a140c078409980120c040fe813480cf002403984c519be05042628db2807341ec4d040098b8a171c03f85bf069e01cc2948067031613dc0fe9209018a02d480e87b5027a0d8c67c87f900fa180c1e2905303020d5c2e58b490852002406780391b5a399c6678dfd25d63bfc767930d037e271c06c40398132050c8db930d003a00d41728007014a32f401c8ca918b60a843fb40a587d239a42858dfe813331c41f48dae80cf05b403f85bf069e01cc1bf8141013236b405280b70a7a152436a8db5230e36146d784390382019c1f48c71202609ec13a8269000636946c88715000d02961f383ed1b5e078c638409980fe0f12039c0730132045c1a780a5014e012a052c09900e6045c2df872b1a8a003441e89f70d421b5c416882f0fb61f9c59a85c524ae155c96383e711d902661b1812d1d9213dc0fe8099018a3bc40d98073234a02ec0b08cde81330d8c04c812d03fa13dc0d980c51d924694052804b1de2376c29e825f02af06b422d80ee82ab07f427b81b3234a031476483851de202ea052c0c51d920d3c0b687b50a7a01e405291f10739026627b826d025a3b240fe80df061e0e2c90480730ce6055404c8f811f7213120aac12d1d9203140fe84f70366037c05280c703aa027c3b340df83fa13dc136854e80e701fc06f85c300160c5c06f85bd01be13d417f807281bf04b406f815709ea3b240fe80790366219405d40df82aa426427a80df0a9e01fc096804b02ee4f0c342868d002e0cfc1b4817304fa05c20bbc4f501be153c09681571d92031461e417381e2140c04b4171844e05c46478165194d05c609683e902d608e206fc0df0692320a06fc12d0096058c29e84f501be4f0c342868d067a09f412f817104720fb4438417182d6059464383e71911037e09684f502ae3b240d98057018a42cc03f90ed0b0e02942e482670c06031c5a280de82c713d425885530a9a3d9c99e415583fa055a039c07f00e601fc27a81550b91055e0ab807f0009055e03f813482ab459c09a414d99e606e205cce0102ca39aa057cf11099a390a03bc0b9015d01ce0398076827f0714417413791ce2f1c2384131802e02e4255412f9d0a388c0b48cfc82470a34301412189ea005c07a80af0a7a0354145411d839e3d0a088c4cb0a4d043e265848c8213132c291401389ce004a07ec4e9002503d6275801281db13b400940e18816004a06ac185002503062448012817b13cc00940b989e2004a004c0d7001102b60068240812b003487c4085813e255a03ec0c514c501861cf807c808b171c03940378d9e0382004c0cd106d001601b814b000a027c0d680ef0012044c22e804500260fe48d380f0808b018407880090226011400580ef000a027c0d68085016604cc8e54085800a0da40048037042a043a030c005013e06b407780090226117401b814b07e60fe4009836901aa0d7c02a8a53106a0dd423a84fb01a203c4945804a8013011400580ef006e052c002809f035a002400983f900c204e430383b9246d0186077803702960014022800b0ab2027c0d680610c0a4aaa030c005006e052c04f81ad008a002c077800900260fe492784fb012a1f0c3d080c0808b05ec30080ef000a027c0d6803702960114059806102264b84009808502ee48cc94c83f3050203b40874085806e052c002809f035a180403081130fda1ffc0b84061800a0b8c1b4810e808b001404f81ad006e052c30090ef01e21794089400580c203bc3258005001600dc0078044800b170c0d685b90c02025c32580050272052c2af860f01de03c44478013010a1ebc4188d3709f602b479580b2815b2c1c1f9845b1ac102163f484ba810311740774077814605ca01bc03700c301840d640378bf60a4401b810f06d2025c040836301a21a94180806d045e01dc2b5814d07e602e474d4077860201b411782911a02002c8f78138806f03fc03b8623006d01de03b813f012d01de41685fb052203fc0408ded00ee034201bc03700261f6c3df8085015a025a042ca59001640540429133027102e63ed80b9012e40541b48139021e465c52c800a81731efc01b8013015b32dc07840a380e6170c05c8134811b03bc369807505520a8c155808d022a04d427c80a3027a07f40da8185002602b42e180b9862e002a056c1ad043a116c00585f90296003c7b08df50ca9028e09a80ef00ea0aa415581731f9e06b410e8229001501ee68380f0808b025c22d92ab0cda2cd201bc04507a217ec542803700da01ec14c80b9021d01ee077808d017a002c2b581570271)))) (q (q (ReplayFast.packedGroup 6 0x13416c8f0f0946018c25f853f048e003c07e40638012016c7358013009a0b6478784a3098608145af849b0166067c08e80f480270024002805b1cd6072c432815d1ffe009c092831d0d6208ec7878013097e081444a822280270014358831d0476016c735804d098614fc2a28013001e3e24033858320c1016e0268cd502d6464c7878db1071a046445590431f12219485a800f01ae023c70883dc809b001402d8063017236c40268f0f017612fc9928141023613dc07940bb800a016c03180b91b6201348638ee100f2357440780dd1c023c3c26184a51df2010c2df826904ea078c0038e951e06083c5d582cd04620e3c1eb81010499018e00280bb1e1e018c6d8886500b601e426181b1001a171c41e8d450b7e053c39540bb800a3c3c25f938b263217141114063a16a030c407405b80b60c8c027807904d209ec74a8d5d000e0964770405b800a03ec05d8fff009e203c03c820b0046380474a8db1003e00d477c806302163c3c29f8f11038e030402d8f0281830e3c21c826904f6001c7708d51041e0b340a440bb80120902057c033112e1bd204cc00516de0f64049408d869a0012004c009000901fe1db83bd173101d61de8b3080d31a843518ace80bb1714002402f84263a82004c02f02da0024261404587e245b43c4402f800a0d3c0178069008a48c4002804502da00bc2508069213a0aec0bf4045800a05b40178053112e1284252806900fe01742d6804500ea459c50391871f2a42041b48193039a212c005933b012d0176002808d00fe0172046c08d0132001405785c712d902be00281ed144d02661b1806912b200140b6802f094a01fc089800508be02dc0578fff19064c640fb816b193902361b180050b8a001404681ed005e16fc44b806900fe026408989e5150e2bfc56981e507b205447348fff1bfd02be00280b705ce02e204cc00502da1b1401784a1093201a403f836113ba117c6ae814505563a52046c06912b100be002816d005e09ec364806900fe0ae2017c00500fe171c2348005011a16fc0b686c900d201fc45583e307c2035c7ca802f02ba461c590408d800a05b436485bf00d20cec2e383e100fe2eea03ac00500fe11a2034c00502da1b242df806909f201fc2e387b5011a4e2c03c89d304f609d4134820b03c6203c1b1848525fa005c3e5901103ba05d41b48a4706ae11a400282bf00fe21d42df816d0d920dfc14f8007013201d405182d50176165405780891df902ee6ff8f031dbe06a478340af90ea0f9c2ca80891e21028e77f8f1307ce3c2204cc4531ab61814524850d1485023600285c700fe11a404c4021811a008204cc00500fe05b403486c90b7e1b142e387b50146060c27c88ab07c20cac5688099230e0d5491e409991563e240cf80990165028e7b88bf480d3001427c909d009600140b686c909f212941b190970f6a008c03f85870b7e1b1424c8e8b014601a405781450b5a0d541a24069800a05b436286c9045e0e24034881a814700140b684a5093243b427c81b7097a028c3328468816b067c102408d895e0fa404640598066413c97e84aa806700142e2803280a716fc0024033806613e41b78004806700cc00280590d0a1b2c24284f5006e11a405a40378b8e0012019c00509ea12748288a07213e014c019839b006e030413a80ba8183001401b8a0720a21274029909f00660e6c27a86cf058e02ee2e389ba806f127402984f9000a129c27a816d040a171413e8037069501660a384a924fe12b402e8058816b001413e85bf1975016600285bf00b20ec412a405d885a001202cc26b06760f82029c005232213d400f8059095a0134029805b8b7e0f8202cd19109ea015c02c839508d10166002919100ba015c88e805100b209e43654059800a1abc36388970b21014e02d805900a609ac21d911c806f00141e48a0702be1ac401b83330d9501ee00284f500fe12fc03d814704d6005c9c0826100e501ee27a916700f6001427a807f001a12fc9c08211026201cc888906919fe0c540884073800a00342a9933300e501ee00284f5097e1a14249407787b2140c113405583b60442005c01700ed0016002805500f6002a002c0050219002e005800501a502ce24d819f001e01da057cca91bba059c6c840a787d62e3c6d740a392d2015c0d0836901ea0f2443a839b012d026601083ed095d025e0078091895e0fac046cf071c8213347804089959e140c8d54081a4ca12a203ec1cf021101a6112827e80cf3be466a83e91e0500de13188fe8017002c2fc82e321da00da005c06900f6044c078800b00ce01ec1b18fcf009611ec27e80d1251602040d64067800a01ec06980ff00cd002e002807b01a6002c0788133016603bc7d187ab0fa201f42fb803680fb044c0d6845d06d220fc04b407380e6153203dc0050012045203ac44b1f6501ce5e1811080cf035400b875309f2035403380f722fe4b6a034c005022900de1a380b308f2044c01b809709fe01a40d680ef08ba0014069852d0ef6388409c87cf07e615ac7ab85ed0c0a01ea034c005006e170c0058347026604541b180970166044c2a580d080cf030407080f4806f0014044400f815e3c2a004c06906d2003c00482e30e7e07f403380c7006e05d406a80970ce203c2033c4f706ce003c39f920906ca019c17f800900fa291c7fe8357088a) (q (ReplayFast.packedGroup 6 0x1e003800101fa0bb4004801100de0064013802b017e032406580cd2716246493d900901c201da008c05109860004047808700dd00260008ecd00dd001e000894500dd000e04b80ec8003425c02e80530006001c01b8001159e2b4c56683bd002900060008003006e001c02980690226140400483d909721eec6344009801217bc6034009877a00c48a94007806e000c00380011576014c55b8abf041a2b0a003c04b00061b4c000802d00061b4c0008007006e0022003c00f00a6006c0f1807900061b4c01b826904f609d40038d51003e00e401f803d1cbe399c6998e4f004600441898e70807f01e46fe8d1d1be2377401180110626381a01ec1e300f2059401e8edd1aae36b47488011101e0c4c051403d8242008a01cc0511bfe3bd473484a502ca36ba00fc06507ce37fc7348d591dbe3a4c0df841d00860b341538d4308ae209200dc05100061b4c0298e8b12ca006c03188aa803700dc00186d300020022009c4c300a1000e000801b013e019c001801b0002027c26f40038096006c029815500260f64001800100a2130c00f809903d6044a00fc051015a05bc668800f11561294053401b8026000c02980011516012c57881eb15ae0f640a88dff1ba604741f140138096014c5818053159e027c0008051150605b401881511ba605bc007400381e2004c06c809f0002000a009c001002602e405b809f0182117c033401380a6054406281551bfe0f6406b400388d22664007400180a60034031800d0002011c02880b50026003401e812102e5000602880b500260004001801300a202d400685291bfe01e40388d59024200fc0b9805b1cd205940cb81bf12ba0edc0ac40038e560f648b480f08003014405a8013028200346b7815702420f8c0b98daf1b0a06fc00d807904ea09ec1348003006e36446d2800701c6426c10780011b6d006e02880b500260504006812102e63a2c023401380a202d40098053003e006c36a90bd248d006e01b805d003e014c028801b016a22ac22a853d00923a2c01c804e80930144029801b003e017401b88ab0a7a11540c580b5001a14a498d804f00d63814026832f066e143c02480a519a2321425a8acf00e60ef45da884308fe2ec2039c0f114ae2f8c5f08127165d013602880b5001a02840268c2880d7014405a8038809f00349758dfd1dea3bf425a81d9159e26a44f789ac803f014c006806300a21524455801b80a2014c03c938b09ee02d4006807305c615e42a48f77009e07ec00d801f202203540ab8887217e0d5408782bf053e03fc02e823b03f2178c035407380a202d40094051821200dc095812100a2003c0ab846c80cf11a4007405582ae0152028c05300ce225c22a803702563c14525805104ea09a445783130415019e084805302563bec1f38f0500c7055c1f1405b9dea008c66840318226117c57f402d8242018a014cebb0109007603380c7018600c4016801d00a60f940828033005200dc04185f901ee016c1e4933b00e6039c135408381660412014c10500a6031c0618031010600a4090800d010a3d0c02d40298062007401490c3005a03f404682508107041402980d30242020c05440d3818e030c079800d010a4b548d740a9803a00a401690d7006e041401980fb018e019c0618375021a005c0888d3501a611a40544105806e04140848120820b031c018805307ca01746c0826b001a11a207dc0c70062014c1f2810504d64b0c01980fb0cce04f207dc105018e00c402983e5018600a413c82f90256057c10f400582f60fac00240e992363d12059c0330279019e08180fb018e00c400e83dd04d601741e4403b801e09cc02e8037016609ac302803b00ce02c63a88033023e014c0ad82b3062a0c4c2288111028603d2033c00f19ea3b1c7a08e1f1d4a3cdc219827900a63bcc0b382cd01623a0a01dc26b001e0ebc006805304f2019c67a8ec71e823bcc70f8ea51e6e0b3421980e90076017c0d2813702a61d3a09bcacf049626a2033c00f04f200340468cf51d8e3d047798e1f1d4a3cdc21980e90076017c0d2898902a626b202fc03b1d8e083c16680b31e82387c79b8169072610cc741805f00ce3932049cf4501130a0c0444009801204da002c093000905ee5938004801b00340024179840e001204dc009013505de2e0800482eb00241944173801243aa0b8c0091d3d05be0048248815b00240568004812b0014004809482b7056c002416d801226c20b3c00906810216042800482c31c04002415f80120b720aec0091651055e0048bc682ab2dbc002414f801233020a4c009192905160049284828700247ed41399152001209acb59000904ce6be800482573dd4002412580124e32090c00911cd04760048b5e823700244eb4119801249ba08bc0092551045648e8004821b3e94002410b8012176a084d24d00090406363800481ff1b1400240fd8d620012079c6ad000903c60048a9081df002454740eb80120df2070c0090411037e004820481b300244c940d780122a62068c0091539033e0048a96818b002455040c180122c6a05dc6c9000902e60048b16816f002458e40b5897e0012059c0b700090206004918080cf002405a4063801243e202dc033002e0204098404d804a0ef4239401383be0012007c04b009a004c16c8f0f001e3e2443d8066801f001402d8e6b0026) (ReplayFast.packedGroup 5 0x30c063801d224e00a400681111a6900a60098131018e00cc2588057006a0374061800f003600dc0008469020e037c0c58f6f024200dc2348f4300260064008801b00a600a404283570b9634fc1228d6b1d8e40dc76d4007802600cc255848509620174018800702320f240be805701c20532003c04b0062004c0b1803309561a34007800d03ea02040d080190036001c1ab82be800f004c01984ab0d1a003c006816303ea020487684850d1204c401b805d000e180a018c01300a602bc0008031007301ec08540318026003c02c800101be0d2a016c053015e00040058002805713d405a8552804b0094007860f006e2a1a012c0250c1e009e01b80d0804b0d74302860f0c2a0c8c369814b0136009401b85fb013622cc14890cb013a1a2c817815d05b60102012c14502ee17dc17f82e321da053c08b80bd022628641df854a8047017401b8af680430ef4077400184fa000200fc1010001006e13c8000803309cc000401381760002005c00b0066498a005c49f0066124c005810302ea090c04a81f50cca43ec000808d01d5002e000801104f2002a008c2670001002e01b80010066401c24f8493225204f4139819f01ea420c08480110016003402a8138801703d408e80ab001607347a181148017014c005808901d100468948fd7200e04b4029803b002205c408e864307a2178469f8244802300340584005800a3a0a007c08d0001002e08e807c800f055c075835705d23ecc2fa4003800202ec135400180ba002c1e2800302f20002001c00b000e003404f8051010e0064015808b017e0334238805d03de0f2c099801b07ba000a005c011001e0144043802b01160334099938b00160f740104011800e0034000805d00dd003e003800d0025001e01b800700ba003c0298011003e046c0a2814f0292116c4f7401f80ba003c008800700a6285c55a8aad156201a4307814f258e155c3ec87db0f9a1ffc2cc91b107b203c2003c00700a6009c19780a1003e003c02e807f0046009460887e10f6200b476582d6805b2e745d386071745009e00f800f0002001c02e8161028220f41e2807f1b59007e00f800f00ba0044003800100ba05841e2814100a636b492b872b1a8a036c4f7401f801e001c02e8053065e028400f4023800205841e28efe803f0cbc000816106360f1477f8011877a37aa007c001000e01740298161157a2b0c5638abf156e155c1ec88ed0fca1f6c10992c6800f014c0034009877a0112003c03708d2003c0038577000203f4176800900de00440438019004e00ac045938b24f6024200dc001271601ba003c05d000e21740378000800f0004003894f00dd))) (q (ReplayFast.packedGroup 4 0xef496387e10f622b5c7958ab4801700dc001852900ba002c00b80228017000c294805d00162b0c00bc45f078a11a40028134801714a4004804b077a45b43e880ab2289002600180ef0096002c02e80cf002e044c02983bd01ae00248b680750fa205ac29a401780ba033c00b80030041005e00b805301ad005e00680c5002a009a005c00301de00dc068805d00a6033c1de845f01ae0054089800d0189001e5868aff15a600941ec8151027e4772002c02f00070004009805d006e014c0578005017e0334092800d08e2414400140058026014c05780370002001c0058005003e08442348002800b005c000801300a602bc00580e70006007c003805d06b204ec1e483a1005a0014030912921da04b40078059269a0064008801b006e00cc1a983550ede076c07a85f51e86180c21482970096378c6fc9337025e4d3c16781bd0252039402f901f198a173c14440178002004c02980af0016039c001800700ba44a4096800f00b2004401b8183015600ec08a80928017001c0098019002200dc02e800b028e005c87682bd100215cc09140178026000402980af0071002e0098053015e001c00b80370066002c0158bc308d9005e00680130066007c06180c71a6a044400b8147001600ac10880f921da03548fe40078002004c0198131000e) (q (ReplayFast.packedGroup 2 0x14c02e800f00161b4c009800900022a040118af3024e0094510806d01420f140028f2e8003014c007800b0da600340008007150d003600182128003000c00c80110036000402e80090016004c1e28ee919c63afc74e82ef059a083c46487471fe20054127400b80060174029800b0226003457d8ac71606) (ReplayFast.packedGroup 0 0x9600dc00180190036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35036 : (runProg 6 (evenMask 217) (s35036,get4 s35036 0) p35036).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h36 h44 h64 h76 h84 h90 h93 h95 h100 h102 h107 h116 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u31 := (R u95 Z1553 95)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35036 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3828,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z805 u76 76),(R Z5026 u107 107),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1895,Z5851,Z1895,Z1895⟩,⟨(R u126 Z2816 126),(R Z7252 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4231,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R (R Z5321 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u57 Z2102 57),Z6749,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2953 121),Z7471,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4550 u102 102),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1219 84),(R (R Z5410 u26 26) u90 90),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2407,Z6885,Z2407,Z2407⟩,⟨Z3357,(R Z7748 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u93 Z631 93),(R (R (R Z4795 u26 26) u76 76) u90 90),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u30 Z1620 30),(R (R Z5719 u102 102) u107 107),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7064 u44 44),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),(R (R Z5202 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1947 u54 54),Z6002,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2851,Z7284,Z2851,Z2851⟩⟩,⟨⟨Z294,(R (R Z4287 u26 26) u90 90),Z294,Z294⟩,⟨Z1082,(R (R Z5351 u26 26) u90 90),Z1082,Z1082⟩,⟨Z2173,Z6786,Z2173,Z2173⟩,⟨(R u57 Z3029 57),Z7547,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4611 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5463 u102 102),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2450 u107 107),Z6912,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3418,Z7800,Z3418,Z3418⟩⟩,⟨⟨Z680,(R Z4862 u76 76),Z680,Z680⟩,⟨(R u65 Z1695 65),(R Z5748 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2642 116),(R Z7108 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3973 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z909,(R Z5260 u102 102),Z909,Z909⟩,⟨(R u71 Z2010 71),(R Z6518 u44 44),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2873,(R Z7355 u28 28),Z2873,Z2873⟩⟩,⟨⟨(R u71 Z319 71),Z4318,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1124 u94 94),(R (R Z5378 u26 26) u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6822,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7609,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4671,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1381,Z5503,Z1381,Z1381⟩,⟨Z2489,(R Z6961 u28 28),Z2489,Z2489⟩,⟨Z3470,(R Z7833 u44 44),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z714 7),(R Z4891 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1746,Z5778,Z1746,Z1746⟩,⟨(R u116 Z2703 116),Z7153,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4034 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5290,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u36 Z2049 36),Z6726,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u116 Z2911 116),Z7436,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4431,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R (R Z5394 u26 26) u90 90),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2336,Z6858,Z2336,Z2336⟩,⟨(R u95 Z3257 95),(R Z7692 u28 28),(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4746 u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5616,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u57 Z2524 57),Z7009,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3524⟩,⟨⟨Z765,(R (R Z4947 u26 26) u90 90),Z765,Z765⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5804 u107 107),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2749,Z7210,Z2749,Z2749⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3833,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z809 u76 76),Z5041,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1911,Z5856,Z1911,Z1911⟩,⟨Z2827,Z7265,Z2827,Z2827⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4251,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1047 u29 29),(R (R Z5325 u26 26) u90 90),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u121 Z2126 121),Z6757,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2961 121),(R Z7502 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z387,Z4572,Z387,Z387⟩,⟨Z1223,(R (R Z5414 u26 26) u90 90),Z1223,Z1223⟩,⟨Z2425,Z6889,Z2425,Z2425⟩,⟨Z3376,(R Z7753 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z647,(R Z4810 u76 76),Z647,Z647⟩,⟨(R u95 Z1640 95),(R (R Z5724 u102 102) u107 107),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u116 Z2599 116),Z7075,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R (R Z5206 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1977,Z6030,Z1977,Z1977⟩,⟨Z2855,Z7300,Z2855,Z2855⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4297 u26 26) u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u30 Z1090 30),(R (R (R Z5366 u26 26) u90 90) u102 102),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2183,(R Z6796 u28 28),Z2183,Z2183⟩,⟨(R u57 Z3033 57),(R Z7568 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4623,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5470,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2454,Z6925,Z2454,Z2454⟩,⟨Z3427,Z7809,Z3427,Z3427⟩⟩,⟨⟨Z689,(R (R Z4870 u76 76) u107 107),Z689,Z689⟩,⟨(R u65 Z1703 65),(R Z5752 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2647 116),Z7123,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z3986 u26 26) u76 76) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z932,(R Z5267 u102 102),Z932,Z932⟩,⟨(R u71 Z2018 71),(R (R Z6554 u28 28) u44 44),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2877,Z7378,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z324 71),(R Z4334 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1129,(R (R (R Z5382 u26 26) u90 90) u107 107),Z1129,Z1129⟩,⟨(R (R Z2294 u76 76) u100 100),Z6832,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u116 Z3117 116),(R Z7633 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z496,Z4683,Z496,Z496⟩,⟨(R u84 Z1425 84),Z5508,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2498,Z6976,Z2498,Z2498⟩,⟨Z3489,Z7847,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z733 71),(R Z4901 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5783,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7164,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4058 u26 26) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5298,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6733,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u116 Z2923 116),(R Z7446 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4455,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R (R Z5398 u26 26) u90 90),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R Z2345 u125 125),Z6863,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3321,(R Z7708 u44 44),Z3321,Z3321⟩⟩,⟨⟨Z551,(R Z4774 u76 76),Z551,Z551⟩,⟨(R u95 (R u93 Z1583 93) 95),Z5630,(R u95 (R u93 Z1583 93) 95),(R u95 (R u93 Z1583 93) 95)⟩,⟨(R u121 Z2542 121),(R Z7018 u44 44),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3547⟩,⟨⟨Z776,(R (R Z4951 u26 26) u90 90),Z776,Z776⟩,⟨(R u36 Z1822 36),(R Z5813 u107 107),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2758,Z7220,Z2758,Z2758⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3840,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),Z5056,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1921 u102 102),Z5865,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2833,Z7269,Z2833,Z2833⟩⟩,⟨⟨Z268,(R (R Z4263 u26 26) u90 90),Z268,Z268⟩,⟨(R u93 Z1058 93),(R (R (R Z5343 u26 26) u90 90) u107 107),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6769 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7523 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4590 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1228,(R Z5432 u102 102),Z1228,Z1228⟩,⟨Z2430,Z6894,Z2430,Z2430⟩,⟨Z3384,(R Z7760 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z657,(R Z4836 u76 76),Z657,Z657⟩,⟨(R u1 Z1666 1),(R Z5734 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2629,(R Z7085 u28 28),Z2629,Z2629⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3884,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z5213 u107 107),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u7 Z1987 7),Z6138,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2862,Z7314,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4303 u26 26) u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1105,(R (R (R Z5370 u26 26) u90 90) u102 102),Z1105,Z1105⟩,⟨Z2188,(R Z6802 u44 44),Z2188,Z2188⟩,⟨(R u121 Z3048 121),(R Z7591 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z461 u26 26),Z4639,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u95 Z1368 95),(R Z5476 u107 107),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6934,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3437,Z7818,Z3437,Z3437⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4875 u76 76) u107 107),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u36 Z1714 36),(R Z5758 u107 107),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2658,(R Z7132 u28 28),Z2658,Z2658⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4010 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z941 u20 20),Z5273,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u71 Z2023 71),Z6634,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7404,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4350,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5386 u26 26) u90 90) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6841 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7645 u28 28),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z503,Z4702,Z503,Z503⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5601 u102 102),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2505 u128 128),(R Z6982 u28 28),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3500⟩,⟨⟨(R u71 Z742 71),(R (R Z4937 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1767 36),(R Z5790 u107 107),(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨Z2738,Z7191,Z2738,Z2738⟩,Z3759⟩⟩,⟨⟨⟨Z141,Z4114,Z141,Z141⟩,⟨(R u84 Z1010 84),Z5306,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z2081 u100 100),(R Z6738 u28 28),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z2941 57),(R Z7452 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4526 u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1198,(R (R Z5402 u26 26) u90 90),Z1198,Z1198⟩,⟨(R u126 Z2380 126),Z6868,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3335,Z7720,Z3335,Z3335⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R (R Z4786 u26 26) u76 76) u90 90),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u95 (R u93 Z1590 93) 95),Z5648,(R u95 (R u93 Z1590 93) 95),(R u95 (R u93 Z1590 93) 95)⟩,⟨(R u121 Z2550 121),Z7045,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3572⟩,⟨⟨Z783,Z4989,Z783,Z783⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),Z5820,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R Z2769 u125 125),(R Z7238 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z827 1),(R (R Z5198 u26 26) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1928,Z5958,Z1928,Z1928⟩,⟨Z2838,Z7278,Z2838,Z2838⟩⟩,⟨⟨Z284,(R (R Z4275 u26 26) u90 90),Z284,Z284⟩,⟨Z1077,(R (R Z5347 u26 26) u90 90),Z1077,Z1077⟩,⟨Z2164,(R Z6775 u44 44),Z2164,Z2164⟩,⟨(R u57 Z3019 57),Z7539,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4600 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5437,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2441,Z6898,Z2441,Z2441⟩,⟨Z3390,(R Z7767 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u30 Z664 30),(R (R Z4852 u76 76) u102 102),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1680,(R Z5742 u102 102),Z1680,Z1680⟩,⟨(R Z2634 u52 52),Z7099,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3931 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z897,Z5237,Z897,Z897⟩,⟨(R u7 Z1995 7),(R Z6386 u44 44),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2866,Z7338,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4308 u26 26) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1114,(R (R Z5374 u26 26) u90 90),Z1114,Z1114⟩,⟨(R Z2210 u44 44),Z6813,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3069 u107 107),(R Z7596 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z473,Z4659,Z473,Z473⟩,⟨(R u95 Z1374 95),Z5491,(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨Z2482,Z6941,Z2482,Z2482⟩,⟨Z3446,Z7824,Z3446,Z3446⟩⟩,⟨⟨(R Z704 u94 94),(R Z4884 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u36 Z1724 36),Z5766,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7145,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4023 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z952 84),(R Z5281 u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u36 Z2041 36),Z6719,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u116 Z2905 116),Z7416,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4362,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),(R (R Z5390 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2323,(R Z6845 u28 28),Z2323,Z2323⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z7668,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z519,(R (R (R Z4735 u26 26) u76 76) u90 90),Z519,Z519⟩,⟨(R u93 Z1490 93),(R Z5608 u107 107),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u57 Z2512 57),(R Z6994 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3506⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4943 u26 26) u90 90) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1773 36),(R Z5794 u107 107),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7197,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3775⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4215,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5317 u26 26) u90 90),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u57 Z2089 57),Z6743,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7465,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4542 u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1209 84),(R (R Z5406 u26 26) u90 90),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u126 Z2393 126),Z6877,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3351,(R Z7743 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z621,(R (R (R Z4791 u26 26) u76 76) u90 90),Z621,Z621⟩,⟨(R u95 (R u93 Z1595 93) 95),(R Z5713 u102 102),(R u95 (R u93 Z1595 93) 95),(R u95 (R u93 Z1595 93) 95)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7050,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3613⟩,⟨⟨Z798,(R Z5009 u102 102),Z798,Z798⟩,⟨Z1879,Z5836,Z1879,Z1879⟩,⟨(R u126 Z2803 126),(R Z7244 u44 44),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z806 u76 76),(R Z5027 u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1897,Z5852,Z1897,Z1897⟩,⟨(R Z2821 u102 102),(R (R Z7253 u28 28) u44 44),(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4238,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1030,(R (R Z5322 u26 26) u90 90),Z1030,Z1030⟩,⟨(R u121 Z2115 121),Z6753,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2955 121),(R Z7479 u44 44),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4551 u102 102),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1220 84),(R (R Z5411 u26 26) u90 90),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2413,Z6886,Z2413,Z2413⟩,⟨Z3372,(R Z7749 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z632,(R (R (R Z4796 u26 26) u76 76) u90 90),Z632,Z632⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R Z5721 u102 102) u107 107),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R u116 Z2589 116),Z7071,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R (R Z5203 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6010,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2852,(R Z7289 u44 44),Z2852,Z2852⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4291 u26 26) u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u30 Z1084 30),(R (R (R Z5363 u26 26) u90 90) u102 102),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2175,Z6788,Z2175,Z2175⟩,⟨(R u57 Z3030 57),(R Z7548 u44 44),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4614 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,Z5465,Z1341,Z1341⟩,⟨Z2451,(R Z6913 u44 44),Z2451,Z2451⟩,⟨Z3422,Z7802,Z3422,Z3422⟩⟩,⟨⟨Z683,(R Z4866 u76 76),Z683,Z683⟩,⟨(R u65 Z1698 65),(R Z5749 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2644 116),Z7111,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3974 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z915 u90 90),(R Z5261 u102 102),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2012 71),(R Z6538 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2874,(R Z7357 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z320 71),(R Z4326 u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1126 u94 94),(R (R Z5379 u26 26) u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z6823,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7613,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4672,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u95 Z1386 95),Z5504,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2491,Z6964,Z2491,Z2491⟩,⟨Z3471,Z7834,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z716 7),(R Z4897 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1758,Z5779,Z1758,Z1758⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z7154 u44 44),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4038 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5291,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z2054,(R Z6727 u44 44),Z2054,Z2054⟩,⟨Z2914,Z7437,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z337 7),(R Z4434 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),(R (R Z5395 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2339,(R Z6859 u44 44),Z2339,Z2339⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7693 u28 28) u44 44),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4747 u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u95 (R u93 Z1580 93) 95),(R Z5619 u107 107),(R u95 (R u93 Z1580 93) 95),(R u95 (R u93 Z1580 93) 95)⟩,⟨(R u121 Z2535 121),Z7011,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3528⟩,⟨⟨Z770,(R (R Z4948 u26 26) u90 90),Z770,Z770⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5806 u107 107),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2751,(R Z7211 u44 44),Z2751,Z2751⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3835,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z810 u76 76),Z5046,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1914,Z5857,Z1914,Z1914⟩,⟨Z2828,Z7266,Z2828,Z2828⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4255 u26 26) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1049 u29 29),(R (R Z5326 u26 26) u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u121 Z2128 121),Z6759,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2962 121),(R Z7508 u44 44),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4575,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1224,(R (R Z5415 u26 26) u90 90),Z1224,Z1224⟩,⟨Z2426,Z6890,Z2426,Z2426⟩,⟨Z3378,(R Z7754 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z652,(R Z4828 u76 76),Z652,Z652⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5725 u102 102),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u116 Z2602 116),Z7077,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),(R (R Z5207 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1981 7),Z6074,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2856,Z7301,Z2856,Z2856⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4298 u26 26) u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u30 Z1093 30),(R (R (R Z5367 u26 26) u90 90) u102 102),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2185,Z6798,Z2185,Z2185⟩,⟨(R u57 Z3034 57),(R Z7578 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z436,Z4626,Z436,Z436⟩,⟨(R (R Z1363 u28 28) u31 31),Z5471,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2463,Z6926,Z2463,Z2463⟩,⟨Z3428,Z7811,Z3428,Z3428⟩⟩,⟨⟨Z691,(R (R Z4872 u76 76) u107 107),Z691,Z691⟩,⟨(R u65 Z1704 65),(R Z5755 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2649 116),(R Z7124 u44 44),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3990 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z935,(R Z5268 u107 107),Z935,Z935⟩,⟨(R u71 Z2019 71),Z6602,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2878,Z7383,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z325 71),Z4338,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2295,Z6834,Z2295,Z2295⟩,⟨(R Z3120 u128 128),Z7636,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z497,Z4686,Z497,Z497⟩,⟨Z1427,(R Z5598 u102 102),Z1427,Z1427⟩,⟨(R Z2501 u128 128),Z6977,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3491⟩,⟨⟨(R u71 Z736 71),(R Z4903 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1762 u100 100),Z5785,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2719,Z7166,Z2719,Z2719⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4059 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1007 84),Z5300,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6734,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R Z2928 u128 128),(R Z7448 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4462,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1182,(R (R Z5399 u26 26) u90 90),Z1182,Z1182⟩,⟨(R Z2346 u125 125),Z6864,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3323,Z7709,Z3323,Z3323⟩⟩,⟨⟨Z557,(R Z4780 u76 76),Z557,Z557⟩,⟨(R u95 Z1586 95),Z5636,(R u95 Z1586 95),(R u95 Z1586 95)⟩,⟨(R u121 Z2544 121),(R Z7027 u44 44),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3550⟩,⟨⟨Z777,Z4963,Z777,Z777⟩,⟨(R u36 Z1825 36),(R Z5815 u107 107),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2761,Z7222,Z2761,Z2761⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z819 1),(R (R Z5193 u26 26) u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1922 u102 102),Z5868,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2834,Z7273,Z2834,Z2834⟩⟩,⟨⟨Z269,(R (R (R Z4271 u26 26) u90 90) u102 102),Z269,Z269⟩,⟨(R u93 Z1067 93),(R (R Z5344 u26 26) u90 90),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6771,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7524 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4594 u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1232,Z5433,Z1232,Z1232⟩,⟨Z2431,Z6895,Z2431,Z2431⟩,⟨Z3385,(R Z7762 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u30 Z658 30),(R Z4837 u76 76),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u1 Z1672 1),(R Z5735 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2630,Z7090,Z2630,Z2630⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z887 u20 20),Z5216,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1990 7),Z6142,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2863,(R Z7322 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4304 u26 26) u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1106,(R (R (R Z5371 u26 26) u90 90) u102 102),Z1106,Z1106⟩,⟨Z2204,(R Z6808 u28 28),Z2204,Z2204⟩,⟨(R u121 Z3055 121),(R Z7592 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z462,Z4647,Z462,Z462⟩,⟨Z1370,(R Z5478 u107 107),Z1370,Z1370⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6936 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3441,(R Z7819 u44 44),Z3441,Z3441⟩⟩,⟨⟨(R Z701 u94 94),(R Z4876 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u36 Z1715 36),(R Z5759 u107 107),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2665,(R (R Z7133 u28 28) u44 44),Z2665,Z2665⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4014 u76 76) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z942 u20 20),Z5275,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2024,(R Z6638 u44 44),Z2024,Z2024⟩,⟨(R (R Z2901 u52 52) u54 54),(R Z7407 u44 44),(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩⟩,⟨⟨(R u71 Z329 71),Z4355,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5387 u26 26) u90 90) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6842 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3211,Z7660,Z3211,Z3211⟩⟩,⟨⟨Z512,Z4711,Z512,Z512⟩,⟨(R u95 (R u93 Z1484 93) 95),(R Z5605 u102 102),(R u95 (R u93 Z1484 93) 95),(R u95 (R u93 Z1484 93) 95)⟩,⟨(R Z2506 u128 128),Z6985,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3501⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R Z4939 u26 26) u90 90),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u36 Z1768 36),(R Z5791 u107 107),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7192 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3760⟩⟩,⟨⟨⟨(R u36 Z156 36),(R (R Z4191 u26 26) u90 90),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5308,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6740,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u57 Z2945 57),Z7461,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4527 u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1203 u20 20),(R (R Z5403 u26 26) u90 90),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u126 Z2384 126),Z6869,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3337,(R Z7723 u44 44),Z3337,Z3337⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R (R (R Z4788 u26 26) u76 76) u90 90) u102 102),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u95 (R u93 Z1591 93) 95),(R Z5709 u102 102),(R u95 (R u93 Z1591 93) 95),(R u95 (R u93 Z1591 93) 95)⟩,⟨(R u121 Z2551 121),Z7046,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3574⟩,⟨⟨Z787,Z4990,Z787,Z787⟩,⟨Z1871,Z5821,Z1871,Z1871⟩,⟨(R Z2770 u125 125),Z7240,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R (R (R Z5199 u26 26) u90 90) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1931,Z5962,Z1931,Z1931⟩,⟨Z2847,(R Z7279 u44 44),Z2847,Z2847⟩⟩,⟨⟨Z285,(R (R (R Z4277 u26 26) u90 90) u107 107),Z285,Z285⟩,⟨(R u30 Z1078 30),(R (R Z5348 u26 26) u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2166,Z6782,Z2166,Z2166⟩,⟨(R u57 Z3020 57),Z7541,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4602 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),Z5440,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2443,Z6900,Z2443,Z2443⟩,⟨Z3412,Z7797,Z3412,Z3412⟩⟩,⟨⟨(R u30 Z666 30),(R (R Z4853 u76 76) u102 102),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u65 Z1689 65),(R Z5744 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2635 u52 52),Z7100,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3939 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z902 84),Z5246,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u7 Z1996 7),(R Z6410 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2868,Z7340,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4309 u26 26) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1118,(R (R Z5375 u26 26) u90 90),Z1118,Z1118⟩,⟨(R Z2212 u44 44),(R Z6814 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3071,Z7605,Z3071,Z3071⟩⟩,⟨⟨Z484,Z4662,Z484,Z484⟩,⟨Z1375,Z5493,Z1375,Z1375⟩,⟨Z2484,(R Z6942 u44 44),Z2484,Z2484⟩,⟨Z3447,Z7826,Z3447,Z3447⟩⟩,⟨⟨Z705,(R Z4886 u76 76),Z705,Z705⟩,⟨(R u36 Z1725 36),Z5769,(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R u116 Z2697 116),Z7147,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4026 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z969,(R Z5282 u107 107),Z969,Z969⟩,⟨(R u36 Z2042 36),(R Z6721 u28 28),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2907,(R Z7419 u44 44),Z2907,Z2907⟩⟩,⟨⟨(R u71 Z333 71),Z4365,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R (R Z5391 u26 26) u90 90),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2330,(R Z6847 u28 28),Z2330,Z2330⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),(R Z7678 u44 44),(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4740 u76 76) u102 102),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5609,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u57 Z2515 57),(R Z6995 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3517⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R Z4944 u26 26) u90 90),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1791,(R Z5797 u107 107),Z1791,Z1791⟩,⟨(R Z2745 u61 61),(R Z7198 u44 44),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3776⟩⟩,⟨⟨⟨Z194,(R Z4218 u107 107),Z194,Z194⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R (R Z5318 u26 26) u90 90) u107 107),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u57 Z2095 57),(R Z6744 u44 44),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2949 121),Z7467,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4543 u102 102),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1212,(R (R Z5407 u26 26) u90 90),Z1212,Z1212⟩,⟨Z2401,(R Z6878 u44 44),Z2401,Z2401⟩,⟨Z3352,(R (R Z7744 u28 28) u44 44),Z3352,Z3352⟩⟩,⟨⟨(R Z625 u29 29),(R (R (R Z4792 u26 26) u76 76) u90 90),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u95 Z1598 95),(R Z5714 u102 102),(R u95 Z1598 95),(R u95 Z1598 95)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7060,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3616⟩,⟨⟨Z799,(R Z5010 u102 102),Z799,Z799⟩,⟨Z1883,Z5837,Z1883,Z1883⟩,⟨(R u126 Z2807 126),Z7247,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z807 u76 76),Z5034,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1908,Z5853,Z1908,Z1908⟩,⟨Z2825,(R Z7254 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4239,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1044 u29 29),(R (R Z5323 u26 26) u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u121 Z2117 121),(R Z6754 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2956 121),(R Z7485 u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4552 u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1221 84),(R (R Z5412 u26 26) u90 90),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2420,Z6887,Z2420,Z2420⟩,⟨Z3373,(R (R Z7750 u28 28) u44 44),Z3373,Z3373⟩⟩,⟨⟨(R u93 Z635 93),(R (R (R Z4797 u26 26) u76 76) u90 90),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u95 Z1637 95),(R (R Z5722 u102 102) u107 107),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨Z2596,(R Z7072 u28 28),Z2596,Z2596⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),(R (R Z5204 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6014 u44 44),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2853,Z7295,Z2853,Z2853⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4292 u26 26) u90 90),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u30 Z1087 30),(R (R (R (R Z5364 u26 26) u90 90) u102 102) u107 107),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2177,(R Z6789 u44 44),Z2177,Z2177⟩,⟨(R u57 Z3031 57),(R Z7557 u44 44),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4618 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1355,Z5466,Z1355,Z1355⟩,⟨(R Z2452 u107 107),Z6920,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3424,(R Z7804 u44 44),Z3424,Z3424⟩⟩,⟨⟨Z685,(R (R Z4868 u76 76) u107 107),Z685,Z685⟩,⟨(R u65 Z1700 65),(R Z5750 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2645 116),(R Z7118 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3982 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z917,(R Z5265 u102 102),Z917,Z917⟩,⟨(R u71 Z2013 71),(R Z6542 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2875,(R (R Z7358 u28 28) u44 44),Z2875,Z2875⟩⟩,⟨⟨(R u71 Z321 71),(R Z4327 u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1127 u94 94),(R (R Z5380 u26 26) u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6824,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨(R u116 Z3105 116),(R Z7614 u44 44),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R Z491 u90 90),Z4676,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1387,Z5505,Z1387,Z1387⟩,⟨Z2493,(R Z6972 u28 28),Z2493,Z2493⟩,⟨Z3472,(R Z7843 u44 44),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z720 7),(R Z4899 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5780,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7155,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4042 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1004 84),Z5292,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2064,Z6731,Z2064,Z2064⟩,⟨(R u116 Z2916 116),(R Z7440 u44 44),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4439,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R Z5396 u26 26) u90 90),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R Z2342 u125 125),Z6860,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3317,Z7705,Z3317,Z3317⟩⟩,⟨⟨Z547,(R Z4750 u76 76),Z547,Z547⟩,⟨(R u95 (R u93 Z1581 93) 95),(R Z5621 u107 107),(R u95 (R u93 Z1581 93) 95),(R u95 (R u93 Z1581 93) 95)⟩,⟨(R u121 Z2538 121),(R Z7012 u44 44),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3545⟩,⟨⟨Z771,(R (R Z4949 u26 26) u90 90),Z771,Z771⟩,⟨(R Z1817 u107 107),(R Z5810 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2755,Z7215,Z2755,Z2755⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3837,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z811,Z5048,Z811,Z811⟩,⟨(R Z1919 u102 102),Z5859,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2829,Z7267,Z2829,Z2829⟩⟩,⟨⟨Z247,(R (R Z4261 u26 26) u90 90),Z247,Z247⟩,⟨(R u93 Z1054 93),(R (R (R Z5341 u26 26) u90 90) u102 102),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z2131 u107 107),(R Z6760 u44 44),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2963 121),(R Z7512 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4576,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1225 84),(R (R Z5416 u26 26) u90 90),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2427,(R Z6891 u28 28),Z2427,Z2427⟩,⟨Z3380,(R (R Z7755 u28 28) u44 44),Z3380,Z3380⟩⟩,⟨⟨Z653,(R Z4832 u76 76),Z653,Z653⟩,⟨Z1659,(R Z5726 u102 102),Z1659,Z1659⟩,⟨Z2611,(R Z7078 u44 44),Z2611,Z2611⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z859,(R Z5211 u102 102),Z859,Z859⟩,⟨(R u7 Z1984 7),(R Z6086 u44 44),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2859,Z7302,Z2859,Z2859⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4299 u26 26) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1099 u54 54),(R (R (R Z5368 u26 26) u90 90) u102 102),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2186,Z6799,Z2186,Z2186⟩,⟨(R u121 Z3045 121),(R Z7589 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z440,Z4627,Z440,Z440⟩,⟨(R (R Z1364 u28 28) u31 31),Z5472,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6927,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3430,(R Z7812 u44 44),Z3430,Z3430⟩⟩,⟨⟨Z693,(R (R Z4873 u76 76) u107 107),Z693,Z693⟩,⟨Z1706,(R Z5756 u107 107),Z1706,Z1706⟩,⟨Z2651,(R Z7129 u28 28),Z2651,Z2651⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3998 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z938 u20 20),Z5270,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2021 71),(R Z6614 u44 44),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2888,(R Z7388 u44 44),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z326 71),Z4342,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5384 u26 26) u90 90) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2310,(R Z6835 u44 44),Z2310,Z2310⟩,⟨(R u126 Z3204 126),(R Z7639 u44 44),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z499,Z4691,Z499,Z499⟩,⟨(R u84 Z1429 84),(R (R Z5599 u102 102) u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2503 u128 128),(R Z6978 u44 44),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3495⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R Z4921 u26 26) u90 90),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R Z1763 u102 102),Z5787,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2731,(R Z7167 u44 44),Z2731,Z2731⟩,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4060 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1008 84),Z5302,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6735,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u57 Z2939 57),(R (R Z7449 u28 28) u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4518 u102 102) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1186,(R (R Z5400 u26 26) u90 90),Z1186,Z1186⟩,⟨(R Z2347 u125 125),(R Z6865 u44 44),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3326,Z7713,Z3326,Z3326⟩⟩,⟨⟨(R Z568 u44 44),(R Z4781 u76 76),(R Z568 u44 44),(R Z568 u44 44)⟩,⟨(R u95 Z1588 95),Z5637,(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨(R u121 Z2547 121),Z7042,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3551⟩,⟨⟨Z779,Z4985,Z779,Z779⟩,⟨(R u36 Z1831 36),(R Z5816 u107 107),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2766 u125 125),(R Z7223 u44 44),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),(R (R Z5195 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1923,Z5870,Z1923,Z1923⟩,⟨Z2836,(R Z7274 u44 44),Z2836,Z2836⟩⟩,⟨⟨Z270,(R (R (R Z4272 u26 26) u90 90) u102 102),Z270,Z270⟩,⟨Z1072,(R (R Z5345 u26 26) u90 90),Z1072,Z1072⟩,⟨(R (R Z2161 u46 46) u58 58),Z6772,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7526 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4595 u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1235,(R Z5434 u107 107),Z1235,Z1235⟩,⟨Z2435,Z6896,Z2435,Z2435⟩,⟨Z3386,(R (R Z7763 u28 28) u44 44),Z3386,Z3386⟩⟩,⟨⟨(R u30 Z660 30),(R (R Z4849 u76 76) u102 102),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u1 Z1674 1),(R Z5737 u102 102),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2632,(R Z7091 u44 44),Z2632,Z2632⟩,Z3665⟩⟩,⟨⟨⟨Z35,(R Z3895 u76 76),Z35,Z35⟩,⟨(R u84 Z891 84),Z5218,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u7 Z1992 7),Z6202,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2864,Z7336,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4306 u26 26) u90 90),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1108,(R (R (R Z5372 u26 26) u90 90) u102 102),Z1108,Z1108⟩,⟨Z2207,Z6810,Z2207,Z2207⟩,⟨(R u121 Z3057 121),(R (R Z7593 u28 28) u44 44),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z464 u26 26),Z4650,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u95 Z1372 95),(R Z5479 u107 107),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6938,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3443,Z7820,Z3443,Z3443⟩⟩,⟨⟨(R Z702 u94 94),(R Z4879 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1718,(R Z5760 u107 107),Z1718,Z1718⟩,⟨(R u116 Z2693 116),(R Z7134 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4018 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z945 84),Z5276,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2030,(R Z6674 u44 44),Z2030,Z2030⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7413 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4358,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6843 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7662,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z514,Z4727,Z514,Z514⟩,⟨(R u95 (R u93 Z1485 93) 95),(R Z5606 u102 102),(R u95 (R u93 Z1485 93) 95),(R u95 (R u93 Z1485 93) 95)⟩,⟨Z2507,(R Z6988 u44 44),Z2507,Z2507⟩,Z3503⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4941 u26 26) u90 90) u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1770 36),(R Z5792 u107 107),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7194,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3762⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4192 u26 26) u90 90),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5314 u26 26) u90 90),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2083,Z6741,Z2083,Z2083⟩,⟨(R u57 Z2946 57),Z7463,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4531 u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1205 u20 20),(R (R Z5404 u26 26) u90 90),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u126 Z2386 126),(R Z6874 u44 44),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3339,(R Z7741 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z599,(R (R (R Z4789 u26 26) u76 76) u90 90),Z599,Z599⟩,⟨(R u95 (R u93 Z1592 93) 95),(R Z5710 u102 102),(R u95 (R u93 Z1592 93) 95),(R u95 (R u93 Z1592 93) 95)⟩,⟨Z2556,Z7048,Z2556,Z2556⟩,Z3575⟩,⟨⟨Z788,(R (R Z5003 u102 102) u107 107),Z788,Z788⟩,⟨Z1873,Z5831,Z1873,Z1873⟩,⟨(R Z2771 u125 125),Z7241,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R (R Z5200 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1937,Z5978,Z1937,Z1937⟩,⟨Z2848,Z7280,Z2848,Z2848⟩⟩,⟨⟨Z287,(R (R (R Z4279 u26 26) u90 90) u107 107),Z287,Z287⟩,⟨Z1079,(R (R Z5349 u26 26) u90 90),Z1079,Z1079⟩,⟨Z2167,(R Z6783 u28 28),Z2167,Z2167⟩,⟨(R u57 Z3021 57),(R Z7542 u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4607 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),Z5442,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2448 u107 107),(R Z6907 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3413,Z7798,Z3413,Z3413⟩⟩,⟨⟨(R u30 Z669 30),(R (R Z4854 u76 76) u102 102),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u65 Z1692 65),(R Z5746 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2637 u52 52),Z7102,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3947,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z903 84),(R Z5258 u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u7 Z1997 7),Z6422,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2869,Z7347,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4310 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1121,(R (R Z5376 u26 26) u90 90),Z1121,Z1121⟩,⟨(R Z2213 u44 44),(R Z6819 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7607,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4663,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u95 Z1378 95),Z5498,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2485,Z6951,Z2485,Z2485⟩,⟨Z3449,(R Z7827 u44 44),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z707 7),(R Z4888 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1726 36),Z5776,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7148 u44 44),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4028 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z998 84),Z5286,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2044,Z6723,Z2044,Z2044⟩,⟨Z2908,Z7427,Z2908,Z2908⟩⟩,⟨⟨Z334,(R Z4427 u102 102),Z334,Z334⟩,⟨(R u71 Z1165 71),(R (R Z5392 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2332,Z6856,Z2332,Z2332⟩,⟨(R u95 Z3255 95),(R Z7689 u28 28),(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4741 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5613,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u57 Z2516 57),(R Z6996 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3519⟩,⟨⟨Z758,(R (R Z4945 u26 26) u90 90),Z758,Z758⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5799 u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2746,(R Z7205 u28 28),Z2746,Z2746⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4223,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5319 u26 26) u90 90),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u57 Z2097 57),Z6745,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2951 121),Z7469,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4546 u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1213 84),(R (R Z5408 u26 26) u90 90),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2402,(R Z6880 u44 44),Z2402,Z2402⟩,⟨Z3353,(R Z7745 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u93 Z628 93),(R (R (R Z4793 u26 26) u76 76) u90 90),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u95 Z1604 95),(R Z5716 u102 102),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7061,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3627⟩,⟨⟨Z800,(R Z5011 u102 102),Z800,Z800⟩,⟨Z1893,Z5846,Z1893,Z1893⟩,⟨(R u126 Z2809 126),(R Z7249 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3831,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z808,Z5037,Z808,Z808⟩,⟨Z1909,Z5854,Z1909,Z1909⟩,⟨Z2826,(R Z7256 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4246,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1046,(R (R Z5324 u26 26) u90 90),Z1046,Z1046⟩,⟨(R u121 Z2119 121),Z6756,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2957 121),(R Z7491 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z386,(R Z4554 u107 107),Z386,Z386⟩,⟨Z1222,(R (R Z5413 u26 26) u90 90),Z1222,Z1222⟩,⟨Z2423,Z6888,Z2423,Z2423⟩,⟨Z3375,(R Z7751 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u93 Z644 93),(R (R (R Z4798 u26 26) u76 76) u90 90),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u95 Z1638 95),(R (R Z5723 u102 102) u107 107),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u116 Z2598 116),Z7074,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z853 65),(R (R Z5205 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6018,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2854,Z7299,Z2854,Z2854⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4295 u26 26) u90 90),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1088,(R (R (R Z5365 u26 26) u90 90) u102 102),Z1088,Z1088⟩,⟨Z2180,Z6790,Z2180,Z2180⟩,⟨(R u57 Z3032 57),Z7558,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4619 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1361,Z5468,Z1361,Z1361⟩,⟨(R Z2453 u107 107),Z6924,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3425,(R Z7808 u44 44),Z3425,Z3425⟩⟩,⟨⟨Z687,(R (R Z4869 u76 76) u107 107),Z687,Z687⟩,⟨(R u65 Z1701 65),(R Z5751 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2646 116),Z7120,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z3985 u26 26) u76 76) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z928,(R Z5266 u102 102),Z928,Z928⟩,⟨(R u71 Z2016 71),(R Z6550 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2876,(R Z7373 u44 44),Z2876,Z2876⟩⟩,⟨⟨(R u71 Z322 71),Z4331,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1128 u94 94),(R (R Z5381 u26 26) u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6831,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨(R u116 Z3106 116),(R Z7623 u44 44),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4679,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1391,Z5507,Z1391,Z1391⟩,⟨Z2495,Z6975,Z2495,Z2495⟩,⟨Z3488,(R Z7845 u44 44),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z723 7),(R Z4900 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5782,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7163 u44 44),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4046 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5295,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z2076,Z6732,Z2076,Z2076⟩,⟨(R u116 Z2917 116),(R Z7445 u28 28),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4442,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),(R (R Z5397 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2344 u125 125),Z6862,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3319,Z7707,Z3319,Z3319⟩⟩,⟨⟨Z548,(R (R (R Z4768 u26 26) u76 76) u90 90),Z548,Z548⟩,⟨(R u95 (R u93 Z1582 93) 95),Z5626,(R u95 (R u93 Z1582 93) 95),(R u95 (R u93 Z1582 93) 95)⟩,⟨(R u121 Z2541 121),Z7017,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3546⟩,⟨⟨Z774,(R (R Z4950 u26 26) u90 90),Z774,Z774⟩,⟨(R u36 Z1819 36),(R Z5812 u107 107),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2757,(R Z7217 u28 28),Z2757,Z2757⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3839,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),Z5052,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1920 u102 102),Z5861,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2830,(R Z7268 u44 44),Z2830,Z2830⟩⟩,⟨⟨Z267,(R (R Z4262 u26 26) u90 90),Z267,Z267⟩,⟨Z1056,(R (R Z5342 u26 26) u90 90),Z1056,Z1056⟩,⟨Z2136,Z6761,Z2136,Z2136⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7518 u44 44),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u1 Z395 1),Z4585,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u84 Z1226 84),(R (R Z5417 u26 26) u90 90),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2429,Z6893,Z2429,Z2429⟩,⟨Z3382,(R (R Z7759 u28 28) u44 44),Z3382,Z3382⟩⟩,⟨⟨Z654,(R Z4834 u76 76),Z654,Z654⟩,⟨(R u1 Z1663 1),(R Z5730 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,Z7079,Z2613,Z2613⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,Z5212,Z864,Z864⟩,⟨(R u7 Z1986 7),(R Z6130 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2860,(R Z7303 u44 44),Z2860,Z2860⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4300 u26 26) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1103,(R (R (R Z5369 u26 26) u90 90) u102 102),Z1103,Z1103⟩,⟨Z2187,Z6801,Z2187,Z2187⟩,⟨(R u121 Z3046 121),(R Z7590 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z453,Z4635,Z453,Z453⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5475 u107 107),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6928 u44 44),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3434,(R Z7814 u44 44),Z3434,Z3434⟩⟩,⟨⟨Z696,(R (R Z4874 u76 76) u107 107),Z696,Z696⟩,⟨Z1712,(R Z5757 u107 107),Z1712,Z1712⟩,⟨Z2656,(R Z7130 u28 28),Z2656,Z2656⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4006 u76 76) u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z940 u20 20),Z5272,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2022 71),Z6618,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7401 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4343,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2313,(R Z6840 u28 28),Z2313,Z2313⟩,⟨(R u126 Z3207 126),(R Z7644 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z500,Z4692,Z500,Z500⟩,⟨(R u84 Z1438 84),(R Z5600 u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2504 u128 128),Z6979,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3498⟩,⟨⟨(R u71 Z740 71),Z4936,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1764 u100 100) u102 102),Z5788,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨Z2735,(R Z7184 u44 44),Z2735,Z2735⟩,Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4078 u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5304,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R Z2080 u102 102),Z6737,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u57 Z2940 57),(R Z7450 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4523 u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1197,(R (R Z5401 u26 26) u90 90),Z1197,Z1197⟩,⟨(R u126 Z2377 126),Z6866,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3328,(R Z7714 u44 44),Z3328,Z3328⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4782 u76 76),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u95 Z1589 95),Z5643,(R u95 Z1589 95),(R u95 Z1589 95)⟩,⟨(R u121 Z2548 121),(R Z7043 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3560⟩,⟨⟨Z780,Z4986,Z780,Z780⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z5818,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R Z2767 u125 125),Z7230,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z825 1),(R (R (R Z5197 u26 26) u90 90) u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1925,Z5871,Z1925,Z1925⟩,⟨Z2837,Z7275,Z2837,Z2837⟩⟩,⟨⟨Z272,(R (R Z4274 u26 26) u90 90),Z272,Z272⟩,⟨Z1076,(R (R Z5346 u26 26) u90 90),Z1076,Z1076⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6774,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3018,(R (R Z7527 u28 28) u44 44),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z404 1),(R Z4599 u107 107),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1256 u26 26) u29 29),Z5436,(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨Z2437,(R Z6897 u44 44),Z2437,Z2437⟩,⟨Z3388,(R (R Z7765 u28 28) u44 44),Z3388,Z3388⟩⟩,⟨⟨Z663,(R (R (R Z4850 u76 76) u102 102) u107 107),Z663,Z663⟩,⟨(R u1 Z1675 1),(R Z5741 u102 102),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2633,(R Z7097 u28 28),Z2633,Z2633⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3899,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z894 84),Z5219,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u7 Z1993 7),Z6206,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2865,Z7337,Z2865,Z2865⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4307 u26 26) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1112,(R (R (R Z5373 u26 26) u90 90) u107 107),Z1112,Z1112⟩,⟨Z2209,Z6811,Z2209,Z2209⟩,⟨(R u121 Z3059 121),(R Z7594 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z465 u26 26),Z4654,(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R u95 Z1373 95),Z5485,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2481,Z6939,Z2481,Z2481⟩,⟨Z3445,(R Z7823 u44 44),Z3445,Z3445⟩⟩,⟨⟨(R Z703 u94 94),(R Z4882 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u36 Z1723 36),Z5763,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u116 Z2694 116),(R Z7136 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4022 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z947 84),(R Z5279 u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u36 Z2036 36),Z6713,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7415,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4359,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6844 u28 28) u44 44),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z7667,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z515,Z4728,Z515,Z515⟩,⟨(R u95 (R u93 Z1487 93) 95),(R Z5607 u102 102),(R u95 (R u93 Z1487 93) 95),(R u95 (R u93 Z1487 93) 95)⟩,⟨(R u57 Z2509 57),(R Z6993 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3505⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R Z4942 u26 26) u90 90),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u36 Z1771 36),(R Z5793 u107 107),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7195,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3763⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4211 u102 102),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1013 84),(R (R (R Z5316 u26 26) u90 90) u102 102),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u57 Z2086 57),Z6742,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2947 57),(R Z7464 u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4539 u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1207 u20 20),(R (R Z5405 u26 26) u90 90),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u126 Z2390 126),Z6875,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3341,(R Z7742 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z620 u29 29),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u95 (R u93 Z1594 93) 95),(R Z5712 u102 102),(R u95 (R u93 Z1594 93) 95),(R u95 (R u93 Z1594 93) 95)⟩,⟨Z2560,(R Z7049 u44 44),Z2560,Z2560⟩,Z3579⟩,⟨⟨Z794,(R Z5006 u102 102),Z794,Z794⟩,⟨Z1876,Z5833,Z1876,Z1876⟩,⟨(R u126 Z2800 126),Z7243,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R (R Z5201 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5990 u28 28),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2850,(R Z7283 u44 44),Z2850,Z2850⟩⟩,⟨⟨Z290,(R (R Z4283 u26 26) u90 90),Z290,Z290⟩,⟨(R u30 Z1081 30),(R (R Z5350 u26 26) u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2171,Z6785,Z2171,Z2171⟩,⟨(R u57 Z3022 57),Z7543,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4610 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5461 u102 102),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2449 u107 107),Z6910,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3415,(R Z7799 u44 44),Z3415,Z3415⟩⟩,⟨⟨Z679,(R (R Z4856 u76 76) u102 102),Z679,Z679⟩,⟨(R u65 Z1694 65),(R Z5747 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2640 116),(R Z7103 u44 44),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3951,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z906 84),(R (R Z5259 u102 102) u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u71 Z2007 71),(R Z6434 u44 44),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2872,(R Z7354 u28 28),Z2872,Z2872⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4311 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1123 u94 94),(R (R Z5377 u26 26) u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2280,Z6821,Z2280,Z2280⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7608 u44 44),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),Z4666,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u95 Z1379 95),Z5502,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2487,(R Z6955 u44 44),Z2487,Z2487⟩,⟨Z3469,(R Z7829 u44 44),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z710 7),(R Z4889 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1729,Z5777,Z1729,Z1729⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7149,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3735⟩⟩,⟨⟨⟨Z88,(R Z4030 u76 76),Z88,Z88⟩,⟨(R u84 Z999 84),Z5289,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u36 Z2047 36),Z6724,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u116 Z2910 116),(R Z7434 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4430,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),(R (R Z5393 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2334,Z6857,Z2334,Z2334⟩,⟨(R u95 Z3256 95),(R Z7690 u28 28),(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4745 u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5615,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u57 Z2518 57),(R (R Z6997 u28 28) u44 44),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3521⟩,⟨⟨Z759,(R (R Z4946 u26 26) u90 90),Z759,Z759⟩,⟨(R Z1814 u100 100),(R Z5800 u107 107),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2748,Z7207,Z2748,Z2748⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4227,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1017 84),(R (R Z5320 u26 26) u90 90),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u57 Z2099 57),Z6747,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2952 121),(R Z7470 u44 44),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4549 u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1217,(R (R Z5409 u26 26) u90 90),Z1217,Z1217⟩,⟨Z2404,Z6884,Z2404,Z2404⟩,⟨Z3355,(R Z7747 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z629,(R (R (R Z4794 u26 26) u76 76) u90 90),Z629,Z629⟩,⟨Z1606,(R (R Z5718 u102 102) u107 107),Z1606,Z1606⟩,⟨(R (R Z2585 u54 54) u58 58),Z7063,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3644⟩,⟨⟨Z804,Z5018,Z804,Z804⟩,⟨Z1894,Z5849,Z1894,Z1894⟩,⟨(R u126 Z2813 126),(R Z7250 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3827⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35036 ok35036)
