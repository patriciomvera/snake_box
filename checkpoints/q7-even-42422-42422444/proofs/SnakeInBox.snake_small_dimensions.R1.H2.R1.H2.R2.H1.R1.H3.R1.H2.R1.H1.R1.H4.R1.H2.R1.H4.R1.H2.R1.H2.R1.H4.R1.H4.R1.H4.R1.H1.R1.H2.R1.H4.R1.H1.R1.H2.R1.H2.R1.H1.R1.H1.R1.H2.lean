import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s33371 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539325) (lf 90117) (lf 90117)) (node (lf 12013838499) (lf 102266661453876) (lf 12013838499) (lf 12013838499)) (node (lf 59928820162635) (lf 8412670172889455689804) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315693613) (lf 7674521149379438624776) (lf 7315693613) (lf 7315693613))) (node (node (lf 81000833945388945089052676) (lf 1008922873824018516) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 131956428636256) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107586579) (lf 9150666042126304673878) (lf 6107586579) (lf 6107586579)) (lf 2007221)) (node (node (lf 46731190509573) (lf 1026904284635512856) (lf 46731190509573) (lf 46731190509573)) (node (lf 4228309031) (lf 9150593961442522431532) (lf 4228309031) (lf 4228309031)) (node (lf 136904298930391) (lf 1130507969470382092) (lf 136904298930391) (lf 136904298930391)) (lf 3326217)) (node (node (lf 85232590831888008332066826) (lf 8855211860285916020764) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14295802051) (lf 102260621656118) (lf 14295802051) (lf 14295802051)) (node (lf 6913040483) (lf 1103490771497566246) (lf 6913040483) (lf 6913040483)) (lf 3342667))) (node (node (node (lf 1597575) (lf 10469212171) (lf 1597575) (lf 1597575)) (node (lf 125905692565637) (lf 15033172022) (lf 125905692565637) (lf 125905692565637)) (node (lf 8117504253868195217548) (lf 8855446073854818779212) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 843855) (lf 7305577262904345001996) (lf 843855) (lf 843855))) (node (node (lf 647215) (lf 1080989262411497483) (lf 647215) (lf 647215)) (node (lf 516143) (lf 8264952087519248678956) (lf 516143) (lf 516143)) (node (lf 102762974726248130400518164) (lf 1080987063388291168) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2039929)) (node (node (lf 117110136283269) (lf 7896161310237346398232) (lf 117110136283269) (lf 117110136283269)) (node (lf 32439015923739) (lf 1026919677798301748) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765570287955625000986) (lf 1130514567077117972) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3293463)) (node (node (lf 10478164998020038557708) (lf 1026906483658768412) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1630279) (lf 1026937269984591926) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280612) (lf 1130514568553513002) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3359067))) (node (node (node (lf 11074084997) (lf 737291) (lf 11074084997) (lf 11074084997)) (node (lf 1035923583015338118) (lf 116561923440716) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027448523) (lf 1008922871206723668) (lf 14027448523) (lf 14027448523)) (node (lf 1153054011597390000) (lf 7969669061156398088212) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 5435957261) (lf 117657945423896) (lf 5435957261) (lf 5435957261)) (node (lf 11879686289) (lf 9150422824656682041388) (lf 11879686289) (lf 11879686289)) (node (lf 122610110881991) (lf 138002266234954) (lf 122610110881991) (lf 122610110881991)) (lf 2056413)) (node (node (lf 118207768879251) (lf 1080947480969560088) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564735) (lf 954862083089530932) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 1130522263792844822) (lf 15101304989) (lf 15101304989)) (lf 3309867)) (node (node (lf 6375858207) (lf 8265105201110486532124) (lf 6375858207) (lf 6375858207)) (node (lf 14564335815) (lf 131948912263222) (lf 14564335815) (lf 14564335815)) (node (lf 127008828350631) (lf 1130512370872401982) (lf 127008828350631) (lf 127008828350631)) (lf 3211625))) (node (node (node (lf 1122313) (lf 98965106638900) (lf 1122313) (lf 1122313)) (node (lf 33538393350187) (lf 136353669906516) (lf 33538393350187) (lf 33538393350187)) (node (lf 15101206735) (lf 9150666041026793046100) (lf 15101206735) (lf 15101206735)) (node (lf 2023603) (lf 8191291207615796346916) (lf 2023603) (lf 2023603))) (node (node (lf 10134659219) (lf 9150359763266782461976) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 8855392013067104190508) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 1103496267042521096) (lf 53332287348821) (lf 53332287348821)) (lf 2105585)) (node (node (lf 5972893717) (lf 112160655638556) (lf 5972893717) (lf 5972893717)) (node (lf 5570650179) (lf 1080962874132348980) (lf 5570650179) (lf 5570650179)) (node (lf 123160269275294) (lf 1130500274499485732) (lf 123160269275294) (lf 123160269275294)) (lf 3391803)) (node (node (lf 15100780697) (lf 1116978477548781596) (lf 15100780697) (lf 15100780697)) (node (lf 58829979623499) (lf 8486421110491804434490) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742819) (lf 1130525565817438282) (lf 7315742819) (lf 7315742819)) (lf 3424627)))) (node (node (node (node (lf 155659) (lf 3441023) (lf 155659) (lf 155659)) (node (lf 15235080355) (lf 12080332852) (lf 15235080355) (lf 15235080355)) (node (lf 100344827939109294114947140) (lf 9150539935839179931724) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175177901) (lf 8191102041038283653128) (lf 16175177901) (lf 16175177901))) (node (node (lf 112710479093893) (lf 1035945571099918422) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062944631225090188) (lf 131956697071716) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134467) (lf 125351439925338) (lf 14430134467) (lf 14430134467)) (lf 8121147479)) (node (node (lf 117108257235091) (lf 7527109335172172431384) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638307680279) (lf 1035922479409578028) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101272277) (lf 1130517865075179532) (lf 15101272277) (lf 15101272277)) (lf 3162383)) (node (node (lf 102814874558611) (lf 7527082315773431414812) (lf 102814874558611) (lf 102814874558611)) (node (lf 125908377182403) (lf 1116994970222805046) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181459491) (lf 1130517866820010022) (lf 7181459491) (lf 7181459491)) (lf 3211601))) (node (node (node (lf 873787397950718084) (lf 11543085067) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1026915284114751620) (lf 16107044918) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854109071898083468) (lf 9150611993433217990732) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584161873) (lf 8191020978444014092300) (lf 7584161873) (lf 7584161873))) (node (node (lf 1433745) (lf 702645108377616408) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 9150395803058917769260) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834406084) (lf 1080989262411546724) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1153058410315284696)) (node (node (lf 7822230218758660702340) (lf 954846691000483864) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015911211163) (lf 1116991671687888948) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321755) (lf 134700107366420) (lf 6510321755) (lf 6510321755)) (lf 3440925)) (node (node (lf 86322065875085) (lf 8855274910680699322396) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736550504854511622) (lf 1117009263874179126) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1099008066820260036) (lf 1130525563669954602) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3490139))) (node (node (node (lf 13221601413) (lf 15301640203) (lf 13221601413) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 125358016593996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 1080980466318393428) (lf 14966972619) (lf 14966972619)) (node (lf 811091) (lf 8191102048734865047574) (lf 811091) (lf 811091))) (node (node (lf 9731940489) (lf 126454038577176) (lf 9731940489) (lf 9731940489)) (node (lf 1080961229026328720) (lf 8265060173910305767468) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 118211661586583) (lf 1130485978969063432) (lf 118211661586583) (lf 118211661586583)) (lf 2007277)) (node (node (lf 963853893275631750) (lf 8855446045267516456984) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12819325103) (lf 8855392017465150701620) (lf 12819325103) (lf 12819325103)) (node (lf 1008927826794610844) (lf 1130494776270176282) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3211569)) (node (node (lf 1826975) (lf 85769021243420) (lf 1826975) (lf 1826975)) (node (lf 14027366537) (lf 123152416636982) (lf 14027366537) (lf 14027366537)) (node (lf 127008761233574) (lf 1130525565012131902) (lf 127008761233574) (lf 127008761233574)) (lf 3391851))) (node (node (node (lf 1188963496369373188) (lf 1035926879402246196) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 33538124898317) (lf 126458199326806) (lf 33538124898317) (lf 33538124898317)) (node (lf 14027432081) (lf 117654858448982) (lf 14027432081) (lf 14027432081)) (node (lf 1859795) (lf 8191264189316566958122) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 8264952076524132401176) (lf 10403111059) (lf 10403111059)) (node (lf 33538661834789) (lf 963864885371519020) (lf 33538661834789) (lf 33538661834789)) (node (lf 53332287348761) (lf 1130525561388253192) (lf 53332287348761) (lf 53332287348761)) (lf 3219847)) (node (node (lf 10268893321) (lf 123155772080156) (lf 10268893321) (lf 10268893321)) (node (lf 14161584323) (lf 8855446060660679245876) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018385) (lf 1130514568150859812) (lf 53332690018385) (lf 53332690018385)) (lf 3350935)) (node (node (lf 1253521) (lf 102266124582956) (lf 1253521) (lf 1253521)) (node (lf 99740291179273090748661770) (lf 963872580879171642) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7181459499) (lf 1130525566220091472) (lf 7181459499) (lf 7181459499)) (lf 3408249)))) (node (node (node (node (lf 548899) (lf 83571943850008) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 12080463924) (lf 1351717) (lf 1351717)) (node (lf 121510062301387) (lf 8486466156383682871372) (lf 121510062301387) (lf 121510062301387)) (node (lf 1080994217999302828) (lf 5534689831825006821388) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 918828891648401540) (lf 123154362794074) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3288719399) (lf 136354877866086) (lf 3288719399) (lf 3288719399)) (node (lf 46734814781461) (lf 131948912394330) (lf 46734814781461) (lf 46734814781461)) (lf 974903)) (node (node (lf 99516339658901) (lf 7822338305145354944536) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120623129) (lf 1116987273641803820) (lf 8120623129) (lf 8120623129)) (node (lf 136903762026649) (lf 1130485979774369812) (lf 136903762026649) (lf 136903762026649)) (lf 3293455)) (node (node (lf 102265051635858) (lf 8412526031313100505116) (lf 102265051635858) (lf 102265051635858)) (node (lf 15369674949) (lf 1008918473160097846) (lf 15369674949) (lf 15369674949)) (node (lf 15504007363) (lf 1130525563401519142) (lf 15504007363) (lf 15504007363)) (lf 3391829))) (node (node (node (lf 2483101701) (lf 1105974) (lf 2483101701) (lf 2483101701)) (node (lf 10846928735012479320070) (lf 117660227125306) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6376005711) (lf 1080976068272013388) (lf 6376005711) (lf 6376005711)) (node (lf 13577312604388730732592) (lf 7969732107153134878732) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1695879) (lf 8412417942723020161048) (lf 1695879) (lf 1695879)) (node (lf 62125695672337) (lf 963864884029079596) (lf 62125695672337) (lf 62125695672337)) (node (lf 9003002018649834291348) (lf 1117019159479009382) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 140754200461528)) (node (node (lf 30238650343447) (lf 8265105198911463276568) (lf 30238650343447) (lf 30238650343447)) (node (lf 1126002723126591642) (lf 7896125296833490157620) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510321749) (lf 1103473178237517846) (lf 6510321749) (lf 6510321749)) (lf 3162407)) (node (node (lf 121506572181645) (lf 8265060165114212745244) (lf 121506572181645) (lf 121506572181645)) (node (lf 14430101703) (lf 1035945568885194806) (lf 14430101703) (lf 14430101703)) (node (lf 1099008066820014244) (lf 1130512369932877872) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3440993))) (node (node (node (lf 73735) (lf 16107233392) (lf 73735) (lf 73735)) (node (lf 102815948431523) (lf 136353133035596) (lf 102815948431523) (lf 102815948431523)) (node (lf 62128917192781) (lf 8855446078252865290324) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023669) (lf 8191327228716233981974) (lf 2023669) (lf 2023669))) (node (node (lf 1187977) (lf 774702702415675416) (lf 1187977) (lf 1187977)) (node (lf 3557187603) (lf 8855355984270085161004) (lf 3557187603) (lf 3557187603)) (node (lf 135804116066455) (lf 1130494775062216712) (lf 135804116066455) (lf 135804116066455)) (lf 974943)) (node (node (lf 13745439023113) (lf 1035911484293300248) (lf 13745439023113) (lf 13745439023113)) (node (lf 2105535) (lf 8412679166894570913844) (lf 2105535) (lf 2105535)) (node (lf 6510338135) (lf 1130511268944838682) (lf 6510338135) (lf 6510338135)) (lf 3375413)) (node (node (lf 12819095703) (lf 1008892085552283676) (lf 12819095703) (lf 12819095703)) (node (lf 972891882010476680) (lf 125351439925302) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 62129454243941) (lf 134703328591940) (lf 62129454243941) (lf 62129454243941)) (lf 3285391))) (node (node (node (lf 106507) (lf 1116991671687872523) (lf 106507) (lf 106507)) (node (lf 90673421238057828838834188) (lf 15301640282) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16175079633) (lf 8855446079352376918102) (lf 16175079633) (lf 16175079633)) (lf 2007157)) (node (node (lf 14161240211) (lf 8855247886883911794712) (lf 14161240211) (lf 14161240211)) (node (lf 33538661720085) (lf 1026915279752085548) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526426865689) (lf 1130484879725854732) (lf 66526426865689) (lf 66526426865689)) (lf 3318163)) (node (node (lf 14563877001) (lf 131951865233436) (lf 14563877001) (lf 14563877001)) (node (lf 15235375299) (lf 9150611980239078457396) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401457315920) (lf 1130525563267301412) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3211591)) (node (node (lf 1335331) (lf 11543461932) (lf 1335331) (lf 1335331)) (node (lf 113263389532354) (lf 102261695660090) (lf 113263389532354) (lf 113263389532354)) (node (lf 7584194667) (lf 134705073422430) (lf 7584194667) (lf 7584194667)) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 1008889888475185176) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 13690830902) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912724033677) (lf 112157300310092) (lf 114912724033677) (lf 114912724033677)) (node (lf 925743) (lf 6272559594774731063308) (lf 925743) (lf 925743))) (node (node (lf 385041) (lf 1035951068658057312) (lf 385041) (lf 385041)) (node (lf 4228243499) (lf 810742494550982700) (lf 4228243499) (lf 4228243499)) (node (lf 51132995510293) (lf 9150612004428334268512) (lf 51132995510293) (lf 51132995510293)) (lf 16712130791)) (node (node (lf 117110136316053) (lf 8412634115505134338072) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638710399003) (lf 954862082686631988) (lf 34638710399003) (lf 34638710399003)) (node (lf 51133398212635) (lf 1103478675661520916) (lf 51133398212635) (lf 51133398212635)) (lf 3277077)) (node (node (lf 33537051025429) (lf 918820090991263772) (lf 33537051025429) (lf 33537051025429)) (node (lf 117111747289221) (lf 1117004865827602486) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731139264581) (lf 1130500274902138922) (lf 57731139264581) (lf 57731139264581)) (lf 3408215))) (node (node (node (lf 2483200005) (lf 14228185172) (lf 2483200005) (lf 2483200005)) (node (lf 95668720124038) (lf 126456320278586) (lf 95668720124038) (lf 95668720124038)) (node (lf 647243) (lf 8265105231896812109908) (lf 647243) (lf 647243)) (node (lf 140753663525040) (lf 7453250294686092181516) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 927837191354318982) (lf 10200989720) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1369155862660497424) (lf 94565113970732) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 48934106488855) (lf 137999716098084) (lf 48934106488855) (lf 48934106488855)) (lf 761917)) (node (node (lf 84023517438318590189256710) (lf 9150548914451132366872) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4094124061) (lf 918833287144243252) (lf 4094124061) (lf 4094124061)) (node (lf 6241820701) (lf 1130507970141470742) (lf 6241820701) (lf 6241820701)) (lf 3309863)) (node (node (lf 4228112411) (lf 8412670146501176623132) (lf 4228112411) (lf 4228112411)) (node (lf 8486466157489704943750) (lf 123151745499190) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273252903) (lf 1103500667773452336) (lf 57731273252903) (lf 57731273252903)) (lf 3391845))) (node (node (node (lf 1122439) (lf 954857688062918700) (lf 1122439) (lf 1122439)) (node (lf 102266125508770) (lf 125358553464916) (lf 102266125508770) (lf 102266125508770)) (node (lf 101553901350691461298487312) (lf 1035944469642133588) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007219) (lf 7305793448880598712356) (lf 2007219) (lf 2007219))) (node (node (lf 1712273) (lf 774702704831594520) (lf 1712273) (lf 1712273)) (node (lf 12148170915) (lf 8265096202707324796972) (lf 12148170915) (lf 12148170915)) (node (lf 9076770979996205891734) (lf 1130507969201946632) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17249018097)) (node (node (lf 48929945346057) (lf 94568469331996) (lf 48929945346057) (lf 48929945346057)) (node (lf 4765294659) (lf 1008905279020679220) (lf 4765294659) (lf 4765294659)) (node (lf 123710025162959) (lf 1130525562596212762) (lf 123710025162959) (lf 123710025162959)) (lf 3178809)) (node (node (lf 1302681) (lf 1035913683316555804) (lf 1302681) (lf 1302681)) (node (lf 118761216049288) (lf 1080990361923141686) (lf 118761216049288) (lf 118761216049288)) (node (lf 1621357445551800420) (lf 134703462809670) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3441009))) (node (node (node (lf 1155085) (lf 1035930177937129530) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 16643981402) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 9150611998930776129622) (lf 1728595) (lf 1728595)) (lf 958517)) (node (node (lf 46732801122323) (lf 954846689523843096) (lf 46732801122323) (lf 46732801122323)) (node (lf 134152566751380) (lf 1116987273641672748) (lf 134152566751380) (lf 134152566751380)) (node (lf 14564384981) (lf 1130494775330652172) (lf 14564384981) (lf 14564384981)) (lf 3211529)) (node (node (lf 50029725442067) (lf 6862963500321660567580) (lf 50029725442067) (lf 50029725442067)) (node (lf 55531042086981) (lf 1116991671688314932) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321425) (lf 1103478676869480486) (lf 15101321425) (lf 15101321425)) (lf 3342663)) (node (node (lf 3422904355) (lf 11543593004) (lf 3422904355) (lf 3422904355)) (node (lf 13826089154) (lf 8855473085556978401338) (lf 13826089154) (lf 13826089154)) (node (lf 7584194661) (lf 5534689829625983565832) (lf 7584194661) (lf 7584194661)) (lf 3416479))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 112162266251316) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921869) (lf 8486457149184428113996) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315497005) (lf 7969669054559328321544) (lf 7315497005) (lf 7315497005))) (node (node (lf 81000834017446539126980612) (lf 1035944471588290644) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 792728653582860428) (lf 136354475212896) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430150867) (lf 1026943867054456922) (lf 14430150867) (lf 14430150867)) (lf 2023543)) (node (node (lf 46732801187861) (lf 83569997692952) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228309015) (lf 1026915280154820652) (lf 4228309015) (lf 4228309015)) (node (lf 16711885015) (lf 1130512367516958732) (lf 16711885015) (lf 16711885015)) (lf 3178765)) (node (node (lf 85232590957989897477251082) (lf 9150359765465805717532) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15369543875) (lf 1008908577555300406) (lf 15369543875) (lf 15369543875)) (node (lf 7181475939) (lf 1130512369261789222) (lf 7181475939) (lf 7181475939)) (lf 3457357))) (node (node (node (lf 1335443) (lf 954848891969896476) (lf 1335443) (lf 1335443)) (node (lf 125906229436549) (lf 15301640246) (lf 125906229436549) (lf 125906229436549)) (node (lf 8707800064226900869260) (lf 9150593979034708475980) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13503521123394619293742) (lf 7453151215494289850380) (lf 13503521123394619293742) (lf 13503521123394619293742))) (node (node (lf 81605370723245044590002182) (lf 136347495776263) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 8412526040109193527340) (lf 11879702699) (lf 11879702699)) (node (lf 121510599237829) (lf 1117015860944126048) (lf 121510599237829) (lf 121510599237829)) (lf 8121147497)) (node (node (lf 6641530511650192507012) (lf 954846689926742040) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11584834534455804051498) (lf 1035926877187260468) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 12765570287955624935450) (lf 1103496267847827476) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3195163)) (node (node (lf 10537361557) (lf 85769020948508) (lf 10537361557) (lf 10537361557)) (node (lf 12027664488512300269574) (lf 1035944469373550646) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 107598678076771388835266596) (lf 1130517867088445482) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391835))) (node (node (node (lf 13221568645) (lf 15033491552) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 117661435084876) (lf 1400875) (lf 1400875)) (node (lf 14027448519) (lf 1026937269984641108) (lf 14027448519) (lf 14027448519)) (node (lf 974965) (lf 8191264177221939052564) (lf 974965) (lf 974965))) (node (node (lf 3288473609) (lf 10201284632) (lf 3288473609) (lf 3288473609)) (node (lf 16174686381) (lf 7822338316140471222316) (lf 16174686381) (lf 16174686381)) (node (lf 119311441649815) (lf 138003608412254) (lf 119311441649815) (lf 119311441649815)) (lf 2105589)) (node (node (lf 118208171548823) (lf 1116976278525394968) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228341815) (lf 8265096207105371308084) (lf 4228341815) (lf 4228341815)) (node (lf 14832804045) (lf 1130525562327777302) (lf 14832804045) (lf 14832804045)) (lf 3457325)) (node (node (lf 1302683) (lf 9150548916650155622428) (lf 1302683) (lf 1302683)) (node (lf 14027382921) (lf 136347495645238) (lf 14027382921) (lf 14027382921)) (node (lf 135805189808295) (lf 1130514569895690302) (lf 135805189808295) (lf 135805189808295)) (lf 3228009))) (node (node (node (lf 9739988966106397196292) (lf 954862086109429812) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055131661) (lf 14362034262) (lf 26941055131661) (lf 26941055131661)) (node (lf 16174948559) (lf 1008923970718351446) (lf 16174948559) (lf 16174948559)) (node (lf 2056419) (lf 8191210143922015158310) (lf 2056419) (lf 2056419))) (node (node (lf 10403094675) (lf 7822230218754297856024) (lf 10403094675) (lf 10403094675)) (node (lf 4094074931) (lf 9150539918246993887276) (lf 4094074931) (lf 4094074931)) (node (lf 66526426882133) (lf 1130517864806744072) (lf 66526426882133) (lf 66526426882133)) (lf 2105569)) (node (node (lf 5972893705) (lf 116558702215196) (lf 5972893705) (lf 5972893705)) (node (lf 6644392003) (lf 1116991671688183860) (lf 6644392003) (lf 6644392003)) (node (lf 1008928926440472734) (lf 1130507971080994852) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3522875)) (node (node (lf 1286289) (lf 9150666010240467468316) (lf 1286289) (lf 1286289)) (node (lf 58829979639883) (lf 918836585679126586) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742795) (lf 134703731245130) (lf 7315742795) (lf 7315742795)) (lf 3506547)))) (node (node (node (node (lf 286731) (lf 3506559) (lf 286731) (lf 286731)) (node (lf 12013887651) (lf 123157382692916) (lf 12013887651) (lf 12013887651)) (node (lf 100344827939109294114947084) (lf 963882476483821644) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676941) (lf 8191246156226359771144) (lf 15906676941) (lf 15906676941))) (node (node (lf 112711552966797) (lf 1035945568885194763) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062946280693858444) (lf 136354743648356) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430134419) (lf 1117018059967332442) (lf 14430134419) (lf 14430134419)) (lf 8121147447)) (node (node (lf 99516339626131) (lf 837753099614896152) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638307581975) (lf 8855473077860397006892) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930389) (lf 1130525561656688652) (lf 136904298930389) (lf 136904298930389)) (lf 3211535)) (node (node (lf 837756402579759250) (lf 7822230220953321111580) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 14295867589) (lf 954875276826345526) (lf 14295867589) (lf 14295867589)) (node (lf 15504023779) (lf 1103500667102363686) (lf 15504023779) (lf 15504023779)) (lf 3244369))) (node (node (node (lf 1089541) (lf 12080021511) (lf 1089541) (lf 1089541)) (node (lf 1026919682161262724) (lf 16643981366) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1695823) (lf 1035940071595622476) (lf 1695823) (lf 1695823)) (node (lf 7584161841) (lf 666609717644263436) (lf 7584161841) (lf 7584161841))) (node (node (lf 1695889) (lf 7526974227183351070744) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 837764092583657516) (lf 12819226795) (lf 12819226795)) (node (lf 9003002018649834406036) (lf 1117018059967381604) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 140754200477940)) (node (node (lf 7822230220957683957892) (lf 8855392002071987912728) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1126004372998078634) (lf 8855274923874838855732) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6241869909) (lf 137998642249748) (lf 6241869909) (lf 6241869909)) (lf 3490077)) (node (node (lf 121506572230805) (lf 9150422815860589019164) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217821735768159698950) (lf 117653784674358) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1099008066820260004) (lf 134701583761450) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3318163))) (node (node (node (lf 11074183301) (lf 15436144742) (lf 11074183301) (lf 11074183301)) (node (lf 90068884532267570048622602) (lf 126457528238156) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972615) (lf 8412724220483030745172) (lf 14966972615) (lf 14966972615)) (node (lf 811059) (lf 8191210135125922136086) (lf 811059) (lf 811059))) (node (node (lf 1187981) (lf 10201415704) (lf 1187981) (lf 1187981)) (node (lf 1466419) (lf 8412634126500250615852) (lf 1466419) (lf 1466419)) (node (lf 135804653068487) (lf 1130488177992351752) (lf 135804653068487) (lf 135804653068487)) (lf 2007261)) (node (node (lf 963857191877664902) (lf 9150593950447406153752) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12819325087) (lf 9150539922645040398388) (lf 12819325087) (lf 12819325087)) (node (lf 1826911) (lf 1130496975293464602) (lf 1826911) (lf 1826911)) (lf 3244337)) (node (node (lf 10671579287) (lf 1116978477548650524) (lf 10671579287) (lf 10671579287)) (node (lf 14564237449) (lf 1080987063388209206) (lf 14564237449) (lf 14564237449)) (node (lf 1108012517094375590) (lf 138001460822078) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3441003))) (node (node (node (lf 1188963496839159814) (lf 98965107064884) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 26941055082509) (lf 131955757547606) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353741) (lf 1080981565830021206) (lf 132506252353741) (lf 132506252353741)) (node (lf 1859763) (lf 8191291210914331230250) (lf 1859763) (lf 1859763))) (node (node (lf 12013723795) (lf 8412526029114077249560) (lf 12013723795) (lf 12013723795)) (node (lf 4094074917) (lf 8855401020266358947884) (lf 4094074917) (lf 4094074917)) (node (lf 66526426882073) (lf 134699302060040) (lf 66526426882073) (lf 66526426882073)) (lf 3252619)) (node (node (lf 14563877015) (lf 125354795368476) (lf 14563877015) (lf 14563877015)) (node (lf 15235326147) (lf 9150593965840568942644) (lf 15235326147) (lf 15235326147)) (node (lf 12986944728738600517712) (lf 1103496268921569316) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3547567)) (node (node (lf 1843353) (lf 112161729380396) (lf 1843353) (lf 1843353)) (node (lf 99740291233317385855918090) (lf 9150548933142830039098) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7181262891) (lf 134704133898320) (lf 7181262891) (lf 7181262891)) (lf 3424633)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837753102634795032) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 131953475846196) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724082829) (lf 963882477557563468) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584178279) (lf 5682263784414951669772) (lf 7584178279) (lf 7584178279))) (node (node (lf 918828892453732493) (lf 126452897726554) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4228259887) (lf 16107044970) (lf 4228259887) (lf 4228259887)) (node (lf 51133264076869) (lf 136347495776346) (lf 51133264076869) (lf 51133264076869)) (lf 7986798679)) (node (node (lf 117108525703317) (lf 7896125281440327368728) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120606745) (lf 9150666019036560490540) (lf 8120606745) (lf 8120606745)) (node (lf 16711950553) (lf 1130488178797658132) (lf 16711950553) (lf 16711950553)) (lf 3326223)) (node (node (lf 102265185853586) (lf 8855247889082935050268) (lf 102265185853586) (lf 102265185853586)) (node (lf 14295801989) (lf 1035940071326974006) (lf 14295801989) (lf 14295801989)) (node (lf 15504007331) (lf 134701315325990) (lf 15504007331) (lf 15504007331)) (lf 3424597))) (node (node (node (lf 4630585349) (lf 442379) (lf 4630585349) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 12482986042) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 663631) (lf 1117004865827848268) (lf 663631) (lf 663631)) (node (lf 132507057660081) (lf 8191093036038052151308) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1433759) (lf 9150287705672744402968) (lf 1433759) (lf 1433759)) (node (lf 1369121227842879504) (lf 94564040228908) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1761367) (lf 9150666050922397696102) (lf 1761367) (lf 1761367)) (lf 2056379)) (node (node (lf 47832447000599) (lf 8412679151501408124952) (lf 47832447000599) (lf 47832447000599)) (node (lf 9224227823600260169882) (lf 918833286070501428) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321741) (lf 1130494776001740822) (lf 6510321741) (lf 6510321741)) (lf 3211559)) (node (node (lf 990878240020267148) (lf 9150503880653881835548) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15503843527) (lf 117654858416182) (lf 15503843527) (lf 15503843527)) (node (lf 1892455) (lf 1130514568956166192) (lf 1892455) (lf 1892455)) (lf 3490145))) (node (node (node (lf 188423) (lf 16107044875) (lf 188423) (lf 188423)) (node (lf 837765199746654370) (lf 117661971955796) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 62127843418129) (lf 9150593983432754987092) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056437) (lf 972859989864153110) (lf 2056437) (lf 2056437))) (node (node (lf 11879456905) (lf 7527046284777389129752) (lf 11879456905) (lf 11879456905)) (node (lf 3959873587) (lf 9150503889449974857772) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061571270) (lf 1130496974085505032) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 974911)) (node (node (lf 1677910037) (lf 1080947480969691160) (lf 1677910037) (lf 1677910037)) (node (lf 2105521) (lf 963869283418030132) (lf 2105521) (lf 2105521)) (node (lf 6510338079) (lf 1130512368456482842) (lf 6510338079) (lf 6510338079)) (lf 3424565)) (node (node (lf 14966579351) (lf 8855446047466539712540) (lf 14966579351) (lf 14966579351)) (node (lf 114362498449544) (lf 1080989262411497526) (lf 114362498449544) (lf 114362498449544)) (node (lf 66527500755045) (lf 1130514570432561222) (lf 66527500755045) (lf 66527500755045)) (lf 3309935))) (node (node (node (lf 221195) (lf 126452897726518) (lf 221195) (lf 221195)) (node (lf 90673421238059478307602444) (lf 15435874394) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15101206673) (lf 9150593984532266614870) (lf 15101206673) (lf 15101206673)) (lf 991349)) (node (node (lf 7748434236364146507923) (lf 9150395792063801491480) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025196665124454420) (lf 1035922479141044268) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526963769369) (lf 1130485979237498892) (lf 66526963769369) (lf 66526963769369)) (lf 3350935)) (node (node (lf 972861642219094152) (lf 136349911810076) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8338874188302428700867) (lf 1035926877456089140) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401323098192) (lf 134701181108260) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3227975)) (node (node (lf 2617548835) (lf 123156845821996) (lf 2617548835) (lf 2617548835)) (node (lf 113263389532354) (lf 1080966172667232314) (lf 113263389532354) (lf 113263389532354)) (node (lf 7315742821) (lf 138003608305758) (lf 7315742821) (lf 7315742821)) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 83571944275992) (lf 1597573) (lf 1597573)) (node (lf 125906229436579) (lf 14227767350) (lf 125906229436579) (lf 125906229436579)) (node (lf 121510062301325) (lf 1080976068271882316) (lf 121510062301325) (lf 121510062301325)) (node (lf 876647) (lf 6493920523659648335884) (lf 876647) (lf 876647))) (node (node (lf 647185) (lf 123154362876000) (lf 647185) (lf 647185)) (node (lf 385067) (lf 6862999537914772619308) (lf 385067) (lf 385067)) (node (lf 102762974726248130400632900) (lf 1035951066711900256) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16712130775)) (node (node (lf 99516339626117) (lf 918817893981454360) (lf 99516339626117) (lf 99516339626117)) (node (lf 33539064422427) (lf 963869282075590708) (lf 33539064422427) (lf 33539064422427)) (node (lf 52232909840411) (lf 1130500273425743892) (lf 52232909840411) (lf 52232909840411)) (lf 3162391)) (node (node (lf 10478164998020038606868) (lf 954848888547098652) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 125907840311429) (lf 963886874261880886) (lf 125907840311429) (lf 125907840311429)) (node (lf 59930430971973) (lf 1130507971483648042) (lf 59930430971973) (lf 59930430971973)) (lf 3424599))) (node (node (node (lf 4630814725) (lf 14227767307) (lf 4630814725) (lf 4630814725)) (node (lf 1035923583015338118) (lf 12483117114) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989319) (lf 963886875604074580) (lf 6375989319) (lf 6375989319)) (node (lf 132506990543024) (lf 8191264172823892541452) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1187857) (lf 102264782405656) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 1080958476085542956) (lf 11879702701) (lf 11879702701)) (node (lf 52232641372183) (lf 137999850315814) (lf 52232641372183) (lf 52232641372183)) (lf 1711431637323710524)) (node (node (lf 84023517546404981246148614) (lf 1008889885857890328) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4094074925) (lf 8855355988668131672116) (lf 4094074925) (lf 4094074925)) (node (lf 6241755165) (lf 1130512368188047382) (lf 6241755165) (lf 6241755165)) (lf 3326247)) (node (node (lf 6375596059) (lf 8486457122796149047324) (lf 6375596059) (lf 6375596059)) (node (lf 14027382981) (lf 125351037190198) (lf 14027382981) (lf 14027382981)) (node (lf 6913024071) (lf 1130522265537675312) (lf 6913024071) (lf 6913024071)) (lf 3424613))) (node (node (node (lf 1237127) (lf 1008900883591462956) (lf 1237127) (lf 1237127)) (node (lf 102266259726498) (lf 126458065109076) (lf 102266259726498) (lf 102266259726498)) (node (lf 12396716473473078771728) (lf 9150621005030519259220) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2056439) (lf 7674728330355460833316) (lf 2056439) (lf 2056439))) (node (node (lf 14027202705) (lf 8412490000317058220056) (lf 14027202705) (lf 14027202705)) (node (lf 12148170899) (lf 8412670155297269645356) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061472918) (lf 1103489669972656136) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17249018081)) (node (node (lf 5972893719) (lf 98966515908636) (lf 5972893719) (lf 5972893719)) (node (lf 5033730115) (lf 1026919677798596660) (lf 5033730115) (lf 5033730115)) (node (lf 123160269340878) (lf 1130494776941264932) (lf 123160269340878) (lf 123160269340878)) (lf 3227961)) (node (node (lf 1843359) (lf 8855473069064303984668) (lf 1843359) (lf 1843359)) (node (lf 1663051) (lf 131948912394294) (lf 1663051) (lf 1663051)) (node (lf 1621361843598311524) (lf 138001997692998) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3482023))) (node (node (node (lf 42334217707533) (lf 1008918475777507404) (lf 42334217707533) (lf 42334217707533)) (node (lf 130303739125925) (lf 125359358771296) (lf 130303739125925) (lf 130303739125925)) (node (lf 5839167571) (lf 1035945569153761366) (lf 5839167571) (lf 5839167571)) (lf 2040053)) (node (node (lf 29139004497941) (lf 963853888912801816) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098977826827436180) (lf 8486511174787770613804) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136903762043093) (lf 1130496974353940492) (lf 136903762043093) (lf 136903762043093)) (lf 3227913)) (node (node (lf 50031738724379) (lf 7527046286976412385308) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042021381) (lf 9150666023434607001652) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101272273) (lf 1130500274633703462) (lf 15101272273) (lf 15101272273)) (lf 3195211)) (node (node (lf 6644129827) (lf 131952938975276) (lf 6644129827) (lf 6644129827)) (node (lf 1679437) (lf 1080966172667363386) (lf 1679437) (lf 1679437)) (node (lf 7584194637) (lf 7674512142180183867400) (lf 7584194637) (lf 7584194637)) (lf 3441021))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 116560312827956) (lf 11476983971) (lf 11476983971)) (node (lf 42336231399437) (lf 954875278302806092) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177957) (lf 8191029983444245594120) (lf 16175177957) (lf 16175177957))) (node (node (lf 95118293082253) (lf 1117009264881107028) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062946280693907620) (lf 126459138850916) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14295916739) (lf 123152416637018) (lf 14295916739) (lf 14295916739)) (lf 991351)) (node (node (lf 83417800140907063963435012) (lf 1080947480969265176) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3691307031) (lf 8855464070661142249516) (lf 3691307031) (lf 3691307031)) (node (lf 14564384921) (lf 1130514566540247052) (lf 14564384921) (lf 14564384921)) (lf 3195149)) (node (node (lf 85232590957989897410068490) (lf 810733698457960476) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111747289283) (lf 1035930175722176566) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181492323) (lf 1130514568285077542) (lf 7181492323) (lf 7181492323)) (lf 3490125))) (node (node (node (lf 1597587) (lf 963856091224653852) (lf 1597587) (lf 1597587)) (node (lf 810742502000967812) (lf 15435874358) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8707854109071898132620) (lf 1026932872340865100) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1974385) (lf 7674512144379207122956) (lf 1974385) (lf 1974385))) (node (node (lf 1187975) (lf 136348502524010) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 810742498040643628) (lf 11879702695) (lf 11879702695)) (node (lf 119311307415701) (lf 9150666047623862812768) (lf 119311307415701) (lf 119311307415701)) (lf 8121032793)) (node (node (lf 7822122132367603810436) (lf 8265096191712208519192) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11584834534455804051482) (lf 98963160481844) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 12765561280206010400794) (lf 1130517865612050452) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3277083)) (node (node (lf 10537361549) (lf 1080949679992520732) (lf 10537361549) (lf 10537361549)) (node (lf 12027736546106338197510) (lf 116555346772022) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 107598678076773038304034852) (lf 1103500667370799146) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3440987))) (node (node (node (lf 10000375941) (lf 15033171979) (lf 10000375941) (lf 10000375941)) (node (lf 58827831877675) (lf 13690945612) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966989007) (lf 1035944469373599828) (lf 14966989007) (lf 14966989007)) (node (lf 974947) (lf 8191093041535610290198) (lf 974947) (lf 974947))) (node (node (lf 5435957257) (lf 123155503644696) (lf 5435957257) (lf 5435957257)) (node (lf 132503030833297) (lf 7896125292435443646508) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609976631495) (lf 1130480481410842632) (lf 122609976631495) (lf 122609976631495)) (lf 2105581)) (node (node (lf 711652314142883974) (lf 8412724187497681911832) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4228341791) (lf 8486457135990288580660) (lf 4228341791) (lf 4228341791)) (node (lf 14832803997) (lf 134700241584150) (lf 14832803997) (lf 14832803997)) (lf 3522861)) (node (node (lf 1302679) (lf 1008892084881145884) (lf 1302679) (lf 1302679)) (node (lf 14564253833) (lf 1026943867054456886) (lf 14564253833) (lf 14564253833)) (node (lf 135255434215622) (lf 1130517868430622782) (lf 135255434215622) (lf 135255434215622)) (lf 3309929))) (node (node (node (lf 9739988966106397196292) (lf 963869285364187188) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 33538124898341) (lf 123159664394326) (lf 33538124898341) (lf 33538124898341)) (node (lf 15101206733) (lf 1026938369496268886) (lf 15101206733) (lf 15101206733)) (node (lf 2056403) (lf 8191246172719034187814) (lf 2056403) (lf 2056403))) (node (node (lf 12013707411) (lf 7896017195049270280216) (lf 12013707411) (lf 12013707411)) (node (lf 3557187621) (lf 963864884297777196) (lf 3557187621) (lf 3557187621)) (node (lf 48934106603545) (lf 1103500665089097736) (lf 48934106603545) (lf 48934106603545)) (lf 3187075)) (node (node (lf 10268893333) (lf 117658213859356) (lf 10268893333) (lf 10268893333)) (node (lf 13356277955) (lf 8412724202890844700724) (lf 13356277955) (lf 13356277955)) (node (lf 122609909481630) (lf 1103489671851704356) (lf 122609909481630) (lf 122609909481630)) (lf 3211583)) (node (node (lf 15100780689) (lf 98967589650476) (lf 15100780689) (lf 15100780689)) (node (lf 58829979607107) (lf 9150503897146556252218) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315742763) (lf 138002266128458) (lf 7315742763) (lf 7315742763)) (lf 3252619)))) (node (node (node (node (lf 286739) (lf 10201653272) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 125356405981236) (lf 15235113123) (lf 15235113123)) (node (lf 100344827939107644646129676) (lf 8265105227498765598796) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906676909) (lf 972852293282758664) (lf 15906676909) (lf 15906676909))) (node (node (lf 774704907479523460) (lf 117656804737110) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1433647) (lf 15435907174) (lf 1433647) (lf 1433647)) (node (lf 963886882651390098) (lf 126450951569498) (lf 963886882651390098) (lf 963886882651390098)) (lf 974951)) (node (node (lf 117108525670547) (lf 8412553050711841521688) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691421721) (lf 9150620983040286703660) (lf 3691421721) (lf 3691421721)) (node (lf 16711885013) (lf 134699570495500) (lf 16711885013) (lf 16711885013)) (lf 3244303)) (node (node (lf 86871888846994) (lf 810733700873879580) (lf 86871888846994) (lf 86871888846994)) (node (lf 15369609413) (lf 963882476215304246) (lf 15369609413) (lf 15369609413)) (node (lf 15369789635) (lf 1130522264866586662) (lf 15369789635) (lf 15369789635)) (lf 3342673))) (node (node (node (lf 872488965) (lf 12080701492) (lf 872488965) (lf 872488965)) (node (lf 8412526040113556504708) (lf 112162668904506) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436465227) (lf 8855473095452583051340) (lf 5436465227) (lf 5436465227)) (node (lf 7583965233) (lf 7969669056758351577100) (lf 7583965233) (lf 7583965233))) (node (node (lf 1302663) (lf 7822122132363240767512) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 918828887084285996) (lf 12819226791) (lf 12819226791)) (node (lf 9002984002601856041108) (lf 9150666049822886068324) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1153058410315284696)) (node (node (lf 7822230220957885309060) (lf 9150539907251877609496) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1126004372998078618) (lf 9150422829054728552500) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6241869901) (lf 1130488178931875862) (lf 6241869901) (lf 6241869901)) (lf 3522845)) (node (node (lf 10537312397) (lf 7822338307344378200092) (lf 10537312397) (lf 10537312397)) (node (lf 14430036163) (lf 1008923970718318646) (lf 14430036163) (lf 14430036163)) (node (lf 1099004218327990436) (lf 1130507971886301232) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3375457))) (node (node (node (lf 13221666949) (lf 15435874315) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 13691076684) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 999913480378728646) (lf 8486511196778003169364) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 679987) (lf 8191246163922941165590) (lf 679987) (lf 679987))) (node (node (lf 11879456909) (lf 131951596797976) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 8486421102795223040044) (lf 3691421747) (lf 3691421747)) (node (lf 122609976533143) (lf 1103472077786349576) (lf 122609976533143) (lf 122609976533143)) (lf 1941725)) (node (node (lf 963857191810515078) (lf 1026904285038542872) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105015844126878) (lf 963869282344288308) (lf 105015844126878) (lf 105015844126878)) (node (lf 53332690034775) (lf 1130500273828397082) (lf 53332690034775) (lf 53332690034775)) (lf 3309873)) (node (node (lf 12819095707) (lf 8412724189696705167388) (lf 12819095707) (lf 12819095707)) (node (lf 14564335753) (lf 1117015860944044086) (lf 14564335753) (lf 14564335753)) (node (lf 135255433986214) (lf 1130512371275055172) (lf 135255433986214) (lf 135255433986214)) (lf 3457387))) (node (node (node (lf 10268844169) (lf 1116991671687872519) (lf 10268844169) (lf 10268844169)) (node (lf 33538124849165) (lf 136353804124246) (lf 33538124849165) (lf 33538124849165)) (node (lf 123709085556881) (lf 1117010363385856086) (lf 123709085556881) (lf 123709085556881)) (node (lf 1728691) (lf 8191291226307494019142) (lf 1728691) (lf 1728691))) (node (node (lf 14161207443) (lf 8486313005409049673752) (lf 14161207443) (lf 14161207443)) (node (lf 4094074901) (lf 9150548925446248644652) (lf 4094074901) (lf 4094074901)) (node (lf 66526963769429) (lf 137997836943368) (lf 66526963769429) (lf 66526963769429)) (lf 3260675)) (node (node (lf 119307280507017) (lf 126454307012636) (lf 119307280507017) (lf 119307280507017)) (node (lf 13624729795) (lf 1026919678201331764) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401457348696) (lf 1103500666968145956) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195205)) (node (node (lf 1843345) (lf 116559775957036) (lf 1843345) (lf 1843345)) (node (lf 99740291233317385788735498) (lf 1008908577555562554) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13355929156955920744490) (lf 1130525566756962392) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3449251)))) (node (node (node (node (lf 1106053) (lf 963853892201398296) (lf 1106053) (lf 1106053)) (node (lf 10773348923200854310916) (lf 136351522422836) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 112713566560397) (lf 1008918473160212556) (lf 112713566560397) (lf 112713566560397)) (node (lf 925803) (lf 6051198665889813790732) (lf 925803) (lf 925803))) (node (node (lf 918828892453707908) (lf 9060565082) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 401455) (lf 16643981418) (lf 401455) (lf 401455)) (node (lf 51133264076821) (lf 1117024657037197402) (lf 51133264076821) (lf 51133264076821)) (lf 7986798647)) (node (node (lf 99516071190661) (lf 918817892907712536) (lf 99516071190661) (lf 99516071190661)) (node (lf 171531867439128) (lf 837768490630168628) (lf 171531867439128) (lf 171531867439128)) (node (lf 16711884953) (lf 1130494775867523092) (lf 16711884953) (lf 16711884953)) (lf 3178773)) (node (node (lf 1286173) (lf 9150395794262824747036) (lf 1286173) (lf 1286173)) (node (lf 15369543813) (lf 112157300195382) (lf 15369543813) (lf 15369543813)) (node (lf 1876069) (lf 137999850209318) (lf 1876069) (lf 1876069)) (lf 3490133))) (node (node (node (lf 2483134469) (lf 12483354682) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912193109417990) (lf 123157785346106) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5302214727) (lf 9150666036628746534988) (lf 5302214727) (lf 5302214727)) (node (lf 141303419117745) (lf 738667311682322444) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1695903) (lf 94568200896536) (lf 1695903) (lf 1695903)) (node (lf 11216124826914795126800) (lf 1008900880973873196) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232775721031) (lf 1117024657037197418) (lf 52232775721031) (lf 52232775721031)) (lf 958525)) (node (node (lf 47832446984211) (lf 963853890255241240) (lf 47832446984211) (lf 47832446984211)) (node (lf 4094124085) (lf 8265060178308352278580) (lf 4094124085) (lf 4094124085)) (node (lf 6510321693) (lf 1130496975025029142) (lf 6510321693) (lf 6510321693)) (lf 3227943)) (node (node (lf 1302559) (lf 954848888949997596) (lf 1302559) (lf 1302559)) (node (lf 15503909063) (lf 1080981565829988406) (lf 15503909063) (lf 15503909063)) (node (lf 7047274567) (lf 1103496269726875696) (lf 7047274567) (lf 7047274567)) (lf 3514795))) (node (node (node (lf 319495) (lf 16644104312) (lf 319495) (lf 319495)) (node (lf 95669055742114) (lf 14227816532) (lf 95669055742114) (lf 95669055742114)) (node (lf 12396644407632502292496) (lf 1026937270387376212) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007267) (lf 999881587628425238) (lf 2007267) (lf 2007267))) (node (node (lf 14026940553) (lf 7822194189957278826520) (lf 14026940553) (lf 14026940553)) (node (lf 3691405347) (lf 7896161321232462676012) (lf 3691405347) (lf 3691405347)) (node (lf 8191327264458147414166) (lf 1103478674856214536) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 778303)) (node (node (lf 48929945346069) (lf 1116976278525526040) (lf 48929945346069) (lf 48929945346069)) (node (lf 17181425840) (lf 8855401024664405458996) (lf 17181425840) (lf 17181425840)) (node (lf 6376087639) (lf 1130514567479771162) (lf 6376087639) (lf 6376087639)) (lf 3473717)) (node (node (lf 14966841503) (lf 9150593952646429409308) (lf 14966841503) (lf 14966841503)) (node (lf 118760544960648) (lf 1117018059967332406) (lf 118760544960648) (lf 118760544960648)) (node (lf 66528037642343) (lf 1130517868967493702) (lf 66528037642343) (lf 66528037642343)) (lf 3342703))) (node (node (node (lf 352267) (lf 136348502523958) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 868442) (lf 97318390292645) (lf 97318390292645)) (node (lf 16174948497) (lf 1026938369899003990) (lf 16174948497) (lf 16174948497)) (lf 958565)) (node (node (lf 1220629) (lf 837753097467379736) (lf 1220629) (lf 1220629)) (node (lf 99517816152213) (lf 94565114265644) (lf 99517816152213) (lf 99517816152213)) (node (lf 12691792317210438565912) (lf 1130488178260787212) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3514795)) (node (node (lf 1269787) (lf 6641602571436743295004) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 9150620987438333214772) (lf 1613893) (lf 1613893)) (node (lf 123710025179345) (lf 1103475378334548006) (lf 123710025179345) (lf 123710025179345)) (lf 3260743)) (node (node (lf 2885984291) (lf 125355869110316) (lf 2885984291) (lf 2885984291)) (node (lf 13826097355) (lf 9150611983537613340730) (lf 13826097355) (lf 13826097355)) (node (lf 7315742797) (lf 5460866824533992112136) (lf 7315742797) (lf 7315742797)) (lf 3375485)))) (node (node (node (node (lf 1204359) (lf 1116976279532273688) (lf 1204359) (lf 1204359)) (node (lf 99517413499013) (lf 14362001462) (lf 99517413499013) (lf 99517413499013)) (node (lf 121509793800333) (lf 1117004865827717196) (lf 121509793800333) (lf 121509793800333)) (node (lf 876623) (lf 7010429357724455305228) (lf 876623) (lf 876623))) (node (node (lf 385055) (lf 1117015861950873696) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 7527082324569524437036) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726248130400632852) (lf 8855473106447699329120) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577781975)) (node (node (lf 117108525670533) (lf 8855355973274968883224) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638576115739) (lf 98962086740020) (lf 34638576115739) (lf 34638576115739)) (node (lf 50033349713947) (lf 1130507970007253012) (lf 50033349713947) (lf 50033349713947)) (lf 3227927)) (node (node (lf 10478164998020038606860) (lf 85767947206684) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 125908377182341) (lf 116554273030198) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731139018789) (lf 1130511270018580522) (lf 57731139018789) (lf 57731139018789)) (lf 3490135))) (node (node (node (lf 9463472261) (lf 14362402902) (lf 9463472261) (lf 9463472261)) (node (lf 126455045701766) (lf 131953878499386) (lf 126455045701766) (lf 126455045701766)) (node (lf 647239) (lf 8855401042256591503444) (lf 647239) (lf 647239)) (node (lf 1153054011597390000) (lf 972854492306014220) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1140957193) (lf 112160387203096) (lf 1140957193) (lf 1140957193)) (node (lf 132503030849709) (lf 1116987273641377836) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511432038939215151174) (lf 138000118751274) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2105595)) (node (node (lf 84023517546408279848181766) (lf 1026904284635807768) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4094074909) (lf 9150503893848021368884) (lf 4094074909) (lf 4094074909)) (node (lf 15101305045) (lf 1130514567211335702) (lf 15101305045) (lf 15101305045)) (lf 3195179)) (node (node (lf 4228112407) (lf 8855392004271011168284) (lf 4228112407) (lf 4228112407)) (node (lf 14564253893) (lf 126450683035702) (lf 14564253893) (lf 14564253893)) (node (lf 7986798663) (lf 1130525564072607792) (lf 7986798663) (lf 7986798663)) (lf 3457381))) (node (node (node (lf 1368199) (lf 94567060553772) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 14227947604) (lf 1417261) (lf 1417261)) (node (lf 14027448525) (lf 1080980466318524500) (lf 14027448525) (lf 14027448525)) (node (lf 2023651) (lf 8191237164420267802660) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 774702705905336344) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 8486457131592242069548) (lf 12550824099) (lf 12550824099)) (node (lf 9076798001593970114710) (lf 1130512367248523272) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105593)) (node (node (lf 1677893641) (lf 10469425180) (lf 1677893641) (lf 1677893641)) (node (lf 5033746499) (lf 1035926877187555380) (lf 5033746499) (lf 5033746499)) (node (lf 1008928926440472734) (lf 1130496975964553252) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3277113)) (node (node (lf 10537345169) (lf 9150620974244193681436) (lf 10537345169) (lf 10537345169)) (node (lf 50032947060803) (lf 136347495776310) (lf 50032947060803) (lf 50032947060803)) (node (lf 1621361844068098150) (lf 1130517869235929162) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3359091))) (node (node (node (lf 42334217805837) (lf 1117004866834595916) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 126458870415456) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 1080981565830152278) (lf 6107603027) (lf 6107603027)) (lf 2007269)) (node (node (lf 46731190542357) (lf 83568923951128) (lf 46731190542357) (lf 46731190542357)) (node (lf 134152566636692) (lf 1008900881645305900) (lf 134152566636692) (lf 134152566636692)) (node (lf 119311441764505) (lf 1103478675124649996) (lf 119311441764505) (lf 119311441764505)) (lf 3260681)) (node (node (lf 50031738740763) (lf 8412490002516081475612) (lf 50031738740763) (lf 50031738740763)) (node (lf 11953868503918561476612) (lf 954865381221548086) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9445746397716005191888) (lf 1130507971215212582) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3244363)) (node (node (lf 11208532131) (lf 136350985551916) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921925) (lf 954875277229064268) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584194605) (lf 7969660047360073564168) (lf 7584194605) (lf 7584194605)) (lf 3473789))))) (node (node (node (node (node (lf 548869) (lf 3408255) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 117659824472116) (lf 12013854883) (lf 12013854883)) (node (lf 44535388872717) (lf 8855392030659290234956) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177933) (lf 675614717875765256) (lf 16175177933) (lf 16175177933))) (node (node (lf 112711552868493) (lf 1008923973335646294) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693907596) (lf 15301689444) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916691) (lf 1117015860944044122) (lf 14295916691) (lf 14295916691)) (lf 8121147495)) (node (node (lf 99516071190675) (lf 1116976278525100056) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638307680295) (lf 9150611975841031946284) (lf 34638307680295) (lf 34638307680295)) (node (lf 136903762043033) (lf 1103496267310956556) (lf 136903762043033) (lf 136903762043033)) (lf 3244301)) (node (node (lf 102815008792731) (lf 6862999529118679597084) (lf 102815008792731) (lf 102815008792731)) (node (lf 125907840311491) (lf 102261695397942) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181459523) (lf 1103496269055787046) (lf 7181459523) (lf 7181459523)) (lf 3178833))) (node (node (node (lf 1597603) (lf 11543830572) (lf 1597603) (lf 1597603)) (node (lf 1026919682631049378) (lf 868406) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8707854107422429315212) (lf 8855464088253328293964) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194665) (lf 7969660049559096819724) (lf 7584194665) (lf 7584194665))) (node (node (lf 1302673) (lf 85772107743256) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 8855247897879028072492) (lf 12819243183) (lf 12819243183)) (node (lf 121510330671253) (lf 9150621013826612281444) (lf 121510330671253) (lf 121510330671253)) (lf 13872496543863466164312)) (node (node (lf 7822230220957885309074) (lf 8412670144302153367576) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105015911276715) (lf 1080962874132054068) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810525) (lf 1130525562193559572) (lf 1810525) (lf 1810525)) (lf 3293467)) (node (node (lf 14832345243) (lf 1116978477548355612) (lf 14832345243) (lf 14832345243)) (node (lf 12027736550504384708614) (lf 1080980466318344246) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 130307497435301) (lf 1130522265135022122) (lf 130307497435301) (lf 130307497435301)) (lf 3473755))) (node (node (node (lf 11074117765) (lf 15301927012) (lf 11074117765) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 123158993305676) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198023) (lf 116555346821204) (lf 13893198023) (lf 13893198023)) (node (lf 974931) (lf 7969741119849947774998) (lf 974931) (lf 974931))) (node (node (lf 5436219409) (lf 125354526933016) (lf 5436219409) (lf 5436219409)) (node (lf 16174686353) (lf 918828888023990316) (lf 16174686353) (lf 16174686353)) (node (lf 122609976631447) (lf 1130484879457419272) (lf 122609976631447) (lf 122609976631447)) (lf 2105565)) (node (node (lf 7895918115861830975622) (lf 1008889886529028120) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11732412989545260630046) (lf 954862084163272756) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14832738461) (lf 1130493676758532122) (lf 14832738461) (lf 14832738461)) (lf 3178801)) (node (node (lf 1564831) (lf 1026906483659063324) (lf 1564831) (lf 1564831)) (node (lf 14564335813) (lf 1035951066443415606) (lf 14564335813) (lf 14564335813)) (node (lf 135255434215590) (lf 1130522266477199422) (lf 135255434215590) (lf 135255434215590)) (lf 3342697))) (node (node (node (lf 1188959098322862084) (lf 1008905281637974068) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 24741897609229) (lf 125358687682646) (lf 24741897609229) (lf 24741897609229)) (node (lf 16174948557) (lf 1035945568885227606) (lf 16174948557) (lf 16174948557)) (node (lf 2056371) (lf 999890383721447462) (lf 2056371) (lf 2056371))) (node (node (lf 14161191059) (lf 810731501850624024) (lf 14161191059) (lf 14161191059)) (node (lf 3557187605) (lf 8265105209906579554348) (lf 3557187605) (lf 3557187605)) (node (lf 66526963769431) (lf 1130522262853320712) (lf 66526963769431) (lf 66526963769431)) (lf 3195139)) (node (node (lf 84122774184073) (lf 10469720092) (lf 84122774184073) (lf 84122774184073)) (node (lf 13624713411) (lf 1008905279691817012) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 1130512369127571492) (lf 1843297) (lf 1843297)) (lf 3309887)) (node (node (lf 1843357) (lf 11543167020) (lf 1843357) (lf 1843357)) (node (lf 99739700883462732043010058) (lf 9150539925943575281722) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7181459531) (lf 1130522267685158992) (lf 7181459531) (lf 7181459531)) (lf 3375481)))) (node (node (node (node (lf 548883) (lf 810731504870522904) (lf 548883) (lf 548883)) (node (lf 8338730055520019054755) (lf 126455917625396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082885) (lf 8412679180088710447180) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906480301) (lf 999873891047030792) (lf 15906480301) (lf 15906480301))) (node (node (lf 918820095555379332) (lf 1117010364392734806) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3288719403) (lf 131956831289446) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 1080990361923141722) (lf 1744981) (lf 1744981)) (lf 974935)) (node (node (lf 117110136283283) (lf 837753100688637976) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120623157) (lf 1080958476085968940) (lf 8120623157) (lf 8120623157)) (node (lf 14564368537) (lf 137998105378828) (lf 14564368537) (lf 14564368537)) (lf 3260687)) (node (node (lf 102265185861787) (lf 8264952078723155656732) (lf 102265185861787) (lf 102265185861787)) (node (lf 13758931077) (lf 112156226453558) (lf 13758931077) (lf 13758931077)) (node (lf 15369789603) (lf 1103503965637296166) (lf 15369789603) (lf 15369789603)) (lf 3375445))) (node (node (node (lf 1409359877) (lf 12080021515) (lf 1409359877) (lf 1409359877)) (node (lf 1026919682631049348) (lf 116560715481146) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 5436465223) (lf 9150621000632472748108) (lf 5436465223) (lf 5436465223)) (node (lf 62129454063665) (lf 7231862344203410636812) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1433735) (lf 7895909108658213191704) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 954857684640120876) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 1080990361923174502) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 136905708437720)) (node (node (lf 1237015) (lf 963853889181499416) (lf 1237015) (lf 1237015)) (node (lf 1126004372998013082) (lf 7822338320538517733428) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6241869853) (lf 1130493676490096662) (lf 6241869853) (lf 6241869853)) (lf 3309861)) (node (node (lf 14832345237) (lf 918820091930968092) (lf 14832345237) (lf 14832345237)) (node (lf 15503777987) (lf 1026938369496236086) (lf 15503777987) (lf 15503777987)) (node (lf 9003074083391570215076) (lf 1103489672657010736) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408225))) (node (node (node (lf 13221798021) (lf 1106026) (lf 13221798021) (lf 13221798021)) (node (lf 102816082665643) (lf 131955086458956) (lf 102816082665643) (lf 102816082665643)) (node (lf 1712209) (lf 1008922871877861460) (lf 1712209) (lf 1712209)) (node (lf 13651122103079349665842) (lf 8191264178321450680342) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14026940557) (lf 136349643374616) (lf 14026940557) (lf 14026940557)) (node (lf 3959857203) (lf 918828889097732140) (lf 3959857203) (lf 3959857203)) (node (lf 135804653068439) (lf 1130493675550572552) (lf 135804653068439) (lf 135804653068439)) (lf 1153058959936815324)) (node (node (lf 1253401) (lf 9150611964845915668504) (lf 1253401) (lf 1253401)) (node (lf 1564849) (lf 8265105214304626065460) (lf 1564849) (lf 1564849)) (node (lf 6510338139) (lf 1130507970409906202) (lf 6510338139) (lf 6510338139)) (lf 3326257)) (node (node (lf 14966579355) (lf 8486511165991677591580) (lf 14966579355) (lf 14966579355)) (node (lf 118761216065732) (lf 1035953265466703926) (lf 118761216065732) (lf 118761216065732)) (node (lf 1108012517094375590) (lf 1103500669115629636) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3506539))) (node (node (node (lf 684626317392527492) (lf 1116991672695062580) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90673421238059478307651620) (lf 15033172058) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 132505178579089) (lf 1008923971389489238) (lf 132505178579089) (lf 132505178579089)) (node (lf 9224480056518695862450) (lf 999907975907491910) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013756563) (lf 810731502924365848) (lf 12013756563) (lf 12013756563)) (node (lf 3557072917) (lf 1008900880974168108) (lf 3557072917) (lf 3557072917)) (node (lf 53332287332377) (lf 1103463281961631756) (lf 53332287332377) (lf 53332287332377)) (lf 3293443)) (node (node (lf 10268876937) (lf 10469851164) (lf 10268876937) (lf 10268876937)) (node (lf 14161633475) (lf 8855464075059188760628) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457348688) (lf 1103503965503078436) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3162439)) (node (node (lf 1008893188419813520) (lf 117659287601196) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 113263389532354) (lf 1035930175722438714) (lf 113263389532354) (lf 113263389532354)) (node (lf 1941613) (lf 134704670769240) (lf 1941613) (lf 1941613)) (lf 3506553)))) (node (node (node (node (lf 1204357) (lf 83571944144920) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 12482723894) (lf 99517413499043) (lf 99517413499043)) (node (lf 121509793849485) (lf 1035940071327088716) (lf 121509793849485) (lf 121509793849485)) (node (lf 925799) (lf 6124985642184786214924) (lf 925799) (lf 925799))) (node (node (lf 253969) (lf 136348502523994) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 136355548954736) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 1026943867457142880) (lf 48933972254741) (lf 48933972254741)) (lf 7986667575)) (node (node (lf 117108257235077) (lf 8265060162915189489688) (lf 117108257235077) (lf 117108257235077)) (node (lf 1531963) (lf 918833285130797108) (lf 1531963) (lf 1531963)) (node (lf 9150593986187843240088) (lf 1130496974890811412) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3195157)) (node (node (lf 15944730714125) (lf 837755296490635292) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377247941) (lf 1080976068271767606) (lf 125908377247941) (lf 125908377247941)) (node (lf 59930430972003) (lf 1103478677137915946) (lf 59930430972003) (lf 59930430972003)) (lf 3359063))) (node (node (node (lf 4630618117) (lf 13691314252) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 125356808634426) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989323) (lf 963886874530332756) (lf 6375989323) (lf 6375989323)) (node (lf 140753663525072) (lf 747674510937079820) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 1695919) (lf 98966247473176) (lf 1695919) (lf 1695919)) (node (lf 11216124826914795126800) (lf 1026915279751790636) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232775720983) (lf 137998105485324) (lf 52232775720983) (lf 52232775720983)) (lf 892989)) (node (node (lf 84022336846697872777953286) (lf 8855401009271242670104) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4094124077) (lf 8412634130898297126964) (lf 4094124077) (lf 4094124077)) (node (lf 6241820749) (lf 1130500273559961622) (lf 6241820749) (lf 6241820749)) (lf 3260711)) (node (node (lf 2080595991) (lf 8265096193911231774748) (lf 2080595991) (lf 2080595991)) (node (lf 127008023044291) (lf 1117010363385823286) (lf 127008023044291) (lf 127008023044291)) (node (lf 7047274535) (lf 1130517867491098672) (lf 7047274535) (lf 7047274535)) (lf 3375461))) (node (node (node (lf 581639) (lf 16643981323) (lf 581639) (lf 581639)) (node (lf 102266259734699) (lf 123159530176596) (lf 102266259734699) (lf 102266259734699)) (node (lf 12396716465226540220432) (lf 9150611997831264501844) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2007251) (lf 7231889378995314442276) (lf 2007251) (lf 2007251))) (node (node (lf 1450129) (lf 7895981166252251250712) (lf 1450129) (lf 1450129)) (node (lf 12550840499) (lf 954857685043019820) (lf 12550840499) (lf 12550840499)) (node (lf 9076798002144061571222) (lf 1130500272620437512) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 210014640521278)) (node (node (lf 1677910025) (lf 9150666008041444212760) (lf 1677910025) (lf 1677910025)) (node (lf 1597507) (lf 9150548929844295155764) (lf 1597507) (lf 1597507)) (node (lf 6376087583) (lf 1130517866014703642) (lf 6376087583) (lf 6376087583)) (lf 3522869)) (node (node (lf 1302685) (lf 8855464061865049227292) (lf 1302685) (lf 1302685)) (node (lf 118761216065672) (lf 126450951569462) (lf 118761216065672) (lf 118761216065672)) (node (lf 66528037642341) (lf 1130525565549002822) (lf 66528037642341) (lf 66528037642341)) (lf 3408241))) (node (node (node (lf 614411) (lf 102263641817146) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 16107044954) (lf 97318390292621) (lf 97318390292621)) (node (lf 8855446076609906966672) (lf 8855464093750886432854) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 958549)) (node (node (lf 46731190509587) (lf 918817891968008216) (lf 46731190509587) (lf 46731190509587)) (node (lf 134152566751396) (lf 1080958476085837868) (lf 134152566751396) (lf 134152566751396)) (node (lf 123709622509781) (lf 1130493675819008012) (lf 123709622509781) (lf 123709622509781)) (lf 3178761)) (node (node (lf 32437673631771) (lf 774704901438930972) (lf 32437673631771) (lf 32437673631771)) (node (lf 55531042021443) (lf 1080962874132480052) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101321433) (lf 1130496976098770982) (lf 15101321433) (lf 15101321433)) (lf 3293511)) (node (node (lf 2886000675) (lf 126455380754476) (lf 2886000675) (lf 2886000675)) (node (lf 13691871426) (lf 1035930175990972474) (lf 13691871426) (lf 13691871426)) (node (lf 7315742765) (lf 5534653800828964536328) (lf 7315742765) (lf 7315742765)) (lf 3391869)))) (node (node (node (node (lf 1335431) (lf 10470088732) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 737334) (lf 125906229502117) (lf 125906229502117)) (node (lf 8707854109071898132676) (lf 1008918473831350348) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 876591) (lf 7231790286609372577804) (lf 876591) (lf 876591))) (node (node (lf 647199) (lf 1080989262411497479) (lf 647199) (lf 647199)) (node (lf 385063) (lf 810742496966901804) (lf 385063) (lf 385063)) (node (lf 102762974726246480931749908) (lf 9150621011627589025888) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 136356019618006)) (node (node (lf 117110136348821) (lf 9150503878454858579992) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638576050203) (lf 1008905279020384308) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765570287955625001034) (lf 1130512368053829652) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3277079)) (node (node (lf 85837127663780156267462668) (lf 1008892084880850972) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8412670172895966150788) (lf 1008922871206674486) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 107598678076773038304280644) (lf 1130512369530224682) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277145))) (node (node (node (lf 10000343173) (lf 14362001419) (lf 10000343173) (lf 10000343173)) (node (lf 126455515504774) (lf 136351925076026) (lf 126455515504774) (lf 126455515504774)) (node (lf 778319) (lf 9150548947436481200212) (lf 778319) (lf 778319)) (node (lf 140753663295664) (lf 7674521155976508391444) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 3288473613) (lf 116558433779736) (lf 3288473613) (lf 3288473613)) (node (lf 16174686383) (lf 7527109346167288709164) (lf 16174686383) (lf 16174686383)) (node (lf 103367511432038939215151126) (lf 138001460928574) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2056429)) (node (node (lf 84023517546408279781031942) (lf 83569997987864) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094009373) (lf 7896161325630509187124) (lf 4094009373) (lf 4094009373)) (node (lf 15101305037) (lf 1130517865746268182) (lf 15101305037) (lf 15101305037)) (lf 3244331)) (node (node (lf 6375596055) (lf 9150539909450900865052) (lf 6375596055) (lf 6375596055)) (node (lf 13356277897) (lf 7114276918) (lf 13356277897) (lf 13356277897)) (node (lf 6912794663) (lf 134701986414640) (lf 6912794663) (lf 6912794663)) (lf 3506533))) (node (node (node (lf 1630343) (lf 1116987274648551468) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 131955623329876) (lf 26941055131685) (lf 26941055131685)) (node (lf 132505178595533) (lf 1117009263874359380) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023635) (lf 8191264186018032074788) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 8855211858086892765208) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 954857686116761644) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 1130514566271811592) (lf 1777753) (lf 1777753)) (lf 17248952545)) (node (node (lf 48929945329673) (lf 102265050841116) (lf 48929945329673) (lf 48929945329673)) (node (lf 5570617411) (lf 98963160776756) (lf 5570617411) (lf 5570617411)) (node (lf 123160269340830) (lf 1103478676735262756) (lf 123160269340830) (lf 123160269340830)) (lf 3359035)) (node (node (lf 1286297) (lf 1080949679992946716) (lf 1286297) (lf 1286297)) (node (lf 58829040083011) (lf 918836584605384762) (lf 58829040083011) (lf 58829040083011)) (node (lf 1621361844068098148) (lf 1130522267282505802) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3391859))) (node (node (node (lf 80999653353768227677749252) (lf 963886877550231636) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577765) (lf 15033253984) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107619411) (lf 1117010363385987158) (lf 6107619411) (lf 6107619411)) (lf 2007253)) (node (node (lf 46732801155093) (lf 1008889885857595416) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691405335) (lf 8855446056262632734764) (lf 3691405335) (lf 3691405335)) (node (lf 15101272279) (lf 1130500272888872972) (lf 15101272279) (lf 15101272279)) (lf 3293449)) (node (node (lf 85231410240267290920763402) (lf 774704904928591900) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11953940565910645915652) (lf 963872580610506806) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1859683) (lf 1130511269750145062) (lf 1859683) (lf 1859683)) (lf 3293515)) (node (node (lf 11476967587) (lf 12080037940) (lf 11476967587) (lf 11476967587)) (node (lf 51132727140427) (lf 8265096220299510841420) (lf 51132727140427) (lf 51132727140427)) (node (lf 7315693645) (lf 5682272789415183171592) (lf 7315693645) (lf 7315693645)) (lf 3506557))))))
set_option maxRecDepth 524288 in
private def p33371 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bea7fcc0551ff140362f58d84a01710e421e8d851d8e360a804c05301463e7c09f5007896612ec2b28d908ebf20143af4ddb8b6e16fc6ed5005816a0d32801c30517ad400676383f51a06104c6ea47498e7a1d2415a4fff896e31a27fec25f19ed3fee5ed861717ad3fe601780629fef36142df8dd29f4f3e9c0414ff58fe61c127f9cd491aaa16fc7638d529d13193c35d8e890fb93fbe7f786d69fe319cc78c8fef8d763a244014fed9baa3f8c6f44feb808e02327f4c0771fd201540e88fe31b5206ec79e81d11fc636a428d81bb00ee015437480a31fd3031c0618da30786334a374c25d00ee0154385870d0dd21bac391877b0e6a08cc00680111e6606041f3819507f601f40498cfa9fcf1fcc39e4f9d9f3a1cd27f2c0551f853f8e2258fb69fc3361466f8fc301863af27efc7090fe21c0a7eec04901213f6e01e808c9fb31acc30a8bf693b71acc6478bf902f6276a7ebc6c1007a00fc0d94f93805a1bc403382330dee0044372876f07493d262208f488e6310e421e8dd28de71de405186f30e251bc639887390dca1bc437b87771f253f563758fd38e1a028a7c6cf8d052a1acc7c78d4b1b3e368c669843d0c5a323c5fc817d1fa3028c384870d0dca1bac37b87731f273e4c0334fcf81460e943868fcd8fca1dca7e5c7390f561dda7e4c05500ae360a7e3c075052a1acc7e384330c5a32bc6478bf9048a0ad43a386e50e121cc40518fc302fa35227e3cd891baa3f0c21e87390de21ddc1d283a906ba12cc6ee84490ac93f160f8825a9f8707dc1194fc186ba0e927dfc35d09760eaa7dec5bf07493eee011825a9f730aac12d4fb7899a15927dac439087a3ece6d98ec71b613ec62f5835d0a360fb27d7c1571f053eb67638dd69f57018c0018136856f0adc0514fa983be01ba7d3c7050e931fcc3a44f9b9f36028a7d2c7e50e393e8e30a88cc9f431afc35e86389f3f1c747cec7e50e193e6e3878f999d6a04da7cbc6b306993e56051862d056f1c4415b874d8de21d327c9c00707493e462f58a749f1f01cc03a8d4a9f1b031c0618ce29f1735340db8d369f13352c0db8d349f0f06b479a4f858fe21c6a7c1c0631f03028c79bcf370ded1c963e887249eff0ab47bcc6b31ef13df6155834c9ef70aac7bcc1c706993dde14880551e793dd6156834c9e973d2c3984f73836e04da7b8c1a51ead3dbe3a382b29edb00bc0ae80629ed705a40374f698fe21cc27b3c05900dd3d9635f86b3050e0a2c1558f609ec70a2c7b0c1ff04b53d7e3f8876e9ebb10bc02b81bb01461c2438686e50dd61e1c3b984550a9a0e8a7adc0a31eb31c8c3f9870a9eaf1acc0c74f55839a3c9a7a9c0e102893d4638f87d10e6d3d3e09b80631e9b1c6c7a5c7f10ded3d2620983f49e8f1c840fb82311e8b1bc439c47c98ff21f227a1c73901461bc43884f3f8d663cfa117c6b30556095a113c227003208ba7a0c1f704613cfe07481929e7b0acc79dc0a31e731d1c79bc7f10e113cd6022808c9e671acc798c0a71e5f02a41a64f2d80ba0ab4795c1fd04713ca636086650ca60e442544f278d66064a792c44b0ac93c162958f049e4719fc1c5854309513c8633f84fb0d59082610382090cdd3c7e33d850d0d511bd637a87ee9e3b14d42b64f1b82f6066a78cc6850dad3c2605b85628adf1aec2b78f090fed3c5e785856c9e2b080c0144f138ada19dc23d87b10f261272788c04704513c3e34886d69e1b044433d82d705f13c2e3c88f098ff21eba755c67f090613f42a2811309551d4e35d8eab0ea53c1e22786369e0b11f424e4f038d36140c780c6dd1de91f863f0864e8e531ca43c9c7ed0f253bfe22280d901713bf633d86990d553bee3c78ef9900a1e8277bc7a1100a1f9a77ac67b0d513bce32787a50fda1f82778c78f0f2f20143cb4eef8d660cb419782dd04a93bb63f687529dd70b1c15f80b89dd31a5c2748ee7826612fa772c6630caa3a42771c2a904a93b862a1860b072e107a76fc6a71dbb15ac76dc7eb0fda1ec276cc67d0b521b342544ed7840207fc1984ed5865a0cc40ff8ed385560952768c4cd098a03ca767c05901a601ba765c6c70a7a3b2a766c6c70a7e3b2e0f781c706a93b2617a80e502450fc61b683f09d8f111c1b683f89d8b1a0417b4ec382ca3b0607081229d7f048c011822a9d7b0ad475dc7310fe21d1a198c6b306613ae605580b503dd3ade3ba8eb58fa21c7a759c2d705ed3ac60e485609d5f02c401445a58cea1694756c6bb0f763aae3f687fa84070804101866e9d5311241fc46b18dba1ac2357c6990d5d3a9e0b280e102493a9629f84289d47144c3584ea18cf61ac274fc76f1d3b1fc43c344db820e085c01443f1888e0fc226ac4db0cbe135274dccdf0a3633a274bc3bb09a9157e1b38e968ab7157c05a855a9d3307242bc84450ac13a5e207844107e13a56244848b0cda195c17b8e938446086c0144e918a8e1b3a747c52d07c217d4746c51f1d171aec3d08e89900a1fd2743c7e90f731fe43dc4e858d761d0c3ed87fc9d07199432b860f0a7e1b3a740c52d07c2149273fc5290a4111ce2308473017139f6402880281e303c40c64e7b8cd2197c2e24e799cf231442718c709cf3139c2768c3c9cef121424380289ce739cc73ac5f7152539ce4fd821f1425090610282a9048139c6294854d08fe147a353c6730d4d) (ReplayFast.packedGroup 6 0x146c6e150958dd6146c6d4412f838615ec7a98f8f036a014421e812f1a9642bc14d80a2a11b17ac6e1508981be34d2097c12f211a0e842bd8f530cb619940e381c92126366c84a8d3909ba12ec6e185eb0a3631a27d8c29b1b3504be846843d038615ec7a98f8f036a014409781d12112366c14d80a30e161fcc3bd90951f62370a84ac1c30af63d4c7c7843d036a01448468d9b0536028c05a80b3015a4252846c43d038615ec7a98f8f036a014415080a30e161fcc39190af038a07248468f2b9f1e42c40c280df1e5542c618f9096a11b076c0e1857b1ea63e3c21e81b500a20a84051870d0fca1dcc05980ad047e16cc1d48555211942be21e857b016a02cc056909d212b42541fc50ad87f60fd2855c15100c942a60a88138a14f00c403350a5874a428e2d9823ea14307ec0fc909f8c063a2284ec57b1ea6070c84dcf9902a942662f583eca12f1b546d450958e1a1f943b98357004e01447d583a4a11b01441d483a509660d742ad908ca12707240e38dc8a1230cfc74443e585320c7c0078011030a0f94126508f8daa36f27e8c0511fa1423605a80511bc23b1c1fc8dd706ae0e92845cec71bc142266e481d31a71421e38480a2a10b1bec3f2874b0571420e7a48dc2a1030144035507fa0be0a4c6cd457b838a15ea83ecf8f1a9641e60fb8d609e73028c79c82b8a0ef3b1c6e05075853e0a846be4fad9f5a3782836c0a320d71c243f886f700cd3d1e36a8d9a9e8717ac5f84d619e8608ca2bdc57b0392350c05986d51ef234e23efc7ab0e7208ca2bdd06b0af641b483a9077017a0724185829d036a02cc02887df1b7a342c0ab8277207e3d1c6d447df81be0c2c14e80b300a21acc3ef831f20f208c40f881f304b635846ae8cfb20f7075c13e5079836a1ce43d58721027e15442aa81db177141de185829d036a055c7a75075a0d615ec185906d00a2030c36a81c900e60a7435990751b520c7c50b5075836a02d405986b304b6095c013825d07f23cf421c8de0a0e3097412b506d83862dfe36a906c8fbf1acc5bf8b808af7070c3ef8d4f20d602cc0e4857b20e141ce75d82b88fbf02cc7bc457b860a15ea388c7f90fbe193a2bdd02f01be01cc0da8051053e08c439c87ab0e221c8481f813f02b212ec6e38dc11d8e370c21b851b014603142a88dc50af62ee2838cf791b9141be0fb831f04ba091a836c1c91ab12dfe2a5812f0cb61acc332854f0aaa2e0c5bf84ff09ad41ae0e48d9101663de4834c6d51af9418e0289062a0cf403c3a54f819f0201aa817c0b30d6607c40fb902ea0cb12cc2b3855aa0c700c4031506180a2019282fc299051e36b282ec5eb1bc1416e1818dc2a0b30c0c6cd4fab8b6608ea7a7c0511f561eac39c8231001a00147a74fab80a21bfc3908faa9f3b3e7411a50579b5a0c2c69b4f618d660a9c8144d618d6635847b08d98a08707fc8215053837201cc829505583fe0a1a3bcc7690ef109de359827704ad414e1a3817f0ece1eac39350519fbe028a827c04704f241360ff8224a0971c2c0514f59863e028c7ac817ea093028c22d8e9d0e111c5e38b8104a08f366418f8daca08b0e0c74950438d6609d412c5041a01e1c1a81fc0df026d40f618f8246a07714a423f854d0a41213e02e884ea073198c32d86bd0d7e40e20afc15f02b2344281cc5c5088618da81bc2a304b53d4e3598f528ec31fe43b04feb8ee60e9213ec0cd04fa3faa81ac34f1a9940ce02c86c103663f5c80e4f53840a0aa412d4f378e82004c3d586ee9e571b546a14f05854a08e2689c6bb0fd21fe43fb4cc79e6e019237ac6f50f29213e1528f2a8f47201c285c7f90f45055628586b31a2605546a781c7144e0d3418282ad1a910556689850b14ea213c35981c30326063c00b80e303be079c0f188cb14fe01bc2a785291e0a15b40ac8155198d3c162a787af0f661fe43da87a3101639fc32386d69a271acc6898a3a8fd71fb43f5450b8d6628ec28586ad1a270d0c513450b8a162844333865305f203d442781c7206633260b28f528f431c4405146ad9a9e3cfc69c450b8d66142c69681c30326063c07186ad03be232a356cd110d82194c33280ff02c2057452e8d4119920f2c257450b85c229d4329865b0d7a3cfc81a88cb06263c1454a878f0d5a201428587a114ba03fc23e852b1a26148407081270a9e079c53f50358ca6196c35e816b0d5a2a5480fc30f144d3c1633c8a750ca6196c35e8313152a1ab426f850b14ba03fc782450b94ea142c27d8a7f0ab6407a819cd2d1eaa3442818c79d0f6a202a3c8c7f90f2140be12d8d9aa05b1a3c2a886d6a05710e46e150258d664092814c1cd0699409e1518354a04b096412b802301663c9a811c03300cd408635e8354a03f153c6ac4f3f83963cfa0c8c6b3005a00bc6808d1d01c606a40c8501185a60d0c1924f8781963e1a401c80510063c6238bc7170fe61be27d0c2af13f218547d089fa9f33352c2f58d549ed703447b54e9b9d36332a2abc17d0aae35627aac0e31ea918867cc80550e1e1cdc0518621046d3ff68088ffd19f54076064806e8dd736847638d9e8dcb015414a80a30e1a1bac39a87090dca1d1c7e1861705713dde15586b304ae09747bb501b87ea40041fd802d010140660fb85bf046d405e3f28734a02b34d468b8cd32027054409b501184d6098c6ae500f8fca)) (q (ReplayFast.packedGroup 6 0x3d4c6c8829f0b7e3cdc6f98dc90372423279bc4591b52155c0618f37054636f2846cec71fa2375a2abc4591bc2155c06180bd1b7a342c1a78dc904ee36a42f5831f0d6628ea841cd910cc6196c3598dd72047173c4ecc5bf17ed09de15182768aaf11646f0843913b237246f98da90bd6155c79ccf7f1b21155e22c8df31b5201cc0ba86b3069e36f43728557147537ce09786b31ef9276622c843900e601440dc82a101461c2c3f987230e7a1dec4ec8f531b5217ac18f90a1049a00340bf49d988b210e403981b900a20a84051870b0fe61cf46c889d91b5217ac18f81f70499276622c843900e606e402882a1014627646de8f390c5637ca7dec5e71d113ce61508f3893b31c2c3f986e70e121fc4381845900e6014435982a304ee095c12d8d0b04ba07c401683dda1a601fc1ee846d82f2004a22cc46d0daa116405e80c51efe420a22cc459217e11b436a829b087e06ec039805101461c2438687f10fca1c0c3c3877320463dfc6d690af13b237147de90829aff098c6bf5023887e01cc0dd8459217e11b436a829b00a2028c38687e50ee61c243f88787025e0a9486b4feb869e37127eac46901713ef613184411aff42b4869446da17e11b436a8d7f018602f40629083054e43526bfd0bf08b211b436a80b707f20d9c1ab828d1d8e10fc0dd807300a2028c384870d0fe21f9437b87731f7a0a9c86d8fd50b7e408c6bf4fbd80a242bc7de8d7c88db42fc36a846d018602f40629083069e4352236c4590daa0a6c85f8ec7087e06ec039805101461c2438687f10fca1e1c86c90db0ee604bc2a789d9212a110484683f507f200841ab80b91fd611b486ec61b0c2e328286dcd830dca36c286cc43f00e606ec22c86d505360144051870d0fca1dcc38487f10f0e42fc09790d793b6425476389d921a30d3c6e050cd869e35f284ac12f0d660d346e2508d88824232835c367019a10a24edc44101b641ac1fc49d980a215542a783a308aa0d5c1fd83f688b31b5422c857b9ea63dfc6cd44598daa10fc0dd80730af6116414682ab054642bc6be8dad0b7e030c7e844598af642fc79b845920ea0a5414f834f1af51166359825b004e0fdc1fd83f90882095c12e865b1d8e198c2e7843f037601cc02886bd0d7e028c38487f10e061e1c86990d104ee022c31e854f13b2276c22c8d890b7e37524ecc6150c2e3f640bd89d88af71b546cd90d71aee0a7c84a90bf016e0fd41fc83fb06ae15ec86650d7825e3e5a86accff1e9236da79bc12f0d6602ec06180bd018a3cdc12d801f017211046db82771a11434e0168082a1a333e468190cf8b7e3f4285fc51b087e06ec03990bf219e368436a8dc3055a0a9c7ae90d0a19f42fc28d90ce9ebb030c7ae50bf8a3604bc35986d5217d43466c286e51b65433e15586d51b851cfe807873e9d770ae475d8f409f8310b40288fc09ae301441d2418380a21acc7a9825b1b2207fc14e81831ae13f56028843b1faa3faa67fc0c3017a33fa7f5c0511fd5433628d81bb00e6014479b86eb017a00b421d906ca17f0d346e14ded8d66096c00f8deca16300841fc4ded8d7e1acc12b825b017207fc6f6509f8746019484ec4b3029e051a7d5c05103e200440fb83a51f563612846c3f507f211bc835c02101713ffe06580b89ebb0d3c6d94ded819e0a2a2bdc073018a3d720c1c0a3006241aa097c1c3025e02f4062818319ea355c7a4909c830704bc06280bd016a1acc0e381c9030640046f6857b1ffe37247a1cde1063e3d0a7ffc57b1bda04bc05e80c5016a060c80081c70d663ffc5f886d521193ffe2bd80b5025e03140c18ded017a40040e481c7038a196c332831f1a72370c2f5909f09ae3ffc6e3509f838e04bc06281830af60c7c6e283c11b8115ee2bd81c9038e42267a990c29bdb04bc05e80c5016a060c80081c9038e42bc85e8183039215ec09780bd018a3d4c84a81c7215e0c7c0e290890d66146c2f58dd7213e37b40ac81d9121d427e09780c503920f046f441838392071c0e2812f018a02f42bd8f530d66060c86190b1063e2fc42f5909f217942c6332865b074213746e48d391b8a340425d8f49211a31a20c1c1c9038e04bc06280bd0186420c84f90bd0a36060c6de509f8daa41ee6858f491bd1060e2bd8f53025e02f406281c91e6e071c841831f038a422406f809903863e3c1ae851b1a1617ac0c1907b1ae1420e6e48dc51a02146c8415089a17633cc7a48d3e9e6f36a467d8da30a363d246d0418380a200c40fa8f37049904be0e1812f0306354c763909c830704bc0e1857b1ea63e3c0da8051217e07140e381c9216a42c4051870b0fe61c8c39e877b213e06040c19088a13f432c76390c3218e037c0c28339063e0c8465f8dc91b8617ac84c83eb00220d841b1853b0da2427c12450cb9a76367c6e080df21930c7c0c241838302060c06f831f1a71431e69c8d3d218b0f9484c505d8daa4172861d0971b35430638980a2a17f04bc0e1857b1ea63e3c0da8051038a071c0e490af216a4254858831f01461c2c3f987230e7a1dec85c8ec7217642fc06f817ea17f428485ec6d51bc14286297831f0bd6146c28e83e5049609341f48cc30da60cfc85050bb9a86146c69e50b98daa375a85bc4391a7942d614d8f530542366a859c4390dd53ec61508fb0a16310fc6eb8439211542be6e08dc91d8e) (ReplayFast.packedGroup 6 0x155e74c8d0882ff3a646ee85eb02fd0f9674c8db687c73a64130cd0904ee368a0fcc179018a02f4061809b08b2014405880b7088a37746db8d0906ba09dc6d1831f0bd605fc0fc87f30ee242920fcc7230e7a1dec0fc417f8742198c32d86b3204636220bcc17f02f20f8c22c8ec7086609821f1c43d02f31164097817f089215842b3856509660fe41b3835707ea0fec7638d2f053206e4039805101461c2438687f10fca1c0c3c387730e3a435c6e6803302f236341258db108aa4004131808284970fe41b3802107ea1afc15289db01720334752417982fe116422483f906ce3b1c097856107ea0fec1ab8565096634bc14c80730372014405187090fe21e1c38687e50ee6435c6e680330e161fcc37387030ace07dc009817908aa406a0bfc45902fe092c21990d284971164697817f04960c7c21683e3025e10ac2b085650a9604bc3598261098207ac74c890f048e05646f342619d323752125c435085e434a0bfcd2f053206e422c8073025e0144051870b0e1a1fcc3f287230e7a1dec38e817f03f2374c7f1844b1a7a159406f84b3098204e40ac8dde848f3fb469f41fb837201cc2ab417f9a5e0a6403981b900a2028c38687e50ee61c2c3f9877b0e7a1c8c18f84590a9604bc0fc8cc103f6159425983a30e7a1c8c039800f00220d7c0bf824d048e14bc19f85e51d1907ee697829900e606e402880a30e161fcc391873d0ef607e46608cbb00ba1c343f287730e121fc43c3831f08b2152c05b84451bba3eac126824704ba07ec6d9909504c218b41d2845706be3a3a0fdc0b700ba01cc0dc805101461c343f287730e161fcc39187090fe21e1c37b81fb214635c20fdc0ab016e01cc0288007001e01940bf814f032a0b243128fa71d7107e618f8299037201cc28e851907ca17ac1f4824d04960fec301800d03ea07ec0fc825d0da605fc0ca833f00fa3a2465b8cb920f3011c04a4cbb874234bc14c807303720144051870b0fe61dec39e872319763614832cff720f132ee32d83a10cc6173c18f8299037201cc359851d0a320f942f583e9049a2fdc1258603001a07dc0fd81f90b7a05fc65d90909f4f159c22d4d6780a20e8c83284549a5f06e422c80730d6634bc763844907ea0fe41fd802706ce359c86a825b04b20a8c12e843d1b623734219803320023e9c84650d5889204bc2b083f507b61bac21784651b45359e09784490aca12cc1fc83570042009c763834100a21acc86a8f5304b641d415180a30e1a1f943b990d71ace360a86bc0510745435622483f906ae0f6c02886eb20f61dcc3f2870d0542028a697c4591a5e10cc21c90d39d323772697c2a103721164039812f00a2028c384870d0fe21f943c387730e3a34bc7a98da11ffe367c7f1844b1a6a159406f84b3098204e40ac8da69fff0d747ff907b825e014483d4fff86ba3d4c02884451b46356e7e083a30966156c2b3861708b534be15081b908b23ce41ee8d5b08b206e4150807300a2028c38687e50e3a34bc6c6c12f00a2360c7f1844b1a66159406f84b3098204e40ac8d8c9a5f0a8402880a30e1a1f9438e87090fe21d1c1a0812f0d663ffc05780b70aca12cc6b38fe3098236ec69790bf84b209741594d2f8e1a1f9439a87090fe21bdc02881f103fe08c418590a71a5d36ee02890571b7634dc0ac813c9acf1c343f287350e121fc43a386f7054204bc02886b31b62423412e8259004607c40ff82311ace0c2c8318d3b2143053c0a2508d85420aca7ffc12f0d7e1acc12b825b04ba007c0ff828b211a112c7ff508d8e121fc43a382a1056636c26adc2a100e606e402880a30e1a1f9439a87730e121fc437b812f0d660e842368d851fee08cc11a81f100220014185825b0756018c69e80af09664232236c07300a2028c38687e50ee604bc1ae846d1ab602dc83dc56509660e8a6adc7090fe21bdc02886b304b607fc8538d5a88db0d7402880a30e1a1f943b9812f0d6616fc1d584b30aca02dc12d81f11ac10f7603980510146116409786b30546410c13b825704b6097400f81f108da33dc1ee8dd299ef112c6bf43dd8e161fcc37387090fe21c0c03980511ace340c01883dc88db01cc02880a30e161fcc37387090fe21c0c67b80311ad2361467c835d08d935a6028907a99ef1c2c3f986e70e121fc4381807300a235a467b835d005a11b6236807e9e730a8403981b900a2028c38687e50ee604bc6d08d772142367c7f1844b1e7234d2850c12f00a20d742df83ab1f8212cc6d184450ac93ce62b280df061612cc8044f3786163d3a149c293053a35ea6bfc0d70171155e06f830b20111166331865b0d6611642ab8ec71bae3cdc6bf88791b923ce40be8f7f1b22173c2df8a389e733ce414d843d00e601440fb907b8b7e358243ccd7f00e606e418f88789aff02f4062907a90f30a6c7638dd7087a014405187090fe21c0c43c8dbd1fa242546f48f49088235fc68550958d7a1afc359844f0c5a18f430d8bfa90f33b1c6eb843d0536014405187090fe21bdc38687e50ee61cd443c805d0e161fcc39e8787025e0a944ed8de9212a35c42d9823b03e2186c126509585360d5c00883f7049a0fec30a845690f30a6c6eb843d025e0144331865b0d6636442e781f70b7e08dc43c83a507520c2c00384b31a860194846c14f02953cde22c85571d8e375c21e80731b52))) (q (q (ReplayFast.packedGroup 6 0x1c2c3f9877b02f201cc36a8d0a858b0a8c1624feb80a2028c38487f10dee019c0028d60858b1acc12b82c501713f6606b81ee9f5742641f38d9b080609dc6804d0b9bc236a41f382770806342a795c6d51b21379e024808e9b9b1c243f886f708b132de14e80ab00e60fec1fe84031b9a340c13b80491b3e41bc048445980a232da0c1c17900e60144331865b074210bc0c190750b9e11646e48d7d037616fc0518c8d0e121c3430a87f10fca1e1c3b9845b0aa20fba22cc18320ea10bc0bc807302ea04bc02881b901461c2c38687f30fca1c8c3b983ef0966035c22c83f90042009405c82a3029a3caa22cc70d0fca1dcc38587f30ef60e84217817900e611646b88ff70b7e0f9c67cd099080616f66bb827719f111661ae90bc87df0e846f383a2830710bc1d0817900e60144331865b030637246be81bb20ea173c2df80a3191a1c2438686150fe21f943c3877308b615441d443dd9a0209dc6cd4183885e0e842278073025e01440dc9075089a028c384870d0fe21f9437b877307de12cc0c183dd029e05940328007005e35c42df8d14830701cc0dc805101461c2c3f98723016e05e40ba86b31e56060c12d84bb03e235a469943ef8e1a1f943b9870b0fe61c8c38487f10f0e1bdc0dc80ab085e05e4039812f00a20e8c1ab8007001e0fdc032818107f6053c0ca84550ace07ba1eec0b1029505e622c817907ba030c0628713069e0f921eec3dd1efe16f21eec3dd07de11642a58fab1fb23a64039812f1b1236dc6ea82471d8e06dc6ee84390dca3ddc6d14fd987ba11640bc8e9e9f570fbc0bc8dc11f563b1c81545bd88b205e438983dd82f20f742198fd91efe36b414a85bc9fb30d3c1ee8433216a16f27c5c4ff09b10f7622783ef08b204bc1ee85610ace159425986bd0d7e1acc2198fab069e18f45f18cb91fc63e2c3168fd902fa28f27ecc62d086601cc02890489f8f1e1c22d4f8b80e605d46bd8f8b1a6e037c18290089973113c35e86bf0c7a198c32d8cb91b613eae83a85bc9f2b37047f184c11a72371c06f81b702b23e060518f9f027116f61f78459025e0f742b2817900e601446e08fe3098234e46e381b702b23e021f7c45902f20fbc2de8f7f0e2516f61f785bd07ba11640398051087a34bc5f187730fca1c34051817d1d32196c1d086630b9e1af435f8d890c7a16fc5fc4ddf88ca0fd265bc00700cd1c4e74c8dc487df16f422c812f07ba15842b38565096605e40398051085e0fbc7a98f7f1b3636b414d862d08b61e2c3c687e50ed21dcc38983a9014605f484a43ef885e16f422c812f07ba15842b38565096601cc0288be3196e05f40518cbb07dd32de32d83a10cc6173c65b8dde8b7b0f7409785bd1f1b035c3814d5b8b66356a2dec17908b216f474fce991fd534be21e83a1025e159425980511a5e379e1ab835d07f23fdc1d44d2f887a41ea2dec1790b7a16fc86645bd80a20f7422c812f0aca12cc2b0856702f20e842de83ef087a196c33185cf00e634bc6efc43d1fb2356e1d48e9f08b50fbe21e83a10e121c343f887e50f0e1dcc22a83a307520fec1ab83ef1fed16f60bc83a107ba10f432d86630b9e116409785610ace1594259807300a20d741d1876f0ee61fc43f287870e1a116c2de8d2f82fa028c14f90cc8b7b189430b8bf887bb05e422c86630cb61af435f844508960f746e081f90b7a36c431e8f7f197318b42e78bfb951e186c54945bd82f2116422590d107bb05e422c844b088a198c32d86bd0d7e0f746e285bd0c7a3dfc6c485cf0b7e2a3430a8a8e8b7b05e422c84451fd60f760bc845908921114215854b00e6014435e86bf0d660f7414d8cb90c7a34bc7bf8dc3197e36b428c85eb0c5a2fec0be831b01461c2438687f10fca1e1c3b984571f8210042de8fee9a5f116422286bd0d7e32e431e83dd05361124225842b00e605d402886630cb61acc2e78d2f0bd632ec051817d17f2185c5fd4d2f825e01446d98ff71f8d32ee38687e50ee61c243f8878700a20d747e083a30b7e12cc6bd855b0c5a3e9a65cc17908b2112465d8cb908b20f7422584450d7a1afc35985eb1a5e2fdc30b863717f534be331865b0b8932e622c844902f232e465dc34f1b8532e6215807308b20f7414d805102fa028c38687e50ee61c243f8878706ba356a2bdc6b30bd628ea1eec1790af6116422286bd0d7e0f7431e8449089610ac05b81750cc6196c35985cf17c2095c12e846d02fa2fe465bc5bf212a35ea5fcc6b31fb22fe2236cbe300e601442368f951b652f8e14a829f1af52f8602880611b3235dc2df8f8c87bb05e41ee8f53196d0f760bc84590892112c22280b70cc6196c2e783dd17c2243c65c8179069e3402487c6c10d7e01e42018425121d2f863598da11fee095c7ec82c317f1243e3598be30c362f821eec17908b210ac039817d02f6243c0bf83dd197309dc65bc34f1b350f7622c8449085633ec1ee8cf8921f1164224842b1b4236141eec29f07b905fe016835d0806020438387050fca1fcc3b987891acd05e622c812f02f202ec06180bd018a0f941f1831f02fe07e438190011d32152c3598ddd048e362418585578bd62e1a0fcc445089637520bfc45902f202f4062855701860f941f1831f017604bc03083a103f21584381817f1e920fd420a857707a11c0e02e82a5017107e622c844903f1) (ReplayFast.packedGroup 6 0x1fc43f987e50dee1e1c39187731976377c18f8321063632fc3168c9108b6115c2f485e50c3614cc6b883a90d1e0d7c7444ddf82f201cc0288fec9b7b1acc8238bf10c2a2fca65dc44f0d7a1afc31e8d9b1b3218b464886d50c3636a47e084491b4111b66de84bb1a6d0fae1d0844f02fe05e4331865b0d7a1afc31e85cf08da06e45f0862d07d636b25f0cc910c36323a236c0b7025e1acc1a6846c8efb18b453b446d82fe2f8c236807300a2028c1d0865b0cc6173c22786bd0d7e18f45f0877d1b2235f4224831f19763fdc5fc4be182fe2f8c834877d80e6433a236c17f016e1acc0ba844f17c2095c12d825d004e0e84039805101461c243f887870efa377c236844c9bbf0fdc1fd8dd78c5a115a5f0c3a10cb6198c2e786bd0d7e18f45f0477da19e35ea1f5c12f049702dc7cb4181863e28ca0bfc12f03020174152817f085610cc21f84391bae07e66f48ddd049615820bfc17f03f206e41a78e9f057907e61a783eb02fe06041528f5300ba05e4039812f00a207e485a80a30e1a1f9438e8ddf0daa1df26efcdc51baf036c05c41f983f22fb46d3c6d508012fb66e284431b810ffe6d184431b3d0fae1a7817f03020a947a9817900e604bc02883eb1f62028c38587f30ef62fb436a83fe87d705fc0c08f5300e601446d38fb101460fac6e284451b910fae38587f30ef605fc0c08f5302f201cc79c83eb088a11241b18ddc9b4f05fc0c082a51ea605e4039812f00a23ec4051870b0fe61dec36a8bed9b3637144ed83631b8521e62b28f8b0ac11df61528f5300ba05e409786b3080215942b0824b0da20c7c5f885eb19ee374a368c4b300a2367c26684c11a6a369c06f8159027110063598dd71b523b1c7a143ff8e1a1f943b9870b0fe61dec39181811ea605e4039812f00a20fac2b285610966092c1d18f2b001e43221f5c17900e636a443c83631bc105fe0c082a502fe01740978d7e82ff0d3c0bf436386ba42621b0c6b317da15445f4417f82fe0d840dc82bd089637021b0c17f03023d4c7d8817900e6014435980a30e161fcc3bd877d197e366c6e08ec70896370c6e485eb1f562fc41f5836106c60c8418d86d107fe1004744477d83023d4c0bf844f02f21af435f86b30daa1bec18f8bf10c2a18dc5f946fb9b52112c6cf417f83023d4c0bc807300a21acc6ef81b9057a366c2248dc306ba17ac7d58bf10efa05dc3f2817f13921bec68081ad1eda34726efc1811ea63ec40bc807300a2028c6ef870b0fe61dec7ca8dc90892370c1ae8faa9f2b06047a98fb100e60144051870d0fca1dcc38587f30e46377c152805d02f23ce418f8185001e429279ccf531b521124795c70d0fca1dcc38487f10f0e3d4c7ff8da09bbf0604152805d00e6014405187090fe21bdc36a8fd10b6608ec0fe90a71ac50af60dc81bb1b9106061a78180848f3e740514183852e3d020c0c179025e060c1238dc501b60604215902b057a41da0c0c183048e0604162c7131b9106060c182471b8a036c65f8d7d02f201cc09780510d6606ec162907501461c2c3f987230e7a1dec15e8dc100be3b1c6e180b90546366c0fb85eb21322fc412483eb001e0d841b1832106361b4430181810a763a2215ecd7d0cc6196c35983a10b7e173c4498c8d17de02e430a82a3191e366c15e824515e50b160c182471b8a35f403980510882110c6e18dc120ea0d742df8fce848f060c0bc812f048e0b1421e8d8d1d8e3f8c85b900b061618745df4d8d885604bc2b087311bbe3752162c43f087a10e484590b8848f06e40c1807300a20b14795907501461c343f287730e3a34bc6c682c503063cac0dc807300a204bc83a80a30e1a1f943b98d2f0aca12cc2a581fb1d32091a795c1790cc6196c35980b7088a112c22481f91b1237742e785bf191a17ac30a8f39191e32de1618256858b3cac0c18cb702f21acc1628ec71f2a0c7c82e8bf09f2b017c0978dcd8daa37a46d480db1a150b160bc812f0cc6196c35985cf217216fc4498c8d17de0c7c36a86151b520b146474cb7830641d465b90b90886359e36a8de8996f198c32d83a10b9e3cac0dc807300a2028c38687e50e6a02dc0bc86b30b7e2fbc18f83430daa36a47e28236830710cc65b8d7d030605e4039812f00a2359c2b285610966159c83a8f950cc6196c1d083ef0b7e173c3b78c8d0fe218547e34d6782f201cc22584491b82370c2df835d1f823eac3b88cf98fe61dea65bc4330372060c0bc8073025e014465b8565096641d4051870b0e1a1fcc3f287230e7a1dec3b9871d07de33e46c6805f1d8e3f8c0fd90c71e72035c685c2a3017133e60978565096601cc0dc805101461c343f2877307de1c2c3f9877b0e121fc43c386f70ac2159c22a83fb19f20fd46e94cf982f201cc22c84032132340c13b8d9e87df01441f74cb78372060c0bc807300a2112c224907501461c24385870d0fe21fcc3f287870ef61dcc65b8d831b0a0d7467c8d66996f01cc0dc805101461c2c3f9877b0e7a1c243f886f7089611240bc8d0b1ba632dc22c83e69a1701cc0dc90ce830705e40398051030637346858dc91b8206ec7638dc320ea028c384870b0fe21fcc37b877b08b23eaa6e6c431085a3eb2685c18320ea42e403981b900a2028c38587f30e461c243f886f7037205e403980511b9a342c18f8fed830a000c0334d0b9d8e)) (q (ReplayFast.packedGroup 6 0x35246aa8f9900ee09dc12d8cf503e202f46b442618162019409786b30dd209840bf86eb05420f8c5f746eb80ca1ba4130817f20ea1baa130c0b7016201940aa812f19ee112413085eb1ba51bae062842b016e04bc02886b317de3cfc0c9802301ba038c12d81f907b63b1c3758d831a76347c03a830b02a23e6a0fcc42b00ca055402881f900ea028c38687e50e3a17ac6c28d3d0c4234820fcc42b016e014403081f91aee34d403b830b01463e7c80a4bef818a10ac05b806502aa01443598d531d8e3e646aa904304ee095c03b8d4719ea0974051803108063f7c0414be39a7a348403a802f02a23e0a374c6e902f202c43bec6b3025e0f8a0bcc6b3016e04bc0c9802304b6038c06e8f3f00ca05543be844902f2224e0de8d3d10ef17ac69a4179854201940aa81790ef616fc80646218616404a0bcc0c5085602dc02881791b0a07e469e86211a411df679f86b3016e04bc0c9802304b6038c06e80c50daa01940bf82a100a236a46c88d431a4e188603a81f706160544310477b8b7e35da374c06502aa1ba47a9877a8dd3019415080c5085605546a485bf0dd21dee7cc8723889217a2374c06500a209dc7c98cf48da301942f4c6d51ab1179625d90a888030a746bb43ef832600746bf43eb80ca04bc05e80c51a123dc46ab43e5897642a469243e38326008c782435f87460c867af86f68303019409786b31a9e06046cd426180ca04bc3598d530302367a0fcc065025e1acc6aa8da103033eec0c9417f837a07046a18f3f1ab105e602880770de63f02032c12f02f2019406180c502fe060467f8db71e923d7419083ef1b6106061a7817f83f204bc0bc8065018602f4062817f030234047a48f911b85092e6be86630cb6173c6e085bf191906063598179030207e603280c3018a07e41f2835e83f3019405e80c507c60f748448065017a16f406283e3025e05e40fc824b2172017c6e6424b8cc6196c1d085bf0b9e224c6e641f9825e05e403280c3017a03140bf86630cb6110c2e790b90b7e323430a846317c105fe331865b0d6636dc6e28261063e1b545f88de90bd6186c6ee8bef1d8e11240fc85ce80cb05e4097817f00ca10ac05084011efe3ed4125843d07d61794859431b80a23aea125c065087e0c6c6f4843d087236347638ddc80cb05fc0bc806508023dfc5f1824b0bcb014403086630cb61acc5198a750c3609142f5861514e63f8476385ce849705fc2008f7f17c6019418d817900e605d409780510cc6196c2f2824b07d635dc53a861b0c2a29cc2e783a10dd63fa47c480a30dd20ada125c12f049610022f2cdf31b45096612c825d056d10060bf902080cb0c6c0bf8179025e36dc03283211b623ecc1f7c44307d63e446cc43eb855637b2190cf7f1af6198c32d83a10b7e173c5394065863605fc6db817900e601446d681b90542028c385870d0fe61f94391873d0ef61c740328db11f660c847a990c51b310c862218dad037217a46bd406582fe36b40dc807300a20a84051870d0fca1dcc18d83211ea60192190cdb706be1114697406580ca366218dc433089e05fc0bc86bd0d7e18f43be831b02fe0c847bf8cb9025e1acc1f58f7d1b310fae7638db302f23e42190c44f02fe1af435f863d063605e4039812f00a21acc2f2887707d63d4c7d883210372028c38687e50e3a18b436a8bf308020c7c368856487d721dc2f2844f02fe1af435f863d02f204bc1f58d5b037206dc1f782bc9ab741d4039805101461c243f887470bca32fe31682b890ef1794227817f0d7a1afc31e831b02f221dc7a98cbf064337046cd862d1d8e0c8265fcf53089e05fc35e86bf0c7a0c6c0bc8cbf0896369a65fc6b31b3e18b418f8bf290ef1794227817f0d7a1afc31e817907d6112c15e8179089e05fc35e86bf0c7a17941f58ec720ea02dc03980510d6621dc6e1862d19220adc2f5825d04ae366a43bc179089e05fc35e86bf0c7a0fac22580b70d6621dc12b825d00e632ee0288f3c90ef0c6c0bc8da687d7198c32d85cf07d51796227817f0d7a1afc31e831b02f201cc0288dad1b6236f40dc82a11ea6028c6bd870d0fca1c742f285e9a11e04bc2b284cd096613046dd45e582fe112c84743ef9f6e34e218dc44f02fe05e4331865b0d7a1afc1d0863d06363dfc2e783eb17c235ec2df83638c2a323218dc44f02fe1af435f863d063605e4097805107de3d4c6de8363057a15942b0862d07d612cc2b38d5a86c70fbc7a98fb102f205fc22786bd0d7e18f46de831b00e6014405187090e161fc43f987870ef617946cd862d06c6115c8568dc28bcb0fbc7a98fb100e60144051870b0fe61c8c38487f10f0e1bdc0bc817f089e1af435f863d1b7a0c6c09785e5063e377a2f2c62d08b61b542b385611b510fbe227817f0d7a1afc31e831b074205e403980510cc6196c83a85cf07de028c0dc83eb1b590fbe1d0865b0cc6173c22786bd0d7e18f4097870d0fca1dcc1f784b30aca0d7c1f5c62d17c10d7e8478dac80cb01cc028817f20be028c38687e50ee61c2c3f987230e121fc437b824302f204bc359904710ee061406e800f0006037c1d18065213a34da18dc44f02fe05e435e86bf07d63d4c7bf863d1b7a0c6c0dc82bd1b36112431683219b8617ac648431b82f205fc1f58f531efe113c35e86bf0c7a36f47d8807300a2028c384870b0e1a) (q (ReplayFast.packedGroup 6 0x15e41d18d570ede3a746eb41799d8e0f6c032812f0d6605e46a98193004a0fe422489da82f304bc02886b303f205e40c98cb9004a037407183f907ee10ac220844907f6423c12c80a300ea01c43be425980a21c2438687f10fca1e1c38e8dd71a7e0f946f4417980ca04bc0288d4d1a5a3e3c061843d01461c343f2877302f20fe41ab83a3096612ec2b28d5883f3019409780511e7e35347c780c3087a028c384870d0fe21f9437b877302f20fe4012835706ce3544019909e82f30194391415f80c63b1c032812f00a2057c04b809f02fe11242b283f919ea12cc1ab83671e7e35446a9803306be019a0afc2610526018c76383db00ca04bc359815f1f66354c6c180c31e7e064c0718cfe82bf0984031812f0d66057c0c9802507f205e422084491acd057e14983db00ca01446a68d491fe610f40618feb0de2002c119406380ca05540318f5307c63cfc44980631ea60f8c359812f0326038c1308cb91e7e0a84028815f1a7a34846d0802f02a201d40fc80a3086610fc6ee8e991bc107e60288cc682bf018c7a983e30d6604bc0c980e304c232e479f82a100a201dc0af84390145057e03281551ea621dc02887090fe21bdc2f583ff1a2d018e0fc826100ca04bc36086bd0d7e1acc83a80631e7e3d5c0c980e304b206f40bf8d371a7634f422585650ac23a647b884c103c218f469f842519e63504316840302be247212cc26103f241d403186b3025e064c0718cb91e7e342483a826103f2018c3ef8439204a01dc359812f0326038c06e8cb91e7e0144051870d0fca1c7412c807717f109660288d371a3618846bd406380ca04bc1f18d4d1aaa354c6a480770872018c0de817f1fc634b2031c0c300ca055402886b301461c2438687f10fca1bdc3a3873500c634b418582470462184c0f8825880c7030c3598063004642fa031c05f00ca01441f5906300c6351c015803303fe00a41b28d5087d704bc02f90a083f30984032815503f23d4c1f18f3f1972224c1f186b3025e064c0718f3f05420e84398805108da0fac5f18da087d704bc79f83a10cb6199443c82a100a201dc05187090fe21bdc03281551e7e1acc097819301c611142f583ea88db0f8c359812f0326038c06e8f3f07421cc4032815500a211b403b80a30e1a1f9438e88770bd6014468b85e51b5111b60288da11a7a34846f0807502a212ec7c043459b6617ac6cc41f9874209840329075068a3cfc0fc817f19ea05e437441f984c241d41a286b3025e064c07180dd0046196c79f8cb9074219940fc887920ea09841a28f3f19721acc09781930046037407181f907421cc4028888b01461c343f2871d17e6098483a83451e7e222c359812f0326037465c83a10e622fbc236902517f3097465d488b8cca196c1d084dd0cc6173c03b8d3d1bc23fdc25d888a88db36cc82b8d3708da01dc8044bef868a3cfc65c86b3025e064c01180dd01c607e41d0873100a22fbc84b807520c907e635980b704b607e21a2c3a10cb6198c2e7873100ca1af435f8d551a9216fc68a817f1d3218f41a28bf89a2b16fc03b80651a9a030c0288301048d344606c864099ff34ec67f8d1e9a13361469e8d2119ff0c2c0a88f4e99eb0194097865b0cca21e40bf4cb9825e3dc467f4bef86ba10d403b82930d6604bc0c980e301ba3cfc02880a30e121c2c38687f10fe61f9437b86e70e3a1cd41f78bef17e734cc68a900721512fbe359812f0326038c06e8f3f00a207dc009802f1a220c2c7a043ef8d6604bc0c980e31e7e345c69a83ef1aed1bae74c8d568da3417c83f8d9887d70fac0288d171a6a0ffe01790aa87df05447fc426180ca055409780510d6609846a786ad0326064401280e31a3a05441f78075053617ac6e183f90856110422483eb1b9206fc7c143ef84c206041518d9a84c304bc36086bf04c21b447a982a507de0ffc1f1844f07ea0fe483587028da30984032812f0d661b443758ec707f2354c01281928dd71b4483a826100ca055409780510d661bac79f819307de037407182a317de15942598bf30bd6361469e8d2103ee0c2c0a8813b0e3e1f4439b82370b6e37925f9cf3f1b4234d40de87de97df0a8c032817f0fbe276e36a8fac8fbf1acc097819301c6037479f806502aa014403b84390bd635dc68b8d3502a20c2c09b871f0fa21c3c05180bd0efb3dc467d46eb80ca04bc6a983e300be0a8c2f4ccf70bd11b4683a826100ca04bc02886b30da2159425986eb07b60fe4013802506ae3c9c6a48ff3087a0eac3bb87ab0e7240dc03280511f86352a375c261025e1b442b284b30ac20e8483a865b0cca1bac79f8f8a8dd70e84398806500a235246aa83e30b7e0d7482183ab1a8e1ddc0f987de8da30984032812f0da20fe40128f270bd11b46130806502aa04bc36883ef0546417484b43ef8d660fba1f1c0652135098613083e3016e02c47a9877d07ff01940aa812f1aae276c7cc43e380ca0984374817f016e055409786b320ea0f8c3758f3f0326008c06e80e304b60ffc2f58bef1d8e276c6ea4bef83f20fac2218dd28dd7355c2218d528dd302dc0328155025e1acc22284491aae37740c985eb0046096c6d143e384c202dc09783e313b6359a1f1c06502fe41d405b8155025e1acc1f18f3f0326008c06e80e304b607e405e90970bd63dc468243e3885602dc03281550d66) (ReplayFast.packedGroup 6 0x198c2e7809d1a9235546a786b300ca0a8c12d801f04ee1b0435f816d04c21094180835e813b1acc03282a304b6007c03186bd0d7e027466c80d30172052c1d08cf704b20ecc8578bed0c6e372c3148be082970194121809d07ba410c6b180351afa01548158dc300e641d435982a304b607c46e0835d0b7e052c69c80df036e004c37387f30e161dc40518fbf01820b120a5c06302fa336204ec0730d660194151825b003e095c12e8277208606e40a583a119ee096404e80d302fa02e41d989db03231af435f86370d8210940c8836105260c2c5f08d890c5236521b0c31d0c363fea04ec063013a337a12cc0db03f7110c05c417d80ca1acc151825b003e008c15e409d80c610e466880550139052e0dc807320ea1acc03282a304b6007c13b86c10cc6196c35f87310b9e05f40a5854b04c2109412c8cc11b0a34f47fb8ddd1a0a0c2c5de8bd7170a2e4c060831903f611fc74742598d7e1b0413b84250cb6198c2e7835f04b20c2c69f8cf30686243a1afc27704860c741b085bd06be362218ec31d17790d862df8dd51a060d7e201861b17290c765eb83e11725052e85e86b300ca0a8c12d801f208609dc12b825d00e606e41af80d30cb602e4226866502fa137418e829308e60d0c0a5431d8cb6198c2e7831d1b0636446ca851b0b6a2ef218ec31d1bb62ef218ec6b30a36147428c8cc31bb62f5c5c285e70bc60c7418c86d31d110d7e3988fc900c6337c04e826103f105f63988fc90d660194151825b0046007c12b825d04ee410c0b6826102fa0af60b4814484c3036c125c445017105b635980650546096c0b681f980c61b5467441918d7e1b0421286b3217634fc679840317be0d0c5c7417d80c6027466f416d8046007c32d8665028a05340b684d2813b018c6688ce3199e331414e803508060304828808280cb198c32d86b300ca426c0dc81b7057a370c6be8d9b1a723f8c2f585cf1b82092c2df817d17ed0196032809d213606440fc82611b8635f469c85eb060a037c0fb805507422efc857844b0aca12cc09f871f0fa21cdc11b85b71b95098603286b3063e09846c28d3d00aa07dc06f830b170e1b5430d8de1046e112c2b2873909661eac390813e84c309841808258868b369c149c51b21760c2c6c84261863e05fa0fcc1910cb6027433185cf03f2370c6be8dc11a7216fc2f5900283f3196c33185cf0322426c04e86b3063e07e46c28d3d1fee0c2c5c241f98322426c04e831f02fe196c33185cf03f209661818d3283f31acc1858d3b10ee27620bfc6b30aad05e618f865b0cca13740bc851b02fd064684d809d00ca018c6698d9b1b4235dc69a830b0872064484b844b0aca12cc0fd83c3089615840318cd30d821afc6d180c119f607e41df841e83f300f4069808f03c206b48194191997a198c32d86b31b3e173c3bd8b85177a2f5c18e83190a3a146436985e70bc63a220bcc6b317022fa40a581eb121604cc1808d3282971acc5c083611b220c2c6a1409d813a426c0bc816900b6052a0bfc5eb210505e603186630cb61acc6688cd919be0c7c2f58bf11d363f8c2e789d919b905460b4814b828a005c7b5412f80b6052a04ec05b00ca3e3c0318cd31b4235dc02a843902d204bc04e81511b4104be0318cd302d2368421c8d7700aa016c032812f013b028c8618e99013a368a0afc16700dd054621c8d7700aa1c343f2877321863f8c2b28d9f09660d743bd83aa825f10e46bb80550e1a1f943b98f470df60d743bd83a4813b030467d803d203901960328299052e35f2032c4011b35018e031819100c604bc359815100ca064c01283f9016e3de2032c06300ca04bc359809d1efa352a04ec0651a9205447638d5307b605e404f8097013a01447f986f11f850546031812f0d6605fc0c980231f721acc0bf812f0326005c011815f00c601940aa83451ee23d947d08ffd044a0b840a885eb04c634120a8c6b3025e064c06e8f57032a018c7aa8f3f02f2025c68b83ef1a6a00bc0a8871683031f4438c417f80c604bc3598f7d07c505e6031817f1efe05e20bfc18100c505e60bc812f0d6607e40c9802507f202dc0bf41f982f2057c763806300ca0144331865b1a92354c6a682910b9e10f42df907d109a3dda0bcc06302f2064609786b31ee905e60318179030306047b08cb88303030c0318065206905e6031812f0d6605e4146834c82f305e4032861d02a905e6031817f055605e403a80771b4105e6032815502be018c0bc817f05560d1402880a30e121fc437b83ef0bd61b946c2417f9ef2018a0bcc15f00ca35346aa8d4902f210dc21686eb1ab105e60328d5500ee018c7bb83e282bf0d3c031c065025e0144359826100c6353c6d686ad1e7e064c65c8023004a0374071815f1b863b1c1fc83f71b8202dc215844108920fec0c0825b1f62372403a81bf04b2028a0afc06500c605540af8d7d1ea617ac6cd415f80ee019403186ad1a9e1acc097819301c634740a88f57032a098465c81911ff21be43f9870502be06fc6e487131ee23404201808082bf09840318dad00ca1ab46a786b3025e064c0718d1d02a232e47fc86f70fe21c6c384829100ee037402880a3027210ac21b84b30aca3722031c26100ca04bc02880631d8e057c02e8f530da205e404b809f02fe11242b2856107f20fd467a84b306ae0fec79f8d4d1aa6))))) (q (q (q (ReplayFast.packedGroup 6 0xa442db862b1d7a08ca1bfc2330e661cec35487790da60dfc1d384e30bb51dee25d813e8b7b3b5c1124181830216f23b9c4b30b66095a3b8c4710c811dbe23386408e930a3c3a482488edb3ab42d1476b871a182c77284ac8e7f0acc3a0874a86d71cfc033436986d60da4337476986a21b3a3b3c0d102de1d9601f8f668ec7194c385856a8ebb01047b3475b9ed23dba3abcf450dfe019a3a2c14f21011d0e7e583a4862b1a9418a4741a01e019a035c05100d51cf602a8d60848f0154123431b85220c6a378c0570de1136e08a84da8e73015c80c4437886e3efa39ac6e11df91cc62a38ecc8e5f1514765472d80963afa395c6b31da9096602f82588e4f19ec751406780a2019a034c05100d1168e33a85a284630154118408380e2020a124c075049106160398184874f015c1d343a580ae0e9203fc07100fd0fa603b83e88747015c1d143ab80ae0eaa1d4c057075108de02a823684670154119423580aa08d209fc053027d04e602981388277014c09d413d80a604f209bc053026d0206038808085e719e417944a18cee128224fc677093d127633b849c849b01d412643ed80ee0fb224dc6770935167e33a859e8b4319d42d042c58cf60b12037c05b00dd1c8e3f687e08e3f1fb43cd471d8fda1eea327c7f90c9d1c6e3f287c28e331f943ad47178fe2421a38ac76b0ec51c4e3b587568e1f1dac3a2470d8ed61cb2385c7b50f651c263da87a88e0b1ed43ce46fb8f6a1e52377c7b50f091bb63da872a8dd71f6c3e646e98fb61e0a373c7db0f79178e40285e28dcb1da43ea46d38ed21f1a368c7690f191aee3d587d28d631eac3e246af8f561cba356c7d10f3d1aae3e8875c8b631fcc2d846a98fe61db2332c8010d75194e3ff86ba8c9f1fdc35d46218fea1aea30ec7fd0d7517a63fd86ba8bcb1f8c32745e38fba193a009c6ef002516f637680128b631b9c0094347863e06e414c8346830701540c145af81be014c7b945ad80ba3c122d5c0591ed516a634c8f1e8af71a6c79045578db23bd228ec67b0d5d14660258ec8896319ec35844af8cfa16aa17dc68105f508e602e8238847b017411e423b80ba08ea11fc05d047d0cb6359832c895719fc255414580b605120a6c05b0299052602d8148828f016c0a344ad8cfa16a2254c67d0b6111b633e85ac889b19f42d744038cfe12c2200c67f09590ffe33f84a887df19fc25742f98d020be217ec68105f90fae33d86aa86671acc199432f8d660cba195c6b306550f9e1ed819087cb1a04759424180ba0902031c06319cd0f8e0318cde87bb018c66b43b980c6334a1b0c063199d0d7e0318cc4868b018c676431d838a016c66442f78fb61d0a15ec05b038a0af2162c5030d361aa20a8c05b038a0542149c1b900aa0c2c81f4277807a016480e406b818601aa12bc05f077107e63d58766832f0c147a74191869e00e20afc7690f0105560208ece80df00fc0af406588ce107a01cc6bd06aa00e435981c30326008c03286b3206d019601c86b30386064c00b801d1eae035c0ba81551f52018c66f85eb19a500e601c80651ea6426a01cc03900ca40840318cd9109e358c02e80d10d7e3d4c0c88289007a01bc0b78d1d05de0a94333865b1ed608fc32982f702e2371c69c866503b21c0c1d98dc109b212e45034039a04201947a98f8f1f6206e401c81970322097402e884f0d7e0a2401e8f6b1e0a07c481e873d0fe61d9418f81f9068e416c69e41f980ca01747a981b90072065c42786bf03220a2401e8f6b01ae01bc78281f1054a08fc0ef81d9011e1c0c1fd842b076607e20c8c0d7054a0174164819104ad065e18f80630af6337a01cc0d700ca3d4c02e80630ca6199c3598cd3109e35740cb803d1ed601bc69a814f02de014c06f9059207e0bdc68b871b00720bbc3f88b15163a1c540bd8104832f01947a98cfb00c6334c6d080d7054a1b0432986670d7e213c6ae828905ee0b2412b803f1fae010c68b8d9d084e065c17784051311095e06b82a500ba01bc0ec823f20721c0a0fcc65b0cca05c426c831f053206e40328f531f1e07ac0ef855b1fb6097481e873d0e821fcc3d587650e4e1dfc1a381f921960d741f341f9860642ea0c8c0191e0905fe0e280b882fb009c1cf4179876a13620b6c6911d11052e28e85191d11034e22585ce81471afc3598f6304ad027638780a280cb4084032809d16fe353a04ec065036a018c03980d3013a33646be8055205e41d4815816d07ba372c1e185b7029637120b6c09d00ca35f46e186630cb617ac0e28d390b8e372c2db9002829703046b0409d80ca027436a81c91bc1027603281c9013a034c1d0814b04ee05b41e181f882db198c32d85c70321052e84b831f068a05fa069c07300ca3f2439880d31b8635f46e0902f06ba16fc0e28d3901be052c2f58d9b07ba410c6b1803500261b9c3f987711f7e424a0a5c1c51a72196c6be8dc10b7e198c2e7900281a7196c03286630b9e02cc35980d300ca072404e8065014e02cc05686b302f207e4861825b0032076403740d39b0a3fdc0698d3d06162e145eb831f0c2a368465b8bd881a7074c85e409d838a019635980650546096c00f809d1a9e17a403286b30546096c00f8063013a332c06980b91a9235546a782770d82198c32d86bf0b9e354c2df814b1a5a0c2c18e84250daa11146ac414b8cb6) (ReplayFast.packedGroup 6 0x19a41f74e4d80be0174707c69d0b95020e135808289bb017c02d86690cba1372705c1f70e790f9e14b8fe487c70f9c1f14d638a56358a704c5e30fcd38162c185f30b4122262c584ae910719a432e84d88b9b1b846e545c98b9a19742e448738c1e022c214455d802200142ae48198c0a12b22b8ce670a2a15c440648138a523fba2b8c6dd1cce15c4227805f00b2140c28683d306ea399c26f805b07d61a0c34c8e091c16206440988730b72055c72a487390e6220c44c88890a6211ec0998e9c9027016c02c8e051c1e0c144094e0b80be016c02c8e0b02ae3932751c22b0c1a1b3a728c1331ca13a7e6f98d2c9cdf11ec24d4e678ae2113c02f805907ad399602f805b09061362704c0b1015a1a6c2b145718ae212c26f9c0b1015a158240bc2371ea204fa409c5b910e515c62b880ad0162140c2b1850d09be205c40988731132220c444847b1be537b62988dec9033017402d80591c12055c724481780be017440b8e670b6a399240bc5bf0b6e39ba2b8c5150ae1204e02f805d0d3217322b8c4df016202b440c88111b5a198434d88150ac615c41a08f0f10161c2c2b58529102d15c640c805d00b636741a18813065a05d42b887af102e142c81d4df38ae237cc7744e9d897e3bc424d4e9b99a63b12731c831101a0c344164e4b8b16172a6f9c7970f5937b623d8ded1de23ba26f6c0ff19fd37a600c82389bcb0a4439e419782ae065a378c6f1046537860f98ddf853e08ca22ac4550e831d043c54ddd841208e20c2c51b0309037e0db80df027d376e1b8866e9bab0a5c11b463f809a0e7c25283d68c7718ec362863e9ba70e74025844c9b9b017405c4dcb8d661b3a6e4c6870d4d371e2868f229b8b160c2cf4dc3838e0922248c6490922168a6e0c58b095936f616d810f05f536ee294854f0a3d36de307808b050d36ce1c183950051025602480949b631a646d6c6dd07d536a636e85111de91f163e280669b4f1e3c6d1c797097d368629c80fd1ac11a5634a85851d11367e29886771a91367672583051cc5333e690856c8a0314046674d4985a60d0c6a44d9b85fa03d424f4d998bca365637d849a9b23127437d85e49b1b18143674d8987c239c2212c5470849361634286a69b0719ac76247558dce1d526bec0f5036535ee34e81789aef14f427b8bf6833f1994386819e9ae3160c2d04d6987c2147a6b3c4ef1ac711f424e4d6188f6139424e4d5d8a721a5c09984e501fa12fc778849c9ab7141c6674d598c3a1b9c2cf47f5886a1fd26a4c3371a91355e2fd86529aab12743c78ef91aa7153c29046f58dea12726a8c72310112e4e5c985e89a9f334424d488b8ce6222a6a6c69b0a0e3c026a5c2a51a7935262fb82450c421d7c1914d47841608343374d438cde08341984d419ce2139c2a688009a7f01d414787a09a7b07f411d4d3b81b611da1d5c43906ba16fc1d54d398b7e0ea20c5c1cd0652062a69bc1c90171094e151827503fe094a3aec0d10eb934d62fc8d009007200c3f34d2d80b634b2699c5830b45056671381591c2134be3d185209a5b017c26a4d2781b2032c7124d25885e0c841d447498bd61d2203fd04100fd3486385865284930aac05c41f5851e07d412f82489a3f10f42da83a49a3b072c074814c9a370d04121832a9a2f284c50a85d714193456153834c9a270ff42b54d098a2a12c2682c5511a071ae42708f129a0316042d04cff88f6138424e4cfb88f613842a88f17093933de2b6870b1015044608882f899eb0e040144cf382320be2676c53d07fd04b636c83ea824f04b400b812699d30dd424d4ce787fe338e33484ac99bf1b743674cdd8db21b3a66cc6050c81335e067809099a719ac2264cd18df6194a667c69b1de9332e2a78cc98a5215b2663c7910f72167c324849a998b0b5c17d4cc385ae0be2660c391197b120c2004cbb8722100a65cc6e30af932de30e8bf98dd617b25fbc48309552fce28483fe97e30e5c2264bef8d021b3a5f6c6df0d9d2fa63d7856a97c70e4476c4bdf8b1e00a25ecc54f0a452ef63d28b938f2612725c2c6e10d9d2dfe08e83ee93b7163c2c6802893b313b424d83750852113c2b9491d8ca21b3a292c52b0a49243e08f82fa9217044c25548938a1215f2445cd130d4d21e616b832a90ef07fc12a4805823e0bf2400c50b0f5e15b23ffc5830bd91ff637186ce8a4b11f429247fb85560ca481447f980ee10e438b47f7802e08923fac35d0abb0e94190c32100cd079622581c3098a03c40f2855c8fe7072477f443780a612ec21b8eb7027d1fc6340867d04551fb601987e58186019a3f1c03d011d1f8630784268fbf013c1148227004e047c1cf46238c5216d431147dd860604da3edc1bd061604da3eac22704520b6417c40c1818200dc20380828fa71a942ee474984be07d43a447d18062019a3e6c25707a51f1e2a38090853301d414c8f588f8b3d2c119429386160a4c7a882308f87077c45b47bd8f4a147a3ddc75305e51ed6830904101011ece38086d108b51eae0e981448c6b0d4c367417f80b605fa319c6350c661b3a3d4c5430d9d1e7e1a580b88f3b0a9c0ea82608f37049409680e51d891e5627c84831e451e361ac83a28f0b00441d24783852216dc31586228f0303447b3477f860a16ba3bec5430955106e384851e85030a0436741b1819e06c420d808e8bb7)) (q (ReplayFast.packedGroup 6 0x2c1c64585f71f9142be109903ea15b194432a85c4a1570bdc374827308160abc227863aa1531ac43bb47cb8c9a0bca136c3790a6e1f2c3e7871d0dde3bfc136840ca14f14dc13350a58a62267a851c5f30bee2a8a5efc4a9095e0e6c5ef50a1861e2e7a84fc66b0e55427618184be8aaf1a6c2ab4d4f8cee353a84cc6772132194a84dc4df1de9426637d8f4e833705d40cd50978c362dd284ac46b0c6d424e34e83b509a542462338636a11f137c1e7508d861e2aba0b6c2cd02d932de3308dac84cf0de42fa86770ca617a465b86ef0e3a10341338efea1171b8431b4ddb86de376a844c30f1571421e30d8b0c985f186c61750838db218da83fc8890b92213c31d507d861e2ab283dc677042640fc179864d20ef1a9424e4acb8be62b2a82dc0270036416a83ac5f70bea2a72837c33f13c941ae0ef8128a0d31c7477f50658cca1c340d04c25984a18042ff8ace984b2c0c3018c24a0bf084c77f4acb8bee17d4565505d80fa194c377840ca0b70dc41b389b1844a11324d6c9b120b626b429989b6a0b714d429d8bfe936314dc298853913614166023808ea0af26fc29d8c088eab1d5417950518bea17cc6144ebb9d761282668ccd1094141261bc8e6ea08f1a742e250438aa2333a22fc3cf00860f5a20bc4e318dd0a0635986e105860a14143845f082e0a041fc8659004a0cc40e6c32b039a063281fc5830be640f675685a0a0730fe41b884ac9f873f0c3f4503781560fe281ac10d005140ce187895ca05f0c3c514502b8aaa147a814c68f0aaa3fba812c3f9088210a27b6c02902463db276dc56d1db61a9a811c55118c92dfe2a1839916fd4086339867516e122362a8888ca03b1a6c6a68ec709a61354244848b07f202d40a2501b8a162fa280cc025003604a280ac01b0455404e30a8a5ea01b11ec391500b92860c345e14ffb80423fea803c4ef2007077c4aa5001891200a27ffc4a109360bbc248446f849e11ba3ffc5f30ffd11be161846f08be42c27fec6df0c6d3eb65b88fad16d53fee05883f8970b0dc41fc49d988fa151c7da87a50a161e4c3d789d888df022c2a382c31f2a117c207846f170a061c05c4ff98c2a29da7fbc69b09a53fce1878bbe841b08340ff84ae9fb711f42768fb51fb61e927f6c617191937262ea8dc89963185c6584b4996922d1a7f4c38d1b813f9624d8fe386ea12b27f0c4ed0a9e20047da4fdf839603a40c64ef38b0a3bca77dce711df633fa7edc79305da12727ebcfc919252ef67da847d09da2ef27e8c61516d13eb67d68fb49f9f05d41964fbb8b163eea7e4ce8b1f693f1e165832c969318545a44fc58a9a37b27e1c50b1ce13efe34d850309a53eee34c85c493bf277c0818c5c9f633ec41e74fb78c2a327630d8c9c9f6b11f46dd4ef788fa36ec2768ef71b093ece5af8b6716f211f42768dbb1df6126a7d8c3d30a2a3d9a66ec67b19b93eb62c18bf997f21e9a043c24f0dc20b0c22f83f9004200941b38fad010e2e1420886409ef31b847bc4b858d662e14214865908de1e7c19640878586117c3598087082e02e45c2834b0cb20cb27d6c1c30319117e22f8ed49f5713b42504fa9803e02bc12d4cdf8cf6337a7cfc6e106a93e7637d87ef1b093e6e30a8cac9f33119c1c683d29f2f19cc33b8b4a9f2b0b0c76a4f93871a11327c8c30f17893e3e6518f8b861e2f22780c4df1e013e264c9833916553e063f486a69eff0c3c7bec31311713de616183549eef0f042e44f75861e2e92490c4e712410e3e1c78428996f17cc2c18cb6833f19dc19e8103033d3dce27684e116ad3c965bd861516f111560628454853306e414c40578876015a65fc0c7197d34960628d24886f06fc21b4623887a188a149c29d05250c6e061831a9dff17cc792408386723bfa01ac0350105359e2958d66830b06ec0c24d39887a34e26aec47b1ab91f760de87dc97b314a45ec47718dbe1dc23b7c6070edd1ce614d873897e714f45f94e41839e390274fcd771d3d21ce2a388729a6717cc6994d358ba234d267fc53119fd1c9e36d87269ee302bc01080b107f23de401c41b1808a06c27b7c44907e93d8630486071ede02ac7b080909edf181c1fa4f6d86ce0fba7b5c5bf0ab93d8e33683309ec3006c1fb4f5d88a215aa7acc3411e1d3d5e10982709eab1874374840a9ea73a141384f4f81fe35827a5c4f907fd3d261ff865f1de93d1e28284d49e870a9411f4f418046005c1154f3f83fa08f279ec66b0b953ce616b832c9e570d641d346f1819e024a2aec55d0de137560fb8dd49e4f012c09549af8a5626ba792c3791a65309e6138f250bf617e46124f25984e32a42ff8c30984f17c42fa85f3184d3c8656f85fd18b926be29c8537135d3c7e19e833f15513c6e29e84aa9bf305846fc4f13898a3c923f1c0c90fc53c160ff82289dff14bc78d4ef18cde0da4772c59300513b8e2988ed989da222a76ac6e10c793b3e198834c9d9b08147714ecb853a0c041234e41889215826fec95912d6084c4ad478d854a08ea379cdfd02ae390225ac4e509d213ac629405780e6015c25a81bb0de61e32764c5ff0b3d221e443888109ce21fa443c4ed09c6221a6efc5bf1bbd1f1e05280150f8e023275fc1a5011d3af6295847d09353aee3c887af0ae5348669085729d6f06fc25d81389d6715145fb4e9d8cbe12aa733c4ad1cab) (q (ReplayFast.packedGroup 6 0xfbc3058ffb0cd6163c1b890e107f2038c05a844121c60632043c0871ff6277420389d91421101e87383f5088226dc87383f706ce0d5c00d802707ea110405580b71d8e27642088091045a095465384071f620a6a203cfb119450a6e8768c2519262c446558c3304260a6c2a784071cc1329e87389d907ee104461283f5016e009405a80871f1643b4653818d1dde0d047fb90ee994f43b41fb83f5016e1044612836706de15141f78113194e0d04877833b11ba0c4455c50ef8cf21a147f7854f1fe543b629985291831432629a85291391408e5e4830d128d3fde19e833b12fd38be19d82131c5d3db62a7902293b3021c4ec86d90a1a3a8268dc4fb1fed27660438ffb13b2277685883f7004e009400d836f1ed9276687383f706ce0dc401383f5016e432476383db13ba2d8c5b5854f0c362dd472d89d916e22ca4330869d16ae39c43d387090dd6202c3ff8d1b1e1d3b7676e852d0a52308a76ecc870a6630724eed0e707ea11044db90e7010e27741fb836f06ce15141f7811300360fd422080ab1d8e3d9c1e94ca783463bba4eed0e721920fdc01283f5016a06344ea841120a2009c1b88ec707b643944ee8ca6985f0cec4c149dd8cf230bc8438edd0c362772875c17506821b5c3d18bd8994f186c65350e98aaa153c63949d5a1d2321c29789d4a1d314a429a89caa193439c1fb802707ea11048648ec70c36283c31d85ad0b91439e8588086a1cb438433085cf13b23b34156832ea1c7150c5bf802906ce10a40d483eea1c30cc4769832c931f2d6c2948b64931b26344c7852f16b1263629485351319432686480869edb14f40f381eb1ed9432685883f706ce0dbc864854507de044c7bf50df861e433e1898900a19342c41fa8441136e0fdc01380b704aa0dc401280b51d8e0634198866113b243224bec33d067625f2864c61b21870c3c51250bb861e288a858c67f0c0e150c2e650ab8cc20cb2853c64d1b75423e74386a6a107084c4f8505b8c9a168a81cc1751f2b0d041974e2f8bd2168e776871d05e638bc2d14edd867a187403e82132155396e3028dc09c671a743374e2f86ea03d41f74c9f993e26cc29989d4993f14ec29a8c2298b7186c64f4415882a2cd429d898e882b14cc29a8988810f10540438a5c8823181482d408798b6021c35986070821316e0438ec707ea38bc1fb42818c0a420a043c415010e3b7472d8b450502186c62d4b458c362d12319c60507ea0fdc2208f9520b5021e71986070dc2021c3194fc38172397612a846f86960caa140c30f1f65021e303846f010e0a02237c2c30c0e11ba719c4151d8e0fd41fb80b70882009c012801b06e20d9c4db82551c66186c62d82390b9138ce22089b7016e281405a8e3303ce0634198866113b20c3c33c8ba117162e745578ba30a5a174c8574e338882281405589b7012208b41878ba117162e745cf8aaf0426153c7308e5d080f101c7194fb38c362e8a4dbc6091f2926d64da85290a5e26da4dacc410a6a26d276ec6050882157c81c4e5b8c0a3b1c83f4e599dba361217fc4e705fd3656300864e8f7f36543df49c58a72271217fc54d1ce21e9438f872305fe12fa72bcfc30d4d105686186090c0e0fd41fb80b70882105401280b503ce063477786bb869e18ea311c31111d50a6e19d82131cb2396c72b85a50536347c31186bb0eed178660a8677159e307c2f08c189ec319dc6448b030bc2325a20ad0c30c0e0fdc1fa8ec7082a38be00d8367088202ac7d845e186763f2220ad0c30c0e30541fb836707ea110430286090bde3b1c1ed84151ffe11f42f090d915fa307c64b833b06f2423c6a745e1982a2db47d98379167110561ed90c30bde18247b086050c0e0fdc1b3801b004e08b420a8c150cee178471790a708fa433c8598fb50676099c61150a7983a42ec57c4e2f8b06305433b86851c5e11f486290cd0676099c74482cd172138be864833b214e2a7e1878b8e93b308e42e745e18bc242c220acc15141a10545b58b3d15522d8c7d6854f06f2099c1328e5c882b305420a8a09218a2cd41bc826704da1ffc13282691c5d105655090c5153d0b9e342847d0cee0f6c7da8bbd13b21e9417384150e4615fc25650db9f6a153c276850b0f5e41de783856a9fff435c33b8af516be32246498c8506761804109868509da41dc329861d21b61bec37382e71ffe12442ccc5991d11436e57a8b5f1926321419d86851dc5436633b90bf16220cec7eb50d78a5614c464249c58a5614c44e24e918d663a4286ac54f1cc1434e3298e890df60b9c24e50d188fa353a867c5830be61c24329833b157a0b3434885e4a1632c1c645833b0a5642c2866c30f1569432e1878bb8a1871b8484890c2a1930c3c55950c786f2331a2f0ca711f2211f429586850cee3ed45de90bf0e120b9c2f085e4a18b11f42c186850cee3ed42a787a50f4e1c2439186eb10160b2c3ff8d1b1e31430e1fa84410c6d42be19d90aea17f14ac33b8fb51fb63a2a85ec4911d1142ee19d90a688df11bc6db50b98a5614c45ac4c158a5614dc2988c14a16f0f6c57a8afd1df62ba4281901ca0ef19dc85a8601042617a4776871d0f260bcc325864d20ee168285acaf5177a2bf2208ccdf0822422a319cffb0d6618dc31c841108820afc775863307f20d2c32c802704aa0caa859caf91f6a2c02858c6771932) (ReplayFast.packedGroup 6 0x1ec57fc33b0a4901ee57f86790a8a18546108ca507c214b427d862118e23be403d4bbd8c162c2e2a28427161e06a45854b0f895a427c2544b0b8c16399a57fc5f10bee2bfa584c47907fd2c0e1878a20865f2bcc6508c851f16328c1c88afd0bfa0cec33c854509f631bc2aa868f08fe1b745e48371059a307c29686211fde3a2477c83410afe185c2908c9b02ea1a642e38ecd065d13ee24184fb07fd2bce2a2867d0c0a173254fc3911cb5015e02b84491c82158405981d51ddd015e17080569393182c7f443718cfa182c748405780ae021c763837113923eec4e849df8c362bca4e8c6150c362c2a4e4c37100ae021c30a8b130a0f0c3c55d43718a0e3b1c02b8679010e0f6c19d85f706e23eec2f0861b0c2a323a30cc61b182d1786294861886e3021c02b85070bee0cec33c83db06e2186430a85e08c33188477c861d0dd6153c5ec8dbb02ea192432385ed1fde090c7ca43718a6614a41b88a9f1db917865e0830f1929149630a8afe8a0f021c02b85071b623eda283c5250a0d16ee186894a8a4b0c3c54145078c2a2f2a240cbb90a5a2e4220dc31311fd0dc6305839706e101ee23f902a80af106c7fb808700ae101c03d867914ba1204298850712fe040c2f4879319fe2ba455c908916220c346a688dc8a0f021c03d8057083629742408ff7080e0f6c2dd852489033fdc203867919422bf44e88c971f1614e40818213194617a4776871d0f260bcc69a864d1936120424e40798cf217a430e8eed05ee0bcc13880791af9106e03d80570836141c2f0833b07b630c458890b701fe077c46e45e187b6021c03d8057080e106c28385310a4a19e42dd8fc915e916ee29886791ec217a431082130e3a3be469a8fb5191a36c47ff4507810e101c33c8c5d15be315419d821307b63b1c4ee8c470bd21884329854f0e3a3be43858c590a3e39c423c86491876168434e84d30c52137c2b5441b810e015c203807b189e325c7c58ca315fa084c19d8ca10cf20f6c64290d7083617a4637871d0a0634d428e8c9a8903137c28e405780ae0d9c1c683f688a71384205c5510ad50b9e228807d0815067e03e8f5480af021c173807b07b63b1c24083f507ee08b40558441004a006c046812b00ae149463d85ba80af08b47fb8679189e32146508afd13a2307c86b847d020601f42f48e1f033e38947148e210f26114c30c80570939120676383db0c16141c2f08f211392277c2fe8dc10901277e4ef8cb519223bec63e8ce31f7d272679090c9139217f44bf81032169272686489df177a32422f0c50721923b1c7fb867907b614942f08dc71fae2c0c4e48bbf020617a43c98cff061a31a46a6893e9607432433c83db1f9117867fb83db1605141e7fb867907b6313c6428ca115fa274486b847d0bfa040c20d85e918de1e4c24e84df1f16407465142e7810e01ec1ed8ec70a0e0b9c65483f5045a110429285bb93ba19e46e385e108a22c3c19d8af516222ae423e854f1f6a3eec16686911cda1e9458485bb0e452c3e3108fd71df23eec7da8fec8a4b19e4587833b0a49371e62f8fbb18b132a6283867d0d66182c2a386cf19521b7468dccb50bfa2c42654c9dd07b61b7462f90d91925316630b8c588a4b277462e8fc919210b9e043807b0a0e14941738c7b87b608b435089dd061e2e9486c8bbe85cf0f6c61889dd0c162c0c79085fd05ce2bd2618c9dd06762b7c7ed8af496070c3c58184ed17492c0e33c89dd0bd21fac30586a11b923fa462c90d9191927762988529188d14961ed8c5d1922435c85f85ef05ce08b2283cec70cf20f6c6278c8519422bf486b847d067617f420d85e90c4231bc3c98ef90a4a05d44ee8f8b19461a6c26984df0a0e127407f894693bb19a4336836f0e560fdc305844c85371acc01482dd1de10a662a88f1c845b0a646188603161d01ee04386b307b63b1c80f807b18f60fd41fb80b701561104013801b06ae0dbc1b3822d04aa02443088407195243b414d8d1b1b8e27746488af519123064634821308a2154473049dd880e19e487189dd08fe2c0a6e3c33d0676337c2a2897e960731d45748b03182532a633c8c8515fa328c60f833b195131ee1c58543010e407c03d8c7b1cd60fbc8538dc71925429e07a840707b6371c2948679162232ac19d82130bd218847768ef9214e0bca735c087080e0f6c32f8e6b192636a4873cbbf1f630c3449f4e6b8906197c23c86790a52277419d8b1115d236a42a78dbb15722374653c7a50e3e3ba263dc087203e01ec2038ec70cf20f6c6428afd19460cec63d8d1b18de329c20d852f13a1329e63d854307de044c8114c7ba03e328c32f8da9204501ee03d839711470d9c1fb407b9d8e0f6c7d88ca707ea0fdc05b842b0882009c1b790ed00f632446498fbb1fd901ee12a867921c60a6403d833b162236c4240c61716110a662fd85fd159d01ee3108ef91ce201ec7dd8d1b0c2e31ea03dc6530dde188477c8b11114630cc228854f1b762f642058e6b0c8e120403d807d05323fba871c67918622c3c65a833b0c06346c4ee847f18f9435638f87a49f633b1c33c83db190a328457e8ca30bfa0cec65383f7183e0dbc654c52d1a3631bc20dc47f0ca6155420d4ca78c160dc6671837109592c0e109845121a9101e20385fd0bf22c0a4eec6530e1236ea203cca90c022c3a1b8c543072e)))) (q (q (ReplayFast.packedGroup 6 0x43441ba870918a63f5c7ffcc1f20163f761f08fb49faf185462d8e5b1949314e86886530e16328c6198fd70a9e344a604c0570cf216a46048c5281f303e47bac30f143d21660ff8c7a81f3061c42c8b0301f21adc80e8f7507c242fa7bac33b211103e6581805717fa03e2150c58b08d903e60ca83171ffe13b423e86790ca60c3c37d8709093a307c342854f01f23fbc15090529ec7142c60f4e0986ea127407a8e0902ea307a757c801183d39ae1da9046982b3f741da869d0b96134c7668f62980f18144444ae18c0a12a256ec3b50b9521666038c1500ae3bc47ba83e10cf21a142a785e10c2a186c19d8ae115ba21643028e5b11120e541c18e6b1b8e3e2c76b90eb0655301e60a80570cf22ff4561833b1de23014342854f1fde186c1a086151806301c72d8605072a3abc4444c1580ae295a5fecc1517f9406e80d8dbaa03b0cec83e500b8cf230cc5cc85e10d220b342f3814a9fff0c3c7fbcff70c0617d455c4ff7972a17dc5564c0998be3d2c6044ef19de2180c2fa8ade9de330142fb8ac29c133f7439590e1089a00643668e08954b41d47788aa49fe711f473f4f2198463f246438e81194538260d980cb0121372623e8e8097fb3724299852917f937265ff852d1881354e7ee872b095d315662a85f50bee2b1a60fc47d1aa516f62de85f50bee2b222decc1f0c062bf22c2c58f0b1a39aa1cdcf210be217dc57041a58ce61a1c2c28e091b91061e0c38fdd0a8e182c1c6844d0b7a022402581b2830f061c2a3860b003602241cd8c8c830f06940c38ff3071a182c2268eafa09a089416e832a89bb0c3c50d41878312061c2c7858d1d5e13747354ff386a20dc27f6c31d1d2d3f76335858f21c13f6e298852b190d3f26643847d18a53efe8168f0f176d3ede2248562834b0e340d24fab88f6353a7cac5311f553e2e10689b09ec3371c1954f49861e2042568c5511bd926c67a48e6a891b016c02c8172834b151c3058057139226c4646848d01121a7c5688225089a19ac0d290e09363009c00d858d1361234618788d0891b19a4336848d089a062439540578722015a433c8671cd536262a78b5e83bb151408981dd1fba06ca14dc54d053615ac1f087b10e3e2c9269ad03b0a9a406a592cb5311de2c9469a847f1dd135063458689163534d65af854d16a513ee08f82f880af015c2a2850d09f60ffc3628ce290d315442a78b4c80af1514197805689bb158426e41a996aa2cec5b08d8916ed015e02b8869035234d408f8efb1e4a35047aac615142135067508b5516762d845bb83e11a813d2e1f085e09e9302bc12a48e591ca23a42758b4e91cb13cc27388e49a6b15141f7866d05f2015c4348545080606a477d8ea109be284c5088a09140634d45034efb9fa22d9a0d4c5450c163bec25684a90cd6163439581a919193bee30585451ccd21a602b85450c0a396c25686690b1e16341f7810d023a047c014886b0c3621a2778c60316713a862998529166539b66e3832c9cd7371c014818921c1398657c903b15d9371e16e82df005135f61f08e4e922b14cc29489149a6b11441f0829a9a3714cc2948b8e991b40942134c7b85460952635c30d103931661868bcc88370c3c20d4c1b8cf20f842f0861506762c4a568c67d0d660b742c7866e93a3120c2a28f4a8a0f144475044fb8a1a3d22197c4831e950a6e2a6901b1ce108b611685f50bee17c456840578722015a03dc69d0535015e03d80570a0e13ec4e88af3065e2c2e5858c910bee2bda585c5f10bfa2bd2197c5450bde399c08e854f0ae20cba579cd1b0bee17c458949d18a8a1acc6108b0b0b5316a42fa85f715a516a65888603186513ee28385450d6616a427d833b15ea2be46108c6a89f716a4283807b0cf2151457989d11836185427d4c3183461caa27dcc9321da306427d865308a231a438585510c2e15ac64684df0d3237043628ef49837324464a861b1862323a4e8c0570c1615142138f871ccd250e755900a90bb0c344a145a98a0e01ec02b8af310ba0cec60d861516261b742d489d098370cec4fc485d95e6153c29486790ca61c2c42e8c1b0bc2186c1f08615186a30c46164c1b8a5219e43108ef91cfa17a438f854f1836185c62c84510add31666198c311855306e2a78545196a13ec63e847f207640b40ba8341065a2f6c3368ee907fe14444a9485d8a8a182c7708427089e15ac26f83ff080619a433681a90e562fc2283caf30a0e0c3c189885d0bee17c455d485d98b217f455c450780f62bcc42e850718360cec57a8c6b8c2a2bda60dcc7b0c2a19e460d85330ca61c2c69a8c6b0aa2139c2b64d359d560c4c4a04c7b99520c4c49f45079a6a185463d833b0a0d34d663d833b157232a418888dc99531514089850f0805325e02381e3012131ee33c8c7b0bc218541f08a4e98f7153c29486790626077c2b7891b08a2254a62cc1df12a5217602b807b15e615143058ee1084e113c42e8ff30c2a0c3c5e0485d90ba316419d830f0c2a2aea62cc54f0a5219e42b7485d8112182c62c833b10ba0cbe19784ac98b3153c29486790a8a194c18783130e16240c2b5811309be100a62acaf50c063062585c605161530c634c8dc10d8a0faa610c60519b901ee03d8a6e982f0c340ef893a977b0c3449d432f8a8a19a42c7858d206a0fba03dc391065e2c0c5798057177a) (ReplayFast.packedGroup 6 0x2b435080f905ae015c5fe82d50c0a16146a9888110f6224444d817508fa372430d87a5113223542c58e4d110d0b560d48a7f03520a6e30a8a808357185c52d41a9815a1a8407c8057035229d45668a5c835302b435080f905ae19f40d486051aa606ac2e641a99ff2015c05686a1035203e20d9c2d7022106a65669012815b02b453f80ad03520dc436e8a94835302b40d480f9114a161405681a901f20b5c649854f00ae317c61989dd196a1144088895509de237c5f441a980ae0b540d48b5f188e225462a8c1905ae3c3433b8585127e324427784510dba0b1417c8c6901ea154468281b28353015c4ee82d503521b6430282c5111a16145a38b530dd213840ba8f63034d06a602b89dd05aa06a459c8b4716ee114436e8d09058a23bc5a984ef053506a616b805713ba06a43198c0508a21b741628ec5096230ec39584df02ea34d2319c2d713ba11f476282f909621cac07a84df02ea35520d4c54f1e1a0b5c4ee8c5d12a611f427788df0dba1e641628bdb1dd231f2056c0ad05aa2bec50441a78f5e2b3a056c0ad034e2a0c36e8370834f02b454182d515f62cd41f086dd1a120b1458f88e9169e3bec2ad8555026618cc0d4886a815b02b41b886dd0dc2182c7f486150c3632ca056c057034e03e4056888515d509a6294901a815b11f433b81a701f20b5c2de867d0a9e185457e86050b0a173400f8021015a02c443e885f1ff61f1c4d8856107c23a3c71d82691cd12bf616b8111186a255c1f08fb50f4a1e4c229c4531acd069e16a80570dba34241628afb10d2069c2ad8b49165e2cfc58c88e30c6621ac1f081330353347472741a790d21acc23e8615034e23c45aa8b27194e06a257dc2d71d8a30c417c4aeb8c2a31842c2c2d70b7a161430286e9103212bc0c4904495af11041fa41ab83560be2494c929183d2b362a7847d0a620b5c27688d50f4a202460f8f19125305d41a08f3891ab1e4c46a48df88fa1e442858e0909352356229849c8c333be429045bd8236088c17d445381ea0be216ac05705c203e436e85bd08a60cec16a8af515be2ae42a782c51a122ba46f688dc85ab114c19d82d500ae0b8407c86dd0b7a0b14684861911aa2abc56b8ad50a9e0f8423f8ca71ce1186630c83e108fa153c30a8fb50f4a1c7c4948abb11be3ba457549298d66069e0d38c208c332acc5728ad111b1114e16a805705c203e436e837117fa16f433e8619159a1b741b886790c42193c2f487970f5e1e4c57d886b08a624a4623445395f621ac33c85e90f26193c3d786210f2e1b74162837108a624a649484b095f719e43108ef90dba0b140ba8afb188e40ec61d4afb82ea19e43108ef9183e19e432787af0dba0b1457d8453992231a422884528d331e943c98ebc8c330b5402b82e101f21b741b88bfd0b7a19e42fa86210c9e3be43cb87af058a1a6443586190c2a2c3a30ccfdd0c311a660ba8afd0d322d161f08bd88d3336b430d869918892bf636e82c502ea372457d861995fa36b434c861895fb138423d868f0aa212f430d861507423eec6474afb8dba0b143028a6309c22b3e2a890768c33186c63342d580ae0b8407c86dd06e22ff42de86dd06e219f430c8c05172a3064567869106760b54566c5ef045a372c0d3c1a710d50b562a786791fde18841a08ef9183e05d485582d48c331b741b886191b62185457e46198dba0dc443581751b6219e457d861906762b0c5568acd158d2bee33c8c551de23fdc2fb8acd983e11f434882cd1de62b3230cc6190cf2194c3848afa961f3d2c6244afd8c3630b2494c4df058a145457e892908fa127407f893512a615347ae4929974a30ec494847f0a9a3ba257ecc05172a304c7e2891a95f7178460f83e10c36300a16ac6790a9e0b543628ef509be333a16ac2d5161d2236446857095b30e5423645bd81f216f44358ad90c2a03e436e85bd10d62b6477e8c9c95b332846d686990c2e326a435c6050db2354c405c66107d516f607c805702ea1b741b885bd17fa2bf4405886b0676186c6d88afa90d705d44358c17177121ae33c86530e1217a43c986dd08fa3a042908555181a1a6c6ad909b10d5202e5fe867915b20cec329870910152bf636e8679189e321457e847d0676194c38485210aaa31bc6ad902290d711f4740849d01fe245a405cc4117fe3a0430a847f18a230e436c82c485ab0dd478090d0836714c43b1418188920fca07cc0f9141203e40c0886f0cfa3c9430286e9034e17320c3c58b1cd506060c380f900ae282c5fe81b31016060416a83e11fc10b5630a8b3a830318143708a0307c2436a082c2d503020412405c057165e218c1f0854f168a2d2472d86050dd20e541c181751b8e3e2c5ec832b0e120d044058f1883672d1c4358b391b1211f42768c0916ee11442b586170f5e2dcc3c8850b0b16127475e8fe5183e03d41ba86cd02ea11b464b81b2981313b430286e10dd2436c0ba8c1f0f4a142c3c987af1a263af256ec0ff1acd1ba63028d53161e0b7416f8db288131a7456e40f9830e03e453c85a900ae2ff4604833b15c62c045698b1107c2306c7da86050dc2186c3d38b0d0dd237041ba8f070811302602b8bfd1812314c7eb84df08fa19e42d486530e123ffc02b8bfd0b52194c3848c231e423a3c0ba8c5b0a9630548744fd7a00e328a629cc0900ae2ff433c85a90ca6)) (q (ReplayFast.packedGroup 6 0x1e402b8a7a810f021c03c8a7e810f3c0c2c185f30cea01e402b81950ab6126457d852505a2021c132826d15ce2eb45a78c0d04261a44166852d07c217a4744826708f230e42a285a284db160c2f986750d1e11fc2aa8e8f166a2e441668e8917fa2254186891684cb0994573833b169d09962c1867508fe15541368b3504ca0f8444a8afd05a909b623f86b906762b2455a83e111ce1ef2132c6b90be62a8459a8b4307c20de428f826d0f4a1ffc38e82651a650b4636e867b062e18441758dcb0a4e0b42292c5830be619d45ac8aef18c62ee413882130d1e0b3429286b50e6a2ff2292c5270a8a15ec744449980f21acc2a3888d0a4a01e42a386b3111a2bec1758499062e0654168852b0c3e2eb45a78c39112a0c34498461f80f2151c359888d15f60bac24c8317032a0b44295855b00ae155430f82130ea2225457e86151796277c4a447518c2a314230fc07915f6282a168c5830be619d4168861518e10b463108ef90d1e11fc2aa90291d123f4429082d1059a187c82944998b0617cc5ac8aef18c62ee4109868f059a1ad424c8c410e6b22545de44998b0619d423d85e30f6e1d44699849905e51ad616686750bd23a24474857b88f63102175caff141509c65ac833b15dd052e347847f0aaa34bc36b40b58dba15ea03ccf03016a1b7433d80570d6601e457d82710cf2052c6448c750a5223bc475414b8d66015c05a807915f609c436e867b0d6a0bac44a867902962eec186893c85d719ec36e86b50cf221f40a582ea8d6b17bc7488aca82971acc2f08f4b0c2a179c0a58c0f15ea31da175cc6515e2310c2fb909903be24f2138cf6d16b6077c1754079816a015c35a855b00f214a413889dd177e22547d8427180ae02d435a855b00f214a413888950e6a225403c86b312822bd468d830d1229250603c8529143e225403c85291282084c18688d89283154444a8afd00f214a417086151282277e09982271c8923a6166867511ce192e23c85a284e3015c05a86b50ab601e40b6c5290a62295203cc6dd0cf605b42a288951b9617bc13890e700f22ecc186893480f3153c33a86211df2193c403879908fe40ec73888e902ea052c121864b00f223747748ab884e319d433d86dd02da15146e585ef112a1acc2c182710c2a3d2c2f0814b13be2bd4489830d1719277e49b830d176909c60b6889504e21cd65d5830d125d09c633a867b0dba05b42a28dcb0bde187417b86e70c9e1ebc44a82e10d66154430a873515ea021c5228227210634cc72f840507fa17ac2b5827109d2236239acbc1061a25020b6c6dd0cf605b439a88ef8bde3a44612473582da19d432785e90f32201c3c9873511d630ec56e81df126923ae32788070a9e2b3c1a086211df21b7481d88e902ea409c777473598d22efc623868f0aa240b4270847b213905b633a86b30be6160c0b68af50e6a3d2c2f0861b029636c460847358cea17cc30e86e70e6a2b9461b905f18151cd65228a5506f213847d5416d8cea17cc2f485830e6a18542f0814b187a2ed423e816c8e6b160c33a8a630c2a312439a8bc0912b151444a48e7859a1a5c3914735859a1a5c80646b58cea02d436e867b00ae1acc57d855b10d2277c2a28dcb0bde1ad457a8ea10c9e1e6447588ef0c361cd45ae46b58cf61b744ef85451b961ad4308852910d62bf447349df8cea1acc43d86b515ea190432785e90f321e4c57b88ef1a122c92477c6750b063d2c2f0814b16611ad633a84070c9e18843cc8ef90d6a23ae5af81df16491ad633a85830c2a2d845aa847f029636ea05acf0301690ba66858354816b015c05a8afb1eda0ba40ef86b305d60cec55b830d11b50bae5a88b6d164223ac23f8ee90f32142c6dd861507c22dbc57a8b3685d32d6c19d8af0816b015c2ad89df15f602d447781df0b062bf4582833b05d6021c59982e913de153c35a868f08fe1c4445a89e70f323ba2599c54f16662b141f082271cbd2cce2a782271c8a397c1f08aad0266234a175cafd05d52c1657e854f160a021c575ca0315d635f2587ccf70dad2bf668e814900460b7c87040b593be2bec05a88ef83be1ae4477833b15720c3446e48ef8a9e2d4c59288ef0e3e13a43d8856c816b277c57d855b00ae153c2b881df0d66151c44680b505d72bf41758b058c2a284a57ec54f15fa0cec1138e4513de22d409989e695fb153c1138e4515d722dc4ff8133140d22566d4865f112902d60a4812f03c6008c16f80b3016a3f0a567d02d1e1e2eca4efcafb15d618545678a0906761cd44ef4af7969a2d0459984e120912bd62a3888c95d72d7c19d8af491cf2d3458e88e70a1a13a47284acf96c20cec57b414b8a52188477c864f100e1a3c816903b02960d040ba8fc693630f8413349538a5213a44008e70927f153c294832b06620d040ba8fef0c8e39fa474d03b207240b246fc4511a41226e1088ec4880f101c2f885f70be62c1244cce8b207501e61098078912b044c28884aa9123153c2a8892e911b181c66e48818d66350c870487d8a6214a4621487b8a6214a45a0486b871632a23e3d0d5097d117622e8fd48d331a647f946e9a0d217a2320cacb184918ce320815507a5161633a903e86e3135c26c844b0ac10b5658f8b4f11d204cc2aa8e4e835311ec6d340f98c163e4a02bc0570c163fa40d48a7f015b186c53e40578352) (q (ReplayFast.packedGroup 6 0x17a42a285291dba225c5e18b7f00520e141f7811310b909c65948b570d2e2d8c2a6847f0e221e6477481df11e50416178810504e201e47c7427184e20bc408281df083509c6082807904e20bc41768eab18b2252a176c2f1020a01e4580833b04e2321c02b867f0a8a1784639847f179a1a5c2c18675059a3a2476e830d05d91c4e34e866f0b23164477240658c0e0e2c03242ed90d6252a171c47f0ca640a438483411f9e1482138c2f1020a0204138831303be251a138c27101020bc408290a1219614ac32590cc84e3020417881050d0a160c2f9867514ae09c4537852b08fa434a138c2e10d720b8c176827108fa3642178c2f1020a282a178c2f1020a04442f6c8c506222882291c37516110c261c283ee85e3041403c81dd16d5090e81884be83bb13ec0404105820a17b429483090e26139c27984ed03ba153c1218ae911ba3aac56f42438d0a19d4300821306763fbc2f4865306821c74384832d02ea148432486a50b410776082871309da13cc18485ed0a52192c0ee88d11d5642320eec54f0be613cc27385290cea090c2ad88d71952044c435837503ba0e0456283f702ea0f847a5852305e2390a325c6750c951c4e1848105203e0c242f6810506f61c3e29485f30a9e19d419d8cce8e0f0c4c468407b91c6203c33f854509062fdc1ff811d0702186c03d88ec8613041418481df0dd727fc374c311116d1ad618888f085ab2cfc597847f05a91a361688b168c971a948574611862223622f6c1050612179e7ba8a0886f70c3c4f3430789ce3dcc59f424389ce13b456a414b9b461f9a082c30900f202041bd81050cfe120c29485450c3e19d42a7814b060e05d41218213067617a432987090bce39fa121c54f0c3e2c4455e85830d2217b4121832b06821b5c403850b17b20f843ca8ad28bdb185458990b115a60f845fc8bd8860f187c33a832d11020d04341869d1fde0cec8438b10829719fc241854f0c3e2de45948691060e05d42f6824306560d0436b88070a162f641f0814a8bdb2de430a85ed16f61f3c8588709168a2cf2183cb7911021a7484b414b8f2a2cf2082c37b0a5202042a280790c3e0c2433a830702ea052c0828c7f176e2bb42c182cd0d22084c19d85e90c963a220a5c52916ae052c81d83410f4e0cac37582430bd90c1e2a785290c3e19d419683310682090c7df880710121f2432785ed06762c4455e8aed0b0611fc18345ed96f2160c2f6861507c218445bd41058a52187c23f81048c2342c459e45e78c92416a1bdc08100f20c241bd894316c50dee04080790c3e0c2457c8c9318da2d8c109833b1786160c2a2867f0cea23a42f486151dba0b4464a430989f602041bd83088bc317bc2e684068af717cc17f45239a660f843db8ef90a45147e27c8bf688a73aac63f437b959a044450f831111850c260408111010f286c18888be810301e402b808119322c1c62b8cab0a6217dc33b808705960b5c5b88bd506761a44645847d1f7a1782043c05700f2020462b867719562c1c2fb8c990a62322c23e808716e20cec2f485e10bce0c1c5ea40878a9e14c4088894f0d6a2f52040c07901022c042298b6b0676328c2c1861f0af619d47ed8fc90bd20c1c5e6408188a601e42bd867501022aa45888583010e196455e8af908fa0c1c3d290b30c2a0f8458982d115a5021e03c853115f211f42a7808702ea307c3d28abd060f0b343488722810f0cb455e8341059a1a446a88f0e810315ec22980870cb20b2c29880790c3e19d4183833b0426199438982f301fe400c10986750a620cec30e86e70cca1c4c1798491032a160c24c8e890d221a345e180810bd61782183c53100f219d45bc8b290b061a445b1847d0a9e1c8c3d2851f0c2a0f845bd82d11679021e2bd853108a601e430f8675010e2de4649833b0a9e193c31088071df2307c0ba832d1eb22f72043c58300f2187c2988675032a021c19d82130cca188430e86e90e263be4373861b0102090c49f8bc3059a1a4485e82f28103084c33a8531067618743738d3306f6199438790af1eae09bc30a80bf01021c1c38d85dc810f160c29880790c3e19d402b819516522d8c348847d0a9e1eb40ba8c1f010e18443d283410e460cac18383090c3618541218ecd16ea2dec7d683e1167a0b4432a8d311b1e133470747ad8662090c7d6861507c22dec59e87a38dc21d4630390908e6b0ed41e746e98a6219d47a5849904262d8a229c45300f22a0a229c57b05ae0444298807908a6324c5ee89550a9e1ad627786b50f5a15b235ac54f0a6239f477c89291e1d114e03c857b05ae044429886810d6a0f94108872b02ea307c3d2871d0f263bfc2298615123e0b444ab46b580f229e234cc4890b2238ca30fc6010be62c42308c5310a9e307c3d18f0e8af701e453042d18dc20b42292c30f16a10dde5e5830f16d1099623e88d4826b174c53e41058cea04142c18b1119260cec44c4105820a0cec7308525157904162f4865311ce1c2481d8bc2810f14c433a8b5716c621c44368b7916523dcc23d854d2076160c34b82650d32021c3d2837706f604d43c98723020a33fa292c8e70f49126633a86e885ff1a9c7438d7085d713c4271893085ab0f8417f42d18c0e3a42136c7970fcd09a623f854d08a20f8413442658d2e04cc13242678e3e12fa132c54d010f1f1c2904079810e) (ReplayFast.packedGroup 6 0x203c09486f2912b016c02c888d803a0054446489190c2224444a805b00b2007400a888d1e912256189889190c21a6c43a8891091a31aa448c01d002a41ac09548618d3621844378875061a141440e4861912221841888505101d224618783130a0a2042446c88d02e5128629c84a0911b077c09546f58dea1a9a442c6090dc20b0c31c48818722370243ec4b3110e2214270889c90f70a5465f45a38116168a032c54300c9141e36e850690e327144da486d8be63712435c60b17e100d605f80348fef18343fb44238cf24082210c4230d9a10823a1c5bf0e86377a434c0411e2915062a0805690cf19d46ca485f85820aec05c472985b60be2041c52f08fa03f424e87290105217642e8cb50bf630ca42ec5f10bea30d2401c8031b09216e14582890576096a40dc8bf06262812404c54f1e1d1ffe32f866101e5024606480908ffb16341c484ac8dcf0e7437347f78b1e0864257420d841a096a346d0e90d1a321a0c4c029031239b23f0c48906e51d560a080f287bb088c3aa435f848a09ba117c3dd045e0d7a2a0c6b30a811f3e1c4848507dd104630284ae87730754196426388220fca117c22f1f42098c1dc46f38de605740a98e028397072c07481448f93008c3fb47c786ce00a23dec2c305151ede342888a8f5b0fe401c47ab8cda0be23d3c6791f2d1e96156823a8eab3a4c38387548f3f0d94383475582160be239acd83095d1c8e257866b0b1a163c17d870f821600a2383c2d905b600a2373c389023e192a346c55118d9192e6de82fb05b200a2311ca1f0a9e28822a0c54117d9109604584248c3313b45be45e1912224ec2aa89308b7715442a78a6281cb0394073866e81031a1404045a38a8e1f82292c3490f3d13ee2a087fc892b13ac495449398c2255c2728c80892321dc43c448f861a233a240c4d90f56134a229c541071611947918403090a114c36281ad0851114e2a0857d035a3aa4210441b842627f21dbd01f14210dde51383111195068e2aa81a2860f0c3c54e42ff94360bb61878a0485c711ec53141dd89fe1cd20d1c47f1dcd041630c862081031a3c3488bb680f7079c02b40798a8a12aa02bc07b00ae020403c8c99020a0b5c0d1410580f6020402b8079193204140d1cf9116c9041603d808100ae01e464c8111178a0c444a2408180ae01ec5438057020a0b5c040807b03be09c2082c07b00ae04142948bbb0102041403d805705da0c3c4c7410585da015c082808100f6068c755827083470bb402b81050cfe15142f0808100f619cc0d182ff0a9a0b8c18381df03b90c1e55b833b16410bfe2928bae85db13ec08242df83fe3c42082c08100f6015c08282d594460b461878a0c84e307748678b2083bb0c3c31141a397760c3c5ad410580ae01ec0408111034604141888acd124d068e5d08acd177504165dd83111279020602b807b00f22c1c0828b71067619e42fb808119163d2c61490b11f35041616b81dc80f701e408282d700f6068c7c78b66834701ec08282df05ba0b2c33681a30a8a09c426f84ab07fe03d408e837505a20edc42d8cf485a3068c082866d0a8a09c426f84ab023a0ffc03d82d705ba0e04433427185a20b540d1854500f60414165866d219a160c2f9821304e20c3c240868521620bfc2eb8bca85ab01e403d810505ae2dac33681a30a8a17cc58082cb0b062f3444e82df05ba09c476e8b7f00520e141f781130b75068e16881a3010201ec08282cb05aa192c1878b9f092612541db42d585a2020403d90cc85a301ec08282d71415068e040807b020a0b2c0d190cd05a20c3c5cf852b17710b462c185f30cea084c19d830f215e194c30e86210bd22e7c35186fb0dce178c776849120f5068e040858300f6041416b8659059619d458f8b430d162d6485c847d0c2a36641bb837905a22cd203dc10505be0b74336807900f60b542a281a309be12ac1ff8113023a0bb427983811036371a176c8a519e9068e03d81a3203e068c16a854500f60414165866d0cea01e430f8bdd16220cec3488c930a52153c7f782710bd20c0c18686490e3e255425f845285ab01ec040901f0347041416b8a1100f70414165866d03460b5403d82ed060d0ede109833b0eaa34ca176c2ed1d561c1a183c07b03460c1c27684dc860f01ec0d1837b0e1e3dd203dc2d5060e068c08282d705be27fc755848f062213e403d430783be068c08282d70cb218543748b19163a2c9c86283e10d190bc62768a0485db15142c185f304e214a47ba42d585aa068c1bd86751eea14a485786a50e1d0b5608282d710d20b540d1855b141218541db90b113b2077c57e8aea85ab04140d182d70cb20b2c03c830710d23504178861505aa0b441db42d59a820b5458c8b1707c2431216ac5830cea0b5423e90c50e220f843cc880705da2cc21dbcb2703be1ad2178c87b0b0619d45a08b4d0c2a11ec5b085e505a21bec57b42eda13a3c3a138c6751c5d068e17682710102151408282cb0cda01e4178885f0c36068c58642f18a8a160c2f9867504260cec2d185e90a52250a176c10505ae01e443782710102151430d8b750347147c16f82dd0cd6047401483b703464392138c583020a0b2c33a807904e22af45768af90d2e153423f87110f323ba40ef88e084e301e433a810505960b5c2c180810cda09c42a285f305be0b74109833b0b46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38725c6c0c70c5e116a5bfc5b515fe347c85485d886df11241b74b7780ea382a3c1c7830e9621ea3c1c5bf087a3f3480b83a50dcb00446ef45db818e06d614f8aa081ab025c2db83e70e761b9406a85eb036a388a06ac62b05221e0c219843f1c4a38a42ed800503ee386415580d516ee37d22edc62b0b6e0a448398232856f18ac2db82b700ea01cc0058e191c26176c194873d855641c215bc29100aa1cf415b81f103ee09747698e18836b06d45be844f1a4e111c02f85b7049238641f38f690dee0fc42078e1f0fda0f0c6fa4b7d9c4a06047638e208aa7154c22d47c59c4a16cc148800108663faa000c00100161f125bcc077085a3faa44ed0811be91d3e70881591e6d060643d85b50c5a031c217874b0e9e3f343688d1f0752227422d835706ba15441fd8e23030238a222cc7770dfe116468f4b77a10a019a5bac5bf1e551ece21980c50c5a1ecc8404b73809604925b8c4c5099608223a0c0c50e82115a5b7c1ad07f92db66ec85bf1b251e2625c81e087fb011409543e987fa115c2f5878919f20fa222bc3fd08ad05f633e867f003205f25b3c6fd00d12d962718a6696c716dc2da8d808827104c1f8480f901e36725afc5310a6a258a5aec3bb09592d6e1c68afa95bb0e3456e48df8a66237a2b9c4510ae52d661bc8f9496a711ec271849c96a30e446718bf2969b0e441974b498a7a142465d4b4791d2201a59ec6610cd6171259ac6e119b12cc63308f3c8da71774369873a95ff38542ce8e1e95fb182c5ef4afb8c1612b24dcc109028213f40b9488f8a860e5c72a886a90ff17d429d864e90db0a241458fa91a152196847886c904b14d429889b8819b0a24066808e9037163c10c886a902b0cfc29a864e89eb19ec3408419916e3dfc46741e1903620940f08b3d102a2194356849709be077c0b48b0d029e1b0c3648ceb15fe00bc27a8b370832343405e90610dee3d7c59a8eeb0c711ab633d867f14c219fc26e867f0d02281227ac1e110362cf4412886502d233ac01784df03be053c34083d71bd613340628df120c215a437e86ad15f613d2432c4df161a194432b8370904b206c0ef887f167a219240acb3d09be19ec32b8afd104a2054447486590ca13b45984b45818a030c6da4b418e06171a59ec1eb1037058433d88cf10361a0445b481b8cfe1a0440d84ed118a040c0f388a6967307cc578c291046510661ea83d715e210646f34b378776374259acdd115fe0f5c6ec80d908ee22442078de2966716046ac4b318cf61a045ab867b0cfe30fc08189c2914b2c3457e86510cae229405c4b258d861b242228636961b194432b81c9038a135a4dfc9bf01fe2652584c145160b008c11d4aff8ca2195c1d884d3088a0f5a57ec6510cae016c02f84d895ef1b0c3648aef88c618da0f0c67d0cf61b240f0887f14da299c27685d714ca29ac4e0c4711ff9078633e8aef15ee13b42788afd03c2231c2e989c111912bf6577867d0d022bf40818a0d1382174c5074afd8cfa25ac2e989c112d92bee505810312d107860f0867d14f6270409a4af9826a29ea57bcaef0cf61a0450a80ff0206233c0ef89729383194432a89c095e3033c06483d695df19f432a86510cf619fc52c8a610ba6296c4e0c3b50b8921fe33f8a5290cb19fc34089c1169e040c61c48258cfe1a0443f8825020621924a4c0c712912bae1568f2d0472081c762436f86de0fe2072c0e500510d7e19b835e95d3331c7c04ae785b23b12444c60d043e22221dcc543072e0ffa0e7c1cf0771255e4ab906295cb1a242a68ede84871a3c12186d681231b34143403d807a024256fc47f1ad12b7630584a895ab104c0228cd6959f15141f74acb86020a7411a4ac5846a3f2c7954aa1887a3daa54ec0bd00cd277e2a1840293bb19dc29c864e8e87387c70b8e21087a07cc1ac87428ba327145458a970ba22a4220dca8b083628524e2c9c51512175454249c58ba6175c54749b58046048a4c7c0e50245255e83382b292ab0d7421a83a4929f142478d4949852a3cec43d4947851e0ae24a1c0410456089430684ac928308141548238927f092c02080a91ecd24f601f8ec09263111c1b68256925716dc6f0873b0da61762494c3670301249e3048284923f03840a442e98a4a0ba443c46db8a9a332222bc42d08ad140636d8500922f1c1c014810705f1245629e84710dbe224a485c47b09c63e7424e48f18232143c20048ef8cc23b12476c543085123ae24584d891d30ce432748e7a186283a471c04f0f8d23863d786290ad5237630485cc91b317ec52648d78be217d452748d1995617fc61948a58fe6110c269424f849e015a44ec0c71bad2256028906c849707f411c4183860a060a06ac0d500b207541254891886a0d741d147b5880a1ed23bdc1bf0ef5221e1c8860d1b81218e4318895105921d64488842902b210c27984e709be221c44e881490df14cc32740b1816221bc3508874913b151448548238a6214d441148998a663d7244bc17b207522561878830912315442b8487580be01742e4869e90232044421486f8162218e42188110ae2215240ec391103120462a8883c901f0c0c1808e48816302c434d880f102221bc43a830d10c62072408c80f105a02c418783131022218e27e8eb11a5921867568ec8901f1a6c421805b00b2007400a8861112221bc43184ed112a) (ReplayFast.packedGroup 6 0x38440118cf119de06fc0db8e291c26079407785c1047503a67d29017027e1dcc6ea405580aa03b470d82a705460a9470e8e191c2e04f439980e90b660c046ea40e9827a1ccc02a80ed1c360a9470b82a71c3a0a8c70c80e91c420c0439c40e980aa03b470d80e9054e387407580b7004a095c7688bc0827b03a4709805501da386c1538e1d0546386418f82a51c2e07dc05b8743004a3f9c12685eb125503b607680eb004633c4677815f1c2e04f471085c1047904f60748e1300aa057c70b82ad1c3a04f403980431bea014421e89490daa389474c8e2882bf04f402a80e91c2601cc3a1815f1c5210fc04e86d316ee38641558ecb1c39057e0af84330aa610f42e18e251c4e38842d983bb0786387c6fa8e2b0c561fb45d686fe82bf1b4c09e815f1c3a0dfc09e80e91c2601cc3a18055016e00940c28e210b7e3b2a0c2c4cd04ae16cc7f5415f8da60adc715413d80aa02dc05480e91c261d0c04b809f0372387402182ad1bea385c06a8aa11c41035610380c781aa38aa02ac01d040e031c05c80551c46036409e8e1b16fa38aa04ec5b71c55015621c801d040e031c05c80bb065a38743ac8e1700aa03a4709807301d61d0c06e815f1c420274768834d1c520c5c0dd8f5b0309027621c801d040e031c05c80bb065a38743ac8e1701d2384c3a180dd013a15920afc7591c2e16fc00e8207018e02e405d87591c2e1d0c21a80430aba37d204ec05500e606ec04e8725069a0c5c0c240c78eb2385c1e280c71c3210ac02a80e91c2601cc3a186e51c42112c2238e291c4606ec28d87f90bd6430437b815f07d91b963ac8e17078a031c70c81f7085603a470987431bbe16fc39d8b770ef206ec38d8e2906ba112471143c5865a38740218df501860f12063c42b0eb2385c0748e130e86031c0dd8e290896010c7108f6b1be9031e21587591c2e01540748e1300e61d0c3d08fd31e8a3f3406384471c4216fc372871b88560e92063c0e91c2601cc3a1842b0eb2385c02a809d0e4a3f4c7e680dd0046388c12d8317030a38a42258e210b7e031a1f6c42b07da0d741ad8e211c3e0efc1de8df50e364202495c3f91c450cb600e8207065a02ec06280b91c4a11145e04785899a2f0211bc785046d170e07580e9087e10f421c8e291c42388c7688930865b03a470981b906821d6470b805501d61d0c0128023065a38640fb831f0b8609342f58e231d522f022e1c0730e863f9c825843d087238841a3cec71c450cb6196825a83f31e840fc83468b8317042e1866e90f71d3415c47438e860a343acc02304711d0e70b82911c360a745ca471b82c6389a0bfc5b7053e08cc39d86d102fd037e14f84bb0b7e037a2efc433087a389412c8e20800f1cec7b487790dee0e9400380688b5f06f40cb42939e8a3752062c0c506fd081e1bf82071c2e07140e181c71c22384c70e830b0bbe16bc1498eb5000a2d9a38ccd4704b51b4e061837e85730a5415c45af838a070c70885af1c25081e0218df50bbe081a355c04302ae37d2199c4311129081e35581c71c3a070c7098207040a3864199831f03b222ea355c0b30471177e0e285ab82ae38422a9c43d08662fe471043cd89760ea21bfc0431be90ae631582b8862b0eec70f40d580be02e412482ad054e386470b8e1b00ea07dc2db80c301aa37920bfc29f0856112c22184471c52389471180c50aa62de20a8c0d71c3504f606b817e81a310bc0188bbd0e021b4437b8f5f018a18a42da845b1a4a3f0471184490aa238a2063c35d0749010e71580d11c420f347138043018e387435281511c2212e41818a2b1e062872068c1510086031c70e8e2b1c220dfc71483cd0896389c06883030629034602180d103921c0c70d83cd1c4e031c70e87190e961d647c281c9037a0c0c0ad887b027a38942598b7e862b056c18a437f8086031c0aac6d51c39010e70b8e2b01a20dfc70d85ab02aa3d9c70a804315fe24ac3148743078638922d5ce2b0b6e0a7c0a7817102d2389c70883050b5608d21bfce2b0b6e0a7c31583cd1c4e0dfc0b48e110d4a0c14369823486ff0dfc7108e2b0c561d741df8e1515fe24aa2d5c7370d560c521bfce2b079a389c1488bbb0b7238941e48e1f06fe05a470884b9060a2b121bfce2b079a389c5dd8e250792387c1ac85b9052203447b3875d0056385457f81f306fd031e0638e2a878b0d3c70d40c7878a03447b381711c4e16ac70882ad00b2031c3528e2109722eec71287f307923d1c125823f15fe0a8428e8c78878b0ab46f440c780b203440e382ad0172110c7128629089638a4215834f1c36031c1e286a50ad2116c3c5871b0bbe1f4c2d98d3d077e2bfa5fcc3c11c490f161e28e26902f02dc05986d50acb1594714400d837a014c185800b1fa6402480b800d046d002e004800b102d1e0e15687831c2d2fc614682a5054e385c70e81f70616037e11b8f5101bd2fb61de8e2697d33e9c2b14bdf828a38424abc28f04be255a5eec5b307512f662668e28978b10cc712400f801e004409c8f5104651dde3ba87771d6a3d1409c800d04652dfe2bc8562879b0f141e68e211c4a2dfc7154bc18daa38a25dec0c500cd2dfe5dd8e270796387c1ac8171030218a470d815516fd2eee5dd83a109be113c1e74bbb808610bc2da8bbb075212e42d58e10977718a42da8777175b1ac43e94b95869e)) (q (ReplayFast.packedGroup 6 0x154c0764069818e010c6fa8005040e1c0c1d98e21018a38942208e2306ba347c3bc8701109e385401880d100d2057c00140c5818a03440aa40c7808637d410381851c2e02641528d4b1c2a031c0688e2104b2036c71240c7808637d41038003018e053c58440d1808637d401887f51c4611040688e24830b010c6fa8207053e05fc68580b91c32014c15383e71c3a3da437b81851c4210f42ae4185808637d48408067029e00cc02a8e1f077a05620bfc29f008637d410380b7085606142ae8e2104b2112c2238e251c52388c3148b7902fe06ec0e081f71c26387470c832904a607cc70a4185808637d400282070006031c0afc14f028905564278e14827f2f6470840ef80520d941b680ef1c3d04f612f82b481df115c71140df9c3618bc36984471c4608ec0fe82051c2a1d2470c40db813638a421880c51a96385401880db088e388c715862900ce1d043808e1f0da2116c2b48bec81b7035c1038dcc8137081c2258f8d089633c46778e1b0136095c5b8823c813703141ab836506da387c711842d0482386431683e88133081c7c640978da60014103900f2102053c0a2815880c32e34715400f889e1b4c3e2400b9c2206f43a740079c32062c70940038da6386c0628e25040e018402982591c42026c04c8e110b56000c25d8e2904c2017470b85b9060a001c11a40038b5638443698e1b018a3894103806100a60964710809b012e02640018e2904c2017470b85b9001e1ddc1d240038b5638443698e1b018a3894103806100a60964710809b0006002c1e6805d0b72385a001c7750ef23ad438080031d6d031e3698e1b018a3894103806100a60964710809b069e38740638e1700ba09845e040c78b72001c56540539bea1b4c70d80c51c4a026c0028207054a0a8c70b8e190b6e0f9c39d877900a6388468f8d39000e0d64259814f1c3e051c1e3815880a737d43698e1b054a385c2db82a31c320f9c7b486f7054e38740628e2500a601540a7806900660c5202ac005040e1e140a340539c221b4c70d82a51c2e16dc1518e1907ce3da437b87371d6a0a9c70e81570fba000e00180688017081c05d80c51c4a1b4c70d8259017238842208d1f06ba388a002c025000a38840298e13001610ac21d8435085e38a47118e2507e61194720400d8b7238aa005c0db001638a40778e1b01be0154708813d1c2e031c3a180051c4216fc0068b9481df0014710813d1c2e002c71480db003a010c3f98df50bb6389206dc0df027a385c0028e2100aa38443a180db0b7e003470e82a70556386c70c878307ce389439d877907562dd4711855f1c3d036e05b80df027a385c0058e29000a388402a8e1101ba025c06286d31c4a386c06d82a3027e386439085bf0525037e0028e2100aa384425c8e270966002c71485770ab5031e00e82070176031405c84451c49002e011800b1c2e07e40aa400b818e037c70d80051c4216fc07780551c2206fc25d874301ba06e4005900881df001471080551c22037415182a71c32387418580ef0ef5037e1bf86d300aa38443a181bf032d014e0c28e1700aa38440db80051c421d0c2df843d0462037c70d86d300a60c2c0af8e1c81bf08c405b80051c42061470b85bf00aa384410382a3054e386470e81f717e20c2c06f84b30972014c7148e27018a0792118c0051c42061470b85bf00aa38441188305037108c602a8e11030a385c1828053800a388421e80551c2206dc3a1807300a643043bc87a11e8a061470b85bf046d06e60028e2100aa384406e801d040e02ec06280b91c4a11142208e29086e388a0c2c023030a06e4369878d1c3506e611880551c22091c15482ad1c32387418181b8848f06145824231800a10f471041f9855a08e20f2c5630aea38920dcc0551c2201cc0db874300a607e20c2c175000a01543ff8b3d0b8a19a407940e988863892063c055060a3842002c00500aa384407480c682bf0a9c1558e1b1c321b4c5bb40e981d204f602a8e1100a6008c2d68941047238ac70d8e19055a18ac3698e1d037a34fc09cc74d128d03a60748df507862f12074c0551c22055c074809b210103a60748e25085a0d1a074c42b01ba027c02a8e110dee3e1409c80050782389c71584b71c52036c70d86ff0e9a026c15c40db80aa384400e82070f3a036c70e87030616385a063c3051c2d001602a8e1100a61d0c06e80050856112c22384431c52388c71281bf00ee031486090090da212dc71383bd1c3e38ac3148456800b01540638eb50dfa010c6fa80051c2e03a470d813b02b20ef43f68e1e82771b4c84040e9840e03a415285de800b010c6fa80c71d6a1bf43908f450e8603ac0028e1b013603a2002c743000a019a075c7e5000b001411840c780aa3844103813d1c3a057c04b809f037e38a40218df501d6385c09d81851a4e031a09dc0551c22037425984c102b204ea0c2c0e91c361d0c012820704ae16cc11a873b0c5a1b445f440eb855a03aa0afc0551c2203743558136827b0154708874301ba06f409b80431bea05641de83c11c3e38947158433006603140748e1b0c5e225431d885281db000412340e980aa3844029874301ba009407682a5054e0a8c70b8e1d1c3206f403a80e91fa6031471283c11c5616dc6ea8f4507861c846fa81590fb503be7a88dd481db00741038d7e81d7007410380b900aa) (ReplayFast.packedGroup 6 0xe4c200424d8cee2e4a125c38107fd052e0a586a6820b14bc0bd8104848f14dc863423b876a1a7424184d2846f183c6e54235867e17f42f441c1838233b2118c103094108561098d008413081c659861b1969081e30a8cb0840b1a7426c41fb867e01f429d8e8504e507e6301881483ef0e3440c41e58a860ffa0f1c7c91e4d07067f6857c837f162c71941bd89b2038424041bb859e0cd417941b989c2003a0dbc2270456182482a4197867e0ce4560419380be1e7a0c5c67719a1061600c80230249060e065809283030fe4210417f864222420bcc0e7200105ae256858d1919057e4ed821f012d0576071818c82b3032c0aac045011d031636680c519a60bea0a8c50502f10536294854f100214820a3c5b5097904fe0118017045104f6236866b05f504ee1bc8ec88273162c56c41378c8e14e45c94131876a392a06fc4b501be13c42798c3881df112469b40ed8a9a254a075c6c506a9037e25a80df18e503a62328ea481bf12d42778c3e81b7036c71f815d1c01036e0a981571bf5035606a894b125a138449c40d581aa0bac49240d589da2482068ceb90ac5031e14b8b76818b0e241ce84a70c9502ee19f860320b9027619f860300fa14ec7a9409b8716277a04bc60d089901863708bee8087197432f8be2802309141698343066e0c8a007c47b06f214dc24d400d839e3eda005c21d02420bea004c60f00ad001e067808c800b183c21240038de6056c0b18df88003000c00080d7052a386a001c001000610cc6934003801638440218df502ae0004006800b1c2206dc7098009000e385c0018e1b0176010c6fa8005001e38644ab8f2d1c29003e0f1818a801b00240038e17001a000405d80431bea01440078f82801b0014103807500e6386470983290325001e0218df5001638440ab8009001a1bdc7b48f8500163844000800503c6060c3bf8006801b000405d8043113900260008151000202ec0218df500a2002c7088e1d037a00247e990170e2e1bdc0068e17061603aa006c0431bea0034007c0311c2a07f400080a9047100360058e111c3a06f40218df500a2000405d8faf001338740058e11000202940218df5000a01d403b80091c32388c0068e1503fe238c70f800f0dee3e140ab87dc801f00040218df5013e349a006ce1d008637d40058e1102ae010c6fa8009001638440de800101760c0c09b8f4d20c5002e00080d701aa002c71084cd1c52130c71380431bea386c04b878b001a3894218856900c1003606c80008017386c0058e1705220354259800f0dee3d7c7b4800d046600441d3400f808637d400080bb000a081c3a2814480170014103814501aa00040548cf119de002c71084c909a23772005c14f000202ec05480431bea002c37b906304963852005cf5f01aa12cc0058e29000202a400785b3047d003e21d8f5f0751002e06a84b3000202a46788cef098e133c1048d27047610bc5ee400381ae00060218df5000a081c00180c71c42003c71280010016112c71481bf1c22026c04e80c51c4e15a43d9409d8002031c710800b089638a40df80db1c21026e00080c71c42002c2258e29037e38440218df5000a081c0a78163028e130c713400b8002003c71280c71c42017c04d8e170006010c6fa8207001638440de8e1d04923864316809d01a20c6a04ec0c71c42026c70b8001001638440de8e1d040e017c1248e19013a1bdc7b481828017002c06ac005040e053204ec0431bea04ec001400b813a387400580c71c42010c06a8df481b7003c712800b018e388400180431bea130c2668e271c5215a404b878b00c1027600080c71c4206f40e0813e8003002c001809b1c2e0a440218df50da6014406d8fd3013a16cc000409d8136385c04e884c81b7010c6fa8003001e3894807809f1c3e031c71083bd012d027e0198bbc801f031c7108003008637d436983c1012e38ac3a582b88017031c710805f0006026c70b8291008637d436982070856036c007800b02b238741248e19086638941dd8e1f0066418437b8e2b1ed216dc1f3400f818e38840078e2908622fe2007c0c71c4213045fc80431bea027c0638e210006026c70b842d1c46003c49840db818e38840028207029a133421f8e2881a30014103814f02622f7a062c16b028d026e062800301a2389431684330552386403a82ad1c3a0a3402e86d3008637d406d8e1503fa037c71080e91c52026c1da881681d3010c6fa8051000a0704199871700561e1c07740df830238aa068c0c5000603443158e2a81a30a341548e19055a387405b86d301a2037c3a3894681bf01d436980431bea01441038717038238a42bc856081a30aa470c80431bea1b4c21e8e210776034206dc03104be1cfa068ce1f0fda04e437f40c5818a031c71040c5818a389402e820703f5031e71580030da6010c6fa887b08b1031602e8003055e081c71580b9018a037c0c08e20818b38ac06283b31c4103160c0800281330a3c09e40039c36000c715406980622ef202ac1f300622ef410a86af0dfd000e00185b300aa385c04c80690b6a3882034c2a5008637d406d80e880ab16dc001405380621d5a001c053069e010c6fa805d1c2e016c0018e111c3a0a742d74053808637d410380c700d2385c2e4829f02fe342c05c8e1900a60a9c1f38e1d1ed21bdc840814f00aa38440ac81bd0616))) (q (q (ReplayFast.packedGroup 6 0x153c409463182f614bc310875f2021187e023822a8bbf037c39545db83d202e22e1c4830b6d17061f78565090e121410e82170051055e70681571ca516fe2948ae48b73013c3ea4185830a0bea06fc18d02ba04fc6624015802a037a22bc01508ad0a5600a829486130054184415f802a057a077c01501dd05e600a81788b2300542c845b7802a1c4a062c015018916d600a89da8b5f00547b045ad802a217a174c01505d1166e00a8916831300540c44597802a1c8a2bbc0150f8d0f7600a83dc8a4b00542924575802a1c1a2b8c0150dcd157600a864a88bb005422e4553802a371a2a6c0151cd9136e00a8afc894b00546d944a3802a370a124c0150491123600a87f288e700547754453802a136a205c0151d250ff600a8e948173005405c436d802a11ca014c01500510b1600a8e768553016c6b1428988f6138c46a42478aa6165c2cd82a8833314dc1bc828d0c8a191c3df8ec8815f091c7c040a58a9a340c0cc8eae80bf1a2c76c405d8c1e022c144405b81ea330a02cc01507fa00a473b801f870a079200ec01502361c3a00ac015003e1b74162883c802b005400f850d0962007a00ac0591cc6007c43a8059003e1b7400e80150a263bd433081e7024a0be202cc01f1a9a07ac4088570803f007c2d68854804311ec126401f90aa007c02d801f08a607ac421883909da114c0ef81eb1086208c02f805907ae113c251401f804202bc05284df0aba077c0f5848d0a0a210c4118839107a207c23d8689003e017406dc2c90163087c306873480bb19cc01082af00be01641618f990c0a209c41b87350c0608440fd401f83be207c3398021002a007c423805d10a20b0c4138229067e180417e80f5172501762eb86a70dea1fa407a836d198620d2010c0210b69016e0f5805b00b2223405888628043008406d884310aa16b422781df091a207c5af883909da128c1e38505107a1a2423d840b0ce6017c02e87af0f621fac46a86a70cd60b5c5988835109623a42e985ef095a211a251c05f00b601641ea817306ea03d475d40db81b62152010c8550042036e0f585ac8043016402f83d710aa008428285ac804316d42db884300b6016441e8021101a145c25183910716129441b82fd01b615dc22888508043215434485b706ea137c42181df0a1e2d7c41c85750df61e443f787af0d4e00841c68837166a21442a888988043008400a88470b5e0e7a2dbc05f00b20f4a2dac82d10aa0c4c406855d83d615722d7c5d710a21b843b745ad90620c44406431f8cda0c7a058c4fd01623a7a2b2c56505f516ae08f890f0cda2b3a2bbc6e11ee2005400f8577099e08a2082c339020915de00a801f0aee08922ccc60700c115ce2b982fa8aef3dc400a801f0fe23a8a2bac87d1cdd15ce3368f1a8ad33da437b87e48acb19b41f7455d80be016c4318df31e8d0a362ff828c8163046405845538b32353a246c50f0232123228dc5ff0b022182268c11f0f562b3a267c60917dd133629e8892899314bc47444c792fa2a8c19f89908987260419e8aa689830cdc19c8982897b1a1c3458a24896b143c229c119091a33cc33684b508a50c6e155831a896f2aac19f899688a7094c48b838108a512d616c8cf2894f182c1cb85431ccd12861c8850d1dea1b143638ce68937197432f850d17c50bae2aa82ea893314ec2c244958cea19dc62b445b80ea01c403b8e3888b3142429e840281bf39dc1f740d581be0352220ccad0c2a32aa21ccf3f087207f4020805908821d9c17c8b3d075e1c1a22bc3090801114e73b88f0889313b452f4441808208ac2c5894281d3183c074443d89c613b45324439909e1d9c0fe8941127e3cfc1df8b3d00820be4112822b0b4e0e3414381df0fc507260e4857c883b10746f3443786720cd44ca44358a6614ec4b4402d80ce00b401780008867138c24a44318cfe1ea2217c9730ba625b2072c059007e0392216c33512f110ae29d8910884b415c29c853713650fce0cc89dc87db0fb41f9890709c623ea1f9c4e509e22eda1f6c8f9173613ac5d443e9944228ac2768a1a879b198433585c6878b0f146148603160d0f1630085ff15a50eae30f8b070bee32aa1d4c48702450e9e1dc866910d50dfe287809a86db19d42fc88e8864b1d8428583250c9a39fa1b2c47d0de90d7e228863086bb13b46b1412b804a006c09543339d320cca1a3c48319d90cce2418e9719d903ee19989bf01fa03ec5a54333925a22cc08188f2865b19dc33c8a04864728dc2f98a3a86432f4c2f98bda816302c4732431f8cc2136218dc6610cb2199c3368718862f3e2419a833d13510c561878a1086170d0c816426d8d1211fc2a686a704da12f2184c109022e00a2123c5ff048d054634e8150860b17dc1af42eb8a5a2b7a16fc50908a5094e287825284f309e416f42e78a860c22117cf65045d059e0b3893c85730b0c493402d805a2a7215bc4f9198106b630487bc82b306b40ac42b580b221a2154c6771b310a9e29589b0854b17fc24c42a38a6a0b9a0d1c68f03450a7e2958c1e8123089c11581ff01210a760658de6852f032c75f429580963c52149c4630c0a0ecc83f423f855a08fa146c53306f213b457441138a8a044c2878cba84e714cc2b942618dc20b1c3028d1084bf15441a18fee84b319f46c641b78c120b0c0db87bc81a307240684253822e) (ReplayFast.packedGroup 6 0xb640c244758f4619021e6c0bb079a11c431d8475109e1bcc39144759d8a2cf41d98722879b10341e683238c7602ec38b86e106aa3cb437986730c421d7c22784750a4a17241da843d1a420c8c3fa801113e51c5e37083551d8a19843358aeb0b8d0f363d1840d017619cc15783cd04221c5c52681fb13f11c5e33983cd109e1bcc2398311057e21dc3808211055e187417b8717116a0c1445d4717879a213c3798732879b0afc3408ec50cda199c3308ddd07990c8e345867306220c8c45d4701869621e2191c7370fba0d04191440d8e021e8c51389e70bee0cfc50c807d0ce6193c32987af0dda1c5c284840c8e2f1a9451086231e391c0605d87a30c82289c4f38a1914360cfc33986530df61c0410887168f1b0cfc33986530df61bf650c86fd0e2f0a94511470185fa3b1407a8b3d16a60ed450e46fd84220bf450c8a23144203d45ac46df867e0ce454d440d905a103222dc9990a66267a206c4710dbe1c5c29e81c9129e3c4c73d42a786960d24231863a84c7040c19e85e90e723bb43e540bb8b660a9c54f89c90526396c603826306ea0e5404a81e3044a41340f8845b0176103437e8701061e262a380c53b061e2cba37ec5390a6e0c3c4c4440d881a2e2c29d899a881b14e429b899887bf26bc3c640bb862a165431280ba82631a7409840bb8bb21f042068673061e28444ad882b1406281403e80bb00020f7c07b81010b6110364ae89ff1436204c50c42a7881a0a9a357c8250d5e312a206c37b0dfa1034187895b0a76280a37ec30f12b614e429a8a050a12282a206c6fd00ca21c21bdc95d0a7214d429d8a1b144228642848064854f0a9c380837b0bee407a153c2a7062b279c18789e485db256419e89e4846308c4513406588ce0e2c3d08064854f1a9442186e9107a210c3d182a70a1e0b4601e883d044e19cc168830f1422256c501807d0ca638c4377859d081a0f8450442a785da0c541878a0d14060a9c50448438f46289c378c6a504631f14339883d0bd21e4c38e82270462286c287803d12ba27fc5118a19042601f4718403d8de200f2118c2311bfa268477f8998846327fc5118a1906f208c241ec33b067e256a41cc33b067e261241bc6890d162ec241ac9f7067e25b21a8c35103110a1e14382849063086c162482d81ea0682218c60f08611ad6416830f0d6920b65938827862624122e1c67f0b85208e29d852f171d207e3e286e9861e1ba240bc6d505f11f167be89fe8eaf0a841ba875705f9130e26187c5067e264a409c07d02060002408ca270bee279a406cd4f031611ec0818b1a892302cc1a58490901314e48524801909e18e23fcc33f0676261a3faca7f147625bc1928a748fe70ce419b89588fdb28444f28a011b3e282a3eec1e90a491f6e18888c68fab18143ac4387870e2bea3a5c74b1c951ece3d985d50f8f235c54947b38f6632bc2fa8c2c8f8b0b8419d84c28f7f0cf443f47bd8a62189a2bfc47b09c61ef46a7857f1fc51ef633990d28f6717c42fd8c2a8f532cec50883e116c11e8676383ce8f3f296c2ea8a5e8f3b1e7452984eb117d1e7627184f111811e36520853b12c5051e5408a5f151e29ac0a389708f17283c2ea8a128e7711242ea873b14f911262248a80827b11b409e87878b1a163c36a40a78166029c16447859192175446647838f06175453e853114b51e0e540853114bd1dfe3bf85d50be22a323bfce7513f51dee05480b708ed1c3e387846c8ef3036423b46f5945e0cdc4f644a9802e0e7437a84a88eef1b541f746f58ffa19f425686690cc6197437a422f845e00e226bc10d159d0dc627c837109ad1dd625285b509591d661c8850f0eb10dc60ea83708ee7075c39246bd8d7a0f8c66c476188ce18148454287a0b20a1a3acc7fd095a19a42c78456895312a4257839d0b691d5e07a818a894f1ff41cb84a7095a163c184474f937200a201ec095007a0f623a5c43907a91ce619e81030499051e2a88146826b04d47b68a7a826b04d42a887388e9313b452c47478ba604d439dc4ed14b51b4e39d86d314f51d06013801b04511cfe35086730ba61d04217873f168e28e2132c26514e11d1633985d3026a1d0451c89f714e61a1419b86468e8709c42e98a0f062623223a0c5d30c0227da22fc4f90762117a39fc135205a1ce239dc5d3026a14cc52547398ba629a2390c72106760cd44f447379f3e1cce0ec84728e4b1b8423986388e47076c239472194020cdc4f2471b89e6139c46047198cfe19bc36084aa8e2f1b7c266422f87c608ba389c39307b200fc201470f88720f4a231c46308ea02e2383c673199d10f621e8a5309ce295a13bc27707a5117e1eb845f1ecd1b5609086d4870b0e6425583ff070a0c221ccc543090a0b14184839908051c0e29d88bc8c3f0a1430f828686470c8c51a864714651c068518a108dfb1b7c30390948deb0a541f746f387661722373c5f315251b9630181fa8dab043c01446278aa219cc31346d38a6614c460046a38bf6237a0a3c6a30d4a040c23d8cff0f1e1e5c0a3462791c2189c32746d18aa22c3a357c8250a722732229c4531d891aae2f88a86891312242db40e381c60492192c339068620242a7817b064a201a0ddc6730f6e17a40c58eed0b3a06ea326c1c71e5e07ba0e0c4830a7a07021a3c4f7068d07066bb84f70381192e19f88668c8f)) (q (ReplayFast.packedGroup 6 0x17540cf85310a72273a0cfcc4d0a6a26ea0a3c4d7028e00444e486d2828f051c0cf89610a5a259a0cfc53b0a5e29120a3c147002208b426b819f0e6e19cc3108ef90e66175417581870e7d0bae50e8a1f14320bac513419f8022051c116844f0ce6130c2558aa71676264c3d4819e8e87175439fc61517ad1cde7aa833d067618544bf4733861e3d52392c4ed09c62d3a391c83912ed098e33986530df62034081826306ea2d4c10882a117611c5e38b830f14251c5e8178b26828f135c0a3860d16a2119438185d507be1c547aa857f030e239a2bfc30f0d0a257450e8a1b067a15fa38ac5f111b11c0e00884ab14251bf619c8630828f004426b8147030e1b4e3c586bb205d051e26b860d0022051c44387591efe1e2a11cc33d1349051e00884d7047227240a346bb8baa239a11cc01109ae1dec11c81478f16051c2ea90c2828f00440a3878a847318343fb858b0471135e26b85410b7b00443508d168b2f135c2a0c5d72175135e00886a11a2e12ae008902e89532da42738b5488eb11d44de853518a111d6298853913a508e611c8b5d0b9109de498827688bf13e465e445387222b8220ac38b08510d261c9804b0805092e28784ab0a1e092c184432388ce26da177c4ed09ce30ea176c21d022a3312168c2d708a6330a008c885002104d62e9813484fb119c56e838d03ee1dbc13e858d030104d64648311144902ee34388368023004409a80bb058f18142a2881d072212a433484d70b6902ee00881e7026a004430280bb054e16f42cb821b0eea00941ee42bf91fe13c45cf40bb826a19f400886050a8202ec19142a78cd60b6416d8295894a206209ac011026a02ec0ef863b0e8508c64638311144504d600881e7026a004405d80570dc208c43a886d305dd08c605d874284530fc42af83d4826b077c008c011026a089630289c0826b02ec00881eb08ea0c4446385d31191018e15f830f08290046352801100c60e44570881d0b1e19ac33486050ffa205c1128253103d004603180bb00220bb425a88350d7a174c3ed40118176018c3708751033619fc35080110d6604d416b84b519860f94090810f1e0a08a439584910656009c0788349054e0a5423182c708e6117c34f413584620b4428786e8802319cc05d80630dc21d440cd86410cca1c5409a84f905a212d423a83111176232c00888b485a31904118830f05a22792118c6410462279a1bdca7f09da2972031c06306f61b8435980bb0d76096612c87610a911af64ae833f13cd018e35e87a301761bf40318703061e1c1e837895a8e0720e44f346fd906a174c4fa833f12d51af63d180bb06f61af40318475061e1bd650786f18c36284235ec9ad017619cc32085e90e3a1af418786f10ba6186c54346f1941e2a145258a5b151a0f941088efe8d7b19044d68a2713ce286c4ae878d0de10bb641e82ec8bbf0f9416b85de86f71a941bd46bb8e8e1d2457c437b81761e8c1bd832300c7098430287350446086c3ba80250b363d9c03183f78a920182031c66300c620641fb83c70d790c8e1918475944a186c513437b81762be43d189ad0c820dec2a7870708ea1d1435d437b94e6174c53842ef86f60bba09acaf9026a1c1c23a873f0d771fcc51b4475879a0d0c22dc95f067e27a20a8c5451d56116a05dc0bb02a211d431dc11f09a2184617c85db87260e042ba448189020cdc19a8a9889032aac19d8b1488eb10d405d445b8d3a0ed427c8483037a147a21ac1df103d054605d81e702a106ee0dd8b910a6e2e7a0ddc5330a622e2a0a8c7a317fa06ea0a1c14302a106ee05d81e70375103633682db0901046e76282fd023615d200ec01d05f50a4e0ea81d109a906ee05d81bb0c0a0a4c3b941bb8176015c0dd81df06f70f3437a831106f623121e6c9e7066e285a0ddc0bb0f4606ec02b81df05df190433986530df60bbc18888c5117e0dee45a88bb1b3e232a177ca270dfa286a0ddc7a30176015c32086a50646289c50b8a1b143227fc51181bb05de0a921a5c575003a0be2191c30f0fda281215fc45b0a6a14ec5c8426f90122e7c29a899a833710d4523853512c102ee05d819b04de12d43d1837b06221c0c453426f83361e8c1ef419b83360a4c4e48e5b07060e5405d8605180e2a7c3708725100204c410d82610d421a942cd8f6703b61b8428b80630a920962122c245156e17cc55c42458bee18045e8413f9d8a0be409f8b72833702ec0cd895d0dc209bc25a87a30e460914320895f0fe60afc796884f01d6200215fc3431fe2152c2e483b5122a0c442f0426f857e11c4137863a857f02ec0cd895d0dc209bc3b7834b0c82257c3f9832284df02ec0cd85db04de1fcc4af426f8336257433984750c421d7c4b789590022257a0cdc0bb079a066c19f833913d2091616b872303f71cac24880de833707ec05d83cd0f46190425a86e106aa1c5c0cd84710d75066e0e3867303de194c05486ed069a0b5c661872b01ea066a0fdc0bb079a1e8c2068723055e12d410882bf0c8219cc30e82f703f627a4318861083f719cc0fd826f0e660914526473386222422391cec50e030bf416c8b3d075e1b521e6c0bb079a0cfc19c89e90696176e16b82bf1d89095605982550e010d2e37083e519860d5409f804b1e5a0d2c1a481250de6176a15fc2bf109e21dc379870108e50f3623a83cc830b) (q (ReplayFast.packedGroup 6 0x10341d6857487bb14e421943cd8bee20520afc86b0f0e223a04bcdbd02be025c335800a806f02f401b43878cf21efa0ccc4ed033109b6273826c86bb139c2df432785d6136a190c57108910c6e19b87f885d716341c342e78ce61252152c32706350a2624282e6826f190c09b4037806e1ed20b5c60b02d5098e06c88a484ab14dc152411b87ba046a123c3210bf217c45e8423b809a1e6a0a4c91f0e5205220cfc33912ed061608f8eb2828f004c5f9413d842215ea088c5290a6a271a07bc0f70a7214ac4ce40f7973a14bc4cd40a589e623ea009c39307021b54162894e8023004407b8013014a02c436940a581ee004c4448435028d004e00980a5028e01ec39040a5802600440528111067e11d40ef82a3002202940098111067e11d40ef85d5144a0c443c240a581ee04e40808013014a077c762817905f21cac248815c814b02940f38013014a015c1e68311116a0cdc45d40a5802605e407b813902020294102818521c209540ae82f8814b004c07b813d030e1af418880a482f31fcc22d40a58f3a1ae446088bf1186229c05288c4827b04e44e4858b0722220409e86cd04360b1400a86d5075e0d741b9411193f617544fb40f782f2004407b81eb054503de00880f714520bac07bc11102f2077c0098011028e12d454080f714be0ce451e8acd14ed05e62eb8615150d044600881790545004e0888247047617540098a2503be067a088c2470222044c3ac84d7028d091e255801304761754512823b002604442ea824704c6130c09c89c90ce6286c50c81010a6e17a40c382891439130e10287c48957004c3e2435d8b162b5c38785c884c7044411d85d5048e004c3398a21144a22e427989c911be2862088c23b0bae288c009c11100221a842558013096a098a0c5c9450a6a22c20bcc5d70fb5004e0c5817904c6077c00942638476175c08887da8317044411d85d7062207ac4634179822200444e2411182f204440c5826302261ba20c5c111098622043668b4d07220a8444389c90b1608ec2ea824702f204e4224821b058a005413288f10daa137c1d7837307b6066c33986530dde0c440c586271189061610d81848223130c0bc8111030e10f2088c23b0baa091c0bc84c313922ff40888673061e282c46f8a028223130c09c810104761754123817906ba0444009435d8ce6194c37d8311117e231417c80f506ba230a261c23b0baa239c00883110f0a130c3ac84d78a1e04643668cba898708ec00885d5048e05e418887850ce61e0c39d86530e16150453e82731495091e2f88a8d13921c520bcc4c3048e05e4102c39116922fcc09e810f090a102a0bcc1e703d600440bc83df139211d429c879e82f319cc2f483110f0a22fc09c810105123b1417c88c1043604940bc84ff076a038410244ab861e345a11dc4ab03be08ea255c4ab047615fc00984d68aff08ec25a81468a830e3457d8add0b1e1634111859a89af00445fd44c383ce051a255c1eb0475112608f85ab159e088c41842a394520c444664277871a2bec29f860b0cc62fba132c39108022f8c2c686d48477004411d8a28848f004412387b30efe087c56e424793922224116423b8622004446641c58292247c2438f1a825f071409741dd89f208ea0cfc1eb002503de0ee89d68027004c0c38147002604e408080f713920044444822d0b16067c339843d05f23b1407a81070436102c25283af1cf60dcc1ed85e90ca61e4c377818b16a6189c52b418b92ca290c53282a313dd03de009818701ed04e6111813881ef004473c814700262724444822d033e19cc2f48a6b14be27240088889045a1d5c14482230201004e0cf81470ce6004c2eb80f714f6296427685e903160ed459e82648317175c27687bd14cd03de2eb86aa8027067c0a38011089203dc4b88013076a2cf433985e914be235423e8a768027004473c818b14521a2c2d98a5f002629aa0c5c011152503de00880f71511040659e83af0ae903de00886e6802719cc2f48793002211ec1448b53059603dc0808e89048e16242c388a1113e17643588012828f051c13b86ea828f00440c5833d028e11d64b885d512d9051e0c5833d04c6051c00884ab0a1214f438981dd03d611d44b544ab83160cec19e86b90d6e00440ee896b12b2061c306857e83bb175c4b8418b83ba175486181dd0bae062c1318509028e14f4389827721be11d6284867f1692162c7948043131d077618781dd04ef07ac131418b83161aec25541dd8022209a0c5c27713920f7c255830f04ee272438a8263028e19cc4ae8a1b020617a43c98b53143a1a940ee8375031510ce29b88aa84ef15042554269886630f4278893684c70044131826908ea09dc3c588870e0d129e36f8975066e261a13bc26900221e2c3818269142217c40a3826308ea09dc33988810d9a2d345058a03140e139c46f44758b7a09a638185d52186165c13188810d9a27243818b03169a1a941878a19143a289c1348a1e84c7098c50886150e050bc61788a0a84c7098c214c33d2065098e00886d304c627242cb426380221b4c2cb819f0e06175418787150d4219cc5108a1912ba0fa450d845106261d8c13187391172152c23c850521250afe15f84ed09e623e213bc3910f2a150c4e4860b1dc210a42538276833f00444d6819f08ea27242eb86ae85d7175c511419f88ea) (ReplayFast.packedGroup 6 0xc842c58a1b0642162c00e80110d4212f438b881f12ba289c4ff833d020604dc0f583e8897b162c00e8011180e25745138a1913fe12f419e85f50a35162e00e830f0b163d5438b458b803a0c3c60386f48a373b8c11280f889a300443db446d8fde1c2c13944258bfa17ec556439b867a0cd44cb4321803a0e4422982a103730c840dc902f144a184c5134321861e06e650981a59422184c5074139861e287207ccb031415017e06681550152096a00ec0b107ca00740d282a0803b06945708139003a03e402f401d8cd616342c7801c80bf04e419081e700be1d7a0d2c1390706046a09cc3e50d4202ec305838d1d3502ee05d846d1d8a0bf4336866105b20a3409c413b8bfe1804556413982f204e41ef8011034a03d433986850bd206e438e87930532286c09d8a1885331edc26f867306220d0c7f8854b2126134c1d68107117e22f428d88c8851b0bf425a81210b1506e639f84b503d60a320d2c5ff0c0227aa09cc1790ce628dc1cd8a2312d618c453840bb817611b409c82e7084a0f1404081970ca61bec14c82fd01ea13440f58729034a06e2268c2e7078a109432986fb09a106e65db8b99175206e45e64299884a2fd45f38beb17ca0de423d8d9a827311b405d8ec505b219b425a8147193e0f140cb8a3f027219d454541398102194c3858139034b0d0c3468fee82732edc4d38907179a04d6274829881771a1409a80bb02720bf407a85d503d61c940bc801111161c1c485873b034917560f589ac873727d43018a48827304d4762866d073502ee09a8ec5096a04e415381eb017504d6236813504621c0c17e80f50baa0f7c007c6730bd21e4c37783110d56286c1f6800f14391bbe45f8b53118117562ff86010e6d04d676287011d8a11b433682d9028e08c4377819b0e0604d42ea47038e7e067c19c87488bab11bc2ea46ef8cda0b640a386ee88db3b1433582db05b2129423644d192e629b45308da1119d052e344814a873b0e7426846878c0a1dc2271c4fd197911be27588cf14da13a4541437b92e6294403e89fc820f041c08a802881e3438424980f081bf0b5c198846f01bd0b4e51e8a2f146e28d43818a2c845b13b445f41a593ea27ac4f684e313dd017e5fe8625045a1d8c00881a514fa27dc52d8a25066e017a0d2c37b13ce27cc4f689f113f20b4c23e84ed03490dee3438011066e222c309837a8ec728ec3098a388ebf077c151428d945e28d41468a2c8eb34144468475786721d464b5896912c606644b047498622229a25bc969067228d222dca8f1502116c52f419f896e0cdc0cf452f9576180c5cb452d8a5e272c29689b28a5f14ec2978c1c8e8f2b8c57684e1160104e609c810085c711f4171423d847a3cfc573473f942e0c4445d458380221a9c3f486730c9e23a42c1896d0c2625c2009c50900261c3c01382d900151c4e50d8a2114321c4c512451b86f2146a2bac3ed082e222c2ba8339133115d6057888b0672266a20bc5ff0bf22e5a1cdc5db11e1002e0058ec5042e15d205dc2fd01ea02ea1b2c417189d02ee05d801110e21c9439f8b0b06ca0e6a3a2cc7f1946138462f473f802205e4445473b8c02180c607473984360a5238dc121021e16d440e44eb8e36299427588c48e4b10f45418a6d09c2298214ac5b5052915063928ad30bf62c4a088c1110a811cde35588d2884f376c21347338cea1db2308c4f909061844200472998f2315c67f8c988e4b180c2fe8c34883f0f641d88476800f32340228007011a107c0558b848e2b001c20f46198c322e0a389c5d303311c4633a8b328acb0e2c47644938166397209dc3790aca04ea206c661076a1032134c26909251c3e09086ea8e0f1c1c2ff86011585033606682848e0f2b6c3018c008e07175c0cc46ef8c0217fc4bd8abf155a2b241928ac68dd70b140a346e98cea40f2373cb11067e278236fcb13067e278a369c4f90702167e1d683d48b173b1417e843309f21e6a260c59f0b15065e26081971355165e20587fd0d9a1f3a0c9c59703251aee05b80ab05911ae6464861711990e762f985f115110316062839c8d5f25cc5158a8314f20c9451f46ab86222862326c8a300723d9479990588b13233c2c48a2a899325c43398a77099228f22efcfa31195055e0ab816302b6381a248c4910bbd190e0758159054a0a0a2bac575102d189e2a184268bef23bc6d645e38fea289a2eac0bb111517264278f2d06a90496012801b024916fe3cd82fc8b7b02a405981ee8b5709d442c459f81ae07bc05982c88b2f013402782fc8b1719341aa4589826629b22c3c0b72009093623d8d050499160e4b78339147508ee11d82fc826f14e42f881368aff223c1cb85430c161f3c6468047002a206c04680ab019e0fe47704137826e222a2bbc68909ce222a2b9c823133214b44ce4571933e14bc5dc45658c92127a271c4e3015d079627e848303c90e763e78565073a15722a0cc830a5e27321dcc725167e139c5a1439990360e641dc45238b061ee43888e050596226a26dc5830b3e148c2f142dd85ba09440aec33108de057226bc2eb08160c9a009c4590026085c2b94097843e0e4404b44d1950e17e4549449587121252261c5751d890e262688389023512ae796894110f10016439857700091256402811f0b72134223ac53d1699116e3438ee28893198420644338cc2))))) (q (q (q (ReplayFast.packedGroup 6 0x17c082888b143636143f487910d0a0aa414f83e5159a08442bd8bbe820b16541228323048d017e6c280f700b60b4c191805e81ef016c33a85950a7e1b8c07b81050622128434081eb06ee1d2446185f30dfa22ec1f282370921041626f86e300b614fc3508675094211940f58cb903920ddc1f68a1b03da152c2ac85f309e20ba445488fd11ea11f408240f78d0a19d46c287e901ee0c4425081eb06ee22fc461847d0a4503de342805b01ee07ac1bb85f30c2a222c151819b04290c1e53b8ccb15010a7e6c287e90a161e4414f8339060e2e0214fcd850fd2142c4cb899d0a9e0a7c18c880285532ee415481b685a736143f4850b0f2221c434282ff01f21c5c2fc888b05a60c3c4ad8a09060f358c1f9829e85a710a44ff422d845a17b214dc2ff09da03e202fc7ef0e161fa4438805f10ce192c391426f84de1a1435083e911150a662a1850f07090a3676282fd05b2041a11cc38b047108ee232838b099a2fcc22c836f1f0e108211cc6e31d062fca0cdc46b136d04061cd823a817708e459340af8ae214d4294899c80bf2ad45578ab309da332a02dc0110b2a017c0078101042202ec057819f0336291c25a8685148213b435387e90f721e444428c270b423b8c32482d300b61272080c0110b2a017c05d80af0c82067c4b084b50d0a291c5208ee3067e27aa05dc01100be040425a80bb110a0876151861506ed02ee02f8101096a02bc0cd80bb042b1af41888749067e22d2080c21500be02bc0cd80bb067e040410e8199110a404c257421d80be003c057819b0176085419f8101042e17b410e829b095d08763408f790c120b0c0f482871f72152446e410193e606644f640bb801e084405d8100842b1d44057c0af03d6067e35588bc815f0044057819f062207ac15181ab8c2a232a0cfc0af00be003c18880bb033e12d429e85090e920d2419f86eb042e22d20cfc471136e05e416b81eb027d02ee188800f042202ec25a87490932232a05dc5ff001e08441ef85850b4a0de452e40af8356017c0078211017604040cf8217043a1bac0f586850546286c05784f10c2a240a109c025091106ee557833f133506ae00780bb0422040444286bc833f12440cf40bb8a76257202fc1590022017c29d800f042202ec19e830f0203161451340bb801e28440dd822680bf40cc4ad403d86f2127a007c03d001e04dc35082d504620f9405d8215020212d41698137007a1a8416a80bb0462040410a800f184e084c53d403d807a003c09b81ab0022017c355815907ca0b4c25a88bc836f267c19c8b8280bf0a6405d83e5035600f435b800f096e06640db805f0fb21fac14642d38ea20ce4169428d801e0f9425b81371b0a13cc2738307096a0a3446043078eae28ba14cc1ab0e2e00f42148f54835706ac10ac4d1017506ae01e842912b60cfc44289e4807b00440d58137007a02ec2688c270427003c05d84d1033619cc34287b70c9e3b8c27987d7036e017c45e84b51481017e76282d907ca0bf41af82af0c86017a0dbc2a3096a297a0d5c137001e00f405d84d1184e3b1416c86610cda0f9417e819b0bda12d43508a21146a1edc14c8724807b00f438b808f8c2a0eda01ec885002205642ff800f01f2066c04781990f6e15dc26f803d062a06ac18782128357207c4ad8a05140e01f424183b51af6343c1298b3d0282170a0acca03061e2862047c00f0336085409b86a1011e056426885d1184e1a144458ee309e606dc25a81ab08b506de15186171191056609b800f042a023c268800f21ba29f2047c19b0ce60f7440f80f9011e0c3c50c8a250e2617fc599857706ea28742718617022e1c5c0ac81b6811f03e440f83dd0336280c2ff81990aee28145038483034a094c38b81b703d2023a10ac00f0176066c18383dd0ce617a438e86f5061e289410a89e68857076405c43dd8ba6239a11dcb15067226120b0c1610341051e3f18de707a100fe1ee842b1159003e00881eb007e13dc09b881f04623b1417e83e505b203d439f84a70e1e1a8434282a30bf20f7c00783390e9215d201fc4a103d63b1433683e505b2051c34280bb05fa13dc09b823b054608c42df873f0bf2011401f83df10b6160c32184df05760f640ed836c84272574109807d1c6913de27b81ad03d6056417e881e89ef128405dc6a107ca02ea250c1eb103d0c1e30085ff060e04ea17ac2f5044d007e242801e8937126c250437189060dc212fc68f04bd0bd617a85b880b3011402c433389ee0cca13bc6e304ed13460d6815905f9040608088850ba112f60ac828a839f073c2b144af94fe29340cc8a5c80bf017c42d410185fa3b1408a8100894f13fc20644578ce60c3c40a89e480bf011402f442d890613f422b431b894e0c6c19e842c864319f425786630d9d04de00e8137110a0c8438b84818c2a289a190c137003a0c3c50881bb910a185438b4137826e007400886a1097a0c840dd854508a612045a6811308dd120602b84811fee1344189851b0f6e14cc0ef88f68a37077c47f44d19422185459341bb897a0c8435083e9097a04dc02b801d064212040dd8ff709a10c8609b84bd003a0044187851b0642015c1878aa50d1619cc35387e901f21c844378a028a37007425e813700ae0c3c552868b0022282c50287211dc512f60f38136884b109429743218a8a2d3408988e4826f) (ReplayFast.packedGroup 6 0x4c17c82fd05b61d7400181db0289004e0e2850109fe1a0437181e701ca1d74025831d02ae076c0f6816305d2020c0e084750a7a0d1c3ca86d300261c3c1998095062a18fc117829e81070ca4071815b06221cfc04386a50106287a0adca7914c2056c51f4163816e0c8a0adc08302f6056c0b18dfe81cb140427f81e70d023b1433386610cd60b64224840d075a064c07283d908e211940078208838b071439381e7040a0ca4515833914d9071639381e705a2052410286e30a120d143b3835103da004c79a823b0b120dec0e243518dc6056c0b1834500263e1c6fb823b06f50b46102872705a20c3450a41c5838a38b2168c2050e4e0b42102c81f040a0c440f3872706520d4407e8a1a840b0c440f3805b103e081451143518e4e079c194867300b6021c511853904ee02c450c89e70d7a0db21a2c7ab129d0ce65308d5d0aaa29e2194c95d062225ca193c0f506d90236646808d206e0412176c68900220d74176844f07b63b820fbcdad0cba07da190c6050c6d07d606181f500620daa177c32117f502b6056874485ab064420d42bd830e3cfc0dccadd026e3c0c0dc8a95180e0bba036c1e715050106036804103732b7409b8f03030e0822036c04115c210441df83950796220c2da814104c23d9a020c06d0c0a0b5402085b510320f24845406d80da0e0c16a843902623c0c0dc406d8eba0b54020832706520f0c0368505057a07ac23b42bd888a0af426a43299e0610e4098875d05aa14141e783ad0373102c19481b915210ca610486170e2d0b563ae84390262010478182470f9222140dc82d48643185c30a8a8c85ab010412387c9110a09d654a8615152d091e01280230b3504f60548b40824f0ca47dc4123877204f2073c1270246039c1ff4221a0820302106cd2b1a521b3a0c8c0a505a9019636e80651b590626205801c8147297c4668a81063229da044c08b0a8e18343fb82eb048e022400b885b06a20c82044c1df0a8e19f430681d70eba02246db82c30c6a0d4c2d6865b0cc60d140c883eb088e171419c408981160bac11087f70a8e183413a8089016e0fe41c685a2811319f4051820d0ed20622002c60f08ba022400243438d220d0c323436d80fa180c832436594da0c3c503435f803226d219cc01104110cd635885dc864f16d457d432386da0ec427f83d68637089c20d8d7283cb079478f8994863313bc11c421f843e007218bca870c2a2a2218ac9290abe15f2183ca2b091e285210cc221043200a215fc8cf114e22d445e86730dc90aa615482bf175213bc5e640cb81964162177c61b15210bb62738e5685cb142404d42d388ca1052168cb29061a28aa15cc3b50d3a06f2154c2bf120d0a7e26584c50405072e0e585051a390a6e6618ed7045509f6249818d21c109be162840084cf15145a6424b8ba20d12123c7f70052088419342458c1a163c10c844c8473332c7858d62846f1b8c11d4047811a005c0238326845b0e445f9421d8c0a1b84233838d15ba1dac31983b104f9085678e89e284270f8472f41e59e3e30ba0e4c10314c106ee7ec835482a714c4347855102a506de1ed8e8c82db05b452b852b14dd054e23d856d1a061ec40a98266826b33fc7858134833716043994199886e2cb419e89aa82f305e45548337165905e619d8335158104f65b58f73169504162a187150c4d040634285511db503de79183a9013502ee162824a8113151c044838e815f016c05781df0022079c05d40af815e029402d863b0a8e077c2cc81e70bda021c00883770cce1a14276813d1d8902ee052805b0c76067c2f68199010d02be02d81df043902b61778364814b10d402d40658cb6247202fc0272029016e008805b00be02b403284b50f2a13ac032805f096a0ddc2f9805b0f2a02b42a186850af608441f28ec50e7e199c05285990622177a032c0ad00be016c057830f142202ec03290b10f2a185425440658176137c057830f1422066c02f805b0cea019430a80f6817702bc1878a11015a26340cd805f0d0a016c6c287b70af6219430a87ef04220dd438580bb21621ad45b48b6103ca1b6c5aa40bb862e0c6c7bc8f7b057102be056805f00b6040485880af020a1e5405d84e70c2a2eca05dc0ad0c2a2f22057c05f00b6040485880ad015e066c3db84810175040605680af0336016c02f85430d0a19d408085e90ca61884445871d0e12137c0bc81b7177e268c5e48b87112e1e545d941b78cea161417284da833717cc1db40a58bda02bc4ae8339111615dc0524179963e15dc3ca8b1a820b2f2c2738795176903de5b089930dfa2caa056c6e300be016c11c823a80bf1a842ca80f700be1c9414d868102f20c44082822d015a13b452a8963064a28bc35982d707ca124417682d10426186c52d40ad8be61a0433a859512d229bc37e8a350d660b5c1f2849105da0b4410980ac82f303dc02f829b0d021a8439282bf02f217cc0cd84ed133609bc19c81bb0c321acc16b82ed05a2084c7d9419b81ee017c0bc85f3057e0a6c34086a10e4a165413781b70d660b5c1f2849105da0b44109861b178d05e65d284ed1791017e07b88710d0a016c6c287ef0e16017c08285f30af6222c10883e502f20c8c30a8306820b297453a8a7f159a178a02fc05f061e36143f480f700b603e41698a1112b617cc191845680bf03dc438868500b6)) (q (ReplayFast.packedGroup 6 0x233200ac161096a01ec5358161015e2a24008838902762a042738685002a1a9a0b0c07b14d6297c23d813b14522a04273855101d70044058407b8d4204ec540807b119a12d452f80af1512007410d83fd0446166c2c683ad07060dcc00883db1dee29da01ec53700790256075809482b71c5c5bd40f18cda03c20abc34706e1054e111873882971d2c150413b827607ac46641458e2e2a5a09dc72700f7053c1518a96802b087c4fd801d0436088c170867312e21fa43f5807b149e150c1cb80bd002a009428c8e7304fa1322098c6771e0629ac23d84e502661a5c09d8a770346358c38280f502620be416585e4827711ec3c78797097e15443938a80826304c4322852b027629ac09981a30aaa1e6407187911426358436e80f510160be209dcf0302630c4454b40e586ea117a05ec3970a860b143bb40b182960c0c401407b867e01ea03fcd09012900b605e807f0059001e003850d0a1e233a003c50f0162001c151406187f6003a003c011000e02bc072850909f2143c26f86e1026224cc45788fb0c0a20743458663064224d4353844f08ce1fa43f789130e160e1c03088b682631b8400380af01ca142427c850f09be1a2435387ef0e1604c4302881d0cc60c84227881f00c3018429385e10ad504c634486a70fce39f43f486731202062c4588131216224642a88e5903f2113c4db88da800f143c003863b116d001e28782e1058e001a098c30b1219039628785090a1a0392058c5090a1a143c072850f016204c430a8617123627244a84131815e143c30a894c8163137c228853309f2143c0088e590c2a154449a407b8a76180c2f4406d8cfa06fa010c1ff18f618e2009c0b1152e22140a7806d0042020c098807b029e020c010806d02620ca4515801315060c9453c4131951627f43008675026228fc19b81e714562a0c1a18a7882631a0435984fb00ad01ee51f82d703f60f92036c14f01061afc36286cd00da133c13a406d80422a2c33a8a2b029e020c4fe80b1152e181c5288a9500da0ca429d807b1a9228fa03dc60714a214ec4fe833f151619d41938cc280db2a544fe814f01061254530806d00f628fa036ca2b1b3e01b2010c0210c0a09d2058c615152900860a780131506053c04180b10a6a00840b640b1829e020c0588131152e04ec1fd85fb08a205144fe815306520dec19f8d571a421bb40b04153829e020c0988a9702360e0c6e08206828b19dc0988a9714c22204103413b826229444e482088263053c04182a70e6a0be4111873901ea043c530831914f10256001803f012a03941888a8281cb17b44a5409580060254186803f1189025604a803f1415025601f88c5000600fc6d684b11e06198426f850d14ca0be40b68a5701ea35843c78797034629ba001c03f144203ac6d6869b143a22e404a80eb0962137c00181310cea1434072809d1435039607280eb0962143445c8095000604c46d686610cb60514442813b15ea04fa0a2c5f91451039645c8095000603ac0988dad0d36196c36e81450bf2054c44280e51769054e30089e681cb17e44428417164e10c40728ba6828b22e404a80eb1b5a1a6c6d8814516462ec407280c71745051645c8095000603ac0988675096236b434d81451636054c32986fb0a1a2e6c07f8d671755054e19d8617156222145da41459172025400180eb026219d425884df028a027458c90430676185c5578885174d051606380ea826312c46d6869b175e04c459080e50a1a2e82098cdad0d362ebc6d88bcf0962137c33086dd05f2143407a8ba119fe09343c886170bde069c5e940eb800628ac043c0af0461008631d8328800f02bc138400380061d840a280b10006135c16d82f905d6046c1c68b5b05d6182c01f8f870b7a3ae40c0846905921cc4003400382ae05140438003057a04c401082a701d500860a28157010e000c01f83fd004206e410d8223057a04c417c80eb0c0a098414a8025021607bc75c81c70f5a0fda075ca250c2e28a2020c1b904360104252859f081500860dc821b09f20992001c157028a02c404a88b9007e02040a48a1d0aa2000c274838907222c3c1a080210242043c2da881d095a1b1407580a70375008617c82fd05b6165a001ca1d0552145c01080f505fa000c1118780810f067c5cc402182a6021c01089e682a72af45d480218c06054c0104157828a02c404a8db11b5a12c424d8f030cc2197426f82f916b6055c40c83c70501055e07a842502c6093450e4145812a22e40a2815b010636c46d684b109363c0c32e84df078e20640ab415b81060a0425884df1e06126c6d88145012a22e40abc15702c6054c0ad8b1a82c72e9c30b8ba282af055c0b1815b1435058e58b86a3164d056e0728a1c82af19dc33c8b18828b182c1c684ad0cba36b404140e589de154478b8f4e81c706a47a7409d82a6410a04ac03f02da14d42948095013a031e28684b0813b14a45e1409591721a841898329015e08c41c48b1c807f00fc0098727119d00fe00981e70ce61a8402d86e3012a08c43428277016200740cf82110b92086c83c82230dd6021c01f80e30e9222d415f833f00fa180c04e82af13ba194c1b683550d0e201c37680f50682233436b861719860674158862b117605dc21f80c71c6d038e00988b8812b1a8420c8013838a14040098083903e0c1a009c1c509fe) (q (ReplayFast.packedGroup 6 0x4840878075090a102c261401387220314111821b04de004c0034075872223c4039c013028901c603a807100e61a840488015003a086c1118295048e0254188810a80e320cc03980af109201dc18880911082042c10f801d096a20a4108883b0bfa14ac00880711dee0cfc42281e7104102460398833061e20ba03ac849015e01ca038c0730ce601c403a8f52810b0b84037407380e61c9c42b4073908a215c25884df1e0620fc420807308fe053203dcd230c5a3462037c09100de0c3418880130962137c0428567029e14347818a05065a05b450380a900f604c4096865b110a027457a8640815301bc1868311002636c40d2409180de0c341888013096202144ad850d1e06281450385511ab90216037830d0622004c3938a0a80df053c001405f816a01bc02f808280df021410b806f07021b54308408580de0e4c1c0855d00be0242037c45f00de274402f80a90e5a0cbc04289d100be117c037851909f2002c3ae872f075a03641e840a989f212c402f80970105024627c812108663b12037c06f010b1e5402f845f068e13e416182c10eca107c1ea406f865e1b343ca84bd08bd017e27c879509063aac12980a9068e0cbc22f88f100de02ac02f842d048a1b3425e80cb0121017e36683ad0192017c14581b1010a051a055c0ab076a0eb424187951d5613e4054845f021223c425882c30412003c10c8190815702a422f848311e2094c7558ec30f2a02a405584f9068e135422282c31a7502ae27c80a908be05bc1e8406f95ae0fc47b783f507a23d1c055806e8153120c1298eab02aa13e43ca8165001e12c40b980a9004603cc36680cd0416170c104829d035903ce0f5851f0f2a3aac241825302ca05cc1c880f3001e13e425884b50eb20dd47bc800f0962066429684231d8635ec54885d10e22049a054c0bb0d9a02a4066417389f212c4755879502ca003c07983810906094c2a68fdf1af60a5c0d6820881531b3442d825b015210720b2c0f307020e44241825302ca16bc0ff84b5045505960aa83810906094c27c867f02ca080c0148309028206f40b941659d5605940a081090ffe070c0c741658d361e54755821107020e4424182530052085c21181910eb2066434e869b15223aac3ca852d07220dd40f5819b024f2f5464c8c8b06862fd2079ceab09f21e540798293024e05942c3818082cb0e0427c80f30526049c0b28119021213e41c0848304a63aac0aa83090aa609442e18ec3110608fc10741658906094c75587950a3e1b3406687fb054a0aac1a682510eaa00a2093c4f901e60a4c1c8848304a63aac3ca81270a3e1b340b28f4709a63f7c33082f904560a6c0ff8f311a2a0a1a0b2cd7709f20a4c24182531d5615842c3861104563d040dd412782de13e4079879507ae059426a848d0af222143bd40f381e60efc1da839109060eec1c081550cfe049c101869b136e08240578316824f120c129874e81e71e5475583b103b206041c0848304a6154c0df80bb061200a4366814101e6049c06641bf8906094c1c085531d56008c128818d066106067988d151bce0924141415589f21e5424186b30d7e196c33186670d821c6419788a30072161c79981811d5607040aa828b037e21b20e0c8a300721acc3268d15037f0f8c1df8292830313e4360832f0962196c24186670cc61c6479482b903020efc442824a837b0efc1e588ea819316343f04085810a03242a484f907a106ee10081ff039a3b5a0d5c52707fe05b20d4c4510bf615ba0c9c23f1e860d520c5c13903d6062a09cc1930272139c07c419d8a86007c2bf83970c16045c0464139832604e45034193831612d421e418b8d4200fc23740d38b22034a0c0c483037905ee0578a9082ef0e5c2bf83a70096058e0738402826f0e9c09b410b821605164678101015e231a085cdb11192186c4654101807e06ac0808131021605b445f8101118a051405186050aae1b644608ef508f6138432e81a7095a1e4467441458c4a040428e82ee8217126c080c101021611bc15b8b4d0d9a220446480830e3604ea085c8cf0d0a207c08580111f01042e08088c5119e19cc10f8495114e22d41e688ca8203233c0a28137117a05b4339881f043e040445a88c1030e232409d82a702a60be407a810b114e0cfc1b6414582022724460821d0d71040646788c5096611bc0a2816d002204020a2c00707220044461835d04da113c1d083ce8277185c05141318146181436c83eb0cba20641e3863681ff12c40b0407b80f628a2051c015142640bc5148a97061a23340518015142640bc54b8a29061a141c46640a39a9a29ac09d8a8101fe25c429a80a301ea33ec52f40ff9452077c03dc07b1199028e51480a3028a03fc54b85450261058607f8a96828b00540a28971014628a405a801514260b3419e813b150214d4051867914d60c3446685111b52147432f8a8f14ee1df423f87c70d2a2a4a098c0a3002a284c18688cd0a223a746d440a3802a028c0a240ff802a1c5a051cd090276297c00a8a13119a03fc051407b802a0c345094015802a2a5c09d8a810dba3c0c535807b026212d428a816d14be3bd4270866105f203d41ce824c8263005454b8f0314d636c45478693047a28a409d8a81119a052409884e90266297c286863b1c8e25c418085350da101ee00a8a971452126c6848a5f0262) (ReplayFast.packedGroup 6 0x6440f380fa805f00b4015801b014e1b2c33e86c30cf61b241e18639215a17446ec8d450f120832014c02d0056137c00d80a70cfa1944361867b0d921a0432b8029078618e485684d90ba237646a284b900ed00a6015801b014e19f4361867b0d921a0431e81910d5a028c0f58a830ece00a403d402d82e605a400d402b814e1b0c36486390056029c6dc8def0c5603fa015c17302e2006e00d80a70d861b2431c402989c2078200dc0290036029c01985b3005a00c466a8d971af22d141f38f690dee029c33e867f0d021f4403390811abe00ac017814f1e8204a468c4031805a00cc2d980290036029c33e86c90d0200dc113825d0c3e07c40188b45006a361c148875b15e100d60538b450d021b2433e82270c3e07c400c825d1e8219ec0b085b30d961b0c33f862f006a019c840802f029e04a410640358dee1bfc7b4874d15e20acc1478d74806319ec0b0801b007500b63408031209e006c0ff87f1009e012c015867d044e097433d8161006a00ec33e867b0cfe1a040248d071a4600b40c8809c809318bc6e8809f0df23fd40608d0c806b029c6da8cd519fa36bc110809e806300cc2d980290036029c33e86550ca219ec33f86c902c200dc6da8cd51abe35e401881f30b9600d46df825d051605940348055075e1bdc2eb859d1ed229845368daf046601241de80a1073e36e41fd84e108a900de33d8161003600dc01dcce10c5e33aa01bc67b0052058400d80371b0e18bc6c94037806619ec0b08037006216cc2b48b38806f006c6b5862f1ae500d601985b30052006c053867b02c2049c01a862f19c2361c6b58b4500a62ce201ac67b0cfa1a0405382d51abd00ce00d80a70cfa19ec2e88dbf1bd618b40b04029814e19f433d86c90d0200a42e88241006635cc14282d48067029c33e86c90d0207f409d4029806600a400d8deb0c5a028a019c029014e36fa014c0290cf60582014c0a70052006c3148db4805318ac01485b30cfa1a040378a8900d6029419a86fe8053006c670862f0145006e055801b006e00d41ea802919ca00ec0194029806e006c01a83d50156029c0148db91abe36bc2ce80338cfa19ec33f85d1151629641da8b648053013405580350066030c00d80670dfe1ac4014862b0b661f4a026c0ab006a00cc061801b00ce1bfc358874d0dee3da401b8d6d1b9e167402680510c5602641208da480a316cc31585d8809b02ac01b8d6d003619f433d8d8b0ba216cc59c403580360eec01a403b999a167466d40378782006c01ac67d0caa194433d85c50ba100a600d867d0cf6174200dc01b19d602ac1e38033014e36fc3f286f71ebe030c1e08dd9029a00a422281d5036a00ec6c94029878237641e38dd106b237c421d83a5074612ec6a281d10b66196409e82ad03960904767401b8ca2195c00d8443088a118426980ad1bdd006e6f78ceb0156006c01480a71b7e35cc1ea8dd9018600c403386f71ebe25542af8de2805333ac0a680ab014e0eec6df8d730066030c03386f91fea00d46d581f5005217ac6f1403581b2128a014c0a71b7e08a420983fb006a343200dcceb029a02ac05386cb0d861b242d9804d07762cdc6df80330186019c37c86a9005224c412b8de300360d5c01b820d092e0df41fd84051a1a033c66b81c704920a1201bc0251bc619fc34090190256053c0ca803716de3432014c0ab009a0eec0198ceb1ae6029c6df80c300ce1bfc3a686f9166e01440a686cb0caa196436186c909660eb40f0820d026a033c02280bf0262378c6c9835b052207cc03880dd00521494107873d056504d66b980a70cfa19ec364868105160b5205fc0a71b7e030c0988d9305220acc05f825d15aa3432098c2ad04c5013667580ab014e1b2c36186c91b7e35cc1ea8dd9018600c409884b303c205fc1068de3009a04d2098c3d50b660534056846502fa1e9409e403b855a117409840338066336c01d8ccc829b029c3618354827b2d8c5b6413b8c3e089a09ac67d0cfe0d9c207839e815719f434082270caa1944361867b0322172454580ab0b8e05ea098c17303d61de2019c03300623592093c67d0d0206440aa40ad8cf619fc39240a78cf61a04041814d014e02b40aa82c3215a04ea056c0a70cfa19ec05690ad0ba102b60a680ac814f19f43408191014e02b60f581270cfa1a0416182270cf6106c09a80ad00ed049e33d8a82815b19fc0b6867b0cfa0b0c1d58681026204d415786590d8619c4364861d0aa2049c17b8d6f015a1d1c2708b25039e0c145f340a7814e0ecc09d40a781ae029c15d842a814f19f432a86510cf6029c35d82c902aa04f42e8413582e604d433e86550ca2196433d8681076a0d3c0f581df0b9e06444a0832b0d5d05ce340806f09e9059632a840882ab19f433d8681063504ee33d8208826b19ec0a68a91027619ec09a86810105053633e8681032104d62828af7161a11ca07ec0fd026902fe05f826b056504c60bc805703c9046e1b48426800f01bc00340659a1218140a385f702a60194012811b0261051e037810a8263089424d81f70a91049e32781a680e301c42d840f38bee34243ae40cb81960d52066c605002e054c39a40cb87ca16ac43c40c981f22f3200bc017048d031603789228157221409d40a984f63c1204ec1c9142902460b08743145501de1b28a1c80eb0c3c4ad40138026)))) (q (q (ReplayFast.packedGroup 6 0x3c4fe4031801e2852017c00f145500ae0078a60804f07ac0414025801e221442e401d801e2a5200ac00f00e5004601281530e81003e017800f007e17b2007c0270022003c00e821b044600d400a802f006600ac35084b503d600c452b872514ca27cc48585fd01ea1edc6618337146900d601780af006a021c0f58a7a806b00bc00780cd044a17b2017c00f006a00dc05180cd005d00de3428567008a004435387ef0e16003c01b8005096a09cc0cf4037806e14d42b3804500661a1401586730d4e1fac11a89e713da27bc23d8551016100de2b38045001e00d400e821b04461a8401b802502a600ec00a4045806604e201dc035001e00ac0088567006600ec50e896513de0c441c485fd021605b43db81b3066e28c201dc035001e00446c287ef0e16159c34285510c2e226401d838902da3b6a01dc96d1392258201bc34b0b360ca40804035815e003c0438a230066299c2a884e7096a296423d80ea8067009c0078187005e0334177402f8d4204041888094805b07ac01f402b801e087c013c027010d003e016830f0d42003c047815a801f003c3b08190801f01bc016830f116e00bc2828191044a00ac0ca800f110a41e44f281590faa01f417880111c7900be016830f03220894505802b032a018c3508605110a1b8433989e502b201dc301881509ce069a016c191005606540a389ff0066279c01687d50ec2098417f8159001e024c081807d006900b601989e7005627fc19e8685028e00b4350802f05fe040c4ee87e9006e28644e481eb01220fa43534037832a0fec030807d030600d60f18000805f028c01589ff067a06543508673000a00bc0ac85730c4606a40644033910a1204051402d805a221405185f1144d00b64f385fd0c061c5c3b08a18805700ac016895c8063149c05d816c805b00ac3508191028e27fc34281e70226137406483e900221a9c0168ee30676279c4428089014611b40ac402d8d0a00ac350814703ce03240c8811307d20044353802d0e2e2214408402d88da17f450c808913cd00ae03a830f00de1f0a013c1eb004e12d40c840278322077c02d802714b229ec276802b01ea08e4014402b83be016c4b58cc3146e0c94014402780b6288a00dc01b0d31007e00d85b68033006c15a400b80361732004c01b1bb9001e00d866e800b031c00c8005000e0022002c0050016021a00cc0050016021c0af821b04460bac05e40098c16002c004838b0a860ffc04d81630cd2374a005c37f0232002c00280f9000a0dfc08c8191000a00a41bf81190f2a0bb403b400580120014357800b803207ac00540198d8a183c11d400b85ca150c169804507162fcc3368509003e002407b800b046d002631d838b1952020a002c0190056002408f800480130e2c0048543051200c2002c019005600b400c8543071600ac013811d021a05ac02b803303ae0012019c24f04560172013c38b0012150c0138031991a00b6045805680570b7c00cc38b00321424172823717e6007c30780e905ba121c01d805880331e5401585ef0c16183c00c80af0316004408887b7006a131a00cc02b0c0e183c30585ef0f2a00a44ea868d006205142208675006600b426f8019013500b62f4864f0e3e1ebc01680371e3a269c0d189c2806f185465140198056182c018838b0c1e150c1ff866d01e2057400c835f01520f92018c7950d1a2754040802b0c1e182c2f780290716150c287837f022e04641ff801f0846079423c86530c421c2473e852102ea15341a086d68057006c015879500621a344ea85430b9a01242118037010501262a1802b071601241f785c1198a037c0ff80f08093006c16b854300561e54359838b02ba250401d801f0092159408d8f770d3d012613c83e4807704842a186d505ba023201bc543071600a4287837f022e0a641ff82dd08f22bcc0f281b7020900ae01880130056051a018d0b10f2a1a1405786730316004435387eb0062044401a808706fe0a6416e8407098e17a201ac4b5046100c600d838b0d661e544e4857f0d3e00ac01a809702be00c416b82231bb60412015c50f005500d62a1800702ed00ce37386150dbd00c60878189002500b610a8ca480570e640ce402980523c0c0148727005600a46848db10292042c53180290dba064c258850d09be156c50f803114aa0b8c099880f0682090a015c0291a1200ac03788b6805700a4684802b005212c42868d09005a00cc03785e080671a440b680290962137c0198a57127604cc0714033818a2b44085402994f202bc0148a71143e0c440ef8100805701bc47e4029805229e401585e6805f14f45a483910a1204dc1a481eb01cd00a6258850d0a2634242818028805b01bc497402992ce00a4085402b805e00b401584b10dba34242868513027e198416b812d098100ae442802b1b6200b60168a78806316ec537402f805a29e4017803113922f8430b8362806300bc781849b1b621b7468485f71b5a1c9c079865b0cc215245f782f90b4e049475c87790f9900be016806514f100b6016805b143e29c418880cd020100b635081610c2a29d2015ca730c2e0052014ca6314de03f452a401b8056137c00d80a70d9619f4361867b0d92195c0168767005e18f401484b31af607842e8820c80531b2400d80290d0219fc3b3802f014e1b0c31e802b0cfa19ec13480d500f6) (ReplayFast.packedGroup 5 0x7c00480010bde152400540018012001c1708073000e0b8402b806b0cf2010c00d8009000e007c17082610372011c000401b800e002400f802100360b84035867900ae1d84021c2d50025008600f876100c5007e03b80a280370b8403940078042016c01886b305ae001c1fe806c800f1acc01882d700361a7400f80070b26010c0838cc2803f122c00f83e4808700c416b8009027d00f602b80790ca61bec015847d007a00ea00fc2d70e56007c249818c804300c400e80210047186c03840218dc2008416b800900f604fa010c6b30012089412c401f804606ea009c753005d002605a8483000a017c27c8009003e004c116839104ce0adc5a6881d08a6181454f806b035603d436380430b1a163c108804b004201c402c806f02ae16bc02286f080df038414a401f801213e4241801f1af607740e9806f1aee2fdc36686c715de1582037c01f090613e418e8d7a803f02d402f84f9003e061403c80b509f2007c0c28057001e19d4002805f00ba023410886650e1a13e40c2805f000a02d404785db00de0bea047c4f9030a017c00280b5197a01be07a805700de014a046c4f9003e061405a800f00e21604002805f00ba023c1ba808c811f015c399408d816a13e400f818500ae003c03885810cea001402f805d197a03d433286e90e1a10bc037c06f0341007e05a800f00e2160433a800500be017403482d5003e015c01d803300a61ccc07280f50105007e05a808a801300b427c808d0d3a0ed4004839102950026241808d0d3a007c27c82b9022e04240ee811902a235ec0b3805f044e02d416a83610012023400f84f909060ae40a1856103b9023605a805a80f300cc19f8052805f0bcc166802e80d3022c035401f816a005427c8cbd00be00142418079016a015c1ba82b700d212d4035801f001e01c42e88710803f13e45fb86c1197a0e4c24183b51af62cf40a0801e801302dc00480d28117077c00a400183c601bc00040458cf201143dd4089844a089a039c07300a5021e0f580148027126c00940838a760db2040c5310499011e023809280fb14ac0144025804a016203dc6e105ae3b140f480cb09561bcc29240778c2a007202bc01503d605b40028056808b0b3c166804480eb00bc01f825f006d003e0078a8a8027003c0094073801e0272038c00f152101be007837a80d7003c0f24069801e1502033c00f0d19018e00783aa80c3003c0cb405d801e0f1202dc00f0411016600785a880af003c64f4055801e2d5a029c00f12e501460078b2c809f003c594404d801e2d2a024c00f150501160078b88807f003c51f403b801e294201bc00f14d900d60078aa88067)) (q (ReplayFast.packedGroup 4 0x4c045805700d2108c0088001001201d4024401380022a7c0074011800222140078a9f00b9003e011801c8017000425a8014800f02cc784400180ee028c0078885002e01ac0088001000e08443d380130ea6002a00bc1df001e051a008c007001e028c442808902d90006007804d00fa003c051888500d2003c05188850022000402a80070f4e004c11382251416048c8214011801e01440518885006a1e9c00e8d49009d001e00881b901462214007803100660cec00982d5005a05b40428007028a077c0394011805a00dc007803101462214019833b0f4e004c0b680490e4a410a007c0a30026021c007801105fa03d401580490e4a020401b40118146221400880170436088c2cd8014802f028c0438017001e05b4442801305ce00ac0198049006e020482180f5066e330c01f40178e4a003e00a80170a0a010428281df001e0bf4762828d022a0eb4753831e801f221400081df00c2003c282801704221d0400d866d0cce198417a801907b2119c00e802b04aa00ea00dc8850002077c03082e705f203d400d846700a600cc041803a8037076444281df05f203d4173800f0a0a004c0b783d7076211cc76a8607007a00a2009c0250026028c4428020802717c400e400b80e600ba003c679002500060458001000e0b8401340018036) (q (ReplayFast.packedGroup 3 0x1b7478184b10a2a04bc6d88193068200b4001400780021b741a0802d001a3c0c00384b10a2a04bc6d88193001d003600086dd0682075c6d88f0309621454097819306aa035c01680b9001a112c007c0290007002c001400d8002003436e834103ae00e41aa80d7001e0b2457a812d08c619842fb80f307a61f7c17c400f80020d0401c8cb700021b741a083551d8a0be413f81af19bd003600086dd06820d5406b806501b5002e40780098aaa153c5324001810e0002002c00701dd000600f8001000a0004442800f0016002400982d5044e004400e8067007600342ad8213005100361f889d9167a0032008c8850016) (ReplayFast.packedGroup 2 0x40018d09028d000e0008f03005a0014000802d096214340b684df000636b403f8683161d0016004802880070004002802d1e06000c01483db096214540858a2101da2872002c001005a3c0c36e834106aa035c0018005005212c428a812f1b62064c0054003805200042588515005a001c78180d10002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33371 : (runProg 6 (evenMask 217) (s33371,get4 s33371 0) p33371).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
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
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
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
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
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
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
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
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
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
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h55 h63 h64 h69 h80 h84 h91 h94 h96 h100 h109 h116 h117 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s33371 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3879,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),(R (R Z5074 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1927,Z5711,Z1927,Z1927⟩,⟨(R u62 Z2790 62),Z6759,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z269,Z4562,Z269,Z269⟩,⟨Z1121,(R (R Z5175 u20 20) u84 84),Z1121,Z1121⟩,⟨(R u57 Z2102 57),Z5814,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z458,(R Z4807 u91 91),Z458,Z458⟩,⟨(R u28 Z1346 28),Z5296,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2274,Z6068,Z2274,Z2274⟩,Z3359⟩,⟨⟨Z621,Z4934,Z621,Z621⟩,⟨(R u100 Z1740 100),(R (R Z5423 u91 91) u109 109),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u57 Z2509 57),Z6422,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4051 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z909,(R (R (R Z5095 u20 20) u84 84) u91 91),Z909,Z909⟩,⟨Z1972,Z5735,Z1972,Z1972⟩,⟨(R u63 (R u55 Z2842 55) 63),Z6894,(R u63 (R u55 Z2842 55) 63),(R u63 (R u55 Z2842 55) 63)⟩⟩,⟨⟨(R u7 Z316 7),Z4683,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u55 (R u7 Z1149 7) 55),Z5201,(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨Z2162,(R Z5847 u117 117),Z2162,Z2162⟩,Z3071⟩,⟨⟨Z486,Z4859,Z486,Z486⟩,⟨Z1464,(R Z5321 u91 91),Z1464,Z1464⟩,⟨(R Z2318 u61 61),Z6148,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3428⟩,⟨⟨(R Z678 u16 16),(R Z4960 u91 91),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1765,(R Z5467 u91 91),Z1765,Z1765⟩,⟨Z2582,Z6472,Z2582,Z2582⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4159 u20 20) u84 84) u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z969 u91 91),(R (R Z5138 u20 20) u84 84),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2007 71),(R Z5761 u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2930 u116 116),Z7049,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4759 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u96 Z1222 96),Z5233,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2220,Z5930,Z2220,Z2220⟩,(R u126 Z3198 126)⟩,⟨⟨Z523,(R Z4880 u109 109),Z523,Z523⟩,⟨Z1553,(R Z5374 u109 109),Z1553,Z1553⟩,⟨(R u126 Z2390 126),Z6220,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3524⟩,⟨⟨(R u7 Z725 7),Z5022,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1849 100),(R (R Z5485 u91 91) u109 109),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2655,Z6576,Z2655,Z2655⟩,Z3794⟩⟩,⟨⟨⟨Z141,(R Z4254 u91 91),Z141,Z141⟩,⟨Z1078,(R (R Z5155 u20 20) u84 84),Z1078,Z1078⟩,⟨(R u100 Z2061 100),Z5786,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z2957 121),Z7558,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4782,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1288,Z5274,Z1288,Z1288⟩,⟨Z2243,Z6010,Z2243,Z2243⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨(R u28 Z562 28),(R (R Z4910 u20 20) u84 84),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u1 Z1677 1),(R Z5394 u109 109),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6360,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3591⟩,⟨⟨(R u80 Z797 80),(R Z5052 u117 117),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1879,Z5537,Z1879,Z1879⟩,⟨(R u55 Z2720 55),Z6664,(R u55 Z2720 55),(R u55 Z2720 55)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3883,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5080 u20 20) u84 84) u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1945,Z5715,Z1945,Z1945⟩,⟨(R u126 Z2813 126),Z6815,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z291,Z4602,Z291,Z291⟩,⟨(R Z1127 u94 94),(R (R Z5180 u20 20) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2123 121),(R (R Z5824 u109 109) u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3021 57)⟩,⟨⟨Z470,Z4815,Z470,Z470⟩,⟨Z1353,(R Z5303 u117 117),Z1353,Z1353⟩,⟨(R u100 Z2279 100),Z6084,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3382⟩,⟨⟨Z631,Z4941,Z631,Z631⟩,⟨Z1746,(R Z5429 u91 91),Z1746,Z1746⟩,⟨(R u57 Z2525 57),Z6432,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3690⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4123 u20 20) u84 84),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z913 u84 84),(R (R (R Z5099 u20 20) u84 84) u91 91),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1976,Z5741,Z1976,Z1976⟩,⟨(R u55 Z2884 55),Z6898,(R u55 Z2884 55),(R u55 Z2884 55)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4736 u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),Z5206,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2183,(R Z5857 u117 117),Z2183,Z2183⟩,(R Z3118 u116 116)⟩,⟨⟨Z490,(R Z4864 u117 117),Z490,Z490⟩,⟨Z1487,(R Z5325 u91 91),Z1487,Z1487⟩,⟨(R u62 Z2351 62),(R Z6162 u116 116),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3454⟩,⟨⟨Z683,Z4976,Z683,Z683⟩,⟨(R Z1790 u36 36),(R Z5471 u91 91),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2607 u116 116),Z6484,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4167 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1046,(R (R Z5142 u20 20) u84 84),Z1046,Z1046⟩,⟨(R u71 Z2018 71),(R Z5765 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2945 57),Z7224,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4763 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1231 u84 84),Z5261,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2230,Z5964,Z2230,Z2230⟩,(R u126 Z3204 126)⟩,⟨⟨(R Z543 u91 91),Z4886,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1581 96),Z5379,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2396 u109 109),Z6244,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3546⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5032 u109 109) u117 117),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u100 Z1857 100),(R (R Z5490 u91 91) u117 117),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R Z2662 u116 116) u119 119),Z6592,(R (R Z2662 u116 116) u119 119),(R (R Z2662 u116 116) u119 119)⟩,Z3803⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4294,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1084,(R (R Z5160 u20 20) u84 84),Z1084,Z1084⟩,⟨(R u100 Z2069 100),(R (R Z5792 u109 109) u117 117),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u121 Z2961 121),Z7675,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4792,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1293,(R Z5281 u117 117),Z1293,Z1293⟩,⟨Z2249,Z6020,Z2249,Z2249⟩,Z3320⟩,⟨⟨(R u80 Z577 80),(R (R Z4914 u20 20) u84 84),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u65 Z1694 65),Z5400,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2459,Z6380,Z2459,Z2459⟩,Z3613⟩,⟨⟨(R u96 (R u80 Z801 80) 96),(R (R Z5059 u20 20) u84 84),(R u96 (R u80 Z801 80) 96),(R u96 (R u80 Z801 80) 96)⟩,⟨Z1894,(R Z5551 u109 109),Z1894,Z1894⟩,⟨(R u55 Z2732 55),Z6680,(R u55 Z2732 55),(R u55 Z2732 55)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3990 u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z864,(R (R (R Z5084 u20 20) u84 84) u117 117),Z864,Z864⟩,⟨Z1952,Z5720,Z1952,Z1952⟩,⟨(R Z2821 u117 117),Z6884,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4622 u109 109),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u7 Z1135 7),(R (R Z5185 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2145,(R (R Z5832 u109 109) u117 117),Z2145,Z2145⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z478,Z4849,Z478,Z478⟩,⟨(R u28 Z1404 28),(R Z5308 u117 117),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2284,Z6104,Z2284,Z2284⟩,Z3388⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z4946,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u100 Z1752 100),(R Z5457 u91 91),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2547 121),Z6440,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4130 u20 20) u84 84) u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z938 u20 20),(R (R Z5106 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1986 7),(R Z5747 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2904 u64 64),Z6955,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4745,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1198,(R Z5213 u91 91),Z1198,Z1198⟩,⟨Z2188,(R Z5864 u117 117),Z2188,Z2188⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨Z499,Z4869,Z499,Z499⟩,⟨(R Z1498 u94 94),Z5364,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u62 Z2360 62),Z6182,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3498⟩,⟨⟨Z696,Z5005,Z696,Z696⟩,⟨(R u100 Z1796 100),(R Z5476 u91 91),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2612 u116 116),Z6508,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4178 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1054,(R (R Z5146 u20 20) u84 84),Z1054,Z1054⟩,⟨Z2044,Z5771,Z2044,Z2044⟩,⟨(R u121 Z2949 121),Z7287,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4769 u91 91),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u57 Z1245 57),Z5265,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2235,Z5980,Z2235,Z2235⟩,(R u63 (R u55 Z3228 55) 63)⟩,⟨⟨Z548,(R Z4894 u117 117),Z548,Z548⟩,⟨(R u96 (R u80 Z1642 80) 96),Z5384,(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨(R u63 Z2407 63),Z6264,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3563⟩,⟨⟨(R u71 Z748 71),(R Z5038 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1866 100),(R (R Z5495 u91 91) u117 117),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2667,(R Z6622 u116 116),Z2667,Z2667⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4307,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1101,(R (R (R Z5166 u20 20) u84 84) u109 109),Z1101,Z1101⟩,⟨(R u100 Z2073 100),Z5799,(R u100 Z2073 100),(R u100 Z2073 100)⟩,Z2965⟩,⟨⟨(R u65 Z431 65),Z4796,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1305,(R Z5286 u109 109),Z1305,Z1305⟩,⟨Z2258,Z6032,Z2258,Z2258⟩,Z3326⟩,⟨⟨(R u80 Z590 80),(R (R Z4918 u20 20) u84 84),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u65 Z1704 65),Z5406,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2479 u16 16) u64 64),Z6392,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3644⟩,⟨⟨Z811,(R (R (R Z5065 u20 20) u84 84) u109 109),Z811,Z811⟩,⟨(R (R Z1919 u69 69) u109 109),(R (R Z5562 u109 109) u117 117),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨(R u62 Z2774 62),(R Z6702 u116 116),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4022,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,(R (R (R Z5091 u20 20) u84 84) u91 91),Z897,Z897⟩,⟨Z1963,(R (R Z5728 u109 109) u117 117),Z1963,Z1963⟩,⟨(R u63 (R u55 Z2834 55) 63),Z6889,(R u63 (R u55 Z2834 55) 63),(R u63 (R u55 Z2834 55) 63)⟩⟩,⟨⟨(R u7 Z305 7),Z4654,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),(R Z5193 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2154,Z5841,Z2154,Z2154⟩,(R u121 Z3046 121)⟩,⟨⟨Z482,Z4853,Z482,Z482⟩,⟨Z1450,(R Z5317 u91 91),Z1450,Z1450⟩,⟨Z2304,Z6126,Z2304,Z2304⟩,Z3417⟩,⟨⟨Z658,(R Z4955 u91 91),Z658,Z658⟩,⟨Z1756,(R Z5462 u91 91),Z1756,Z1756⟩,⟨Z2563,Z6452,Z2563,Z2563⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4150 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5110 u20 20) u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u55 (R u7 Z1993 7) 55),Z5754,(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨(R (R Z2926 u116 116) u119 119),Z6976,(R (R Z2926 u116 116) u119 119),(R (R Z2926 u116 116) u119 119)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R (R Z4753 u20 20) u84 84) u91 91),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5218 u91 91) u117 117),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2198,Z5898,Z2198,Z2198⟩,(R u62 Z3193 62)⟩,⟨⟨Z515,Z4874,Z515,Z515⟩,⟨(R u62 Z1510 62),(R Z5369 u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2367 62),Z6200,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3505⟩,⟨⟨(R u7 Z719 7),Z5015,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1817,(R (R Z5481 u91 91) u109 109),Z1817,Z1817⟩,⟨Z2623,Z6518,Z2623,Z2623⟩,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4214,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z5151 u20 20) u84 84),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2054,(R Z5779 u117 117),Z2054,Z2054⟩,⟨(R u121 Z2953 121),Z7539,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4776 u109 109),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u121 Z1270 121),Z5270,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2239,Z5996,Z2239,Z2239⟩,(R u126 Z3301 126)⟩,⟨⟨Z555,(R (R Z4904 u20 20) u84 84),Z555,Z555⟩,⟨(R u1 Z1663 1),(R Z5390 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2432,Z6284,Z2432,Z2432⟩,Z3581⟩,⟨⟨(R u96 (R u80 Z790 80) 96),(R Z5047 u117 117),(R u96 (R u80 Z790 80) 96),(R u96 (R u80 Z790 80) 96)⟩,⟨(R (R u100 Z1870 100) u116 116),(R Z5500 u91 91),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z6646 u116 116),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3828⟩⟩,⟨⟨⟨Z247,Z4402,Z247,Z247⟩,⟨Z1108,(R (R (R Z5170 u20 20) u84 84) u109 109),Z1108,Z1108⟩,⟨Z2083,Z5805,Z2083,Z2083⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z450,(R Z4803 u91 91),Z450,Z450⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5290 u109 109),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u100 Z2270 100),Z6052,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3352⟩,⟨⟨Z606,Z4923,Z606,Z606⟩,⟨Z1729,(R Z5413 u117 117),Z1729,Z1729⟩,⟨(R u80 Z2489 80),Z6406,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3651⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z5578,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,⟨(R u62 Z2783 62),Z6731,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R (R Z5077 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1928,Z5712,Z1928,Z1928⟩,⟨(R u62 Z2792 62),Z6760,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z270,Z4570,Z270,Z270⟩,⟨(R Z1123 u94 94),(R (R Z5176 u20 20) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2112 121),(R Z5817 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3018⟩,⟨⟨Z459,(R (R Z4809 u91 91) u117 117),Z459,Z459⟩,⟨(R u28 Z1347 28),(R Z5299 u117 117),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u100 Z2276 100),Z6076,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3372⟩,⟨⟨Z623,Z4935,Z623,Z623⟩,⟨(R u100 Z1741 100),(R Z5424 u91 91),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u57 Z2512 57),Z6424,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4082,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z910,(R (R (R Z5096 u20 20) u84 84) u91 91),Z910,Z910⟩,⟨Z1973,Z5736,Z1973,Z1973⟩,⟨(R u55 Z2848 55),Z6895,(R u55 Z2848 55),(R u55 Z2848 55)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4713 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),Z5202,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2173,(R Z5848 u117 117),Z2173,Z2173⟩,(R u28 Z3080 28)⟩,⟨⟨Z487,(R Z4860 u109 109),Z487,Z487⟩,⟨(R Z1469 u61 61),(R Z5322 u91 91),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2319 u61 61),Z6150,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3443⟩,⟨⟨(R u80 Z679 80),(R (R Z4962 u91 91) u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1787 u36 36),(R Z5468 u91 91),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2585,Z6476,Z2585,Z2585⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4162 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,(R (R Z5139 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u71 Z2010 71),(R Z5762 u109 109),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2933 57),Z7160,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4760 u20 20) u84 84) u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 Z1223 96),Z5258,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2224,Z5942,Z2224,Z2224⟩,(R u126 Z3200 126)⟩,⟨⟨Z526,(R Z4881 u109 109),Z526,Z526⟩,⟨(R u63 Z1566 63),Z5375,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 Z2391 126),Z6224,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3531⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5027,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u100 Z1851 100),(R (R Z5486 u91 91) u109 109),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2659,Z6580,Z2659,Z2659⟩,Z3795⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4274,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1079,(R (R (R Z5157 u20 20) u84 84) u109 109),Z1079,Z1079⟩,⟨(R u100 Z2062 100),(R Z5789 u109 109),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u121 Z2958 121),Z7602,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4789,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1289 28),Z5275,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2245,Z6012,Z2245,Z2245⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨(R u28 Z566 28),(R (R Z4911 u20 20) u84 84),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u1 Z1678 1),(R Z5395 u109 109),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2452 u127 127),Z6368,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3596⟩,⟨⟨(R u96 (R u80 Z798 80) 96),Z5054,(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨Z1885,(R Z5538 u117 117),Z1885,Z1885⟩,⟨(R u55 Z2722 55),(R Z6666 u116 116),(R u55 Z2722 55),(R u55 Z2722 55)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3885,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R (R Z5081 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1948,(R Z5717 u109 109),Z1948,Z1948⟩,⟨(R u126 Z2815 126),Z6866,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z293,Z4603,Z293,Z293⟩,⟨(R Z1128 u94 94),(R (R Z5181 u20 20) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2125 121),(R Z5826 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3022 57)⟩,⟨⟨Z472,(R Z4818 u109 109),Z472,Z472⟩,⟨Z1358,Z5304,Z1358,Z1358⟩,⟨Z2280,Z6092,Z2280,Z2280⟩,Z3384⟩,⟨⟨(R Z646 u69 69),Z4942,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u100 Z1749 100),(R Z5454 u91 91),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2535 121),Z6434,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3691⟩⟩,⟨⟨⟨Z35,(R (R Z4125 u20 20) u84 84),Z35,Z35⟩,⟨(R Z914 u84 84),(R (R (R Z5100 u20 20) u84 84) u91 91),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1977,(R Z5743 u117 117),Z1977,Z1977⟩,⟨(R u55 Z2885 55),(R Z6899 u116 116),(R u55 Z2885 55),(R u55 Z2885 55)⟩⟩,⟨⟨(R u71 Z322 71),Z4740,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),(R Z5208 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2185,(R Z5858 u117 117),Z2185,Z2185⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨Z491,Z4865,Z491,Z491⟩,⟨(R Z1495 u94 94),Z5337,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u62 Z2354 62),(R Z6164 u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3456⟩,⟨⟨Z685,Z4977,Z685,Z685⟩,⟨Z1791,(R (R Z5473 u91 91) u109 109),Z1791,Z1791⟩,⟨(R Z2608 u116 116),(R Z6486 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4170 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1047,(R (R Z5143 u20 20) u84 84),Z1047,Z1047⟩,⟨(R u71 Z2021 71),Z5768,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2946 57),Z7262,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R (R Z4764 u20 20) u84 84) u117 117),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1235,Z5262,Z1235,Z1235⟩,⟨Z2232,Z5968,Z2232,Z2232⟩,(R u126 Z3205 126)⟩,⟨⟨(R Z544 u91 91),Z4887,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u96 Z1582 96),Z5380,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2401,Z6248,Z2401,Z2401⟩,Z3547⟩,⟨⟨(R u71 Z742 71),(R Z5034 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1859 100),(R Z5491 u91 91),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2663 u116 116),(R Z6596 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3805⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4298 u117 117),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1088,(R (R Z5162 u20 20) u84 84),Z1088,Z1088⟩,⟨Z2070,(R Z5793 u109 109),Z2070,Z2070⟩,⟨(R u121 Z2962 121),Z7679,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4793,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1299 28),Z5282,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2252,(R Z6022 u116 116),Z2252,Z2252⟩,Z3322⟩,⟨⟨(R u80 Z579 80),(R (R Z4915 u20 20) u84 84),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R u65 Z1695 65),Z5401,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2475 u64 64),Z6382,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3620⟩,⟨⟨(R u96 (R u80 Z803 80) 96),(R (R Z5062 u20 20) u84 84),(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,⟨Z1895,Z5557,Z1895,Z1895⟩,⟨(R u55 Z2735 55),(R Z6682 u116 116),(R u55 Z2735 55),(R u55 Z2735 55)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3994,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z882,(R (R Z5085 u20 20) u84 84),Z882,Z882⟩,⟨Z1954,(R Z5721 u117 117),Z1954,Z1954⟩,⟨(R u55 Z2826 55),Z6885,(R u55 Z2826 55),(R u55 Z2826 55)⟩⟩,⟨⟨(R Z297 u69 69),(R Z4630 u109 109),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u7 Z1137 7),(R (R (R Z5187 u20 20) u84 84) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2147,(R (R Z5833 u109 109) u117 117),Z2147,Z2147⟩,(R u57 Z3032 57)⟩,⟨⟨Z479,Z4850,Z479,Z479⟩,⟨(R u28 Z1410 28),Z5310,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u100 Z2285 100),Z6108,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3390⟩,⟨⟨(R (R Z651 u69 69) u109 109),Z4949,(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R u100 Z1753 100),(R Z5459 u91 91),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2548 121),(R Z6442 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4131 u20 20) u84 84) u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z940 u20 20),(R (R (R Z5107 u20 20) u84 84) u109 109),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u55 (R u7 Z1987 7) 55),(R Z5748 u117 117),(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,⟨Z2920,Z6956,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z330 71),Z4749,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5214 u91 91) u109 109),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2189,Z5866,Z2189,Z2189⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z503,Z4870,Z503,Z503⟩,⟨Z1499,(R Z5365 u109 109),Z1499,Z1499⟩,⟨(R u62 Z2362 62),Z6184,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3500⟩,⟨⟨(R Z703 u94 94),Z5010,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1797 100),(R (R Z5477 u91 91) u117 117),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2613,Z6512,Z2613,Z2613⟩,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4179 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1070 u69 69),(R (R Z5148 u20 20) u84 84),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2046,Z5772,Z2046,Z2046⟩,⟨(R u121 Z2950 121),(R Z7288 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4773,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1248 57),Z5266,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2236,Z5984,Z2236,Z2236⟩,(R u63 (R u55 Z3229 55) 63)⟩,⟨⟨(R u28 Z549 28),(R Z4898 u117 117),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u96 (R u80 Z1652 80) 96),(R Z5386 u117 117),(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,⟨(R u63 Z2411 63),Z6268,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3566⟩,⟨⟨(R u71 Z749 71),Z5039,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5496 u91 91),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2668,Z6632,Z2668,Z2668⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4350 u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1102,(R (R (R Z5167 u20 20) u84 84) u109 109),Z1102,Z1102⟩,⟨(R u100 Z2074 100),Z5800,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z436,Z4797,Z436,Z436⟩,⟨Z1313,(R Z5287 u109 109),Z1313,Z1313⟩,⟨Z2261,Z6036,Z2261,Z2261⟩,Z3328⟩,⟨⟨(R Z596 u92 92),(R (R Z4919 u20 20) u84 84),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1706,(R Z5408 u117 117),Z1706,Z1706⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z6394 u116 116),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3645⟩,⟨⟨(R u1 Z814 1),(R (R Z5066 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z5563 u109 109),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u62 Z2777 62),(R Z6704 u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4034 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z899,(R (R (R Z5092 u20 20) u84 84) u91 91),Z899,Z899⟩,⟨Z1965,(R Z5729 u109 109),Z1965,Z1965⟩,⟨(R u63 (R u55 Z2836 55) 63),Z6890,(R u63 (R u55 Z2836 55) 63),(R u63 (R u55 Z2836 55) 63)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4658 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u55 (R u7 Z1145 7) 55),Z5194,(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨Z2157,(R Z5843 u117 117),Z2157,Z2157⟩,(R u121 Z3047 121)⟩,⟨⟨Z483,(R Z4855 u117 117),Z483,Z483⟩,⟨Z1455,(R Z5318 u91 91),Z1455,Z1455⟩,⟨Z2310,Z6128,Z2310,Z2310⟩,Z3422⟩,⟨⟨(R Z675 u16 16),(R Z4956 u91 91),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1757,(R Z5464 u91 91),Z1757,Z1757⟩,⟨Z2572,Z6460,Z2572,Z2572⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4151 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5111 u20 20) u84 84) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1995 7),(R Z5757 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2927 u116 116) u119 119),Z7024,(R (R Z2927 u116 116) u119 119),(R (R Z2927 u116 116) u119 119)⟩⟩,⟨⟨Z334,(R (R Z4754 u20 20) u84 84),Z334,Z334⟩,⟨(R u96 Z1210 96),(R Z5219 u91 91),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2207,Z5902,Z2207,Z2207⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨Z517,(R Z4876 u109 109),Z517,Z517⟩,⟨(R u62 Z1518 62),Z5370,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u62 Z2368 62),Z6208,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3506⟩,⟨⟨(R u7 Z720 7),Z5016,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1845 100),(R (R Z5482 u91 91) u109 109),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u55 Z2625 55),Z6520,(R u55 Z2625 55),(R u55 Z2625 55)⟩,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4226,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R Z5152 u20 20) u84 84),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R Z2055 u36 36),Z5781,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2954 121),Z7541,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4778,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1271 121),Z5271,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2240,Z5998,Z2240,Z2240⟩,(R u126 Z3302 126)⟩,⟨⟨(R u28 Z556 28),(R (R Z4905 u20 20) u84 84),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u1 Z1666 1),(R Z5391 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6352,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3583⟩,⟨⟨(R u96 (R u80 Z794 80) 96),Z5048,(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨Z1871,(R (R Z5503 u91 91) u117 117),Z1871,Z1871⟩,⟨(R (R Z2690 u20 20) u36 36),(R Z6648 u116 116),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z3830⟩⟩,⟨⟨⟨Z263,Z4526,Z263,Z263⟩,⟨Z1109,(R (R Z5172 u20 20) u84 84),Z1109,Z1109⟩,⟨(R u57 Z2086 57),(R Z5807 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z452,(R Z4804 u91 91),Z452,Z452⟩,⟨(R Z1339 u94 94),Z5293,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2271,Z6056,Z2271,Z2271⟩,Z3353⟩,⟨⟨Z609,Z4926,Z609,Z609⟩,⟨Z1732,Z5415,Z1732,Z1732⟩,⟨(R u80 Z2498 80),Z6408,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3663⟩,⟨⟨(R u1 Z830 1),(R (R Z5070 u20 20) u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1924,(R Z5581 u117 117),Z1924,Z1924⟩,⟨(R u62 Z2786 62),Z6743,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R (R Z5078 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1931,(R Z5713 u117 117),Z1931,Z1931⟩,⟨(R u126 Z2809 126),Z6761,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z287,Z4582,Z287,Z287⟩,⟨(R Z1124 u94 94),(R (R Z5178 u20 20) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2117 121),(R (R Z5819 u109 109) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z461,(R Z4810 u91 91),Z461,Z461⟩,⟨(R u28 Z1349 28),Z5300,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u100 Z2277 100),Z6080,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3373⟩,⟨⟨Z625,(R Z4937 u91 91),Z625,Z625⟩,⟨Z1743,(R Z5426 u91 91),Z1743,Z1743⟩,⟨(R u57 Z2518 57),Z6428,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4086,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z911 u84 84),(R (R (R Z5097 u20 20) u84 84) u91 91),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1974,(R Z5739 u117 117),Z1974,Z1974⟩,⟨Z2878,Z6896,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z319 71),(R Z4714 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),(R Z5204 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2177,Z5850,Z2177,Z2177⟩,(R u28 Z3091 28)⟩,⟨⟨Z488,Z4861,Z488,Z488⟩,⟨(R Z1470 u61 61),(R (R Z5323 u91 91) u117 117),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2320 u61 61),Z6152,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3446⟩,⟨⟨(R u80 Z680 80),(R Z4963 u91 91),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1788 u36 36),(R (R Z5469 u91 91) u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2586,Z6478,Z2586,Z2586⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4163 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1032,(R (R (R Z5140 u20 20) u84 84) u109 109),Z1032,Z1032⟩,⟨(R u71 Z2012 71),(R Z5763 u109 109),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2939 57),Z7212,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4761 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1224,Z5259,Z1224,Z1224⟩,⟨Z2226,Z5956,Z2226,Z2226⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z540 u91 91),Z4883,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u63 Z1569 63),Z5377,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u126 Z2393 126),(R Z6226 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3534⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5029 u109 109),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u100 Z1853 100),(R Z5488 u91 91),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R Z2660 u116 116) u119 119),Z6584,(R (R Z2660 u116 116) u119 119),(R (R Z2660 u116 116) u119 119)⟩,Z3799⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4278,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1081,(R (R Z5158 u20 20) u84 84),Z1081,Z1081⟩,⟨(R u100 Z2067 100),(R Z5790 u109 109),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z2959 121),Z7615,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4790,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1290 28),(R Z5277 u109 109),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2246,Z6014,Z2246,Z2246⟩,Z3318⟩,⟨⟨(R u80 Z573 80),(R (R Z4912 u20 20) u84 84),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u65 Z1689 65),Z5397,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6370,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3608⟩,⟨⟨(R u80 Z799 80),(R (R Z5057 u20 20) u84 84),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1888,Z5540,Z1888,Z1888⟩,⟨(R u55 Z2723 55),(R Z6668 u116 116),(R u55 Z2723 55),(R u55 Z2723 55)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3978 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R (R Z5082 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1949,Z5718,Z1949,Z1949⟩,⟨(R u126 Z2816 126),(R Z6879 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4606 u117 117),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1129,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1129,Z1129⟩,⟨(R Z2131 u109 109),(R (R Z5828 u109 109) u117 117),(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z473,Z4820,Z473,Z473⟩,⟨(R u28 Z1397 28),Z5305,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u100 Z2282 100),(R Z6094 u116 116),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3385⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R Z4944 u109 109),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u100 Z1750 100),(R Z5455 u91 91),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2541 121),Z6436,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4126 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z915,(R (R Z5104 u20 20) u84 84),Z915,Z915⟩,⟨(R u7 Z1981 7),Z5744,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u55 Z2888 55),Z6913,(R u55 Z2888 55),(R u55 Z2888 55)⟩⟩,⟨⟨(R u71 Z327 71),Z4741,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),(R Z5211 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2186,Z5860,Z2186,Z2186⟩,(R Z3120 u92 92)⟩,⟨⟨Z492,Z4866,Z492,Z492⟩,⟨(R Z1496 u94 94),Z5338,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u62 Z2356 62),Z6172,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3458⟩,⟨⟨(R u80 Z689 80),Z5002,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u100 Z1793 100),(R Z5474 u91 91),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2610 u116 116),Z6500,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4171 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1049,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1049,Z1049⟩,⟨(R Z2024 u119 119),Z5769,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u57 Z2947 57),Z7275,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4765 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),Z5263,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2233,Z5974,Z2233,Z2233⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z545 u91 91),(R Z4890 u117 117),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5382 u109 109),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2402,Z6252,Z2402,Z2402⟩,Z3550⟩,⟨⟨(R u71 Z745 71),Z5036,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1862 100),(R Z5492 u91 91),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R Z2664 u116 116) u119 119),Z6604,(R (R Z2664 u116 116) u119 119),(R (R Z2664 u116 116) u119 119)⟩,Z3806⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4305,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1093,(R (R Z5163 u20 20) u84 84),Z1093,Z1093⟩,⟨Z2071,(R Z5794 u109 109),Z2071,Z2071⟩,⟨(R u121 Z2963 121),Z7824,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4794,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1300 28),Z5283,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2254,(R Z6024 u116 116),Z2254,Z2254⟩,Z3323⟩,⟨⟨Z581,(R (R Z4916 u20 20) u84 84),Z581,Z581⟩,⟨(R u65 Z1698 65),(R Z5404 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6386,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3633⟩,⟨⟨(R u96 (R u80 Z804 80) 96),(R (R Z5063 u20 20) u84 84),(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨Z1897,(R Z5559 u109 109),Z1897,Z1897⟩,⟨(R Z2744 u61 61),Z6692,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4014,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z887 u20 20),(R (R Z5086 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1957,(R Z5725 u109 109),Z1957,Z1957⟩,⟨(R u63 (R u55 Z2827 55) 63),Z6887,(R u63 (R u55 Z2827 55) 63),(R u63 (R u55 Z2827 55) 63)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4634 u109 109) u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u55 (R u7 Z1139 7) 55),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u55 (R u7 Z1139 7) 55),(R u55 (R u7 Z1139 7) 55)⟩,⟨Z2149,(R Z5835 u109 109),Z2149,Z2149⟩,(R u57 Z3033 57)⟩,⟨⟨Z480,(R Z4851 u109 109),Z480,Z480⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),(R Z5313 u91 91),(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨(R u100 Z2288 100),Z6120,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3412⟩,⟨⟨Z652,Z4950,Z652,Z652⟩,⟨(R u100 Z1754 100),(R (R Z5460 u91 91) u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2560,(R Z6444 u116 116),Z2560,Z2560⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4134 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z942 u20 20),(R (R Z5108 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1990 7),Z5750,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2924,(R Z6957 u116 116),Z2924,Z2924⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4751 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1205 u20 20),(R Z5215 u91 91),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2194,(R Z5869 u117 117),Z2194,Z2194⟩,(R u62 Z3190 62)⟩,⟨⟨Z509,(R Z4872 u117 117),Z509,Z509⟩,⟨(R u62 Z1507 62),Z5366,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u62 Z2364 62),Z6188,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3501⟩,⟨⟨Z705,(R Z5013 u109 109),Z705,Z705⟩,⟨(R u100 Z1799 100),(R Z5478 u91 91),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u55 Z2619 55),Z6514,(R u55 Z2619 55),(R u55 Z2619 55)⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4182 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R (R Z5149 u20 20) u84 84) u109 109),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R Z2052 u36 36),(R Z5775 u117 117),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2951 121),(R Z7290 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4774,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1250 57),Z5268,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2237,Z5986,Z2237,Z2237⟩,(R u63 (R u55 Z3231 55) 63)⟩,⟨⟨Z550,(R Z4899 u117 117),Z550,Z550⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z5387,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R u63 Z2413 63),Z6272,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3568⟩,⟨⟨(R u71 Z751 71),Z5040,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z5497 u91 91),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2671,Z6636,Z2671,Z2671⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4362 u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),Z1103,Z1103⟩,⟨(R u100 Z2075 100),(R Z5803 u117 117),(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z440,(R Z4799 u91 91),Z440,Z440⟩,⟨Z1322,(R (R Z5288 u109 109) u117 117),Z1322,Z1322⟩,⟨(R Z2264 u36 36),Z6040,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3337⟩,⟨⟨Z599,Z4921,Z599,Z599⟩,⟨Z1712,Z5410,Z1712,Z1712⟩,⟨Z2485,Z6402,Z2485,Z2485⟩,Z3647⟩,⟨⟨(R u1 Z817 1),(R (R Z5067 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),Z5575,(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,⟨(R u62 Z2780 62),Z6713,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4042,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,(R (R (R Z5093 u20 20) u84 84) u91 91),Z907,Z907⟩,⟨Z1968,(R Z5730 u109 109),Z1968,Z1968⟩,⟨(R u63 (R u55 Z2839 55) 63),Z6892,(R u63 (R u55 Z2839 55) 63),(R u63 (R u55 Z2839 55) 63)⟩⟩,⟨⟨(R u7 Z314 7),Z4666,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),Z5197,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2159,Z5844,Z2159,Z2159⟩,(R u121 Z3058 121)⟩,⟨⟨Z484,Z4856,Z484,Z484⟩,⟨Z1459,(R (R Z5319 u91 91) u109 109),Z1459,Z1459⟩,⟨Z2313,Z6136,Z2313,Z2313⟩,Z3425⟩,⟨⟨(R Z676 u16 16),(R (R Z4958 u91 91) u109 109),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1758,(R (R Z5465 u91 91) u109 109),Z1758,Z1758⟩,⟨Z2576,Z6464,Z2576,Z2576⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4154 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5112 u20 20) u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u55 (R u7 Z1996 7) 55),Z5758,(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨(R Z2928 u119 119),(R Z7032 u116 116),(R Z2928 u119 119),(R Z2928 u119 119)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4757 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1212,(R Z5220 u91 91),Z1212,Z1212⟩,⟨Z2210,Z5906,Z2210,Z2210⟩,(R u126 Z3195 126)⟩,⟨⟨Z518,(R Z4877 u109 109),Z518,Z518⟩,⟨(R u62 Z1519 62),Z5371,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u126 Z2386 126),Z6212,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3519⟩,⟨⟨(R u7 Z722 7),Z5018,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1846 100),(R (R Z5483 u91 91) u109 109),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u55 Z2630 55),Z6524,(R u55 Z2630 55),(R u55 Z2630 55)⟩,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4238 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1076,Z1076⟩,⟨(R u100 Z2057 100),(R Z5783 u117 117),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 Z2955 121),Z7543,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z387,(R Z4780 u117 117),Z387,Z387⟩,⟨(R u121 Z1279 121),Z5272,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2241,Z6004,Z2241,Z2241⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨(R u28 Z560 28),(R (R (R Z4906 u20 20) u84 84) u91 91),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u1 Z1672 1),(R Z5392 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2449 u109 109),Z6356,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3585⟩,⟨⟨(R u80 Z795 80),Z5049,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1876,(R (R Z5504 u91 91) u117 117),Z1876,Z1876⟩,⟨(R (R Z2691 u20 20) u36 36),Z6656,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3833⟩⟩,⟨⟨⟨Z267,Z4546,Z267,Z267⟩,⟨Z1114,(R (R Z5173 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u57 Z2089 57),(R Z5811 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z453,(R (R Z4805 u91 91) u109 109),Z453,Z453⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5294 u117 117),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2272,Z6058,Z2272,Z2272⟩,Z3355⟩,⟨⟨Z615,Z4931,Z615,Z615⟩,⟨(R Z1734 u36 36),(R Z5421 u91 91),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2501,Z6416,Z2501,Z2501⟩,Z3665⟩,⟨⟨(R u65 Z840 65),(R (R Z5071 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1925,(R Z5709 u109 109),Z1925,Z1925⟩,⟨(R u62 Z2787 62),Z6744,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3882,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R (R Z5079 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1937,Z5714,Z1937,Z1937⟩,⟨(R u126 Z2812 126),(R Z6762 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z289,Z4594,Z289,Z289⟩,⟨(R Z1126 u94 94),(R (R (R Z5179 u20 20) u84 84) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2119 121),(R Z5821 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3020 57)⟩,⟨⟨Z469,(R Z4811 u91 91),Z469,Z469⟩,⟨Z1352,Z5301,Z1352,Z1352⟩,⟨Z2278,Z6082,Z2278,Z2278⟩,Z3375⟩,⟨⟨Z628,Z4938,Z628,Z628⟩,⟨Z1744,(R (R Z5427 u91 91) u117 117),Z1744,Z1744⟩,⟨(R u57 Z2524 57),Z6430,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4122 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z912 u84 84),(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1975,Z5740,Z1975,Z1975⟩,⟨(R u55 Z2879 55),Z6897,(R u55 Z2879 55),(R u55 Z2879 55)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4733 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),Z5205,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2180,Z5855,Z2180,Z2180⟩,(R Z3092 u64 64)⟩,⟨⟨Z489,Z4862,Z489,Z489⟩,⟨Z1484,(R Z5324 u91 91),Z1484,Z1484⟩,⟨Z2348,Z6160,Z2348,Z2348⟩,Z3447⟩,⟨⟨(R u80 Z682 80),(R Z4964 u91 91),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R Z1789 u36 36),(R Z5470 u91 91),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2605,Z6480,Z2605,Z2605⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4166 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1044,(R (R Z5141 u20 20) u84 84),Z1044,Z1044⟩,⟨(R u71 Z2016 71),(R (R Z5764 u109 109) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2940 57),Z7223,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4762 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u96 Z1228 96),(R Z5260 u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2228,Z5960,Z2228,Z2228⟩,(R u126 Z3202 126)⟩,⟨⟨Z541,(R Z4885 u117 117),Z541,Z541⟩,⟨(R Z1574 u32 32),(R Z5378 u117 117),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u126 Z2394 126),Z6240,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3545⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5030 u109 109),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u100 Z1855 100),(R Z5489 u91 91),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R (R Z2661 u116 116) u119 119),Z6588,(R (R Z2661 u116 116) u119 119),(R (R Z2661 u116 116) u119 119)⟩,Z3800⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4286,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1082,(R (R Z5159 u20 20) u84 84),Z1082,Z1082⟩,⟨(R u100 Z2068 100),(R Z5791 u109 109),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u121 Z2960 121),(R Z7630 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4791 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1291 28),Z5278,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2248,Z6016,Z2248,Z2248⟩,Z3319⟩,⟨⟨Z574,(R (R (R Z4913 u20 20) u84 84) u109 109),Z574,Z574⟩,⟨(R u65 Z1692 65),(R Z5399 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,Z6376,Z2454,Z2454⟩,Z3611⟩,⟨⟨(R u96 (R u80 Z800 80) 96),(R (R (R Z5058 u20 20) u84 84) u91 91),(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨Z1893,Z5549,Z1893,Z1893⟩,⟨(R u55 Z2731 55),Z6676,(R u55 Z2731 55),(R u55 Z2731 55)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3986,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z859,(R (R Z5083 u20 20) u84 84),Z859,Z859⟩,⟨Z1951,Z5719,Z1951,Z1951⟩,⟨(R u126 Z2818 126),(R Z6881 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z295 u69 69),Z4614,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u7 Z1132 7),(R (R Z5184 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,(R Z5829 u109 109),Z2136,Z2136⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z476,(R Z4822 u117 117),Z476,Z476⟩,⟨(R u28 Z1398 28),(R Z5307 u117 117),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u100 Z2283 100),(R Z6096 u116 116),(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3386⟩,⟨⟨(R (R Z649 u69 69) u109 109),Z4945,(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R u100 Z1751 100),(R (R Z5456 u91 91) u109 109),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2542 121),Z6438,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4127 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z916 u84 84),(R (R Z5105 u20 20) u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u7 Z1984 7),Z5745,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2897,Z6951,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z328 71),Z4742,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,(R Z5212 u91 91),Z1182,Z1182⟩,⟨Z2187,(R Z5863 u117 117),Z2187,Z2187⟩,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨Z493,(R Z4868 u109 109),Z493,Z493⟩,⟨(R Z1497 u94 94),Z5363,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u62 Z2358 62),Z6180,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3495⟩,⟨⟨(R u80 Z691 80),(R Z5004 u109 109),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u100 Z1794 100),(R Z5475 u91 91),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2611,Z6502,Z2611,Z2611⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4174 u20 20) u84 84) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1051,(R (R Z5145 u20 20) u84 84),Z1051,Z1051⟩,⟨Z2030,(R Z5770 u117 117),Z2030,Z2030⟩,⟨(R (R u57 Z2948 57) u61 61),Z7280,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4766 u20 20) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1242 57),(R Z5264 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2234,Z5976,Z2234,Z2234⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨Z546,Z4892,Z546,Z546⟩,⟨(R u96 (R u80 Z1640 80) 96),Z5383,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u63 Z2404 63),Z6260,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3551⟩,⟨⟨(R u71 Z746 71),Z5037,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z5494 u91 91),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R Z2665 u119 119),Z6614,(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3808⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4306,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1098,(R (R (R Z5165 u20 20) u84 84) u109 109),Z1098,Z1098⟩,⟨Z2072,(R Z5798 u117 117),Z2072,Z2072⟩,⟨(R u121 Z2964 121),(R Z7830 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4795 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1302 28),(R Z5285 u109 109),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2255,Z6030,Z2255,Z2255⟩,Z3325⟩,⟨⟨(R u80 Z583 80),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u65 Z1703 65),Z5405,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2478 u16 16) u64 64),Z6390,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3642⟩,⟨⟨(R u80 Z806 80),(R (R Z5064 u20 20) u84 84),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R (R Z1918 u109 109) u117 117),(R Z5561 u109 109),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨Z2772,(R Z6694 u116 116),Z2772,Z2772⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4018 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z895,(R (R (R Z5088 u20 20) u84 84) u91 91),Z895,Z895⟩,⟨Z1959,(R Z5727 u109 109),Z1959,Z1959⟩,⟨(R u63 (R u55 Z2830 55) 63),Z6888,(R u63 (R u55 Z2830 55) 63),(R u63 (R u55 Z2830 55) 63)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4642 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),(R (R Z5190 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,(R Z5839 u117 117),Z2151,Z2151⟩,(R u57 Z3034 57)⟩,⟨⟨Z481,Z4852,Z481,Z481⟩,⟨Z1447,(R Z5316 u91 91),Z1447,Z1447⟩,⟨Z2291,Z6124,Z2291,Z2291⟩,Z3413⟩,⟨⟨Z657,(R Z4952 u91 91),Z657,Z657⟩,⟨Z1755,(R Z5461 u91 91),Z1755,Z1755⟩,⟨Z2561,Z6450,Z2561,Z2561⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4146 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z943,(R (R Z5109 u20 20) u84 84),Z943,Z943⟩,⟨(R u7 Z1992 7),(R Z5753 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2925 u116 116) u119 119),(R Z6969 u116 116),(R (R Z2925 u116 116) u119 119),(R (R Z2925 u116 116) u119 119)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4752 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1206 u32 32),(R Z5216 u91 91),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2196,Z5878,Z2196,Z2196⟩,(R u62 Z3192 62)⟩,⟨⟨Z514,Z4873,Z514,Z514⟩,⟨(R u62 Z1509 62),Z5367,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2365 62),Z6192,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3503⟩,⟨⟨(R u7 Z716 7),Z5014,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1805,(R Z5479 u91 91),Z1805,Z1805⟩,⟨(R u55 Z2620 55),Z6516,(R u55 Z2620 55),(R u55 Z2620 55)⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4183 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R Z5150 u20 20) u84 84),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R Z2053 u36 36),Z5777,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2952 121),Z7504,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4775,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u121 Z1268 121),(R Z5269 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2238,Z5988,Z2238,Z2238⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u28 Z554 28),Z4901,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1659,Z5388,Z1659,Z1659⟩,⟨(R u63 Z2417 63),Z6276,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3570⟩,⟨⟨(R u96 (R u80 Z787 80) 96),Z5044,(R u96 (R u80 Z787 80) 96),(R u96 (R u80 Z787 80) 96)⟩,⟨(R (R u100 Z1869 100) u116 116),(R (R Z5499 u91 91) u117 117),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨Z2677,Z6644,Z2677,Z2677⟩,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4390 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R (R (R Z5169 u20 20) u84 84) u109 109),Z1105,Z1105⟩,⟨Z2080,Z5804,Z2080,Z2080⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z447,(R Z4802 u91 91),Z447,Z447⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5289 u109 109),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2269,Z6048,Z2269,Z2269⟩,Z3351⟩,⟨⟨Z602,(R Z4922 u91 91),Z602,Z602⟩,⟨Z1720,(R Z5412 u117 117),Z1720,Z1720⟩,⟨(R u80 Z2487 80),Z6404,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3649⟩,⟨⟨(R u1 Z823 1),(R (R Z5068 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R Z5577 u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u62 Z2781 62),Z6714,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4050 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z908,(R (R (R (R Z5094 u20 20) u84 84) u91 91) u109 109),Z908,Z908⟩,⟨Z1971,(R Z5734 u117 117),Z1971,Z1971⟩,⟨(R u63 (R u55 Z2840 55) 63),Z6893,(R u63 (R u55 Z2840 55) 63),(R u63 (R u55 Z2840 55) 63)⟩⟩,⟨⟨(R u7 Z315 7),Z4681,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u55 (R u7 Z1148 7) 55),(R Z5200 u109 109),(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨Z2161,Z5845,Z2161,Z2161⟩,(R (R Z3069 u91 91) u127 127)⟩,⟨⟨Z485,Z4857,Z485,Z485⟩,⟨Z1461,(R Z5320 u91 91),Z1461,Z1461⟩,⟨(R Z2316 u61 61),Z6144,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3427⟩,⟨⟨Z677,(R Z4959 u91 91),Z677,Z677⟩,⟨Z1763,(R Z5466 u91 91),Z1763,Z1763⟩,⟨Z2581,Z6468,Z2581,Z2581⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4155 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5113 u20 20) u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u55 (R u7 Z1997 7) 55),Z5759,(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨(R (R Z2929 u116 116) u119 119),Z7048,(R (R Z2929 u116 116) u119 119),(R (R Z2929 u116 116) u119 119)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4758 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u96 Z1217 96),Z5224,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2212,Z5918,Z2212,Z2212⟩,(R u126 Z3197 126)⟩,⟨⟨Z519,(R (R Z4879 u109 109) u117 117),Z519,Z519⟩,⟨(R u62 Z1520 62),Z5373,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2388 126),Z6216,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3521⟩,⟨⟨(R u7 Z723 7),Z5019,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1848 100),(R (R (R Z5484 u91 91) u109 109) u117 117),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u55 Z2632 55),(R Z6526 u116 116),(R u55 Z2632 55),(R u55 Z2632 55)⟩,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4246,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,(R (R Z5154 u20 20) u84 84),Z1077,Z1077⟩,⟨Z2059,(R Z5784 u117 117),Z2059,Z2059⟩,⟨(R u121 Z2956 121),Z7554,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4781,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R Z5273 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,Z6008,Z2242,Z2242⟩,(R u126 Z3304 126)⟩,⟨⟨Z561,(R (R Z4907 u20 20) u84 84),Z561,Z561⟩,⟨(R u1 Z1674 1),(R (R Z5393 u109 109) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6358,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3589⟩,⟨⟨(R u96 (R u80 Z796 80) 96),(R Z5051 u117 117),(R u96 (R u80 Z796 80) 96),(R u96 (R u80 Z796 80) 96)⟩,⟨Z1877,(R Z5534 u109 109),Z1877,Z1877⟩,⟨(R (R Z2692 u20 20) u36 36),Z6660,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,Z3835⟩⟩,⟨⟨⟨Z268,Z4554,Z268,Z268⟩,⟨Z1115,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1115,Z1115⟩,⟨(R u57 Z2095 57),(R Z5812 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z456,(R Z4806 u91 91),Z456,Z456⟩,⟨(R u28 Z1344 28),Z5295,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u100 Z2273 100),Z6060,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3357⟩,⟨⟨Z620,(R Z4933 u117 117),Z620,Z620⟩,⟨(R Z1736 u36 36),(R Z5422 u91 91),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2507,Z6420,Z2507,Z2507⟩,Z3668⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5073 u20 20) u84 84) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1926,Z5710,Z1926,Z1926⟩,⟨(R u62 Z2789 62),Z6748,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33371 ok33371)
