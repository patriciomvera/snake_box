import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1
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
private def s38748 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 57349) (lf 57349)) (node (lf 10625473221738958618640) (lf 1117004865827602456) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15503777987) (lf 7969669054559328321544) (lf 15503777987) (lf 15503777987)) (node (lf 1876069) (lf 828759099868315690) (lf 1876069) (lf 1876069))) (node (node (lf 352267) (lf 3375481) (lf 352267) (lf 352267)) (node (lf 12550791339) (lf 1117015863360159772) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301325) (lf 7674521151578461880332) (lf 121510062301325) (lf 121510062301325)) (lf 16040878283)) (node (node (lf 14026940553) (lf 123156846141484) (lf 14026940553) (lf 14026940553)) (node (lf 1466517) (lf 981884781841825846) (lf 1466517) (lf 1466517)) (node (lf 117112149942421) (lf 6494001592850987663380) (lf 117112149942421) (lf 117112149942421)) (lf 974903)) (node (node (lf 120407194837147) (lf 1117009265149542484) (lf 120407194837147) (lf 120407194837147)) (node (lf 860289795624386718) (lf 1117015867118256212) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1810525) (lf 828753601236353050) (lf 1810525) (lf 1810525)) (lf 3195157))) (node (node (node (lf 1204357) (lf 3211601) (lf 1204357) (lf 1204357)) (node (lf 6644097059) (lf 136347495825432) (lf 6644097059) (lf 6644097059)) (node (lf 15637979273) (lf 7969741112153366380552) (lf 15637979273) (lf 15637979273)) (node (lf 61029942616103) (lf 8560145030894435418160) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112710479093893) (lf 3359103) (lf 112710479093893) (lf 112710479093893)) (node (lf 11611234445) (lf 7822257251347178405932) (lf 11611234445) (lf 11611234445)) (node (lf 7449731147) (lf 7453232280287582666764) (lf 7449731147) (lf 7449731147)) (lf 1941733)) (node (node (lf 12013756563) (lf 981884783385329718) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841255) (lf 9150503897146556252218) (lf 105015642841255) (lf 105015642841255)) (node (lf 14967005383) (lf 7674728321559367811092) (lf 14967005383) (lf 14967005383)) (lf 1153058410315055288)) (node (node (lf 15944730714125) (lf 136354475335800) (lf 15944730714125) (lf 15944730714125)) (node (lf 4765294659) (lf 1035953273654001764) (lf 4765294659) (lf 4765294659)) (node (lf 14832738461) (lf 7674755346455666966554) (lf 14832738461) (lf 14832738461)) (lf 3375389))) (node (node (node (lf 1409359877) (lf 3162463) (lf 1409359877) (lf 1409359877)) (node (lf 125355869618308) (lf 8412535038512355262492) (lf 125355869618308) (lf 125355869618308)) (node (lf 120410416455883) (lf 7969849198544423469064) (lf 120410416455883) (lf 120410416455883)) (node (lf 128108608413863) (lf 972886383511928902) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1187979) (lf 15033524248) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 8486457131592242069548) (lf 7449468967) (lf 7449468967)) (node (lf 62127843418129) (lf 7453340366678639755276) (lf 62127843418129) (lf 62127843418129)) (lf 62129856913457)) (node (node (lf 14295408773) (lf 918836587893719098) (lf 14295408773) (lf 14295408773)) (node (lf 33539064422427) (lf 9150611983537613340730) (lf 33539064422427) (lf 33539064422427)) (node (lf 1549304248486494232) (lf 8560009908611962896406) (lf 1549304248486494232) (lf 1549304248486494232)) (lf 2105569)) (node (node (lf 121506840682645) (lf 136347495825419) (lf 121506840682645) (lf 121506840682645)) (node (lf 55531042086981) (lf 1044926380867649574) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025179345) (lf 999900283084193824) (lf 123710025179345) (lf 123710025179345)) (lf 3424553))) (node (node (node (lf 188423) (lf 3457383) (lf 188423) (lf 188423)) (node (lf 162734700625958) (lf 8486421093999130017820) (lf 162734700625958) (lf 162734700625958)) (node (lf 59928820162573) (lf 6272559594774731063308) (lf 59928820162573) (lf 59928820162573)) (node (lf 66528037642343) (lf 7969903274725300846660) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1140957193) (lf 981870490002604060) (lf 1140957193) (lf 1140957193)) (node (lf 7583703057) (lf 9150620983040286703660) (lf 7583703057) (lf 7583703057)) (node (lf 14698586323) (lf 7969669061156398088212) (lf 14698586323) (lf 14698586323)) (lf 13651122103079349665842)) (node (node (lf 18143619768329) (lf 123158993657932) (lf 18143619768329) (lf 18143619768329)) (node (lf 855786745484361882) (lf 1035951073288568908) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 50033349713947) (lf 7969849206241004863510) (lf 50033349713947) (lf 50033349713947)) (lf 3227913)) (node (node (lf 4228112407) (lf 837769590141796376) (lf 4228112407) (lf 4228112407)) (node (lf 15369543813) (lf 6493920521460625080328) (lf 15369543813) (lf 15369543813)) (node (lf 9445746397716005126304) (lf 891813892429758502) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3522871)))) (node (node (node (node (lf 548869) (lf 3227975) (lf 548869) (lf 548869)) (node (lf 1297054836503805968) (lf 123159932780568) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 13356277897) (lf 7453178234893030866952) (lf 13356277897) (lf 13356277897)) (node (lf 13134604257418382426180) (lf 1044936280029069354) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 1400971) (lf 3473785) (lf 1400971) (lf 1400971)) (node (lf 26941055131661) (lf 1035913683719208988) (lf 26941055131661) (lf 26941055131661)) (node (lf 8117504253868195217548) (lf 7010456379322219577356) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 130857723248842)) (node (node (lf 7674638256168252833928) (lf 1026915282369413164) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 34638307581975) (lf 123157517041718) (lf 34638307581975) (lf 34638307581975)) (node (lf 972894631594852500) (lf 7969741118750436147220) (lf 972894631594852500) (lf 972894631594852500)) (lf 16712130743)) (node (node (lf 102815008776339) (lf 1035947770391609434) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819243169) (lf 9150621005030519259220) (lf 12819243169) (lf 12819243169)) (node (lf 6241820749) (lf 7453250302382673575962) (lf 6241820749) (lf 6241820749)) (lf 3162391))) (node (node (node (lf 1204359) (lf 3391829) (lf 1204359) (lf 1204359)) (node (lf 1859747) (lf 7822194192156302082076) (lf 1859747) (lf 1859747)) (node (lf 15638143113) (lf 7010555456314998652936) (lf 15638143113) (lf 15638143113)) (node (lf 108203214782563847118798918) (lf 7674755358550294872112) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7526974222789667537028) (lf 3473791) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130304007577741) (lf 8486340038001930223660) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448523) (lf 7231889365801174908940) (lf 14027448523) (lf 14027448523)) (lf 15906480301)) (node (node (lf 46731190509587) (lf 1026920779659116598) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802505322663) (lf 9150539925943575281722) (lf 135802505322663) (lf 135802505322663)) (node (lf 14966907031) (lf 8781559987581718446100) (lf 14966907031) (lf 14966907031)) (lf 761917)) (node (node (lf 51129505521677) (lf 1035953267949748324) (lf 51129505521677) (lf 51129505521677)) (node (lf 6644359235) (lf 1117019166458445926) (lf 6644359235) (lf 6644359235)) (node (lf 1576312102422429726) (lf 828753601639006240) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3522845))) (node (node (node (lf 4630683653) (lf 3318163) (lf 4630683653) (lf 4630683653)) (node (lf 6912663591) (lf 7527109337371195686940) (lf 6912663591) (lf 6912663591)) (node (lf 14698520779) (lf 7453376393276635529224) (lf 14698520779) (lf 14698520779)) (node (lf 131407143297191) (lf 972888582535184458) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695889) (lf 126452897726488) (lf 1695889) (lf 1695889)) (node (lf 12819243183) (lf 8412697176895033917484) (lf 12819243183) (lf 12819243183)) (node (lf 1513271052884082704) (lf 7969903243938975268876) (lf 1513271052884082704) (lf 1513271052884082704)) (lf 13577312605488510992432)) (node (node (lf 30238650343447) (lf 123157785665594) (lf 30238650343447) (lf 30238650343447)) (node (lf 11584834534455804051482) (lf 8043735291414593568844) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1777877) (lf 8560036930209727168534) (lf 1777877) (lf 1777877)) (lf 3252619)) (node (node (lf 990879889489084564) (lf 123155771523096) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11953940565911115702276) (lf 130854232694894) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 123710025113761) (lf 7453376406470775062560) (lf 123710025113761) (lf 123710025113761)) (lf 3195179))) (node (node (node (lf 1237127) (lf 3285391) (lf 1237127) (lf 1237127)) (node (lf 32438747504683) (lf 8412670146501176623132) (lf 32438747504683) (lf 32438747504683)) (node (lf 100344827939109294114897932) (lf 7231790286609372577804) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584161893) (lf 8191264204709729747014) (lf 7584161893) (lf 7584161893))) (node (node (lf 2214731785) (lf 85769423388683) (lf 2214731785) (lf 2214731785)) (node (lf 97318457409680) (lf 7822338321638029361206) (lf 97318457409680) (lf 97318457409680)) (node (lf 1728707) (lf 828747003763834900) (lf 1728707) (lf 1728707)) (lf 1859795)) (node (node (lf 48930482233365) (lf 112159515082828) (lf 48930482233365) (lf 48930482233365)) (node (lf 1564735) (lf 1026932872743518284) (lf 1564735) (lf 1564735)) (node (lf 122610379350219) (lf 7674755344256643710998) (lf 122610379350219) (lf 122610379350219)) (lf 3195149)) (node (node (lf 10805829783) (lf 1116992771199516696) (lf 10805829783) (lf 10805829783)) (node (lf 8412670172895966150788) (lf 7674512142180183867400) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6913040483) (lf 999900283486847014) (lf 6913040483) (lf 6913040483)) (lf 3506491)))) (node (node (node (node (lf 286731) (lf 3162443) (lf 286731) (lf 286731)) (node (lf 10805813393) (lf 125359358771224) (lf 10805813393) (lf 10805813393)) (node (lf 15638143175) (lf 828750301493461000) (lf 15638143175) (lf 15638143175)) (node (lf 15369789637) (lf 7453376411968333201450) (lf 15369789637) (lf 15369789637))) (node (node (lf 80999653353768227677749252) (lf 3219847) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068532865974057410602) (lf 7527091331768779194412) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 8707854109071898083468) (lf 6272613637970259607564) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 130857051963562)) (node (node (lf 1812127763) (lf 1116987273641295883) (lf 1812127763) (lf 1812127763)) (node (lf 11437512780695877238806) (lf 9150611981338590085174) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14564352199) (lf 7453277320681902964756) (lf 14564352199) (lf 14564352199)) (lf 2039929)) (node (node (lf 8043492070650799079562) (lf 1117012563684425818) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17248493729) (lf 123159932960858) (lf 17248493729) (lf 17248493729)) (node (lf 14832853205) (lf 891813891624452122) (lf 14832853205) (lf 14832853205)) (lf 3293463))) (node (node (node (lf 1335435) (lf 3211609) (lf 1335435) (lf 1335435)) (node (lf 12013887651) (lf 8486276978811053899804) (lf 12013887651) (lf 12013887651)) (node (lf 1044953874094915720) (lf 882806691161735176) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 131407277777123) (lf 8781623053369664536624) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 253969) (lf 126452897726475) (lf 253969) (lf 253969)) (node (lf 3288719403) (lf 8043699245025388494892) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 7674638245168773726220) (lf 13893198023) (lf 13893198023)) (lf 7584210991)) (node (node (lf 83418980732527781374738436) (lf 1035927976698888203) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653869361651925142) (lf 981886980865081402) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999917878626533526) (lf 7010456384819777716246) (lf 999917878626533526) (lf 999917878626533526)) (lf 1941725)) (node (node (lf 85837127663781805736280076) (lf 1117018059967332363) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15235326147) (lf 1117018059967430756) (lf 15235326147) (lf 15235326147)) (node (lf 15101321423) (lf 8560036935707285307424) (lf 15101321423) (lf 15101321423)) (lf 3277089))) (node (node (node (lf 13221568645) (lf 3391845) (lf 13221568645) (lf 13221568645)) (node (lf 1035923583015338118) (lf 8412553052910864777244) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 8191264170624869285896) (lf 1679437) (lf 1679437)) (node (lf 8781695141208057757862) (lf 1044953873154637912) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1302663) (lf 136348502523928) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 1026943871886327852) (lf 16040452267) (lf 16040452267)) (node (lf 15101206733) (lf 7969930265536739541004) (lf 15101206733) (lf 15101206733)) (lf 958563)) (node (node (lf 10256632915856606773254) (lf 1026922978950807610) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015911276715) (lf 954875278705459276) (lf 105015911276715) (lf 105015911276715)) (node (lf 2040025) (lf 8560081966206000955414) (lf 2040025) (lf 2040025)) (lf 3350935)) (node (node (lf 1302559) (lf 1116978477548142616) (lf 1302559) (lf 1302559)) (node (lf 117111747289283) (lf 6493884492663606050824) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709890896033) (lf 8781559994178788212768) (lf 123709890896033) (lf 123709890896033)) (lf 3391789))) (node (node (node (lf 1677795333) (lf 3441009) (lf 1677795333) (lf 1677795333)) (node (lf 10994520702001000833034) (lf 1008926173768138780) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 114912724082829) (lf 7969660049559096819724) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257893) (lf 8191327257303536304202) (lf 15638257893) (lf 15638257893))) (node (node (lf 5436088337) (lf 819749699241558060) (lf 5436088337) (lf 5436088337)) (node (lf 1466531) (lf 918834387058524214) (lf 1466531) (lf 1466531)) (node (lf 1744981) (lf 6272613642368306118676) (lf 1744981) (lf 1744981)) (lf 991349)) (node (node (lf 32437673631771) (lf 981901276328181844) (lf 32437673631771) (lf 32437673631771)) (node (lf 11732412989545260630046) (lf 1117004865827897420) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610245066907) (lf 8781559988681230073878) (lf 122610245066907) (lf 122610245066907)) (lf 3326221)) (node (node (lf 12819095707) (lf 123157785034776) (lf 12819095707) (lf 12819095707)) (node (lf 1468229558381068294) (lf 5903633718300100444168) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 1876195) (lf 7969849215037097885734) (lf 1876195) (lf 1876195)) (lf 3244351)))) (node (node (node (node (lf 548899) (lf 3342667) (lf 548899) (lf 548899)) (node (lf 1008894837821505680) (lf 1035953265466703896) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15638077637) (lf 8560009900915381501960) (lf 15638077637) (lf 15638077637)) (node (lf 15906676933) (lf 909828291610361904) (lf 15906676933) (lf 15906676933))) (node (node (lf 95118293082253) (lf 3441021) (lf 95118293082253) (lf 95118293082253)) (node (lf 11068532865974057410572) (lf 8412535047308448284716) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 6376005711) (lf 7969714092754625363980) (lf 6376005711) (lf 6376005711)) (lf 7584194605)) (node (node (lf 14161191059) (lf 918834388602028086) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 8043699252721969889338) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967054487) (lf 972878684514615316) (lf 14967054487) (lf 14967054487)) (lf 1693419988130267224)) (node (node (lf 1286173) (lf 126458870415371) (lf 1286173) (lf 1286173)) (node (lf 140750240546976) (lf 9150612001129799385178) (lf 140750240546976) (lf 140750240546976)) (node (lf 15101305037) (lf 1044936278955327514) (lf 15101305037) (lf 15101305037)) (lf 3244315))) (node (node (node (lf 1597603) (lf 3359067) (lf 1597603) (lf 1597603)) (node (lf 1417349) (lf 7527091322972686172188) (lf 1417349) (lf 1417349)) (node (lf 50032947060803) (lf 999900281473581064) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407277777095) (lf 936856486981271620) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 385055) (lf 102263909990424) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 918828889500385324) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 909828289194442764) (lf 16040714439) (lf 16040714439)) (lf 16040911055)) (node (node (lf 14295408787) (lf 100064887177270) (lf 14295408787) (lf 14295408787)) (node (lf 16711622839) (lf 123157785477178) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568218308758) (lf 828750302432985110) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 210014640652350)) (node (node (lf 88521223397517) (lf 1117019160485757030) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161633475) (lf 765696606900404250) (lf 14161633475) (lf 14161633475)) (node (lf 1008928926708908190) (lf 882806692772347936) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3260711))) (node (node (node (lf 1220741) (lf 3539301) (lf 1220741) (lf 1220741)) (node (lf 3288653833) (lf 7822338307344378200092) (lf 3288653833) (lf 3288653833)) (node (lf 42336231399437) (lf 5534689831825006821388) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908841) (lf 7674755366246876266558) (lf 1908841) (lf 1908841))) (node (node (lf 1695903) (lf 819740903416971292) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 8486529189186280128556) (lf 1450033) (lf 1450033)) (node (lf 1008921229322190992) (lf 828744804740546580) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 974899)) (node (node (lf 819742003734659206) (lf 1116994970222805003) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 104466155454634) (lf 8486484170782192386124) (lf 104466155454634) (lf 104466155454634)) (node (lf 1794139) (lf 972878684648833046) (lf 1794139) (lf 1794139)) (lf 3547567)) (node (node (lf 6375612447) (lf 123156845395992) (lf 6375612447) (lf 6375612447)) (node (lf 15369609413) (lf 8559919828922833928200) (lf 15369609413) (lf 15369609413)) (node (lf 141302345375905) (lf 7010555472807673069606) (lf 141302345375905) (lf 141302345375905)) (lf 3211569))) (node (node (node (lf 79174032212100) (lf 3359091) (lf 79174032212100) (lf 79174032212100)) (node (lf 102815948431523) (lf 9150566931048665137180) (lf 102815948431523) (lf 102815948431523)) (node (lf 121509793849485) (lf 5682272791614206427148) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040960227) (lf 8560262142076933308496) (lf 16040960227) (lf 16040960227))) (node (node (lf 11879456909) (lf 954857684640038923) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 954863184077553718) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632852) (lf 7453205263087864905748) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 991351)) (node (node (lf 85232590831888008332066826) (lf 1035944469373550603) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819292335) (lf 9150566961834990714964) (lf 12819292335) (lf 12819292335)) (node (lf 999920078253867162) (lf 828750302701420570) (lf 999920078253867162) (lf 999920078253867162)) (lf 3260687)) (node (node (lf 14966841503) (lf 1116994970222805016) (lf 14966841503) (lf 14966841503)) (node (lf 1630403) (lf 7010438362724686807048) (lf 1630403) (lf 1630403)) (node (lf 15504007363) (lf 7674755353052736733222) (lf 15504007363) (lf 15504007363)) (lf 3547567))))) (node (node (node (node (node (lf 90117) (lf 3342661) (lf 90117) (lf 90117)) (node (lf 1297054836638056472) (lf 123159530078232) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 14027382981) (lf 8559964864919107715080) (lf 14027382981) (lf 14027382981)) (node (lf 107598678076773038304280644) (lf 7453277332776530870314) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 614411) (lf 3408249) (lf 614411) (lf 614411)) (node (lf 12550758563) (lf 8486529180390187106332) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323533) (lf 6125012663782550487052) (lf 130306155323533) (lf 130306155323533)) (lf 16040878251)) (node (node (lf 11879587985) (lf 123156845395979) (lf 11879587985) (lf 11879587985)) (node (lf 1515669) (lf 9150566945342316298294) (lf 1515669) (lf 1515669)) (node (lf 119311307415701) (lf 828753600833699860) (lf 119311307415701) (lf 119311307415701)) (lf 7986798647)) (node (node (lf 102814874558611) (lf 123159933182042) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819308721) (lf 8486529211176512684116) (lf 12819308721) (lf 12819308721)) (node (lf 6241869909) (lf 7231871359099246788634) (lf 6241869909) (lf 6241869909)) (lf 3227925))) (node (node (node (lf 1335429) (lf 3244369) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 6715389547731715719196) (lf 1368227) (lf 1368227)) (node (lf 15638143185) (lf 8560036922513145774088) (lf 15638143185) (lf 15638143185)) (node (lf 57731273252903) (lf 7453367408067613327408) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112711552835717) (lf 3383707) (lf 112711552835717) (lf 112711552835717)) (node (lf 15906218155) (lf 8043618180232095678508) (lf 15906218155) (lf 15906218155)) (node (lf 6375989319) (lf 7674593209172499939340) (lf 6375989319) (lf 6375989319)) (lf 1941709)) (node (node (lf 14161240211) (lf 981884783653765174) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841239) (lf 1008922877246472250) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967005335) (lf 7674755343157132083220) (lf 14967005335) (lf 14967005335)) (lf 1153058409375531192)) (node (node (lf 33537051025421) (lf 136354475212811) (lf 33537051025421) (lf 33537051025421)) (node (lf 5033730115) (lf 125359358869604) (lf 5033730115) (lf 5033730115)) (node (lf 8265136760400524181660) (lf 8560199061995336056858) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3391773))) (node (node (node (lf 4630585349) (lf 3211615) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 8486322014807327686684) (lf 1368103) (lf 1368103)) (node (lf 13893214411) (lf 8560145008904202862600) (lf 13893214411) (lf 13893214411)) (node (lf 131407143526567) (lf 1044943977549987910) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1187975) (lf 125351036649479) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 954857686519414828) (lf 7449600047) (lf 7449600047)) (node (lf 1513254010252525584) (lf 7453367388276404027404) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 62129856716849)) (node (node (lf 954848892909928580) (lf 954865384912748602) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638576050203) (lf 1035930176393625658) (lf 34638576050203) (lf 34638576050203)) (node (lf 189124053770264) (lf 828753600967917590) (lf 189124053770264) (lf 189124053770264)) (lf 3195139)) (node (node (lf 121506840682637) (lf 136348770959472) (lf 121506840682637) (lf 121506840682637)) (node (lf 11953868503918561476612) (lf 1071947978631921702) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 141302345490649) (lf 1044936279357980704) (lf 141302345490649) (lf 141302345490649)) (lf 3457321))) (node (node (node (lf 319495) (lf 3539303) (lf 319495) (lf 319495)) (node (lf 162734700544008) (lf 918820093407363100) (lf 162734700544008) (lf 162734700544008)) (node (lf 51132458639373) (lf 6493920523659648335884) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584161895) (lf 8560199085085080240196) (lf 7584161895) (lf 7584161895))) (node (node (lf 2214731789) (lf 123155772432412) (lf 2214731789) (lf 2214731789)) (node (lf 11216124826914795126800) (lf 1116987273641852972) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295916739) (lf 8559964871516177481748) (lf 14295916739) (lf 14295916739)) (lf 2023651)) (node (node (lf 48930482233367) (lf 1026932874555457612) (lf 48930482233367) (lf 48930482233367)) (node (lf 4094124077) (lf 123158993436748) (lf 4094124077) (lf 4094124077)) (node (lf 12765570287955625001034) (lf 7453367393773962166294) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3260681)) (node (node (lf 6375596055) (lf 123157516566552) (lf 6375596055) (lf 6375596055)) (node (lf 125908377247941) (lf 828743704423596040) (lf 125908377247941) (lf 125908377247941)) (node (lf 9445746397715736690848) (lf 909828290939273254) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3359035)))) (node (node (node (node (lf 155655) (lf 3260743) (lf 155655) (lf 155655)) (node (lf 10805829789) (lf 1026940568519524376) (lf 10805829789) (lf 10805829789)) (node (lf 14564335815) (lf 7969687068957837836296) (lf 14564335815) (lf 14564335815)) (node (lf 13134604257418583777348) (lf 1071957877793341482) (lf 13134604257418583777348) (lf 13134604257418583777348))) (node (node (lf 1663115) (lf 3506553) (lf 1663115) (lf 1663115)) (node (lf 33538124898317) (lf 9150620974244193681436) (lf 33538124898317) (lf 33538124898317)) (node (lf 8707800064226900869260) (lf 7231817308207136849932) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 130857723248810)) (node (node (lf 1204243) (lf 1035922479140667403) (lf 1204243) (lf 1204243)) (node (lf 11437260579116744491030) (lf 1117015865104990262) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 990909030104334484) (lf 8560036929110215540756) (lf 990909030104334484) (lf 990909030104334484)) (lf 2023655)) (node (node (lf 120409073901723) (lf 119854284357643) (lf 120409073901723) (lf 120409073901723)) (node (lf 17248542881) (lf 1117009263874408532) (lf 17248542881) (lf 17248542881)) (node (lf 6241820701) (lf 828759098794573850) (lf 6241820701) (lf 6241820701)) (lf 3211543))) (node (node (node (lf 1335431) (lf 3424597) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 8043555121041219354652) (lf 11476983971) (lf 11476983971)) (node (lf 1044953874766020804) (lf 7453277314084833198088) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 108203214782563847118798886) (lf 7969903263730184568880) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7527046280383705464964) (lf 3539327) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 15906218125) (lf 837764096207568940) (lf 15906218125) (lf 15906218125)) (node (lf 14027448519) (lf 7453250294686092181516) (lf 14027448519) (lf 14027448519)) (lf 1957999)) (node (node (lf 46731190542357) (lf 1026920777309929483) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802505322647) (lf 1008926175781404730) (lf 135802505322647) (lf 135802505322647)) (node (lf 16577716375) (lf 8560262109091584475156) (lf 16577716375) (lf 16577716375)) (lf 1711431637323710524)) (node (node (lf 33537050976269) (lf 125351842578443) (lf 33537050976269) (lf 33537050976269)) (node (lf 13356277955) (lf 136354475212912) (lf 13356277955) (lf 13356277955)) (node (lf 15101321435) (lf 7305658338692754096160) (lf 15101321435) (lf 15101321435)) (lf 3178785))) (node (node (node (lf 9463472261) (lf 3342687) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 7822257242551085383708) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698537163) (lf 7969885227341442498568) (lf 14698537163) (lf 14698537163)) (node (lf 135805189808295) (lf 999910180299456586) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302667) (lf 126450682494987) (lf 1302667) (lf 1302667)) (node (lf 16040468655) (lf 8486484153190006341676) (lf 16040468655) (lf 16040468655)) (node (lf 14027448525) (lf 8191264172823892541452) (lf 14027448525) (lf 14027448525)) (lf 13577312605488510795824)) (node (node (lf 84022336846697872777953286) (lf 123157785034763) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11584834534455803985946) (lf 1008922878454431820) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 16711885013) (lf 7453250300183650320406) (lf 16711885013) (lf 16711885013)) (lf 3260675)) (node (node (lf 990879889489084556) (lf 1026906483658555416) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13758931139) (lf 909831586185822270) (lf 13758931139) (lf 13758931139)) (node (lf 141302345490593) (lf 7674755349754201849888) (lf 141302345490593) (lf 141302345490593)) (lf 3244331))) (node (node (node (lf 1368199) (lf 3309935) (lf 1368199) (lf 1368199)) (node (lf 32438613270563) (lf 8486457122796149047324) (lf 32438613270563) (lf 32438613270563)) (node (lf 114912724082885) (lf 7305577262904345001996) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121032805) (lf 8781560015069509140550) (lf 8121032805) (lf 8121032805))) (node (node (lf 3288473609) (lf 85771236016156) (lf 3288473609) (lf 3288473609)) (node (lf 3959873587) (lf 8043699250522946633782) (lf 3959873587) (lf 3959873587)) (node (lf 1728659) (lf 7010456383720266088468) (lf 1728659) (lf 1728659)) (lf 1859763)) (node (node (lf 48929945329673) (lf 1117004866834595916) (lf 48929945329673) (lf 48929945329673)) (node (lf 4228341815) (lf 9150611993433217990732) (lf 4228341815) (lf 4228341815)) (node (lf 122610379350171) (lf 7969903249436533407766) (lf 122610379350171) (lf 122610379350171)) (lf 3244301)) (node (node (lf 12819112095) (lf 918836583665713176) (lf 12819112095) (lf 12819112095)) (node (lf 1630279) (lf 7969660047360073564168) (lf 1630279) (lf 1630279)) (node (lf 6913024067) (lf 1044936279760633894) (lf 6913024067) (lf 6913024067)) (lf 3522875)))) (node (node (node (node (lf 548875) (lf 3195211) (lf 548875) (lf 548875)) (node (lf 123705863938193) (lf 126458870415384) (lf 123705863938193) (lf 123705863938193)) (node (lf 14564253833) (lf 7453205256490795139080) (lf 14564253833) (lf 14564253833)) (node (lf 130307766132933) (lf 7674755355251759988778) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 81000833945388945089052676) (lf 3375485) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068532859376786292748) (lf 7822239236948668891180) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1695823) (lf 828750301761896460) (lf 1695823) (lf 1695823)) (lf 1941613)) (node (node (lf 10134659219) (lf 1116987274916986924) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503480342) (lf 9150620988537844842550) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14564352151) (lf 7969786154746709934100) (lf 14564352151) (lf 14564352151)) (lf 13872496543863466164312)) (node (node (lf 8043618172539944263818) (lf 125359359058020) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 17248428193) (lf 1117015867520909402) (lf 17248428193) (lf 17248428193)) (node (lf 14832853197) (lf 909828290133966874) (lf 14832853197) (lf 14832853197)) (lf 3326231))) (node (node (node (lf 1597579) (lf 3227993) (lf 1597579) (lf 1597579)) (node (lf 15235113123) (lf 774704905331245084) (lf 15235113123) (lf 15235113123)) (node (lf 1044953874766020744) (lf 891813890416492552) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 128108608643271) (lf 909831590682116158) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 385041) (lf 94567328481304) (lf 385041) (lf 385041)) (node (lf 3288719399) (lf 1008918478260371500) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 8560081960708442816524) (lf 14966972619) (lf 14966972619)) (lf 7449927759)) (node (node (lf 10182981044251920580612) (lf 1035927979182309430) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076626847213796245654) (lf 9150566947541339553850) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568621060246) (lf 7453178242589612261398) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 17181802716)) (node (node (lf 85837127663780156267462668) (lf 1117018061242564708) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13624729795) (lf 1117019159479058534) (lf 13624729795) (lf 13624729795)) (node (lf 15101321375) (lf 7453250305681208459296) (lf 15101321375) (lf 15101321375)) (lf 3326241))) (node (node (node (lf 10000375941) (lf 3424613) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981061849222) (lf 8486340029205837201436) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388921925) (lf 8560199052099731406856) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076843046387410583718) (lf 1071984267011932264) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1433735) (lf 136348770959384) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 1035951071141085228) (lf 12819226791) (lf 12819226791)) (node (lf 14027432081) (lf 5682272796012252938260) (lf 14027432081) (lf 14027432081)) (lf 958547)) (node (node (lf 10671546515) (lf 1035930175722176523) (lf 10671546515) (lf 10671546515)) (node (lf 105015911276699) (lf 9150539935839179931724) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272277) (lf 882806692101259286) (lf 15101272277) (lf 15101272277)) (lf 3449251)) (node (node (lf 2214846491) (lf 837764092583575576) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311491) (lf 7231754255613330292744) (lf 125907840311491) (lf 125907840311491)) (node (lf 141302345441489) (lf 828755801064947750) (lf 141302345441489) (lf 141302345441489)) (lf 3440941))) (node (node (node (lf 1677860873) (lf 3457393) (lf 1677860873) (lf 1677860873)) (node (lf 10994520702000933650442) (lf 8412697168098940895260) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121509793849541) (lf 8191020978444014092300) (lf 121509793849541) (lf 121509793849541)) (node (lf 16712016103) (lf 8560262138778398425162) (lf 16712016103) (lf 16712016103))) (node (node (lf 5436219409) (lf 819749699509993516) (lf 5436219409) (lf 5436219409)) (node (lf 1466515) (lf 9150503894947532996662) (lf 1466515) (lf 1466515)) (node (lf 46734814781461) (lf 6493974571253223391252) (lf 46734814781461) (lf 46734814781461)) (lf 958565)) (node (node (lf 50031738724379) (lf 123159530528852) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325111) (lf 1008926177526235220) (lf 12819325111) (lf 12819325111)) (node (lf 122610245001371) (lf 8560262110191096102934) (lf 122610245001371) (lf 122610245001371)) (lf 3162383)) (node (node (lf 14966579355) (lf 1026922976333217816) (lf 14966579355) (lf 14966579355)) (node (lf 1468229558850871302) (lf 6124994647185017716744) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 15369789635) (lf 8560145025396877279270) (lf 15369789635) (lf 15369789635)) (lf 3277119)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 125351842578456) (lf 1335331) (lf 1335331)) (node (lf 14027366537) (lf 828753600028393480) (lf 14027366537) (lf 14027366537)) (node (lf 1062977070778040516) (lf 1044936280431722544) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 112710479126669) (lf 3473789) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879686315) (lf 819749697698054188) (lf 11879686315) (lf 11879686315)) (node (lf 7449747535) (lf 8560009903114404757516) (lf 7449747535) (lf 7449747535)) (lf 7315693645)) (node (node (lf 10403111059) (lf 918834388870463542) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091735) (lf 1008918479199895610) (lf 105015777091735) (lf 105015777091735)) (node (lf 16577667271) (lf 7453340371076686266388) (lf 16577667271) (lf 16577667271)) (lf 136904835801273)) (node (node (lf 18143888236565) (lf 15033491568) (lf 18143888236565) (lf 18143888236565)) (node (lf 140750240481440) (lf 1035947768579670106) (lf 140750240481440) (lf 140750240481440)) (node (lf 15101304989) (lf 7453340374375221149722) (lf 15101304989) (lf 15101304989)) (lf 3277083))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1876141) (lf 7822239228152575868956) (lf 1876141) (lf 1876141)) (node (lf 99739700883462732043010058) (lf 1044936277747367944) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407277777063) (lf 999906881764573252) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 647199) (lf 119856096296984) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 9150503889449974857772) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 936849886958714892) (lf 16040845519) (lf 16040845519)) (lf 16040911023)) (node (node (lf 10537312389) (lf 1116992772206690358) (lf 10537312389) (lf 10537312389)) (node (lf 16711622839) (lf 1117015865373425722) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 7453205264187376533526) (lf 1777753) (lf 1777753)) (lf 210014640521278)) (node (node (lf 86322065875085) (lf 1117019159478976523) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235375299) (lf 855771897982861344) (lf 15235375299) (lf 15235375299)) (node (lf 123710025212121) (lf 891813892027105312) (lf 123710025212121) (lf 123710025212121)) (lf 3309863))) (node (node (node (lf 13221666949) (lf 3359079) (lf 13221666949) (lf 13221666949)) (node (lf 7046832167) (lf 8043699236229295472668) (lf 7046832167) (lf 7046832167)) (node (lf 51132727140421) (lf 5682263784414951669772) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129454243941) (lf 7969903271426765963326) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1695919) (lf 837755301926486044) (lf 1695919) (lf 1695919)) (node (lf 3288719405) (lf 1026915280557473836) (lf 3288719405) (lf 3288719405)) (node (lf 1728595) (lf 7010438369321756573716) (lf 1728595) (lf 1728595)) (lf 811091)) (node (node (lf 18143619768341) (lf 1116994971498381370) (lf 18143619768341) (lf 18143619768341)) (node (lf 104466155454618) (lf 981896876469731404) (lf 104466155454618) (lf 104466155454618)) (node (lf 52233044189211) (lf 1044936278686892054) (lf 52233044189211) (lf 52233044189211)) (lf 3383707)) (node (node (lf 2080595991) (lf 1026915279751708696) (lf 2080595991) (lf 2080595991)) (node (lf 13758931077) (lf 5534689829625983565832) (lf 13758931077) (lf 13758931077)) (node (lf 9445746397716005191888) (lf 7453277330577507614758) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3359031))) (node (node (node (lf 1138699) (lf 3424627) (lf 1138699) (lf 1138699)) (node (lf 11611234467) (lf 1026943870812586012) (lf 11611234467) (lf 11611234467)) (node (lf 130305886871693) (lf 5903633720499123699724) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040960203) (lf 8781623070961850581072) (lf 16040960203) (lf 16040960203))) (node (node (lf 14026940557) (lf 954857688331354156) (lf 14026940557) (lf 14026940557)) (node (lf 12550824099) (lf 9150539923744552026166) (lf 12550824099) (lf 12550824099)) (node (lf 102762974708232082422267924) (lf 7674566191972782178324) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 8121147495)) (node (node (lf 85232590957989897477251082) (lf 116557293158484) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12819292319) (lf 1026943874570682452) (lf 12819292319) (lf 12819292319)) (node (lf 999920078253801626) (lf 7010483408616565243930) (lf 999920078253801626) (lf 999920078253801626)) (lf 3293455)) (node (node (lf 8191210140627843104918) (lf 123158993141784) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15503777987) (lf 7305586267904576503816) (lf 15503777987) (lf 15503777987)) (node (lf 15504007331) (lf 7969903258232626429990) (lf 15504007331) (lf 15504007331)) (lf 3178821))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 155653) (lf 155653)) (node (lf 1297054836638056464) (lf 1026937269984591896) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 14564253893) (lf 828747002958528520) (lf 14564253893) (lf 14564253893)) (node (lf 13134604257418583777378) (lf 891813892698193962) (lf 13134604257418583777378) (lf 13134604257418583777378))) (node (node (lf 1155211) (lf 3424633) (lf 1155211) (lf 1155211)) (node (lf 6862972516324592599178) (lf 1026906484464451612) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130305886822541) (lf 6272586616372495335436) (lf 130305886822541) (lf 130305886822541)) (lf 16040681643)) (node (node (lf 14027071633) (lf 123156846174252) (lf 14027071633) (lf 14027071633)) (node (lf 12349489300) (lf 1026943872557416502) (lf 12349489300) (lf 12349489300)) (node (lf 990910679573217476) (lf 7231871355800711905300) (lf 990910679573217476) (lf 990910679573217476)) (lf 16712130791)) (node (node (lf 120407060603027) (lf 1026940571136852058) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819308705) (lf 1026937270790029396) (lf 12819308705) (lf 12819308705)) (node (lf 6241869901) (lf 7453232287984164061210) (lf 6241869901) (lf 6241869901)) (lf 3277077))) (node (node (node (lf 1597573) (lf 3260753) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 6862963500321660567580) (lf 1400995) (lf 1400995)) (node (lf 14564335753) (lf 7453250292487068925960) (lf 14564335753) (lf 14564335753)) (node (lf 61029808136231) (lf 8560172052492199690288) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112711552966797) (lf 3408255) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879686285) (lf 1008908582655574060) (lf 11879686285) (lf 11879686285)) (node (lf 7449731143) (lf 8560036924712169029644) (lf 7449731143) (lf 7449731143)) (lf 1941677)) (node (node (lf 7748434236364146507923) (lf 123157517230134) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 8412670162993851039802) (lf 100617327796375) (lf 100617327796375)) (node (lf 14161600663) (lf 8191264177221939052564) (lf 14161600663) (lf 14161600663)) (lf 893021)) (node (node (lf 18143888187405) (lf 136354475368568) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033746499) (lf 1117018066946818148) (lf 5033746499) (lf 5033746499)) (node (lf 1826911) (lf 8781559990880253329434) (lf 1826911) (lf 1826911)) (lf 3440925))) (node (node (node (lf 1409392645) (lf 3244383) (lf 1409392645) (lf 1409392645)) (node (lf 3691372583) (lf 819740901605031964) (lf 3691372583) (lf 3691372583)) (node (lf 120410282221763) (lf 7453367386077380771848) (lf 120410282221763) (lf 120410282221763)) (node (lf 127008828350631) (lf 1071965575314260038) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302673) (lf 125353386082328) (lf 1302673) (lf 1302673)) (node (lf 11879702699) (lf 9150539918246993887276) (lf 11879702699) (lf 11879702699)) (node (lf 12396716465226540220432) (lf 7453376395475658784780) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 62129454063665)) (node (node (lf 1237015) (lf 981886982677020730) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 9150620990736868098106) (lf 32439015923739) (lf 32439015923739)) (node (lf 1549304248486494232) (lf 7453232285785140805654) (lf 1549304248486494232) (lf 1549304248486494232)) (lf 3219847)) (node (node (lf 121506572181645) (lf 774704900767711256) (lf 121506572181645) (lf 121506572181645)) (node (lf 11953940561512599404548) (lf 101166881873968) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 123710025179297) (lf 1071957877122252832) (lf 123710025179297) (lf 123710025179297)) (lf 3522857))) (node (node (node (lf 581639) (lf 3162479) (lf 581639) (lf 581639)) (node (lf 162734700625928) (lf 9150503880653881835548) (lf 162734700625928) (lf 162734700625928)) (node (lf 100344827939109294114947140) (lf 828743704692031500) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8121032807) (lf 7674755370644922777670) (lf 8121032807) (lf 8121032807))) (node (node (lf 3288473613) (lf 1026906486276390940) (lf 3288473613) (lf 3288473613)) (node (lf 11879702701) (lf 7822257256844736544822) (lf 11879702701) (lf 11879702701)) (node (lf 14295916691) (lf 6125012668180596998164) (lf 14295916691) (lf 14295916691)) (lf 2023635)) (node (node (lf 48929945346057) (lf 1035940071326973963) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094124061) (lf 1117015866581385292) (lf 4094124061) (lf 4094124061)) (node (lf 12765570287955625000986) (lf 7674728322658879438870) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3326217)) (node (node (lf 6375858207) (lf 1026920777309929496) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289221) (lf 7010429355525432049672) (lf 117111747289221) (lf 117111747289221)) (node (lf 9445746396616225063072) (lf 936849888703545382) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3391803)))) (node (node (node (node (lf 548871) (lf 3293511) (lf 548871) (lf 548871)) (node (lf 123705863954589) (lf 1035947767908483096) (lf 123705863954589) (lf 123705863954589)) (node (lf 15638077639) (lf 6125039683181291503624) (lf 15638077639) (lf 15638077639)) (node (lf 15638241507) (lf 7453340383171314171946) (lf 15638241507) (lf 15638241507))) (node (node (lf 1155085) (lf 3539321) (lf 1155085) (lf 1155085)) (node (lf 59926403964941) (lf 1116978477548830748) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854109071898132620) (lf 7453178237092054122508) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 130857723052202)) (node (node (lf 1543675923) (lf 94565516541963) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578662) (lf 8486529194683838267446) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 990910679573102740) (lf 8781397857995132813332) (lf 990910679573102740) (lf 990910679573102740)) (lf 16577781943)) (node (node (lf 120409073868947) (lf 119856096477274) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416589985) (lf 1026943874973335642) (lf 12416589985) (lf 12416589985)) (node (lf 6241755165) (lf 7453277323980437848090) (lf 6241755165) (lf 6241755165)) (lf 3227927))) (node (node (node (lf 1597575) (lf 3490133) (lf 1597575) (lf 1597575)) (node (lf 12013854883) (lf 1008900885000323100) (lf 12013854883) (lf 12013854883)) (node (lf 972891882010476680) (lf 7969786148149640167432) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 108203214755541699262988326) (lf 7969930285327948841008) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 7527046286980976582794) (lf 85771235328007) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062946280693907596) (lf 9150422824656682041388) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966989007) (lf 828759097855049740) (lf 14966989007) (lf 14966989007)) (lf 7584211047)) (node (node (lf 46731190509573) (lf 1026920779927552054) (lf 46731190509573) (lf 46731190509573)) (node (lf 7010591510958326464662) (lf 8412697184591615311930) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577519767) (lf 5903651740395191353366) (lf 16577519767) (lf 16577519767)) (lf 2105581)) (node (node (lf 51129237020685) (lf 125353654616164) (lf 51129237020685) (lf 51129237020685)) (node (lf 13624713411) (lf 1035953266137808996) (lf 13624713411) (lf 13624713411)) (node (lf 123710025195727) (lf 7453232291282698944544) (lf 123710025195727) (lf 123710025195727)) (lf 3211553))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (node (lf 127005875298467) (lf 8043618171436002656284) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698504387) (lf 7674755336560062316552) (lf 14698504387) (lf 14698504387)) (node (lf 9076870068535266394310) (lf 1044946176573243466) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1433739) (lf 7516389383) (lf 1433739) (lf 1433739)) (node (lf 11745452199) (lf 981879284283686956) (lf 11745452199) (lf 11745452199)) (node (lf 123709085573325) (lf 8560199054298754662412) (lf 123709085573325) (lf 123709085573325)) (lf 13577312604388730732592)) (node (node (lf 10256524826167014998022) (lf 123157785698362) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11584825526706189451290) (lf 8412670172889455689804) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1843417) (lf 7453277321781414592534) (lf 1843417) (lf 1843417)) (lf 3285391)) (node (node (lf 990878240020267148) (lf 1035913683047514136) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14295802051) (lf 5460866824533992112136) (lf 14295802051) (lf 14295802051)) (node (lf 123709890961617) (lf 7969903254934091546656) (lf 123709890961617) (lf 123709890961617)) (lf 3260715))) (node (node (node (lf 1630343) (lf 3375473) (lf 1630343) (lf 1630343)) (node (lf 90067113590792198824411146) (lf 954848890426392604) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510062301387) (lf 7453151215494289850380) (lf 121510062301387) (lf 121510062301387)) (node (lf 8121098345) (lf 7969930299621600002122) (lf 8121098345) (lf 8121098345))) (node (node (lf 5435957257) (lf 1116978477548142603) (lf 5435957257) (lf 5435957257)) (node (lf 1499315) (lf 1008918478931460150) (lf 1499315) (lf 1499315)) (node (lf 14698569923) (lf 7453178241490100633620) (lf 14698569923) (lf 14698569923)) (lf 1728691)) (node (node (lf 48930482233353) (lf 1117004865827602443) (lf 48930482233353) (lf 48930482233353)) (node (lf 4228341791) (lf 1035940071998275660) (lf 4228341791) (lf 4228341791)) (node (lf 121510733373595) (lf 8191264178321450680342) (lf 121510733373595) (lf 121510733373595)) (lf 3260685)) (node (node (lf 14966595743) (lf 954865381221548056) (lf 14966595743) (lf 14966595743)) (node (lf 1468216364241534982) (lf 8559955857719852957704) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 6913024035) (lf 1071957877524906022) (lf 6913024035) (lf 6913024035)) (lf 3162431)))) (node (node (node (node (lf 286739) (lf 3244363) (lf 286739) (lf 286739)) (node (lf 15100813469) (lf 15033303064) (lf 15100813469) (lf 15100813469)) (node (lf 15637995657) (lf 7674566185375712411656) (lf 15637995657) (lf 15637995657)) (node (lf 15906709733) (lf 7969903260431649685546) (lf 15906709733) (lf 15906709733))) (node (node (lf 81000834017446539126980612) (lf 3391869) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651596) (lf 8043600165833586163756) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436465227) (lf 7010483400919983849484) (lf 5436465227) (lf 5436465227)) (lf 7584194661)) (node (node (lf 10403094675) (lf 837769595309211702) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 1116992771199991862) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967054535) (lf 8560081965106489327636) (lf 14967054535) (lf 14967054535)) (lf 1693419988264583272)) (node (node (lf 8043618171440365453450) (lf 125359359090788) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 104465954111648) (lf 8486529214475047567450) (lf 104465954111648) (lf 104465954111648)) (node (lf 14832853149) (lf 936849887898239002) (lf 14832853149) (lf 14832853149)) (lf 3162395))) (node (node (node (lf 1335443) (lf 3277145) (lf 1335443) (lf 1335443)) (node (lf 1417379) (lf 9150359765465805717532) (lf 1417379) (lf 1417379)) (node (lf 1044953874766004360) (lf 909828288926007304) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 128108608643239) (lf 1044939579503476798) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 647185) (lf 100064618266648) (lf 647185) (lf 647185)) (node (lf 4228259887) (lf 8412634126500250615852) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 855785093665898508) (lf 16040714443) (lf 16040714443)) (lf 7449927727)) (node (node (lf 10537312403) (lf 100063074762759) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651826838) (lf 1026943872825851962) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108004269683425430) (lf 7969687076654419230742) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 7449862207)) (node (node (lf 85837127663781805736230924) (lf 126451354222603) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14161600707) (lf 792710508083281932) (lf 14161600707) (lf 14161600707)) (node (lf 14967070927) (lf 7453277327278972731424) (lf 14967070927) (lf 14967070927)) (lf 3211559))) (node (node (node (lf 1155205) (lf 3457381) (lf 1155205) (lf 1155205)) (node (lf 1035927981531652230) (lf 837755300114546716) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388921869) (lf 8781559980984648679432) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076870068535266164902) (lf 7453367415764194721854) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1695879) (lf 774704907143184412) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 123156845953068) (lf 16040452263) (lf 16040452263)) (node (lf 123709085556881) (lf 5903633724897170210836) (lf 123709085556881) (lf 123709085556881)) (lf 974947)) (node (node (lf 12282159251) (lf 102262098051083) (lf 12282159251) (lf 12282159251)) (node (lf 105015911211163) (lf 1008926176989364300) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885013) (lf 891813891356016662) (lf 16711885013) (lf 16711885013)) (lf 3482023)) (node (node (lf 2214846487) (lf 918828887084204056) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182403) (lf 7453115184498247565320) (lf 125908377182403) (lf 125908377182403)) (node (lf 123709622460577) (lf 7453250308979743342630) (lf 123709622460577) (lf 123709622460577)) (lf 3457325))) (node (node (node (lf 9739988966106397196292) (lf 3482023) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 102816082665643) (lf 8486484144393913319452) (lf 102816082665643) (lf 102816082665643)) (node (lf 130305886871749) (lf 8559955859918876213260) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712016101) (lf 8781623067663315697738) (lf 16712016101) (lf 16712016101))) (node (node (lf 9731940489) (lf 837764098019508268) (lf 9731940489) (lf 9731940489)) (node (lf 12550856883) (lf 1008922876978036790) (lf 12550856883) (lf 12550856883)) (node (lf 48933972254741) (lf 828750302298767380) (lf 48933972254741) (lf 48933972254741)) (lf 958549)) (node (node (lf 50031738740763) (lf 1026937272601968724) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325103) (lf 8412697198885266473044) (lf 12819325103) (lf 12819325103)) (node (lf 120410684874907) (lf 6125039693076896153626) (lf 120410684874907) (lf 120410684874907)) (lf 3211535)) (node (node (lf 12819095703) (lf 1035930175722176536) (lf 12819095703) (lf 12819095703)) (node (lf 12027736546106338197510) (lf 6493929528659879837704) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369789603) (lf 7453367402570055188518) (lf 15369789603) (lf 15369789603)) (lf 3309887)))) (node (node (node (node (lf 1106053) (lf 3490125) (lf 1106053) (lf 1106053)) (node (lf 2886000675) (lf 1117018059967332376) (lf 2886000675) (lf 2886000675)) (node (lf 15638143173) (lf 7010510420318724866056) (lf 15638143173) (lf 15638143173)) (node (lf 1892455) (lf 7453340386469849055280) (lf 1892455) (lf 1892455))) (node (node (lf 112711552868493) (lf 3506557) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292621) (lf 9150404810258172526636) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 6494001588452941152268) (lf 5302214727) (lf 5302214727)) (lf 7315693613)) (node (node (lf 12013723795) (lf 954863185621057590) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 8486421110491804434490) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564253847) (lf 7969849205141493235732) (lf 14564253847) (lf 14564253847)) (lf 1153058410315186392)) (node (node (lf 18143888236557) (lf 15033303051) (lf 18143888236557) (lf 18143888236557)) (node (lf 140749837828256) (lf 9150621008329054142554) (lf 140749837828256) (lf 140749837828256)) (node (lf 14832804045) (lf 7453376403172240179226) (lf 14832804045) (lf 14832804045)) (lf 3293467))) (node (node (node (lf 1089541) (lf 3440987) (lf 1089541) (lf 1089541)) (node (lf 15369347205) (lf 8043600157037493141532) (lf 15369347205) (lf 15369347205)) (node (lf 12175202411205714526218) (lf 1071957875511640072) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 135805324288199) (lf 1071964475802632260) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 647215) (lf 15032582151) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 8043735273822407524396) (lf 7449468971) (lf 7449468971)) (node (lf 1712209) (lf 1044936278015803404) (lf 1712209) (lf 1712209)) (lf 131407076245678)) (node (node (lf 117108525670533) (lf 1116992771199516683) (lf 117108525670533) (lf 117108525670533)) (node (lf 2039993) (lf 8486529196882861523002) (lf 2039993) (lf 2039993)) (node (lf 66526426865689) (lf 7674566193072293806102) (lf 66526426865689) (lf 66526426865689)) (lf 17249018081)) (node (node (lf 121506572230805) (lf 1117019160754192486) (lf 121506572230805) (lf 121506572230805)) (node (lf 8338874188302428700867) (lf 792724801734443046) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025212113) (lf 909828290536620064) (lf 123710025212113) (lf 123710025212113)) (lf 3326247))) (node (node (node (lf 1613957) (lf 3408231) (lf 1613957) (lf 1613957)) (node (lf 7046750217) (lf 1008918477186629660) (lf 7046750217) (lf 7046750217)) (node (lf 44535388872717) (lf 5903624713299868942348) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500755045) (lf 8191264200311683235902) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7600842271574581133446) (lf 918820095219302428) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7583703087) (lf 9150611975841031946284) (lf 7583703087) (lf 7583703087)) (node (lf 6107603027) (lf 7453160227091591118868) (lf 6107603027) (lf 6107603027)) (lf 811059)) (node (node (lf 13745439023113) (lf 954875280517398604) (lf 13745439023113) (lf 13745439023113)) (node (lf 104466155389082) (lf 9150566957436944203852) (lf 104466155389082) (lf 104466155389082)) (node (lf 52232909905947) (lf 1071957876451164182) (lf 52232909905947) (lf 52232909905947)) (lf 3178761)) (node (node (lf 4228112411) (lf 1035922479140667416) (lf 4228112411) (lf 4228112411)) (node (lf 15369674949) (lf 5903624711100845686792) (lf 15369674949) (lf 15369674949)) (node (lf 8302034753247350751392) (lf 855785095410728998) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3408183))) (node (node (node (lf 106507) (lf 3506547) (lf 106507) (lf 106507)) (node (lf 12550774955) (lf 1035951070067343388) (lf 12550774955) (lf 12550774955)) (node (lf 130306155323589) (lf 7231799293808627335180) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960171) (lf 8781695132953935151192) (lf 16040960171) (lf 16040960171))) (node (node (lf 10805715081) (lf 981879282806915083) (lf 10805715081) (lf 10805715081)) (node (lf 12550824083) (lf 1008926175512969270) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726246480931749908) (lf 7969714097152671875092) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 8121147447)) (node (node (lf 85232590957989897410068490) (lf 116555749425163) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911309487) (lf 1035951073825439828) (lf 105015911309487) (lf 105015911309487)) (node (lf 990912328639266970) (lf 7453205266386399789082) (lf 990912328639266970) (lf 990912328639266970)) (lf 3326223)) (node (node (lf 1318945) (lf 1026932871938015256) (lf 1318945) (lf 1318945)) (node (lf 1695943) (lf 7453160220494521352200) (lf 1695943) (lf 1695943)) (node (lf 1859779) (lf 8191264187117543702566) (lf 1859779) (lf 1859779)) (lf 3195205))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 286725) (lf 286725)) (node (lf 1297054836638023696) (lf 1117009263874179096) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 15637995717) (lf 7010456377123196321800) (lf 15637995717) (lf 15637995717)) (node (lf 13134604255219359170628) (lf 909828291207708714) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 1269899) (lf 3449251) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 9150611967044938924060) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 828747003226963980) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 15235375275)) (node (node (lf 14027202705) (lf 1026915279751708683) (lf 14027202705) (lf 14027202705)) (node (lf 1499191) (lf 1035951071812173878) (lf 1499191) (lf 1499191)) (node (lf 990910679573217428) (lf 7453232284685629177876) (lf 990910679573217428) (lf 990910679573217428)) (lf 2040055)) (node (node (lf 120409073885339) (lf 1035947767908483083) (lf 120409073885339) (lf 120409073885339)) (node (lf 17248542905) (lf 9150611997831264501844) (lf 17248542905) (lf 17248542905)) (node (lf 6241869853) (lf 828755800259641370) (lf 6241869853) (lf 6241869853)) (lf 3326229))) (node (node (node (lf 1138823) (lf 3342673) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 7527046286976412385308) (lf 1466531) (lf 1466531)) (node (lf 15638077577) (lf 828759097586614280) (lf 15638077577) (lf 15638077577)) (node (lf 65427854647335) (lf 7453376415266868084784) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 6346382602072256233604) (lf 3441023) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15906250925) (lf 8412553061706957799468) (lf 15906250925) (lf 15906250925)) (node (lf 7449862223) (lf 828755799320117260) (lf 7449862223) (lf 7449862223)) (lf 15906676941)) (node (node (lf 1220629) (lf 123157517262902) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 8486457139288823463994) (lf 105015642742935) (lf 105015642742935)) (node (lf 16577716423) (lf 8560199058696801173524) (lf 16577716423) (lf 16577716423)) (lf 892989)) (node (node (lf 33537319477261) (lf 1035953265466703883) (lf 33537319477261) (lf 33537319477261)) (node (lf 5570617411) (lf 126458870497382) (lf 5570617411) (lf 5570617411)) (node (lf 6376087631) (lf 6494001599448057430048) (lf 6376087631) (lf 6376087631)) (lf 3490077))) (node (node (node (lf 4630618117) (lf 3277151) (lf 4630618117) (lf 4630618117)) (node (lf 6912598055) (lf 9150404801462079504412) (lf 6912598055) (lf 6912598055)) (node (lf 13758980291) (lf 7674728314962298044424) (lf 13758980291) (lf 13758980291)) (node (lf 135805726941351) (lf 936859785516154954) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433745) (lf 125353654517784) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 1008926174841880620) (lf 11879702695) (lf 11879702695)) (node (lf 1513271052884099088) (lf 7674755338759085572108) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 13577312605488510992464)) (node (node (lf 30238247673875) (lf 123157785034759) (lf 30238247673875) (lf 30238247673875)) (node (lf 11584834534455804051498) (lf 1116994970223247418) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15101272277) (lf 7969741119849947774998) (lf 15101272277) (lf 15101272277)) (lf 3227907)) (node (node (lf 720662262378037388) (lf 837755296490422296) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953940565910645915652) (lf 111063023394890) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 141302345490641) (lf 7453340377673756033056) (lf 141302345490641) (lf 141302345490641)) (lf 3162411))) (node (node (node (lf 1122439) (lf 3244399) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 1008922875233206300) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 7010429357724455305228) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66528037642341) (lf 7969903275824812474438) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5435957261) (lf 1035913683047514123) (lf 5435957261) (lf 5435957261)) (node (lf 11879686289) (lf 1008908583326662710) (lf 11879686289) (lf 11879686289)) (node (lf 1794259) (lf 6272586620770541846548) (lf 1794259) (lf 1794259)) (lf 2023603)) (node (node (lf 18143619751945) (lf 112157702848523) (lf 18143619751945) (lf 18143619751945)) (node (lf 4094009373) (lf 8486529206778466173004) (lf 4094009373) (lf 4094009373)) (node (lf 12765561280206010400794) (lf 7453376400973216923670) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3178765)) (node (node (lf 10805829787) (lf 100063074762776) (lf 10805829787) (lf 10805829787)) (node (lf 125907840311429) (lf 7453151213295266594824) (lf 125907840311429) (lf 125907840311429)) (node (lf 1859683) (lf 972878685722574886) (lf 1859683) (lf 1859683)) (lf 3440955)))) (node (node (node (node (lf 155659) (lf 3342663) (lf 155659) (lf 155659)) (node (lf 15100813471) (lf 119854284357656) (lf 15100813471) (lf 15100813471)) (node (lf 14027382921) (lf 6493974564656153624584) (lf 14027382921) (lf 14027382921)) (node (lf 15906676963) (lf 7453367404769078444074) (lf 15906676963) (lf 15906676963))) (node (node (lf 42334217805837) (lf 3187075) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538393350157) (lf 6863008545114027376684) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707854107422429315212) (lf 7969687071156861091852) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 129757540335786)) (node (node (lf 1812111379) (lf 94567329038380) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578646) (lf 1026920778115612726) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967054547) (lf 7453250299084138692628) (lf 14967054547) (lf 14967054547)) (lf 2023607)) (node (node (lf 6862900449933387776138) (lf 1117012562409111563) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 17248493745) (lf 1035951074228093018) (lf 17248493745) (lf 17248493745)) (node (lf 15101305051) (lf 882806692369694746) (lf 15101305051) (lf 15101305051)) (lf 3277079))) (node (node (node (lf 1204363) (lf 3178841) (lf 1204363) (lf 1204363)) (node (lf 15235080355) (lf 8412490002516081475612) (lf 15235080355) (lf 15235080355)) (node (lf 1044949476048404616) (lf 8560081958509419560968) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 108203214782563847118569510) (lf 8560262124484747264048) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 7527046286980775231620) (lf 100064886702087) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1433647) (lf 7822338316140471222316) (lf 1433647) (lf 1433647)) (node (lf 16040730831) (lf 7453277316283856453644) (lf 16040730831) (lf 16040730831)) (lf 7584211023)) (node (node (lf 10182728842672787832836) (lf 1035927978913873974) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653869361651925158) (lf 8486484160886587736122) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568621060294) (lf 828747003898052630) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 2105565)) (node (node (lf 85837127663781805736280084) (lf 1117018060974129252) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14161584323) (lf 9150621013826612281444) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195679) (lf 7674593220167616217120) (lf 123710025195679) (lf 123710025195679)) (lf 3244321))) (node (node (node (lf 1122437) (lf 3375461) (lf 1122437) (lf 1122437)) (node (lf 819750800901554310) (lf 1008908581581832220) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8043708269824413548682) (lf 7969903241739952013320) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076870068535266394278) (lf 999917876880851032) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1695883) (lf 9060614168) (lf 1695883) (lf 1695883)) (node (lf 12819226795) (lf 9150566939844758159404) (lf 12819226795) (lf 12819226795)) (node (lf 15101206735) (lf 8781559983183671934988) (lf 15101206735) (lf 15101206735)) (lf 974965)) (node (node (lf 10256632915856673923078) (lf 1026922976333217803) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11584834533905444192282) (lf 8486457149184428113996) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16711950553) (lf 7969786155846221561878) (lf 16711950553) (lf 16711950553)) (lf 3318163)) (node (node (lf 990879889489035404) (lf 85769423388696) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15369543875) (lf 6124949611188743929864) (lf 15369543875) (lf 15369543875)) (node (lf 123709890961569) (lf 8191264183819008819232) (lf 123709890961569) (lf 123709890961569)) (lf 3309867))) (node (node (node (lf 1122313) (lf 3408241) (lf 1122313) (lf 1122313)) (node (lf 10994466657705893576714) (lf 9150539909450900865052) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 130306155323595) (lf 7674512144379207122956) (lf 130306155323595) (lf 130306155323595)) (node (lf 136904835916005) (lf 8191291228506517274698) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 3288604689) (lf 1116978478823964700) (lf 3288604689) (lf 3288604689)) (node (lf 1532083) (lf 8412634131997808754742) (lf 1532083) (lf 1532083)) (node (lf 14698569875) (lf 7969687075554907602964) (lf 14698569875) (lf 14698569875)) (lf 135255098540210)) (node (node (lf 1269787) (lf 1117004867103031372) (lf 1269787) (lf 1269787)) (node (lf 4228309039) (lf 9150621000632472748108) (lf 4228309039) (lf 4228309039)) (node (lf 122610245066955) (lf 8560199059796312801302) (lf 122610245066955) (lf 122610245066955)) (lf 3293453)) (node (node (lf 10671579287) (lf 981886979388424216) (lf 10671579287) (lf 10671579287)) (node (lf 12027736546106338197510) (lf 5682272789415183171592) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15504023779) (lf 7453340380972290916390) (lf 15504023779) (lf 15504023779)) (lf 3211583)))) (node (node (node (node (lf 548883) (lf 3260747) (lf 548883) (lf 548883)) (node (lf 15100813457) (lf 136354475212824) (lf 15100813457) (lf 15100813457)) (node (lf 14564335813) (lf 7969714090555602108424) (lf 14564335813) (lf 14564335813)) (node (lf 15638241477) (lf 8560199070791429079082) (lf 15638241477) (lf 15638241477))) (node (node (lf 112709673787525) (lf 3416479) (lf 112709673787525) (lf 112709673787525)) (node (lf 11068532865973856059404) (lf 1008906383632285740) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5436465223) (lf 7453205258689818394636) (lf 5436465223) (lf 5436465223)) (lf 7584194637)) (node (node (lf 12013707411) (lf 837769595577647158) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 7822338323837052616762) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577716441) (lf 909828289731313684) (lf 16577716441) (lf 16577716441)) (lf 1693419988264583256)) (node (node (lf 8043618172539877081226) (lf 126458870685798) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140750240546992) (lf 1026940569324912730) (lf 140750240546992) (lf 140750240546992)) (node (lf 15101305045) (lf 972878684917268506) (lf 15101305045) (lf 15101305045)) (lf 3195163))) (node (node (node (lf 1597587) (lf 3342681) (lf 1597587) (lf 1597587)) (node (lf 1876131) (lf 6863008536317934354460) (lf 1876131) (lf 1876131)) (node (lf 1663051) (lf 972878683709308936) (lf 1663051) (lf 1663051)) (node (lf 135805726957799) (lf 909834889216999492) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 385035) (lf 102263641554968) (lf 385035) (lf 385035)) (node (lf 7449485359) (lf 8486421102795223040044) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 882806691430170636) (lf 14966972615) (lf 14966972615)) (lf 13503521126143398363182)) (node (node (lf 117108525670547) (lf 100064618741814) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515703) (lf 1035951072080609338) (lf 1515703) (lf 1515703)) (node (lf 1108007568620961942) (lf 6493974572352735019030) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 210014640652382)) (node (node (lf 88521223397525) (lf 126453166243942) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235342531) (lf 101164465954828) (lf 15235342531) (lf 15235342531)) (node (lf 14967070879) (lf 8560081971703559094304) (lf 14967070879) (lf 14967070879)) (lf 3227943))) (node (node (node (lf 13221601413) (lf 3506533) (lf 13221601413) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 9150422815860589019164) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132458688581) (lf 8560262102494514708488) (lf 51132458688581) (lf 51132458688581)) (node (lf 9076870067985174806694) (lf 7453376422963449479230) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433759) (lf 819740903148535836) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 1117015864433901612) (lf 16040583343) (lf 16040583343)) (node (lf 15101206673) (lf 6493929535256949604372) (lf 15101206673) (lf 15101206673)) (lf 974931)) (node (node (lf 12282224791) (lf 102263910432826) (lf 12282224791) (lf 12282224791)) (node (lf 102816351084699) (lf 8412697194487219961932) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711950553) (lf 909828289865531414) (lf 16711950553) (lf 16711950553)) (lf 3514795)) (node (node (lf 4228128799) (lf 981879282806915096) (lf 4228128799) (lf 4228128799)) (node (lf 14295867589) (lf 7674476113383164837896) (lf 14295867589) (lf 14295867589)) (node (lf 141302345441441) (lf 828759099599880230) (lf 141302345441441) (lf 141302345441441)) (lf 3522861))) (node (node (node (lf 9731907717) (lf 3539313) (lf 9731907717) (lf 9731907717)) (node (lf 11745468587) (lf 981870488190664732) (lf 11745468587) (lf 11745468587)) (node (lf 112713566560397) (lf 8781316788803793485836) (lf 112713566560397) (lf 112713566560397)) (node (lf 136355080093924) (lf 8781650089261079969866) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 10805715085) (lf 918828891312324652) (lf 10805715085) (lf 10805715085)) (node (lf 12282388643) (lf 8412670160794827784246) (lf 12282388643) (lf 12282388643)) (node (lf 102762974726248130400632900) (lf 7010483405318030360596) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2023543)) (node (node (lf 85231410240267290920763402) (lf 1035944471588290644) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819325087) (lf 8486484175180238897236) (lf 12819325087) (lf 12819325087)) (node (lf 999920078253867210) (lf 6272613645666841002010) (lf 999920078253867210) (lf 999920078253867210)) (lf 3244303)) (node (node (lf 14966579351) (lf 102262098051096) (lf 14966579351) (lf 14966579351)) (node (lf 13893165251) (lf 828744803935240200) (lf 13893165251) (lf 13893165251)) (node (lf 1892579) (lf 7453376409769309945894) (lf 1892579) (lf 1892579)) (lf 3350935)))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 1138821) (lf 1138821)) (node (lf 3422871587) (lf 1117019159478976536) (lf 3422871587) (lf 3422871587)) (node (lf 14564237449) (lf 7453232278088559411208) (lf 14564237449) (lf 14564237449)) (node (lf 61029942616135) (lf 7969849220534656024624) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 95118293049477) (lf 3539325) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577771) (lf 7527109346167288709164) (lf 130304007577771) (lf 130304007577771)) (node (lf 6375989323) (lf 828753600296828940) (lf 6375989323) (lf 6375989323)) (lf 7315497005)) (node (node (lf 14161207443) (lf 954863185889493046) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 918836586081779770) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577667223) (lf 7453367392674450538516) (lf 16577667223) (lf 16577667223)) (lf 1153058410315186360)) (node (node (lf 33537319477275) (lf 15033524336) (lf 33537319477275) (lf 33537319477275)) (node (lf 1597507) (lf 1117012562409291866) (lf 1597507) (lf 1597507)) (node (lf 14832803997) (lf 7969885237237047148570) (lf 14832803997) (lf 14832803997)) (lf 3326235))) (node (node (node (lf 872488965) (lf 3490139) (lf 872488965) (lf 872488965)) (node (lf 1876101) (lf 1008906382558543900) (lf 1876101) (lf 1876101)) (node (lf 12175256455500754599946) (lf 7453340364479616499720) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 135805324288167) (lf 909835988728627270) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 81605370723245044590002182) (lf 15032582155) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 1008922876306948140) (lf 4228243495) (lf 4228243495)) (node (lf 62127843434573) (lf 7231979437793722482700) (lf 62127843434573) (lf 62127843434573)) (lf 62129856913489)) (node (node (lf 14295474325) (lf 1116992772475125814) (lf 14295474325) (lf 14295474325)) (node (lf 1531963) (lf 1026922977138868282) (lf 1531963) (lf 1531963)) (node (lf 189121973354520) (lf 7969714098252183502870) (lf 189121973354520) (lf 189121973354520)) (lf 2105593)) (node (node (lf 88521223348365) (lf 136348502524016) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 101166210785318) (lf 1613893) (lf 1613893)) (node (lf 123710025212065) (lf 972878685319921696) (lf 123710025212065) (lf 123710025212065)) (lf 3408169))) (node (node (node (lf 73735) (lf 3424615) (lf 73735) (lf 73735)) (node (lf 7046832137) (lf 8412634117704157593628) (lf 7046832137) (lf 7046832137)) (node (lf 51132727140365) (lf 6124985642184786214924) (lf 51132727140365) (lf 51132727140365)) (node (lf 7047274597) (lf 8560199081786545356862) (lf 7047274597) (lf 7047274597))) (node (node (lf 1187857) (lf 954848892238331932) (lf 1187857) (lf 1187857)) (node (lf 7583703085) (lf 1035922479812231212) (lf 7583703085) (lf 7583703085)) (node (lf 1745107) (lf 7674521155976508391444) (lf 1745107) (lf 1745107)) (lf 679987)) (node (node (lf 48929945346069) (lf 981896878281670732) (lf 48929945346069) (lf 48929945346069)) (node (lf 102816283967642) (lf 1026943874033811532) (lf 102816283967642) (lf 102816283967642)) (node (lf 52232909840411) (lf 7453340372176197894166) (lf 52232909840411) (lf 52232909840411)) (lf 3211529)) (node (node (lf 6375596059) (lf 1116987273641295896) (lf 6375596059) (lf 6375596059)) (node (lf 14295801989) (lf 6124985639985762959368) (lf 14295801989) (lf 14295801989)) (node (lf 9445746397716005191840) (lf 882806693175001126) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3424567))) (node (node (node (lf 221195) (lf 3252619) (lf 221195) (lf 221195)) (node (lf 102816082649251) (lf 123155772211228) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912724033677) (lf 7453160222693544607756) (lf 114912724033677) (lf 114912724033677)) (lf 15906463915)) (node (node (lf 11879456905) (lf 981879286095626284) (lf 11879456905) (lf 11879456905)) (node (lf 1515699) (lf 8412697182392592056374) (lf 1515699) (lf 1515699)) (node (lf 102762974726248130400518164) (lf 8560009907512451268628) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 974951)) (node (node (lf 102815008792731) (lf 1117009263874179083) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911309471) (lf 123159530307668) (lf 105015911309471) (lf 105015911309471)) (node (lf 999919527894007962) (lf 7969714100451206758426) (lf 999919527894007962) (lf 999919527894007962)) (lf 3178773)) (node (node (lf 10625473221738958618640) (lf 112157702848536) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1892551) (lf 7674521149379438624776) (lf 1892551) (lf 1892551)) (node (lf 1859747) (lf 8560199068592405823526) (lf 1859747) (lf 1859747)) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p38748 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22416280dc8ee702fc3b98777111e21fc3ae880900ea00241f6501580d60b1c06e50139f02081a806c1dd00fe4032808c0c9201f036c174500d82220c247a9500b84e600540bb5009807e0252803c49500be3d7a1f7c05f07dd401640f84c4a0073dac048477d8efa02fa800c28705d13ffe02f816102993ff606280d705d13fbe06280cb1fdd3fee183824e9ff31d844114ff78ea20fca7e1c1611f853fd63b980be9fe704fc2854ff186860dc23c4c05f00ea1d74447878902993fbe23f80a89fdb017c02180749e4b035c0688f249fd7017c0b0814e8fe721a43f94fe9854a0ba27a0c0bf1e82081a7f3c11103b602041a1830902ee3f347f2cf570f313f8e1d084970e8b006c05f87450e853f8642487ce9fbb077403f8fdc8fff21fc3ff4fdf82263cca407c7f7101d3f761b881771fb71fd4424879c9ed73dac05f4fd98eea02fa3a6c343017e1d340bb4eb9817e3ae42614fd7817e131c75cceb90ee53f56020805f01d2066c03a8fd38f0204ba7a6c2231e993f4602f80e1012201d47e7c7610ed53f36088814a84db0d0c1364fa580d63e927e5c08104d93f267d18fc784c23f163e188889f471bc47d147e5912e1f927e1c05f01d207540ff814b1f833d5c3d74fbf90d21f327dec0671f77013478f4f9f80ce3e7a7dcc8270fee1dc27dbc26f1f6b02447d9c7cf10921dba7d8c08501f20a947b94faf858e093a7d6c7151f571cac441889711291f0e43a87c29f5303140688f5c9f4f0ffc29c47178de2137429e85830e2d1d5e3ab882c9f4b0b1c7924fa38df21c5241dc89710753e867ab87ca910b221c442477b8ef602fa414c89710513e7e07f8f5c9f3b151c2834f9b842a0e6a7ccc65d1d413e5e175836b06913d4607b8f509f2b00d401082408f031e04448875e9f2712bc06e4f91897616e27b4c0f51ed13cb606280cb1e593cce03481f51e653e3e18181c89f1b0cdc1c047b980c61de43dc80bf0d66092a7c5c26f1f1302fc3a287c88f8f223c3e34f878b8214d27c2c21d0c4a092a7c1c87f0f6d3e063d7876190fe1d827bfc06102993df607a80789ef705840ff4f5380c23d4a3f1c8a30fc51da644887689d4b1b843958ea510f13de6450873a9eef1bc478788a18e563a944504f759d16213a7b9c055014d1ed63da8f7191221f227b7c21507393db60e9819d017e024c7b5c773111e1d9a7b4c0850096029a3a8c80f017e1d443be4f678eee02fa7b2c3a11ec702fc1f787771ec321fc4044f5f874a0fd27aec04d00f13d6e0458f59895203727aacf55017d3d5e43f878c9eab1de431e814a9ea702fc3bb87498e921e340a84f51810a06fc7964f4f911e1e2279fc0611e7d3cbe05f8f2f0eb93d36169806b0632093a7a5c8690f353d260ed814a9e8f22443cb4805911e20127a2c49700ca077c40bc0bf0eee1d2440483ec8e9b1e5c3a2c8910ee900360bc87970f361d143a68775102e02fc006843a9e871eac1004f419e5e1eaa0c9c08703253cfe0888f3d817e1ddc3a4878d02993cee08981588f1f1e3c43487b89e731e24447875c9e6f07fc0978f358f5a1eee44887808e9f1d3c3dd4f3386360562798c0f905d1065e043811b032d3cbe44787729e5b014c0534f2b818a3ca606383809e4f01ac1698f258446093a791c06b05a6088c128487391521b243aac75510e53c8637c87391d1a1c4a78fc0fd00f13c761ee85049e37021c0cb4e8f8df23a3a78cc3d70fc3167428247598eb21f8278bc22d045e1bba77ac5a11de93c56339871c8e2f13e441687170eaf1d5c4454f1381361242788c173035d1d6e440875b11423c3e37c873a9e1b0bb41824f0b8e121cfc19d87209e133b4401d4f07844a01541204f058e021cea781c4df0b3e3c0609f85068fb7228c3ed4eff8de21c5a77ec249061921ee43d86e09057221c4154efb80b2090277cc83f109a1fa241cc8a310713bde10a85e48ea71d4c3ef830e9deb084404d81ca9de70b3c1424ef18d46164c22484869ddf2284451886c9ddb186c39885049dd7089c112835e9dd314a429081249dcf019c07f80789dcb1cbc2cb821903d60e5a29bc3b30a6d3b8e771865b0cce2dba771cb710cba2db2391c73d0e453b8606280c90b711fb644787ec9dbf032406c8218800300240028001092e0fb40a68edd901618f6434878e8c6718cc31e86ee9db707b42dc4ed9819e035401d4ed78d2a3b56379860b1da71cac429888711313b4611382290ddd3b3e383871c9d9b12ec06e4ecb8b321232764c6e30dd214ca763c73f0e453b1607e81e904313b0e07e8ec180ce01e2420c88f10813afe08981429d7b16642484ebb8aae1c8a75cc88f103d3ade16586bc8a6f022c258844e8a6314dc37285308b8f17642e887328b7b171c2de87329d6b07b410c87410b7e1cca757c08b075a3aba759c1ed0b923ac625685b89d5f11ac254844e9d5b13a42758eab847e08dc01d4ea98b421cca753c72b10723a9645188929d4708ac1424ea18de21c543028e9f9106214644b88509d3b0a4474dc72b0faa21d444d4e998d523a5e2cc87329d2b1bb437281ef03e20cc2749c4cf09ae0372748c6f10df2194c32b86590d563a3e38a87391d1b2204745c8a311413a2609181909d0f1ba437286530c9a0b541274e858de21bf438b4e8389c6139401d4e8184560b3412b4e7f84920982389c6f10e25) (ReplayFast.packedGroup 6 0x1a41a182730f921f3c44888490eea1e7483f90390226056412c81f7018a044c02981dd056a02146098c5101de410405f8c4d0946169c624817b0a3a14940cc814301523fbc3f0507f856a08740878ff103360964609503984b22f9a3cbc081056a01a460f8d851b5a03ac0ee834320fa341c0898159018a07dc6fe907f11221e5c3e482731ee6005481c507f80be1dd43d680bf094637dc103851d02da37ea83ec167033641ee7ed81fe8f371e340a6879b043a07a415a806902b200840858dff20f3096460445c78906171a83ac3910e661a9c1204dff81ee02147f8819920e91e6e3c6814d183e36140f4806902b2042c01080350686077407b8081056a021412f8dff20ee06640bb879b10d21f34138828701560904353860d0d1d41de07b808520eb02a4053906f8d660862708c7411d2d1e360a680690f1a36346ed8e0300fe07741a182bf043a09cc3e788490f3a3df4657905d20d236d40ce8ff1021e3844688506980d207a40ac505d80fe042c0898177034234423c6c14d056a1e3482e8fb51efa013c0348079022638467d4815880f332ac6d980ef1b1201fc0318d0f008a096c03c8e17020210542108e131c22383c24b845d1ed93b3e2a88ecea0bb018c15a8069010208747da8f7d20ba32346be80e50512075c13787c911221dd405f825b1b46013c03c8da18202367620a8da1092e3672833c0e5051206747fd505d856a087482d806902b203140278078a0b7042c0898ff12017402c0ce819b18d9402e64b81a119f13fee040834304e61f3c424876f1fe200140484ff1810207741a1906702ed1e3615a8dd51b0a02040ee83431f6a36b40778f7d19420a240ce82710f9e21243b7879d0f193f6e04087b10f5a21a444887cd0f2e402a7bec04b00d23df27dac06903d23fea78fcfb504e11ace3a08e98829b05343598def1c3a366c7068d5f00c60acc03f81db043a40ec6e380ef207a3304144819d04de1f243e7889110921dd43b780bf0122011c6d2ce550836102472c84971cad1fc60258f1e8d671acc6c68ddb1c06353403f81dd0686044403182bf043a0c2483a46b3856a40f43f880630d6636246a58cab01ca013c81d8db3033a36940b18fcd9c2a3eee03f806700f2040420f84131c26383c708845d008e125c7b64da583ba1f643dbcfc103fd1ace15a8081043a1acc6998c7f03ba0d0c072828904e61f3c424876f0f3a40ec69d819d0f1b024400281768d6708740408063056a0784184903b1f7632346be80e5051209bc3e587c910fe22443c687b70eea413412580bf19da187424986b3009a369476080c70d793eee18481e1043a020415a834304e61f2444887ef1fe11fc615a80671baa36146a28ca1010207741a18111051209c43e788490f3a05dc0ce81a11b5a3eec68347d983ba018c1848fcc829b053483742e380fe41a20a6c2e30fb2376c6ea8c1f1b0a3514040834303ba04443f890511fb605f40bb814d20ee36b20a6c19900be020415a80f71ee61f2c43f878d20ba37f482d814ca0bb1f24448877520b93dce040808504e20a1c7b94fdb82220774075834301020ad43cc87970f3621fc44888690f061eb43e6827304e2001c1438fdb1b5a05840ff9077833641ce1818d069fb7015404280f71ea2029c683819902ba04ba3f8c11103ba03ac1a18081056a3f6c0be8177033241646fe87f102c236b407b905a8fe3077402f82b51f9a1e3443f87f11fe1416e0b284bf1bf541662d38f529fb7017c04087990f3621fc434878d0f9a3f34138816102ba0a1c6d68f511a0d1f6682c907320b51d261818d10897f07b42e2821885c741bc7ed85590e9241646ed8dd5183e361465082b501020d0c02f80eb03ba00fc14482710f921f3c44888490eea1f643b780bf201202440ce8dad20ba37f415a82e3097e3acc6fc505d81d6017c15a85a7017d1d2682e906f00fe07748398ddb1baa307c6a28ca1056a0d0c02f811105121d24138507383ba01fc03182bf20e6380c6a68343043a044483ac2730e931d243e55073857e018c0ee807f20e20d0c10e82730f9621fc3c6825917fa04440a8507184b23092837cdef20db3874835c259187d3f6e7ed905d9b0a416e60482591b193f6e82e807f03ba416c0ee807f057e3f6c7018d4d06860874088906982fa419e7df82729fb70afc12c8fdaa0cb0afc2dc849320193f6e0ee807f184a2ff41a18ff102223f6c0be50638b724186273857ca0bf1a94156505da0ba36141848d32a0bb01fc0ee905920b7376c6ea8d4519420ad41a18111051205f41388fbf9f7e1e6a82cc3091a9a09645fe47f590921fd282bc72f072d415670c905384b230d2828cde3209f0c246ab48198fee20623cac88f0f294136086815b0295412e04381f32061412608182c705d1411e0f480dca08b088c120504387fe14d27c4cf8904e541060798499017d1de63bc80bea07f012c761503d8096019c7be503b809e3b0a81cc19902ed40de0278ee6a06b012c7734fe780c63f9a819c10709560372818c107205f12b406e502d9ed602527fdc15900423c7a3c2c8690f091dde02f80bf00be1ddc43f878d1ff6052a815c6c3098940a60408f52a04f20143ae502580be020c3a89006a04702fc4098774a0433f04103501f874a10fa80ec4bb0a71406e3788e8ea033041c4045017900e204e44888129013)) (q (ReplayFast.packedGroup 6 0x378c44890729bf31dfc0974df59bc603bc0e982b1207a3284144804f1fe23b040808df91e8a341c7ef8d4500c2058c6fd841f082637d46fb804708ba125c78f4f4582b605a46a28dfb083e14642098df51bfa37dc1d08f449fe30ac4077903d19420a240ce804f03a602047f88fdf1d82351408080611bf23ffc0488007008e09bc6fa8f7108123f6424b8df69fff074c7fdc76d1feb1ec40ff4ff181de3284144819d1a0e043c02280910ed61e0c0974fb79a0e05847ef8d449f6703ec23f80aa9f0b02447d9826e9edb1a5c7524f5d87620ebc377448580aa0aac24280aa9e93077c4264e1d80f20e146f140bf8d86126c2624079817e0c1c7ae80791c3a36347018e5f85760d0c0ee821d1eda09ca72acfbd060641526cec04d1d811fbe0d0833480f31fbc7ae8fb71b3a381c83882b300ce013c18180789b3b3edc7ae82b30fde018c040821d1f0a3f8412c825b1caa366c6be8c8d1812368c07181d7084e36743bd4e559eba02fc183821d05661fbc7c2825b04b23f843b787cd0fe63edc72f8e551d1238ca72fd067187d39567f880e505123d246e38e5f033a024402384211ca93d2607282891e920c0c8054ff19d1233027c2c26f1f0a0a246464fb79eba3edc7eec259207630927eac3031a1d3ede7ae87ef017e0c1c7e8821d05663e143e687f304b23a247db4fd1a07641e27dbd03b187d3e16139826f06860a2466047ef9eba02fc3f78e1d1b1a380c15d8343043a09cc3e68f4b1c323e146da8da50e913a060b08e809f0b0c1c701821d1c3a0aec6c680551f6e07a47c28d11021e37fa7dbc1dd1c060d0c15d821d04e61f2c7ab8d4d1f5f04440a847efa07a3d743f790709f0b014c0df90768fdf3d7481e80bf20d60874159830704b230241a18e8904e63dc43f74f7d8e1e0cba7b9cf5702a10cd60878ea2865b0cb437383349ebb36146f78dd51bb60d0c15d81dd1eba3df48404f5d9b0a37bc6ea82bb0686376c05f8307207a307c0758f731b5a3d746838f7d8606378a7b9cd8503ba0d0c7b98f7d037e341a7becd85068607747b981990576043c7ee4f7381ee0aec7b98f6d8f9a1fcc1b8477780d61dda7afc1e520b13d760e9907c801b020c0064f4580fe3d127a4c2bb1ff53c7e03e902c8f730b043dc4ef381c63db2772c49d20493a8e15d8ff084db020413648a381da130a44fc499098d2276041901e91370afc806489780ca3e1244ac49f1ebd22460878fd4911f01f47e848878b3e3b9243fc1d5209921ee036903290eb07547ff43ef892e0fba435c07d201101d602f80748c0f1bcc30346098de618220bbc07f02ed025603e809484df0204137417980fe05e20bec07f02f90fc603283f0812301f4048443d810610f21f6c06507d90fd603283f487e701941f9417b80fe05ea125c063049505460308150829f01840a7414b80c2052a21dc0830875024e03e809289f71bd427d44ff8dea13fa27ec6f509f913e637a84f884e70204139443f810610fa38ac6f10e291c66378871889ef1bd427b4271810209c2305c6f30c15180e37986028c0b1bcc302486980d23d72432c88710f5217e443885e8fbf221c3ef47c1910e1f02429c88710a5218644b88949037225c40d47d1912e1f423d1c8970f451d1e43f8746906721fc419478390fe1e0a426c88f1fe9204644788648ff3223c40847eb8ff21faa3ebc7f90fad1f163fc87c48f531fe43d4483f909a20fa416c84d10592076426881c8f4f21343d3485b90ea218242ac87510a91d2e451874a9097228c42d47f78fee212a41bc7f7106d209e3fb882690071fdc4014849909221aa423c869108d20d643488348f6321a43d8474391221d0a3fec8910ff91cae44f872a913322743954895912a1caa449c8930e5521f644d872a90f3226439546e190fa1b823a5c8790dc1006e3a5801a8e8f1d1c00d47438e86006a744c34303ba0aec1b84e81822201847a44da583a641023f8c06b1f5d1f3e0448ef2889f022c22740af810a02ba055c0850155093e035824e84af01ac12b425380d6094a128c06b04a109560358254850b022414247c981123a8a0acc06902b102a604280a8814f021405340ad810a02b23c6c0871d1106460438190831f021c0c74195810e06523bac06b1d01053616b8f92817f05343c68def1c3a366c7068063056601fc10e87f11b8e074c0778f1f19820a240ce826f0f921f3c44888490eea1dbc05f8091007e011c6d28c3e9e3f38747be906a8fe3383410e8d9b00fe387415990391a361fc466080e5051201140d08fb68fe341b43cbc0690fe11e360a6878d0f2e3c7c6c68ddb1c0632bc03f81dd057e0d0c10e82730f9e21243ce905d1c3241a483f508582da080278fd085210e3c7c8449070a11717cc1de5089843a0964833c2b51826419c5ea4f1f80fe0ad46ea8c1f1b5a32841a180eb033a00fc1448f1ea10b3fbc8429087a0f23612842d03903d20ad403481dd068642040ac82b5043a042c7f8825921072f9c0d08bd4a10302046508d070512043c0d082711f7e05da81cc1e91e7701a479d4797829a1e5c6c68ddb1c0601fc0ee8343057e087413987cf10921e7470c903920ff36d43a4904180fe043c0cd8176a07301a40f481590042042c6ff47978f1a1e5c7f7d0711ba91f562fe803a8f3721d43ea47978f1a05343cd879720f208740318081056a) (q (ReplayFast.packedGroup 6 0x2040318cc5198e38a46ea8c3f17aa0d0c0428e1504e60aa43e58f711eae3f643ec849317fa01a406e81f718a2129c6a68c549bab0ae410e90351c4e3302663ccc5000e0ae410e808100c6331c61f8bd50686077404282730f963dc47ab8fd90fb2124c5fe8ccf80d2411a663c00705720874040806300ce40fc660834303ba09cc3e58f711eae3f643ec849318fe07a406e835d117133160cc800700f20b2c6fc8cc517aa38ac70a4cc59c520b2c15c821d0102018c6638e551982333c1a182731ee23f64252840f1989331e16582b9043a018c72a8dd5198d395616581991ed238ae154868c9c5307740e98dc69c4f402c1a1886904e631fc3e58e239eae1f6270ac1991ed2029c609805303362f9a6fcc07905ca0e3465c8f69186937560408cc1199e0d0c0ee849b1f11001e03c8df9000d328615e8f66800f36d460f8dd51bde001c65080e11c2a00fc6c28df51c331d7403a4e178fe6380a70acd85000e328403c819d1b5a383e1c68de29c070e34744830720724142003c079000e37e61c18de2800f380c6ea8d851bde001c6c28dd51bde380c6f19073021e37d46fc4e0380f206647d84007800a001c7514df586860aec3ca87c71bb600541394ddb868607740bb4db5a06e01e26d1d03500f136861bb80dc9b1b0b240fc90309adf07e46574d4d8d7a352e2fb868e9a67152426f8f188e930e841f6407980f21d2470c414d83ea01a40a6474980f21d247034d2789764092657c2d71d9930ae2f8868e91231e0c3b5476f8bee194a3a4c0791b26224410e82b30e920a241378fe101ca020403180790ede074c0ce8fd10ef631240238c351c6e106c7238497081238fa3c4cff909851d2603c8cb9112201e481e90528e8f39d42538e7080f301e43c487471b1a380c1c28db5195e1d246154d118f2a05e2666c0e31fea1d8a657c303195e376c15c8d8d1b6a0674027807f00c634440228ccd02d23b047158101083e104c7148e231c4e117424b8ef2999b376c15c81d3043a043c7df833f009e37e47a78ccd1efe35340fa8f291d813336183831b02963532665cf571efd312601f80e11f091d1e3c480791122018c1598c4901de1d1c6c48c8d01020874144826f1ee2332c6768fdf1a6607547ec907905663624646821d199633b4026825b1d8236846d14ccb81de06940228df48e8f096407782b300c61d1c6558c25199633346a58fdf1e66343c01081691f9933360ad81631a1e38540268fba99971d1c6558c251996011c707842104b6385a665c74719563094077825b1c2e109c709819d08423ffc7078cc988ba024a3a3ce550e8e332482a8ccb008a011c12d8ccd1fbe35bc2108d62999b349c2108d1e9997333463f81691fbe31b2664c74702b642240b18ccd008e096c664842908423982664ce73083e398a3a3c21d03a601fc07782b300c63f445ea8fdd18fe3f7c7998c6d021605a466485190a3a332c66284a31ece1d1c1d0841f19853f76159821d1fa2058c666ccc904b610a46664e55843a074c07782b300c6096c7f18fdd20aa3fbc144819d1caa09ba7f7cccd18fe3f7c83f4fdd80c60acc10e825b1fc603bc7f78fdd03a633342138cc7082a0004662507f98da01242108cc29fc7074c03f80ef1fa22f546668427198e41fc63f8f3302163f8a83fc427198e074c03f81111fc7108420a8cc31fc6331282acbd517fa01147ef8be6a03f04047604fef81de2f547eec289033a407c1374fd181de06746fac2891f0931264488c491fa235f2624c8910ede3f746d948919b0a37d46ea478980f240f46248d8d18560e146da87498e92059c0b08d111fbe35323a4c0e903a61d246a68fdf112234423a4c1110f1201043a44f8d9e9e3dfa70ec2ff0ddd314e31e801a989340f47f7903d00f241fc031821d1c3a096412d8c0918a61dbc82a8303189112061558732838b03ec0e28481015131260778c0903a60154158808117ce3e340b4815b189e2ff47998035023e047428c851f0a3a1bbc6288c490c1a128c84082409f1b0ac46048be7033603bc02a80fb203e3e34137508d8fc6224a7c6c287014e02ac24081c89c3b41fc10e903d00f2387406380c501ee09646048c131f1a42261818be69f1b074c158819b021e3efc19f8f8c9c3b41fc10e80630562020481e808500f209646048c4d00aa1dbc0e980f31c3a1dec7f0826f050e0b7c05584512009421e7688240a1030a1c7c54fc184023f047bf507f9bea36127a1c84d1e8540164269004a06713d4098502585ae1af270ec4930932125c24d8c51189231540fc806d1c39407e0e98e559fea1f323b7cdf5043a0ac403c901f1caa325c6de828901ca09bc7f0876f0606409272ac25b04b2087472a82b1210209bc7f0876f206603cc072907f17aa109c6665033a07640ca840c28920762f5283fd03b1899407e12c901f20ab0e1481f9054a0fb0bbc1af5077860632e27dfc1771f7e09ca838c33f02ed02fe07580be9e8b3d140ac506d860630d2835c04f1d81419e24b8dc8a0bb188c82cc3a107e9413624180aaa08307d479d5025992e402c8128cf8a0672f54841902517cd40b625c80dca04b0114048501fa07a304a806c69510c1402605585a103913fc640f84c29f6f1a8c3994f45823a0c1278fc6a71d51387616b80dc9beb01e470e8dad1bea307c6f18f1f02ce3eda78fcdf5183e) (ReplayFast.packedGroup 6 0x874031808119820d0c1018cc7181204440b0830905c63d7c6e74cc7843a330471480630406331c624c16d02c235ac6b484971891331e6e58d3b092e05946e485151b9933066e381611abd312628a8d6682f70ae410e806302f51f366e584991b9d05ee68b8cc7070638a467c8c490686080c66e827301ae07dc3e68f4b1a1e124c0838e291a4a33042d3817b1a9a1a943518199015a402a68bcd1702ce36f2624ccc71c5233e41a1820319ba07dc6248d0f821e059c17185a71b9d31266248d2299f3346c0b38dc699bb01a41a1820304e6124c3e687f31d120c1c0ac802f0042042c82d8ea301f2066406e82e5014d331e6638d3b02ce3372663c15d02c233e23f7c0791c0601e460f87ef057208741c4838d198e38ca683c0850399330668d8d291a4a077425382028fdf0e241c6821d1c661fbc1c68e33043a0ae41a182730f9a1fcc0ee8371060e413c68b81e902b2043c0108dfe989312646924c099ad212646b64335983e087403c8c491b6a3024836833498a30c24744433598a239cc19a4c9782220c247af82e2989331247de906c989301e41c68c3500f20e346c98079183e0e3481e83891a1d307e00380791b0a36d460f805f189236b4074816702da05846f18d071bf635147ef85191bde37f464b84a30a3a37da655c3b7076a1bba64bcdad03a6080c00a874d03323ec46d14c139ea2014c1548c12991b020415d82030efa006440783ec9893383c03c474d81020aec3a6420381020aec1a18f88800f01e462480df000e080c61280e901da03846d98e1319563ec402a8be717f9080e0038c4900f240ec6d980e3206a32aa003cc4900f2080c07080071cea3232609c1c50fb1001e624820301c203a400380791826325c83b8d9b071233026cdc21d1fc5304e624820301d201e46098d9b198b0a947a84c139892080c03c8cc51825366e6cd8dbc998b03a46ed4c3f870636f2609c007043a312405880b300f2366c7198d170686043c7d881991f7d2ff60e187d987261cca101cc4900f2080c6049035191a038c81d8d7c8407312403c87d904052f9e154904c8fb31f641c183891972038c6de47d9a07a39ca101cc4900f22f9c5fe82031f3e2f540718c1284072ff43ec8c49016202cc03c9035182630fc1a18fdb04052ff65f38079071a3ef461a47d997ce049c0038c4901be01e45fe8e270fb23e7c5ea47d980f2001c6248be7024e2ff46628c350166037c0938bfd1c4e066443487d8998b037c70a82a900a63e7c60980f1189a071462ac38f0e652ff6662838d18692f9e003821d189202cc03c8bfd066a2f9c81a8c549b13012c7d882a52011315662a810f1d4633040718dc698ab33e40718c6c97cf001c03c8c4901662ff45f38c549a1f38cc10e87ee97cf0e3403c4335987e0cd45f34bfd97fa402c81a8c5097fb06646fc838d0fb232e43cb8c348fb30874687821d187e2ff41a187d91f4209ca687ccb91ed20a1c13787cb1c66388c6ab4c5197ce066c6094c4980f2312462883831c0d158e26e856298a331247038c491c1a314403c83031b1207746c48d9b1956343c0d0838d1fce36ca6cdc0f91f1d314603c8c49206e3092624c00700f231446cd8ecd1892074c6edc383071236f2624c2b9043a02040318ddb04ba0e0c65c8e4d007e312408181071b7a391c0ce8ff51c6e3ffc7b3876100e93ffe24b84071c7d312616483891b7a06748008c489fd312644264f2980d207d406e4ddb81f20b247f44d9b80f2376c6cd8f2903ae380c6be4f2998a2376c03c8e751c0635f46c98c8d007e01d43b187b103fe06946764e7581f2380c7948d9299db0c0c6764e03871a364a6edcc51000e01e470180f9020638a46ed8cc11cea371a7fac03f08ba3fbe03a8fd19f9e024a73ac19d199b00fc66680749bb70ae410e834304e61f2c3e687611e96376a6d1cda32015380e03c8e0303ba38a41c68e329c07314400380791fa2380c7198cc1071a371c73a819d1fcf00fc0878f369c0701e40038c511fa20ae410e834304e61f2c3e687611e96380c6edcfe71bb6368e1818da319713f9e8058dda9c07001c15c821d068609cc3e687f300f231447e88e031fc70e343f7c7ef19713f467e88e331f1f3ec41528055015616841c68f8e9fa30ae410e834304e61f2c3e687611e963f427eec1f702b13f467d881991bb7376c7e6c00500e93eee351868e8fdf1fbc68b4f299f620a9402a80ab0b423e3a73ac3031a35314603c8e7518a13b361c18d929ceb40dc739c3831869398e800826e9cc300847604e55803e3b02715d0671b9537562f8861a9b4706746de4c51800e0ae403c8c5101fe03e40818c09187e304c5ea8e290686067483d4c5180f2314481b8c0898a3001c15c807918a237547148e27206e368a713c08d057208740ce900b1826371c1a182730f963d5c3ec88691a75375615c821d207630fc1a187ef1baa09ca70bc2cb05d137e604682b9043a06846628c3f2106331e1a182731c2e1f32662ccc51f7a346a662c2b9043a0d0c13987cd0fe60e347018d1698a3001c15c8c51198e38a46628da3987e304c1a1907a998b001c10e8da31989331e62880070572087403c8cc7187e0d0c7518273021e37563e68e1717cd331e6288007043a40fc662ccc11d463f9c0878c7f10d231b262ace33043a3a8c0878d1698a301e400382b9043a)))) (q (q (ReplayFast.packedGroup 6 0x1e8644589a7136a1a5440d87a1010601f44c389651ada25e42c483c108cd261e3d0898712f235b626f8f9c930f20ec03f80830426261c2248083107601fc1098341130d254e270850a91171a844458883107626646b58d24907b164c37c85f1089215dc41e868892631c3c198488b91162662473c3dd1163137c284488b8f4222c4473888b07ba1432473c6f91b35232e3a085da9163165c445c979119636b241ec6ab0b4a1cda3d2c4df0a0d1e863d087290f4a261c41e89790b162664473888b1ada13bc27688b1110636b2458c8b100f61f944988953030e0164775803a9adb222c3d0883d12f2162c473858912ca26643d289870b021ca437c8d6d134e3614441866b0e2536163f2893112a6061c224857c9adb1e8441e89790b1225944cc87a5130e1a9c6e5490b8b4a3c3a445c83d119625e241ec13f0f42239c2c689650b021a8c399874113311e963d085870b0637da3d0c12700fe01f441e87270f4206cc6fc47a18f4201fc4458987010620e42b3821312f2136c4cc8d6b0f4a221437c8d85136920f644589871332049c48587410e66165c41e48cb8a7a232a485c88b130e2664378807f01061cc44da86a5121637ec449887910722214109856712f2136c6b68fa29bf70d9c6fcc8e71116261c093813f107b25e4465853d1079222e6fc888b136937e66e589989bdf0bbc6e8c27d06bd222e6e886f90de2222c43c88851bdd222e6e8888b103a020c03e86a30d421a944b289a71216119c1b383c11bef239c09f897891171be44458def8d42269c6edc6670e2937464cc86931b95373e41587e69b9b17c43444dcb8b1e3492498c07f01023e5c1a5893106d20cdc6e4c741042a0e626e3c36906b536f62c984490aed36d61ee8eec907b01fc041821309ba20f46d9c82b09f136b637c8efe9b470f6424845f58bea17cc01d4d1789c215da109c5831a2d0836109820d01b9366e29d8efe9b0b35b438a4d7d8d421cca6b8c6930e6535b633389a70aa63c726b5c07f010616042c78597130e345c4bc4d678fc61e826afc27d0d15355e7d587129a8b09f41ac46d38da61caa69dc27d1a530bbc1ac4d258e821cca68dc2eb06d60d3a68bc4dd0acd343e04184a1109933e604280f701b933b62c9857c99bb015c0544cc78ed2201a44ac061112a3b740a84cc1856a0dc264bc5f70d11312615a877b0fea0dc261fc59b039d30ae02183f5184b409c03a4c1f8b1e16640c880210151302602580a8979716d42738576978f07bc08d818e8fdf1aa424747d58ae21e322f1c0c90bee40922eec5e30e5e17723e6c2c905d11d1e7fd80908c4f0484177818e8abb07bc0ac43a783c20c240a543458c2e0fa420e85910a0d0d06273858f0b5615da19ac11503ce06dc0c742e384820bc41824203857208747c241fb81ce011c22e809482f71a846154079831e064c0918576800f01e4003817b206e30940fd8db302ce3f5470341fb871a381a0bdc00702f601cc19a417b800e0cd43f7817b1afa364c0b38cec82f71fbc19a8c1f057208740318081000e01e40bd8341020e07ec16482030f9a3f7c7258dbd198e14740ec8e3f09463122101ccf903f20d1461f41fb80f2001c60f83350fde0d040bd82b9043a018c0408e2905c60e9c06b80d903f615740b682031cb63974313877b1fc209bc143838f820e0ba2101c34102f60e9c06b80d903f615740b68e29043a018c1a18203071e14743a387d5094e128c73547d59cd2129473b4747820e036406b8d4d0d4a0ba21c7ce71198e1d1c2518e670a4a15fc1c7455d9c5208740318dc71b9e0d0c10184a31b7a3724292857f0a3a373c2538dd1071f0e3c1ae85a71a9a2cac39885de874f38a410e80630aba044c0ac8307074e05b43ea8203060638ca3eace5f1cb63974313c51d0946395a2aece29043a018c66082030aba05b40b08d6b1ada128c2058d668abb0d0c15c821d010234ec64b8dce85c71fbc7148079000e307c19a8341043a018c25682e301ae07dc6608203179605b40b08d6b0a2e14546b384a51ae21af4211876e8ab717fc3ea42e39c520ae410e806305c614641d3816d19ba396a1d3ce29057208740318cdd1b8d0b8e7148cc105c60d160b681611ad6170425681070b72418c2c984d885c7087415c83431a7604440b282e31b9a15642e09064868315741a081f50f990d062ae817b05720874031808118121f340898fdf02b2392c6de8e47178e331c191832b0a26076424c851d0dde1dec7b3884d0ef238fc2f38fe11ec2207c42383f30c4e0fb413985a9113e130c1d383450682156c7b64c098aba05ec6048cf99fbe1464663cdbd02da3922604c55d0f9b30fc0b083831aad15760bd82b9043a018c0408e290aba035c0628c0903ee1f3472c8e5d093231263bd8fe11cc51f3610e806304061f340b68c490a3a331c24c84a31cc9331e73784971cd1312673684991ce130260bd855d1c5208740318cc103f6080c6248bcb843a0ae41a182730f963d5c69d8111061205422aece2905720874031808105b230240898159060e1c3c6638e5f1cb2371c5e58e5d02da12647198e5b0ef621343bc83170a2614743a78fe1103e211c3778e57049609cc2d485e7112e189c31183450aba219426384c310e21a5c3644cc79c5214642948cc70406371c0b68e5a998f38ac0b68e6d092e399a604ce290572) (q (ReplayFast.packedGroup 6 0x1a7c04788791d4a321c429856112e226344c286670782180a674d09312ba3a9426e895e992b160439882eb0dfa0d8c378808b011225cc64a8593130613740bd868f132a179c34e8ea4992b231c4718961011e25cc04580850066007c044817b132a32461f483c1196d1b86853909f12e6249c17586fd0de2230429e8c910e6216042d0859512c2260c26e808b011205ec34789950bce0f04370882d09ed324684f89731182249c37e8085010e073409390890e2e260a63dc08b01121a74603c17b11c924162d0848c91ff033c066808b01121cb46a648fb8d7a1a4247bc6ab0e7123ce0458089136e17dc34886ab06d61ce246ac8830e3122ce47988b311f623fc46a89050e82301c47b490999ea33a40ce8c6491ef23ec47b89092085301e482858b06ca16646b88c9091ff427c48248b3918e41ec4598597120922ce6bd88ff0116021404388b3180e23540b98c871b2634bc26f89050a8e380c6cb8165180a3c6420d88f708aa3652603c085010e4292463d07b067a301c63d88c71929410e1b2858b192341e40b986f119053226268848c99071cac3f58f969213022c044869b02f62422463cd751912231c11d892d0d2a42a446c83651906162c2c3891f1af6248a641c6f919cd231e6ba8c89019a00c4127838d070608ec85486a50dfa022c0448303118e220c4288c8311ca199c34a86050bce1a3a644c0cd0062093c49c8383071a0c0c0428087038e23ac641cc9119120d0c6414d75810a022482f4cd38aa61412463ceff0e2a14ec3338661118e26a429e904312e931ee6ba88f512ae0c0c83d833d180e245c85488db0dfa033404280890062021c127866d214222243e186a5055a0b641c1838d04c23224641830919a6066c0d08c7aa1571d042cb8d84a1530c0c0428089010e071c0e6838d0e620ab2853c085010e167c852c13f0399427e0428087213d410e26f870b2085254604580890d3a05ec4a84d6d8b2e35b2851c08b011205ea72ac0c11ca93a3e378836b1d1d3eae39587a90365320e042808719063222499c6fd0df624ca678c6a31a99339e3788faa992302246738c91033a06846784c9199ce02140448c61033632427d5cfab214319b438a509f8b3608540e550938116022434e9092a13b137427c4d7b8116021c2c8909c99a7334c62c819d19a9301e83d895b180e35ec47781731322427c2c789a4a13f256c83d8c071af623bc0b99089132135ee6bd80850112021c3988d7512260ab41c68303038d4276270857c9af702140438303039935d61438c958116007c04480311929301e045801f011200c46038287192934b60bd89b2980f24fc489836b180d320e641830919a634b40d28c78980f0304042801f0112021c469905f07060e346988ec11af605846034ce58c621bba641c085010e35d467281a51905423643e87550d8d2ee60448087069a2ee4846509b811e257a6bbc87d10aa180a673c0850112021c6428d77034a339a84cc36b1245425e187888d0e29425606780cd011602246a6cd4d0d1922864508738a12705ec4b15079811623fc1a08904992b05ec1204c89810a021c64a8c8899ef1bf48494c95a0f233dc0d08c948ea71d4c4534c89991235ea849c30f1dfe22363ac888ca1231d4c3f350838116022434e9082a11f16941b58f76a113022c04390609f9f00fc03a8fcf10d5420e0bd892ca1031aac346507f8eae13e283dc02f019605626d9c75510f9355e6d9887892f325e427b4ceb8de2355a644cceb034a322283cc19b033a319a64cc1a1193141de166822b04a141ce7f6906d9e72052a833c2c720a9419602b80aa846708c411986eea0b70204158877aa0ab088c1285053875e137c33883e8a0a31284827c3a5209b18941fa50478c4a0fca81fc083093e213281ac25f1bd540ce15f81e51ecd402e1918158a013014c800c0f9053a02aa7ffc1f106aa063a7fdc6ff0e713f9e0818fe383d603727efc1031fb707b406e4fd5858a0a6c7dfc22505093e8634a8e149f3f199c3058e9f0e293e761fc803a8db301a436c4f018b36151c26f8f009f1f11542298c689f131b247c2c7551111309661283ec9edb31c40b28c589ebf1a44351844e9e7b20dc3b24f1d84b2317a36cc06d0a610c4e08280f718dd0c2e18586d906253bb601f845501253b362af843a9d47192412b4e7781da12547324e75809240ca739c089059e0372738c5371cdf1a8c3454e6d9d5e31b2735c4f50a7d1e0627a878100e939a6086811118b51e063c081309ccf120c26c4e6580c23cf2731c05d0075397e2fc870d0ddd397617386a9013a0ab272dc4a50c3e0fd272cc3550f9d395e07c80aa9c970e640e087329c7f0dcc17a83589c670dac7428e8d0e7538ae2d080a5039d38a616483809c47388c1ce4e2789763ada711cd8d0bc938562f486049c2718ac707c84b109d38362cb87329c0f165c6924e038b2e14126ffc4e70af137f608a818e9bef19d476747a18f4237da4ddc5050dd2186a3d0c7a10aa226ea6fdc4e10a0937e607d84d89bef1e844dd873f0f4226ec6cdc33d0e431c1c3904d858d4a1cca6b5c97909fd26d639f8fb6934f1cfc399499990fa1d54366498781f602aa4bcc82d113125962c884e10a0d222e22483408f431e844418fa3111619ac4d347a190761e846b589988f431e844cc481b9052214430186db09ed) (ReplayFast.packedGroup 6 0x1cca7d7c70b0a713cfe3d588410b513c664038ef3902610f276bcc5f1d4b096463146298d5a18a23abc7570e313a1637686e70a7138762d286d8989b1d6c7d14bd782c60754103474b989a11645eb42218b06427210fc221043e1d2a706c80b1ec218f47b3800f1efd380637486e30a6936e603f8ef29a5b17a430146558e1634b2328c6550dc619426a9cd5302c236e2448c1a51121376e3088e1c9b771be439b4db188921a226d3c5730b71366e35480a5092136561d2843a9b17076c79f4891812622440984d71808601d41e287fd0ebd331e34e860a829315446b241478292051c3a24709998e024a2b0c709067615826b2c73f1b3530ae1d08c2a9a972fd40af8be09a5b01b403484df0a6933d63fe83c299e32494124899699d330dc0b18bf699bf056c5fb4cc3998605840b38cd8998733d40ae8d3897ff092c3c7815097d32ffc0ad8be899831c143b74cbf82c2059c66f4c0d981a096c6074cb584ba097c6d34cad9a2a2f8412e8d00995305846dd4c9184760ba2645c06b00d20bb41994c898bde194a640c76310160fb4004807498fb075c6604c7b8b2a073a63cc7ff1029314e3209054980f36dc12c8db097970a7c1744bb988ee26de1d6844e93530adc0728f66934b15c478d498d9e2e093a4b8c55f02f925a60ed8fae92c701840f1877a92bb0e141ac495b89d20eec37749578ae614da4a8c2b90495250e02d83e90a0610ca49fc1bb1bf924e60f081508883164c2208bca926715342ed86d91d2524b634086ee924f01ac128803101b9248e44188510c05247e26f89178e1e1bba47fc59b0bc123d60f58e7289e71b6c279860891e7072c0e480530155237e224848e8dc317bc37048db903a215a459c70f0a5d22be35480a505590f861e783e100751c8604580891a9505c6390873f118e05c2390c1290e4220e611d86768e431c840668031049e231c41c8939115e26da41cc8b312661c8409488390e2a220c428808b011205ec352868f1352179c34a860490731c840668031049e04a4463808b011222bc0bd88390d2a24b241cc83901160214044817b0d4a24b415682d90d923e8446cc85310e120e604580890d5620e2459c721019a00c412788c7137a24fc457c2491bd520e6352868c8e43231c32c872110721584457866d0cc626f2457c9b70cca270a41cc721107226dc3328707138520e633687210cb2198c4de873f1d9d1c8604580890e421c1441c866d0cd234b241cc08b0112270c335817b13591c8632c8129118e158439089c30cd608ec4d647218cda231c32c8561025219a411d89b28e3f1c142b0c73f0e3d0d0642787030492212c315428b8bce3a82094c1290ac2256c4ab88c7122e1bf485083410de223d44a8888310c2255c47a80cd0182021404482e905be32b41458e008683253484f88db0b0e162c4a18d7b128904a646387210e8204b4390909f068204a4463891311de20e443fc5990e823eda41cc08b010a0224043896f011e05ec43f8839132121fe4d9896f019a032c0428033003e35ec4c083e907020f041b58cbe907305cc6434721825215844d246e18ce2186a2b0c73f118e033406580c107020ba41cb4439887232042298c7c8873115422c8d64868304a446381b1127d0a36376830483631cfc0b8c5510e4104b62a787208253231c83d808b11661b840b888d9124e0a340948341124504a648f858b210622bc1b186f1010a01ec044808702e61cac44987a91072084c2b0891b011e10e46428c79036606c4135812d0252314c43f45618b323222146c7411af6165c4918173010a021c643808f1f6e246a0b8d07b118e22cc37081711af6158446f828d1c0e260a146c6f1019a02140448031010e161c0b982eb06c6361c6438d2f051a1cac3f583490612093c6c048df916641ec46386e102e2158417583630de2021404386930e5a237c2c381730e562ee46438d2f0fd60a241a48d8b06d20c241cc90491b01237e46388b302e21b842b08d7b1306151c6bd808511be137c84c8f19213632d246fc0cd01960e022b0cd7b11c623fc4708e0d18f61bf41b186f10116022435188dd0b0a21844418715180e31ec1b186f10b0a224c74586fd0cce197447941719166231c370856111be033c066808b011205c44ae8cf112c125764b9808b011205ec4ca80850066007c228808f192105c645988c70dc2158446f836301160214044808702e205ec644897512ba1a74047858d190e05cc4b8908f0af511a626885e482e322cc46386e10ac2237c2c586fd06c61bc4045808902f63224674869310c2220c0b889691bb6258a0b8c033003e022c044817b19120fa44638085005e021c0478c8702e605c42be86ed02860c120b8c08f0b160d8c37888611106226440e808b011205ec83d808500f6021c4c6898507823a146548c7d08d2330c645853d04d2044424a84c102e23992674c2eb0dfa0d8c378808b010a0224043868d0d1e1aac37485e70afa33a434f808f190e224c0b99099192b3a2c39c4c898116021464448df8116021447188df192a2374644c6a3191132561b18589011602240bd88e5078223ac3338ed68ac322cc46386e1192a16642c785810e620bac37e83630de21584045808918f6237c47084dd0d1e179c752456185d60d8c37e86f1019a022c04280890062021c0bd868f0bce17dc12b800719d2))) (q (ReplayFast.packedGroup 6 0x353e0ae8d4ea3eb1c047bc51f38fae21628f8c8d90d9947be124862aa2d3132c8b4502d80da40b28aec3c1216e457430551ed85aa26328f5c4e91d5547a606c84d8a3931a6433086ad2391479e27483f9077921ce3568873229547961338292a3c70b7c36451e189d21bba882c2df2209477e3dd8806a3bb0ce478651db8b122d8a8ecc72d0739193e338864ea3af222442d862aa3ab17bc8e751978e16465a8e9c2d5049d47461ff8432a39f0ffc86d519787fe194a5a5d197169547360b781c696e707240e680f701552d2e5a5858516e5472e3808738a3930b7c8db429185be0a4286cc70b0b72148425d86568eaf1c0486c44fb8eae13ea8e3c5831725471617d8358a38704147894ff38b3e137c7f951c186b60d7404482faa37f021c044835c85f70bec17e803a9a0f021c6834e77810639da8dec3590d061bba8ddc1311e6a08028dcc211073546de7c48fa2a36b1ab433086c6a2ab1a9c8aa51b382de159a8b0c4df22c146c602980a6a35f056429c51618a9645828d6cb930b0a2d928d5c70d0bf61bba8d4c6eb06b1469e38586eea34b2a042c68b64a3472d7c2c68a7a9e1f1644270805d00b2142a6e3cf0f02de371a8d0cb7b222a2afa8cfcb730b0e299a8b3d1670a5d467634e8860a333162c8cc4f138b423c4a8cdc849101946662c18a7090370f0440d51978b0616245aa519581ee029a8bcd17910ad464e2c4887ca323212c4404f998bd21bec7cc518f8e1a0cca85cc3bf2171463627388b292f31bd44bc518b8e160ffc29748db88ce236c30451758df645d2057c055015d462617a837306b506d6395808f0f5206d28c3ce9b052d46160478899103a119a8c1d18314ce16345a551838b12162c52e518180aa02a28bfca6f0b1a2d4a8bec4a90bb545ee16c82ac9d3f3a7c38c5179905a13fa883d107061945de277818d0af145d632e8714a2e710ac02884329da73b4c302517181460ab288cd1190a6145be3858656a2db1a54491516b82de072a8b4c4d301b9459e374864ca2cb13a401d5163897a1b1a8a6c74122994586383852ea2bf13f48aec82d10ad456e7538212a2b319848a59139a272229a8abc6e90dc614ba8aac3d90dc1454e198915183de046c0c8514f8cce1b228a6c4d10bb5452e37f86ad0e6d452601d82fd228f13ac377500581e640128a2c12b0e2d450e0f3839aa2832ce47d08b36a27f3a2c89b513d89a644ee1ed8490a27322147d151378d5a3fea89ac1e701b944ce43088831f4544c634a872aa25f1be475050cd91061c4a719c7011c650d1602e8344907b1a8c41e4fc183b23f023a6c1dd0e99362607c8d88826701240994e138cb6384a65ac4a32199248e32e89228c531bfc3144c8181da3202603ccb5180d26a603e89a8a067018c819508581d2421244ac1e311293b960768ee4995f02146574f1186ca3c42841c10f21051d0e031874292e3077c4b848df8b26237a733c0fb1ccd411e25290469993039c6644fe785923f9a60fc59b183d3fd60738ff484db0aec136489f81e2227a896c4a1087d44ae24e889c912f0af444b488f807e223a669c59719a5449e2ca9126a22308b488850ef80ba43ba872c49521c9369e0f98da6a25307cc8585093808a424a6cdc5a11b353e8632d8fa09d470b54751455d823615725f3c0fb17cd21ae070886a9d771cf475d4dcd8d4237324d2c1f31349435e31a90d6825b1cf409647d583e61f520e2c05303891f2616687c8a24f061c2bd51258976448e16880dca2431a943508906a23f154c2ed48ff842a23fa88ec223049d0a5674d8294a2370bd41975119916640e288bc5490a09445632f869d1c29444e16382548f7f098c70a88510f7d04ce27a81328ee71dcc00180131849444618a8252a21f088c129510d909a442e00983eca2131a5430151078dbe13da7afcf5f0d1544163668f850e31440e3768332a2033ce403a50ff85de0d6a1f8c3a107e135fe07d80ac993312ec0fc85b892a308744a84a5b8b06162c2c48a5a991f323c64c8d7ea1fb165c28350fb820e040c2ee50f997120f045b750f78d2a182c87ac8d90d91269609189a4995f019c07a8cae981303d460450f3809a3afa878ca27145e0f0451450ef8536185c876c225048143ae2708578a1d307cc6fe4f118b0e3c42873c5fb007543961d184530875438e1af83809b4f12cc6d350e182363cca86fc6a30bfa111c34450dd85da256a86dc70b0c9943663568739114e1f7c42f830d0dba18aa709c5e91f421ab470950d78dc61ba478b90d5858e09427f2cfe502f9434e02b80a6a1a311740738497219f1d247b0882309851d1603f811103b61d12866c07f00ca077c3a88748a1970e8424b81fb0ed643267b083eca18f349410c50c58d36180a491c6fb0bd2248c38a50c38d363a82860c5a1039d42fe2ce850aa17b06e405450bb9efe1e2c3dd8132a173136c27b50b78b06137427b50b58d2a1b1a746c7371d1a3bfa83ac6a920e942ce0938d6ca16315cc0c850ad83aa42b2857c1a50e8f038c3a34c8f834a066c64750ad81de3992854c7b1040d42960f18f7ea13b164c246509b8ed20242849c1a52125426615080a68e87020410e8742a127038c049508f8b560642841c045034204c283cc4590125224602280e3112141262ce84df0a15410e06a80d30d79174e036806b0e16194a2e6c5d30b9a) (q (ReplayFast.packedGroup 6 0xcdc02c8304a5e3117c14c519ba3361ada7c2c6a11f094bbe030806306214bb62248ceca5d70b5412a517d8b5a45f42bb52e98e160ffc32b473d892a13122a7c73d0a9d4b9e2c5812b09fd4b962fc84010ca533ae33386950de633ac36a8ed2a5c704fc78652e18aba14e296fc4b3089d4b7637686e70a654b6e4ec853d157d4b662d481791e8e210a96bcb3506d62c124cbd01b236e0da44cb52d59d061412969c36904860cba968c85b11514b3e2758534a59b4aa489b52cb866e3c32964c36510c14b1e37883650b1a44ca77cc05d19c137e62388df88acb3be42b252c580d2470408d803aa58718943108e428ea71c043a98f04a5831a8c7544f5983ce021c0828f58a57f079c0c752bd81e640aa95dc1bb03214a06020810f033603a40bc928100e94ae60f19252a56f128c3a452b5892e1d22817c10100ce07e481752b3893a4ac61d283ec9fdf11647f752af83b24212956c11b22511e060208780a5570e2c39952a783c60542950c3a121d713d41e1507f81f612a423880a9004a113a821c16702c2335a7c2c5f10d153a362c890ea9c1f1d8c03a4cf18bee357a1b8c2bf06e13306175830c99171aac74649a181d207fc4cdcf8100e9264e7c28714929305740ad8c18924b01ac03486eb0dc60cca480cc1b0c4a30ca389ce0f0c5919be83f871286772404678806d00d60cec66089a0867725244928901133619bc4c986690d2a0cec355806d00ce1bf485088890eaa1b1c25e842f077e3e7a4a4ccf100d601a4176870d066e0cca480ccf1067618dc4808925066e322a480c99b19e219cc4d0866f132619a434a833b0d561bf485088890eaa1b2416f89011d1e406c4a48df786d234ea337ccf10cde268419d86ab13364a8c11d89008cdf17bc036806b0cdd33c6821833a932f0b641cb433b93364a844d0873f067637dc4c9433ba54e265c356806b255244dc1b4833b19e20cf46f6433b80d601a419d832ca55322944288fa0a54f01b403586730ca14a864cd92a1132e1bec85088811d1601ac03486ad226e0da495192a706d6249419b832ca54f24044a492a59abe09f48d452a38cda0b7c34c91b69abf1a946af52a180da01ac2fb916ea4c3192491d4e138dfe384a640c497190148ae0ad92a08a9f1c1c2a752198b2a49823f7c0a50fdd467e2ca921891ff1d0447f5199a332467a657c1f9195d237e35188de99bf163c66f4f558b2a48aa6fdc5911bf5051e03081469997057c6654c8d83ba3232706c0611ea931260eb8c4889170184706448989161cc424452a183aa494a612c161190218f443a8017000a309294fc07f1b154a760278f08a33b1bcc8ce4dab85ce0b9406e454f8a9e1c7210fc21f1b554a6e1798304a5330b2c7ef51cd842e0e6a68cc127239930de68c8c3702ba35623adc75b0e314a5e14d839aa52b1a2c3e48656a527497c1745291810a022c247528f810e022c2be528d82aa0cca945c2f724814a2637286e702494a1e07a80aaa50b059c0ad8bf4a5071bac3718330a5033d1c3af527f8c8e1bba93ec215187d49ee26e84fca4f31c34329527785f23c6a93ac03b030647028f0c70f23c1491e11f9246a4df073c0e5813524dd49ce1768e5e99bf16ac6ff4cc39986304466f8be2a4e30f54271850aa28f1c2c8a3526f810e00ea936c08701120d7a935cb810b122d92670c08b19c149a62dc8da724cf07e41ad5265830604d40e6526385ee245a930c135030a0732915c1852455245e2738916a4bf0b14165868a9993011c664525da4b2496e1778304a4b30e1487f4d3f83e23c6a670c3ad00752fae69f8cfd17d60584670525784922df292acf7f001e2132929c10d1efd34fe60b8c0102ce34fa60bc15b02ba305a928c3b9089d47ae925924123d5493e263812f0f762082926c2ed1ef9492e17689169a3b0d8c7cb4181830215e2620cc411a39491e7558e21248d492638682f70ddd491e09a8304a48b1a7c14c52438666047c37752418e1e451a91fc1350075388617882f300750bde17b8e209f67015c7d94317862e1bba91ec51f0a261bba710c2f9007537ce7108c4304b237ca91dc2d504a13a3637c8e8ca4731b5c27b5237830a15f291ac70f09d60be43774e1b9876386c12c8deaa467167c741803b026e141a918c5a522713fee7fd8ba8920b029448252299166358638786ed065d31066b0815d18811dce03287728e0b045c08c86ee8cdf19bc38286529b4716846d14c27a452375c12e8c268fdf16843f7522f823a14d2916c249175148ae2778578a453096c12f8c1aa44f1a5c6735139a27236ea912c7c70f5536861ba8da0a4471a94910c59b1a49026604c82e70559487e00e802d00ce01b41f4842ca43b0074016806700da0fa4218521b8a6a3f742975173886645cc7605219830e15f290bc741042a166c234c54d08d1387e2d285dc9be3387c62082591be13c56382873d0aae3c5290ac8a50e71135626a85830b0a2d4a26acb790b122d72266c4d5099a0372909c59f0a0d48462c18afca41f1c2c37790e78bf2439a8d5d1ab0075371e441888110763a2c6e385649d3f3a7c302520d8a921e92905c669173d482602e9086a40f0ffc215520589d217e48d3520389d2397a900cfb9098547fe3fc87669cff21643e28e7e992b325443651fd8ef2211c2d451fb8b4a3de28fcc54b0f4947de16f86690d91) (ReplayFast.packedGroup 6 0x46c62d81dd070a319a9b9c1d30aba316a9b8c52926df1cd4639536d854a3eca672c63719c93fee7868dbf80b2050a600c7390df23fea484c53d16f5146e60089088a23146c28886ee9a7314842938f16982336fc60881651a7133560b2816b02da33527bdc0e91ef54b6e96d8ad6a6d71c3c29941818b2a06026a9c5a1090d30c66a98c309a433e3c6904d23a6d6348c22c8c6ea6d711742298c6ca6d30e8472d536783aa053a9b2c497098d4d8e24d8cb2a69b01741f44fcf81c23f3a779c4530e7a386e77988208e7b114c39e4cb381da131c7fc8074993b3ee42624bd99cca122c5e8c01707d92f3e1af81f106b123964728bd917a2096c5e74bd984ba097c64e48e5996623945ec4c19984e386a606c1f30ad6064a603cc07181a3062680c6eb0d06438a656c5b9211203722b4ccad0ad22fb412c8d0a97bf04840c745699a02096c5ef447388e615a46984b4f8b1616345a7526f89be469a4d6d0a324de26b49a64c8f89ba04ac27c4c4b991e312a9b0c3dd19dd260e4b08585130543f62a990fc935b19b44d6526f8cd64d3200fcd7b004e0214019802f003e00c40a1859524dd340612e825f1a014d7e2c78732a6bb1a94390535b8d523aa29acc6e70dd619329a6d34d0cb2158483e88c70e3e05c29a6d0a326994d5e35383d925214d5637188fb819e0334045808911f54d4e26f85470a694d460ce8200a69f3d841fa534da69a26ca83ec089010e41f29a6c66913854d2e273857ea6931a9c30d53198bde4c62821ca4f0b162c8a676c03709da33b4821857684f34d1c13c91c4a68f00ec0c691c0a68b496c02c931ca29f1a548a75343a06e0e729a0c2d70d154cfe2218688a67b4bec9744f9f8d2a3e7a99dc6770865218e3ac8862a67320144175027a04e4aca99bc2150bbd4cd613e8e3ea66720143fd533188fe3372384c0e725661154384532f83c2494a6bbc5e91aed4cb60768feca65716c449953298cc2286a993c53d14254c9629e8a14a543012495053238e020dac1b288a0a6431a9498fc5f70d154c7613e8283048147be38191eea37b0d5c3ea91bca6370454894522fa45e486a98cd2fb0cad4c5e382803aa62b33b4989d0e90aed0c8637786571e2e0b4c190824ea5174a2c01d529989764a628f8d1f10c15449e2249126911b0dac37e8665198222347d15303897612cc64b526783e6499a96ac4e724a133061248cc097f7017c5fd528781d603bc0798c1497f701840328bfaa377017c07582b10ef1445e08681d52375423e2c7859b03213aee2cf92d498f30e8c21e8c790789392602592869c8301544c34d599ada165c2a38ce980b614121a3c36b05d60d1a61ac6fd214130066748c01186933f62cf850a99df137c88b4ce9834a30d2649c1d701e21df2643c59d0a19313e37a858b10c11dbe3b786bc989731c4677819d19f930d6649819b190d30060d08d78939f30044e7499393261b32600c6650cd619b45d649cf91d62ec43318bae91d7197c3348bb291cb096465241a7a60635b428188e5034e2314466cce902da05846ac48c5860635b2461c03f012108260888f7e834f23ac0d380e304121ebc3b088e503fa1d042cb8d6d0a061794981808d00fa0f7420c8403261a13c410487af106630d40fe85971ec21eac3a085df0bca273c84f81cb03e6230c46788cd14363a4c1578c010cd61512461d09f09e230d40fe87410b2e179472088c511863a4c1578c010cda1512600cc011896313c0ea849d10993906333865b0a8a312c9878c4e939f272c33489ce986b14fc62b48eb8b2e1d040fe8d6d0a06177c2f285ab1d5d23962cb874103fa35b428185df0a02069c0719303186a08243d7876111ca044c19b8fdc91cb1d041cc87410b2e140c2ef81f700d21d042cb85030bca177c1ce82c92062427c47583dd08323aec98688e511de199c61d4c358e8207f42ef85e50b5639040b68eaf022607dc7ee870f0a52016c071908f066e30146198c3503a64c441024e4183fa1d042f285df022607dc2d58eaf1fba1c3c294805b01c6423c19b8e411c924c446cb81d304094c463d7930b9ec24aca119c2330509423e0348087032e064471f837305ea08cc7ae92749eef1a946924f3d896615cc4db4d3583e20d5403c4d31896626da605c22b0c7609425f7c55903212f2e15a8f40922718d437741a7a61606740cc930303fa1d042cb84f11ada140c2ef84ad1c0e04e40d3839907360cdc08389131fba34d40718c0b26222fbc698930d12df075c809491383e637f49428d2901a62f2a0d4c3030739069e2cb874103fa35b428185df03f204e49858e0708fa066498184f10832423c0fe87410bbe067407181a70352302c9888bef02da4c3479e854483531d040348f331d760e746c682a712de023c48941a78e8207f42ef83690d2616940d381a91eed4c46071816317ae1ebc419853e9a6b34d4605530f874a12741fa530d807e01d269ac16d02c62fba605c0e3181634d401f81d502c2266c103530b83fa1d042cb930a86930bac1a45285901234a2821c1f3031d2f86821928517c14c2e2a985e4a60f0754983530983aa4c14983d02102954c160ad8c64a60707f43a085970836107c2f2530190061dc2758c1f71d614bfe0788200a5fb28fc1248a7ca5f708ac166824ea5f3044c7d48158a5ef447402780c71d814bd682292f385da))))) (q (q (q (ReplayFast.packedGroup 6 0x3164103851d27b944063bb8c5f0f7231bc9f182bf17fd39b60b18c70816f1ee463793e30eee317c03f80b718b607bc0f88c5917fe319a3c4d3fb18ba1ee463793e30eee317c3c4807f0006003c62d81ef03e23164633816122020e9a3c4c77718be4f5c3dc8c6f27c64d9c635877718be39b463b840718d24f5415f82b918ce31849f486851fda348c3c453d5a6ce31ac2038c690f7231bc9f1877718be018c0e88f670ec23fb420893d49cdb1ee463793e326ce31ac3bb8c5f00c6074473682c11ece1d847f6840718d14fee3bb8c5f20762f3412c8c65071a318a9f1c0ed01e24f8a9f8d36718d61ddc62f93f1179a10542048c7518d2188463b938f26ce31ac3dc8c6f0eee317c03181d127f64ffc3bc884d108e207c26184510a6e15642db85a918e54ffe3bb8c5f05724ff63428c60a7f71ee46378c6d1a460e8c9fbce1b09854fc69f88777048e317a9f8d36718d61ddc62f93f127ee4fe6634840727ad4fde9ea877718be018c0e88fed0eba09247a7884d00fe003c62d814b03de31629f8d36718d61ddc62f93e788224f5e12e8c74a71f02040418c610d0a31b29b3c7b918de125c9b38c5903de316c03f81d10eee317c03181e918ba03c40fa8c67057e3d9c7b080d901ae0fcc823861d271d4176214841f18ea417463453678f7231bc9eb8c5d01e2125c3bb8c5f00c607449f88c6703e2316c03f93e71fee4f9c3dc8c6f27ae317424b80f1184a2f349b38c710eee317c16082b918ee318420f83f318d23d8441184c30d0a348a9f3c7b918de4f5c62e849701e230945e6936718e21ddc9f38c5ea7e31ee463793d718ba125c0788c25179a4d9c638877718be0afc5ff93e78c4610a463a53d78f7231bc24b877727ae317a9b3c7b918de125c3bb8c5f26ce31749ebd03b03ce07ac5e68c5b18ce03b444d53678f7231bc0e880f102c640849b347b98f722f349f8937ca6cf058c3bb8c5f26ce4f5c9f353f1a7e231d43bb93f584b6317a9f8c7b9084e2f323dcc77718be1ee463393ed98ca0e0c75247b9a7da31d43bb8c5f03a20afc3dc8c5903de07dc0f48c5b18e6317403f80e927e24fd43d58206a7eb1ddc62f806303a2213425193f3881a31aa9f8d3ed27e231d23dcd3ed18ea1ee49f8c42327a91ee63bb8c5f061207440a7877718be0c240e880d901ae1e4431e874f04b2318c632838f071a0a6c62e8c6101d2020410e89510f72187475b8c76a7df0a6c1c753ed8eee4fae12e8c5ea7d307ac0fa8c5d02c231629f3c30918cd4f9607780eb27c7317481d8bcca7af07440fa81f118b239a47bf5261a706319a792c64104a11dde3bb8c5901ae319418e911c8eef035c792830727ae2f343bb8e6d02c231dc62e81e703da088c82a8e6918e6498430e8c6b254e128c9f05073894a31da3bbc0d720aa1ddc63a863b18ee41cc3bb8c750c7631dc3208c6b094a3c94635861d03a20c1c0a793e18f26203c1f94777979a035c12f8c6518c6447418e831918b21ddc9efc38d18b94f769ea8bcd27af031483553d598e23db40b681e918b939b6736816120e731640fa8c6703ee4dba736cc5d03d6319c0f6936e8eef2f340748c6703a2035c06880cb0eee31dc9ed8c650446447483393d7063e0c54183861d0c8631ac37793d518e607cc62d8e691d0241cc3c9863d18d2203c3b18e6300ea13bc00483ef07ea31bc24e8e6ca7b72f349ecc25f18c51dde5e680e918ce1ddc62d81f326dd4f5e06b864920a94f5607481d1018a035c2518773056a0aec6318c6127a30a6c1744777a7a22f349ea8c6b094a088c3bb53d5844604449e88bcd0eee126c63781d101ae2f3488e830720e6100c6344777822201fc0e880d70eed4f4615e82c3056e318463393d118c54f4e183824ea7a33e941bf8fd4a79f3b045e653cd856a0b0c6318c77020e12bc80a53cb896631ca9e4cc65063a3e929e3c103199d4f1624a83a308794f0e24b93c190464efe7b08748a77b1cd463b53bb84b6318a5ffc1e100c20c240088f671ea63e0c00a824a8023003c0088bfea77318741ff8c6b00ca3fda9dbc2af058e0b2462f8c67043a0c24125878f12d140163619004a76b07540eb8c59064e319a9d7c10718de125c24c93af18d54ece6938c76a76305840ac8c58a75f14a46394fd789323f5a9d6c40d27572f349d4c25f18e94e9e7a68c64a4ab208c40f8f5724a94e9604589ad18da31d42138c6f082a4e4463553a380ce03fc06e53a1867e4e7e0cc818ea73b075c15a884ca737316c19f818ea733020415d8f66a0330acc15c8c63203231829cbcc65063a317a731cf5d1cc54e56632831d18b14e4e0798065092a020c4118f670e7a302c3628c74a72310847c780f1092a130c9858822a71f1af463b538d818e032435e4c0b855e0ac415982b718c2317c6058c76a7170e0c6325389893631da817c4a3205e31ca9bed03718c5416e1c68c6490cf03cc36284c690934df462f822301e6219c7b08849094a01949c2861d20ee415463082d320b6319c0f08c5904a64e1e18e8c64a70b12941f95383863231929c0c25b04b231d45e6937d26ff109c637537d8c4a129407986c326eb4d949ba8822a05f127424b8c6d18de022c817537ba1c23192084cc5d0212075c6b78c66a6f3096c63a50c183fa07540e98c5918b643049565377a6e631929bacf6107e54dce9b98c5d20d2) (ReplayFast.packedGroup 6 0x31ac9ebd381209f4e2c631443f8236316c03f80bd0926192c62f80630efa206444e8c6d18ee124c03f80bd00c61df440c8f671ec210fc2af8c73096e413c635443f892610fc1d283a318d631a4204840727ae2f3244ec493097212ec25a8c6b18e6227463652438c96317c031811b18b601fc05e81dd248649fc9ed8493097212ec25a877d18d631cc6368819113b157c44e53dba486192c62f811f023a00bc9ed8ce518ea502605b825b04ba318c9d18bcca7b71af4921537198c64c2612c8bcca4ff00a401780b701be4f8c06e84af18dd490e014802f016e31dc92180df27c6037463784ad26dd490e63b811b18b607743258c5f00c601fc05e89711ece3d849b8904718d525c608e811b094e12946398ee918d5192e9c389708c8b191432586eea48331bc083810127b5452601a82509d4700d47518681246902f605e914924c20be416182bb18ee31843419240a29302f41578971806a093a3e7c89518b1190e321927e817b317c15c8c61057e319c3e78355006e00bc014802105f60b0463b80350d0602f463984eb229214ac09240bd98be0ae463082c118ee1a1463682bf18ce1f3c1aa8c5b067e02f405c810b0abe25c43cf87f70b511f3e62f82b318c602dc01782af24860afc633802901ba0ae4630803505ce1f3a921cc5f057231841598c63057e319c1608c7701660abc08580b728120e041c4830705f231741c1868324860cac9848c58a8130b0463b84b518da12e463583a5097631cc15c8c61057e319c05e810b067e0d5462d855f12e21e7c40c843ea0330b0463b80b7095e4062a03c1e526e60c6c6334e71979a12649f18e7118c6389c63a840718d23fb49bd875d0eca210441385a91146156422885369c4f09747134e71979a39c4a01cc69080e4ea2738cbcd00be12649f180431fda39c4659876118ce4dec361939927fa31da9bdc1e303be079462c8c5b26f6319a738c4b10086126465986c3204a31da70dc05f09324f8c426881f1146500422885370ab247f2117cd3918e608b4117851118ee08ac63082bd0102126c9f18407082a31a45e6805f1c3639c42738f170a5a31647b681e31e5e3fb270dc49b097a31b469194010746386a9f7c4b10d213f5e0ec8fd6a73f19dc4e78c7490f7126c25284a118de31ac636808b10f54d8e0f0816126c64e7c3ae8f4f1fd54e7e9f18074a6c7078403093e300060024002814b0f263d5c833880f0c3a0fbc635864918ee413624d82c31ecd3f2e0318c6101021d744268c65196b319c0eb93de8e8716ac78d426d8eba20143af8383081a10642118c6718d631a463882bf074232d4630821d0e86042c13682cb18ee1294826426d996a31841c18c670ec61ec43ae87c7016e0e3c1c6828718ba3f2c136816d03ae0cfc62d939f03fd32d616293ee86db31ac1b693c30d5a227a1b6c1d90b4a31ac1d0849727c602dc1fa880b1ec2211c411889f0d7e31d421485a90d621cd42ac836d196a319c0408c5b18c214c41aa8196a42b31a463583a1092e019404593e3016e12cca018c7720b6317490a806701fe4e8c80a88090592317c6308c670c4a075c9a79398a42b022ca018c7720b631746358c69097a2f3421693630c3a48529b1c49727c64d8aa01c4b318d631a425e80b705964e8c2169403280b416c62e5403816e12cc16593a3179a125c9f194030c3a4d8e9b18c2aa807125c03293e30d0a349c6308c670102075c15d8f670ec23fb49b1c1610a32316294ec7f7101e31a408492b518d504269f1810918e612640ec84c9898611449f88536821331a4264841502122f3463b804302da1b0c9b144c9876614ec9f184bd18ea10d436288670992126c2288c770d0214dc2b7806d0a4e4a7417986ee821307f49f184bd00da0b6420a8407179a31a40b68fed0ec61d943d888272802022c0848206a8034f8c25e8c6d1a46125426153ff897202dc16593a3135a4fee20a8c74a7e315642d44f9385963e4a9f4c25b084e31d29eac3a1094a18741fa880f0eca010c9b38c5d27aa317c82d93dda702318a9eac0430742129430e83f5101e1d947b080650a764f5463180eb00ea3db47a6831d18ce4bec9b9939918c14f5602193df26cf03a40b680749fef3fdc0f2912ba716319a7fbc4a5057a02048958ff7242b18947134ff781020af4252806527c63fda895c06527c61df44078f658c3a0fca1b6d3e300ca40ec2108c5d18d207647b24175858e0ba414386ab21ae0fac25987b918da401c4038f711026485431f936718c20af48958ee504e20cfc1b6817518ce316c4d28320a6cf0b1c14384b318da401c4038f71242a0a7c9815215a0ee0944630821b22030af413747b98c3a1ee4713d06718bd1ee630e86251c4e31da245c48b07d91e2624d81d500c24f8c35f9255098d1dde3a78950833f3fb463440b78f7231bc05b849918e64d9c635819f0a2a31c20cfc77718be1ee463780b7093231cc0fc8c6703ee316418481ed18ba07cc73493e302c64c1a05bc7b918de4f8c3bb8c5f03a24fc49fd8c5d0f122f3405b910118ce07d40f881f918b2316c7348c7327aa4f746388fc11cca3dfc0cf82c10f26209c41b889f0986150c29f8697189e1be490a53dd8f122f349b3841318d54f569b38c6b02c6104c63851018f7231bc9f193f1016e4fec62e936718d61ddc62f806303a20afc3bc87b12202)) (q (ReplayFast.packedGroup 6 0xe9e3ce8c67112a318c21f83a718be0424635889b0f3a319c017889518c610fc01480b700e605bc01b80210f120c1c1c082fb0c991e2603f807318b2076c44a8c6327ca1e223cec8950f3a318a44ac89518ee01cc62c807f021231ac05e8029005e02dc165927f18a203749d18103020e2f3462e8c6f02c2125c6c54c51912a31dc0398c5903b601fc0848c6b00c202f424984b50efa31b440792b0913740bc984479d887e4f941d38c5f00e6316444d810918d600a401780b70926125c06e8c6f02024c2221fd3e5112a31dc1d38c5f00e605bc9448c5903b60424635810b016e0b5c1688c6718c20c241a1843f0f3a05f425184970ab231cc6378f9109d63e1a44ac3a718be042463593dd112a042463583a718be18940398c59058a4edc6304895821231ac1d38c5f0c4a01cc62c889527ca18cc6288c62912b042463583a718be4f740398c59074e317c44a8c5198ca25c6184838318cd244e8038c6c912b04244898c6a8c670424635807318b2042c014802f016e037c9f180dd18de12b42548c73112a31b21d3c035074e18cc9f290d518c518ce0b783a712e200d4319879c92e304246358073006a129463b82d504ae0be4326c4eb02490e9e01a83a705a64e0c12743a780e605bc9448035074e31d432693e327ca31bc63187f1084e0be41988bcd071a03a462e464d98ce0e9c63a86350c7619340848c6b18ee244e252879d80e6316403f81db0f13042c05e8f528c9b04246358c77094a01cc62c81db00fe018405e810b006e00d4183891318c64f9412792fb1fb2036c6308f47068605f42ac8f5e874f05bc0848c6b00e600a401780b70cb20e9c16a864d0926125c92080dc8c9b01cc084816f0cb20e9c16a927f18b2076c03f8061017a1de431e879d12d10e9e94493590c9a1ba4092410987fe04220cfc07318b200a401780b712e104260398c5902160424637840b081e2f347b683a7017602d47bf8f39033d0e9e628810918de103c5e68073081a31d462c8029005e02dc1d38c7303c6383c06f80eb01ba318c16393ea874f04246378c51074e01cc62c8029005e02dc3c48c6312e336340838c67202a0c2462f4789821231bc20793ac821331440398c59005200bc25e93e31dae31cc28a8109179a3db43c480bb03aa07840ed8c5d18ce316c7f38c632756101c6348fed0eca209c4b884c508a2255c69149718d864eca3c4ced718e614540398109179a3db49f18c59017a042c7bf8e0f1cee18f4636876312e23fb49fc8c5e82133b5c639851518e201cc62c80bd021600bc81d84150812398462e8c7518d207543c48f7f18ee1e4c9ff88270fee318c08494009daf4f8c25e84eb00e6316403080bd021616940f184991c1e2f3481d84150826398462e8c750a6617747329255113e1c1c3d086611345383e0398c59017a042c76b8f7f1c1e399276bc3a7060e01cc7b6841118ea4fac01a825298a30e9c183807318b202f4085803501b6124c25b84b10956095c6398c6d18de317c0f1808327c631447324e6d82c23172628cc591cc22f349f38f6c874f01cc62c80bd02160e9c24984b7096212ac6398c6d18de078c04193e31ea50e9e0398c510c7a1d8c76b8bcd1cda317c1d38c631d463db420893a89d474f947f69402833f102c201819e92e3126c7518c76874f00d405b83a7058e25c2736ced7179a314431e876304b239b463180b5074d3b5e6288793104e00bc81d840f0812104c62e8c6f18d231c4a00929d18c60e9c9ff93889cdb01cc12e8c750822101c0cfcf6d033d31460398c591cda319c76b80bb03aa0e9c62e8c6320762f3478e82d318a13b5e7368c6700e631640858029005e052c7308bcd1eda05842088c5d18ea3f9c9ec4e6d80e6316408589389cc340ec2098e6d18b90e9e0398c5900c202f40858e6105960b1c16482c518ee317c6338c6103c202047b98f6727c631bc205840d18ea18844a8874f081e1e445e68f6d074d1e3e3c789509cc301cc62c80bd021600a401780b701ba4e8c06f8103179a31740b081d502963834707c63d0006383a628c07318b200d40f181db18e6316c29081210c8a09424b8c87b18ee19241284913858e1e7601a93d28c973d4c319c30704a510fe3ce87f518a101ce21f807318ee0b5462f8021018e0b2c6318259279d01ce325843f0236316c03f811f023a02f44898c63058e317c7308073206e2f3412e8c7512e218cc635497198be018c2528fd906c303a4a0240739cc210fc4898c63058e317c031811b18b60b2463382c518c20d0c08e83610c9601fc05e89711fb23b5c6358625206e2f3403989f49daf10fc4898c6302360b24633811d1dd24dba730c11b18b610fc4898c630592319c1628c6106860b1c62f821d017a3dc413949139dae317c7308bcd006a047408f825f18ea319418e82530c7e244a730c43f018e398276bc2592702096c5e693fb18d5192e21f80db0236316c014802f03a6077462e8c6720763f9c1698ed7179910fe017843f2486319c3258c5f281231d49b98c6b082a4f5e9f68bcca6e7490c633864b18be4dcc9eb8c76a6e700bc3258c5f087e502463a811f023a339435e443f887e490c633864b18be4f8c93f8c6f18ee12ac9ed443fa486319c21f8c65113b0c6c9b9443f8926490c633864b18be018c08d8c5b00fe02f43be8819113a31dc21f84b127b7) (q (ReplayFast.packedGroup 6 0x32406389ad28111fce1b68c75135a1fcc62f8971018e0324a044bff98be0db49bc497184a631ac1b68c750fe6317c31193bb12b7094c63583b718ee0db463a89ad00ce02dc05e889b18de31b49f18497074a0fd47b0882309863e3c49cc0511d811fce1db8c7705aa41523cec0dd05aa4fd21dbc36d18ea26b40338011076e188430f8c5f18d6103c63793e309361afc027822300760e7c1d583b318d23bcc63643b784a631ac1db8c5f27024df23c7cc630bf30b149e843b78bf21e841298c6b094a0edc637841b18d20e841fa880f00ca40ec62e907718c20af488793b50efa4f948338c628bf3094c1b68c750d5626b403380110ca2013c111803b0bf2436a322c2e9050e44021dbc25318d60db463a86bf27c612949ba43b5a79631b2129c36d18ea26b40338011206e318c12d8c5f18ca013c111803b076a0edc17f86450dde1c3c129464b8c96063a1b6c7f306da318c605842718de4f8c81d8c5d0f3a31643c7842918e11e3e24b81d502c61e3c0098bd88f1f058c3c7436da07631749d2893906da31da49cc42718de40ec62e80b727fe226c635939118d90db62108c69084e31bc81d8c5d082a31ac1b6939118e64854636479da6fe40ec62e8011016e1e740ec81d703a631cc6338c5b0a5214ac635939118da12cc8608573089e3c6c1a9895a8f3b1e749be489b896a0b2c9d1479d8f3a1fce20a8c6a8f3b1e742108c688f3b0e8424b8c0b27c63194032903b18ba004405b81591e660c1c63383ed10163d843d887f31ece081463e807f03324e6a3c7c1d509151e2624b90588c9b40ec62e8497096a31b49c8886718e908be1178f24858f02dc25b864d058e0e9c493464d8a2a318c2948d3918b23db4751875d1e9e19323bbd3e305a60b3416a8c6718c231dc0f08081209919361298251060e0b4c0a781e118cd192e19f8c7c8c6705849ca43a7874e444a21fcfdd18e50e9e0818c5d020e31bc18ccc65060e0c7418c8c5926c6319a0cfc4a5056e4f941d38c610102067c7a6910f18ce0c7462c8f6d03c22f621d3d077033d0a7e08385f701b612a41748c97053e1a4218bc1590a26147c18b426d874e04045e6826d18c631d42578f1d018e18ec35e43a784da318c63a84af016e0d8462f825927d22f321b0c2d50c76249a136cc7506c218ec62f8427179a108c20c8c7118d2010c632838d18ba03a4136936686c312bc75b4329a7ca0d84631410983b240fa05ec1071f2501ce5e68073017a318c0368c6b093a31b463280d30186124c17482a718aa16f423684d880e7042405b8073059640c2084c08b135a31b463a849d27e502f60358f1c80e731745e68c6302c202d405d825918be02f46338109060e01cc2e09307040e31c400281518f5e1d849b34073860e31745e680730176124c05b85b902a2316c7f587910fea3a246308683122e0c546324109979a01cc88e40bd98ba2f3412c8c5f00e6042405e81519b4e31b424e8c6b0c9234e412840bd816e01cc7348c5b017a0cfc9c183808213051424980b70b82133469386490c8e31ac24e8c6d25aa14d205ec0bb193215647f2887480e70b5478e4011806e042463583a718b6004424984a3093a125c6398c6d18de15cc22784d11b4d00461d38c5b00e6316405e810b005200bc05b801118e605443198c77271e12ec06e832918de0c4c825810118ba318c5e6816121590ca63198c77087e317c0088c73005200bc1948c5d20764a649b8432982a218cc63b938f002231cc194843f18be0424635807318b2018405e810b03aa30947328f67179a058c7b0864c8c670044639815106520e9c62d810918d601cc62c8021005218cc631904b18de192c62e8c251dce2f32325c151002231cc3198c6300e6316421f8c5f065202f40848c6b0c4a2ffc3ce4633821231ac21f819fa702317a0a8c43f18be0424635807318b202f40a8863318ee18945ff8c6705924f720a8c0db087e317c0088c73021231ac0398c59021602c49f193e518de318c0cf82cb058a054463b8c610f2218943bb4633887e317c0398c59017a042c16b82d118ce31840f08309205110fe21f8633059a318404080bd058e318c9f2807318b20b4c63381e1277118ce21f82cd18c2020405e82c718c64f940398c5905a6319c0f0810b006a192a21fc10918d601cc62c810b006a452430e83f3101618f4127830712724982194c029005e02dc06f93e301ba12b46374011806a004462f843f05a64f4c0088c5f087e0b4c0398c5903c6042463583a718b6048c09080bd021600d49538793101e18cc7a980810106004c6308c6d07ea187412b868706521bba319c0350c6510fe0088c5f006a10fc3c493e518c60b1c319c6330c3a09423c4cc67021601cc62c843f03c602f47a9938f277910fe0088c5f060e01cc08485a5074e316c09180351f5e094a008c07318b20044184889b18cd004621f8c63021231ac3c48c770c4a1e3c0398c5903c602f4085863300223d4a44dc43f209d1e3e0398c5902160b141648c6118ce0c243c792a68f1310fc631807318b2078c05e810b059649fc9c78f530f120c2444acc5d0f3b0e246334789887e318c165927f00e631640f180bd021639947a98971260910fe0398c5903c604246358061017a042c9f28259179a40ec62e843f18ee4e3c732877d02c6203c326d05d18e110fe084938118d5) (ReplayFast.packedGroup 6 0x21340408c61053e3f52166c175275e067a14fc24718be0914183826d0fda05d40cf810318ba0cfc1b98c6703ae0dc2123d387048b067c0ba8253179a091462f83a70e160a7a122c175033e040c62e82cd18d614a463981d9020e31bc24c851d04a62f3487d826d01be017c12383ff160e1e84122884c848f05d40cf810318ba041c63782cd18d614a4639826d01be094c5e6805f0c3a39c4636824702110b36136880502ea067c0818c5d020e31bc06f8253179a004424b9047256631dc636868518c20ae43b981d9087d0a7e136880502ea067c0638253179a0e9c30e898d0a4a31ac9d783f284db05d40cf8253179a09b462f83a70e160a7c63885131e2e1fc41369396853f05d41298bcd033e09b462f83a70e161d740818c5d01be030c060801102da3fb46348fa504460c94731426d8eba05d40cf810318ba041c63780df04a62f3412e8c7518ca09b4638816d1fda31a48778c61080e0ae463584970ee6227465a426d802202dc38d83170c1a17dc9cf419f98c609b400880b7270e05620bac175033e09b662f8253261108be2b58190833f094c5e68175045e0abc1668c610446067c6378081019a01ac008825f18ea31941948c6b063a0a7c31f826c8653094c5e686410f9e0b1c639431d98d2094c5e6817518ca097c63a822f05aa31dc0cf8c6f0936017c1f583a1085a0ca4887831d18b243243bb432984a62f3402f8011016e187431a83ef062e3d843bb8c58833f08bc16a8c7702ea094c5e6825f18ea31942068423083231ac6388c6927aa067a14fc06b00223194111910f063e09b617f8e62845f01ac0ba93e504a62f3402f80b7045e31bc7ad8c6d01060a7c635849d074a097c1368c6518ee41547a6911d063a0adc30e8c6718b207847b1429f845e31bc03580b7095603744d6840d18e908be0ba8253179a4ea40ba822f18d6125c82a861d0c7631dc15b86c310921ada117c22f0c8202dc25c892682eb318c1948c7502ea0a7c62f864120cd0a7e14f8c6f18c605d403680b7076a0d8424d849518ee31b4165808b01b90d861fa83b50f1e318415c808104a62f34632829f18de4f8c631817500da0edc02f80b71ece3e0c4a8830706c231dc16580dd118e0e0c8df436198c60edc3c78c6105720a7c63793e304a62f3402f83f501023d9c7c189510ef63f8410e8361059209cc1b58c6687eb3194631838319690ed63c78c61043a0ae41298bcd18ca0a7c63793e318c605d402f80db092612dc25c8c7318ee0d84a0381e318b10d86040877b1fc2191214fcc63065231d42068175876e0ca463a8c6b02ea09b463b841918d20e841298bcd083231a4021842318e212941fa880f0eca1d120bac17518d60edc05b8c6f053e31b41b08c610112202480a8c5f00d231641298bcd076a3b9415f912a876b07540f0889486c331ac1db8253179a31bc14f8c6d200e20343a7836118be0ae44a883b51dca0c1c9bb8c5886c3099c14f8175065231d405b90d706c21a4214fcc6f02ea02dc045901518be31ac1db829f18ee0b2c06e806918b24ff41dac49704a62f349f1805f18ca0e0c6338cb506124e647c18950853f125c1298bcd27c60edc02f8011016e0b04632838d0706317463381d70bf231847e593991ec23e0c1fa889700120c1c9d8807482eb31ac8078493076e0ca41298bcd02ea317c82d8c5d01d21e7463783b518ee12ec25a829f18e631b47b08083206644aa1dac253179a0b04632829b0706318465a8ff71dca0ed23cec253179a416c62e80e90926036c06a80cf00be02dc13690310952406463b8c7318da07640418f671ec2414214fc253179a09b425a891318dd05d61948c7520ce18ec63b8175053e31ba0bac32918ea094c5e6817518e63fdc63092fb20b6193618c8c5c876f0edc62f832918ea094c5e6864d1c2e0ba463b82af05920b143128c6b080e31a4021832918ea094c5e6840d082231bc63893e309363f2c3a2d367280919361db8c5f065231d41298bcd00be02dc172864d18de4f8c3ce8c6b00da101c63480430f72318404082b9043a1f3c63984b701ba021c0458c5b18da14a424a83a30e8a31623e7c40718d2094c5e6937b1c351ee603680b707fa20223cec329076e317c3268c6f050e125c3dc879d053631823cecc7327c6094c5e6805f01020ae410e938b18ce07947c5464d98ea09b463b862527e50ede30e906686530ca430e83b686db0b2c816432984a62f34194806b27d50ca64d68253179a004405b836d04ba317c63290151f4a088c18f8f4d09260c541948e6318d219346358c2b0c664f7a326cc6718ee12dc9b746439e2e09421b6c9ad016e0b2c06e836d076f094c7138bcc86db02dc4d680bd18de094c5e684b518da12e46359007101e1d9425d8c7327c60db462f8647076e4f2403a8c5918ca0e3473643b784a62f340088005008631a47d282231cc60c1c19287ce86db094c12e8bcc84a71fcc30e864304a6256c63142538c860edc63b836d18ea26b403380b704a631bc257879c84a7190c3f9861d04a631ac1db8c7706da31d44d68067016e125c5ff82d501ba12d43268c6d10460e949a746438fe618741298c6b076e31dc1b68c75135a40ec62e80670022031c07f810118c631bc24b897118be191c632804f223a088c18a93b50076190c731839f077231a41fa8c6d1ec24e4a4b8c36d18ea)))) (q (q (ReplayFast.packedGroup 6 0xbea734c2d522391c7e0a285388ce719cc38f4e618d5644e2714c7d50a69389e954914a9c471d042cd8e231b91386e7c487149c1f166c77b4e0d8e160ffc8b34dc58d5a406a40dc58910351b2e39c8eef0d95191637a86449b630ffc38584df0a5d362e095866e9ad71bc48994d638b364cda6aec5e923dd355e1b3869910f10a4634c82909a7337146ae8161187933663858534996b3df40ac4c9983b2075c3ad4c958b6e0602644c367011e163474d82988f3f0b7c3cf4c7da5aa1bba63bc449262a13bc0a1805b00a6237a63ac68f0d120b4435e4c73992a1b1a1b0c6ad06c131c62f791a698df14d4089921a98db1ab489b92d10c5531ae97d8c6984aa0b4c1ac464386620ccc169864298cf0b2417480c51c5131966d48d4302c2306a631cdd306863772630d13f109d04b619e812c98bf0dac5564c5d89ce36f262ac85f23dd314e24b84c48edf011c1e1930101251d462f386d511ee1a2a318c3170dd24bb22f1c0650ea115c62b88c5305ae07e462a81cb039e18c41c0818706a632643a08d270e16178c377850f0bca041c0d446318ae2314c62a81cb06e62694693870d0bc60bb4377457185ae07e462a81cb0ede31747c88571030e0e0469386312495317662a87410e661a843528c5b80560074120476f80da01ac16b84bb1a4e1c2c3b74c25892e309262cc1d5040131562ca859b1931314e0fc8d6f010e072c84f85951f2131460b492fe989305a473a4c4782ce4a02622c63b25d522ce9b588b302aa3e7261bc36706ca2ab2608c6f51ad5302e623845518892ffe21c8d6297ef008c01a814297c704ec09a90e6979b03dc0564b738a7e20bc41988050f5e0fb405d80b50401263625183ed12e34ce429f495b8a6e10b4493c4a9089d05460a892ae922705a497f8f351ce92416087878091b3127c76648cd8396014c0e4489d80b201540e6489782324592431ccc110c647ba44ac6a5134d21ee1769273235521269899060903304540c8480d822a079c0c847f581ee1fce02980a88fe313bc2768eaa8fdb1a8c6d847cf80720a1416890de8f7317fc18b4751a6d212943a8479f8cd21a6435690f522291e7633690a11f8a098a3c8c3c121890f961f290be8f1f17dc01280230cae093c97d80db1ebd1dee39784908eef0bb4498823902aa00ea3a7c2ed23d51d162c6869710f11c6e71a8e0906863662326c3ff191119162c586448c970ffc324c54d0a6119160958d568c7f4c9c5be4633811612cc7ed456b8e5a0e5a21fc4d11d790fd65ad869b172d0ede17a9276876b30dc1da8cd902d62fda1dac16502be2f8a1d3d23b0d150dc60f3821886c31a5432d85e90d8e23643014329919a3042192c3670d3e461218fc3670d3e023c2c69186863b1aac7c2431b804204d45b943198d4a09f4347431788923eea189ca810b162e02166c0c32386041477c848c858f471c5c042b38e5e1cb4243848f01f6029a14fc6a9120909b624c81e51099094e16b8fe284a3045495d42458932039c22a855f02f21e7c7a588190eda10ec004809284571cbc0e7419f81e23fa20bac6bd096a1a3a0a5c443016f1a8c64b407388ee4192008c01100e6317c15982bf2256318a039c07318ba00440ba80c104a62f3405b93a718ce0ad49e68c6318de0c647d2407382ea040c6318011056a319c159822a8023052c008807318d605d406480c7018202dc083887b18de31dc0cf8c5f281231d431c8eb6829700440a58c5f04a64dc20cfc07318d6094c5e68499093631cc63b8649058d01ce0cf8c5902ea094c24b84a5094631bc1898c7700e631ca0a5c22302ea031c1298bcd04a2052c631825f18ea314c31d907318d5052e0ba80c7016e041c43d8c6f18ee125c3248c6a802300440a5822ba74e317a0a5c01104a64f5a008c19f18b205d406f8253179a017c63381e10296318c0818c5d02c2004462f830904ba09b463a40118296318c0088fa4829700441298bcd04b2052c1118c5e829705d40638253179a09641278c5e8023319c0ba80c30022091462f829f0102020c6308c6d0456052c77c8c6882970a7c0078003060e067c62c81e102ea037c1298bcd0296318c0818c5d02c241b403a414b853e01fc62d808318da0204630800f060e067c62c81e102ea094c5e68011016e0b341898c5d02c2052c7e1879103321fd432542cd859a20140ba80c704a62f3412f8c7520ee314c18d42cd84a62f340ba80c9103e097c63a907718ca18ec31a870d062a31dc37792bd0aea1144928429f860e067c62c81e102ea037c0638253179a017c4268f670f563d847ab8317053e0b346318c6904be31d46299055063731ac30e8788862f067c62c81e102ea037c1298bcd00be004405b8c6f0626041c62e8c631d02312462d93a11ef50b360ba80c3018200446328315063e088c731429f82ea094c5e681030c990916183819f18b2319c0f0817501be094c5e6805f048a097412c8c7518c609b6136884d1c1a1d747e6426d82ea067c62c80df04a62f34040800f18c2052c877863d18d2091e3b18fec848b067c62c817504a62f340b08c5d02063a920cfc17501be094c5e6805f002202dc0cf810318ba09b440282cd048a4ec40b6863318ca31c462f831b0a3a319c63581d7057e4432122c24718be0914166826d02ea067c0818c5d01be094c5e6805f18ca0c6c63381d7057e) (q (ReplayFast.packedGroup 6 0xe841e141b58d4e3842069c72f073903463a08f6e818716946b1406d86ce3eb2035c2591a9101a631e8c8080cf0d947e1402d8492198c3ab401d803a0cea015c6a50d1500a61c38732803b007419b80d0803b00b400e88d7004e1d0462d859b1b09009e2cd87411af900760168027003a00a411d8928805300740168027126e22d449d866d0e8236142c785970b32248448e891909ba14f409583c109f5007619b806b00d2007409e8925249500760138199005a00a400e8937127622d411d89290d2a3e64497802b0286247492d853d0b1624541b28cea8057154c32a4027804e034c06182e9005a1d0400e802b04821ccc2c7859700ce0cdc49b893b11e222d4490891d0d320d9c29e84dd0c89019e3a0806d00d6019c60c839d0c2e173c2e8842c804f0ed406980c305d211a401681b5066e00b445a812b123a154c01341b581a6030c17481b508d301ac033801d0056306430a8240836b0cdc0fe8693127623c437883670d4624642c681b4876b1a4c06980c305d200b43a0839d066e11a44788367126e24ec33689190df216347d640d585be264a016c54d1c3a00b4036806b003a233c468866d22b244e462688c90d560da41b58651116e19c486d402d8a9a1b642d2874101aa01b40348067005a00741da8613118a38042d58933137e1c044bb8469089e25ac39b869711521d544bd8cd90ba6414c32c9163085925ee06a8c750d4219dc90e497780da01ac35586ad22de26e2499c53d12f645647308976918b231406846138db2034406182150b9216fc75a802700ce01b4219842d0c2600740159075243d0ed636c80d1018601b403383b5042a172475a8433085a184c0138cfc876b01a403383b48db3153436c43b586062faa068c54d135e034446786d90b4a456473088c881a301a40338029003a0ed419482150286009e2cb874101a603440368067004e24cc9b086550b924cea4d7c74101a6034403480670052007401389bf11a20ed419482150286165c49993610caa16944d78e271371353e2ab8f0a92a716444a94d139a9e344a66bc16b02ca335a886cc07034a2392881c49707d943ee2ac844ea1eb15640bc4e6180da01a436c8e010b4a3982877c0b100e93ce679c8208a1bf07641004cfd8d46487a146c13f051a33f286ec1270441436e98e8d28a1b317a48eb50d78b2e447a86ac7ed0dd236f2730c06d00d6174c8b786591cc10d5e2f4865b0c0508ce37783570465434e1b1836514692a3e37586e70dda194c8f69358946f017417149bb951e0d9c51b471d87b24d222aac67507ba155438e872d0e5e26ea862c59f0a191b9637186e50aaa36d2860c88d152d26964d28124a17f11544354e318d7e1b147184bd9810e44d2245c7410bbd004e5ec8013091542f62b983b68adf15bc2599250876f0edc1ac8f1a9d2b021c74a8bff103142b69f08f7ea1371bcc37a8b869f73125422a84c31f720252839c5530b2e1432836d1e125153d8e03284a51ec535a627a898c878f13d402483c698ff06648944bff8dde0ee627784ed00750c561dc9272809b4bdc0268315009e3b0406390550182088c0339203007617dc91a443988722ffc6b48c7e809b4bdc0278ec1018e41541768f0d240601326b4c45d1ad1013697b804f1d82031c82a870d0182088c2fb804ca0bb19b45d1505ba136201a82cc49b0d86131a7f4c6751fd141462f281ed0bb5413e2f88fcb18e90ae618c84b51abd087610e82b904dd412e35285ff04f61a2a823c27d20bd35066a08b629f5b1bc47d6503f831a13bc0925035811244927a4c07f1e912f7e0f8835317bd0136033804d262d40ce2738532a063394c9618deaa00b45fc2c5858914c92a861b38aa09cf7126c8024e2d9cf61b04716502f9dba0822816c08105623d9a80bcd95202e4aca814c589078245e43c849a5934a43a46068506a03312348698486a01f403c5b5869f15b9403e34e869b1575401e25a89b69fef112405b4fed8de61a549644feb83e6064a7f4c3d91ba93f9617b803b0bfe247a7f1c6fb0cca1c527edcf4f2455336e25a844e97cb2f940b28cda97b7058c5ed4fcd84ce4c827e5c6bb192d3f1635586889f87162c0b984dd0ac93ebe7d787ae8acb15941a44fc180fe157c24f91fc9f5f3d5c1044f9d89be380a6a0c58d14fd33fe67f89491a813e4e3758642857f16940a2875285770afc15d8dd29f1f43a495f85dc9f170dac7824ea383a63a8a40dc69b1035323e2c18c8e988f074c6234f89808605427c3c0f126c933b62228cec9ef702048dd48eb8cd623aa7b9c58f22f93db624d92bc9b471a9c6d14f5f84b240d26cac49d1b293d4e22993c49ac71d046b14f0785423c1a44dc08b11353cd6070930c9e631c2c9724df9895237e2792c15f2571239e2a488e69a2f164468b47f5837e1fd2406c1b7101937563508dd49ab3137c6ac419783de065a78ec0fb26613c5e38790dc9e13139c86c4ccb821a332a646c06519193bde259926891b71a6c46d4eef8d36457260bc15f182d11a62cc84689dd3025c89e44b98d121a3c25c91229daf03dc66e4ecd81ee42f2752c0591e113a8e07193508413076c1044e9b854a3cc2744c28911853a060f88e72845f07cc08a81bd045d39de0b18fc0827b1b948814137827a04dc873425585a60952738c7070a961c72660c703198139b6354835722e2) (ReplayFast.packedGroup 6 0x29541b18a32a42b0d941b38aaaa3db153490a51d38c9a474c8ea4e578b3e47b26dac2a51cad14261ee85091b6a17cc798521f87d610aa6d8c5491b61469e336922ea31b469c2c6918ca42b139c2d5918aa26b139c90f4b4f96fa162c53e4aa995522d3c89a5185a30a4852919caef0b1a2902917c6651511320e1b28c82a43f0ffc38592e1269548765bf858b14fd48565a8858d14d9483e2a488b08a1b0f7c02c850ca40743fc694817f050203728e3c18b238e15ec3769266a38f062c2be512ba38e44aa4f1c9e30a7a2bd28f6c13f2419447e88f8b5ea25744ac5344aa9969e29aa529ca5314620d945544a5386ce0d8c529503f85fa40fa484c909142137f65ef81f11bfa0c128edc59f23b547ae1ef83cd1371476e38583ff0a92137c637920ca35f2bb42c48af4992b32542738f55235d13a6274921aa3af1bb491751cd88d226e4182517fa2fe2bd28e3c58b0b12297a2d7c20f0b5d47161828f951b7d470e1bb8d28a3831b6c3044ae9a3822ba42c68a3aa383162c2c48a388c9b1c2c3265063a0c62dea5b3ca830b1a2d9a283c58d14f913962cf813f24e2141c2728928a37746cc531858514ed46ce2c6858716b546ae578858d148946a62c6858715d5469e539858514bd46362c38b56a30f2a6c1b38a44a30b162c2c48a62a2ff162c51f517d82264a0a8bccabf0b062b1a8b9c7050285027604e848ca2e333e48e6516f80aa01640e74505923a14128b4c6990d2e2ada8b3cb610b122df28a4d1db16fd183e9928b7e826f04dc8a489ad0c1e1d3a8a4c137047e08dc8a4515d91ce04e489e5149a2ba45222f0c7d90bc116be2d785e0a2cb161c2c68b588a173cc42855163a27a45762f89234874f41dc1d35153a07a40ec0e35149935a19641f085f50c3544fe8c082aca27b24a42f9874ea26b162453041af86ce06ba4dfc3cd137d44ce01c8025048144ae2c68b4ca24b1524891c3fd22e5447e2c48b7aa227152426f8cef241a100c88c4c9589ce325284ec03905094206332863ea06b0bb419b92f5065d2126270859110910dfe4a1842e86fb0df41bf80dc9e530cbc199837d1e51322e2d28c8a9e63050488940978b2642742bb8097077133a667485069d071ba42929278826f19ac09b4e1d92423a0c06e4d59822a06525c2c2f506e6454c8c4424d866e4b8a09bc711139e19b4387905d135a19642a683ff222e286c5cb86f9026e40d48a28e1d170904de336905d0a9a0ffc88b8b970cb226b42cd8f31170a33bc6ac8137079a09344df4f31943614f46d68883105242dc1df842b0862135c8354e1d8b2e33bc6ac9353079a055401d8e1d210104de32c8f31135a137c6b68d59026e35f288bc5ab2319322634f8c88a22704e401d50e78b1e17942ef85af124143362c5858314e542061269278a0eb167c906506d877221ea831c58b14f540d63368a849b9f13a46e74fe7822a050a7f2c3690ea13f7e2fb926e9f9b406c22190809f8733e47564f9d97a633f26c5c53d1b1523c62d088f09f37056c88b491585de08e46e881831229069e6b685471f3a049c0d34f6f847200ea7adc5471f393d661b3919c834f06bc0d381b29e171c2c2d590329df316642f24ebb86c6467275ac0a50b42072a641c1730b0e320a756c7411f353aae97d8ea58d564ba2318c7e51f2e0d1c0b782670c613a567e683469cff17dc7374e23842a427c7118d628187030c62648cf8b42233a723c6b90d76037271cce7f222932ee1df8f9e996f137c6e74bd58abe405a3a5ccbb0e9611542298cb68e9738dc22e8cb8836306c43a5845308ba2f5265dccbb1c8e116471c4e9382c207544d0c0431341080e65e803f01c2080a743cf9503213a0e10b85e4803b007481a4bd9803a2f62740c01d1d292ffe00e8bfe877300741dc4e73803a41b2736c01d1fc9398e00e8ea48973007425c4137803a04da730c01d1d01388e00e8e229c43007473647f1803a1fc2319c01d0c651dde00e8776912f007444b4e1d803a439a6e7c01d241d2f8e00e8be291670074459487b803a21ea6d5c01d1eb5368600e8e629b1b007477c40bd803a02f2129c01d04a509e600e82789afb00749244d6f803a4d1a2fac01d0be932b600e8cac9a9300749424d35803a3aea67ec01d238933e600e8daa99d7007494c4ce1803a49d2647c01d19c1316e00e926298170074923474f803a1d3a5e9c01d1b4126fe00e92329373007471044cd803a133217bc01d05ed26be00e916885f7007417d497b803a47021f0c01d07c123d600e88f4901300744044977803a3f7a4b5c01d1ce524ee00e8fe6926f007467c420d803a0832499c01d1add24be00e8d8c925300747554925803a3ab206ec01d01b9248600e8e928077007401d491d803a3a0a48cc01d1d0d24562ad8d5e80f301e42bd48f1803a02947158d9b0fde3d640e648d78932130a46ac6a9134d234640d90cc8fc314f43f048cf814a1fbc0e68437236523262fb9294918b16844da48b782e6323c6e78348916b047479947e1903623523abc27d23520c6236cc28306b1195625d90628c8b1a8c22483170d1a17dc69346139b7a449c374859308920c5c69a857a8ba71bbc2adc01d0ab50c76133831c87a30f443f044fb86aa064a234c01d027648fa1dac01d0d4a411c13e83190d1a1bac5e780bc8363302c5e9401d803a0cf40d8801c8677))) (q (ReplayFast.packedGroup 6 0xd8c5114af195361a7c57853a5968e19a45a053a1a74229e42c28a64a74316342c38b5ca73f35ec6fd931512c94e7649085e4a7372bdc51d8fed15f14e5e3748688a72b26bc2445393847208d495353439f7a4d0a9a4cfbd26923b02968cf9525a1386e16f8e1aa72319646ea516da2da2aec34b8ae2a71f1344493538b97020f045b25371a6a24dc29c4c27d146d3b6676c8a209b8724842164d478cf2351a65fcdc316e1182644c887d105a215430486db0bd213f45c443bd877a00ea5f4ccbf17d14e1e1df8cd2a7071a2c34685fd089d45b634f869916e114ce01d8897022614ca69bc4470796479a679c43507fa1362607c63f121245b43074be197c233cc607815d1a6d4e065d1869b16c54dfe0298142877b0ee41de46838ab61a0c01d45058272050401d8f5d0a0921264248f30a5a74b349698e12a6fb1b54769537b897631d29bcc6950d3a2b7a9b2d3650b16161c55e5377956a460c43053758d3a2a6a9b9d3730d2a1a745555373954e1a6459f4b078df61bf4583537197461a64568536fa28a27aa9b2ca290b0628aa9b1c58916454d865c8858316fd473e2fb91ce9aef1bcc6bb535995521ab48c250d58b4a1aac86a515f8782457c3c8464987f219229a9c05b00a63af214ac58d011e0a528ebc6e707fe475a68fc70b0a920ffc8eb8fde8873347c0d8815d08714c561e68f308317062c98a91c699c74c24571869515b92526671894917d94d4634e869515a94d2626b85e48cf317fc33c4505828214127e5c5f71f963efc34746798ab619e40448d129db31ab450f4c11830e1654276844d0af925e69a49351176113ce43e8c1112f2215427947cf8bfa1a0e3e793168cf3156c3418679019a3b621dec44d07790fde1d983f718e94d4634a869b16e14a6e94d8b790b0e29ba9a7ca21143e4b3450e4ebd89a21a8c75e465b8cb628829a4c6970d2a2daa9a3c91d1ae54cee06380a6a6630bbc4dc87cf26613b4e3798ed2a6731574820835aa66f18ec3454849889a2122998c6eb262e26e2993cae306ce2a32992c28502e94c762a692609db317f46898ed90d794c5e2238fbaa62b19fc1af4ac194d60d9c5604dc387822e2a56dc17f26252ae639783930395058661d8dc302c2356a55acab90d321a5c34a8ab495732ae456d869f16d12ae634d869d15714c4e1bb90fea61b1a4c0ba53098d321a745d84fa78dce1bb47d3530786ce0d8c4e353058a66104429c53018a260cca97bc6a302e9473611a82392399434e3908dce986f434c61b8a56a5d708d46e74cab860232aa695c44d1371315e010874289d334ac2748c56a5cb17e4694524586ce023c9224cb7828232da610cc2d04b6308267fc0d701b23532671ccff02ce05846714dcf8bee373a886d10d0ad1194e28886529b9f451c6e7803aa17726dc63a4d21821a42ea68fcd231a42347a4a4c94918054b8652a8d6a9eb30d9c6b54c238b1a3d62184cc030612308a094d07d0251419e7919067072d4b66164838ea54f26e49534e459bce05946a14623a5b218843118e44a5b3378430f8deca5a343b4689417582ea1a2a949c10325250b4616882849a8f05d4689c68b0d1a022c2ad4d099a1209646894d099a1205746a352c5867a3b1a7d2cfa51e4e0e5a95fc037004a050a95eca4b10f14aee06380d704314ac61b289d29cfb010401f80109cf303a41034e2f895a177a463c33720fa231a716ce2d1cfa38bc3618e78a54f3cc4182529d8d52431a94dc58b0b0629e294cc1591e764a6a94ac3052517016475f48b786ca22da944ce451bda188c7294c67873a319c1cc5191a3221c52538c5850b1a29c2942ca290b1a2aba866d0cd0b1a161451550cd944e161c5584b75a19a2dd42c38a6894bb161c2c28a5c99db0bd467682f6a35346a451c858514794a0e51f858715f94a061b59136919f088485b8127119d474e33891d2a4ff16449b0527996f6160c5c649839af6260a93bcb8d0b0e29ea93ac5891565429e0768074946f0d7c5e78818851b0a3451b43d58b2e4d82146c28d214e0f54605527387960f6c11a91cca4e33c9c97d8d28a4d3366c647829e946f04fc51b828ca4c71b9c8eb52618dce475c1fc89b8a48f03c47cd4fef81c23fba178c6ed05e116be2c785ae922b41f448a505981e64162744c0e11d11490e0789246a3ab03c49214c2581d230928dec67123a91936338864c9c1f1d0470744e5a14e139227dc1f109f50d5e34a83568dcb19d43724ced8b2633b284dc6f1213535265e98d489de70d548de48638e06218a680c4951de50b3604d82cc98ef164c63b43258b1a0c9216bc2d71a01495603092549cf70adc73d4fef808e3fba928c1df25b13c263748f08920b05ac482524981de4e720cfc1d9033d09160ef82449adf46fc6b75247892e130a921c1d904091e060b5878099fb46fc9624279a37e09e2550d1bf19f9292e52583651541292e52583631451288e1b28a2288031c2c3758401137149067ae923f80b60fa291dc70b07fe137c2a4921a9ae748ec66944e982ba35ca200c4010cad0f9601b840109d10bc61788f3107ca26e2908d21115e948ee1ef83cd1e62247487e523587fe1c2c26f8c6f1161407e218901f085538c681d93429c5b38c471648cf877e233a917ca6306ce2ae290aca6d06ce2b0a52aca5514a20d9c5534a5586c60d945174a33a42a) (q (ReplayFast.packedGroup 6 0x216c22490891a6648748bf8d5d169e17dc05b831708b61aac82191390d8e471c14185a5012d246e3a880d51f46220c8ce8d6b0d2a246c3518ad5133e191413e8d3b1cba0da47e68bd2923735ac34a8b088c8b246c59c461384fa34ec32286129237116c44685f7174d237627385069093406418b85070fda0a0c1dc8ee91c8d025e25e80971c8d1d4643f80d48a0f1fb46de86ab2461116e7d188830fca3a3c1a386ab04ce39ba06ac66b01a9062e231835f089a063401d40d58de6180406a818b0a0e3e8c441845b0e4e1be475088811d16115c3948f9912b61a943a892c91635141e300845b046a062c06a884926fa29748c189830df23e8c6a08ea111023e7c74583bf08ae141c5aa48498d2a18040c580d516c5116e33586011f2a116c91d860108b617dc06a818b156a460c9be922f0df23e8c7508f9f1106221436d8851109249c446e8aaf06ce296246ec6f9245e23741b389d491bb43c475292a2909321248c186f3257a4edc54f484986c60d94513445b8316035455a8f9916c1062e335818b01aa116c34d8fa3110621444408e8b0df2430c7cc845710924b1c68f91409093347c53e45079092254a22dc69b01aa3e8c44188510c160f044408e8b0df2430c0c5845714ce4b1c59144578d4a0bbc6a2827d1fc9062e34d80d51f321be47d190c31106214430583c10316347c1df85071ad6294c22b93a7268a0c0c90744578b2233ba0c5cfa30bce221444186f123064af49bb9271158228ec90a845706ce2afa06ac66b01aa1bc40c582350472116c4cb8553268e4e7c83e891b12be23746418940932f035422d8f9903161be47508fa30bce220c37c87410de21a943998dcb0b02118c4ad875125922c649b78b168ea33e8c4408e8b0bce28e4524836b1d1e3aac3a8495b94c24b2458e445b8316035434986951b96298c37c8b5b21562d448a289fe8317062c2cb85530a1a09041149133025226e487680d5156a3e643a08fa31106214430583bf20e637ec1819349146e256c633820f042e1a443558e47132e2db20c5c0d5156a3e6437c8ea10bce1b6c22d922f1446062c1b38aaf13ab362c4ea418b956a3e8c44188510c161be40c590f094472adc1b38a6088b72ad437c8ea10bce3e649be918524c62aa40c5d3a905be4f5a06ac66b0d362a4c37e87151106214430583bf2186179c3a080d526fa062c2cb90ab0aa641cc899850d1bf64d244ad830321da1a449d386ab132e28ca0c5c69b15261bf438a888310a2182c06a937d0782430c36d85e71f32062c3528dcb08b6118e177827d1ba2288c5e780370321116e11c823508b64d74572445b94d60d94593418b9f2a292c560927114960bbc8e2921502521bf438a845706ce062c55e93a71b8e0a042d2854d07fe387c29881ef1d0d062e177858f1b96062c0ac8f0a88af1bf45148ea5275103561df86fd0e821604231845708b61ccc35280af226603542a990730a1a4d246fd830312b632e206ad18501aa498a572d31d1b9d2a4e34d8ae926fa2a4c8558ae49977496c9a282ef146d2b9611c86a50d361be47d190c3110622044288e8b0c160f04572827d1fca436a549d1870df23e7c1df83c11476154c6fd907306064f9a51dca9306ce28ea574d1ab15d246a42a98dfb0df232ea9f3c9bb268a4e9a9f2ce4725d14f8e21b82670d1d4f861e084fca73704dc6b54d7d8bee35f26aec6ad1ab92b96394939b15c94f7e51f836515cd4e0634a9380a62f1a6c34a8b62a50b12f42d290d6a4c74a142c4858b144d487e25e921ea1b708ec86d47038bd21c0a6aec65f1ab945c617692629f871a847e145af8e8216ba372c5fd262d0f4627183d08aab1b942aa4e818dda3a022f0c7410bc144960609170a09f032489240978182025a6c5c58b1b153f060ef8fc09faf03c47eb4d0187463402166c5a105993f0e06d904e9f1f04547c74e21810e388269fc7310552072c0e781151a7d38ce16f8c8894470c6415c844e8e3f0dac7198a230b4a1c7a061d09f0a9a4eec0618d63099e0da42d98fc2a7bb153490d53db8d4a09f46af8bcf1c8e05d29bed37d1f5948e62c483c1247223429eccd630b664f329ebcfc927ab1aac9e9c24325d133661ff854d19b13c2e2a68f0aa7a30f0430553bd877e33ba7dcc2551a512a9e54c888d154d38be5e993bc8c8705543214d1781ce3ee22d6c5ad0896345a2f2ce2f0bc94f3e34f8b5aa79b427c49093ba9f271ba47c94af19c7e462483b915106592a465488af0a797099c7c253c9958642dc5664a918d321a5c54852598976373203cc4490fda164c18c8c750976036403c501988921fb463a938d095e406270fc35b24b24c4c1b489211c3e31329decd491d5909fe13f8f9ca777153470753b98d5a4ea29dbc367198e0f0452445798b1e15e2328c5370ca14ed67c28dcd050a036c4db47138e262a7c34b8aaaa3d303148f453b3935e12429d8c6a521a54ebe4d7843289ef162c27b4c438cd22a323dad03d206e0ab210ec7b504390c261848c42a75b110c06e53ab8d320b7c14953a98d32386a9d3c2ef06be2f3c743431b8b2a061418d4db580aa36d2576caed16092d0e5be88d116c12bb657a88d115d92c7e59f8e1516851c4e34f8699163d13962a484e48e071c0c124865f0e264452583cb071f59425e8a289e493e314f44f84a238dfa0bac84b49bb9376) (ReplayFast.packedGroup 6 0x16411b85f30e9d2b9627385250a26065c5729241203d2b9677a8ec1275d0ef61fb83bc95671b8c7c94aaf85ee39ca2f9c6e90be6190e38782f70c8600ea17cc70f05f12aa637f8c6c95430f746694a9f8be205d254dc6ab152717c43f64a638d32198c3568a6294e31a64531cdb323c512e625884b8874f088c1d343338bee1f2499b41578e1e0bb43a090670a9a055c199832f1c464a541bc85972656387231ac63523992976578870d170929663dc8ab489e71bcc2794a4f957e162c5164a498bce39ba0abc37b02ae0cb251fc5f71c8e03749f7865685f30be49464a3b8886354a51cc3db0142237a1abcc6106ad05560aa8e6c93ff3dd41ab49c5a4ea2afa4cfca71133d26fe98392b11389267e52e8b54932f237c78383168c83391c737463b9a261a3c25a82528c6b0f2c217433ba6660cea246c3cb0dca111c150827727290cc60448085055903462cd80d11b9208542468d3f1a490c8638682ed1ff64a5408c918f066218ec320863506411dde38782ed046a3c3495f92950eee3c8c1994961826a49a24adc6ed1ce5254e1b9911a928f26fc69a49158d46111c1e58d5291a3156c3f6481b8b42028489d475b8d463b2c3448fbb0136007238fcc110f9d1956374855b030a4bb2322d37b0d1118a6223803a8c07060c689445b93aa1ba432a442f8d46168494887ef088e4732061c66b012e116c061842e891b08542cd87411b96120415381a918f510be04b8e57085e116c11c8235091a14ec98b8f990c7e475c9d8448d8e22116c11c8235012e1c644408e8b091a24541778d3b0d564ec41b48c00891b10bc3009381085e3e6437c845b0e32220c4148239046a025c3008603247225845a18947091a2bb2301c42f1f321be422d8239046a25cc5a18af5164612361ff870b1b9e1bb438f445b885e025c300845b091a04a4899859b042a45bc56d85a706ea4f32246c59b042a45bc3a08c67060649f40558db513fd116e3008097085e2ad47cc845b1cae14ec30080970e223e5496d863f1f460ffc38588832436139c5a58ebb12962b6c93881591e1214c222dc0971cae10bc38c8883103610bc3008ab51f323a7c2f386d50e3222243e188d11c360b7c4ad8b42885f025c2d0842f014a3edc22d8087157235d222dc48d0b423edc22d84352399123622383cb0bfa479a22dc13502760c0c2ad8d37239910d61c88e2a885f025c90b8d330e223e8c444875510b61804217853b26a2183c96d84350cee18fc60785e9236a18a41df921e886b025c29d8fa3110617dc8eb83ff0e16451c37784e708b6252c56d8159132e14c2217c6a31f462204745888310a204a404b85a10eb61a742178adb0c8a10d44cf80c70136134c774848d2766499422383bf191e169c51d8602886b025c34e8fa311061f4442885a1222a331c1df8435174d19162f38e9e885f1d6c34e8fa311061f4442880970b4210bc2fb8cc7077e10d459c83630c8a2c2221ac6a3220a0b7c95184bd147110be3ad87111f46220c42886010cee10bc88a8ba6885f1a743518fa311121f0c44188510252025c2d0910505be331c25e8265077e3a7c248806f0bce028421a842f266214423adc6a31f46220474588831052214409480970b421d6c56d89530bee267c32a80c70136134c774848d2766499422383bf191e169c9e4910914770a0c7f2495395a64d447cc475b9f4622043ed888910b6220c3ad8aa5152e17dc37c89528eb721443008a3b26e61d6c44693789477180451d8adf1536223458f4a3b952e35745694a3989221aac04691e50d1528a62698f12944f00a42d34a238d46110c2578d5293ff3cac8dc43f787f60fda4f8d0111d6d267e723899e890f109c24349d58892467a4cfc6a31cde1a2414093ac932f1a8c2dc8f91267d19562d084490fda449c0c391c70ca9116e1b18ebb08b648424a3c71911062204745860127022c6c40d8e9f04fa251c3528fe4930702645e9494b93e22c8a4a3cfa31106214437c86a504fa4a9404c835d1f4205fc7238b4290372d8c40d8b7e91a32afc4688ab28b4f169c670491b8aba056417e835a91f70da496648e38d3a3b4a424c5930b5645323adc69526e91c8679090d50eb50bc61788fde8b4f0a0c55040978cd6025a06ac139196d028e3fc8ff0812f025c3938fa3110621444c1809711c60d9406a872710fe212405186a31f46222442d845111f61c843a88b2b16724f7c4a5894712363e8c4448755203644e436391b706de07942d380f31d7123ee43f88fb0ea22ce49ef8d5d166d1d46177875092371aac99e932091c7035404b872710fe21247d188810fb6222442d86f9147e29fc4718d5d14fa17dc48d8a4f12a73a3c1b582eb0d564f4c18640a39f46220c42885932112028c4c183170a0e09ec1dc40a381460f6c46f484981aa21fc04b884912a60d9c43f86f9158e34cc4ec9145157d260e2f3860492a73e8c44487c3110621445168a7f12a60b7c95185f712b74f5413048498252035443f809712b60d9c1b280d50b2611247d1888910b62a5c5528ad51aba471c56985f71091256e43f84491f46220c4288a2d14fe254c95186ab016d254e516911514f9246e13e86e50d461d446af82fb0d56028c8bd91b69093164c35188488ea309f46a282b91cba2f4a04bc0d50ea2246c04b8d332331025e2c0872501aa1a8c7d188890eaa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xefc2174317847a0f2c18987b9014a1aa42c08449030a237c14f90890fda12bc45b831718ea09ec02e906c87970c4c3dc823d0b0222542249089014a237c0c288b7062e09ec02e83cb07a522de37586e30bfe36823f6c0a511be06143f6904b0dd61b8c6d048958f7208ec31882c7018649e23dcc631062608f48bc8ad708b62a943dc8a9701862b4454986ab05651ee619b823d22f20c4c22d858121123c3497981350d071a0c11287b88ce70cf433946318626231411e4313938a160444a926b06262d2c11e85810e4a422411d92f32596447c11a81351f3241b48b3431381860c4a1f3cfa324d50f4e1dc923700750c8609b8c4c830b061427792ec862708ec88f4279a6c62c6a11ec23d04f2418c04b83130b0226d48c142b38e021ca41b587390c62229213cd1830d4e160413c89a7062509e68c191991536160411e917f116e0dac821921d064246648448dbb0b4a45dc13c8025125109e613c85812332460c11e917f116e0dac82186a7243a0c846dd85a522ee1ccc844823b125211141594279a332460c11e917f116e0dac821921d06d21c041e983e704f2317c52748b7a43a08f48bf8701230646641908f0521aa1ce2190c23d22fe229c4428c34847b08f419088d520c50c868c1823d169e48743928321062604dc37d871511121d548da84bd2332248c1df8ef0847b0c841898137243a460c8cc8725047a418c37c8f9f1d420efc2f38996847b0c841898137243a460c8cc85810d4e4d5c2f788b705be293c11e8ced122d23568c191990be201e245bd18323321c948db86ab0892325a190c561067222dc90e906311aa0c848ee48d5a306160447588d5149d23ae3cf8b4e916f16048c186a7134d219617b8f7c8eaf351413e92a50eae1b941ae84b51d6e388212ac6a504fa4a943ab84b5271a3adc89f41578d4a351413e86eb02e9004600886a510ca2d1417780111a8a055c12a88b7137a2ebc4328b4511d619dc50f8a8b070a0e0c50f815704aa21945a282ef00220c0c6e8827d21c21ed458f4a8b85de496c9a1933918320e240b049bd8e822ea245bc23b00212196008823b10ca004435292211751219645b8b9d00221a945d786f302ae2c4c1758a8b06ca05cc4de8b8909ba1c041b58f970fce1fa43f58865107e22ac2f38213086e23dc34449bd802242ac5d448b780221a946e58ba8802300445d446098de638ca008ca1f17662ebc1ea8b8915c21824545874116562dbc047869f0b161bd41b3812b002205bc7d5401197662ebc1ea8b890c122a2c0958ae10e8222dc5958b6f011e1a7c177858b0a9a0d9c4de90ff26260d7c1ba89211a3a177410b8bcd11ea004449283fd223134761b483d517121bd40ab8b130e0247ea45bcbb3175e0f545c4815716261c043048a8b15c22d14175836b143e04ac6e38b9d116e05cc6b38d1d02c642426e3c7410d424d7a6b3c1731e22359c68e4bb39766182657089bd175218241b18b451ac715349dd8d63095a371a6ecd1f1097a4eea304cba915c2485c7808b6f17121a7c37a85891bb2049c0138baf21f218226ecc1571752485c50f82150b3649f40e48e490aba15345b14157937a0cdc0ab8ba886e71c3c71f82f506e60cdc83b832e97672a2c570887f16de1bcc7198bb29b8f2b6c26b8e2e82ab137c0aa936a97db00fc0228bec9b6715cc96f4daf8746116446c91ff0125049637486eb024935d637d90d922e932860408ca0898b1afc2624d418e920fcc71e86251bbd34fe10880dc9a7b38fc17a926d066e458c9a24a5d86e60cdc52e4d379ffa450a69acf851b9a14dc98c4d1f8b3608547568e59039533ee39492f099ab07e44b54cc18d32478a574c6ab15d132de1b58cc098db1a748fb4c5f8cda4ea22edcd311d5e176a62dce7d00e9278e4f18b0a9853317c54e425f98b6056212ec6ef1da204846c6425b9be6096c12f825d1bb1096e614825b1839319e0328083093a3d9a630cf5d1cc51dee396877a98830c0c1154b4d8a6a14c42738ee094bf3ccc87f49fd93fa2d5c5b58b4d228a297a0c4c189262530ce61c855f180930865ce824916051d6e3ad845a93ff27fc8a540798b261a8c03c9018982f2c2c4458b02982b08fc11b90d293ab374437583188eb71654351844913aa449c8e386e90b7a1d6a0bdc17b1f863efa607c54d1ac5300e1b38a7098030f642f891550d4e31d40bd8dcd0192132c511848900aa42625fcc6f523252fd69908bf38bee4cf239dc5f70c8118b632f85e90c5918fe1ff870b18dd007e29d8bf109ce18fc4f1870f026e1be47d188811d164bcc19b92cb05da3b4400f88b30b4a1cec1b4832f072a090c16c8fc88c7f14ec5f883070186242411b91d30c7e199418380c3121218fc388823b25b6183c37e93b897e316ac2c7848a97d7148c2958ed08557390415585bc97cb4d147ea4bdd81ca40b25edc49508a6228a5e8cf4f100a128c5e890a4970b010c03a932d01d236ba5b1cbeb19aa2d8c60b816917e12d8e66a8bdb17b92d8697d8fb896ab31045f2816b02be2fe2274c56909d22d540af816b17ea096c5f94b559a123082274c4e902be05ac6014b43818a189a595c6a71d2d2c7e5f089490ad2301c12f825b02b62fca58eccfb182a057469e4b1980be01946194b17895e1af254fc6a1153d2bc644380d295db37842518de895d304dc80d45f39e1a) (ReplayFast.packedGroup 6 0x13ee07b8da900ca04046f284991046207c7b089bd2216067a264cde911a213ec6f184c9193e26f607c89bc899337a446884fb1bc6132460d80ff137b26f46eb44c989f6378c4de8dd7020613224dec2b70562235646a8dec899313ec6f180b90202379424c80df137a1d743b28841104e13224e2c19d1b0126f66d4803f00de271227dc1011bca12644de882310421d84409876909f6375c07c810301fe327c6d48c1b007e271679a9367138913ee0808de5056a0ac46ee8dd3143e327c27d8ddf080e3d7c527c409183513ee8728cc90ab2157c0cc84fb1b01287e16c80f5183204046f284071ea6377a4dec1011bca037c261845508a6327c6ef80f9137a375a468c1011bca37a424c84a1193e03d407c80f71bae22dc60d8da90202379406f88d102da271663289978a3a379a468c05f1046207c3b0819f000601d245bc1011bca41644338ded1bd618e49c644a1820237946f4849901be01f445b8d4300c2078c25048b780fa04046f28de90932037c06480c7018222dc6d480fd278e306c6eb805f117a378c1d989971e9209b46c088d11bb926f643389b5880e37aa468c11b183600fc6eb81011bca037c0608f5f136a3cd43af876911a213324dac11b0aba1c3c28e85251bce398c4d4c16b1a05265e0808de501be207c2618f5f11a311742038dde917b306c01f805f1bae01f40808de50932037c06384551a2e130c1438289103e374c7a4826d1f7e36041aa8ddc916f37a40ec807d0202379424c80df116e128642691fd103e1564261845108aa128245bc1fd0202030402f8c1b082a104c20480771bce177445e8169240e0fe429685251a063b4432192f88f6f340c2b8c9a71bc5128629b8de287cf06943db922a86271cd46ee410181be03ec0808c9f183600fc250831300e90f2e8768dd286271d7c3b483e71bda040460d80fb193e00fc0828da9020e375c06f831303b2075c0e981d51bd237746c08d430ae2046c95684cd1bc611641e58dde8e7f14a46f043138ec61ec425081051b5203ec64f80df0e7e0c4c3af87690eba20141f38ded0202306c07d8c9f020a36a40838dd701be031446888b71bc2265c20c8ddf256e37a44d38e8911a9269e0cc819d1b02045485849978ebe1da43b08c1b00be10c475786851ba640b47448aed033a15cc6c049239f9e23ae14488d58d0a374a45bc101020e22da468c101020e378c8138de1116f103460c4313820a36a4189840b1bc21d747a784a107ce37b40808c1b00be03ec64f81071bae22dc24e8aed1bc6170428c8d43041223166d38d80916f1d74402876117ba374c44ad2b30e3f1a146f144a18202306c0828da9020e375c0b68de708463d7a1f3c101183603ec64f803f020a037c38f8de707ce37a425080750f73146463244a18f72378425283e71bd2041c6eb82b70202306c02f80fb193e01f40828da901be1d74250884d03a636023dcc71f1bce0f9c28a8de887cf1c7c6f383e7020e375c35581011836017c07d8c9f020a36a425381d913523d843b087288e7f340c0d281fe8e53306c79a8c650a3a35046f0471f820e375c15b81011836017c07d8c9f007e01f40828da901be4d9c3ae871f1bd2129c0ec884c8e3f037c08080fb193e04146d48c1b007e4d9c3b187b102da12846c0819d0c63074c0ff44a18ebe1da43ae83e71bbe041c6eb82b70202306c02f80fb193e00fc03e81051b52037c2509249109a37740ea8d430236133422c8de30ae64ab40cb81991d120d546e944cd812a024c14481991ffe374a250c0c5018e030425284a11bc2378c4ab8573099a3b821f3c1071bae0adc0808c1b00be03ec64f803f00fa04146d480df0806378425284171bce4d9c3ae9249109a37740ec81d303aa37a46c08d430797046c0608fdd0e1e0c8c5f58da0862707640ea82c79bd20ace28c8d4284f336a460d8c6502ce3cec681426b8de61a54449423d8f5603ac1034185830a45241e583130e5208f406191af223e1bf462f8c350d56220c3e893cb052108f60c2914906260b7c1e5866d0e2208f40cc87250e520c1c69e83e704f2220c44487d10f861d5414882650532098466086cd057a09ac076803f19f6024c3b58f830d5a092a0c2c185056616041639089047a0cdc1768f0d17c6245a22dc44902f50ace1638185047a0c4c143845b05661cb42248fca85670f2c0618185047a0b1c78f8b0505661aac7fb42b3847a0b1c22d82b316690616318823d058e0c4c1e5858125464224355818514722342318c631047a0b1c189828708b60f2c2c08ba301864bcc8448f950d0518c611e82c708b618c459c8581047a0b1c3188a9b26ae0f2c5d38665111a2c2489c85a51eaa44f2318c2c715360f2c951831287970524318833716161604163908924d60f2c11e86a30892061451c855b1f8a0aca318c581058e0524844926b17560f2c19f8313050e08f4318801122aa3e5451c86828c631604844926b06260a1c11e879f174a1c7c60543d385be38e21e5c2c7029208f4935845b16750b1e5a586a30b020f2c4d382c70cda4d821e5cb4b062608f43928729079649e41e982c71f461be444187d126c2386c18ec31d05210f4e39f8f1e879716041e589a7058d0f2e3008313050e030c9798fa311121d549689361062f1aac6364313847a0c4c31887b904760f2c18b82c724f20cdc37c93611f3e)) (q (ReplayFast.packedGroup 6 0x379406f82db0992379c0518c1b017e327c07b8da902da118413881a326ce25bc6ee44618936125c24a8ded1bc2378c29085271259068e05f8c9f0346377c02b84c91bce028c60d80f71b5205b40808de501f2375c16d80df04e24d9c65987650d861b144138ded1bd6130c693845120a63392138c1a31bbe02fc64f80f71b52028c60d82db0202379406080411a0611846f08c2504e2350a230c1a31bbe02fc64f80f901460d162038c18847b05b402f81d7249208f20d1c4c91bce028c60d80bf193e03dc6d4816d020203e46eb88eb170a1d8c3b287b1104e22dc05d8e78817f028c60d84c905b604046f283451bbe02fc72290d10e7d02fe1a28ddf0346030406482db018e13ec6d489771bae028c60d81011bca3cd47e7875d0eca0a243fc88271ba602fc6f686851ea6378a1a2c1a30182032416d80c709f636a44bb8dd70146306c1a28fcf050e0a246e9805d21da185c7af445f892a378a1a2c0c105b6028c60d84c91bce39140b58d0304e3044c295825f8a4631820d1c0c101920b6c06384fb1b5225dc6eb80a3183601f402f85a50202379406f8bbf08a2115422f846108ba378c6ef83ad1a6236cc6c082711bda126c15b86c304be3cd43ae8811109a1adc0ee86ff1ef20a3c0d1888e84bf028c60d84c91bce0304722816b1a06016c12f81130ab509c622882db0202379422a8de308ba377c1d68db31b0234c42b784730182032406384fb1b5225dc6eb80a31836132434286810cf6374c15882890ae209c43e587611ebe3cd4722834504bf0314060805b0226097a2b8c3432556377227dc0a3183600fc2648de705b604046f2936702da1d7c3b187650ed21ec44138ea31b0213ec6ef857108a2115454d45718202379406f80c52126024c2618d03092a15c227dc0a3183613246f3803f26ce1d94413875f0ed204046f282db018a11746648bdb21261eda102c9a71a05028e16d81011bca037c06280f501fa327c6d484fb1bbe11741028199034a06746818d81134e20646f18559092a028c872420581ea327c0808de509f6377c22e82051bc213246f380fd1b520b6c06f8cc90eda1dc43d88827098602ec97f8163152f14a46a144fb840a10246f0420581ea327c07e8da905b604046f280df018213ec6ef8051152e114422a8de3075a15bc6988db30ab236040ce81d3040a05e408581110ba614ac6a142058f2a1eac1024a978202379424b80fd1b520b6c921882310423d844098769152600241f64a9381ea327c07e8da92126340c06f80c501262a5c0cc819d0ab21c7e40c8d8089f703f46d480f5193e04046f2845d2786490a264c1011bca037c38f8de11526327c26480ff1bae13ec6ef845d085237ac3628b1a89f7107c264ca93193e1c7c6f082db0192031c0608c1b161236a44bb8dd709f63d7c2648da9020237945958b130ed52cae06080c9018e25dc6eb81011bca037c43582df16374f0c6294b139ec24ad227dc0c101920b6c063871f1bc22a4c5848da912ee375c60d8c9f020213ec6f24b09983604044de8de495c3360454dcf3d1bc52a5e06f80c52126024c6ca87b695270b6c38f80f501ee1ee44758ddf01f2287e20e8c18937b14644b1cc251a8523ae07a8c1b1bc2037c02180750eba04046f288d5900a4ad244ac0f918311c7e28a82da898b126c26244fb88ba377c20e8f5e899310746ef42db820237946f484c91bc213ec64f871f1b5203f40818c1b1bae00fc1958de3117a0b6c68b432b81fa306c0818dd7065604046f2849901be225426188210ed223ac43548958206375c03e80650202379424c80df01920314060845108ba1a143408ddf1ba60eb44db82b1112a3dc47f08fd912c6077c6a1805d1b02046c12f489585120ac4032826f043600646c690c917ba077c0f18d810236350a38fc07d00ca04046f2849901be076438f8fd7033e3d9c40f88d50986306c22e80ff1bbe375c3628845884237aa38fc32b0202379424c8845183603fc6eb82b11ba61c7c4118f6111291c7e0808de501be130c22a871e908b07640808de50932037c06488d510462114261845108aa11746f18ddf27e226da46ac03f00de07f40808de5018a03047b087611e6a4d9c632816704f2379c68181130e1e144c881839f1cc523466f184cd874a11549fb432b9bda0cac6eb80ff020636a403281011bca1334358889f10461ad4394cf612709133660d803f1b5207646f6807d0202379424c80df1fae067c7b386bf0eba3d846f593671bce1074394432b80fa01940808de50932037c06480c505b20adc36190591fae208440f8da90ed221341368f4901fa078c6ee8d81183622f46a1803f1bc6046c266845108ba05646ef832b25aa3b446c644fb899237840328de90202379407c80f71bae36a427d8de3010623446f682b70d863f5a468cde301ea306c0808de51bd223544688dde91ab2f6c41088131ea523466f180f71b52076407c8dd701ea306c0808de511aa374c15888d11dc9235602b80f901ea0a848768617183113ee07b8da903b203e46eb80650202379424c80df09f61d943b08827205a416446a44fb81ee36a40ec80f91bae01940808de50932037c27d886720b237ac6f686851ba640b450f8f611379287e07b8da901ea306c00483a126ce377c20e8de6937b04046f280f91bae41646f680f518360fbc468c61d2719) (q (ReplayFast.packedGroup 6 0x17c13c870f0a2648f407b8c9f010a014c2fa80851bc23b447839087054a36846e98dd71bbe4efc81640f7822648f4289870f1b0237a407481fd007e067407b808d1b0204ec9718101039600cc04589ad0b42378c6f58daf0c1a0fa46ef41019da2398c6d083bb1bbe36bc6f140f78a924a5205cc06f03fa05b46f387b915da004c6f481d902ce340c632811301d2017c001808703de157465a80f7193e01f405c819922a2063c7ff855906fa374c8fe85a9057a211c6f68825029a12d46f28de308aa130a07bc087127e06ec128837d08821fca05cc5130aba044c01f870f010e37847688059227a36848438ddf050e416c3a440a380fa0a1434282871bda02441618f6a812b377401f807d00be000c3a488071ec21da47b38091056a0a1c1748dd68027059c1134003818a028c0098095193e03d405c8095193e03d460d80f91bae000c6f480131b5204046f280df01fa374c15080f681fb076424c90a91ef503de04a8c9f01ea306c02f80f91bae000c6f480131b5207640808de50932028c37586e70dda037c0638231050a08cc1a88d811bba01fc5e540b985da09e204ac0031bd2004c6d481011bca126406f8095098620943d891d501ee340c0098da9017203140cc819d0e3d02560808de508ba02546ef40f7820237940018de9002636a424c80df008a069416d8ddf012a48040494095817204046f280c908a211544db8de28027000c6f480a30192031406389370206327c6eb80f71a06058c3cc8095050e0a240098dd31b02077c11882850342043c838409582c61dac06280c7019224dc64f80fd183600fc05c81011bca037c0fd90bf012a377c6f18451136d058e07b8d03018a031c0648937193e03f460d80031bd23d843b08f3502ba05ac6a18de70a3a3784959827081ef0c0405140b98ab202e40b18d8101ee327c0d08d0300b2028c2ac80b902c6360407b8c9f0342340c0018e8d03321bac373917281ef000c05186ed0ab2058c2bf8d810172030407b8da90336340c0298d2a82c7028c05c8199168502e60b18da9020603f412e8c9f000637a411e80b9094222f46f082718656378a11ec0df020237940018de90932097464f81631b5203f460d81031bae16a401f8843108e1da4412809105be131a0b1c25d193e04046f280031bd2126405180df018a07f40ec82711bba08f46a182db1bbe16a43fb87b3040231940b1841f1bcd0b6e22e9201199109c60018de90202379412e8c9f23aa000c6f481d90202379403e849901be1eac3d9882709861cd422a8ded1bc61a1415d84a1109a01946f0425d820237940018de9093203dc6d481d91e7e475211ec11d2015081e22a83ad1bc508160d282048243311c6c041179bce0b6c722401381461bac37386ed018e0a1c14482068007028c0808de50026377c001811718364cb43ae87630eca20147a787f90f62209c95a8de10a2a14a46f38d4304e208246ee8d81265e07840908d03047a36a440685590ae643946f1423da10a2f6c0cc91291bc5045e00180131bbe028c0808de501be031407f80f501fa045c6eb8c9f1b52378403e845d0a52350c03081d507ce39ec6818ded047a1dac3b68f570f62082462c8d810332189a11ec0a30dce04046f28cc903f606640ce82891b02374c77990e88007000c07e8da9022e378428a85291bce058c6a141178026377c07a8c9f008e04046f2845d256a201c40987691525000e0098ddf014604046f28c1b00a2378424b8117023a3f7419190d11bba000c64f41178026377c0808de5183601446f092b5100e1da406480c5018e319449b8c9f08ba2caa028c5150a523912009c1011bca004c05d8497092a37846f184070a2a14a46f38d4300a208f460d8e45022d08f607f80fd0729045e06480c70182045c6d489771831081e1198dd2822f306c08b875d0ec63d3c3d88875041242140858c7f1b01045e60d8f35112a327a028c1011bca004c24b8de10a52350c28a8de701be014460d8e45047a09c46d48f570f5e2f5a009c0a30202379400982071bce145428c8de11a86045c20f8c1b034632046d4863d04b9045e20f80a318361ee40ae8d03022e016c28182110285081e00980a30a76014460d820702da39140b58da9064640e468140518a76028c37386ed01820144230853507560bec17b8f2a88c3028c37386ed06460474294921a840f004c05181011bca306c11e8da908c2350c19185291bc232043d8820703a636041a98f2a840f037c1034461847a36a406f81d5204209c611e8da903aa037c43a8005017d08f605180c9018a031c49b8c9f1e6a1d747a7823d1a8609761048d8104222f7a11ec0a3064604747ee401381461bac37386ed0192031c0608ddd0006327c11e8da901fa25dc60d8dd7056a004c6f3827103ba07846c08d430a52378416d8f350eba2014959825d1bc50b6e0b5855d1a060bd419a42719836017c03e80a301be21343ae8f3502d6089e1808d028027377406080c9018e08f46d489771bae0ad40018c9f01fa306c02f807d0146037c28a85191bc2350c0f080130efa05744078d032566089c08b8d8d1bc508f66ee81fd047a306c07f8394847b075c0018c9f0202379406f803f034602fc6f340038202379406f80f501f203dc60d8dd71b52075c0d18de7017e000c11e41a38a2a26f46f040bf82da404c9b340a38202) (ReplayFast.packedGroup 6 0x379428c8de903d2021411380bd071208f61898dec844f01446f280131b52028c0df8d0303f6306c0b58de7084630620fdc227002636a405181bf00a23794001841b084a109c8628de71bd640dc6eb84d903f612bc3608dec844f004c6d480a3037e340c0288de50baa379c0b58226814701446f280131b52000c81e8c1b014608642ea8de702d6340c26887f4814740f460d805f00a2379478e8ddf002636a40e881e703da07ac0f48d811bd237746a1807f02ba340c60987f51bae114423880eb056a378c1d1849f20462362028c0510146089e81e8c1a8147028c1138051002636a4001823d0432173c2cc8de70fe626a211ec0a300a2004c6d481eb03d2350c0ae9057198a340a051c23d044e028c6f0849700a2004c6d48003041e0a1460d80ed058a2f348ca845100ae130c9e08dde858b014411e874109010a16604929d1ed108f6028903d014637840098da90006089c10c81e91a86079c6c0807f03d637740e88edf2576125c0328051183603b40ae8d030fea33142288dd71cf60ad46f68f670d7a3d847b242278146378424b806500a2004c6d48199037e06e40e18d031b02043c1138c1b01da05740b58d431bce07a412e823d1bbe0e8428c8de9050a37741f6807f100e3d847a38f67209a05e41578ded0abe24dc25a8de2850b070c95583890716147c2898c1900aa1854240908684bb077c28c8de8847b306c076823d25561f646ee874d1ba6306430b8f06847b000c2424227a07a0142051c051207a01440098da90146340c7a881bf0fea000c11381e920dd089e02880131b52028c68181bf183639142088fb11831028e60d815d02d6265c6a1405180a2377c0518285183639142028c9f002636a411e81e71b0207b46f48de104ba378c0f58ddd044e032c04a80e7048a37746c08685191a374a142c0511bbe09e6001893884bb11545ea423d8146350c11380511bbe327c0098da9047a391460d84211bd6102412e83891bb909766f089ad012a0184073807d03c209746f48ceb1bda188c394904c84bb3784073824511362342122c7351bd908f60098da900a2377c11384bd0146350c20f8c1b02ba340c1c4850300b608f42e785c51b9217840a18619054e3e5211ec227002636a41c980a31a86000c0288ddf083e306c0ae8d03071237740f08061193e039c10c8199036e392c6c08111047a37a424c82450e9a378c33f8dd2847b039c03e80030a2a378424b874d1ba60b1400e86331bda378c1618f6b1dd9028e0098da903d201446ef825d1e76340c051851d1bce05ac52740a3993e004c6d481e904ba3cec68180450aba36040d0822702b200bc04a80e71bc2019411e80131b5207a479d8d03008a15746c081a102b2042c01b8021006a0e246ee81dd0e9a374c162897b014509c616584b5199d097617c80131b5207a4113838905da32d2119c3af0762492a113c0511bbe327c0098da9000624e460d803f044e06641198de71c8a05ac681903904e2097460c42719e2e0eac6f187091bc109760098da9044e000c0288ddf1272306c1198de702d6340c72290390e1e016c0898199193e00fc2038de10e12378c045886504ba1ba426f8617239a4d3487684750c7509760458e62847b1c246f14233800601446ef8939143d089e64f800300a2377c49c8c1b007e004c6d482271bd610742038de71c8a05ac0f48d03043240e402d8ebf0e82445c1ea84df0e1e221c1eb85db210e378c118c2871a2d089e00180511bbe24e461341fb8c1e3b1c5d5419d8c1e2eaa0b4c0e7193a024a028cc9f08ba0efc25e80131b520534028819d071205a20cec0131b52025460d845d033a0a1c0fd8771104e228a0cec0131b520e246ee80951836017c073807d000606740cc8cc90ece1fe41748ffd055e0b14426826d03c207746f48f531a8636046f1811b217a15720cec0131b520e246ee80951836017c22e80e700fa000c4518821103e204c17482af109a09b40f081dd1bd23d4c6a18d81255a378a0b4cddd010e022404591bf1b02374c2448343128101460a68c1b1bae327c0b3804700a202240458dd31bc60a2468b416788ba1dac40a882310d63db41448ded1ba61a149e28de280a3375c60d80131b523d847af81671a06016495a8de102d240e438780510a4a14747688cab0a6505a62088e4482cf05ac0ae8de702c7350c95a851d1bc105360278100812b126c24c8ded19d637a2009c0030026306c04a8d4302b63674681410180063b0207bc45d0edd02560098c1b000602546f584290201025604a80131836053407b84251bc905360098c1b000604066f3816910d2340a07bc0f103de147420f85191bc2377c6f48aed256a3d844118867113e130c6eb86bf08a637b444d8de2812b004c60d80951a0605a46f3841f1bbe3604681819b0a3210942098de515da03c416d80b9a07a327a04ac0131836000c434401383fa01bc0b68c651bce1474009806f03fa05b46f387b91bd2059c6818c651bc22bb405c80f7012a4a542818ddf008607d46ee8d8100fe0764074805f21fe04047d88ffd1faa327c14382bb033a400a080c3a100fe0764074805f1bae0ad440b409583ea035c0658de903b2044c07481990a26147c6308ddf15da378408985130a3e025464f80530ba503de05c806f03fa05b46f387b915da004c6f481d902ce340c632811301d2)))) (q (q (ReplayFast.packedGroup 6 0x377c0348de71bca000c05f8199000a350c4348c1b038205446d441c183d600146a18113017e16940a78ddf00b600340db81c1207236046ff88c105da08cc89e8f7d14120fa4955855f08ea378a0a8c00d255e1ebc3d987b11066209c6408543113e378433689b4800b02fc0cc8de5093201a46f3814f1bbe00340f1832b18360c4c7a783431efe36a40028150865701a40a285a5029e0cac6ef40bf9bca12640348de70b4a053c6ef805b03d602fc6d48ebf1a860d0c1898c1b065710242984313801a0c4c19589b51bc10d0e0f1800d1e9e210410485a91b021564406432b81da126440f882f098e19b42a1431381da078c0008bd11c3102fe6f2849900d216940a78ddf00b607ac00680f103b202fc6a18061117e3f9c2988d81080e10241958208860307ac0068fe7138a272205fc1d91bca03c424c80691bce053c6ef800310d2306c18084c308a2337464f803f017d0c060ec800d104a1ec473c41f19f62375a0a7c0691bce37940068003072637a424c83011b52053c6a1886918364cb47c487650332209c1b888a2829f07640788499001a0c4c2d48559029e360408882091cee1e4c0cc882706e2130a0a7c00d022a0d0c1b88191098607c441192551bba3d5c1b7814e868706640dd82db193d0c4e078800d108e1fdc41287b309860d0c62c430180060c4c0348de71bca0c046a183bf03d60034104833b0f2618f46f088370ec6150c9968c1b082a37ac90390808603000c0f4886906010e4e1c98da91f7a000c1c98da903da3794180cc1b060208621c9c3bf00d2000c1c98d4310d214a4216439387260ec61588c1a872707546f280691bce03c402180be868706641b841a39bd60fac60d800d1ec21d8479a8075193e002460c83ef0c460b2c74d40699bca000c03481a3058d0cee81792b483470cec6ef8da901e200349968765104e0d0c1b881a311ae37a21b8c00308a211743f98c9e8687003419d8ddf265a1d8c3d88da901e206647fa8c9f037618c46c0433b9b5203c4006841f080a306c6f0833b03320d0c6a185191bd2076410087b119010d0e2028de1083e309460d433b880a378420f8c1b00b636a40f581430226258a195cc1b001a3d5c31e8f670ec60abc79a8c9f1d363062034cde503d60034001832b1bbe016c20f8405083a306c6f0833b097e050c75f8de90216350c03490a4867737ac4d68de5183603b40068199037e327c01f8f350ebe1da40498eed08a2378c1d68c0b12850cae1958fbd18350cae0068003265a1d747a78301043207a40f38323822e350a180c00d033206fc18043139b0206dc1b843019fea327a17ccebf1a8509e6006847f08d6327c0288de283f70c043b141eb84f215246f381fb1bca13c400681eb1bc20be41898ff285f307ec2a4827903d637846998de71bca13c400680030fe6327c17c8ddf0627108460d8c81060320d429f42f9a56a011c22e833a83d734cc6f284f1001a000c20a84071836377c6fd8ff300864cb429b87f30ebe378c3a587fd03d509e62a481fb1a660be41ee827923a23b1c4e78dea84f315240fd8d3304f20be66f2800d1bbe37ec21585371bc6114c4fd42c79b3a306a162c2c526522872162c65d0cb50ac60018d9c850b4cb422983a319ea1d7a0fdc1fb050a378c6ef83a309e2003467781c5193e011c22c83c30ff6200c402876525663cd46f0840f18350a16699825d8006089a0fdcd33000607ec113c4a909b107ee6998003080637842818de709e2378c0fd8de9095a13620fdc3a5001a26320f5c3a3078507460288c1a822f08246c04051a04e3cd2009d29f1a8500360098da903f6306c0e88e451bce05ac6819039022607a40288de50006089c2678117001a021c0db837d031d00360f58dd7002636a40fd8c1b03a239140f480511bca089c2678003022e25ac6e982b10b9237a46f3816b1a0640e40068c9f01c2017c6c08cdf1f82378c78b938e822f01446f280131b52089c2e48de909a207ac6eb81fb183607447228de702d6340c81c811303d2003464f80e100be377465a8d6124520ad408b4227802636a40fd8c1b03a239146f3816b1a0640e492680131b5207ec60d81d11bce05ac68180031c8a07a410c81b71b0207040cc90390e1e003464f803f01c201446f2837906464aac6d590611bc63acc6f491131b5e377c23e86192481045e08b85790a6e36047e08de283d7004c6d481fb183607447228de702d6340c81c8389249907460068c9f03f6306c070805f00fa01446f280131b52000c2ea8227043212fc0e881eb1bba102c20b8de115da377c1d083ed1ec23d9c15a82bb0bf2375a113c0511bca105c6ef840b1bc20e842118deb135a004c6d4800d193e07ec60d80e100fa000c7af8dd70712089c2fc820b1bba360415d80bd036e37b468185e302ba07941634227935a37840068c9f03f6306c070807d00a237940098da90712082c6ee80bd03ba37b431182c31ec507ee009903b1b51028e7de8da8801b01446f280131b52028c0df8d0303f61144238847f1bc6377c1d1800d183610942078de71bc2127495087fb100a0fb2006c0511bca07ec2388de3090611440098da9014606e46c081bf1a06043c0e1819902ba05ac6a18de704ba146495587d91bd237746eb849f0abe0ad4075800c83f7004c6d480a3037e340c0fd8c1b02ba350c0b58de700a2) (q (ReplayFast.packedGroup 6 0x74c02981990002000c05582a5001a375c07782010f5e3d8495b82ab1bd104460028c9f037e36a40dd8d8103a606640008111080605440aac41b1835054600680e904021ec47d9847f26da0a841558dd71ba62bb47bd4111800a327c0df8da9037636040e9807f033200346f280f104021ecc41381111bc2019424b8f43016a131c16e8db51bad04465278005193e06fc6d481bb1b02074c00681991bca03c410087b3104e01bc05a8db5068902d622884770147117c2614005833200146ef80a3183602d46d481111bca053e070800d1e6a05443b18de90f62437a088c1111b0202d46d480a3183600146ef814f082e379a0a7c08701c2066400680031e6a1d7c3b187690f62080495781d71bd237742568e61125e045e6e98e891bad044605a808d0002166c8b540b58146306c01f80051bbe016c0cc8001001a06dc6c080b51a8640e466f81111bca08cc0e2845108aa15346f1808b0a6e34c40aa9119124a48fa088c0e100be00342e48eaf1bd2378c0288fc10abe378415788bb0956083205ac11103b600347c68c1b001a1d7479a40a38146045c6f280051bbe02d40018199001a10246f08497029e21a46a1414f83aa31640e087aa822f001405fc41b1bbd02d6073809388363792002c00501c2038c0518c1a800b066400080051bce02d46a18093084a104c6f28de1092e0b6a049c199001a306c7fa8de50baa36a40498c58816b00146f380010332003400185191bd221a460d8ff51bca17546d481d91999024e3d787611e69011e6c0853b008e000400681c51fea3fbc79a84511bca378c3b184a90f623a8c6d485c920721c3c96a8cdf00d314dc2974005800214ec7114001801a000c00080051bbe01a405f8199029e11442388c9f008e071460d840f10d237846a180b501261dac3b38f5717a208244628de8816b000400680bf0332053c228806908e2327c0028ddf008e071460d840f1bc2000c4348d43016a038c3a48da9101606dc31e8116838b3cd40708fd0829f000412e8068817f01a40008003017e11c43f940bf80060b1c64f800100d212a40028ddf000602fc32c840d1bc20e8426c8059001a3cd43af876901c200146ef804703d606145df84511f9e024c6b8828706ce180434e90ed1ba60a2413087c110f102fe64f80bf004200d40068005000201a4254800309b211447e782871baa090205fc1eb1b7d01a60f580bf022636fc0028ddf000602fc4348c1b0086378c006819900d2327c79a80e108b23f42034c0bf00d2379c28c8de91bc600042058de1093a108c6f5800310d2306c0028ddf001a07140df81bb1b5236042bd80e90abe30ac3318a0e80d3053c64f81eb017e08bc0348003017e21a4002853b0862053c64f8c1b1bbe06640df8da91f1214a46f4422f80a63afa0a7c00303d602fc43480051836377c6f1800d1fde06649454069800602fc4348c1b1bc60004006840d1bc201a46f18001081a378424e80051bbe000c05f88691836010c02f8083010a053c0cc81bf037636a46c080e926ce3e240e9875d1bd2213425681f7044f0abc06e414f80a607ac75f80bf9bc600146ef8001001a000c6a1814f084610342138de71bc2306c02180bf00a24acc64f880b101e1fcc31e876508a208249b390171b0236a42ac81e704a1053e6a18de3029e379c02c8226829f000400684250816306c6f080512566327c4058c190c7a053c7d842279a86378c0028ddf00020034113840f1bc24acc403880b0ed218f41048d81045e06640db81bb1b52327c02380e320f108be0068001081e3784959880b0c7a08246c081eb1fcd089e6a18de303d6003460d80bf03c21d747a782091fce36020f0cc1b001a3cd460c8fb1193d02fe0028ddf008600340cc8fef193e06fc0dd8da91b023ce49b340058002003420d8403183637840028d43017e378c02892b3193e202c78e863d029f06ec08b40bf9836378413c825c800b0004001800508d6089a002c0010806378420d8c1b001a378c00280bf037601a205fc00d1e3a01a60288c9e800b07ac089805b0286000c0f58001083237ac4d680051b5236040e984031bc2378c24e841b183603a420b8de7001a06640348de9095a07dc06e82af0ee501a698892ae800b044c02d81e91d7e40e40db870f05da3df48c4913d1eba398c1bc8ae4800300146f4814f1bbe37940068069017e350c0008497092a37846f184070812022c04a8c18817f044c81c88c10e1e0bb412f400180d200146f4814f1bbe379400180bf1bc200040f081db1bba360408a81b7101a08bc89485592556378c242901708aa327a05fc0051bd207b40a78ddf00b6379400680030756101c20484b71bd6306c4d680ed01ba0abc94f8d81022a0cd413f803a80033794006800103821d7405f90a7183502fe7de8069829e377c0348de71bca00340018da901e202fc20488691bc2350c24b81d503821eac5eb41c1900a3d3c1f680171efd02fe6f28da9029e377c02d80691bce306c05f81c10602327a0e0c0f100061fcc22884771bc61254261882310421d8440993670013002421e40bf983637946d480051bd2053c6ef800d0332054464f81bb1b02074c97f80bf1f5e350a0a8c0f1001a00fc79a875f0ec61da43d880931dda3a8c2288ae0817f066460d80051bd2379400681bb1b02074c97f87b10a5232046f04005829e) (ReplayFast.packedGroup 6 0x74c0008d03021e350c0808c1b01d2332c48287991bbe05e4088c5591d5d04060008d431a06043c006841b1bbe39d4080877e81fb03bc0ff40958952022c0008d030006011404a8da90baa079c5ec82af01fa02c40f281e31bba350c16782531276046c6e98dd7051204440488199031e0df4834411180021dac7b092b71bbe0eb4757846b12ca3e149a640fd80fa12a404580fd01ca375c05e893b047903f625180651ece47f47b08559256e3abc6ef409580fa128c03280011a06003400181d901c606947a18201055e1ebc6d58f5703de494c6a1405b8002340c022807d09460194006810f03be068402d8de70baa36a40718ea30e8e3d0c3d68287055e3d1c0bc8da50ab20cfc1348927213a374a02dc0011a06043c251800d24a215647578ddf00a74adc8ef8e74808f26b400184c710ce1afc6eb836d1bd9010e0008d03001a07dc0f681f31a8636a46c0819b18b100269968ff917b5001660d932d0ebe1eec0994001800200140048ddf00a6350c08980431bca0dc47ad90f3183602549bf8c9e8087002400080431eb6014c6a180091bbe03f46f3800521e6306c02881111b51010e3af87fd008e37840048ddf01fa00140008003081e13442068c1b0fe637ac3918043193e016c1cf83b307f6378c22c8ee30789016e0238de1081a37ac4d680531a86044c02d86ed0dce398a02dc0471bc2000c002800109a21fcc64f840d1bd626b43b187b100a6350c006805b1b523a8c6c0852900a6350c000811303de423c00180fd008e37842068deb135a122c02dc4ab199e40e42968379065d014e0238de1000a003402981151b020ac402d8de5081a3ce40f0405b8562306c02981151b0200246ef800d1e724cb2029c05b1b02059c1d88da90012377c07e8de7000a003400180510ec61ec47518c9f010a014c8d887f302860f449c9416780b636040068003041218f43b182c7022300246ef800500020034001932d1e6a379464f85d923623a643f9405b801203f4002805b101a37ec6df405b80b603f46f380471bc200246ef8005000200346d485dd081e306c0288763106a14fc2788dbe80b7002407e800500021f547018dbe80a3010c9b340478002011c0048f5a808f00140238c9f00a60be407e814500a2000c0028047193e46c435483eb0012377c000800d0a6216ac2d982510b7a360419d8de4808f03f41f580050002003402d8de5008e350c29885ab0b66172440c8da902ce3602023c051000200240468599008e1a8c24740518222378c00180050fe6327c0068051058d044600180050fe6327c02d8de507d6000400680471a86044457685c91b52059c98d8d8082cf3ebc751404780b6379407e8de70012377c0028001001a43cc60d8f350eba201495b8de90b9207dc9568da9040a011a088c003000a1fcc64f805b1bca00246ef800d0e92202c407863d108e1d941048f351b02306c08a9129084e37a40f185a90ab2375465d819480b700246ef8005092e0dc407390ce807f00340284009800a00340048de1007e379478e8c9f00b6378c0e8803f0125016e01f8de50836306c1d6846b0116001478e8c9f00b6003479a875d0ec63d3c41a811109e20fa44948113022a0c8a088c0fd1bce003429f403f80123784002800d000600fc41187612616378c0888c9f1e6a0b1a088c4770fe500fe0048de1007e044407e8497097a016c1588c1b01da130c22883e90c2e10ca088c005257d00fe6f080fd092e0014001803f075a0f446f18cdd193e039c266403f8a0213c46f080fd1bce125c25e8001001a14fc4178833100a208c9598de3022216ac01f4111a232177201fc4b325be2ee42288c9f01ce130a004ca4f0012100c6f240098012327c01f81110002003479a8765104e025422884551bc6022c258853702ce32cc0df8ded0d7e26d20dfc4bd0006101c6f588671bae0b2c2d780dc82cf12642d58de8812b003479a8765104e1d8c3d880e1000a130c24c849b092a37a46f68de32252022c4918d811bae3a8c04a8da88013001400680030fe63c7423b84511bca378c24a8409183603b40b3882310421d84409800900e904460028003022604546a18d8100c201fc0ed8111193e1fcc78e81511bc9059e0028f1d1bca000c3f980ed0169054623b8de3092a10242038c1b1bd603b405a881f109a0abc74d8c268223044c6a181151b0200342048c1b1e723cd2080cf4f041103f60888003000a367460d80fd193e00fc0708101001a102c208840500ea37946f58ddf0eca1d841b8882702ce13146eb8e171bd9044607e8c9f0202000c6ce8c1b001a0a1c0888de5080a3f3c22e8dde8223102c08040fd8002000c00287f30b3246c43548d9d183600347d882a1022212046eb8dd30b9a37a42eb92871bca03f46d441118b76170c24041019bc2000c0008d9d183600342ab81011bca175420b85c1084636a46ef8aed1bd603a46158dd5058904060008553000a4afc0018d9d1836125c07681011bbe016c20e8deb0346208c26184c710ce114435f8dd707d237b41658c90820300140068371265a3fe44514005801a06640028c9f00a606fc0dd8da91b02074c0888ddf02a2379407882010f5e1d849968101183505460888ddf000a327c0df8da9037636040e98199001a05444d08c1a82a3103c0008de109a204446ef8005193e06fc6d481bb1b02))) (q (ReplayFast.packedGroup 6 0x2f1c29682f71e5105a605f8de5012a327c0cc80f303e1045e60d80ed00b502fe04a8c9f086e000c23880bf1bd2045c2b68169033230246bf8c1b00b603ac0748dd71b521a943ec4169822e15d40018095193e02fc6f484711bce05a40c081e718123c746d48c1b1f12377a0b4c003012a327c2388dab2302045c0018095193e02fc6f484711bce022c21b81b91eaa36a40ec814f02ce306c074805a82cf0abc0258e4900760a1c13b821b2096374c137922502cd053e0008d03001a0e7c1d683b31bbe378427a8b72822f000c04a8c9f017e37a423884a91bce0004681800d177214dc2278ddf1bc20e7c6b440bf88e215cc0f98db3006e00942fe8f1b01561a946af85bd1f2102566f380011a06023402280951b52038c0d2814f002e37a405f8d810ae63abc6ef84f5022e3e6c6a14117a55a30fc6d340bf812a36a40a78de90002340c0d280171bce043c0e9810103ee04443c18c49017e377c3d68eaf1e8e43d2088c7af031d02566f3808b0002340c00681691836038479a80951b0206844828117002e04446ef409582d2306c0068de7037e378479a8763106a1d7c3fe875d100a10dc04a8de90002340c2b981ad1d5e377c27a83a10e920fc42a083c7094a19746ba41ad886e05a404a8de90ae6306c6f381bf1bc212cc07080011a06379400b8199035606b49568edb03f6350a0dfc43702d202546f481ed000618cc2598c1b01160ecc0df8d810ae6079400b81990322064c01082811f3907962e48da6837f0ecc0008d03034208120b4c1e5081e07942048ddf096202340008d031bca005c22e8199034236040f381691a8606fc6f489570ae63af42dc41bf81ce12640df41e59bc2379c0008d03001a079420d84271bbe37ac27a81ff1a86081c6f492b7100e202c3dd8835210615046c081370ab9081e2e48ec51d8e431450381370186375450241ff9bc2000468184f5008a00340ff8749017634820ffc4f512e107966f08de70002340c0068de5002e039c0cc81a1035606b46c081691a8607ec0ff81e51bd107fe2b984b31db507ee0008d03001a07946f485730b9644a42df80371f6e4b7a0f2c10d092e078c5e890ad103e20bc26384c30a86198434b8d6a82d3079c9568ec50236423c465414f886e02540008d03001a038c0ec81a5002e080420d87af1bbe3d8495b8121881e378204acc1b01c2016e6f38de30002340c60d8041001a016c6f2849900ea32cc3ae8763106a03dc04a8e6b1bbd03de4028de3096212d46f08ded0d5a4e1204ac05b1bca306c24c800d0002340c02080750eca209c2618451136e1564023cc1b1bce37940008d03001a010403a875d1e9e3c946a180950eca209c4208805093232cc0238de10866196488183f30b520ea40f28aa8808f011c4da40958002340c0f481ef024236a202dcc1b000612a402d84d90002340c020800d08a211c4236846f193e07140d28da90fb24aac6eb8ddd1246091202dc4d1183603dc20c8c19080636d46f08c9f012a016c6c040f79bce00046818041001a377c27a81fb00e9005e0b480f7183203dc6eb81691836005c02e800d0c2e223c1438289079503de0b48c1b002e01740008d0301ee043c6c08087021a350c005810b1bca039c022800d0006071479a845108aa1d846f183ad191e36cc1128de91ba612640a78da904e20e246f68ddd03ca32820b4c0170002340c07b810d1a86043c6c081ef1bca011400184211bd605a435f86c51bda375c44d82cb1bc608c417441699bca005c02e80011a0610246f084971d8636a402281ff040e05a207bc0011a06011400680f718363f4c79a40f7802e10246f28017084237ac07b86c502c740dc6eb40f79bca378424b80e70002340c022800d249d005e6f28ddf19921dac3c18f61001a00046818045002e379c09780011a0604340b1401799921dac3c180e709ea39d400b80f6840b022c0008d03008a003479a81c508a214dc6d98559022e36020ffc4970002340c022816908aa378c22880e7001a3e1c41287b104023a8c0ec8d811b6637a20f5c0011a06003428e92b91a850746001847719ba022c1d691cd20c9068e1d6808b001a000c03e8405083e105c20e8de118362c646f28deb01da3cd424b81a30eba208c40283ed07e6005c31181d1096a350c28c8de9029e36a40f58cce829f000468181a5029d07ae12982af04da37720e8c00d190218f424b808b0002340c0018c2504124cbc8528da91b0237746f486331b6624cc16484511bda40ac6eb41bf80fa0004681800d000604340f18e6524a60abc3c58bd90ed2424c6d441178002340c0d0810f0eba1d7c3ca8769022e05e20cac5d509b1045e0008d030342000c0ef81dd1bd2377425988f51276045a099c133084a306a099c1331bc2000468180e9032a1d743b188050f6206fc0cc81a5193e41fc78e85731bbe2bb43a441bf8952000c26c800d0b8208040ec8de8832b03a40008d030082003403a41338002340c006842518360104074899b1bc2109460d80e90002340c0208d810336003420b80751bbe1d743b088051e9e063c10487491a8607dc57640bf8002340c0cd810f001a379c0998e75017e306a0c7c0031b5612a40008d030f3236940c78dd710120b24631418f83a6003407e4167801a0b2c07e8dd68267000468181d318a2379407489051bbe3abc2ac8c468203) (q (ReplayFast.packedGroup 6 0x14460d83a30002340c27a8049001a3d9c7ec8d0f0f061ffc7b887ab0786114422c8c9f009630247248199050e03f473a8dd7002a40048808dd280a3017c0748f2f00a1003e0298de71bd200146f180011a06000c0fc800f095a25ac6e9805b1bbe012427a83a30122306c02f80e900a21d743af87610ff21ff41e18459193e02144998ded194244b40e981d50ab236046a1819702360df47ee40918002340c0298de700b6377c27a8de9000a378c0068003012237b46578933193e021c22c8891012b043c6c040918002340c02d8ddf009237a40fc8003001e12b44b58dd303fa00146f182bd012224bc04380851b02071c28d8c9f115a11646dc4091884e375c6e982bd1bbe37ac360812126d2187c8cd405b801e055407480011a0601046f481f90006003c256896b1ba6014c6f393670ebe1da402d8c9f034a0244744828725b2375a02dc75f0f761d743e380011a0601040fc8003095a25ac6e9800d010a3ecc78e8933050e06646f69101002a04ba007c0531bce37a40028de30002340c00680031bca005c0788c9f010a24cc6f6800f1836010400493671966377c3b286c3104e375c05a8db4801f005c64f80531bce37940788de9000a378c0008d03001e378402d8ddf08a603dc04a405b9bca000c6f48017193e02144998ded01e2003c6f080051bc60e9402d8844812b114c950405b8d7e396c7b088231f0d003e0018085126637b40fc80051bc612dc06e82c91bae1b0c680800e80a7014c6f440178002340c0d2801680a714546f080051bc600046818519256602c46a140199ae21d9441386690e7900160298095193e016c6d480011a06069400b80191bbe0124002800d0266114421281c51835014e02d8da9012a327c0008d03034a014a04ac09508e2379402d8da9015a37a424c80f108a202a47f840ad815a378428a8004815b02542388de50032377c24b805b1b5203c422890ce812b02546f2805b1b5200646ef80050002340c05685150a3237846a184970e9202c676e922a815b016c6d480951bca03c400c8ddf001a37a40ec80ad040206646048c1b265a02a43ae40ad81521eaa04ac05b1b520014205813280b70014001805b193e02542548471032902566f280191bbe0034054875d265a025460d40a98032377c00288051e9e4ad46f0851503d637a204ac0b900b700646ef800500b602546f0842521a2379204ac05b0826001202dc08d0032377c002800d1836038402d85151bd207ac31e824680b7306c00c8ddf000a0004681800d1bc2316c3ae88051e9e1d2405d8aed24a60aca029c0170816001200cc00503a2068c64f40058032014c002800f8812377a002c05b0332014c1d984b10032003c6c080051bd2077c0008d03021e025464f8de7001a39d43bf8f4f0f2a3c940bc8d430ab2113c2388de5122602fa02dc095193e006402580051bd2003c6c08de70002340c0068003015211dc6ef84f50a7e0004681810f001a20c441787bb1e9e39d4792819b0201014e04a8c9f0032012c6f380011a06000c6f080530152114423884771bca04446ef4053800a37a46f38de10002340c0078d81021e025464f800d0332014c0e88dde803300146f48095193e10dc60d805b022e03ac6f28dd708e236d2002c0011a06003c6c0810f012a327c6f38003003211c423b847908f637946ef8005014a02b460d80ed01621e02056c019012a327c23b8ddf08e237942288de70002340c0568de102234a8446a87fa8203350c05fc7971b5102b600c8095193e001405280011a0611ec23c800f1b02000c7d88415015a02c60cd8da903da431a056cdd7012a327c00c84711bca37ac3628005014a00046818de708ee377c27a8c8714d900160008d031bce025464f801908ee377c27a804908e23794228800f1b02043c0068003000a029c0cc8e750f0e200c1e4860105c500160008d031bce00340258004803312cc0008d03001e36040878095193e379c00680030032377c05f80ad015639240cc8025183639d4482844f0efe02c42ac8d10817f025464f80550032377c0008d03001e36040878095193e379c00680030152066473a877f020236a40e180be820300046818de7001e3604087800d1cea1e0c0e989131bca04440fb8100817f06646c08001000607246c2863304ee374c6fa838b1bb9006604a81d1193d003e000800f1bd215cc0f980190332496c0c94019817e37946f38095193e003c6f484b30ae62ee46ef80011a0613d402481f30006022c06e800d029e350c0868e750efe1e1c3e3880510064ad46f0853708a20f0c00c81671fd606e49238da882cf0abc19f828104e6374a0a7c00f1bd215cc259808b0006046c0cb8fdd05ea0df47be40f78ffe208c921400f817e379404a8c9f1bce10dc0008d03001a045c0b48181037236a40ec814f01e208043d787ab0f663d5c4138f251a8607bc08d800f1bbe11dc44f80f70116000c0b380dc801f03c400681d904021ecc41387af0f061eac04584370002340c0018c49113e002c00780f7044e067a0c0c169012a327c21b80bf1bca045c6f385a50002340c604847708f2377c64384f51196299a0b4c095193e10dc05f8de5022e012c6f3849901160004681800d00060664604845108ee377c02484f502d2130c4118f611eae1ffc41992b71e4a0f0c1e485451bc2350c1cf80970962) (ReplayFast.packedGroup 6 0x468433a800e802b06146b54013a7362e02007d2c5067a003a002c0050c9a428c2f94005800a088c009861d07fe474c1838b19002a021c0448085011626b465e8c3b1c1239347218d9901c24c3c24e880b1ec218f44b48d5b064e38d40ee9398802b004c2f782230e9e474a009d10f20aa03342f940098e5a47643e68398800b3754002804f1d8203041e78928800b013c6ea8409083e0f741ec841b009a19340018ec1206e40ec002861100224e340648619001242ea005cee10a6100265f8801f1c5a2e9a002c611009e3b049c680c9018e40ec81b903d0c3200d402690bb000a0c0c63d823b264a063481f8bf1022600245c08ad70dea2a045d58e3316c900265f8801f189638b453f4005829a4b0c94440038aa21c1c0018005004213ac967811d0dde184480f40058006153c38385511d9e1cb400280091c022d3449c861a801315447638005009e3b04062833902b1001600185510a9e1c1c002843107b210cc25684d901822d341f085231da10016001855108620f3c7638531067241ec49440038aa23b3c3978707000600148198dff0ac21572002cecf0e5a0ff41ff8dd50be23fa485d40038aa23b1c38385211bb63752000c001000637a2000c0151bbe002c2018de5000a378c0008455193e015c22880091b523b346c0814d183603b4007855f008d000e0048da90002114400a8ddf0016100c6f280051bc6115464f8057001a053460d80ed1d9a36042038deb135a125400181ed096e037429482af00250006006814d183600046818041001600546ef84031bca03b403a8765104e00140514015801e379c0008d03029a306c020800b001236a40028de3001a13d41428de50956103400a875f1e6a078464f8c1917fa36d42e38e66802b0004681800f1bce13d4006814d183600146f183a3008200246d480030ffa1eec1e1845108b2327c8c081990372025473a400f829a306c00580051bc600342058411080a37946f58ddf01da4cb422983a30031002e005800f001236a40f480011e89003e00092ca801700146f18de100164acc0028de3074a127478c400b8002340c6a180051bc6378424e800d08a2002c6f2800f1bbe116464f8015183601243a4880b101e18f43b290ef24a500560008d03021a00146f1849d001236a4006804b18123b3421281991b02379c0ed8e7503821dfa007cd43001637946f0800f193e0554002803f1bc5003e6a1800b1bca00146f18de1093a00246d480011a06003478e81b91b02076c0078dd70836306c02080eb00ea07043ae400f9e3a015c5f38bfc801711440028de3001236a4001845508a6327c6ef80571dae419476681991b02003c079800a801f076c0008d03021a37840048da9000a378c007878b1eae3d1c6338179055e157c6f481ed126e12ec6f682b7057a375c14e8dd2801f076c0008d03001a494a005c2a51bad0026005801d1bca03c40028de3093e0004681800d002a37840078ddf00920e8c22980090986306c41184130ffe43ac6f3400f802a378400e8017193e002c6f281d9000a378c04180011a06000c20284091bce306c02f800f02a2010a00ac01d002e327c0058de501e207640028de3001a000c1d280451bbe440c4058f610f620052022c0051bc60e94005801d1bca03c424f84530986208c7b09102802b208c00a82008087066466e401d801607640028de30002340c006801d1bbe01240218045084a102c60d8de101d201d43b08c66808b379c0028de3010600746ef800b093e076402180511836000468184f507460034207898d1bc1010e059804318360004681801d1bbe01240028de30016127c00680750eba1d8c40288350e9237842058e6b1bcd010e0028de3003a377c1d1800b0002340c006840f084a37846b48de6803b00746c08087008607bc0aa80051bc6002c0008d03001a000c02f804101d201d43ae880502120abc06e84ab25663782021c0011a0600346a1841b1836010407480751fb61d7200ec00b000a378c0008d030abe311c0aa400f80824d9c7c09084801700146f180011a0637a40298de7001612746f0800f183601049b3875d1e9e14a49158d42801f00146f1800b093a378424a80908017002c6f6800f1bba075c0298de71bd200146f180830002340c001804518360104074936701261d8c15d87b100860072022c00b1bda003c6ee805b00ca011415a816280cb37a40328de100c22a5a02dcde903fa000407880e301de379464f8dd7010a02f40f98d88808b003c6ee81d7000a378c041800d1e81002e0078ddd03ae014c6f380051bc6020c0008d030586002c6ef805b193e0114071801702aa024e02f809280b7003c6ee82c303ae014c6f380051bc6020c0008d0300b6306c02f804101d2024e797936680b7002c6ef800f1bba0b0c2048de100ca024c0eb80051bc6020c006800301e2324c7a18827002b066405a8cdc8017003c6ee82c303ae014c6f380051bc6020c0008d0309ea014460d801500c2002c0328d431bc2016c2298091881e379202dc0051bc60e8c0008d03009200341e187fb10021fe43c2843b026215640cc819b22a2360200ac0051bc6020c0298de7001e37740eb82c300a2306c00a80f101c603bc6f28c9f1bae109c6f5805b0ff620149b4812080b700146f183a30002340c27a8049078611446da4015800a378c04181d70586))))) (q (q (q (ReplayFast.packedGroup 6 0x413c4db8c750dc604940a983810b720e6c297903b07d6041400889790dfe07940568d77109e212c2b488e50c5a09240d58a4683cb2c445a081a9834a2ec2082c0c325ae096a076c23501ee0f34798920d0e62137c6b983df007615249cf8e571a66077407681050d0233fc3718f910a5e4e341fe8cf9227d04162a48235273e016c07b83dd1a664e0c33b904e81db483439883cd1a6607742a480ed080e38048b0815325be3e44346405b8a9203dc20191711cae3c741ef83cd1a66040426f8235273e3abc0828d6d241a0c1439888c70076016c1da81a922ae07743448277162d06a675889a480b7016c7588db0820b152411a80f70202137c31f8c6f26aa4c52005d06b25f2002a07bccef0e6203dc198920f0e5e152418181a9272638c457883f9020a10b207bc10101ee3d6c2a48d33206e3594173883919e610c2077c03901dd04967648c0d024903be35285ff04f60772074c0e901de30ba0f0c08b0c5107763458cdb0d1d040696584df249608e435281390201076e204841f259d075602e804f0859074e2f4865f11c5074638583e4838b41d448441c397a60d6a0e0c7910db605320dfc65f0f7d06e62ae8e290a6106b63ba911118d106961b5802c83470d7c45a835c834304748a3419f9ffa01a20cdc3690059065e1b58862832b06546a58c2c832b335c6844193822a06dc6df418f8f8a21da0c0c2491a1505e6379900c808b05240224167808a3c544fa8d4f13c209244fb81670cea384c4f941678a9e01164fb89f90cda27dc058816713d61a5c0bc8883008a27cc4fc86f107aa27b42c48861008a27cc013823b137d05e67d189f882d3196438e4167808a27cc0da80b0808b27e40b38fa3110621440b480c3008a3fcc26f83bf0c0e179c925404593da27e40bc80c302d216840b38fa3110620a445c8fb7008a1d0496589ef129643720bcc16913f2059c7d1888313d605e472b89ec82f31a6c42893d082d327e40b38fa31106214445c89c7012e0bb40b489eb0d36308c4e98e15046a08e46e789f482d327e404b82ed117205a44df833725e634cc975877682d327e44e381670df205a47d685870162222c4f741698d2a27da0b3c66713ed058e1b591ca82ab08fc2fa415189be3b44282405fa4da017a0a7c6fd18bd05362c493e08297199c85a40f18e8203c2099c5830ac504c62c1927a82431ae40a5411b8e82387208bc0cd04fd04461769260821b17f41fb41098b12457a080c5f70cf103f617691d681ef152491a40f3a0fa480a078c0c5224903b68fc872f1ce103ae09b8fa281cf4114980908681cb48b458540e38eae0952070c04b01ab0c7c9f18324817f0f3c37040bd87c6167448e850a817707f40d740b39aa230bc0ae8d14816325340a48b3b0df202cc59a80c30cd64b2c7d181271106214459c91410d2a3a8436d80b101730bb406a92ca81672ce405c8149167604dc11d8aa501661be416f93a901521aac8de8b36817308dc05c91d3166d01d61b380748173052459d8ae704762a9433282491f920b7c59c40b5a21e011a059c699167102c600c8185129619ba056c5e70c0d02a63568661236d028e07382da813f19a4305409587ba4e42049c2d12769000e33a8002812334f406140858d8e423443886d118a901d62c6869f10f101a61bb839a80cb188c818405f97a60d6202dc3ff0e1648ec2a492ce80af038c0728db680970efc9c8404784920002006c00d0d2a1a6455a887f15a1011651c865511b9003638886970d2a1a4c00686f9008a27f46e58b5e808b1a5434b869324422d7a006c00d008a011c217869512ea49cc023c5a11b0a0e441818e2a808b003402387251b5a220c414883b008a168434a804b130a361402b83bf09fe049c71583910c69015e2d08d85085e10d4029c303085d012e44188290b421c94025812709f213fc26d83bf251e1fbc222805186064732025c8831052029439288df2172168468387ed191636f2022c4dd119d0036022800d00961a5443f8b8d0df2451453d404b8d2a21fc50840478d2a21fc484400d8e2221fc00640458d2a011c02286130cda2c9463b804b0e420dac9658af6808f1a54309866d13e631dc0238721009714ec4248908808f0dac96589e4808b1c9429e80471b5a220c41484f90dae0112023c53d0d2a049c095866d0c261c84528836b25962902022c53d1dfe220c41486950e4a136c02283bf09fe049c095866d0c2636f4283872114a216942fb836b22b24b2c586404589b614f434a80450256222c53d40459dfe1a5444187a30e4a1a4c3938dbd25da3bc446f85bd02de02340d98a7a80871bec8c8862a80834b54034403f948a1ab4521401f813e0ab200ec5fd0c8500660a4800c802f240461e4015a21e0002006c00d16f62e0400780c2801b003411d8abe801f003455f8973001e4cd4591836514ce004e19b82ed239a17f48f0400f96fe003455f8b81001e1a5411d8b7a801f04dc00a400d830a2dfc34c800d1a7a2c8c1b181490025003657a8a03001e2e04339833d24ae443c006400f95ea003c1b18b230e022dfc34c80c30cda386c5bd86ab0d5a17c45be92710e16193a007cb7f001e005c3368b80802f2dfc331867316f9003e5bf8699030a003c43c8af50de21bcc5c08b7b0ce6443c33a92571781003e57a8b7f050e22144298c35170219cc5be9257221e) (ReplayFast.packedGroup 6 0x49c435582451b9a45543388650808708ec39383671a7a2a541268acf24e22b3400e864d04890076380824901521e7417089d700e23f8c44087db11121d5412486650e02456435682dd236a1264021822d0dba17b400e8310849b1c441b38149159d091e12383670ce62b3a123c67314f10916565836714e9079e19b92cb25e61a4c84a81e70bee156c0898ab283cf1a4c84a823503cd08f684a8235066e4b2c97982ed1ce645f42ad41e7a5e6079a119cbf3263d08c63308dc4845f4514508422d8bd6010a113d2fb263d088e13b925f20bd087612488710f820982106c1830ab5082618e8cc082bb0a0c11f90d2811302240458fba81672e843308ba280d715a40ae806b0165081e828811a83ff078c0ff4205843a2542100c6951f31051e271908a803b00740a341ff803a399200dc01d003507f600e877c83f700743bc41f7803a3f620f8ccc30089040e396856b07323ff40819014800b19c400241ef85da08fc11b860d214639ca073c70f05da039a0f4c4df210d079e1768e728377095c3ba822d21c5064e98f801080b3496c1778059032643b41af4171888e30020a9cbe51a5105462f88dd50e3a26da09cc6631981044616f8fc7186903a619e86730029024615190ec810719dc30b842c81032e841248b0480fb0ddc0bf80690392072c960900906b9002e85188e709be04e493f81410bea0f746698d330a92044448f892907f2479c005842d23d212a479d85b90a6101160418a0101022874379804513be01f44e88e331441011602289e9046a024400892f305da234c6e7404581220044183804500ff1aac5fa404580fe020450e8a21008a058c4528a170e82361491185811fda2742048c0810c3a4d3c0408a1d00fe01141b589e905da0cdc38792d3144102060418a0100fe0114469823b13be1a7c1b18a210102004476c8663198221b43aa8e8b17f24a04503915d13d10206338823b13be288416f807f008a0d8c0418a010d3e234c11b8081140e1bd42c48bf91c663a743cd89d104ce0a647c2817b1baa0234803921907c10206338823f0a922474284407f8102020c03f8a1d13be288416f86f31402322403e89d0810301fc1778d450d4a0da411a823921a64d3a03fc07f0d420bbc60a8a210106280404080111db21a8433182df0d9221bc3e8924513a2488450b408390fe285a040ca210d3201fe11d89de80fb277c500869f142e3c0450383c114420b7c3348dd880af03a402b8c9a80f71a8c2218a230d11007603f807d003a05c403d89aa80ff00740b882371fc603ac8e987a080fb05c400e90a10df205c203dc0eb0185007644188510f461f4441d801d03ce05c403d807f010626ac06182ed259601f44c5821312fa26742a985970e1e054203ec1711356030c979809112aa01ec03e808102a600d411a8683156a24341b1829682a705c44d580c32596049c979807b00fe01f412083b903761c9c392869b0366259c0a988e883cf22047458883107605c4378807b0102079c11d8237047e24340f4898b0fe220f44b3831f11d20c6c0f6cc11125107a603d807f0106084c4be93471339079e4aa888310761f943e8807f010601f4040823b121a0d8c1a682970dbe1c9434f856712ce116c4c5401d803a220c0f3817101861f940f4892b03de07b44a741ef80fe020468d41ed91023a2c13e81710dfa34ec1b48739005a1aac99087a083d308ec0f3c1710186079c89081e911fa020c03f88831076084c47c8e07120507a66e58902803b220c428801d0d2a07a40ddc171026e01ec03f808300fa4bcc19b82ed259608d470a86050f42179c38686ef03d6364c65c81bb1d0107ae3868705062a00ea0f4c60102e201fc03e808101224bcc19b92cb21da329c6c3893f03763cb200ec88300f6458c3e8807d01024eac96582ed066e4bcc03d8907224208d473990d3112e00720f3c8830fa201f404093aa83cb0bbc13e86a51ba235142b6836911ee1a320d1c6f3226105c60b8812d034623b40b881e5122221fc4b681e70d42270430489b083cf0794488817110fe25b434f81a311da16341b3807f010634946e58597131e25fc10986f51d4d07960d181710e8242ac352897f03ca1fa40f389590d664d7c4b688ed0b16020c03e84630bce17c44d883c111b5079e0d188ed02e21d0403f807d01020cfc1b2834b069a0da4175893d1b960cdc9658d59072e3ec414d8c8483cb05c43a0807f010620fc109935f131d078615c86a504fa260a0d1c1a3122205c401389b10d3a01f404089c105be19a414987d31e0221fc429897f27a225b20d1d22302e305244d1415380f601f4052823b026e1c4497992cb066e04d465e887b0ced0416228869f22d22b7a07bc10501860934061810501ee1a747cc82ed1fbe29f2082c1850d3a0a1c30080c3026e1c3c965833725e640d497a812712a609041b48229020a3e641b1894b0e323a7c44186db105213e4593812587fe3a42082c137030a1a746b541018b421a8c6a984910142078207bc199012e04dc1b3869d26fa44bc0c28581012e04dc36a8715110621449de860a81db134477c40ad8aba068a02dcbe9163900be080805b005e41f491d817080b703dc8f58fdf0a9208d49cf80ed04fa09dc150829b0202443c07b83cd1e62483439787311cae34cc26f8d73133e0f7c01d805b07ba0efc6b28677139e)) (q (ReplayFast.packedGroup 6 0x7454a408d80e2008c001823b067e014c7d18883004e13940c2808d06c62b1a046c6f1045a2182029c5f10d424e441ec83cf00a60772038c003171a488c0018b8d042a1d042cd80230df22b245cb80710cda4a8c16f86ab0d5a264c5ca8fb7097a17dc47f913322de4b7c87686908047008c001808d235a3c0426a408d811a2b3c0548b3306c6024c5cc802316ba1a6c3798b9f24160b7c0d18ed513321f5c22e82988153000c4c88d63172502360468df7011a08d411c82ef01262e645cf92cd27620042046c0a9002208d411c808d05da4ec2046cb0301262e640118b5d005e2de41e0869b016e213c04640b796660dac1758701047208d4054801113223a2c3ed8739061a1aac1218401276102a60018b3300462d740498b990d36197c70a884f0fb632dc581833701a22e4a049c003004e2e4a029c2250125008e5cf800300462e6411d8acf0d3226442f8915502e21c74008865905be1ab436488710f82098461083371815008e0018053166602a43968023017228a405b80f28173132c51d40b780a62ccc054872d0006008c514899117a5008e34a802310a20efc046d20b0c15014e01188510d2a023456780032416029435186050c16179c1df822300a5023635180230fa2214434a899100063aec1b18ea924160b7c3cf8291198e0a640088267077e023498f8a291d7a391c0c2820b027e08aa011d20b10de1a540018023016e1aa46cd84bd0d8e028413b805380a623c205bcacf004621bc34a86010006168466082df0d9a12f435180a11f6e3c1c3bd402380462ccc1df80b904ce02dc5678363198e47cc14840b78172099c43780b700462ccc34a8003053e1a1c13d80bd0d5a0044001829f088e02941df85a1132201746c6860b109e1f8c0708b0305d60dac1a7816f12c20732070c70d1afa1c1409181cc817b02e4001827b10de02dc14f8687088e008c59988a51322058c581805d155d02e64378695000602e456780a50d520ab416c80a10d9102e643786a3014231b205bc3bf0d2a12f475786c706c21aac05b801081431aac3568192804702a4396800310de1a542d080b90046008440d916f0142227402e84bd059a05fc24786c71b561aac3568281032502e6054872d000621bc300899101722b3c87686e505f60d7c0c183171a2502e6054872d0d2a264400180a504fa411c37282d905f61b246e886ab0c0502a6960800280e31a5434c8ac880871a6434b8ab0801b0f048e0814c800705240068b93001a000c02193a11a664a6a001c00d00062e6434a8b9e808700340388043159e0b7c5cf40978e82081a021c043001a01140018b990de629e4905887910a620ac43f8b5d012e42ac5bc409782560702038c00d00062e64021807110fe2d7490590ab16f20f0476a4071801a000c5cc8acf0de629e4644887f16b9000e11d800d0086000c5678a79173e002c16f929b16f21bd4531801122aa32245ae400d817202a4074800d008602f459880e1012e2c045cb888d00e1038656686a3212a4e6c34e9163172d02f605486a3212a02e4074800d0df2010c67386950d322a8c56485f122aa2b2c0d2874f152902e605c80a901c21a9c11b823f01d200343e790a30be202f48aa83d9030a4c9499d843e81c3091c05440b9815203a40da887f01ed02a607486f90086091407090cd2376296c16f866d214202a44c9888311121f443aa8cfb0412257c5ac8b49231a02e404b40e1848a03a437c86f100864e6c6b5809719ce2e5c5668b5b14ee1a842f880e0848b03a4021822d8e4a1be411692270d322ac2116d3cf159903a611681e7045a010c9cd824501d2094c43f91bb0402459453a4253845a0946176824d847208d49d84245845a08ec021824527364634123cd3316e909160f3822d84760034021809715fe2cb44468b95045a1aac74a86f90fce1fac44288ab1b5a1c547c5853b0cb21694706422d95fe3a3c3368b9681d308ec0748097171903a602181e727360614699899e801b03a400641b5a19a34cc9b24071a2aa2e6a006c6f90de2010c0388a5d001a08ec1168a95147a1a647198ce715d606d4941400d80e21be4378804314e6428433688850e8a2d5c43f92771ad634cc006422da0fa1be4021823b214219b444188890fa21d541048a2b0cda1be485088830fa222243aa820910b6221411b823f04761bc43a28ab122aa05c456580bd0d5a2af48f789d70db6362a038c6f100862e5c11d86a10be22b3453b807116b646cc34f804b81aa012c6b54071836a2e42021c04300e20bbc0a4822d06ce09145cc8ac914ba34ec13e8cbb271237441b48383070a3c9c82f9151207a282c58f8be116c61964211901b00b61b0c5cb424580e2010c65d8245029201c41168a5d16060d9c56782ef008a1a9469d827d271237441b48377070a02b43c68b9f24161ed4016894900223394678424580e2010c65d8337012d08b60a48071008629cc53c80e994ba025a038c0e906ca01c40a48b3280e303a41b28043165a251403887270df2025c33592cb25e608d47508f990bce2cbc352823d03d60da4574868881d301c4021872711c229cc0a48a79012e0bb497982351f32373c53a4043808608ec038c07114560d94551407186c60d9c52640438476010c69e8a3d00e2091c53c8245049203a2038c043047628ac53b82df1a7a28f4393814f0152) (q (ReplayFast.packedGroup 6 0x36b44408e8b024a139c64a86ef0b4a0bbc074412584020104038808d003a0ffc38585f7023a4ba43558b051746053c568411da08a31143c74089823a048435185f70112010438583ff11921aec09284d10b32025e2a68096824b047435180410e160804038808d07fe2324355905d25ae406a08ec201011a01042fb82ef023a03bc1af90ff25f60da4385812481df17dc044812101de03744d786a31c220bbc38583ff228e1bbc2738e871e2603c40ac8b4d1e4e1074329411d811a1a8c17780ef024217dc0448041018a4c4c8e18bd905064bec0cf872f1b9e4ba41ed80550d0a123a078c6a3103624542d340ef8bee022406380d705021902020c5f726ba01043a8804104fa17dc18c935d1a760bbc11c823503c2062a020c201011a01c402086b325ae03bc3368fa311023a2c37c808d07fe1c2c020821b0bee1ce474886ab2096093a077c20100e201043598ba28083010404685f70e16139c1ff8ed10dde00ac54792e90cb21aac91885f70e16139c3778ed107fe4d7489a8539089a04747b74041840201c4046935d0d4a17dc077802b0e160ffc8cb92e90cb21aac35c86bb1d2244e41b485a525ae1d042a680f1008214c43478ccf252d00ae2fb92fb049e1aec015408d85da17dc1038089011a08d4102421b8bee022406380d704ee1902103c207011b080404642078bee245c9ae80ef040b08e47394201847e428c35080bf817e08dc4dc8dce83db08dc8e941eba4c64d649519184816f23fc2d28c4d06d23ab46e48db5016d07a610a898709ae49f41818008839b152429841c180e22a149638b6882cf2c948a28166836b08bc00c41a98636428c0f641a787b24e420c9cc5d0005052e8a280028187397c6be4071818601c4352909501d6220c428813705da4bcc11a814b03ce18120a5c5e71ce504fe8f6800281ef1b8c03c407180e21a5407b80c301d6220c4288137060e180438892f3066e4bd412090ed1f42182c000821b045208147048677027e1ef44078ea5026e382407588890eaa052c70587890c72381209fc0eb110621447d088890eaa1f0c09b830704960b7409f914e80e303dc06180eb1106214409b86010e22243c69e8aab25e60cdc7ca824121da156c038867715be38549868a5901ae0de41db871a80e3243c9798f950ab601c207bc0f7018603ac4408e8b0c024bcc0b28f9504820da41bd8379006224844858171866e1d0447f90d71ff505963a0833705da0e5c97a8f95065a3ff465a40bb8a9a370a054c69b27a100e62cf8d330a1a251c01c85ff015102ce0c280b31f5902e65c5902916e102de181927c811f36dc7128c2f1d263542033c0b90006023c5a0804501762a1c2c3836502e62e943a0854d016e2c44380836b05d60d243f387e90fbe1e9c65b830f034e00440a28b8707fe14c42d28066816f1c3c17692cb066e4bcc6ac8d971c62301405b8165252a34ba08bc70f25e602da05dc0bb02e22e9205dc0b90006395c5c385832136023c5a080bb066e2c44380836b174a1d042a69223042a03b456e900f06c63de205dcba50a9a388a05cc1b5136602ec58892cb25e602e47f38cdf174902ee0478b41017606a400840bba3da2e9205ac307016a0042047c0bb1366023c6b18ba4811f000c0478ba50ab21acc911854d05de32ec2318d3b27121a9413e8dd10bee3d3487083830f6a011433b84e8811f02ec08b8add17620b7c9848a8706ce000c9d3858704ce43b40478e9d00ba412484d411797622b74543836705de02ec0018a370b0e099c0478d3321362fdc5d28a630d464d4c8698010811f2b745d882df26122a1c1b38b6b015e023c14a8bb5176e0e0c7fe8e8721fd02ee5d289b3017613843a0858f1ae63c3c2a98f73022e439c107811a822f00e40638116817701140da8a87170e04ac2c5909b0326070456e83670e561ea466f854d02de02ec5f841c18b1e3dda0dacba5042a15345f8419399c6184c4bc41718b4a303a0b6c369206904fe15b82c104c1048e71d8e370abe363a074c0b11f162c12070c28100bd03467278c3902da370205ec6e912b502e6387915d016f00bc0f440a9844a0772049c5930005014e3f8883c80a3112c92c4035806a4a9a021c6a11cd2089a011c6d91add000e0a48002803b17dc8e791970d764472001c01d008617a401180c3040203ac4418851026e18047cc86070d3a0efc5668337000610bc1fa404380460074061805100860bb4979823527622e6a021c023003a030c30092f3048208a4038804280a3008c00e80c30c020144029808da5e601c42fd824080e31c349799035208a0da40924053803a008c12880c280a3008c00e86f9000626240218695018604dc17692cb00a20a2c8f0404380460074061813700062b2c07b859b0e823edc5068f0116b21f845bb401d804601c411d90a30be2014c049801d1a7a2a8c0bd92a3047e08dc96586ad03d62cba00ec00300e2009c57e801d012601c40118003004e08ec5638b8f0e16053c8aa86ab1a69007603880230c3a024c356805304761be40018c5f04922a8c00e8015047e02340214093800601c40138b90811b1a8485185a102e2289a029c023000601c411d833f00a63e8c4418027214602342d081711e3e455411b87e500061bc42728c0b08d206141c88337039205bc04988611f2e2a5434c8b0081271c9c1b18acd1596) (ReplayFast.packedGroup 6 0x3c00a8adb1a7a3e540ac927100821c4433b89cf033201c401e805502760174027927d11ca496c0e28569070a301c0478949193242bc16f8a1a802b09f4352800f0332010438889cf0cee42547d188890f86026400a801f05de374403a820d27b5005613e828705b20b94152826104ca055c1c182031c11003e00a800f006b428c8b1400f80e2003c00a80eb110a1bc469e92f3006a1a4c39886a514aa090443c8031234644ac8c681650aa616b41bd8379023500d603880151a7a4bcc00780eb110a1bc484a8035156a3e548998a5521da156c43c81dd1b96468a01ad095002a4b2c19b8d3d00821c4433b800f026e079c11e836906f60de46fe8d99006a372c3a08921000631342d2855f02e2393401b85371c620dfa01ac07101d6220c09b86f1234621840588365038208c4541400f8082003c00a86a3212a34cc19b8776801f0104007801506e6294c37880eb110634cc43f818510c21a8c84a916326e1003e3518e110d46425400a80eb11023a2c020800f00f2014c224859301ee1ba42bb85a502da0c82007c6f91a6600543888003006a47240078069145900d603880350be22e8a01ac6a3212a0054038874f1745005602086f9002a17c411d804b006a34cc43f807900ae000a01ac041002a08ec02586650d4200d402380511b9649fc0f58061160d014600a823b00961be401a80470cca000c028899f1f5a018651989bb034a02c2028c0150476012c37c8035008e199411b823f0d42428c69293470b023eb45258a33137e26ec8e481a5228a2892023ca91111a1c4a01ac6f9002a08ec0258665046e08fc2f886a1214600d401d83e1077a0434001803f008e015c3a0805106d23ccc62685a50c91014687f8d370321011e00a823f006a08dc2f890a300760f8435083bd021a00fc0a1925a807f428c11b83e100760bbc3508e07028e011c77b925b2672073201ac015047e428c01b803f008e00d201fc015007e185c085803705de0cfc020823b00963f8c44087db11061e8c332910f046e08fc2f886a1214607ac02880c901be31d422785591b962ffc011818d06d208c4626901b0c1e129c35a808100c2018c04a81fb0a2214b47a5903f02fa0c0c6cb406383b2077c00c8ad5142a04ac0d7406180c2018c1858934812b06342ac810b067e07ec0fe8f4b101e05f404a86250e92360a04ac18d05de36446cf8303247a40fa040c23114fd014637c80150476012c01f861703120bbc851906b00ea0374028800300ae0ff405d405780ae0064034d14513b2472450a405794fe4724516403f8312042c01b82ef002a08ec0578041009619948878237047e17c43508dd507ba00fc835807500d20ba469287331832239410c83870606301c02b825b19fa2fb42b4910d03ae2c7c79b407581b6038201fc04103d60efc7f188810fb6220c41488850cca1be437880c901be42ec6e5802306d208c4626901b0c1e129c35a803f01021b7c27b8ac300ea2d42040cfe311021f6c441882901024b9c77e8af88103279c0ff8cf6807f00fc5368249220d01a600a8dd507ba062485180dd00a2168c490854d224501460c6805108964d2a025c015008201a40258d3310fe069c7d1888514fa06143788d57174d012e034801500821be40258b6d14c219b48508367110622243e887550411012e0348015047617c435080410de2041404081eb012a0d9c02540958102010400a823b020a01a435086f9234e29ac5218a891f46053c08882df11061aac35789930fa220a47c2826725fa0a4c6e580a3139a000c29e90b6810301a40208015221e1a8437880951c0e3e8c0238885000201d497e4069802a08ec35080410df21bc456f8a31214222140348ab70e8a02045608e0715a5020602086f904761a845698dcb02962772034c041002a08ec43f8ad2808f0c0c473401580d200bc05b804100d21a9488786f900e21c4400a800301d229044e58a69111a011c38b8a51024e09f41778d3b0f6a257405683830cee2c7a00acfe311023a2c35280410df201c46e58081160a005444680b11a76079401440e98df201c400181b5008201a405b86f9000603a41248015111a3f8c4408e8b1112216c3e18665221e01c43888fc904c60b64037811d04fa0bbc22b938912ba02b43158677163e1ab450d411d80e2059a074c071212e2bda05bc0690d4a010437c807115062e846e58e0700062e0c8a28a1880d301a40208071174201c40348ad123922e8a036c07113b6472450d4069808201c4388887f156a01a44e78a8315b22d9c7ac406980e221fc02087110cee2ad4036910f015e19941248015060601a46858ca500e23f246b581ab051e28ba036c0410df201c454c8b0d15de290491986650d3e01b2046cfdd16c501a6895918d0aa62592020c08d01d2010417986e70dda0ffc9ee40418402023407480410bee01a438583ff23da153400e811d25d21aec9ec408983d202da034c20100e202240348fdf225501a60448201011a010455a80690316075632c801c824b43b4140867f009e248421c406984020104044808d01d249c483e91330bee0ffc8f6854d24de4ba49d3934d0d7643b433e804f03aa34943a080bb0ba20e3c03440e9811201041008071011a17dc3858ab5003a196407491a303160bbc37784e70249062e03892e081d30804038808d07fe1c2c2fb91db1212)))) (q (q (ReplayFast.packedGroup 6 0x3de43ef80110b4a0c3c0a2864a812304b4022812b0042024443f80608123049c09680e90042011409580572596009402c82df0122004433182490d5a09840c78cc08123008409680e9024e4b2c938815e80bb1a84048805d024906362ae81a114bd057e2fb80450256015c02c82df02be193403383c11d4a43da0afc5f70cb2465a07dc64d002103a60968021024e4b2c022812b00b200940748011034a022401a40e9825a008409392cb004a03a41b4836b1a7600d2074c127004204b496580250e0208ec03386b300c203a402c87411b0a04cc07d88a700fe1ce207dc3c110a61f7c4159109216e1b74187815f0089008660781270a9a08543a0818d073649f470782150b3607240f987410bca48845f3802101f6427c6a48742831b49f470780fb0e82166c10a85e5039207cc911909f17a6134462b898683170e7439980f9055200220c4c66900cd061e2af8437024630cc6bc8f891b2d05f62ac85b882f7156478d40038af6000a0bbc57d000505d6224800282db112c0014169889a000a0b3c5b50005055e2db800282a316ac001414f830e000a0a5c4ed0005051e27780028287165400141378b22000a099c58f000504be2738002817b02f4459400d8d36003208ec2d3037501f6105807c815b38fc056411ba0fa358a05dc4f1017501d606380748087010c88741118d4a4252087c69523e1043633183d2806700cc246410ba0fa1d42050c0a10e7102ee0c28583011f372c00140898022066c0714023811e022405d888b0006161c041854707a20bc401140bb804602248f680ba8047023c044810b01761384550801100ce042c05d808f01121604086811109c2043c1b48d7b0aa6334c67483cd05f6008a088c10b021a019c04780bb09c20044044855321fa334c1df89ff06c2169425e8f8f1d19043e9c38356821b01642c68068821734cc04740a3992e0042047c089011e222c0514089811234cc0c2410780aa0dac01e40b980da065c023400f801e02e205ac00f0169019e00780668143003c0504105801e305a07bc00f03e10116007804481cb003c07240eb801e30a2008c00f002103a60078c4281c3003c9d240df801e4e2a05dc00f274102de0078cbe8167003c8b640af801e25e2051c00f253502660079326812b003c61b408f801e4012044c00f2349020e00788ee8103003c4c04079801e270a038c00f16a501b60078af280d7003c55d4069801e2dc2031c00f16c901860078a6480b7003c5404059801e2a3202bc00f146901560078afa80a7003c5624051801e2b8a027c00f15ad012e0078baa8093003c5854047801e2c82020c00f155900fe0078b46807b003c5944039801e2a7201bc00f162900d60078a56804b003c523401f801e29ba00dc00f171500567aa80028027156c0f0400f803608ec00d8015001e0104038801f17422654058888d00262c1200fc01b2446003a00dc025003e01c400d8b0f003600940208071175a006c012801500e2223459f401b8036009400f8015008201c45538ad88037010400f86f921422204745866d002a01c4012800f0d320b7c4c984bd23922cf458683631f16006c2d288ff0165009600a800f214617c4013817b086e00942d08d330f9e05a422d92c11f46000c441883b046e302c2348391039205bc1098018804b003c2728025001e009c00a803506c602c201ac00f004e010456980150162007c8604025801e009c0c28041004a007c00a8035160e011c8b44035804a007c00a8035008e35aa01ac04116da04146b54025801e009c02086650cda2e9a00fc01b00821c4401a867725e60cdc012813700e2007a012c00f004a4bcc09b808924410096351800f0e22006c01a80410cee168409b80711a4a4bcc19b801f9212039c728401b9cae003a00ac00f002a009c00780150476428c00f800300361a8429d8039006e14f44ec8711033a01048e48a12803f0054007823b0eb606a200dc00f002a36b4441882900360884012401b806e005411f8041047636b44418829003e1a842f883a700e2006c85b8437077e01246008dcd1f8631d46ea938d162e124c0558c7908b2114c6588ca319a2096421481b0806f003c00a802589ca006200dc00f002a0cfc0cc90b7077e4e447d188831076084c099816f03be043c0bb87991e961e543d5800f002a0efc9c88fa31102049c69e91530f063d8402484dd024e497402086f9001e049c2ac80150d4217c41d3823b03321bc40e481c70e5e168402a8e410156067c0648c75089e04bc29b8037073e05645fd805b00364754881821e803f0054388800f0476428c2f886a1008240447fe929324be31d406e93a31d3610dc0838da3035214dc4db800302a2020c9c8853b1f46220c414883b003e088468c8212803f0054007823b2146009c7fe90110be21a8492f80dd020e3a6c6d181a9008231d42278d3d0a6e00dc012803f0031005600780410e2234f400a89cf0cee3e8c44487c3003e0b647fe8f9504ca0564037803d00960a3402c816080970c0c1c68948803f0054007803d15b641f403880410e22273c33b8d3d1f2a44cc938815900960a0c8768f0708d2013c00f8d1f00d60c24582404b801e005456d8d3d1f2a0564938803d20fa01043888677139e34a41ba801f0ab605d497b872d0e622a2c1c28303039e39244a4403d808201c40368a18803f) (q (ReplayFast.packedGroup 6 0x42d086a3002a05fc0774001823634f400b800115b6003c2fb818d0006046c72b801905de046c2fb870b0dde04bc1ff806724e200747848659001214c2007c06700221e7c02540098a763bba001c11b00c5000608d8d3d0012000c00889cf0cee2d8472880011e0609244f140098a76004c03380030022273c2f4925b268a0a340938d2911f6003a001c11b002634f400187310e5e050c84a82330d761ae405e80d3033e4e8c0be929907fe167c0a1870b00ce03dc7d38539037a490496a80df0245000e08d85f71a7a00240018015212a05fc1198e470d720844039835306aa481487d868e80e7054c1ca4009802617dc396807d001246fc1cb83992022084408193e48013002492d8013036e3bac77d40098e5a1c2c022811b002634f4033839d0012062c07f81cb039e0d4c2ae8fdf2482037c61840658d5a0042014c58322b5005e08d8013009d000e0a78002802b462400980e31dd642543998015019201cc04581c9119a23cc090825705de0d6c0148121008a410400b86e3011a01ec32285311802107420f89cf02c1005e0229041112e048400880d901361bbc16b83fd002e01940ed84868137156c01d85d3075e01ea045c73300e603648c4838b06b6246c37686e70dd6023480e868880e7036406491890026110c25884b311e60e2c1ad891b1d0900568c4801301c63bac0019095017a072c46680151bf201cc062809b01ea43ec2fe83b3075a10b4177835b06be00a434290d3247a004408e8045002f34e400080170c4a32a46aa40739dd601cc05581c305fa040200ac003002a2b6c0be401581c6425405e81c9119a072c8c48eeb002a031407c80f521fe00a444b80e31a9a0d4446681c91dd642540458113008a434c008902518ea047469c86e300024c1431081608117174c2ad8c750d1218dc3238c18802b42540718adb01b9000e0a180150116030406580cd019e000c9108cac802b050c39980e3002a05b4001817709764e5a071c28106be0d743759340802b050c05c8eeb017a072c0e488cd19c20bec01d835f002a051c0898cd502ee011407a86870e0a145c1c38328817b082c69f40b9829605a40bb40139bde060c04382ef0472004c6a240ad82ae059c6564003829e050c0014097812e02e402282ef0d5208ec18180670cd2042c13e85f712ba02b43da8677129102e6177830504fa2f3c1af811517dd017e06380db04ea017a04bd07d05de1684052823924ca08d493484cb09a603cc04b80dd12d60b24457409782fe2f3c47a8eb4812319a40ce408d81b2032406784b8810308ec037c87f00ce273c0379223010201a400885e90d5a4aa489b83690d4a038c11e80b8810301bc8558067139e01bc3a0808102663612040c0110bd200840469223002208d4040801b1c4e4aa42d291370a9a024408392f3017902461b9808900a9023626e810880df01bc4e78677015e019c008808d0dfe024404b879f0071025e00885e90e8247bc42e885b10be21444548871021a01ac3c886c70e6e4a1402940918bd2014401b8341222902360b283371f2a0de47298b171a4e05c2037c011139e019c0578e1510b21f1442787db0cee008435586ad00f2024404680370c4a02d465b81bf04c200fc03782d9035a0c0c2b4409182ca4bcc97a8337048243b4968837906f601942ff86910e6224842588096811b0144381803680bb1d04107819e8043153402e812d008a049c010808d25ba14c418283850bba103c5b1408d80420da402e812d2166024409392cb00aa07d40ac811f23160044016801a8043017409690b30122049c9658055008a0084046838d01d2041c0ad90691f6a047c8c58011221e09246f8816b183903a60108127216604b4048820f011a0e3410b805d2596011487f927120d6157427485310c92101c20683fd119616640998c1f00e243ec21c408da596049402a402180ba04b48598091024e008496580550e02007c3a080ed0bba177c1cd8071097a135c09982d900364b9434b803d020e069464186cb0022426c35586711c19017602e85bf0e8204b485980e9073602442cc85bb0e62049c96582d900e2169400d8697011a00443318872811b011404085f72606497c2d980fd228e4e8c04640e9a16604b4048805d0b3216ec09985a5024e0084965805506d2006c0168f0500222294038801f004616c41ff870b03a206e487d81ed00ce18247f6805313aa00f202ec5a5012242cc0968021024e4b2c02a801f00463494349805d06d203a401e836502a205cc7cb85650fd61b4a074c05d03f204b48598091024e02043a0925b06ea0e142a6939c80bb04b485980211a4a024400f814500ba03a41b2803c828b04b485981272596011404887410736085c2e2814521fe34a4938906b0aba0a8c0ca805305be006a0a2c741025a42cc1cd85c5024e4b2c0228091020e05140add03b16a9051609690b30122049c9658055007a0bac08382be81d304b48598091024e4b2c02a80e90b8a0e34092c30501fa02d2074c091024e04b485980212596349402e86930b4a011401180e880bb04b48598021024e4b2c022809101020bbc87f8d291f620a9c2ae887f00e2499c02e40e980aa00f408380e905d61d4c0ad8bba81d3041c8fa409181d21bd40968021024e4b2c022812b004a015c0488095006a0164175836b0e02008c34c887914c6) (ReplayFast.packedGroup 6 0x5600792cb0252000419f87c905aa036c06b80c705fe443c2fb873b0e1631f43484003a5ea4472000c003000221fc0584001802a005c0008019004e02c200cc00f0002010400682df008e019c07083c1021e12f49dd80b0802f005437a800f001a000c01a80411c66011a001c00f0005005600780030079004e0c28013242e008a009c023030a009c037801300ca01c2009c1850046009c0378583027d003e00781110476019c1768337001a1c3c00a92d30021003e11c8235001e015400c86a500e600249118081003e023c641803d05de434a007c021001e0bac006823b00ce19a411a828700121c040d2836b00221a9401580bb00260f04054805d1daa213c42b88590d621abc01b83651d161f6c40e87c5086e3c14977830f08ca119c0f184c10d8607dc13287691185004e00681a5002217dc088833f047201cc00b8009049a1b9c4dc83fb0cae1aac014922300c5003e010800d046a08e400b800f008e0bbc00986a521a60222007c00d0476019c334800f0152213c4258e8b10a200843808d5d0022006c69d827d0d4a0da4050400f8152215c41683c1001d0086006823b00ce19a400b806d078202a442b882d0092003e010800f010100a601180612646011a00dc07f114a058c058401780e61aa4006801b086e00a443f823b00ce00cc00b82a10d1e17dc008802f2599005e00d8437005200b400b84bd0066003435480370476019c43f800909120efc0178739114a214404f4033846a0034088823b00ce1aa496592f305da08f41bd836900664b3401d80110232030a016c11110fe08d435486f70dfe00442fb802d25964bcc11e837b0e0a00cc01d402d8e02012200bc00d0d52006c21b8037002e08ec43f8029004600240c4802d211900de35586ad014500be024836b016100b6058836500b5006e00d80298476019c00680290bee042a014c0111bee4b3200dc02d0d52006c0478093002e08d4011811102ea00a408280b1001a00241b2836b00ad00b6354801b0126003400b8235010600d40ba8029004a0694008821b008500a619b92f3047a37f4016401b802e00a400d86b300b500a604b800c803721fc00c801b06ca02c200dc009005205cc05840178d524d6c05280170c6a021c55c8330801b006c006802f00b202641b28235007e0bbc69e803700960114095805f049e0c0c11c823b00a200444e786770301014617793b080970034017809900b20d9401f8d3d006e0bbc11a807924b602d411c805100764a5408c8cd900950146006802f00b20d9401f8d3d006e02d41779204805f0034000803f06c60144911804a802f0e44620400d809621fc0064015a5e601aa006c01b00d2162437a8009113220b400686a5009601a400d8021011e08ec26e8016801b006c03485890dea0024028800d00ea004435085f10e561d640178059002a035401f83bf196e37540f78036805f00bc00640758d4201e411f80be801b006c37a800900d2162444c882d10fa215403380b70c1613cc0068021012101ce11d909a80d70bb497540658b0a04fa02bc70100ae0194450405d8e021ce44528851047602a403340578e02224c45087e30d560d1c1338e7e801300240598009047602ba021c19302a2055c04989af02ea064c04e80ac8013002443f804a805f009c025400980121a6401740098d2a0022016c0b902ee051c01d401d82f6072a00bc14d00cd003e098813e800700040058003002a0dcc0088065002e198c007836705be04e410e8024801f002c00180150022005c331800f06e60194177807518d6015c01c8249005a0da4022835b1a5204ac00e806f009d007611f8fe71a16343430b938d162e1a1468280a71802348c03540178016000c0088373002a019437f82ef0046005c02b8053007200b41b4804506b604ac0b7801d005f1a4c0598e11009d007612486f50cc6313c04288791132217441587a70c5618bc0d986db219613f200bc00b000600441b980150046005c53182490dea015200bc00b00060054008837300ca0bbc635802314c60b7c5de89f11785005617780110046006c028805901321bd40e9806700ea1a8454f8267063e01a4708804a80070bbc00185ef18e2451c097801505de1a840ae40038016426c177870b20fa008c2fb91470dde04bc1ff8015268a0a0c1408dcf1a7a063497d891925d219643558003009e016c601804a80071c2c17785f70dde4814005805d10fe24843258e47269a01dc001401585de005a007c01f06ce014a005c01500160f54037801d0a92003c26f863e801700742a4800f09be18fc00a802f1a6602cc2a480110016019c4e78f030046010c04c879f009d010e03385e91da500762a487a5026e137c90988b111ce00bc00a800f003a1c2c904401d80ce1bcc01183df077e34cc0598011139e34b47ca812910aa47ac43e90ed012a005e5e78bef06bd00562aa870709be00540a0802f210d00562a588b10aaa1c1c26f802f2411003e0058116801308ec03340038a42143c216400180021a84910804b0012000400180430cc603ea004c0010006010c00488710f82005c16f922104c219340724009802e000466086ad01f5000e8c482f5001247840014009830642540aa80008007060c84a89290003046c00085a10d46005484a817f0306000c1778075135e03c440d83551a8d000e08d80131a7a))) (q (ReplayFast.packedGroup 4 0x29240364015801a000419f800f00060254009800700ce09ac3f18179114a1f7438082eb06d6058c1a386ab04ce0c341218018800f001c0f68010800f003435680168007003400180072596007c35586ad0022013400d40078006395481e8001067e003c006813b026a3ea47de8ec11dce156c0638007003e0e0435586ad0736004439691cf0666006a003c3372496034c00e812e800701140078003027604d400a80070062428c77d40078e1e0bb419b819900020cfc007800d0ab644f42e98e7300ce40d497a90ed01ce04bc969837b06f204f40088a3f02f62fac74180c904223bd482992d501a2061c0034015800604ec006800f003e1aac3568011237a411400d400380020cfc007800d2596007c35586ad00220ffc385801b1192000c3968fa480074b2c00f86ab001a1ab4008801b237a003c00a8002803f005c0088001067e0034007800903aa007c07580390e0231cc25e93bb009d007e000833f001a004c1b18cc114e221b437a86cf1d16041c39c401780020034009800f002d00569658001001a004c00780150d561aec00880178cc6069401c805506c61bd45384015802a4b2c000833f001a00641678fd51d5a006c00b8010803717dc97440199f0a0004006801b0bee006200dc001001a3e149748019802201bc00bc1a50091) (q (ReplayFast.packedGroup 2 0x437a8bc900a64e3470b82df178900060068007066e005400280110d5a1bfc17692f32596000419f800f00060254009800911420da475f8930802b001c1768337001e000c8e2400780020cfc0078003012a00340098009000e019c84d8179034621bc3eb80150072009463682911c6619a476986ab04ce) (ReplayFast.packedGroup 0 0x1490016003c0068007066e005400280110d5a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38748 : (runProg 6 (evenMask 217) (s38748,get4 s38748 0) p38748).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h48 h63 h64 h76 h82 h84 h90 h94 h96 h100 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38748 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z780 u48 48),(R Z4857 u76 76),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u107 Z1805 107),Z6760,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2560,(R Z7633 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3858,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1064 117),(R Z5040 u48 48),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1965,Z6912,Z1965,Z1965⟩,(R u117 Z2757 117)⟩,⟨⟨(R u71 Z367 71),(R Z4226 u48 48),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5485 u120 120),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2171,Z7096,Z2171,Z2171⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z629,Z4584,Z629,Z629⟩,⟨(R Z1605 u127 127),(R Z5772 u48 48),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2348,(R Z7322 u28 28),Z2348,Z2348⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3690,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z827 1),(R (R Z4901 u76 76) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1860 100),Z6814,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2620,Z7703,Z2620,Z2620⟩⟩,⟨⟨Z291,Z3880,Z291,Z291⟩,⟨(R u82 Z1108 82),Z5225,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u7 Z1993 7),Z6965,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u117 Z2803 117) 126)⟩,⟨⟨(R u65 Z430 65),Z4338,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1378,Z5540,Z1378,Z1378⟩,⟨(R u107 Z2226 107),Z7147,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3120 u122 122)⟩,⟨⟨Z657,(R Z4666 u48 48),Z657,Z657⟩,⟨(R u1 Z1663 1),(R Z5838 u48 48),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2394 126),Z7383,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3750,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u82 Z913 82) u84 84),Z4960,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1899,Z6852,Z1899,Z1899⟩,⟨Z2649,(R Z7750 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4024 u48 48) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),Z5272,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2046,Z7003,Z2046,Z2046⟩,Z2885⟩,⟨⟨(R u90 Z486 90),Z4380,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1455,Z5575,Z1455,Z1455⟩,⟨(R (R Z2266 u36 36) u43 43),Z7200,(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨Z691,(R Z4723 u120 120),Z691,Z691⟩,⟨Z1729,Z6441,Z1729,Z1729⟩,⟨Z2485,(R Z7450 u28 28),Z2485,Z2485⟩,Z3510⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3789,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u28 28),Z5007,(R (R u20 (R Z992 u18 18) 20) u28 28),(R (R u20 (R Z992 u18 18) 20) u28 28)⟩,⟨Z1940,Z6889,Z1940,Z1940⟩,⟨Z2671,Z7804,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z335 7),Z4092,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u20 Z1201 20),Z5305,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u121 Z2115 121),Z7049,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨Z551,(R Z4528 u48 48),Z551,Z551⟩,⟨(R Z1499 u125 125),(R Z5733 u48 48),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2313,Z7261,Z2313,Z2313⟩,Z3353⟩,⟨⟨(R u7 Z722 7),(R Z4799 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1754 100),Z6737,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2504,(R Z7590 u28 28),Z2504,Z2504⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3645,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z784 u32 32) u48 48),(R (R Z4876 u48 48) u76 76),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R u100 Z1848 100),Z6773,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2585 u18 18),(R Z7650 u28 28),(R Z2585 u18 18),(R Z2585 u18 18)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3862,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,(R Z5048 u120 120),Z1079,Z1079⟩,⟨Z1972,Z6923,Z1972,Z1972⟩,(R (R u117 Z2766 117) u125 125)⟩,⟨⟨Z386,Z4232,Z386,Z386⟩,⟨Z1358,(R (R Z5491 u48 48) u120 120),Z1358,Z1358⟩,⟨(R Z2186 u122 122),Z7103,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u121 Z3048 121)⟩,⟨⟨Z637,Z4632,Z637,Z637⟩,⟨(R u96 Z1640 96),Z5781,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u62 Z2365 62),Z7337,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3708,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 (R u65 Z847 65) 82),Z4927,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u100 Z1864 100),Z6830,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2634,Z7718,Z2634,Z2634⟩⟩,⟨⟨Z295,Z3884,Z295,Z295⟩,⟨Z1118,Z5230,Z1118,Z1118⟩,⟨(R u71 Z2007 71),Z6974,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z2818 126)⟩,⟨⟨Z447,Z4346,Z447,Z447⟩,⟨Z1385,Z5549,Z1385,Z1385⟩,⟨(R u107 Z2233 107),Z7162,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u62 Z3193 62)⟩,⟨⟨Z667,Z4676,Z667,Z667⟩,⟨(R u1 Z1675 1),(R Z5845 u48 48),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2423 u43 43) u48 48),(R Z7413 u28 28),(R (R Z2423 u43 43) u48 48),(R (R Z2423 u43 43) u48 48)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z926 20),Z4968,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u117 Z1905 117),Z6863,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2658,(R Z7755 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z322 71),(R Z4030 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),Z5286,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2056 u36 36) u48 48),Z7023,(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,(R Z2900 u64 64)⟩,⟨⟨Z499,(R Z4394 u48 48),Z499,Z499⟩,⟨(R Z1470 u61 61),Z5709,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u107 (R u100 Z2270 100) 107),Z7225,(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,Z3322⟩,⟨⟨(R Z701 u94 94),(R (R Z4744 u48 48) u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1738 u36 36),(R Z6565 u28 28),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2489,Z7468,Z2489,Z2489⟩,Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3823,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1025,Z5015,Z1025,Z1025⟩,⟨Z1950,Z6893,Z1950,Z1950⟩,⟨(R u20 Z2679 20),Z7820,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4111 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5454,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7058 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u121 Z2961 121)⟩,⟨⟨Z559,(R Z4544 u120 120),Z559,Z559⟩,⟨Z1553,(R Z5740 u120 120),Z1553,Z1553⟩,⟨Z2323,Z7278,Z2323,Z2323⟩,Z3373⟩,⟨⟨(R u71 Z736 71),(R Z4811 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1763,Z6743,Z1763,Z1763⟩,⟨(R u57 Z2509 57),(R Z7594 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3661,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u96 Z798 96),(R (R Z4883 u48 48) u76 76),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u100 Z1852 100),(R Z6783 u28 28),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u82 Z2596 82),Z7667,(R u82 Z2596 82),(R u82 Z2596 82)⟩⟩,⟨⟨Z268,Z3868,Z268,Z268⟩,⟨(R Z1098 u18 18),Z5211,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z1976,Z6934,Z1976,Z1976⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨(R u1 Z398 1),Z4247,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1365 u28 28),Z5497,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2217 107),Z7122,(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3071⟩,⟨⟨Z647,Z4644,Z647,Z647⟩,⟨(R u96 Z1651 96),(R (R Z5820 u48 48) u120 120),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u126 Z2380 126),(R Z7355 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3726,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),Z4932,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1868 100),(R Z6840 u28 28),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2640,Z7729,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z304 7),Z3955,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),Z5260,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),Z6987,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u63 Z2834 63)⟩,⟨⟨Z462,Z4351,Z462,Z462⟩,⟨Z1390,(R Z5563 u120 120),Z1390,Z1390⟩,⟨(R u107 Z2237 107),Z7179,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u126 Z3207 126)⟩,⟨⟨Z676,Z4687,Z676,Z676⟩,⟨(R u65 Z1695 65),(R Z5860 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u107 Z2432 107),Z7421,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3776,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z966 u84 84),Z4973,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1924,Z6871,Z1924,Z1924⟩,⟨Z2662,(R Z7764 u28 28),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z327 71),(R Z4042 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),(R Z5292 u48 48),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u100 Z2067 100),Z7027,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u57 Z2935 57)⟩,⟨⟨(R Z519 u43 43),Z4400,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1484,(R Z5714 u120 120),Z1484,Z1484⟩,⟨(R u107 (R u100 Z2276 100) 107),Z7246,(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,Z3328⟩,⟨⟨Z705,(R Z4749 u76 76),Z705,Z705⟩,⟨Z1743,Z6720,Z1743,Z1743⟩,⟨Z2495,Z7478,Z2495,Z2495⟩,Z3528⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3828,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R Z1047 u53 53),(R Z5029 u48 48),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1954,Z6897,Z1954,Z1954⟩,⟨(R u100 Z2695 100),Z7837,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u7 Z343 7),Z4194,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5461 u120 120),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2136,Z7070,Z2136,Z2136⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z602,Z4560,Z602,Z602⟩,⟨(R Z1574 u32 32),(R Z5750 u120 120),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2334,Z7282,Z2334,Z2334⟩,Z3380⟩,⟨⟨(R u71 Z745 71),(R (R Z4819 u48 48) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1789 u36 36) u43 43),Z6749,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7601,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3670,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z806 u76 76),(R Z4889 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u100 Z1856 100),Z6791,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u82 Z2605 82),(R Z7691 u28 28),(R u82 Z2605 82),(R u82 Z2605 82)⟩⟩,⟨⟨Z287,Z3876,Z287,Z287⟩,⟨(R Z1102 u18 18),Z5216,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u7 Z1986 7),Z6942,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 Z2787 62)⟩,⟨⟨(R u65 Z422 65),Z4326,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1372,Z5534,Z1372,Z1372⟩,⟨(R u107 Z2222 107),(R Z7133 u28 28),(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨Z652,(R Z4655 u48 48),Z652,Z652⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5826,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R u126 Z2388 126),(R Z7360 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3733,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u90 (R u82 Z907 82) 90),Z4955,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1876,(R Z6845 u28 28),Z1876,Z1876⟩,⟨Z2645,(R Z7743 u28 28),Z2645,Z2645⟩⟩,⟨⟨(R u7 Z314 7),(R Z3996 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),(R Z5265 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),(R Z6995 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u117 Z2863 117)⟩,⟨⟨(R u90 Z476 90),(R Z4360 u120 120),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u90 Z1424 90),(R (R Z5569 u48 48) u120 120),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u107 Z2241 107),(R Z7192 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z680,Z4702,Z680,Z680⟩,⟨(R u65 Z1703 65),Z6245,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2451 u127 127),(R Z7445 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3503⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3783,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u20 Z976 20),Z5002,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1931,Z6884,Z1931,Z1931⟩,⟨Z2666,Z7782,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z331 71),Z4064,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,Z5298,Z1182,Z1182⟩,⟨(R Z2080 u120 120),(R Z7043 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u57 Z2941 57)⟩,⟨⟨(R Z540 u76 76),Z4415,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5727,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2295,(R Z7253 u28 28),Z2295,Z2295⟩,Z3339⟩,⟨⟨(R u7 Z714 7),(R (R Z4777 u48 48) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1750 100),Z6729,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2500,Z7579,Z2500,Z2500⟩,Z3546⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3833,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1054,Z5034,Z1054,Z1054⟩,⟨Z1959,Z6901,Z1959,Z1959⟩,⟨(R u117 Z2746 117),Z7844,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z363 71),Z4215,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),(R Z5470 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2159,Z7076,Z2159,Z2159⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z621,Z4571,Z621,Z621⟩,⟨(R u96 Z1584 96),Z5766,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R Z2344 u125 125),(R Z7297 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3386⟩,⟨⟨(R u71 Z751 71),(R Z4824 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u107 (R u100 Z1793 100) 107),Z6755,(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,⟨(R u121 Z2547 121),Z7618,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z781 u32 32) u48 48),(R (R Z4861 u48 48) u76 76),(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨(R u100 Z1845 100),Z6762,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2581,Z7637,Z2581,Z2581⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3859,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1067 117),Z5042,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1966,Z6919,Z1966,Z1966⟩,(R u117 Z2758 117)⟩,⟨⟨(R u71 Z368 71),(R Z4227 u48 48),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5486,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2177,(R Z7097 u28 28),Z2177,Z2177⟩,(R u57 Z3033 57)⟩,⟨⟨Z631,(R Z4624 u48 48),Z631,Z631⟩,⟨(R u96 Z1637 96),Z5774,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u62 Z2354 62),Z7324,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3691,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u82 (R u65 Z840 65) 82),Z4922,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u100 Z1861 100),Z6816,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2623,Z7706,Z2623,Z2623⟩⟩,⟨⟨Z292,Z3881,Z292,Z292⟩,⟨(R u82 Z1109 82),Z5227,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u7 Z1995 7),Z6966,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u117 Z2806 117) 126)⟩,⟨⟨(R u65 Z431 65),Z4340,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1379,(R Z5544 u48 48),Z1379,Z1379⟩,⟨(R u107 Z2228 107),Z7158,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3123 u122 122)⟩,⟨⟨Z660,(R Z4667 u48 48),Z660,Z660⟩,⟨(R u1 Z1666 1),(R (R Z5840 u48 48) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2396,Z7386,Z2396,Z2396⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3752,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,Z4961,Z917,Z917⟩,⟨(R u117 Z1900 117),Z6854,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2652,(R Z7752 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z319 71),(R Z4025 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R Z5274 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2052 u36 36) u48 48),Z7010,(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,Z2888⟩,⟨⟨(R Z488 u76 76),Z4384,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1461,(R Z5578 u120 120),Z1461,Z1461⟩,⟨(R (R (R Z2267 u36 36) u43 43) u48 48),(R Z7217 u28 28),(R (R (R Z2267 u36 36) u43 43) u48 48),(R (R (R Z2267 u36 36) u43 43) u48 48)⟩,Z3319⟩,⟨⟨Z693,(R Z4724 u120 120),Z693,Z693⟩,⟨(R Z1734 u36 36),Z6445,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2486,(R Z7451 u28 28),Z2486,Z2486⟩,Z3512⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3792,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u20 (R Z994 u18 18) 20) u28 28),(R Z5009 u120 120),(R (R u20 (R Z994 u18 18) 20) u28 28),(R (R u20 (R Z994 u18 18) 20) u28 28)⟩,⟨Z1942,Z6890,Z1942,Z1942⟩,⟨(R u20 Z2673 20),Z7806,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4096 u48 48),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1206 u32 32),(R Z5310 u120 120),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2117 121),Z7051,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2955 121)⟩,⟨⟨Z553,Z4532,Z553,Z553⟩,⟨(R u62 Z1509 62),(R (R Z5735 u48 48) u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2316 u61 61),Z7266,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3355⟩,⟨⟨(R u7 Z723 7),(R (R Z4806 u48 48) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1755,(R Z6738 u28 28),Z1755,Z1755⟩,⟨Z2505,(R Z7591 u28 28),Z2505,Z2505⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3647,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u96 Z787 96),(R Z4877 u76 76),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u100 Z1849 100),Z6775,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2586 u18 18),(R Z7651 u28 28),(R Z2586 u18 18),(R Z2586 u18 18)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3863,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1084,Z5049,Z1084,Z1084⟩,⟨Z1973,Z6924,Z1973,Z1973⟩,(R (R u117 Z2767 117) u125 125)⟩,⟨⟨Z387,Z4235,Z387,Z387⟩,⟨(R Z1362 u28 28),(R Z5492 u48 48),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2187 u122 122),Z7105,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z641,(R Z4639 u120 120),Z641,Z641⟩,⟨(R u96 Z1642 96),(R Z5786 u120 120),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u62 Z2367 62),(R Z7343 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3710,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),Z4929,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1865 100),Z6833,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2635,Z7719,Z2635,Z2635⟩⟩,⟨⟨Z296,Z3886,Z296,Z296⟩,⟨(R u82 Z1121 82),(R Z5232 u120 120),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u71 Z2010 71),Z6976,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2825⟩,⟨⟨Z453,Z4347,Z453,Z453⟩,⟨Z1386,(R Z5559 u48 48),Z1386,Z1386⟩,⟨(R u107 Z2234 107),Z7168,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨Z669,(R Z4683 u120 120),Z669,Z669⟩,⟨(R u65 Z1689 65),(R (R Z5850 u48 48) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2428 107),Z7416,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3757,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z943,Z4969,Z943,Z943⟩,⟨(R u117 Z1911 117),Z6865,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2659,(R Z7756 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z324 71),(R Z4031 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),Z5287,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u100 Z2057 100),Z7024,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R Z2902 u64 64)⟩,⟨⟨Z514,(R Z4395 u48 48),Z514,Z514⟩,⟨(R Z1471 u61 61),(R Z5710 u48 48),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u107 Z2271 107),Z7232,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3323⟩,⟨⟨(R Z702 u94 94),(R Z4745 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u100 Z1739 100),Z6577,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2490,Z7474,Z2490,Z2490⟩,Z3521⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3824,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1028,Z5016,Z1028,Z1028⟩,⟨Z1951,Z6894,Z1951,Z1951⟩,⟨(R u20 Z2681 20),Z7822,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4112 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1248 57),Z5456,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7059,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u121 Z2962 121)⟩,⟨⟨Z561,Z4546,Z561,Z561⟩,⟨(R u63 Z1566 63),Z5741,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2325,Z7279,Z2325,Z2325⟩,Z3375⟩,⟨⟨(R u71 Z739 71),(R Z4815 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1765,Z6744,Z1765,Z1765⟩,⟨(R u57 Z2521 57),(R Z7595 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3663,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z799,(R (R Z4884 u48 48) u76 76),Z799,Z799⟩,⟨(R u100 Z1853 100),Z6787,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2598,Z7673,Z2598,Z2598⟩⟩,⟨⟨Z269,Z3873,Z269,Z269⟩,⟨(R Z1099 u18 18),Z5212,(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨Z1977,(R Z6936 u28 28),Z1977,Z1977⟩,Z2772⟩,⟨⟨(R u65 Z415 65),Z4248,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1366 u28 28),Z5501,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u107 Z2219 107),Z7124,(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R Z3092 u64 64)⟩,⟨⟨Z649,(R Z4650 u48 48),Z649,Z649⟩,⟨(R u96 Z1652 96),(R Z5821 u48 48),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u126 Z2382 126),(R Z7356 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3727,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),(R Z4934 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1869 100),(R Z6841 u28 28),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2642,(R Z7735 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u7 Z305 7),(R Z3984 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),(R Z5261 u48 48),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),Z6990,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u63 Z2842 63)⟩,⟨⟨(R Z464 u26 26),Z4352,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1391,Z5564,Z1391,Z1391⟩,⟨(R u107 Z2238 107),Z7182,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨Z677,Z4688,Z677,Z677⟩,⟨(R u65 Z1698 65),(R Z5866 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2434 107),Z7428,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3778,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z967 u84 84),Z4974,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1925,Z6872,Z1925,Z1925⟩,⟨Z2663,(R Z7768 u28 28),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z328 71),(R Z4044 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),(R Z5293 u48 48),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z2069 100),Z7037,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u57 Z2936 57)⟩,⟨⟨(R u107 Z532 107),Z4403,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1485,Z5715,Z1485,Z1485⟩,⟨(R u100 Z2279 100),(R Z7249 u28 28),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3333⟩,⟨⟨(R u7 Z707 7),(R Z4770 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1744,Z6723,Z1744,Z1744⟩,⟨Z2497,(R Z7568 u28 28),Z2497,Z2497⟩,Z3530⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3829,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z1049 u53 53),Z5030,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1955,Z6898,Z1955,Z1955⟩,⟨(R u100 Z2700 100),Z7838,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u7 Z344 7),Z4196,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5462,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2145,Z7071,Z2145,Z2145⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z609,(R Z4564 u48 48),Z609,Z609⟩,⟨(R u96 Z1580 96),(R Z5761 u48 48),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2336,Z7288,Z2336,Z2336⟩,Z3382⟩,⟨⟨(R u71 Z746 71),(R Z4820 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1790 u36 36) u43 43),Z6751,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R u121 Z2541 121),Z7603,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3672,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,(R (R Z4891 u76 76) u120 120),Z811,Z811⟩,⟨(R u100 Z1857 100),(R Z6808 u28 28),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2607 u122 122),(R Z7695 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z288,Z3877,Z288,Z288⟩,⟨(R u82 Z1103 82),(R Z5219 u120 120),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u7 Z1987 7),Z6944,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 Z2789 62)⟩,⟨⟨(R u65 Z424 65),Z4328,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1373,(R Z5535 u48 48),Z1373,Z1373⟩,⟨(R u107 Z2223 107),Z7139,(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3117⟩,⟨⟨Z653,(R (R Z4662 u48 48) u120 120),Z653,Z653⟩,⟨(R u96 (R Z1656 u94 94) 96),(R Z5829 u120 120),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R u126 Z2390 126),Z7364,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 (R u82 Z908 82) 90),Z4956,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1893,(R Z6846 u28 28),Z1893,Z1893⟩,⟨Z2646,(R Z7745 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u7 Z315 7),(R Z4020 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),Z5266,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),(R Z6996 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u117 Z2864 117)⟩,⟨⟨(R u90 Z483 90),Z4362,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u96 Z1427 96),(R Z5570 u48 48),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2242,Z7196,Z2242,Z2242⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z683,Z4703,Z683,Z683⟩,⟨(R u65 Z1704 65),Z6313,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2481,(R Z7446 u28 28),Z2481,Z2481⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3784,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z977 20),Z5004,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1935,Z6885,Z1935,Z1935⟩,⟨Z2667,Z7783,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z332 71),Z4068,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u20 Z1183 20),(R Z5300 u120 120),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2083,Z7044,Z2083,Z2083⟩,(R u57 Z2945 57)⟩,⟨⟨Z547,Z4416,Z547,Z547⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5729 u120 120),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2299,(R Z7255 u28 28),Z2299,Z2299⟩,Z3341⟩,⟨⟨(R u7 Z716 7),(R Z4778 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1751 100),Z6731,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2501,Z7582,Z2501,Z2501⟩,Z3572⟩⟩,⟨⟨⟨Z194,Z3837,Z194,Z194⟩,⟨(R u117 Z1056 117),(R Z5036 u48 48),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1960,Z6902,Z1960,Z1960⟩,⟨(R u117 Z2748 117),Z7845,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z364 71),Z4216,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1279 121),Z5471,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2160,Z7077,Z2160,Z2160⟩,(R u57 Z3020 57)⟩,⟨⟨Z623,(R Z4578 u120 120),Z623,Z623⟩,⟨(R u96 Z1585 96),(R Z5768 u48 48),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R Z2345 u125 125),Z7298,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3388⟩,⟨⟨Z754,(R (R Z4852 u48 48) u76 76),Z754,Z754⟩,⟨(R u100 Z1794 100),Z6757,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u121 Z2548 121),Z7619,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z782 u32 32) u48 48),(R Z4862 u76 76),(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨(R u100 Z1846 100),(R Z6769 u28 28),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2582 u18 18),(R Z7645 u28 28),(R Z2582 u18 18),(R Z2582 u18 18)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3860,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1070,(R Z5044 u120 120),Z1070,Z1070⟩,⟨Z1969,Z6920,Z1969,Z1969⟩,(R u117 Z2761 117)⟩,⟨⟨(R u71 Z369 71),(R Z4228 u48 48),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5488 u48 48),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2183 u122 122),Z7099,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u121 Z3046 121)⟩,⟨⟨Z632,Z4628,Z632,Z632⟩,⟨(R u96 Z1638 96),(R Z5776 u120 120),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u62 Z2356 62),Z7326,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3692,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 (R u65 Z843 65) 82),Z4923,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u100 Z1862 100),Z6823,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2632,Z7710,Z2632,Z2632⟩⟩,⟨⟨Z293,Z3882,Z293,Z293⟩,⟨(R u82 Z1114 82),(R Z5228 u48 48),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u7 Z1996 7),Z6969,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨Z436,(R Z4342 u48 48),Z436,Z436⟩,⟨Z1381,Z5545,Z1381,Z1381⟩,⟨(R u107 Z2230 107),Z7160,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u62 Z3191 62)⟩,⟨⟨Z663,(R Z4668 u48 48),Z663,Z663⟩,⟨(R u1 Z1672 1),(R Z5841 u48 48),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2401,Z7387,Z2401,Z2401⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3753,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z922 20),(R Z4963 u120 120),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1902,Z6857,Z1902,Z1902⟩,⟨Z2655,(R Z7753 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z320 71),(R Z4026 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),Z5275,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2053 u36 36),Z7016,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2897⟩,⟨⟨Z493,Z4392,Z493,Z493⟩,⟨Z1464,Z5579,Z1464,Z1464⟩,⟨(R (R Z2268 u36 36) u48 48),Z7221,(R (R Z2268 u36 36) u48 48),(R (R Z2268 u36 36) u48 48)⟩,Z3320⟩,⟨⟨Z696,(R Z4734 u76 76),Z696,Z696⟩,⟨(R Z1735 u36 36),(R Z6493 u28 28),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2487,(R Z7452 u28 28),Z2487,Z2487⟩,Z3515⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3818,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u28 28),Z5010,(R (R u20 (R Z996 u18 18) 20) u28 28),(R (R u20 (R Z996 u18 18) 20) u28 28)⟩,⟨Z1945,(R Z6891 u28 28),Z1945,Z1945⟩,⟨(R u20 Z2675 20),Z7818,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u7 Z337 7),Z4100,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u96 Z1210 96),Z5421,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2119 121),Z7055,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2956 121)⟩,⟨⟨Z555,Z4535,Z555,Z555⟩,⟨(R u62 Z1510 62),(R Z5736 u48 48),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2318 u61 61),Z7267,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3359⟩,⟨⟨(R u7 Z725 7),(R Z4807 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1756,Z6739,Z1756,Z1756⟩,⟨Z2506,(R Z7592 u28 28),Z2506,Z2506⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3649,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z788,(R Z4878 u76 76),Z788,Z788⟩,⟨(R u100 Z1850 100),Z6780,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u82 Z2590 82),Z7654,(R u82 Z2590 82),(R u82 Z2590 82)⟩⟩,⟨⟨Z247,Z3864,Z247,Z247⟩,⟨Z1086,(R Z5054 u120 120),Z1086,Z1086⟩,⟨Z1974,Z6926,Z1974,Z1974⟩,(R (R u117 Z2769 117) u125 125)⟩,⟨⟨(R u1 Z389 1),(R Z4243 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1363 u28 28),Z5494,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2188 u122 122),Z7106,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u121 Z3059 121)⟩,⟨⟨Z644,(R Z4640 u120 120),Z644,Z644⟩,⟨(R u96 Z1649 96),(R Z5817 u48 48),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u62 Z2368 62),Z7347,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3713,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),(R Z4930 u48 48),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1866 100),Z6835,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2637,Z7723,Z2637,Z2637⟩⟩,⟨⟨Z297,Z3898,Z297,Z297⟩,⟨(R Z1126 u94 94),Z5233,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2012 71),(R Z6982 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u63 Z2830 63)⟩,⟨⟨Z458,Z4348,Z458,Z458⟩,⟨Z1388,Z5560,Z1388,Z1388⟩,⟨(R u107 Z2235 107),Z7173,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u126 Z3201 126)⟩,⟨⟨Z670,(R Z4684 u120 120),Z670,Z670⟩,⟨(R u65 Z1692 65),(R Z5854 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2429,Z7417,Z2429,Z2429⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z958,Z4971,Z958,Z958⟩,⟨(R u117 Z1914 117),Z6869,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2660,(R Z7757 u28 28),Z2660,Z2660⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4037 u76 76) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),(R Z5289 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2058,Z7025,Z2058,Z2058⟩,(R Z2904 u64 64)⟩,⟨⟨(R Z515 u43 43),(R Z4396 u48 48),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1472 u61 61),Z5711,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u107 (R u100 Z2273 100) 107),Z7242,(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,Z3324⟩,⟨⟨(R Z703 u94 94),(R Z4746 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1740 100),Z6713,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2491,Z7475,Z2491,Z2491⟩,Z3522⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3826,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1044,(R Z5018 u120 120),Z1044,Z1044⟩,⟨Z1952,Z6895,Z1952,Z1952⟩,⟨(R u20 Z2684 20),Z7833,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u7 Z341 7),Z4115,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5457 u48 48),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 Z2126 121),Z7062,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2963 121)⟩,⟨⟨Z564,Z4547,Z564,Z564⟩,⟨(R u63 Z1569 63),(R Z5744 u120 120),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2330,Z7280,Z2330,Z2330⟩,Z3376⟩,⟨⟨(R u71 Z740 71),(R Z4816 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1787 u36 36) u43 43),Z6746,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R u57 Z2522 57),(R Z7596 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3665,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u96 Z800 96),(R (R (R Z4886 u48 48) u76 76) u120 120),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u100 Z1854 100),Z6788,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u82 Z2599 82),Z7674,(R u82 Z2599 82),(R u82 Z2599 82)⟩⟩,⟨⟨Z270,Z3874,Z270,Z270⟩,⟨Z1100,Z5214,Z1100,Z1100⟩,⟨(R u7 Z1981 7),Z6937,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 Z2783 62)⟩,⟨⟨(R u65 Z418 65),Z4314,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1369,(R Z5506 u120 120),Z1369,Z1369⟩,⟨(R u107 Z2220 107),Z7126,(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨Z650,(R Z4652 u48 48),Z650,Z650⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5823,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u126 Z2384 126),(R Z7357 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3729,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 (R u82 Z895 82) 90),Z4935,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R u100 Z1870 100),(R Z6842 u28 28),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2643,(R Z7739 u28 28),Z2643,Z2643⟩⟩,⟨⟨(R u7 Z306 7),(R Z3990 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),Z5262,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),(R Z6992 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u63 Z2843 63)⟩,⟨⟨(R u90 Z472 90),(R Z4357 u120 120),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1392,(R Z5566 u48 48),Z1392,Z1392⟩,⟨(R u107 Z2239 107),Z7184,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u63 Z3231 63)⟩,⟨⟨Z678,(R Z4699 u120 120),Z678,Z678⟩,⟨(R u65 Z1700 65),Z6057,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u107 Z2438 107),Z7438,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3500⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3780,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z968 u84 84),(R Z4976 u120 120),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1928,Z6873,Z1928,Z1928⟩,⟨Z2664,Z7770,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z329 71),Z4056,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),(R (R Z5295 u48 48) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2071,Z7038,Z2071,Z2071⟩,(R u57 Z2939 57)⟩,⟨⟨(R u107 Z535 107),(R Z4411 u120 120),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1487,(R Z5725 u48 48),Z1487,Z1487⟩,⟨(R u100 Z2282 100),(R Z7250 u28 28),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3335⟩,⟨⟨(R u7 Z710 7),(R Z4773 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1746,Z6725,Z1746,Z1746⟩,⟨Z2498,Z7572,Z2498,Z2498⟩,Z3531⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3830,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1051,Z5031,Z1051,Z1051⟩,⟨Z1956,Z6899,Z1956,Z1956⟩,⟨(R u100 Z2706 100),Z7839,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u71 Z361 71),Z4200,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1274 121),(R Z5466 u48 48),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2151,(R Z7072 u28 28),Z2151,Z2151⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z615,Z4568,Z615,Z615⟩,⟨(R u96 Z1581 96),Z5762,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2339,Z7294,Z2339,Z2339⟩,Z3384⟩,⟨⟨(R u71 Z748 71),(R Z4821 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1791 u43 43),Z6753,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2542 121),Z7606,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3677,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),(R Z4892 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1858 100),Z6809,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2613,Z7699,Z2613,Z2613⟩⟩,⟨⟨Z289,Z3878,Z289,Z289⟩,⟨Z1105,Z5220,Z1105,Z1105⟩,⟨(R u7 Z1990 7),Z6960,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 Z2790 62)⟩,⟨⟨(R u65 Z427 65),Z4330,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1375,Z5537,Z1375,Z1375⟩,⟨(R u107 Z2224 107),Z7141,(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R Z3118 u122 122)⟩,⟨⟨Z654,(R (R Z4663 u48 48) u120 120),Z654,Z654⟩,⟨(R u96 (R Z1658 u94 94) 96),Z5830,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨(R u126 Z2391 126),Z7377,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3447⟩⟩,⟨⟨⟨Z35,Z3737,Z35,Z35⟩,⟨(R u82 Z909 82),Z4958,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R Z1894 u53 53),(R Z6847 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2647,(R Z7747 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4021 u48 48) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),Z5269,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2030,(R Z6999 u28 28),Z2030,Z2030⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨Z484,Z4363,Z484,Z484⟩,⟨(R u96 (R u90 Z1433 90) 96),Z5572,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2258,Z7197,Z2258,Z2258⟩,(R u126 Z3302 126)⟩,⟨⟨Z685,Z4704,Z685,Z685⟩,⟨Z1706,Z6405,Z1706,Z1706⟩,⟨Z2482,(R Z7447 u28 28),Z2482,Z2482⟩,Z3506⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3786,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u20 Z980 20),(R Z5005 u48 48),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1937,Z6886,Z1937,Z1937⟩,⟨Z2668,Z7784,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z333 71),Z4080,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u20 Z1189 20),Z5301,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u57 Z2089 57),Z7047,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2946 57)⟩,⟨⟨Z548,Z4516,Z548,Z548⟩,⟨(R (R Z1497 u94 94) u125 125),Z5730,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2308,(R Z7256 u28 28),Z2308,Z2308⟩,Z3351⟩,⟨⟨(R u7 Z719 7),(R Z4779 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1752 100),Z6733,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2502,(R Z7588 u28 28),Z2502,Z2502⟩,Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3840,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1058 117),(R Z5037 u48 48),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1962,Z6909,Z1962,Z1962⟩,⟨(R u117 Z2749 117),Z7851,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u71 Z365 71),Z4223,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1280 121),(R Z5481 u48 48),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2161,Z7078,Z2161,Z2161⟩,(R u57 Z3022 57)⟩,⟨⟨Z625,(R Z4579 u120 120),Z625,Z625⟩,⟨Z1590,(R Z5769 u48 48),Z1590,Z1590⟩,⟨(R Z2346 u125 125),Z7301,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3390⟩,⟨⟨Z758,(R Z4853 u76 76),Z758,Z758⟩,⟨(R u107 (R u100 Z1796 100) 107),Z6758,(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7620,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z783 u32 32) u48 48),(R Z4866 u76 76),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u100 Z1847 100),Z6770,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2584 u18 18),(R Z7646 u28 28),(R Z2584 u18 18),(R Z2584 u18 18)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3861,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,Z5045,Z1076,Z1076⟩,⟨Z1971,(R Z6922 u28 28),Z1971,Z1971⟩,(R u117 Z2764 117)⟩,⟨⟨(R u71 Z370 71),Z4231,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1341,(R Z5489 u48 48),Z1341,Z1341⟩,⟨(R Z2185 u122 122),Z7101,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z635,Z4631,Z635,Z635⟩,⟨(R u96 Z1639 96),Z5777,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u62 Z2358 62),(R Z7333 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3696,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 (R u65 Z845 65) 82),Z4926,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R u100 Z1863 100),(R Z6829 u28 28),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2633,Z7712,Z2633,Z2633⟩⟩,⟨⟨Z294,Z3883,Z294,Z294⟩,⟨(R u82 Z1115 82),Z5229,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u7 Z1997 7),(R Z6972 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z2815 126)⟩,⟨⟨Z440,(R Z4344 u48 48),Z440,Z440⟩,⟨Z1384,Z5546,Z1384,Z1384⟩,⟨(R u107 Z2232 107),Z7161,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u62 Z3192 62)⟩,⟨⟨Z666,Z4675,Z666,Z666⟩,⟨(R u1 Z1674 1),(R (R Z5844 u48 48) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u63 Z2415 63),Z7412,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3754,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z924 20),Z4964,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u117 Z1903 117),Z6858,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2657,(R Z7754 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z321 71),(R Z4028 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),(R Z5285 u48 48),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2055 u36 36) u48 48),Z7022,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,(R Z2899 u64 64)⟩,⟨⟨Z496,(R Z4393 u48 48),Z496,Z496⟩,⟨(R Z1469 u61 61),(R Z5584 u120 120),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u107 Z2269 107),Z7223,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3321⟩,⟨⟨(R Z699 u94 94),(R Z4737 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1736 u36 36),(R Z6545 u28 28),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2488,Z7455,Z2488,Z2488⟩,Z3517⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3821,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,(R Z5014 u48 48),Z1023,Z1023⟩,⟨Z1949,Z6892,Z1949,Z1949⟩,⟨Z2677,Z7819,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z338 7),Z4103,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u96 Z1222 96),(R Z5424 u48 48),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7056,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u121 Z2957 121)⟩,⟨⟨Z557,(R Z4543 u120 120),Z557,Z557⟩,⟨(R u62 Z1520 62),Z5738,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2320 u61 61),Z7272,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3372⟩,⟨⟨(R u71 Z733 71),(R (R Z4810 u76 76) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1757,Z6742,Z1757,Z1757⟩,⟨Z2507,(R Z7593 u28 28),Z2507,Z2507⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u96 Z794 96),(R (R Z4880 u76 76) u120 120),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u100 Z1851 100),Z6782,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u82 Z2593 82),Z7661,(R u82 Z2593 82),(R u82 Z2593 82)⟩⟩,⟨⟨Z267,Z3866,Z267,Z267⟩,⟨Z1090,Z5208,Z1090,Z1090⟩,⟨Z1975,Z6928,Z1975,Z1975⟩,(R (R u117 Z2770 117) u125 125)⟩,⟨⟨(R u1 Z392 1),(R Z4244 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1364 u28 28),(R Z5496 u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2216 107),Z7112,(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨Z646,Z4643,Z646,Z646⟩,⟨(R u96 Z1650 96),(R Z5818 u48 48),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u126 Z2377 126),(R Z7354 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3725,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z853 65),Z4931,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1867 100),Z6837,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2638,Z7728,Z2638,Z2638⟩⟩,⟨⟨Z298,Z3914,Z298,Z298⟩,⟨Z1129,Z5258,Z1129,Z1129⟩,⟨(R u71 Z2013 71),Z6986,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u63 Z2833 63)⟩,⟨⟨(R Z461 u26 26),Z4350,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1389,Z5561,Z1389,Z1389⟩,⟨(R u107 Z2236 107),(R Z7178 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u126 Z3202 126)⟩,⟨⟨Z675,Z4686,Z675,Z675⟩,⟨(R u65 Z1694 65),Z5855,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2431,Z7418,Z2431,Z2431⟩,Z3471⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3775,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z964 u84 84),(R Z4972 u48 48),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1919,Z6870,Z1919,Z1919⟩,⟨Z2661,(R Z7763 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4038 u76 76) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),Z5290,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2061 100),Z7026,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u57 Z2933 57)⟩,⟨⟨(R Z518 u43 43),Z4399,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1473 u61 61),Z5712,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u107 Z2274 107),Z7244,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3326⟩,⟨⟨(R Z704 u94 94),(R (R Z4748 u76 76) u120 120),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u100 Z1741 100),Z6718,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2493,Z7476,Z2493,Z2493⟩,Z3524⟩⟩,⟨⟨⟨Z141,Z3827,Z141,Z141⟩,⟨(R Z1046 u53 53),Z5019,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1953,Z6896,Z1953,Z1953⟩,⟨Z2694,Z7834,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z342 7),Z4116,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5458,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u121 Z2128 121),Z7064,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z599,Z4548,Z599,Z599⟩,⟨(R u63 Z1571 63),Z5745,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2332,Z7281,Z2332,Z2332⟩,Z3378⟩,⟨⟨(R u71 Z742 71),(R Z4818 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1788 u36 36),Z6748,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2535 121),Z7599,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3666,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u96 Z804 96),(R (R Z4887 u48 48) u76 76),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u100 Z1855 100),Z6789,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u82 Z2602 82),Z7676,(R u82 Z2602 82),(R u82 Z2602 82)⟩⟩,⟨⟨Z286,Z3875,Z286,Z286⟩,⟨(R Z1101 u18 18),(R Z5215 u48 48),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u7 Z1984 7),Z6940,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u62 Z2786 62)⟩,⟨⟨(R u65 Z421 65),Z4316,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1370,Z5532,Z1370,Z1370⟩,⟨(R u107 Z2221 107),(R Z7131 u28 28),(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z651,(R Z4654 u48 48),Z651,Z651⟩,⟨(R u96 (R Z1654 u94 94) 96),(R Z5825 u120 120),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R u126 Z2386 126),(R Z7358 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3732,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 (R u82 Z899 82) 90),Z4952,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1871,(R Z6844 u28 28),Z1871,Z1871⟩,⟨Z2644,(R Z7742 u28 28),Z2644,Z2644⟩⟩,⟨⟨(R u7 Z309 7),(R Z3994 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1139 7),Z5263,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),(R Z6993 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z2848 u53 53)⟩,⟨⟨Z473,(R Z4358 u120 120),Z473,Z473⟩,⟨(R u96 (R u90 Z1421 90) 96),(R Z5567 u48 48),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R u107 Z2240 107),Z7191,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z679,(R Z4700 u120 120),Z679,Z679⟩,⟨(R u65 Z1701 65),(R Z6061 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u107 Z2440 107),Z7442,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3782,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z969,Z4977,Z969,Z969⟩,⟨Z1929,Z6879,Z1929,Z1929⟩,⟨Z2665,Z7776,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z330 71),Z4062,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),(R Z5296 u48 48),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z2074 100),Z7042,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u107 Z538 107),(R Z4412 u120 120),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1490,Z5726,Z1490,Z1490⟩,⟨(R u100 Z2285 100),(R Z7251 u28 28),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3337⟩,⟨⟨(R u7 Z713 7),(R Z4776 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1749 100),Z6726,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2499,(R Z7578 u28 28),Z2499,Z2499⟩,Z3534⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3832,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u117 Z1053 117),(R Z5033 u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1957,Z6900,Z1957,Z1957⟩,⟨(R (R Z2714 u84 84) u120 120),Z7841,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z362 71),Z4212,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1276 121),Z5467,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2157,Z7073,Z2157,Z2157⟩,Z3018⟩,⟨⟨Z620,Z4570,Z620,Z620⟩,⟨(R u96 Z1582 96),Z5763,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R Z2342 u125 125),Z7295,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3385⟩,⟨⟨(R u71 Z749 71),(R (R Z4823 u76 76) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1792 100),(R Z6754 u28 28),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7612,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z825 1),(R Z4896 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1859 100),Z6812,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2619,Z7701,Z2619,Z2619⟩⟩,⟨⟨Z290,Z3879,Z290,Z290⟩,⟨Z1106,Z5224,Z1106,Z1106⟩,⟨(R u7 Z1992 7),(R Z6961 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 Z2792 62)⟩,⟨⟨(R u65 Z428 65),Z4332,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1376,(R Z5539 u120 120),Z1376,Z1376⟩,⟨(R u107 Z2225 107),Z7146,(R u107 Z2225 107),(R u107 Z2225 107)⟩,(R Z3119 u122 122)⟩,⟨⟨Z655,(R (R Z4664 u48 48) u120 120),Z655,Z655⟩,⟨Z1659,(R Z5835 u120 120),Z1659,Z1659⟩,⟨(R u126 Z2393 126),Z7379,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 (R u82 Z910 82) 90),(R Z4959 u48 48),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R Z1897 u53 53),Z6850,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2648,(R Z7748 u28 28),Z2648,Z2648⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4023 u48 48) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),(R Z5270 u48 48),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2033,Z7001,Z2033,Z2033⟩,Z2884⟩,⟨⟨(R u90 Z485 90),Z4364,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1447,(R Z5574 u120 120),Z1447,Z1447⟩,⟨(R (R (R Z2264 u36 36) u43 43) u48 48),Z7198,(R (R (R Z2264 u36 36) u43 43) u48 48),(R (R (R Z2264 u36 36) u43 43) u48 48)⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨Z689,(R Z4722 u120 120),Z689,Z689⟩,⟨Z1712,(R Z6409 u28 28),Z1712,Z1712⟩,⟨Z2484,(R Z7449 u28 28),Z2484,Z2484⟩,Z3509⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3787,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z989 20),Z5006,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1939,Z6888,Z1939,Z1939⟩,⟨(R u20 Z2670 20),Z7785,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z334,Z4084,Z334,Z334⟩,⟨(R u20 Z1195 20),(R Z5304 u120 120),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7048,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u57 Z2947 57)⟩,⟨⟨Z550,Z4524,Z550,Z550⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5732 u48 48),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2310,Z7259,Z2310,Z2310⟩,Z3352⟩,⟨⟨(R u7 Z720 7),(R Z4782 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1753 100),Z6735,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2503,(R Z7589 u28 28),Z2503,Z2503⟩,Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3854,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1060,(R (R Z5039 u48 48) u120 120),Z1060,Z1060⟩,⟨Z1963,Z6911,Z1963,Z1963⟩,(R u117 Z2755 117)⟩,⟨⟨(R u71 Z366 71),Z4224,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5482,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2162,Z7080,Z2162,Z2162⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z628,Z4583,Z628,Z628⟩,⟨Z1591,(R (R Z5771 u48 48) u120 120),Z1591,Z1591⟩,⟨(R Z2347 u125 125),Z7303,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3412⟩,⟨⟨(R Z779 u32 32),(R (R Z4856 u76 76) u120 120),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u107 (R u100 Z1799 100) 107),Z6759,(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7621,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38748 ok38748)
