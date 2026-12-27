import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s17269 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1053965466160939104) (lf 155653) (lf 155653)) (lf 90068884478223274941366282) (lf 14564384981) (lf 85772108619804)) (node (node (lf 81000834017446539126980612) (lf 8781559983183671934988) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 1499191) (lf 1071985919098699946) (lf 1053958870366240852)) (node (node (lf 1243039678052057092) (lf 7453340379872779288612) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 55531042021443) (lf 3178761) (lf 774704904660156444)) (node (lf 6375612447) (lf 13893198023) (lf 3457347) (lf 918834387595395126))) (node (node (node (lf 7158066364012550996100) (lf 7453115184498247565320) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 11068316684945203691532) (lf 6510338127) (lf 837755301926486044)) (node (node (lf 1302673) (lf 7305604289999667413014) (lf 1302673) (lf 1302673)) (lf 1531963) (lf 131407344681134) (lf 9329115236)) (node (node (lf 100615582834835) (lf 8781559997477323096102) (lf 100615582834835) (lf 100615582834835)) (lf 1630405) (lf 3162391) (lf 8265096193911231774748)) (node (lf 14966841503) (lf 15101206673) (lf 3490145) (lf 100063612108854))) (node (node (node (lf 11074183301) (lf 7674755336560062316552) (lf 11074183301) (lf 11074183301)) (lf 11879702699) (lf 1585320401054597152) (lf 94564711235595)) (node (node (lf 3288473613) (lf 7969849206241004863510) (lf 3288473613) (lf 3288473613)) (lf 1564735) (lf 135255098540210) (lf 954863186761908278)) (node (node (lf 972861642219094152) (lf 7453376415266868084784) (lf 972861642219094152) (lf 972861642219094152)) (lf 13758980291) (lf 3195173) (lf 85769960947740)) (node (lf 8264866511433774596240) (lf 48933972254741) (lf 3375473) (lf 1008918474770874444))) (node (node (node (lf 145136608681990) (lf 7453205258689818394636) (lf 145136608681990) (lf 145136608681990)) (lf 1450159) (lf 1603345245797105700) (lf 100064887242806)) (node (node (lf 14027202705) (lf 7453223284083444187168) (lf 14027202705) (lf 14027202705)) (lf 17181425824) (lf 1693419988264583256) (lf 1008923974476496982)) (node (lf 1286173) (lf 1062963875027697860) (lf 3244337) (lf 954857685848326188)) (node (lf 10846928735012479320070) (lf 122610110881943) (lf 3187075) (lf 1053958868151615572)))) (node (node (node (node (lf 548899) (lf 128650914381924) (lf 548899) (lf 548899)) (lf 6862972516324592599178) (lf 15101272277) (lf 102264783036474)) (node (node (lf 7526974222789667537028) (lf 7453160227091591118868) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 3691307031) (lf 130307833036972) (lf 1008923973335646294)) (node (node (lf 10537345173) (lf 7674755351953225105444) (lf 10537345173) (lf 10537345173)) (lf 14295867589) (lf 3293449) (lf 8264961085922410414108)) (node (lf 4228112407) (lf 16040845519) (lf 3457357) (lf 954863184614424630))) (node (node (node (lf 2483101701) (lf 7305586267904576503816) (lf 2483101701) (lf 2483101701)) (lf 130304007577741) (lf 15101321375) (lf 85770967482396)) (node (node (lf 1433739) (lf 7453223278585886048278) (lf 1433739) (lf 1433739)) (lf 11584834534455804051498) (lf 202317723713584) (lf 9060679792)) (node (node (lf 7895918115861830975622) (lf 8781505956480817807402) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1630345) (lf 3162395) (lf 954848890426392604)) (node (lf 10625756950164884652048) (lf 5704933443) (lf 3424613) (lf 1008908578629353530))) (node (node (node (lf 188423) (lf 8781623031379431981064) (lf 188423) (lf 188423)) (lf 12819226795) (lf 1153045214564909216) (lf 94567329103916)) (node (node (lf 5435957257) (lf 7453205266386399789082) (lf 5435957257) (lf 5435957257)) (lf 12819325111) (lf 2023543) (lf 100065759658038)) (node (node (lf 32437673631771) (lf 8781560002974881234992) (lf 32437673631771) (lf 32437673631771)) (lf 129206509461699) (lf 3227943) (lf 7822257251347178405932)) (node (lf 2886000675) (lf 118761551708356) (lf 3482023) (lf 1053954470507790412))) (node (node (node (lf 106507) (lf 7453232280287582666764) (lf 106507) (lf 106507)) (lf 3959873587) (lf 61029808136231) (lf 102263641899066)) (node (node (lf 1812127763) (lf 7453340377673756033056) (lf 1812127763) (lf 1812127763)) (lf 97322144410151951708749891) (lf 210014640652382) (lf 123155503677536)) (node (lf 10478020867438799962132) (lf 1062963875027648652) (lf 3309881) (lf 963864886311043116)) (node (lf 819750800901554310) (lf 122609976533143) (lf 3416479) (lf 116556286525524)))) (node (node (node (node (lf 1204357) (lf 128650914431082) (lf 1204357) (lf 1204357)) (lf 1417261) (lf 14966939803) (lf 117657945825366)) (node (node (lf 139275) (lf 7453232284685629177876) (lf 139275) (lf 139275)) (lf 855784546461073558) (lf 7584211047) (lf 117657073287254)) (node (node (lf 10537312389) (lf 7305766428382346068006) (lf 10537312389) (lf 10537312389)) (lf 47834057990211) (lf 3293453) (lf 837755299443458076)) (node (lf 10805829783) (lf 62128917192783) (lf 3391829) (lf 8634085132875273601078))) (node (node (node (lf 4630618117) (lf 7453223270889304653832) (lf 4630618117) (lf 4630618117)) (lf 1062946280693858444) (lf 1843297) (lf 819749699509993516)) (node (node (lf 1695879) (lf 7674593214670058078230) (lf 1695879) (lf 1695879)) (lf 105015911211163) (lf 811091) (lf 1008892088639291420)) (node (node (lf 88520954929301) (lf 7674755355251759988778) (lf 88520954929301) (lf 88520954929301)) (lf 1613961) (lf 3293467) (lf 1008892085283848220)) (node (lf 10805829785) (lf 14295916691) (lf 3408231) (lf 102262635282490))) (node (node (node (lf 1237127) (lf 7231799293808627335180) (lf 1237127) (lf 1237127)) (lf 16040583343) (lf 6913040483) (lf 963870384875814966)) (node (node (lf 9731940489) (lf 7453277323980437848090) (lf 9731940489) (lf 9731940489)) (lf 12819292319) (lf 8121147447) (lf 112160387563596)) (node (node (lf 10404098780955983101962) (lf 7969903271426765963326) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 1679437) (lf 3195179) (lf 8633913990591875072044)) (node (lf 15235113123) (lf 118761551593620) (lf 3473779) (lf 963886876006727764))) (node (node (node (lf 1269899) (lf 7453277316283856453644) (lf 1269899) (lf 1269899)) (lf 1466515) (lf 1630363545429098570) (lf 112159515148364)) (node (node (lf 14161191059) (lf 7674755349754201849888) (lf 14161191059) (lf 14161191059)) (lf 15235326147) (lf 2105569) (lf 10201530468)) (node (lf 720662262378037388) (lf 7449747535) (lf 3506491) (lf 1008900882584829996)) (node (lf 1368201) (lf 9076770979996205891734) (lf 3539325) (lf 117655798153302)))) (node (node (node (node (lf 1597579) (lf 909815093511405600) (lf 1597579) (lf 1597579)) (lf 33538124898341) (lf 14094516378) (lf 128653062103146)) (node (node (lf 647199) (lf 7453367392674450538516) (lf 647199) (lf 647199)) (lf 1107989974220062870) (lf 7449960551) (lf 123154362990688)) (node (node (lf 47832447049751) (lf 7674728331454972461094) (lf 47832447049751) (lf 47832447049751)) (lf 12027736546106338197510) (lf 3260687) (lf 8265060165114212745244)) (node (lf 12819095707) (lf 14027448525) (lf 3359063) (lf 100063075139638))) (node (node (node (lf 10000343173) (lf 7453277314084833198088) (lf 10000343173) (lf 10000343173)) (lf 3154468903) (lf 53332287299617) (lf 963864887317676076)) (node (node (lf 7600842271574581133446) (lf 7453250300183650320406) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 102816283967642) (lf 2023603) (lf 1008900884732313644)) (node (node (lf 119307817394327) (lf 8781623050071129653290) (lf 119307817394327) (lf 119307817394327)) (lf 1777801) (lf 3211553) (lf 1053928081826021404)) (node (lf 15100813469) (lf 1728707) (lf 3391851) (lf 954875278034370636))) (node (node (node (lf 1188959098322862084) (lf 8191029985643268849676) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 1369155862660497452) (lf 15772442819) (lf 100064618643510)) (node (node (lf 10805715081) (lf 7674755346455666966554) (lf 10805715081) (lf 10805715081)) (lf 17248542881) (lf 7986798647) (lf 116558433927252)) (node (node (lf 12550643867) (lf 8781650087062056714310) (lf 12550643867) (lf 12550643867)) (lf 1495239061920055308) (lf 3375405) (lf 918828890037256236)) (node (lf 1351843) (lf 48934106488855) (lf 3424633) (lf 116555078467668))) (node (node (node (lf 24740957888517) (lf 7674728317161321299980) (lf 24740957888517) (lf 24740957888517)) (lf 12013838485) (lf 1071986469458690250) (lf 1008922874092453972)) (node (node (lf 12013756563) (lf 7453250307880231714852) (lf 12013756563) (lf 12013756563)) (lf 15235375299) (lf 3252619) (lf 10201530480)) (node (lf 1302559) (lf 14027448523) (lf 3277119) (lf 94566053888044)) (node (lf 1450121) (lf 53332287348821) (lf 3441023) (lf 1053965465221382240))))) (node (node (node (node (node (lf 286725) (lf 123153356292192) (lf 286725) (lf 286725)) (lf 90068884532267570048622602) (lf 119311441764505) (lf 94568201642028)) (node (node (lf 112710479126669) (lf 8781623033578455236620) (lf 112710479126669) (lf 112710479126669)) (lf 3691405351) (lf 15906726093) (lf 116557293158484)) (node (node (lf 10268876947) (lf 7453367401470543560740) (lf 10268876947) (lf 10268876947)) (lf 55531042086981) (lf 3211529) (lf 8633850931400998748188)) (node (lf 2080595991) (lf 14966972619) (lf 3162439) (lf 954863183272247350))) (node (node (node (lf 1089541) (lf 7453151213295266594824) (lf 1089541) (lf 1089541)) (lf 11068316686594672459788) (lf 6510338079) (lf 954848891969896476)) (node (node (lf 1433745) (lf 7453178242589612261398) (lf 1433745) (lf 1433745)) (lf 33539064422427) (lf 16040706222) (lf 9060679782)) (node (node (lf 118209782161559) (lf 7453277332776530870314) (lf 118209782161559) (lf 118209782161559)) (lf 1712327) (lf 3227927) (lf 954848889621086236)) (node (lf 1318945) (lf 1008921229322190992) (lf 3514795) (lf 954865383100809274))) (node (node (node (lf 13221666949) (lf 7969903241739952013320) (lf 13221666949) (lf 13221666949)) (lf 12819243183) (lf 123710025179297) (lf 94566053412871)) (node (node (lf 5435957261) (lf 8781505945485701529622) (lf 5435957261) (lf 5435957261)) (lf 34638576148511) (lf 991349) (lf 1008906382290452534)) (node (node (lf 972865490711134344) (lf 7674755358550294872112) (lf 972865490711134344) (lf 972865490711134344)) (lf 129206375243971) (lf 3227941) (lf 8264961094718503436332)) (node (lf 1335331) (lf 12544308436063486623812) (lf 3408241) (lf 112158239916108))) (node (node (node (lf 1122437) (lf 7453223273088327909388) (lf 1122437) (lf 1122437)) (lf 1450157) (lf 13134604253569890156580) (lf 954865384644313146)) (node (node (lf 1204243) (lf 7453232291282698944544) (lf 1204243) (lf 1204243)) (lf 17181311136) (lf 25502318652) (lf 1053959970750283862)) (node (lf 18143888236565) (lf 936861435992506508) (lf 3309873) (lf 954857686519414828)) (node (lf 10847144907794593103878) (lf 119311441649815) (lf 3219847) (lf 116556286443604)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8053981284) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 8633859947400709554314) (lf 14564368537) (lf 102264783069242)) (node (node (lf 7527046280383705464964) (lf 7453178241490100633620) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 7986405415) (lf 1957999) (lf 1008923973604081750)) (node (node (lf 10268876933) (lf 7969903257133114802212) (lf 10268876933) (lf 10268876933)) (lf 14295801989) (lf 3326217) (lf 7822257242551085383708)) (node (lf 6375858207) (lf 1712209) (lf 3244369) (lf 963870382661222454))) (node (node (node (lf 4630585349) (lf 7453160220494521352200) (lf 4630585349) (lf 4630585349)) (lf 130303739076749) (lf 14967038159) (lf 85770967498780)) (node (node (lf 1695883) (lf 7231871356900223533078) (lf 1695883) (lf 1695883)) (lf 11584834534455804051482) (lf 202317723467824) (lf 9329115248)) (node (node (lf 7896026202252887867526) (lf 7453367404769078444074) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1712325) (lf 3195163) (lf 8265105201110486532124)) (node (lf 1297089471455674384) (lf 14430150867) (lf 3457381) (lf 1053944574500438074))) (node (node (node (lf 319495) (lf 7453151215494289850380) (lf 319495) (lf 319495)) (lf 16040452267) (lf 1153045214564843680) (lf 837769595577647158)) (node (node (lf 3288604689) (lf 7453223280784909303834) (lf 3288604689) (lf 3288604689)) (lf 12819325103) (lf 991351) (lf 102264782913594)) (node (node (lf 32437539397651) (lf 8781623053369664536624) (lf 32437539397651) (lf 32437539397651)) (lf 15772278987) (lf 3260711) (lf 8264979109117012951084)) (node (lf 11476967587) (lf 118761551708308) (lf 3506545) (lf 1053954471044661324))) (node (node (node (lf 221195) (lf 8191102043237306908684) (lf 221195) (lf 221195)) (lf 1499315) (lf 13208400242012121219142) (lf 102263910334522)) (node (node (lf 10134659219) (lf 7453367399271520305184) (lf 10134659219) (lf 10134659219)) (lf 13356277955) (lf 210014640652350) (lf 123155503693920)) (node (lf 88521223397525) (lf 1695823) (lf 3359035) (lf 1008900881242652716)) (node (lf 11879637157) (lf 9076798002144061571270) (lf 3441021) (lf 1008923970986836054)))) (node (node (node (node (lf 1597573) (lf 909804098395127820) (lf 1597573) (lf 1597573)) (lf 26941055131685) (lf 14899888330) (lf 123155503964256)) (node (node (lf 253969) (lf 7453250299084138692628) (lf 253969) (lf 253969)) (lf 1107989974220161190) (lf 62129856897103) (lf 123154362826848)) (node (node (lf 14295474325) (lf 7453340380972290916390) (lf 14295474325) (lf 14295474325)) (lf 56630151012419) (lf 3162383) (lf 8633913981795782049820)) (node (lf 12819112095) (lf 62128917192781) (lf 3424597) (lf 1008906379606097974))) (node (node (node (lf 2483200005) (lf 7305658325498614562824) (lf 2483200005) (lf 2483200005)) (lf 3288719403) (lf 53332690018385) (lf 837764098019508268)) (node (node (lf 1433759) (lf 7969741119849947774998) (lf 1433759) (lf 1433759)) (lf 104466155454634) (lf 13651122103079349665842) (lf 85772108496924)) (node (node (lf 84122774184073) (lf 7969903260431649685546) (lf 84122774184073) (lf 84122774184073)) (lf 1777873) (lf 3522845) (lf 8634085118581622439964)) (node (lf 15100813471) (lf 1761491) (lf 3424615) (lf 1053944575440011322))) (node (node (node (lf 1368199) (lf 7305586270103599759372) (lf 1368199) (lf 1368199)) (lf 8781505959783715651750) (lf 7181475939) (lf 963870385144250422)) (node (node (lf 10805715085) (lf 7453340374375221149722) (lf 10805715085) (lf 10805715085)) (lf 860289795624386718) (lf 974951) (lf 963886878691082324)) (node (node (lf 10404224882845128286218) (lf 8191264200311683235902) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 44535388921925) (lf 3244331) (lf 837764096207568940)) (node (lf 1351717) (lf 1761367) (lf 3252619) (lf 1008922871475208276))) (node (node (node (lf 1400971) (lf 7969786150348663422988) (lf 1400971) (lf 1400971)) (lf 12550856883) (lf 1630363545429098538) (lf 963886877550231636)) (node (node (lf 10403111059) (lf 8191264183819008819232) (lf 10403111059) (lf 10403111059)) (lf 13624729795) (lf 3162371) (lf 10201530470)) (node (lf 87971467575444) (lf 6375989319) (lf 3162431) (lf 1053936877919043628)) (node (lf 11879620745) (lf 9076798002144061472918) (lf 3359103) (lf 123152148234336)))) (node (node (node (node (lf 1335443) (lf 909817292534661156) (lf 1335443) (lf 1335443)) (lf 24741897609229) (lf 122059885199514) (lf 10201653360)) (node (node (lf 81605370723245044590002182) (lf 7674755343157132083220) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 2555958) (lf 7449927759) (lf 123154631426144)) (node (node (lf 10256632915856606773254) (lf 7453376409769309945894) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 13893165251) (lf 3293455) (lf 8633995046589074866204)) (node (lf 14966579355) (lf 15101206735) (lf 3318163) (lf 100063612010550))) (node (node (node (lf 10000375941) (lf 7453340364479616499720) (lf 10000375941) (lf 10000375941)) (lf 4228243499) (lf 1585320401457315920) (lf 1008900883591462956)) (node (node (lf 1187857) (lf 7674611229068567592982) (lf 1187857) (lf 1187857)) (lf 4094124077) (lf 1859795) (lf 1053936881006100524)) (node (node (lf 88520954912905) (lf 7453340386469849055280) (lf 88520954912905) (lf 88520954912905)) (lf 972891882010476680) (lf 3244321) (lf 85769423978524)) (node (lf 10805780625) (lf 1728659) (lf 3441003) (lf 954875278705459276))) (node (node (node (lf 1188959098322862084) (lf 8781325796003048243212) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 11216124826914795126800) (lf 15772442787) (lf 100064618659894)) (node (node (lf 11879456905) (lf 7969903251635556663322) (lf 11879456905) (lf 11879456905)) (lf 17248428193) (lf 7986667575) (lf 1053958871238656084)) (node (lf 10671579283) (lf 114912724033677) (lf 3457325) (lf 7896161321232462676012)) (node (lf 1417381) (lf 103367511405016791359471638) (lf 3449251) (lf 1053958868151599188))) (node (node (node (lf 42334217805837) (lf 7453376395475658784780) (lf 42334217805837) (lf 42334217805837)) (lf 1458340) (lf 1071986469458690218) (lf 116557293060180)) (node (node (lf 1220629) (lf 7969759141945038684196) (lf 1220629) (lf 1220629)) (lf 8338874188302428700867) (lf 3293443) (lf 7822194192156302082076)) (node (lf 2214846491) (lf 14027448519) (lf 3309887) (lf 94566053969964)) (node (lf 96768164659336) (lf 66526426882133) (lf 3473791) (lf 123152819339360))))) (node (node (node (node (node (lf 548869) (lf 8053899364) (lf 548869) (lf 548869)) (lf 90068884532267569981440010) (lf 123709622509721) (lf 94568201674796)) (node (node (lf 112711552966797) (lf 6124994653782087483412) (lf 112711552966797) (lf 112711552966797)) (lf 4228309031) (lf 15906726061) (lf 116557293224020)) (node (node (lf 10537312403) (lf 7674728330355460833316) (lf 10537312403) (lf 10537312403)) (lf 13758931139) (lf 3227913) (lf 774704905331245084)) (node (lf 4228112411) (lf 16040714443) (lf 3227975) (lf 954863183406465078))) (node (node (node (lf 872488965) (lf 7674512142180183867400) (lf 872488965) (lf 872488965)) (lf 97318390292645) (lf 15101321431) (lf 963856091224653852)) (node (node (lf 1695889) (lf 6125039690877872898070) (lf 1695889) (lf 1695889)) (lf 34638576050203) (lf 62129856716849) (lf 9329115238)) (node (node (lf 118209782145171) (lf 7969786166841337839658) (lf 118209782145171) (lf 118209782145171)) (lf 14027382921) (lf 3277079) (lf 954848889755303964)) (node (lf 53328528793629) (lf 1728595) (lf 3375461) (lf 1008908577824047162))) (node (node (node (lf 13221798021) (lf 8191264170624869285896) (lf 13221798021) (lf 13221798021)) (lf 16040468655) (lf 141302345490641) (lf 94567060668460)) (node (node (lf 2214731785) (lf 7674728322658879438870) (lf 2214731785) (lf 2214731785)) (lf 4228341815) (lf 958565) (lf 1053942378564239414)) (node (node (lf 972865490711117960) (lf 7969903263730184568880) (lf 972865490711117960) (lf 972865490711117960)) (lf 15772262603) (lf 3162407) (lf 819749697698054188)) (node (lf 2617548835) (lf 12544308436063486623764) (lf 3441009) (lf 1053954470105104460))) (node (node (node (lf 1187977) (lf 7969732107153134878732) (lf 1187977) (lf 1187977)) (lf 1450129) (lf 1603345245796859940) (lf 954865384912748602)) (node (node (lf 1543675923) (lf 7453250305681208459296) (lf 1543675923) (lf 1543675923)) (lf 1597507) (lf 2105581) (lf 117657945636950)) (node (lf 18143888236557) (lf 1062963875027697804) (lf 3227961) (lf 954857687056285740)) (node (lf 10847144912193109417990) (lf 135804250415255) (lf 3375485) (lf 1053958868554301524)))) (node (node (node (node (lf 1106053) (lf 128650914381926) (lf 1106053) (lf 1106053)) (lf 8633913990596238000266) (lf 15101272217) (lf 112160387686476)) (node (node (lf 7527046286980976582794) (lf 7453205263087864905748) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 34638307581975) (lf 62129856929895) (lf 117656804687958)) (node (node (lf 117108257235077) (lf 7453250308979743342630) (lf 117108257235077) (lf 117108257235077)) (lf 954875284410613892) (lf 3178765) (lf 8264979100320919928860)) (node (lf 86441664369572614550798358) (lf 53331750412365) (lf 3342673) (lf 963870383869182006))) (node (node (node (lf 1409392645) (lf 7453178234893030866952) (lf 1409392645) (lf 1409392645)) (lf 792728653582860428) (lf 14967038111) (lf 85770967646236)) (node (node (lf 1302663) (lf 7305658333195195957270) (lf 1302663) (lf 1302663)) (lf 105015911276715) (lf 974947) (lf 819740904289386524)) (node (node (lf 7896026205551489900678) (lf 7674728333653995716650) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 14027366537) (lf 3244315) (lf 963856088875843612)) (node (lf 1297089471455658000) (lf 1745107) (lf 3506533) (lf 102262098395194))) (node (node (node (lf 581639) (lf 6124994649384040972300) (lf 581639) (lf 581639)) (lf 12819226791) (lf 1153045214162190496) (lf 954863185621057590)) (node (node (lf 5436088337) (lf 7453232287984164061210) (lf 5436088337) (lf 5436088337)) (lf 12819325087) (lf 8121147495) (lf 954875281389813836)) (node (node (lf 32437673615379) (lf 7453367415764194721854) (lf 32437673615379) (lf 32437673615379)) (lf 15772246211) (lf 3309863) (lf 837764095402262572)) (node (lf 11476983971) (lf 972894631594852500) (lf 3359091) (lf 112158240014412))) (node (node (node (lf 352267) (lf 7453250294686092181516) (lf 352267) (lf 352267)) (lf 1532083) (lf 13208400242012121219110) (lf 102263641915450)) (node (node (lf 10403094675) (lf 8781532972581023940640) (lf 10403094675) (lf 10403094675)) (lf 13624713411) (lf 210014640521278) (lf 123155503775840)) (node (lf 86322065875085) (lf 5436465223) (lf 3391803) (lf 1008900881376870444)) (node (lf 1368229) (lf 8191327264458147414166) (lf 3473789) (lf 1008923971792142422)))) (node (node (node (node (lf 1204359) (lf 909809595953266710) (lf 1204359) (lf 1204359)) (lf 33538393350187) (lf 14899888282) (lf 10201653348)) (node (node (lf 385041) (lf 7453277320681902964756) (lf 385041) (lf 385041)) (lf 1107989974220161174) (lf 62129856897071) (lf 123154362843232)) (node (node (lf 14295408773) (lf 7969849215037097885734) (lf 14295408773) (lf 14295408773)) (lf 56630687948871) (lf 3211535) (lf 837755300114546716)) (node (lf 14966595743) (lf 12396644407632502292496) (lf 3473749) (lf 1008906380142968886))) (node (node (node (lf 4630814725) (lf 7453232278088559411208) (lf 4630814725) (lf 4630814725)) (lf 3288719399) (lf 53332690018337) (lf 954857688062918700)) (node (node (lf 1695903) (lf 8191102048734865047574) (lf 1695903) (lf 1695903)) (lf 104466155454618) (lf 2023651) (lf 819749700382408748)) (node (node (lf 119307280507029) (lf 8191264189316566958122) (lf 119307280507029) (lf 119307280507029)) (lf 14564335753) (lf 3490079) (lf 1008892085954936860)) (node (lf 10805813401) (lf 14430134467) (lf 3457383) (lf 102262635364410))) (node (node (node (lf 1630343) (lf 7453160222693544607756) (lf 1630343) (lf 1630343)) (lf 1450033) (lf 7181492323) (lf 1008906381149601846)) (node (node (lf 11879456909) (lf 7453367395972985421850) (lf 11879456909) (lf 11879456909)) (lf 12819243169) (lf 974935) (lf 1008922874964869204)) (node (node (lf 10404224882845061103626) (lf 8781587035567761784900) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 44535388921869) (lf 3260715) (lf 837764096744439852)) (node (lf 1315075282931302404) (lf 52232775721031) (lf 3375481) (lf 1008922872280514644))) (node (node (node (lf 1663115) (lf 7231979437793722482700) (lf 1663115) (lf 1663115)) (lf 12282388643) (lf 130307900334283) (lf 963886877818667092)) (node (node (lf 12013723795) (lf 8781559994178788212768) (lf 12013723795) (lf 12013723795)) (lf 15235342531) (lf 3187075) (lf 128653061914730)) (node (lf 87971467575436) (lf 7449731143) (lf 3211583) (lf 94565517000748)) (node (lf 1450149) (lf 9076798001593970114710) (lf 3383707) (lf 1053965465221365856)))) (node (node (node (node (lf 1597587) (lf 909820591069544490) (lf 1597587) (lf 1597587)) (lf 33538393350181) (lf 1826911) (lf 10201653368)) (node (node (lf 1187979) (lf 8191264177221939052564) (lf 1187979) (lf 1187979)) (lf 20938948662) (lf 16040935630) (lf 9060532324)) (node (node (lf 10256777031044682629126) (lf 7674755353052736733222) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 14430036163) (lf 3178773) (lf 918820093407363100)) (node (lf 12819095703) (lf 15101206733) (lf 3408225) (lf 100063612026934))) (node (node (node (lf 11074117765) (lf 7453367386077380771848) (lf 11074117765) (lf 11074117765)) (lf 4228243495) (lf 1585320401457315872) (lf 1008900883859898412)) (node (node (lf 1140957193) (lf 7453277321781414592534) (lf 1140957193) (lf 1140957193)) (lf 4094124061) (lf 1859763) (lf 94568201453612)) (node (node (lf 119307817394325) (lf 7453367408067613327408) (lf 119307817394325) (lf 119307817394325)) (lf 1663051) (lf 3277089) (lf 85769960849436)) (node (lf 15100813465) (lf 1744981) (lf 3457387) (lf 1008918473562914892))) (node (node (node (lf 1188959098322862084) (lf 7453178237092054122508) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 1369155862660497424) (lf 128658095751330) (lf 100064887095350)) (node (node (lf 11879587985) (lf 8191264180520473935898) (lf 11879587985) (lf 11879587985)) (lf 12752126112) (lf 16577650871) (lf 116558434009172)) (node (lf 12550660251) (lf 130306155323533) (lf 3178801) (lf 8265096202707324796972)) (node (lf 1351813) (lf 119311441748119) (lf 3473785) (lf 116555749556308))) (node (node (node (lf 80999653353768227677749252) (lf 7674755338759085572108) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 1458324) (lf 1071986469458493610) (lf 116557561495636)) (node (node (lf 1243008891726479364) (lf 7453277329477995986980) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 1613893) (lf 3318163) (lf 8264916049926136627228)) (node (lf 2214846487) (lf 14966989007) (lf 3350935) (lf 837769593765707830)) (node (lf 1400875) (lf 66526963769431) (lf 3506559) (lf 123153356210272))))) (node (node (node (node (node (lf 286739) (lf 128650377511012) (lf 286739) (lf 286739)) (lf 129205167055019) (lf 14564384921) (lf 100065759780918)) (node (node (lf 6346382602072256233604) (lf 7305586274501646270484) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 4228309015) (lf 15906480301) (lf 116557561659476)) (node (node (lf 14295408787) (lf 7453376408669798318116) (lf 14295408787) (lf 14295408787)) (lf 14295802051) (lf 3260681) (lf 774704905868115996)) (node (lf 6375596059) (lf 14966972615) (lf 3293511) (lf 954863184077553718))) (node (node (node (lf 1409359877) (lf 6124994647185017716744) (lf 1409359877) (lf 1409359877)) (lf 97318390243469) (lf 15101321423) (lf 1008892087498440732)) (node (node (lf 1302667) (lf 7453205264187376533526) (lf 1302667) (lf 1302667)) (lf 32439015923739) (lf 202317723713616) (lf 128652189565034)) (node (node (lf 6715326495144419672198) (lf 7453340383171314171946) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1777863) (lf 3293463) (lf 8634031075386093895708)) (node (lf 1297054836638056464) (lf 5839167571) (lf 3391845) (lf 8634085135074296856634))) (node (node (node (lf 73735) (lf 8781559980984648679432) (lf 73735) (lf 73735)) (lf 11745452199) (lf 1153045214564909264) (lf 94566053412875)) (node (node (lf 3288473609) (lf 7674755344256643710998) (lf 3288473609) (lf 3288473609)) (lf 11732412989545260630046) (lf 958549) (lf 100065759592502)) (node (node (lf 1269787) (lf 8191264192615101841456) (lf 1269787) (lf 1269787)) (lf 13893198019) (lf 3211559) (lf 819749698234925100)) (node (lf 2885984291) (lf 12544308436063486509076) (lf 3457393) (lf 112158239932492))) (node (node (node (lf 1253513) (lf 7305658327697637818380) (lf 1253513) (lf 1253513)) (lf 1466419) (lf 56631493189671) (lf 1008908580441292858)) (node (node (lf 1812111379) (lf 7453277327278972731424) (lf 1812111379) (lf 1812111379)) (lf 4765294659) (lf 2097388) (lf 117657945702486)) (node (lf 15944730714125) (lf 1062962225558880396) (lf 3277113) (lf 8265105209906579554348)) (node (lf 12282355879) (lf 135804653068487) (lf 3391869) (lf 1053958869091172436)))) (node (node (node (node (lf 1138821) (lf 8053981286) (lf 1138821) (lf 1138821)) (lf 8633913991695749628042) (lf 1008925627905638552) (lf 116558434197588)) (node (node (lf 7527046286980775231620) (lf 7453223277486374420500) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 105015642841239) (lf 7584211051) (lf 117656804851798)) (node (node (lf 14295441557) (lf 7453277330577507614758) (lf 14295441557) (lf 14295441557)) (lf 1630279) (lf 3195149) (lf 837755299309240348)) (node (lf 10805829787) (lf 62127843434573) (lf 3375445) (lf 1008906378800791606))) (node (node (node (lf 2483134469) (lf 7453205256490795139080) (lf 2483134469) (lf 2483134469)) (lf 1062946280693907620) (lf 1008928926440472734) (lf 85771236081692)) (node (node (lf 1433735) (lf 7453232285785140805654) (lf 1433735) (lf 1433735)) (lf 105015911276699) (lf 974931) (lf 954848893110747164)) (node (node (lf 7896026205551422750854) (lf 7453376411968333201450) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1777861) (lf 3277083) (lf 1008892085149630492)) (node (lf 10805829789) (lf 14295916739) (lf 3359079) (lf 102262635266106))) (node (node (node (lf 1122439) (lf 7010438364923710062604) (lf 1122439) (lf 1122439)) (lf 16040452263) (lf 1859683) (lf 954863185889493046)) (node (node (lf 5436219409) (lf 7453250302382673575962) (lf 5436219409) (lf 5436219409)) (lf 12819292335) (lf 8121147479) (lf 1008918476918358092)) (node (node (lf 85231410240267290920763402) (lf 7674755366246876266558) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 8634004080183119200394) (lf 3162411) (lf 837764095536480300)) (node (lf 12013887651) (lf 117112082825364) (lf 3391859) (lf 963886875201421396))) (node (node (node (lf 1155211) (lf 7969759128750899150860) (lf 1155211) (lf 1155211)) (lf 1466531) (lf 13208400238163494748198) (lf 102263910498362)) (node (node (lf 12013707411) (lf 7453376406470775062560) (lf 12013707411) (lf 12013707411)) (lf 14161584323) (lf 210014103650366) (lf 123155503841376)) (node (lf 88521223348365) (lf 6376005711) (lf 3473723) (lf 1008900882047959084)) (node (lf 1450151) (lf 9076798002144061571222) (lf 3506557) (lf 117655798054998)))) (node (node (node (node (lf 1204363) (lf 909811794976522266) (lf 1204363) (lf 1204363)) (lf 26941055131661) (lf 14899822746) (lf 10201653350)) (node (node (lf 647185) (lf 7453340371076686266388) (lf 647185) (lf 647185)) (lf 1107986125593821334) (lf 7584211023) (lf 123154362925152)) (node (node (lf 7822122132367603810436) (lf 7453367402570055188518) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12027664488512300269574) (lf 3244303) (lf 837755300651417628)) (node (lf 10671579287) (lf 12396716465226540220432) (lf 3490133) (lf 100062404050998))) (node (node (node (lf 9463472261) (lf 7453250292487068925960) (lf 9463472261) (lf 9463472261)) (lf 4228259887) (lf 53332689952801) (lf 954857688331354156)) (node (node (lf 1695919) (lf 8781397859094644441110) (lf 1695919) (lf 1695919)) (lf 104466155389082) (lf 2023635) (lf 954857689203769388)) (node (node (lf 88520954929289) (lf 8781559999676346351658) (lf 88520954929289) (lf 88520954929289)) (lf 1712265) (lf 3178785) (lf 1008892086491807772)) (node (lf 10805813393) (lf 14430134419) (lf 3359083) (lf 954875277900152908))) (node (node (node (lf 1122313) (lf 7674521151578461880332) (lf 1122313) (lf 1122313)) (lf 1369121227842879504) (lf 6913024067) (lf 1008906381418037302)) (node (node (lf 14026940557) (lf 7453376403172240179226) (lf 14026940557) (lf 14026940557)) (lf 17248542897) (lf 974903) (lf 116558433910868)) (node (node (lf 10671595675) (lf 8781650085962545086532) (lf 10671595675) (lf 10671595675)) (lf 42336231399437) (lf 3309867) (lf 918828889500385324)) (node (lf 1315106069256880132) (lf 52232775720983) (lf 3408249) (lf 1008922872817385556))) (node (node (node (lf 1155085) (lf 7453340366678639755276) (lf 1155085) (lf 1155085)) (lf 12282388627) (lf 129207851638955) (lf 1008922873824018516)) (node (node (lf 14161207443) (lf 7453232293481722200100) (lf 14161207443) (lf 14161207443)) (lf 14161633475) (lf 3195139) (lf 128653061980266)) (node (lf 86321998758028) (lf 7449862223) (lf 3244351) (lf 94566053871660)) (node (lf 1351817) (lf 1777753) (lf 3408255) (lf 123153356193888)))) (node (node (node (node (lf 1597603) (lf 909831586185822270) (lf 1597603) (lf 1597603)) (lf 26941055082509) (lf 6510338135) (lf 774704907143184412)) (node (node (lf 1187975) (lf 8781559987581718446100) (lf 1187975) (lf 1187975)) (lf 2556024) (lf 16040935598) (lf 9060679780)) (node (node (lf 84023517546408279781031942) (lf 7969903258232626429990) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 963883583311200390) (lf 3195157) (lf 7896161312436369653788)) (node (lf 14966579351) (lf 14027432081) (lf 3440993) (lf 1053942376416755766))) (node (node (node (lf 13221601413) (lf 7453376393276635529224) (lf 13221601413) (lf 13221601413)) (lf 7449468967) (lf 1585320401457250336) (lf 94567060504620)) (node (node (lf 2214731789) (lf 7453340372176197894166) (lf 2214731789) (lf 2214731789)) (lf 4094009373) (lf 1728691) (lf 94568201519148)) (node (node (lf 720660063086346376) (lf 7674728336952530599984) (lf 720660063086346376) (lf 720660063086346376)) (lf 13893214411) (lf 3293473) (lf 1053928082765594652)) (node (lf 15100813457) (lf 48933972369477) (lf 3285391) (lf 1008918474234003532))) (node (node (node (lf 145136138895364) (lf 7305631306099873546252) (lf 145136138895364) (lf 145136138895364)) (lf 11879702701) (lf 1603345245797105732) (lf 100064618807350)) (node (node (lf 14027071633) (lf 8781559990880253329434) (lf 14027071633) (lf 14027071633)) (lf 17181425840) (lf 16577642678) (lf 116558434074708)) (node (lf 6862900449933387776138) (lf 130305886822541) (lf 3211569) (lf 954857685714108460)) (node (lf 1368103) (lf 135804653084887) (lf 3506553) (lf 116556286427220))) (node (node (node (lf 81000833945388945089052676) (lf 8191264172823892541452) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 1343636) (lf 1062978719843958954) (lf 116557293076564)) (node (node (lf 10182981046450943836164) (lf 7969786163542802956324) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 46734412128323) (lf 3482023) (lf 774704904525938716)) (node (lf 4228128799) (lf 16040730831) (lf 3547567) (lf 918834386387435574)) (node (lf 58827831877675) (lf 66526963769429) (lf 10201653259) (lf 1053965465624068192))))))
set_option maxRecDepth 524288 in
private def p17269 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13d4434821702ca080c2ab859b0a2214c44eb44f581960a940c2823701a213d410884fd02c216160d3852b80da14f429c85bf0bc615542958a1e89eb08dc15280cb00da13d21d0c9c90aa10e3e0288191026e0c4609380f501d609f212dca010405055627883a0823f055408f89131276249c45f88d301d2060c11a804b0512265c4e1854a823f047c468890f124622f40358185054a08f40e4828d145d047e11b80971236161446788b910da01ac0c280e9051a020648f80c10096071410f802f03c215342a2859b0bc2146c27d85110a4e157404d800b0102047c12d8311071e24bc19289308b0b08dc03681c91382161445149d780fa00040a749c1839201b40258237051a275c14681c900da012c11b82a5138208124ebc85d042e08044e0c9f70aa5246e11b890d119a21a403682a50182085c27ac4f50405039648e83251235025e04b80e5119e22e4146857b0a4a16fc2a5804b046e07844d0c1c5123f07dc47c4189819e0cdc49840e5846e247c4518189051a03944d080cb1191268614681890392012c11b80e5119227dc08dc06d01a214ec2a981a70402058410884fc81cb0724036804b01a2265c2a685490b36174c29385530236080407282111382222a48fc1c900da08dc2c2c2a5040a154c2e98549009608dc51e89968af70614025828d140d025e48688cd115e01244d08097019e247419a891f0af6154c2e98585065a0c9448b891b07b20b9c18b457b915e03a415280d1046e15ec29149a1915e03a448682a5046e26842bdc161147a15ea4d0c0d1046e13f4291821109e905560aa8a4311a50186063806082ab26844868835119a22bc51e81548a4701b403782050406071c10889d711ed05560748185054a01b40aa80470a5a174c2918a06934328f411e89a1105a234451d88a2934308f4035818513420a940e48a2f840a15442f18a2e934326844914a47832a110c0e0431f80aa0c7a4d0c23d030a2682522c52f040928ae2178a0587661062297ca050a5d268645c8837018e2682509c23d009606145158a129487244c49d883b117e08d40638a41830628fe14489a0947b0a1414388ae9477031c0c489a0947317842944a37803a0c3251ac191017128ce067836f013528c61428a12945f15d4509437b81c20dec05c4a2d81c20df405c4a2b93ee15da514c44307e1289e05b849e944b08e44cb4a2380c227a40d54a21850a265a50fc205000e053a1cfc39f0171287614082d280bb01744f3855294370dcc4c94a1993ce017227cc4f90aa5285e4f3858a8a27144c04d4a15808e01822e7c5e90b9e12ca508c0471421284e15282c6942300a402c4a0f818a08d44d0405b808e016a4d0c047139a166c2a681e1000e000c4d049cd808e142429389cc8af316fc2bc49a7886e026c4d381aa941b166c2ab4a0b80a2067c1f081288af7061403582c7029e15ec2cd85308a2b145404d4a0993d2069a503c0e9023515b62f4856c940b16fc2aa4a038402280603e89ff8aae166c28849fd80de035411389d693f7138c2eb85e90bcd17662ed85d893f3146c04d45918bd216424fbc5d30a92265a4fac4d5083e13b24f9c2e313e3034c4e045f38bea17cc4c0437f86fe02e24f7c0d109f9264605080a7132126be100809b135e15424f6c5e10a9d27ae2e9854893d314ec4f3c5d30a09278602589e08ad717d42b549e5816a0b4a4f1c20109eb153c27a89b493c3009c02c450f8bc6143a4afc4b309c6257c2e649dd93ba13b24efc4c313022776271895f0be5276e4c089d98faa16924ebc03d010d2756036804b0392273c100854713a7178c2a849d183720b8a2c3c04b139d13f60378037010d00162a2854d09ea13f428085870009145e28b809a800b001402e49cf8392078a4e6c0590002046a4e5c07d04ae143c4e4c5e30abd271e03a8379017127162e98522938725b408d431989fa158a002c00506312706037816f132114862f085209327016404d89930a0126fe2df852e937b0b4c0c982e2937705840d349b98422095a4cfc99f0a8926de0c1811a936b157412b49b38bc215124d8c5e30a55160e2f08582935f178c28a49a980da08cc06589a8935b012c0f081a70a8a178429b49ab81720dac4d4c1a70136269e4c98536934b03ac09344f989f2141403049a38a4a16fc2a549a182360164290899f8bc214024cec5e30a3d266e27e854c933317dc2dcc5e90b71265e0e481e0932b095c04d855d1327178428949918076021a4c7c0a1131b028c169498b8bf6171e25484ff89fe171a4c4c4cb09d61fb427049878376261613282e29307048c14b4981899613b24bfc10912fb09ac13e497b880e0fc22ccc4d709d9164e2ed859281bf037c171458f8b1e17d42cc49798036007422e4977849208224bac483068a0d824b9c4e9094e17cc2fa85c092e30ad415c80730396092410545738bc215ca4b7c0a5016a07024b6c5bf0a4925ae136827a92d302ac058802092cf1314232896589c616a42ed85ea92c70e2405c40d981b2064409b81c087e703ac08b4245848a128a1f6c3f3096e0fb2222c44509cd258627884e692bf17d42f2495d8bae169e2f485a692b7138c2ad85c90bd90e8624384e687370e6c1d080b88fdb17543eac5f50be51f463e887d507f61fb23e8c3fd07fe1f42123c3af076200820e6c1cd048e07a2270c4c309c1) (ReplayFast.packedGroup 6 0xa0404b85768acb16f41024097812e0b1c02e82810aca239446785cd819605ec2e6821113de05840fb823511f207142da45cd846a095c2b089eb134207822b2c2350392159446988c902fe032c28c89eb0235172607385568acb072411a85190a8e274c1028201054a159204bc2c700ba0a0404b857792762344491823b054a072410282998aa627ac0f04291852212e414c40978aee249c04b81910b7f096c0fb827e8aef0b1c11a805d0502072428c854713a6081410082130aee0a9448d4577839208d428c854713a608042b2c21303ee2402163c8cd12260614486823b054a017414082c70aee159414d45bd8aaa15e416345b793ce016a030c04700c116d606589ac8a0b011c28245b38466278a034c0691395001602680048aaf08ec2ab45af81920e521bdc05506f516ae0be8a0e8b5308e44ea405f808e017a231c4c508c5053e035814e83c3012c0f0420180da08020a8c06b02a101f6034807c862f013418b415380d6054a0f1c04b03c5079602581e4823b012408e407f80d201fa1e3c4c7078d0f1626383c4840b01b410243c3898e0f0a232c4c508c9117e262845e88c3131423045a38bb616ca2bfc5db0b5115162f485448acb174c2b245438ba6150a289c5e10a2513ce2f084f28a6715fc299418d8b4606322d0c5a30b41165e2d1859685d31724174459b8b9216f22c6c5c90b6916262e485888b0317242d544fb8bea13ea2bec5f50b6d15d62fa85ae8ad315f42c645678b3615a22b1c5bf0acd14f62df853c89ef178c27b45418bc61502271c5f109c5153e2f784e28a8b179c27145358bca138a298c5ed09c514a62f584e28967174425944fb8b9a12ca174c58105d1063629a818c801713ec00544f789ee002a279c4f3001514960628059808e016228fc2a5030a08ec16345198096289227ec0e9009226da188c17b06210e860398976811f01bc047408b80de022a1a7c075069d07a602981e8841f01cc107420980e60822105c07304150836039820c824f0144093412d80a204b2097c051025d02260378088810f01bc043408d80de0232095c051025504a6028812882bf01c40af41cd80a6073212dc03702de04ec0aa40e580ba233412d80d1121a0e8410881b509f9026e29285bf0a32039404d43a18326034403781830092243c119806d01ca265212dc193006e243c486815502c2096c109837f83ee23da19ac25106fd0396027836b01720944490837106ea039212dc23300da03a40c18257066a158a08fc23300da278a02ec11f00ba096c489429d82f60a7212dc25b05b90e3e06884fd03b614c212dc9270392234c035893b046a1b0444b825b10ee030410b802d02ce280a12dc8d30d82225c0738927039201ac49d82350096207c03780d3071e20ec063802713c2140428185e10bc613cc2a2854f0a3e002c4e789970402115c26c82830422084c10a8901007a021c101c16101ef03fc06cc3a912bd017608f80d901ee15d411b805d0406233442e88cf119201a410b81c904020e844e44203830a080c025825b106e21b447280c7004a059402cca0900b1096e0358237054a2692101c06b046e243441a88e310d20a940638165004a085c12d405d80ba233c436890d106e1b044498167018e061403580e713c214042f0852902a10176360823700da080c44588cd105a217401381c9018e085c02e8200840701b43608237030a0a9410189a58392275c10246c39046059c410420380da21a4448821701ce059c101852f029d1b060c880510262269207bc0f70ae90c4603580e702c6053a07bc0d9023e0c44467883701ee0b72282c43914450f8e22c8020853b031c0b18a0913c103de48680c7009608dc03780d301ee04c4449828513c2140428285e10ba615142b081e104ae071410888f9007a06d404340f7832224340288127002205540c88051024e03ac449802701ee04b4063804b030a01ac11b83e312660f2c4f08507050a16fc360856703720a741ff86c287c7031c1f183e1125e286c49a455b8b92156a188c31105b9152606384f9808e13e2188c06d046e036408f8a0103920c4409885490ba6154c10282a5105a222c503899f00962882503c0c713c10c460c8805106210176025805c9403034c036823701b2047c41a88cd008e031c0c282a5140204c4448802701ce016428085e10a52153c0a781610a4528060c88051024e03ac448802701c600441528185018e011c036815502c2053c50c852c82ab034c0378089010e05540e040d981b215d6468854d121d15460288191026e049a2a6c92309eb08f4196c06b03920a9410285510bc615d40c28a3081b3047c27a80d9119e0cb416e4531806e034403784fd0112121c117432d830a01ac196451b80d6153419ac59b0a620542196c9a100a204dc0c8812701d603dc096804b046e0a140f0854d0b36146c1968931019e28cc04d893506da0fa4497432d91260cd41968933079624ac1e086c081b3036416e49f793ee05940b1884a93ef21840b3888c939308dc4e449d78aa6174c2a4c549009608dc51049c98196095a4e1c21713c527061428a1281b3014409b8191024e038c0e4823701b205842ab81c900da012c11b8285132e15242e985530402084c48dc1f71195155e0368185054a29140a740d981b213c416f44f5846e2434466806d030a0a941c788e30196)) (q (ReplayFast.packedGroup 6 0x285202bc05701b200f4063823305e2018207ac0c7072d03662bb81c9009608cc03688af115204e4098890b01ea223c108821501ce281c01385010a0613cc4d9899d03c2161c26c828308ae036401f89030782040206cc81b01a6080c043405780ae178401e80d3032608ac108808702c227c410a81c904660784141858709b20a04457804b00da01842808503133a00c4444881501ce009c27980ff08ae0362115c1c904661524100405780ae07ea07ac0c7039208cc0e38201111e154c4f38a06806303d4093400b8016033c060803110fa0cdc41040318016033c018882f066e23c2018c0cf017601a402e803110820e3c01e822b04221444045422b80ba01a4018838f039208cc100855313a627ac2af81e1050222bc41586c105b20964273822b07a10e3e0e482331062084c100855313d60784140838f10461b042e9438f8a9a20c2018c03102de0e3a288c35d058d00c60fb803085d70d74045411d915e231a04dc0b705a500c6067833711361534484400b80d20724119805d0136002c430882f042e08042a98a0d13d614440f0828100621b6c45788a700fb06740758126806321844fb807d1119002e0e4804b046601b42f48821042e16a41008553141a27144f5851103c20a042b186c11056060c074811d13f20f4c18a836b107e0c7c17282eb001600c441e456390421b0c03e88228537152c2b1829a8bd307dc2f4491d915e21522f4c1c900da03942d9821710c501f6016807c813701a404d85e9105e03940fb88e08db704cc24f45e9839201b44f882110b65174e457882a813701a40e4809b06fe20ba2e4c36b092602e412888f4893f22bc453437f80da17242d9409b80d20174069809b10461534418803d06fe0844043849f036a174a24fc8230a9a20c4457882b06fe08441e8c03d01a6021c045819305b206d4273835d0906210407a84a5024e211c167849e813717a410889ef036a084c01b80d30422022c48e81f701360ce4198833712160f441b083c109061b6a48ec1f7111d22be1448519134613f22fac251017117a6034837f8392047a04dc1f70662240a034c09b11c6032c1bf883500d2011c065817b046601b407288f7007a17a410885f502c2021c06b891d142a1bd628085070a12144c29e831903560e4412e45f5819617c60d385ef8a76279c50a45e9846601b412b85b30ac2000c2db45e782f6058c01385248bb70d6c04541c7838e00a42ae437f81360dfa034c86902ca085c119806d00d2000c2d945d1805e071c03e89ff04010dfe1bf88e28b9308442d5c17313dd0dfe065837f01cb01b410980e48137026c43485ab106a009406082170466095c2db85608b570dfc060821700da03960e385b281370394140805d03261724448854d11ee16ac04d80cf018e247419b8834813700f4069806f046601b404d8835004e016c178c50906321742177c2f105de13021afc03d04560d7c04545d181a606d42e8409b8502064c09b88af0092060c04d84fc8b57064c14085c91122153447b803d02aa05842ed88350b5622bc147827c8bb7064c14085c9112215341bf45d381a60b1c01e822b0116120c37a45c9846627c412d85e3042220d409880c7115e060c4e684fd141a25b410085070006016a072c0e5106a031c02e857711ee1724448816f0ba628522e4c8f7018e009c02d85c9036a174a1cbc4a506e20e5a2e9c509063200f406982330ba326e404345c9804e031c02d8503133a039c01e819302aa058407e45ab804e031c02d80e70a0228e40c181508aef031c11980290426071c2aec2010b6e154a072c05d0326096c2ae88af01ca033c19b891c8abb154407ac0f504f9153611982130066025a163c2d909cd025e0e3820103aa150c2a9405d80ba0a0416380970aed126e0b385c8812f025c16e42998a9e168421d4121846a0304017821f00d1025e02e82c70242233c04b886d01820a040f28837004a179c493886d052220dc11a828103c2001c0e288f9053206440b38893026203ac2e84299804a03040c285ef00b5079648f80c1046a071410f81e1136626d2090c2c7046a025c02e82810392048442e821705320802090c1c9046a0a6409041c393d61462090c20504020a9410b8876812f0b1c04b893b0a9a234204bc097058e017414085db119e249c41b8185018e048447285ab053a22e4449803b038604d449985051262035c0f280030a4a016c0b085090936021a0f2c23503c216d44d981610aba079404341c3850216ac45c8927018e08d40e181e100060714292805b11f2058428485d309370c640f2c2111391070e14085ab1172249c063854b133626cc29e85090aba069c50889c902c223e410885d28243031c493818500d608d4037804b0502034c14880510bd204840988893140e140428489b30a260c640f081e506d6095c0e181c50936084447c8937007a1274010808b0906116423f45e98522064414085e3112617a40e288f9007a05540b080e7124e061450385ef8a0217b651c81508bd724bc19189308bd306442f18893004e031c11a81e10bcf266c284805a8bc700ec2f145e5818e281c02d88930046178e0b781548bb70b1c04b805d0502176c41d85190bc3266c28480608bb7072411a82810a32151c4cd89d30a12081415280611059174e07589910ba309e42dec12909ba0a4a04bc2c700ba) (ReplayFast.packedGroup 6 0x28e411a8a411172046c0988893023f039c08f411b809608d40358837004a016c2808513136628e452088b9032604040f08007023604a40758893023f059c0a8411b823624d41b783730bd5046e1b583e9125e0dd407b8936820320dc012805b0a06267414081270d82038c44980e982ce03f2060c00b00d208d44678081106e290445c805d01b2030407440f585060a2c2a0899d009607140eb81e309ee0404228830108d20ea417484b281d3064c41b80d90bca178c0aa8503112605844ce80e7004e03f2072c25112c50366035804b004600ec01e803f00b6224c47c892b0a06039c0e2899d0a8213dc080830103ad0306098889305e2281a040c0690016233c030886d0102060c45c80d901810206005806110da01a446780c101020366360828103c902060358235117203a404040c183ee233c436889302ce048447c408185120202030c05d032616fa01bc36b046602e44988251126e0c941ba892e801701a40e4800b042e030408f400b80d2002c42e81c900da017401b81a3019603942d988cb042200f40308179013205f40c088a311ba0364416811b01ea035c46c813902c206940478351142a285c1ca40f5810e022c0b0813911b20df407a413981d604e409a88db087217bc0d64139824e282c14088db0a3210e42a5853d0359046e03081790392032c03685b30422039446582351116281c28089b313da146410282810542263401e81a30405036602880e5119600f403685b304220344045837f06260e641ce8a2a80c3032c07288cb007a072403685b304220184416811b111614bc06b80d911b1046e06582350096009c50385250a02141c28481610a2614f418c80870356097406b839111b101860e480cb00da16cc108806f046a012c02780d113de046c0b089eb135216d40d3858706d60a2429f88a30632067412e80b90926094446f403780d2002c42e81c9046a01744648193006e27c42f182110262080445185530512070a01bc00b10ba2324034805d006e20b42bb88cb007a018404c809301a6064c0e482350582222c50385010a1626cc4f685690a320804102828105120a0c108821511460aac045857106a2063428888d9006204e446d8433072900de0c9825b006d02961be842e80c3064c11a806104b6178c4168131018e28fc451406180c2033c06388d9066e20b2030c88b01a6064c037806d046a012c01b882d140e14044d985130a320dac14488a300a202e412888df06e20dd446c832311ad00de445854d1235002e034805d001600dc065806d02f608d402580a51042285428085091366144c18c858706d60182052c91d033a05ec0d180a513ee04cc2b140a5819608d402589a9034e0dac29d853f13d60c642c3806184ba124c07b8880806f002c034805d006e01840bd80cb039201b405285b3042214bc05180a1071d036606c8a14871f032c50a81c9046a0e3a297c03b0196129604381610be108ae21c8a1513d206a206cc0cb00da08d402586f4814b15dc0bd80cb039201b411a804b115e0a742d98889111e0844028803d014a035c44d86f50a5d02960378087011605844d4852501b200ac1ad889880c3032c0728831007a072403685b3042205ec457882b033a157c0b08163010e208c05280d71082158c09a8843087206ac03084a50455158e075812705020a6e14d85188abf032c11a804b1352069c1b5853b0a7e27ac18c858704ba124c115c0f7108d00de00580690456034401b40f586ba03d227ec28909f9157610d85d080d32334034890c888b11141b68055128108ce119836d00aa24ba2a4c56b0a6914be05d8a14888b0dbc22281a1128d11161b5837107a302e4128894884670dbc11981a1126908ce1b583710172094449b403782f607240258337006d03de12884a2806f00dc02781a301ee0844109808702c20c4c11989a88627021c045806f06260d841cbc4e505c50c4e182810503b20082119c90906da0ca4483422b8016032c0d1806903920dfa07bc0cb023d03d62228a2a81b30dac44d836f06e2227444f81a10be90186119853f0632097202bc2110115002e03481c90466002c063805700c20364430406180ae002c034806101e9036610b80250ab901860e480d9018e247403086c081eb015c00580c700d20724025823300da08ac10a82171026212c48e80e7004e281c280850313ce26cc4f684f3133a07842c3820508ae0a2c14180f510fa03dc189832310f503d622b80e7102608cc03680f501ef145c0a480f681eb0b941b5831306de21ec43f83e9063d0366063823300da270a02bc0570016031c03481c90466017406c88af114e067407a80a3142a0e3e28089b313da0784102828105420b4a07ac8af114e03ac06380610aee238401e806f115e229c115821101160d440ce8051018e0724025823300da04bc07a88f106b623ac015805b0a0214244f389b313da0c642c38205071e145c0c3814d11e613cc1f482e711dd0e3e2e4825c81eb031c1198a150a02142c4f68569040a03d415088f504a20b4a030c28100c2146212cc14f0a5e081206cc057001615dc470803d103201a40e4804b046601b402e888d01ce281c01385010a0626cc4f684f3133a07842c38201040a115c14084d90422085415380d901ed080e0b9808681b30a840b0898f010d015e005806900ae0172030c99b0a12))) (q (q (ReplayFast.packedGroup 6 0x71c4804001805200240008007006b07e441640078486001c05080db01aa0374410882f02ca05ec01a400783f20b5441788af105606740288243000e20840b2817b033a00d611c8035034e0a8429d89eb00b3287428c400782f608e40e4806d009601bc02c80b9000e0552071c4fd1111016611c806d009626aa017c17b0306229a003c21106d626ba000c02904720724036804b001200bc06d80d501ba0384416883b105e20840be8841054a05942958259040a001c0d4800113a6143428a838d00fd00be014802f11a60a1414d402f805208e40e4800900b2038c0be802f02a608e42ae8137047215740f9811b11c100be11c81c902ca20bc47482a5040a154c2a181f311c200bc10d81d481c708e40e480fd01c620ec152849b031a0812071c2390aba04dc11c81c9054a155c10280e30aa627ac0d6814b0aa103f603b82390392059c09d883b0d860a9410280fd0aa904ee27a8897027622bc45f81910ac506b651e851880b300a411c81c900b206b40be803302a720ec15282050aaa26fc0a941ad80b200a411c81c9006620ec1528557040a039c0c6c555104603f62bc80fc82970a0428c413783e6240202cc009005208e40e4806d0096016409b817d029620ec41082a500de08142a989d3138a14542bd836b1056014405c819f108a0ddc2518846829708e40e4818d029506ae1428518831b05840c6413780b205840148239039201b4025813710762084152818500de08142a989d3138a14542bd836b105606960288a34826f00a411c81c900da012c004804f031a21dc1528185040a154c4e989c50a2a15ec1b58855032204dc05c82b70c15063613189ee831313f445f405982c20164014417d830a05ec474415582c227bc043882f0076058c4114059801208e40e4825f00b2052e43b8121854a0614142856480b327bc4e0883a805300244668033106a00a4434812102aa238c0bd814b017a009402c415580120b540904151817a009402d414b82ca0b544714121806620d40148869017a009448688cd12260484003850100b50486466890d006620d40148869017a009402d816511c6059c44889130a0215cc07ec51f05021b0451e4029801203540198835119a243407e88e3018a04840018913029600a401588f7122e053e1af8056829705ec2924003800e140402d80010006155a003c2a5047628e44f6814f000e0812090c0d502c2058c448803b04c6021a07ec00900662434466815101fa20d40a5816f1122039c013814f024214b20a7c2a5030a053a0a8c00900662434466816101fa052e41a89fd11ee00a406a823b054a148c09cc5530243279c02f411b84760a9401a40fd85aa244a07ac2cd017103a612181a1145901760d080e480af0b5c2734037822e03bc13d403582f61612016c02d00ad00ce0fc800980122344491890f00ba00cc41c88af117a00d4473817b006e030443840698a02285201bc06f018a05ec0ce805100d608e40258a150a0226cc2898519050200dc06b89430bce01a444a80cb81d604ba01bc445006e250c1918940806b248c45788bd047200d405d80c9017a250c438806f06462504068894908d2161c065899b02de142444a802700bd03460ce80510669032e11c85a90b0e08444cd80870a12008c02f40c3933e017a01ac8af117a067402881c900d608e40258a150a02140c4d989ed0a1e267428c8587040a0a04360889501ce009c27982e5006a21c40b3855d01fe01fc47e83bd06a20bfc49e8061808a0c3201ac06b009601bc0698035128200dc23485131292061c0728946806b039c035832706460c844a28943127a11141e08513029203fa019c0090066239c491805d006a0334065403786d60dd41e84035921e2344473803510e2059411c8036806b01bc06881f702f6243c0e4806b0472012c47e8331066e0ce4194893d128625144a080350872111417385150a26274c27b8537040a052c0d44033801200cc03088710186032e19b894280af086c04b40338012248c48788d1115e22f40308871039208e402b82810a32151c4e98201043600ca034c36d06de25041f4894680af08e4360889502ce00de2ae803383ee23f2005c03301f90026034800b119e017400488e502f600dc41b805710da030601281650a49015e025823500d6032c0bd8a4111720a7444980c11262036402b40c181d614144998135141624d41b789a680af032c06b80c102c2069c292853f00560c64495825706b6015a060c0d7010e0224108835b04ae24ac2b0802b0b6d00de47288cf006e0594090891e810315241544037806e1734436403790da03440378235010213f445c819d009e05ec065806b103a012c1608281050600dc099889301ce058c0d3853b0a7214fc29b89eb13620c64289831104ae0dac15d82a9017215bc128855b126e088401980f4806f0344037819d009e05ec035812701d6224c0b181a70a6e00dc289408182f6032c2938521063214dc12b81a7042205840b289ef10d900260058009018e062441b400980ba064c034800b119e08d40408837148222e4060886d004a016c281899d023602640c38935001204c444980e701d104061c480f6801320dc012805b0a06267428089b30b0608d452088b90202078400480070272224c075812907a60fa418b892e827320dc01280e8823720dc012805b0a02) (ReplayFast.packedGroup 6 0x4ce0ff848f125104863f684ec823f090c169411d869a106a07fc287116503f6228846081cf0e9c1fc83c481cb11b42ba85a481c710f42d085fc81b7076c13d40d9821209f2068c10f04f903361d98414818703b40af40c1891e13aa05fc3ad079102ee2bf85ba813314c427f84aa812f165c2a740958bae00f2049c26d057102462c885a708be12c41e1408d88120f2a03fc26d04f901de135806880db019c0a2406b88120f22034c4dd02460a52025c04b0789018627881b905c1017e20383ee80b7056420a40598b3e1764270404b8b2e177c270403f8b260f1201ec4cb09c100d60ed896a8067076c012402f8812111a016c9fb09c100ae13682b28053072c10540238856002e1d9841280130ecc2128412800b03b40c7816b02bd000e22d83e2800300240148001017602540018033106e031406480bd11ca24c4436802b001623e401e800480170b540e28893004e249c14280c303c1000e00080bb0052002400180c5019202f400588c911b22174011888b005700ec002c005023d008e16a88d3004e0a1406185188017000400180bd018a025401480090016218419682d510ed002e00080030192031405d8009001600ec01182d5005a23c2011c00b0002000c062802903920254011812111d1008e0e489f1042208042a989c513d6146414086c1147a0622005c001000600a4004800b048601bc06480c50392024404a80bb00960b5444688f101ce009c24f819d01a20dec47a88ef08d2161c2d48547042213dc17388eb007e176a005c0010006031401481c9012a002c474888d054a009c09c82048017000400180c9012a02ec0148009004600ac073832d004e00bc01e8901012e0844005808d06ba047a017c02703ea240404b8211010e002e0b0800b133a140c02f402b8392048444b4023839204844a74003801200d400080290012008c001805900560b5402d802e80b3000c02c803b01760b5441780cd005a210202cc05900b70674075813303e6049c147827a80b302ec16a803b093e033408e802d80ae001611482ea80070014001802b904202fc16a882e8007024c04a82d513ee00ac07381f3005a02fc43180030bda1472016c861005a2382017c91d017e127a002c2430126025405d806f005e208c07382d5000a20bc0668841115e20ac0ce80d106f6211c41f84690a36161a017c2d504c616aa011c00900520724000809503f2008a015c88d017e212a011c121107500164118163105d000600080090052001401588cf004621b416a88e502f60302011c05b005e224c12188cf00de035402c816f11ca28540bd806b0096140428389e70a4214f427e81a9117201440ce802306d6145c11f893701a2039449884371269016e467816100b221b40b282d511c9016646780d501b2021c1148056805f233c16a85e711c900ae002800100520024493823d050a00ac0fa88f880570714508899f03c10096135827a800b000401988368007039c0054001805200240008003000a00ac42e8025102e0b0411c81c900b614044d989ed0a32081410082bb04d21524155402b81aa001401780590a02284402d88cb0056053c46a405981aa01bc1218239136614642c382d5051223244518181004623741c4838711be11a446b402f81aa01bc1218069047201b402589b30a2614641b582890046228a002c06102f605e412182390392001416a8861004a0162002c06105aa0354037818702f602640bc8243047200bc4798051004603941c388f511de11a4002858680c301dc16a806080b313e410282a100b614044d9805880c3072411c84f9040a0a841218a150a0226cc28c828100c20674169406184722474060806080ef0b54121806f01aa08e4025806d142a1404289836b004607244f682010422141c29e852100c201dc2f380e280ef035401d89bb010d018652088a6804701440ce80b88007000400180090052008c469885d004a016c28089b30355008e469802302fe232403085011422016c465802713fa05bc4454061847207244d989ed0a320b0c102402391a6018446480d50472072414285190a8e152c4cd89d30a7a142410081a700b608440b08023010d0186469823903920a1428c85471336274c284820100b6084401389f11115000e0008029047201b402580090006035406e80e102fa03f443b88e9129e00940b288af0bce08ac02d88bf112e254428080eb026a282c289836f12a5001e0cf8126800700040148239039201b402580090006036c0c2817d000e21dc012805b0a02140c4d989ed0a1e267428c820504020a040a4814d04361b0403f84f31202225c1a882e501fe0ef417f80611299001e0c2881f02fa08e40e4806d0096095403b800713e2225c073802700b6140428189b313da13cc4ce85190b0e0814100845709b20a9c151814901fe0ea427d85590016088a08fc2db09cd036e00480290002036c001411b890611fa06dc0db0236270443b80c111d1046e11c80fd11d2179c44b803b000e129207ec23903920a9427c820481b7036c4e08877004a016c2808a391366146414086c1023e225a06dc19100a208e40e4804b00de01b4131826113e202e41b589f90a2e28344f3820500b60a940138896800708e40e480fd117e0a94001820502c2154c4f38a1100b622a401280da81fb08e452040db93fa2152003c211044e)) (q (ReplayFast.packedGroup 6 0xfac0cf8105024d116e1b28418844b09ac11244578b7a0a42229c15708290ade26e82b687cb0414010427784de09c40104121899600f4160812084eb09d413b43dd87ca0f74260427784ee0082222c123052110e6084827e8837134c3ce40ef81de03c426043bd89960ef207ac2cb01e90fa6014802a800f0fc400383ea82e704dc0b9415982b210621f1c45308e10f6e1ce833a87a30e4413d414d891e053401e43cb891225821dec4d509ae1e321dbc48d01750ea60ac8272873f0ff43e74399811605d21c6c38d0da90e561fe83ff0eb50e460ec81dd004101b6203806c85e313744c14219891e02ee26280bb0a8a14d417885c30afa12a41098388817702ec2e185a70b72074410c838885d30ba41c4438f89c225740e8438d87f61b82108c2110b81038e07184ec843b074c13d40bb88a612a410a821d01760e26229847286ff0e641cf437d898a0bc21bbc15906ed0dce1b9843a86f712444c582d686f30ed4260437586ea0f121bbc26d12e225aa1bac0fb04f90dce2d085ca86e3123c26b84e886db0e0c1a7417782e605dc069808a86d71344266878486cb0e0c217435f80a2013c0a0435b88aa1234239406f80e201bc0bb42e785ce0fd2120c241041508fe247823e853b0eac14e435988a203f42d285810faa15d42ee82d704b20f541134357827a0b821aac03b01ab0354043435187ee05fa192c32513320cda0c0c30303010cde24c84d309d10cd61818090862f0ffc3c742f7862e16b20c0c4c7030108ce17b8232865b0fec1ff87ea864b115424c847084e709cc16482b4844301ec110431986f2111a18bc597078d0c4e17c845c812f025c1e3431185e60e041a7430d85da0cea180c3fb0e550bfe26584d310090bc622982eb92ca1182114c45304510a8615083ec80b3016421e42e98b7615fc10242e7816a049a172c3b500410b6e2488988819f033c11b8994835b11440d642d789a6124427442c3891e12643fd42b7876e1302155c3ff078d032e0658142854f123c4c4416589220592152c18f017102562a28094817702ec23042a384c608c211cc3fd0da5032606482388393133c0e4425989a60962115c191045508864ad82208543073c360429d88020f2214dc40707d904b613682b4819704b4065814483930e9c14d83fb03910a6e1fd83a707b50a3e07e846108a61f12145c7e306061f1a140c3ad0829097e0cd80c284bb289c24e40e588a203f424880e484b7096c33b83fd0ce5096e1ff83fb0d110966248846a84af12fc25c83f4848712ec25a83f0847f132c274423d80aa01441d583f08477014c028826b052d08e61ca85b70b1508d61da823385f21302115c131025108a6298859b08e1089e26684e0844b1374260420588a6117a0f0c17502e600ec04541d7868a0d9a0eac5310b120d620e7c4dd07d500460088a36830b0954254413b8afe1712097c06f00e6098c0ed822c800304bc000864b0c6619bc26184d10c1619ac0ea8665027613842eb81cf030a188415f817e83ab043c068827f097e074c0c28621057e05fc4b383f705fa0f320e7c1090c42071e15f854482770fdc1ff81e10ccd003e0de82e08013230c14288b6800300040e7813b001202ac05480a700e61924317800f0d56075c16984a102661a9a007c67100f61a8433880a9014e01bc00c800f038e1a1c18682d306060b1443a4001838e002432482bb027609a434384c70002075410280810d4d081603a8073090611fc227895f09b21a920eac07500e20e9420c4081898e09a41024001815602741d1812f001204ec324869b044a1aac3388687098e01d40378019001e01cc038839301020004350830d06060752040c2690101089633886870032003c3558393061a0892040c1ff01020a1c45d4225844a0c0c350422580de01cc43c892d042e086c49f81eb120907560ea8289123107560ea885706a621420eac35506ae23120c4c859051221aa0b8c393053104ee0048660805b04ec21e400980ea130c0b882bb03aa062432b81c70c9e002432984cf07f600b2111c1bd05c506260b882bb00ea01c40c4841684231f5427541d780ea01bc24181d682670b140994205858a0202101c30308bd080603a8071082d07560ea8201038e193a100c1d502e20aec26185450bae071c10083fd0cea01d403883b30312106a100c4d109c1078e251848083ab05c40ea83ff034d05c631884d1038e18dc0b8861f03c618f415e81f387fe05fa0f2c5d709c1078e30280a9014e13c40de82d305c105c603780710c0a06d4084817083c306f4033814283af0e741b241cf80de01c40e741d589a2133432e41d188a611820e7c1b902e9071e03a8071038d07262c783c4838f0eb420c41c58a6213fc25341c38b8e14c20d6c5310b02117a040c2bb010106ae0fa827e825f029c00b8187025d06a62b38508834f0aec0bf418d8d820b820c4c41d058a277a0c3c07500e228120c2c06f00e206d40b841839456105a01fc03f0a51060604b83c282ff130c016417d893215142fb8164810307fc040417b839e0744260417981420e8a070c0e10745042e085827e82cb134c2754163832602e206ec0dd032a02e20b0c241044a05560e5820882a717cc2ea414f863a00820a5c0510295053625484ff0bb9052e02a83ec829311a4429413b8b42153a09cc045004104de0cb80f3025d) (ReplayFast.packedGroup 6 0x1c1a02fc43103be0ffc1fc82670ed2017c3a3814f804a07b4178405f83be10c41ff83f90ed2099c12a87770ef21364172805e818f11440e7405f87fe1de43bb806707f21da4321864704aa0fdc248814f05ae0e24275841d084610cc1608237076604ec16e899500be0fac1e080c702620c8c412414f88a2053a172c43104ce0fdc25c84b70c92191413d827d03a607740ec80fd06a60d642d282c1063a1f5416e84d50541077e12a84310eca099c3af876100ce1334228849103be10cc16b814f8bee053c2fc41df88a2133425381cf8b8617140a7c5a70b46077a092c4fd039e04940a74205857e0af43aa4097898e025a0bcc37113b2081205ac0b502f107fe0ff835a83cf03c4172419b83ce0b3c22240d383362812044c0d300760222284c393094d0efe1df802485e309ac17845078ef61dc41c987588943128436c445f89ca0b7a1c6c2bf05d508e611c86ef0dbe0fe43734239871a0ffc11c43658d9a1b3c1ff86d0855325bc217413b88a2129c09d845e84430afc110426983fe09a416282bb055105ce0b9813e8093016c0ac804906c909460d0842e81af13941b0836701ae021a0b1c25102c50e1612e84a3070a11fa107c17b041d04e617781388a0b28a41fa45038d5e1ac41ff86b28a0309ec4be8041022d099e13386be89fb13741f744fb83d60b720afc183017103e607c815e80df044c03744f989f20fec1ff868a89f319d41fe8678874f0e9c1fd83c4830702ac053807500e2060a114c4c5045104be0498001825e000227bc1c70bed13d6049800083c702ac054807500e6078a049c07300e2024a279c01d0772108620c842108250cfe19f8427082513b637783930da1077e07e846d03a6077c0fd44e7864e0fd226ac41d05ad12ce13082de894b096c34744a187fe1baa24fc3ff0dd909d61ff8728828b06d40a240c1818227640e8425f81de008210bc4190337097c209409181220792026c275004101260cd8216808f011c024804d1051127607680f10829126e248849789a625ca237c4c70a89119e0bd82088843066c0af423d850a21320cbc289047903ce079819687031fcc3ec83ff10090c7e1c082f3063d0efe135804104f90e2624b842109d103ae075812a8633109c18c84128247048c0a1436f821e09fa1acc2770042040c13e42eb898a05fc25682ea8507043c20583cc84cf1ae41ff86b683171cdc398818b04ce1cbc22887350922139414183590906169c38c845f06061c841b7827e86b3132c2e185f709520d6427542838e6e1cd439784cb09ca1ccc2478283090e1bf41c485c30bee12a41ac80c0871316e41c481ff12d61c32141c7350e66123c39b872f0996139438c848904c60b7c16080c10bee17ec2d385b909fe0a0a133c72f03a6099c398436f821e1ac2133c4e50e6a0d4c13383598582126a0c5c18b0e6a074c39787370e6203941a9835903be0b04142872b0e121374135829284cf124407e813b0951062e0c5873504ce0954131826106de0094384436f8dfa1cdc26584c304f625ac137870d04120b1415d85450b8617dc25480c1091611ec39942678e5e099c1b7802504f609bc0f442678e6e1cd426584c3014602cc1b781df049a1cc416e845109220704236827b04fe16c42c68267021e169c2e785dd0e42117c1df822686df07ec03386b0831712f413d40cf86de062c06743d78b1a17ea1e9c34d08250d4e0b289d901f9063e0c7815e862b011c4c94283894e0d4c102423d850e244206dc41f0c2103663ea82d6804f009c344805500a2184c06d80d9097e25ea06cc6990c261a5426180d881b71a643098695098612e406cc0db04f60364349863b03a6189c0e4c0fd02cf0afc4b240c9880208f2025c4dd0475009e34a804b0caa014c02882910582009c34c83d3016202b42178697016202bc02a849105b6128c1eb83d912b1012e02586130d32133c1e98053009e07ec21c827f04c6189c087863b057e096c0bf404b83a6009c34c84cf05121a4c22884610b4a16042ba85dd08de0f6411340278c260324025802702ce04f44be8655050609fc34981d30d2a012c0138699099e130c23380fd0b4a102c27d83a70ced059e02583f70d32133c028804f027e03ec0878677074e0f142cb85df09c21a62064c04b0d3201440278167027e03ec0644167815a027c02a8051002a003409e81b5110e01fc13f862702be076c450808702ce214a064c10f039219da025c6130d32133c1e98051009e050407d80c90cee096c1d3804a81930144027810f0281009e1e980b1015a01540298051115a009c45983d5085e22d2013c05300a2009c442861300aa22b40278827081604f433b88a5018a2854285856906660cbc34a8693116222ac18a83030b5d009e3098051009e03ec0a0840b0cee014c413802700aa22b4199832f0d2a1a4c45888ab062a0c0c064435386a60f8a24dc25505bd11ce1e9825b0d0a0fe434c40e589a603920ebc48303ad08ae075822a88e313142a2446b84e209f215bc2bd0a89054e0a9803c84eb09d415b442588261064011819b01710ed61da82fa86f313741bc421f884a033210dc07508d5085e0d082b48427084c4928873043623fa109c2170426087c437421790ca085c47d4197832e04a20e5c1cb041911ae176802088d312fc13e441b89da166420d419f897a12d412180d904fa)))) (q (q (q (ReplayFast.packedGroup 6 0x240fa827b097212fc4b5800d0012098c025805500a21874301860901620aec0bf83f707e208c2006c009001a044c0d5400d801207d4013804b002a003413f827b022e12e40644027801206ac0138009009f07d40124027809600540068117013e0024131808700b61804303802705120a1c05680af0096184408c800904c6180c30d85ff00aa014c02783d9032e20cc433861705aa02f403c849509260c52056c04b0012186c1af8255042212a2013c04b0c0e184400482630c06015402780af07ee0ff4013896101a2036c03d80ad0c19036e02a805300a2216c11e8853109e0f54080818881a30024131804b0c06186c02a805300a2185c24686190906183403d8149109902be25285d900960024131860309860dea056c30907b5016e30e804b80b600240fa80ad027e012c057827e8097126402583f701a211ca057c03d0bae130c087862312d60adc33140ad801207d413184990096016c09f802707fe00f42eb85910bb202b407d827e815b130c073863906f61892025c3fb0806016c00480ad04c607d431a840300aa014409f804b04f6188c32684bf09720afc268835107e102b6013805b00aa01441ff80ad08d20a6c0d182a8815b012c072405b80121aa413181f504aa04fc1b7896b0c5a1a14102846f0b861314254400f89e2003a004c05b09e20b8c0de8405009e014c0fd81d308da002426186030c2e18540e4860080b7016c0568333065602fa056c05b0012009c027805303f6074c1c58051066602c405680af0876110420e81a30296050c06d40af804e014402783ff04b6183c20e8143034610fa056c59d0b3e169c2ec84e107fe19ec07e867e80b7016c00484f100aa014c028804f08da07ec24c840501620b8c0e980ad09aa09f403f84bf0972141411884e10bae169c0578615084603f4336413b89062582056c4f105be0b0420284c300aa013c204802f0676107417e80ad0c7e109431440ad883a276c232405b80120154029804f004e016c19d82fd03f6074c05880ad0612034430d86150c2e18341c9813a815b009c056860f07fe13842eb85a70b220f0c25884630c2902c6264823b01c902b6236802700a2013c09f8141028603ec0d180ad07fe0aac2ca85970b02177c2708227095a118c34e40ad8cf618d433f8623057e0bac266825b083a009c02c83ff018a19ec33f8623057e06b202dc32f07ee0024029804f00b604fc203846d03f6074c05686250d1a0e3431c40ad83a6101c205813f07ee014c02884cf09c2175c2d38591015e02c4056897d052203ec16083a708e902c61fb84cf09c2175c2c8840b00fe03ec09e83a705ba0b0423a40af8c5203f431540ad89c2175c2d381d3015a19b407e8668815b108c0d3405b87ee016c056809f079e070416e82c1098d016e1fb840f0c1e002402580e509c217543ea802701620e9402d805903460b7416083cc80b7107412b804b015e02b400a800d04fa045c02d80cd05a6001416e40e589a2133432d40b1804e012c01e80b10bae10742c8825706e902c601e85d70bbe16442d083c5087a03ec0d1807f015e02b416982dc8013014c028804f03f6074c354869f0d46002432f829105820d4a004c6a30d52013c02981fb03a602c4057805109ae0b04251849101ca0a3400444d780a6013c0fd81d306a5135600a800d09e210141118116880b13c44e843fb880a0fea201c40301a1131e30e861b05b6185a252c35f09c111ce23984a484af0154028825681c7135c16280e2898b12443514499881a0fea09fc051009e06d409f446d80a6013c131846c87f7014402781bd028508c630883fb0c1d02160428487046111d60e9867f0cf60d4c341446d83b607ea234c051009e101c0a1413f821204fa1e7c11308d20f3a233c2c5018111561438008835b13140d6435f899e134432841a78cb218fc34684db034d0a0e15d82bd0e0d043620580d1821e25f41af812f01a212fc22a810c849311e423f824b08cd083e124820e821b04341ac83070505115613780d0872b0e543b383fb0eb90a9603882a486f3131426387de83ab0c0c0ea404d86f20132141c2470505114e26083bb87760ee401044458fa2200c3f883f90fd10abe0ed827e84bf0b0c3ff425b87ee052c12d40f983320abc07c4039809e00e412f415b82b610b406644378eee1dec1a98778886311641a6848085ef0d2c17b4427897611d420c4425857e277220bc2bf0e910bde2138416818b1d7402f8762817b031405e885e84070c0c17b82028847131415b441b92ae23b421b8954866f1ff419b8800841f12e425f820e85e3134c17843d7868213ca086c40b021902260b78088879b260420d4095898602521e0c1b105b9024618183ff01210aa620e8058832b0654154410d821a0c2c1e6403f898e00fa1c4c30707910dee15f852886e3031c0e682b2868b0d14407849910210d16247849110190bc622a849908d90b96212834b0172075e216845280770d1410b83bb022e010c01d81d6849b114416b83d704b108de23f84790496128a0efc211094d04ee248813a839f07ec063c24d03d1017e06383ff0862099c02f81cf08660dec3b041cf8986026425585c30b4e1d7c3b080fd03a625ac21c8749057a1bea063c76507f21da4263843104ce017c0a787470ef2136424880670eee12a42e180c70a8a07d44b58439040a) (ReplayFast.packedGroup 6 0xf32009c27b004a04bc13784bd097e09fc4b5826104c60824009806f047607a404080eb081e08e404f831f06420c8c18d82450902015c1b1816d0831027e009806f04f6020401280eb04fe04bc138896b04de08ec0888239081e098413181e904ca12f425f80fb016a027c17d830500af122412a805701fe1b14364814d0d8d027e1768341013d02d60f4820904aa12f41c28483013e02f4240848b048a0dbc07f80b50f021e743c482030f3502d601e81810bba171c113409f897a12fc19d82fb016a0392040c02504c209fc13d812f002608ec0888265097a12fc18e832d065e0bec1a381ad00f101f63bd88110f6a1e8404087e8802709ec009896b04fe0014012812f04c225bc04f826f0d8201f408a81e905aa07bc140823883df098c01280ff05110456140840e80fb12e425f83108027098c13f835512d609ec1308025025e07bc00980eb00fa045411c840f097e0a2407f80f9041f026c20a407d84f60094097827f006e091c058826104c60d54009896b04de082425e84bf00fa0b8407c809b050101f6131826104aa13941c283c907ee0ccc193836905f60cf40218205068a1bdc11487ef10161fdc1d1841f041d010e13184c3007a08c42eb85dd05060c2a009c96b04f609bc1048271097a12e425f827f004a0ec40098043047a0b9c170807d073e0684188c4e707dd0b9e272838506d20b9a11ec4b906660c8c11e42e788420d3c188836d05cd0ece0df82cd06160edc12d43b184f609fc012832d080200da0bbc013097a12e425f83b507ea10441a0817682f31e54401880102f21fda1b9c3730ee904ce3c787a50fea04cc3b543738f321f7440380810f5902262428088850713fc1b9417d82fa2012102c283040a1c5a1c9c4cb06c30e4c0bf40d586c20d8c2728487090603544f943af89f60a4a1bcc4c306f200f21c1c3af07e903461c1842d01a10ebe09a83ea875b25bc1b782dc874f031c1c681e887470b3404a87c280631b0401842a7854e1afa1cfc02512d60b4a1cdc0810d950516084814487270c2c1c782cc854f1aec15386bc87231b9415386e284e7055423f84e5137a117a079c273059203ca1b5c34700f108b64fe89f2841f0e4c1b5408988be0b8c044820f04590e361ba82dc81b701d41a1801a817302e41d0847f0902139406d82e2870b0e1423d437f86f609141c2845912d10dee23d847d00ea000a144c6c90d5a1ad415f8094839f09ec13781ce81ff03fc1448285118103fe07f8914846308c40bf40cb81960b820a5c97d077e052c13943798bae16442ec83c7025614a21bac0a3016607021b9c25504c6151412d81bf091a12a212bc1bf04ad0a7e049826d023106a60d4829e83a3169c2c881d1078a19f20e7c1cf05bd011608b827101e225e426040438086011413f414985c6052416f40d5891203541b1415f89e2057a1b7c0b713c9026e0d0809b04a10dae1b984aa808309ec13e804107e50d7e1a987e0840711441014181830205fa18bc3170f050d661a0841886a31edc1c987d2819f123c0a682a7047e033c25342a985521ce2196c4b9047a0c74058404b84da012a156c4c306f1083e156820e862b09ac280419f8976067a07ac3b301e9034e1d980d283af075c1ff83fd0e3d0af60848172825704ac15e841682571c2c15d86fa81d703ac235812a86170c2c15f82bb0e250c2e3a882bd0e050aa638d80530e4d09a602a806a84af132c3e8817e843b0aa43c341898ede1ffc3c982690f5102b60c480ad04fd023622784bd043a118200dc0b1003501be0378256804f12fc1d883af004d015618583070312015404643018e3a0afc3ab42eb8e520afc3b142e58e5e0afc3b542cd859a1c3c15f874c859b0aec15e86fe856f1d7c15f8722855700d41bb41bf837e1c5415d8704837f0af415f875282e706d40b940a1814206fa064c3ff0edd006e064801b004d0aa63f2876304d21e8a152c1a1023d012e025807e8197032c0ce814282170774085429b87fe1fe2146c72507fe062a143c723074e1cb213bc1cd045d060625784d1099a0dac0c0877e83270cb40c9418183021e5a118c4cd0461096e12d8701057a1d3a12dc2bf05761c42061c0f90332030c13e425782260f3c13e824786160c1c058423d897e09c4003423b84f609fc08880b083cf06cc0f3402984da25ac01482b28463133c268878a844f1d1415d877c844702cc16683e8843703bc08b4211893e1b72070c0a3016e0e8a06fc0e101be0e8a0f3c4290895075e180872083931ba41ff86d681e703cc14841bf835e055c0f041ad8766075a0d3c3ad042d065e1d684c083270e7c3e94189822a0622041c08300f10626083802082f71134224842900b5058e056802482bf06fc4c2414b81da045a0a4c193131a07020a0c2bf08e104fe2788222827305ec1064125833a0fd2004c009054904660048452821f00241dd404d8012013207ac00905c903a600481e681cf002409240e58012271a06ec0090271036e004816281a300240af40c980120d6205ec009043502e600480f48163002413b40af80120dfa056c0090721027e00480dc80bb002402e4087801203a203cc0090171016e004839a8043002401040558012091a029c33503c9014600483bb07a60082001c0090005012e081802780120f4200ac00903b20e4422c8452801b002408883e48013)) (q (ReplayFast.packedGroup 6 0xf42eb859103a20f14340400b87c20f7404b83130015021604f8345010a10da04bc1830005015e00384dd002609e40f68292805711641bd89690945003600980070056052c13c8041062a03b4078800d00ae0b4401d4057812e004a015c00700ae024c1648027013a001c1648093020e004c0ee81db03b2100407981eb00550276083801304f202741c48162813b027405381c109f6115a02bc007001a041c0098057096e022c16880c3007502961a1811a80af015c00940a3859a03f412d408b8116025e0f68290811708ac0fa82dc80af09e402b82d10252012202bc3af04560a52006c007002609e426e800d008201260f68296806f1bbc37682db0dd50036003801303b2003402482d1006d0126009827909ba076414a8191006f025c04e81c0801b076c0ee81070756137413c81d9075e0b3c1d081f505c613941128097003202ac251837b08b9001e00981db09ea09e40ee81d9006e001c006810f00910036003801303b613d40ec8037001a022c13c81dd0112043c01d800505ba026c26f82330825005622c80a4800f004c0ed84f503b200dc00681dd01d2001c1bb834d02b1001e00981dd03b613d40ec80e9006e003418e81050116074c0d6812700ae00540cf800707da132420e842b01de0d1437984e90bee169c07e86f0802b06b40ee81db09ea07640748113020a003413c80fb03a60fdc00a82ad00fa0d140518a05082605b400283df05ba0b8c17782c109ca10dc1b38085810202ec04240a3868a097403e82ad07ee03ec11a834105da0f7c03280cd000a0b7416082d3086e038420d8081010a0edc1454085815a05f2040c0810f95015e01b8105035a049c00981dd03b613d40ec800d063a044c04581d301b2067c1f6841d085603bc1068085085603bc20e81ad00ae281400280e480af107419e83410822122402b82d3058e028c1cc405784ba0b740d1805681df0d3411b8a0509ca001417140d983ba076c27a81d901d2044c082800d04f2074c1fb801501b228142098005083a039609082dc81b30fdc01e85d70ada132c11a834107be033400282dd0582024405f8989091e02543d582bb0ee502fe2d3838f051e0cd41af4091831208741b98091071e1f2200ac1dd03b200541ef8050815b0aec3d740a588f211fc125827280cb1f5c3e087f704061ff202cc059026500ee22d8414806f022c097801304f207640ee80370076045c07880ed09be04640328979057211dc20c407b81ae02bc116836280cb0eb424e819504a20b7201dc12f0026076408380ad060e02fc083812f002607640568307004e00dc045827903b607740e984df0076065c00a82f9068a069c20c84130056057420e80a50582035421b83cd0bee17ec27f806509da129a032c7410282202a01dc03709be0fdc083812f002607640568027011609e40ed81dd032e0be40d3841300561074090402b85ba00ac0ca837500a2082a01bc01303b6077401b803b022e03b409682c1055a074c03d84370df20194379407b83a601ec05ac21103920d4c25040238696008a032c16506a6019204fc7cd1016203c10187e880f7054c20e849c80a705fc175830100a61dd40e3873a80cb13dc39e403b802604bc0ec8096806f004c0ee81d9025e022c04b811703b6019424e841d02b60e9c00e82ad01f6074c0fb807b007611740e5825d01de13241f3803705fa0cec1c580af04a60b0404f8153014302d424d84a0813f08144ee4037855a00dc042820500fa14d44b387d505ae0e02042c2110942028406c85a480f7004c0fb81dd03b204bc0458149012e045c0ed82790082019424e80ed01d2106400e84e500220db403d8243067603840aa838480f7004c0ed81d9025e022c0a4809703ba045c13c804100ca127420e83a7055a0c3c1f3821b089e01ec16c8085013e081429a85290aea15fc046838104b2202a04fc211039209342504085855a076c04280ff059a02543cd407b8026076c15682dd0582027c13383650a060afc03d80b513be1bc436f84ed03a902d610886f88143072407e84a080cb004c0ec812f012e077408b849d083a0f7c032821a813f0ab40ed8085059a0bfc4ee406587ee004c15681db065e0ccc4bc8975010a019416683a3012a05c43fb4097820e02b4183829c811707d400940898772055c1ac80a0810b076c0468581007101960ed81bf00ca0254405406592ca023201cc5dd0a6200f4102403786f2081404b89670fbd00c617a84df0981004e01c803104fe09ec012812f0026018c25f896b06720cc41968037010a0194151816f02da083c16e406589ca022201bc3c9006d00e604f806f04f612e405a8239081e0094097803104fe12f413780130072018c03284bf12d607c4198832905f60d341a383410272097404580a1042601e412982c1054d038e4a58215127102d613d8025025e004c03183390659027e13d827f004a04bc0098063097e00dc1238339079102063f3880d04062022018c1f9002709ec012812f04de12fc13f896b002607ec06381cd074e07a416e845f045e01bc11d8111016602dc12781a3006205ac040842f08290206138837b055a12e425f831d065a0fd41fb841d14560cf402b8081064a1ff43d88779057600b2040c79f0f66038c4004057899600f402c85d50faa175c2dc856d031204cc02b82c307c5015e3c887a7058a) (ReplayFast.packedGroup 6 0x1cc05481f503da078c005802b04560e5a006c4f90d0e1a6c1fc8690800f0014001802503b225f401980070742022a003c0010006009400381f5003225f408181d90216019c006803f08bd003622c80a508fe0e1417982ed01c20cea003c001000625f4081802503b209ac085813d026a001c01080730152002c0f582e303c61394015400b852e12d40f140078002000c4be813d004a07640198459000e0b8c16e84e507420b3c1c24007809e000a002c001000625f4081802503b209ac4bf80330216019c203812300ee066c0c783a10092109c01540038002019c00181b5021201b40b94003800a000c000812f0216006c00e801f000e002c22f809b00a1002e0038005000204bc13f82af0216003400d4007800a06aa001c27d097212fc13f82af0002042c097801b003e01b418e840707d606ec0fa800305be0e8402e84308007139400140058002042c097801b08b2007c033800503b6001c4c381f505be0b8c1d0836f027a029406f80b905e60c32003c005000e09e40ed8001021604bc00d84e503ea005426f8232800f076c000810b025e006c00e801f063a101c00181f508be0e8401f400383b60004085812f0036116400f8067000e005406d82ed0005001e00e801f04c205841bf40058002019c0028263090a09dc0fd400584f612fc000810b025e006c0338005130e002c13080070022032c0d880790692085a008c001021604bc00d827b000a019c0058007097e0d5c04d80c30239001e25c84bf063a101c1c183f1054a0632002c27b097212fc000810b00361164272834d0491000e19d80e104120e12000c00300020abc4be827f04fa01fc09781dd0162001c00283d707950016000800304fe07744be807f04fa001c09780b104e212fc1a684208003000c00080270026001418a80170006057c278800104f2010401682cf05a201e4078833f000600040ec8013005e00440ed83ca800b000c00081d9002600bc00881dd03b6001403a896109120c241ce80d4805f024c002814a8023000c09d8013000209e40af84f1007a00bc18a8041002e004401682d1059e01e402d809d070e111a017c0030002076c27881d903a600140fa82df0582078c25d806b005e1aac35083530d4900be0e98037083a0cac01740379302277c01b85f6807b0004001801304f2057c2788409062a010400b80ed005a0b4416782f700f100de2d380a2805b0b7c0f58290802700040018013004f07d420240138002077400181d9025e001408b80f101da09e410f84df12c2011421384c0800b0154013806a8003000c278827b004a25ac25f84b9097a09bc0008269000e086c0318005001700940e7400584f6000c25f896b004a00042788261000a002c16a817a80170984000815f09e20b840d9831900f10016012800312d613c4002811f0666079a002c00312d609ec25f84f105c200142218414800f057c202826309e2018420281b912c2047c0cc81a102ea07841ae844a8007000c13e801303b625f427a81dd016201fc0ec800700160b041d0836f01ee00b4218806f04720a9c01b86c90dbe0e6c37b402d800609f400580f900fe25f4003809b097e1052005c00312fa001c075827d0026076c27a81dd016212f425f807f03b2002c037802d05e60c6c01e82dd035e10bc209403d84c209940448078805b07d416e845f034606bc0db800d041a097401e820d0472103c0f4807900ae03fc1a382fb08260bf420e81d3005a1b22006c34d0029002e001800704fa09c400984bf00fe07d416e818f032a1052003c00304fa09c400981db12fa13d40ee80b100fe0764196831d000e002c0068127065e05da006c4b9097e0684092400b802607640ed81dd000625f413e807f09ea02c4138832d000e0c7425e800b041a09740068261007b07b4129402d84ba132c01e85d70b4e15b42328059012100360fa831d05ba0cbc0d781b706d60ed2005c4bd001602cc05b8261024e117c0bb80bd046d002e104838508be099407a40078972100415683f7097a12fc0e9800705820e841b780f901ee10c41c98205068a14d43ea8415083a13ba003c401055a0fdc0e980070726081403e8345007214d427f87d50952095416e81a3031e105420e802d066d001e005831d000d002e130838c800f08241c284e508be0b84132896f148e06941fa4003800e00341d480070016004c0458003015609441004003802603ec003800d020a044c005840f0472022c168800303b60b3c16082ad03a6058c02b8085001a044c1608239006d015e18280af013a0c7c18d808306c500de26584e10baa1f5401b89f50721000e0ed81d907420b3c0ee8057000600ac038842680af076c0ec83a103ba078c0b1803f88620404028400b8016004c0ec81dd000e003402b82cf03b60e8416882c109ba044c13c80fb012e00fc25d845d00320c7417780e7083a02741c580af010e019405086f90de60d1424b406584ba076c15681d302a610dc032834501c60a6204ec1f7067500fe04b801300ae07640ee8007001a0b04089827903a6013401f80b50df21bcc35386a109a6030201fc1d903ba076c089827901f6074c01f4097802607640ee8007001a041413c80970093078c026400b802607640ee8007001a041426e82790016012204bc187000500fe112804d074a078c04b86870c9219bc15d803e812f))) (q (q (ReplayFast.packedGroup 5 0xda009c4cb002a05a41e684eb086a097a006c001000a00d400184e30a6614c42cd858104da25ac4b8814700fe03ec0e980930096007c155810d056607f412082dd002e068c01d801902d20d6c39c400780fe03ec4b581d3000e138417e85d70bba0cec02984ff071603842538029058202fc247817f05520afc3b94005800200144bf8033021600940ec897d020600840018013001a081408680fb03a60d140178445003500861eb81830041006e017809e801b004c0008005004a074c001803312fe043408584cb055a0d8400681d703260e5400d82bf07ae059c01d40138002053c002c00504c6076c01c802a800b0004001812f0216006c0338005028a0f5c086801f041a004c01e80010006019c0028145021a0ab40158255005a095412b804303ae064c1ca83b3028208642fb803f004d00ae09780010216006c00f810f00ce00140a2801d03f6031c015403f8a6213fc04c84a9086612443fc403d80060004085812f0036007c1068067000a05141eb810d0072004e0e98013040a01f41a2802f855a14c42c085350afa071401d85070f5e20140ff8808802709742658361002600fc01782c1007900fe26582cd02560ecc18583ff0e96119c3a1403d855a14d4298802f0aea160401d8381062e04cc14283ff05e21f6a01dc37d12ce0a3c07e83030fc1004e1b981bf00260df44b383030fc900e6000810b025e006c18e8067000a051400f810f04fe09ec25c83eb07e200e406382a503f500e636082dd01a6098413280d0805f0ab429a85310faa1604017803782ca0e02017c37d06be03f414d402d840a01f41a281c2804f08fc16b80098ff20ffc3f040058002042c097801b003e101c0878005004e000409780030012076c0868407000a042c00d82ad07ee074c1c982050a6213fc03e801f021e00741a2818500570b741e0818f0075002609780010216006c00f810f021a0ab4203800304fe10e400480278136030c20a4009827a101c1fb82dd04aa098c01c804309fe01f41a284a8800b019c15e40038002042c001809304da012c4b5807f003e116400282c9009a022a002c003012600040258459003e042c002800301260004025801f00fe042c074834d0012009c1588418804f007400f803e8047005c00c8353092205940ef85f706a215141ff82e480330a3400c805f0ed9006611082bf0f7a07cc3dc40178026005411080c90189005613a818a80271efc1ff87ba802306a40a8400b860a01ea004c26d12d60acc15a820703ea0b740dd80230011001e27080950bae169c2c88465078e0ada002c4df053d000e000800312fa040c01281d904d6042c00280070042) (ReplayFast.packedGroup 4 0xc00282ab006a25ac0858093009601fc111826d12e2002400384cb00ce005400f84df053e04dc0878031008e03ec27085d70bba17542d3859109fe1f54046828704620afc3b98641019d0056261844500a60792003c001000a000c01a810b01260aac025896b00fe088c004810d03a6001c1a28011002600541608437057e1cfc05d873c802b000c00282ab000200d4033810d0216024c025896b00fe088c1368009000e074c1a280110026023c203800b003e0c7408782b3005207f412080e105ba027415082fd083a05e402f82bf0e7e0ba439e40138ef60afc3a04011855a14c42c084ff001a00ec3fb85090f850036408837d1015002e1a2825d10920044441400986820c1400580d7059612ca003c001000a132c08682ad0126012c18e840712d6074c01a80030556019c003800d00260b0400a800905ca0ffc15b400986a603040044015802a0bac15f80c8802700040868003000a0aac01a8067080e024c025831d055a132c003825d003e09b41b8810b12d6043c0e9807f056600a40fe824101c20b7404e801702620a8417e8019083a009c01184910bee169c2328455062d00360008067021a000c00282ab006a101c049804b063a0ab4265800704da25ac4b8814700fe03ec0e985310a8a138c2c085f70a66003416080130076)) (q (ReplayFast.packedGroup 2 0x74c00e801f00fe09b4049803109be0d1400680dd0022002c1fb833b077a0e2c07081df058200a2005c0fb001602041de813d00260b0421b80c1057e1cf2009c2b304820b72006c013001900560038001000a000c01a810b01260aac025810d003e130c26f829f002a075c0c9839502ce023200ac001021a) (q (ReplayFast.packedGroup 1 0xe7a001c001000a09b44b5807f00060b24034808a800700540038003000a0aac00080350216024c025896b00fe088c004808f003e043c086806712d6) (ReplayFast.packedGroup 0 0x8067000610340de800f027e050c130819d03ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17269 : (runProg 6 (evenMask 217) (s17269,get4 s17269 0) p17269).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h46 h54 h63 h64 h84 h90 h94 h96 h100 h109 h110 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s17269 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5848 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1046,(R u100 Z2270 100),(R Z3974 u12 12)⟩,⟨⟨Z270,Z7026,Z270,Z270⟩,Z1341,(R Z2771 u125 125),Z4576⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z7533,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,Z1720,Z3351,(R Z4932 u115 115)⟩,⟨(R u7 Z714 7),(R u71 Z2016 71),Z3627,(R Z5462 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6725,(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1101 u54 54),(R u63 Z2409 63),Z4068⟩,⟨⟨(R u71 Z320 71),Z7181,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1447,(R (R Z2875 u120 120) u127 127),(R (R Z4688 u114 114) u124 124)⟩,⟨⟨Z522,Z7622,Z522,Z522⟩,(R u116 (R u100 Z1847 100) 116),Z3422,Z5014⟩,⟨(R u71 Z751 71),(R u100 Z2074 100),Z3762,(R (R Z5506 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6869,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1158 71),(R (R Z2480 u46 46) u64 64),(R Z4231 u114 114)⟩,⟨⟨(R u7 Z337 7),Z7261,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1553,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4803 u12 12)⟩,⟨⟨(R Z596 u92 92),Z7712,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u109 Z1902 109),Z3489,(R (R Z5054 u120 120) u124 124)⟩,⟨Z806,Z2151,Z3826,(R Z5736 u124 124)⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z6940,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,(R u96 (R u84 Z1213 84) 96),(R (R Z2582 u52 52) u54 54),(R Z4364 u124 124)⟩,⟨⟨(R u71 Z370 71),Z7405,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R (R Z3092 u52 52) u64 64),(R Z4869 u12 12)⟩,⟨Z652,(R Z1971 u110 110),Z3547,(R Z5272 u115 115)⟩,⟨(R Z938 u20 20),Z2222,Z3866,(R Z5779 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5858 u114 114) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1070,(R u100 Z2279 100),(R Z3994 u12 12)⟩,⟨⟨Z295,Z7047,Z295,Z295⟩,(R u28 Z1349 28),(R (R Z2821 u114 114) u120 120),Z4594⟩,⟨⟨(R u90 Z478 90),Z7552,(R u90 Z478 90),(R u90 Z478 90)⟩,(R u100 Z1749 100),Z3357,Z4959⟩,⟨(R u7 Z722 7),(R u71 Z2023 71),Z3675,(R Z5471 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6757,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1118,(R u109 Z2431 109),(R Z4098 u114 114)⟩,⟨⟨(R u71 Z325 71),Z7209,(R u71 Z325 71),(R u71 Z325 71)⟩,(R Z1469 u61 61),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4722 u120 120) u124 124)⟩,⟨⟨Z541,Z7659,Z541,Z541⟩,(R u116 (R u100 Z1854 100) 116),Z3441,(R Z5018 u120 120)⟩,⟨(R Z780 u12 12),(R u57 Z2091 57),Z3778,(R Z5569 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6880,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1169 71),(R Z2503 u110 110),(R Z4248 u124 124)⟩,⟨⟨(R u7 Z341 7),Z7301,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u96 Z1580 96),Z3018,(R (R Z4811 u12 12) u124 124)⟩,⟨⟨Z602,Z7722,Z602,Z602⟩,Z1909,Z3501,Z5225⟩,⟨(R u1 Z823 1),(R (R Z2183 u110 110) u122 122),Z3830,(R Z5747 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6965,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u57 Z1248 57),Z2632,(R Z4398 u114 114)⟩,⟨⟨(R u1 Z398 1),Z7455,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1680,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z4883 u12 12) u114 114)⟩,⟨(R Z675 u46 46),(R Z1976 u110 110),Z3586,(R Z5283 u124 124)⟩,⟨(R Z969 u115 115),Z2233,Z3875,(R (R Z5786 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5869 u120 120) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1076,(R u109 Z2336 109),(R Z4014 u12 12)⟩,⟨⟨(R u7 Z302 7),Z7101,(R u7 Z302 7),(R u7 Z302 7)⟩,(R Z1388 u92 92),(R u63 Z2830 63),(R Z4616 u124 124)⟩,⟨⟨(R u90 Z483 90),Z7598,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1776,Z3378,(R Z4974 u115 115)⟩,⟨(R u71 Z736 71),Z2038,Z3708,Z5490⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6800,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1128 u94 94),Z2454,Z4196⟩,⟨⟨(R u71 Z329 71),Z7222,(R u71 Z329 71),(R u71 Z329 71)⟩,Z1487,(R u57 Z2945 57),(R Z4744 u12 12)⟩,⟨⟨Z573,Z7673,Z573,Z573⟩,(R u116 (R u100 Z1860 100) 116),Z3447,(R Z5037 u115 115)⟩,⟨(R u96 Z790 96),(R u121 Z2119 121),Z3786,(R (R Z5579 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6909,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1175 71),(R u57 Z2509 57),Z4334⟩,⟨⟨(R u71 Z361 71),Z7347,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u96 Z1585 96),(R u57 Z3022 57),(R (R Z4857 u12 12) u124 124)⟩,⟨⟨(R Z621 u45 45),Z7783,(R Z621 u45 45),(R Z621 u45 45)⟩,Z1924,Z3519,Z5231⟩,⟨(R u65 Z856 65),(R (R Z2188 u110 110) u122 122),Z3839,(R Z5758 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6986,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u121 (R u90 Z1271 90) 121),(R (R Z2740 u54 54) u61 61),(R Z4548 u124 124)⟩,⟨⟨(R u65 Z422 65),Z7474,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u65 Z1695 65),(R u126 (R u96 Z3306 96) 126),(R (R (R Z4892 u12 12) u114 114) u124 124)⟩,⟨(R Z699 u94 94),(R u7 Z1987 7),Z3595,(R Z5296 u124 124)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z2239,Z3879,(R (R Z5814 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6325,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1081,(R (R (R u109 Z2346 109) u110 110) u125 125),(R Z4034 u12 12)⟩,⟨⟨(R u7 Z315 7),Z7146,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1392 u92 92),(R u63 Z2836 63),(R Z4666 u124 124)⟩,⟨⟨Z512,Z7607,Z512,Z512⟩,(R Z1788 u36 36),Z3386,Z5005⟩,⟨(R u71 Z745 71),(R u100 Z2057 100),Z3716,(R (R Z5496 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6833,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u7 Z1141 7),Z2472,Z4218⟩,⟨⟨(R u71 Z333 71),Z7232,(R u71 Z333 71),(R u71 Z333 71)⟩,(R (R Z1498 u94 94) u125 125),(R u121 Z2957 121),(R Z4777 u12 12)⟩,⟨⟨Z579,Z7684,Z579,Z579⟩,(R u116 (R u100 Z1864 100) 116),Z3470,(R Z5043 u114 114)⟩,⟨(R u96 Z800 96),(R u121 (R u109 Z2126 109) 121),Z3803,(R Z5712 u115 115)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z6914,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R (R Z1204 u20 20) u32 32),(R u121 Z2550 121),(R Z4346 u114 114)⟩,⟨⟨(R u71 Z365 71),Z7383,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u96 Z1642 96),(R u57 Z3033 57),(R (R Z4863 u12 12) u115 115)⟩,⟨⟨(R u109 Z635 109),Z7831,(R u109 Z635 109),(R u109 Z635 109)⟩,(R (R Z1950 u46 46) u54 54),Z3527,(R Z5266 u124 124)⟩,⟨(R u90 (R u84 Z892 84) 90),Z2198,Z3860,(R (R Z5774 u114 114) u115 115)⟩⟩,⟨⟨⟨Z264,Z7011,Z264,Z264⟩,(R u90 Z1322 90),(R Z2766 u125 125),Z4564⟩,⟨⟨(R u65 Z430 65),Z7506,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u65 Z1704 65),Z3322,(R (R (R Z4901 u12 12) u120 120) u124 124)⟩,⟨Z705,(R u71 Z2007 71),Z3610,(R (R Z5305 u115 115) u124 124)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z2243,Z3883,(R Z5843 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5850 u120 120) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1047,Z2272,(R Z3982 u12 12)⟩,⟨⟨Z288,Z7033,Z288,Z288⟩,(R u28 Z1343 28),(R u126 Z2806 126),(R Z4578 u120 120)⟩,⟨⟨(R u90 Z469 90),Z7540,(R u90 Z469 90),(R u90 Z469 90)⟩,Z1729,Z3352,Z4933⟩,⟨(R u7 Z716 7),(R u71 Z2018 71),Z3642,(R Z5467 u114 114)⟩⟩,⟨⟨⟨Z35,Z6742,Z35,Z35⟩,(R Z1102 u54 54),(R u63 Z2411 63),Z4082⟩,⟨⟨(R u71 Z321 71),Z7182,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1455,(R (R (R Z2876 u115 115) u120 120) u127 127),(R (R Z4702 u115 115) u124 124)⟩,⟨⟨Z529,Z7637,Z529,Z529⟩,(R u116 (R u100 Z1850 100) 116),Z3425,(R Z5015 u114 114)⟩,⟨Z758,(R Z2080 u120 120),Z3763,(R Z5548 u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6870,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1163 71),Z2487,(R Z4245 u124 124)⟩,⟨⟨(R u7 Z338 7),Z7264,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1565,(R u62 (R u57 Z2966 57) 62),(R Z4806 u12 12)⟩,⟨⟨(R Z597 u92 92),Z7718,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1903,Z3491,Z5215⟩,⟨Z811,(R Z2157 u46 46),Z3827,(R (R Z5741 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z6953,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,(R u96 (R u84 Z1219 84) 96),(R Z2585 u54 54),Z4382⟩,⟨⟨Z387,Z7417,Z387,Z387⟩,(R u96 (R (R Z1658 u92 92) u94 94) 96),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R Z4872 u12 12)⟩,⟨Z653,(R Z1972 u110 110),Z3550,(R Z5274 u120 120)⟩,⟨(R Z940 u20 20),Z2224,Z3868,(R (R Z5781 u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5860 u114 114) u120 120) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1072,(R u100 Z2283 100),(R Z3996 u12 12)⟩,⟨⟨Z296,Z7062,Z296,Z296⟩,(R u28 Z1350 28),Z2825,Z4596⟩,⟨⟨(R u90 Z480 90),Z7553,(R u90 Z480 90),(R u90 Z480 90)⟩,(R u100 Z1753 100),Z3359,Z4969⟩,⟨(R u7 Z725 7),Z2030,Z3691,(R Z5476 u115 115)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6758,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1121,(R u109 Z2438 109),(R Z4102 u115 115)⟩,⟨⟨(R u71 Z326 71),Z7219,(R u71 Z326 71),(R u71 Z326 71)⟩,(R Z1470 u61 61),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4724 u120 120) u124 124)⟩,⟨⟨Z543,Z7661,Z543,Z543⟩,(R u116 (R u100 Z1856 100) 116),Z3443,Z5022⟩,⟨(R (R Z783 u12 12) u32 32),(R u121 Z2112 121),Z3780,(R Z5573 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6895,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1171 71),(R Z2504 u110 110),Z4316⟩,⟨⟨(R u7 Z342 7),Z7314,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u96 Z1581 96),(R u63 (R u57 Z3019 57) 63),(R (R Z4824 u12 12) u124 124)⟩,⟨⟨Z605,Z7729,Z605,Z605⟩,(R u109 Z1911 109),Z3503,Z5228⟩,⟨(R u65 Z843 65),(R (R Z2185 u110 110) u122 122),Z3831,(R Z5748 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6968,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u121 (R u90 Z1265 90) 121),(R Z2634 u52 52),(R Z4400 u114 114)⟩,⟨⟨(R u65 Z415 65),Z7462,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u65 Z1689 65),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z4884 u12 12) u115 115)⟩,⟨Z679,Z1977,Z3589,(R Z5292 u114 114)⟩,⟨(R u84 Z997 84),Z2236,Z3876,(R Z5796 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6077,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1077,(R (R (R u109 Z2342 109) u110 110) u125 125),(R Z4022 u12 12)⟩,⟨⟨(R u7 Z304 7),Z7112,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1389 u92 92),Z2831,(R Z4650 u114 114)⟩,⟨⟨(R u90 Z485 90),Z7599,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1777,Z3382,Z4975⟩,⟨(R u71 Z739 71),Z2044,Z3710,(R Z5491 u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6811,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u7 Z1132 7),Z2459,Z4200⟩,⟨⟨(R u71 Z330 71),Z7223,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1495 u94 94) u125 125),(R (R u57 Z2948 57) u61 61),(R (R Z4749 u12 12) u124 124)⟩,⟨⟨Z574,Z7674,Z574,Z574⟩,(R u116 (R u100 Z1861 100) 116),Z3458,Z5038⟩,⟨(R u96 Z794 96),(R u121 (R u109 Z2121 109) 121),Z3787,(R Z5582 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6910,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1177,(R u57 Z2512 57),Z4336⟩,⟨⟨(R u71 Z362 71),Z7364,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1605 u127 127),(R u63 (R u57 Z3029 57) 63),(R Z4859 u12 12)⟩,⟨⟨(R Z623 u45 45),Z7784,(R Z623 u45 45),(R Z623 u45 45)⟩,Z1925,Z3521,(R Z5232 u120 120)⟩,⟨Z864,Z2189,Z3854,(R Z5768 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6988,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u121 Z1274 121),(R (R Z2741 u54 54) u61 61),Z4554⟩,⟨⟨(R u65 Z424 65),Z7476,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u65 Z1698 65),Z3317,(R (R (R Z4896 u12 12) u115 115) u124 124)⟩,⟨(R (R Z701 u94 94) u110 110),(R u7 Z1995 7),Z3606,(R Z5299 u114 114)⟩,⟨(R u84 Z1008 84),Z2240,Z3880,(R (R Z5838 u114 114) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6377,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1082,(R (R u109 Z2347 109) u125 125),(R (R Z4038 u12 12) u120 120)⟩,⟨⟨(R u7 Z317 7),Z7158,(R u7 Z317 7),(R u7 Z317 7)⟩,(R (R u28 (R (R (R Z1415 u12 12) u20 20) u26 26) 28) u32 32),(R u63 Z2842 63),(R Z4668 u124 124)⟩,⟨⟨(R Z514 u12 12),Z7612,(R Z514 u12 12),(R Z514 u12 12)⟩,(R u100 Z1792 100),Z3388,Z5008⟩,⟨(R u71 Z746 71),(R u100 Z2061 100),Z3756,(R (R Z5497 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6850,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u7 Z1143 7),(R (R Z2475 u46 46) u64 64),Z4226⟩,⟨⟨Z334,Z7233,Z334,Z334⟩,(R u62 Z1509 62),(R u121 Z2961 121),(R Z4780 u12 12)⟩,⟨⟨Z583,Z7699,Z583,Z583⟩,(R u100 Z1866 100),Z3471,(R (R Z5044 u114 114) u120 120)⟩,⟨(R u96 Z801 96),(R u121 (R u109 Z2128 109) 121),Z3805,(R Z5714 u120 120)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z6916,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R Z1205 u20 20),(R u121 Z2551 121),(R Z4350 u115 115)⟩,⟨⟨(R u71 Z366 71),Z7384,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u96 Z1652 96),(R u57 Z3034 57),(R Z4864 u12 12)⟩,⟨(R u109 Z638 109),Z1963,Z3531,Z5268⟩,⟨(R u90 (R u84 Z901 84) 90),Z2213,Z3861,(R Z5775 u114 114)⟩⟩,⟨⟨⟨Z267,Z7016,Z267,Z267⟩,(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R Z2767 u125 125),(R Z4566 u114 114)⟩,⟨⟨Z440,Z7508,Z440,Z440⟩,Z1706,Z3325,Z4927⟩,⟨(R u7 Z707 7),(R u71 Z2010 71),Z3611,(R (R Z5310 u120 120) u124 124)⟩,⟨(R (R u84 Z1017 84) u92 92),Z2245,Z3884,(R (R Z5844 u115 115) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1049,Z2275,(R Z3984 u12 12)⟩,⟨⟨Z293,Z7040,Z293,Z293⟩,(R u28 Z1346 28),(R u126 Z2807 126),(R Z4582 u124 124)⟩,⟨⟨(R u90 Z472 90),Z7541,(R u90 Z472 90),(R u90 Z472 90)⟩,(R u100 Z1739 100),Z3353,(R Z4934 u120 120)⟩,⟨(R u7 Z719 7),(R u71 Z2019 71),Z3645,(R Z5468 u115 115)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6743,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1103,(R u109 Z2428 109),Z4086⟩,⟨⟨(R u71 Z322 71),Z7189,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1461,Z2888,(R (R Z4704 u115 115) u124 124)⟩,⟨⟨Z535,Z7639,Z535,Z535⟩,(R u100 Z1851 100),Z3427,(R Z5016 u115 115)⟩,⟨Z762,Z2083,Z3775,(R Z5566 u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6871,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1165 71),Z2488,(R Z4246 u124 124)⟩,⟨⟨(R u7 Z339 7),Z7267,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u63 Z1566 63),(R u62 (R u57 Z2970 57) 62),(R Z4809 u12 12)⟩,⟨⟨(R Z598 u92 92),Z7719,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u109 Z1905 109),Z3498,(R Z5219 u120 120)⟩,⟨(R u1 Z814 1),(R Z2159 u46 46),Z3828,(R Z5743 u115 115)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z6955,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,(R u96 (R u84 Z1225 84) 96),(R (R Z2586 u52 52) u54 54),Z4384⟩,⟨⟨(R u1 Z389 1),Z7428,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1659,(R u126 Z3201 126),(R (R Z4873 u12 12) u120 120)⟩,⟨Z654,(R Z1974 u110 110),Z3583,(R Z5275 u124 124)⟩,⟨(R Z942 u20 20),Z2225,Z3873,(R Z5783 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5864 u115 115) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1074,(R u100 Z2286 100),(R Z4006 u12 12)⟩,⟨⟨Z297,Z7076,Z297,Z297⟩,Z1358,Z2826,(R Z4598 u114 114)⟩,⟨⟨Z481,Z7572,Z481,Z481⟩,(R Z1763 u114 114),Z3372,Z4972⟩,⟨Z728,Z2032,Z3696,(R Z5479 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6773,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1123 u94 94),(R u109 Z2440 109),(R Z4114 u124 124)⟩,⟨⟨(R u71 Z327 71),Z7220,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1484,(R u57 Z2939 57),(R Z4736 u12 12)⟩,⟨⟨Z544,Z7662,Z544,Z544⟩,(R u100 Z1857 100),Z3445,(R Z5023 u114 114)⟩,⟨(R (R Z784 u12 12) u32 32),(R u121 (R u109 Z2115 109) 121),Z3782,(R (R Z5574 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6904,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1172 71),(R Z2506 u110 110),Z4330⟩,⟨⟨(R u7 Z343 7),Z7326,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u96 Z1582 96),(R u57 Z3020 57),(R Z4849 u12 12)⟩,⟨⟨Z611,Z7770,Z611,Z611⟩,(R u109 Z1914 109),Z3505,(R Z5229 u114 114)⟩,⟨(R u65 Z849 65),(R Z2186 u122 122),Z3833,(R (R Z5750 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6976,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u121 (R u90 Z1268 90) 121),(R Z2635 u52 52),(R Z4402 u115 115)⟩,⟨⟨(R u65 Z418 65),Z7467,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u65 Z1692 65),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z4886 u12 12) u120 120)⟩,⟨Z683,(R u7 Z1984 7),Z3591,(R Z5293 u115 115)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z2237,Z3877,(R Z5799 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6209,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1078,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R Z4026 u12 12) u114 114)⟩,⟨⟨(R u7 Z305 7),Z7122,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1390 u92 92),Z2832,(R Z4654 u115 115)⟩,⟨⟨(R u90 Z486 90),Z7601,(R u90 Z486 90),(R u90 Z486 90)⟩,Z1782,Z3384,(R Z4976 u120 120)⟩,⟨(R u71 Z740 71),(R Z2052 u36 36),Z3712,(R Z5492 u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6812,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1135 7),Z2461,Z4214⟩,⟨⟨(R u71 Z331 71),Z7224,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1496 u94 94) u125 125),(R u121 Z2955 121),(R Z4769 u12 12)⟩,⟨⟨Z576,Z7675,Z576,Z576⟩,(R u100 Z1862 100),Z3465,(R Z5039 u120 120)⟩,⟨(R u96 Z796 96),(R u121 Z2123 121),Z3789,(R (R Z5584 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6911,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1182,(R u57 Z2518 57),Z4342⟩,⟨⟨(R u71 Z363 71),Z7371,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u96 Z1640 96),(R u63 (R u57 Z3030 57) 63),(R Z4861 u12 12)⟩,⟨⟨(R Z625 u45 45),Z7811,(R Z625 u45 45),(R Z625 u45 45)⟩,Z1928,Z3522,(R Z5233 u124 124)⟩,⟨(R (R Z885 u20 20) u26 26),Z2194,Z3858,(R Z5771 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z7001,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u121 Z1276 121),Z2751,Z4556⟩,⟨⟨(R u65 Z427 65),Z7478,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u65 Z1701 65),Z3318,(R (R Z4898 u12 12) u120 120)⟩,⟨(R (R Z702 u94 94) u110 110),(R u7 Z1996 7),Z3608,(R (R Z5300 u114 114) u120 120)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z2241,Z3881,(R Z5839 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6469,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1087,Z2401,(R (R Z4042 u12 12) u124 124)⟩,⟨⟨(R u71 Z318 71),Z7160,(R u71 Z318 71),(R u71 Z318 71)⟩,(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32),(R (R (R Z2872 u115 115) u120 120) u127 127),(R (R Z4674 u114 114) u115 115)⟩,⟨⟨(R Z515 u12 12),Z7618,(R Z515 u12 12),(R Z515 u12 12)⟩,(R u100 Z1793 100),Z3412,(R Z5009 u120 120)⟩,⟨(R u71 Z748 71),(R u100 Z2067 100),Z3759,(R (R Z5501 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6857,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1146 7),(R (R Z2477 u46 46) u64 64),Z4228⟩,⟨⟨(R u7 Z335 7),Z7242,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u62 Z1510 62),(R u121 Z2962 121),(R (R Z4781 u12 12) u120 120)⟩,⟨⟨Z585,Z7706,Z585,Z585⟩,Z1871,Z3472,(R (R Z5045 u114 114) u124 124)⟩,⟨(R u96 Z803 96),Z2136,Z3806,(R Z5733 u115 115)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z6926,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R (R Z1207 u20 20) u32 32),(R (R Z2556 u114 114) u115 115),(R Z4352 u115 115)⟩,⟨⟨(R u71 Z368 71),Z7385,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u121 Z3060 121),(R (R Z4865 u12 12) u120 120)⟩,⟨(R u109 Z641 109),Z1966,Z3545,Z5270⟩,⟨(R u90 (R u84 Z904 84) 90),Z2219,Z3862,(R (R Z5776 u114 114) u120 120)⟩⟩,⟨⟨⟨Z268,Z7022,Z268,Z268⟩,(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),(R Z2769 u125 125),(R Z4568 u114 114)⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z7516,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,Z1712,Z3326,Z4930⟩,⟨(R u7 Z710 7),(R u71 Z2012 71),Z3613,(R Z5428 u120 120)⟩,⟨Z1023,Z2248,Z3885,(R (R Z5845 u115 115) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5857 u114 114) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1064,(R u100 Z2277 100),(R Z3990 u12 12)⟩,⟨⟨Z294,Z7046,Z294,Z294⟩,(R u28 Z1347 28),(R u126 Z2818 126),(R Z4584 u124 124)⟩,⟨⟨(R u90 Z476 90),Z7546,(R u90 Z476 90),(R u90 Z476 90)⟩,(R u100 Z1740 100),Z3355,(R Z4935 u124 124)⟩,⟨(R u7 Z720 7),(R u71 Z2021 71),Z3649,(R Z5470 u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6751,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1114,(R u109 Z2429 109),Z4094⟩,⟨⟨(R u71 Z324 71),Z7196,(R u71 Z324 71),(R u71 Z324 71)⟩,Z1464,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4716 u124 124)⟩,⟨⟨Z540,Z7654,Z540,Z540⟩,(R u116 (R u100 Z1852 100) 116),Z3428,Z5017⟩,⟨(R (R Z779 u12 12) u32 32),(R u57 Z2086 57),Z3776,Z5568⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6873,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1167 71),(R Z2501 u110 110),(R Z4247 u124 124)⟩,⟨⟨(R u7 Z340 7),Z7278,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1574 u32 32),(R u62 (R u57 Z2971 57) 62),(R (R Z4810 u12 12) u120 120)⟩,⟨⟨Z599,Z7720,Z599,Z599⟩,(R u109 Z1908 109),Z3500,(R Z5220 u124 124)⟩,⟨(R u1 Z817 1),(R Z2162 u46 46),Z3829,(R (R Z5745 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z6964,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,Z1235,Z2629,Z4396⟩,⟨⟨(R u1 Z392 1),Z7438,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u1 Z1663 1),(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126),(R (R Z4874 u12 12) u124 124)⟩,⟨Z657,(R Z1975 u110 110),Z3585,Z5278⟩,⟨(R u84 Z948 84),Z2232,Z3874,(R Z5784 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5866 u115 115) u120 120) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1075,(R Z2291 u124 124),(R Z4010 u12 12)⟩,⟨⟨Z298,Z7089,Z298,Z298⟩,Z1379,(R u63 Z2827 63),(R Z4614 u124 124)⟩,⟨⟨(R u90 Z482 90),Z7582,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1765,Z3373,(R Z4973 u114 114)⟩,⟨(R u71 Z733 71),Z2033,Z3707,(R Z5488 u114 114)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6787,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1124 u94 94),(R Z2452 u127 127),(R Z4116 u124 124)⟩,⟨⟨(R u71 Z328 71),Z7221,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1485,(R u57 Z2940 57),(R Z4741 u12 12)⟩,⟨⟨Z545,Z7667,Z545,Z545⟩,(R u116 (R u100 Z1858 100) 116),Z3446,(R Z5036 u114 114)⟩,⟨(R u96 Z787 96),(R u121 Z2117 121),Z3784,(R (R Z5575 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6908,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1174 71),Z2507,Z4332⟩,⟨⟨(R u7 Z344 7),Z7337,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u96 Z1584 96),(R u57 Z3021 57),(R Z4852 u12 12)⟩,⟨⟨Z620,Z7782,Z620,Z620⟩,Z1920,Z3517,(R Z5230 u115 115)⟩,⟨(R u65 Z854 65),(R (R Z2187 u110 110) u122 122),Z3835,(R Z5755 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6978,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u121 (R u90 Z1270 90) 121),(R Z2637 u52 52),(R Z4416 u124 124)⟩,⟨⟨(R u65 Z421 65),Z7468,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u65 Z1694 65),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z4887 u12 12) u124 124)⟩,⟨Z689,(R u7 Z1986 7),Z3594,(R Z5295 u120 120)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z2238,Z3878,(R (R Z5805 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6269,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1079,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R Z4030 u12 12) u115 115)⟩,⟨⟨(R u7 Z306 7),Z7139,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1391 u92 92),(R u63 Z2833 63),(R Z4662 u120 120)⟩,⟨⟨Z488,Z7606,Z488,Z488⟩,(R Z1787 u36 36),Z3385,(R Z4977 u124 124)⟩,⟨(R u71 Z742 71),(R Z2053 u36 36),Z3713,(R (R Z5494 u114 114) u115 115)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6823,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u7 Z1137 7),Z2463,Z4216⟩,⟨⟨(R u71 Z332 71),Z7226,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1497 u94 94) u125 125),(R u121 Z2956 121),(R Z4774 u12 12)⟩,⟨⟨Z577,Z7677,Z577,Z577⟩,(R u116 (R u100 Z1863 100) 116),Z3469,(R Z5040 u124 124)⟩,⟨(R u96 Z798 96),(R u121 Z2125 121),Z3801,(R Z5711 u114 114)⟩⟩,⟨⟨⟨Z141,Z6912,Z141,Z141⟩,(R (R Z1203 u20 20) u32 32),(R u57 Z2521 57),Z4344⟩,⟨⟨(R u71 Z364 71),Z7377,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u96 Z1641 96),(R u63 (R u57 Z3031 57) 63),(R (R Z4862 u12 12) u114 114)⟩,⟨⟨(R u109 Z629 109),Z7816,(R u109 Z629 109),(R u109 Z629 109)⟩,Z1931,Z3524,(R Z5265 u120 120)⟩,⟨(R (R Z888 u20 20) u26 26),Z2196,Z3859,(R Z5772 u124 124)⟩⟩,⟨⟨⟨Z247,Z7003,Z247,Z247⟩,(R u121 Z1277 121),Z2764,Z4562⟩,⟨⟨(R u65 Z428 65),Z7495,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u65 Z1703 65),Z3319,(R (R Z4899 u12 12) u124 124)⟩,⟨(R (R Z703 u94 94) u110 110),(R u7 Z1997 7),Z3609,(R (R Z5301 u114 114) u124 124)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z2242,Z3882,(R (R Z5841 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6577,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1088,(R u63 Z2407 63),Z4056⟩,⟨⟨(R u71 Z319 71),Z7162,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R u28 (R (R (R Z1420 u12 12) u20 20) u26 26) 28) u32 32),(R (R (R Z2873 u115 115) u120 120) u127 127),(R (R Z4686 u114 114) u124 124)⟩,⟨⟨Z519,Z7619,Z519,Z519⟩,(R Z1817 u115 115),Z3413,Z5012⟩,⟨(R u71 Z749 71),(R u100 Z2069 100),Z3760,(R Z5504 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6863,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1148 7),(R (R Z2478 u46 46) u64 64),(R Z4230 u114 114)⟩,⟨⟨(R u7 Z336 7),Z7259,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u62 Z1520 62),(R u121 Z2963 121),(R (R Z4782 u12 12) u124 124)⟩,⟨⟨(R Z593 u92 92),Z7707,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u109 Z1899 109),Z3473,(R Z5052 u124 124)⟩,⟨(R u96 Z804 96),Z2138,Z3823,(R Z5735 u120 120)⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z6939,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,(R u96 Z1210 96),(R (R Z2581 u52 52) u54 54),(R Z4362 u124 124)⟩,⟨⟨(R u71 Z369 71),Z7387,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R (R (R Z3069 u115 115) u124 124) u127 127),(R (R Z4866 u12 12) u124 124)⟩,⟨Z646,Z1969,Z3546,(R Z5271 u114 114)⟩,⟨Z917,Z2221,Z3863,(R (R Z5777 u114 114) u124 124)⟩⟩,⟨⟨⟨Z269,Z7024,Z269,Z269⟩,(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),(R Z2770 u125 125),(R Z4570 u115 115)⟩,⟨⟨(R Z462 u12 12),Z7518,(R Z462 u12 12),(R Z462 u12 12)⟩,Z1717,Z3335,(R Z4931 u114 114)⟩,⟨(R u7 Z713 7),(R u71 Z2013 71),Z3620,(R Z5459 u115 115)⟩,⟨Z1032,Z2254,(R Z3895 u12 12),(R Z5847 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17269 ok17269)
