import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s29260 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15703900167) (lf 90117) (lf 90117)) (node (lf 87046201075363972919820304) (lf 8053751848) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15369609413) (lf 1103489671583268896) (lf 15369609413) (lf 15369609413)) (lf 2007229)) (node (node (lf 106507) (lf 119854821228555) (lf 106507) (lf 106507)) (node (lf 57727112224777) (lf 100061195714612) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695823) (lf 828743704423596040) (lf 1695823) (lf 1695823)) (lf 3326241)) (node (node (lf 11879456905) (lf 102260219002904) (lf 11879456905) (lf 11879456905)) (node (lf 97318457409680) (lf 125356540067894) (lf 97318457409680) (lf 97318457409680)) (node (lf 999920078253801626) (lf 828753600967917590) (lf 999920078253801626) (lf 999920078253801626)) (lf 3391829)) (node (node (lf 120409073885339) (lf 864776895999770652) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356244527) (lf 15704260692) (lf 35738356244527) (lf 35738356244527)) (lf 1044962122311188646) (lf 819740903416971292))) (node (node (node (lf 1204359) (lf 128655075401782) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 119858310889524) (lf 11476967587) (lf 11476967587)) (node (lf 1630405) (lf 1103478676869480486) (lf 1630405) (lf 1630405)) (lf 3227907)) (node (node (lf 95118293049477) (lf 128658296627302) (lf 95118293049477) (lf 95118293049477)) (node (lf 129204361715875) (lf 105558753935412) (lf 129204361715875) (lf 129204361715875)) (node (lf 14966972619) (lf 1044936277747367944) (lf 14966972619) (lf 14966972619)) (lf 3244337)) (node (node (lf 14161207443) (lf 8053751832) (lf 14161207443) (lf 14161207443)) (node (lf 169328347742228) (lf 125358017298490) (lf 169328347742228) (lf 169328347742228)) (node (lf 14967070879) (lf 7305703374689027883040) (lf 14967070879) (lf 14967070879)) (lf 3514795)) (node (node (lf 88521223397525) (lf 85769960718364) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911309471) (lf 128657491165274) (lf 105015911309471) (lf 105015911309471)) (lf 130857655943338) (lf 9328558120))) (node (node (node (lf 4630618117) (lf 105559559241735) (lf 4630618117) (lf 4630618117)) (node (lf 125355869642914) (lf 125356809224250) (lf 125355869642914) (lf 125355869642914)) (node (lf 1712265) (lf 1103492971191943216) (lf 1712265) (lf 1712265)) (lf 3195149)) (node (node (lf 81605370723245044590002182) (lf 11543052312) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 846771849111306380) (lf 15301509172) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698569923) (lf 8191020978444014092300) (lf 14698569923) (lf 14698569923)) (lf 3522875)) (node (node (lf 10470203538) (lf 85769960357916) (lf 10470203538) (lf 10470203538)) (node (lf 855785096552431766) (lf 981890277923520576) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 15772475619) (lf 891813892429758502) (lf 15772475619) (lf 15772475619)) (lf 3473785)) (node (node (lf 8117414157133615890572) (lf 11543707688) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115691389089) (lf 1103489669972656136) (lf 106115691389089) (lf 106115691389089)) (lf 7449944113) (lf 105564659515403))) (node (node (node (lf 188423) (lf 13691314296) (lf 188423) (lf 188423)) (node (lf 100617059360931) (lf 11543707732) (lf 100617059360931) (lf 100617059360931)) (node (lf 8634004080183119200394) (lf 1103509465208782916) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3326231)) (node (node (lf 1187857) (lf 100059182432280) (lf 1187857) (lf 1187857)) (node (lf 16040468655) (lf 128658296324148) (lf 16040468655) (lf 16040468655)) (node (lf 122059885166742) (lf 6125057704176870785044) (lf 122059885166742) (lf 122059885166742)) (lf 3162439)) (node (node (lf 18143619768341) (lf 128653329858588) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015911211163) (lf 126457528238164) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731273252903) (lf 7674737344151785357360) (lf 57731273252903) (lf 57731273252903)) (lf 100064618266648)) (node (node (lf 10671579287) (lf 100063611633704) (lf 10671579287) (lf 10671579287)) (node (lf 5033730115) (lf 1103473178103300116) (lf 5033730115) (lf 5033730115)) (lf 1859795) (lf 102258474123275)))) (node (node (node (node (lf 155659) (lf 9329115188) (lf 155659) (lf 155659)) (node (lf 864779649745649808) (lf 126450683084840) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1026932878448541828) (lf 1103509462792863776) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 17248936127)) (node (node (lf 1155211) (lf 126450683084811) (lf 1155211) (lf 1155211)) (node (lf 10920940892388331929608) (lf 1035927976698888244) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 7449747535) (lf 6493992579054663139336) (lf 7449747535) (lf 7449747535)) (lf 3211559)) (node (node (lf 14027202705) (lf 128655343173656) (lf 14027202705) (lf 14027202705)) (node (lf 3691421747) (lf 1026940574022451254) (lf 3691421747) (lf 3691421747)) (node (lf 14832853149) (lf 891813891356016662) (lf 14832853149) (lf 14832853149)) (lf 3359067)) (node (node (lf 8043618172539944263818) (lf 8486367050803601473564) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11732417495893935570990) (lf 15301804116) (lf 11732417495893935570990) (lf 11732417495893935570990)) (lf 8121032807) (lf 112160655245323))) (node (node (node (lf 1335435) (lf 112162669420602) (lf 1335435) (lf 1335435)) (node (lf 12013854883) (lf 15704883252) (lf 12013854883) (lf 12013854883)) (node (lf 15638077639) (lf 1103490771497566246) (lf 15638077639) (lf 15638077639)) (lf 3449251)) (node (node (lf 6346382602072256233604) (lf 15704612984) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8633859947400709554314) (lf 1035933474257109044) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040845519) (lf 5682263784414951669772) (lf 16040845519) (lf 16040845519)) (lf 3391797)) (node (node (lf 1220629) (lf 119854821228568) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578646) (lf 102261024522298) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332689952801) (lf 8560289137286418513952) (lf 53332689952801) (lf 53332689952801)) (lf 3285391)) (node (node (lf 121506572230805) (lf 125354795335708) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819292335) (lf 126459138998374) (lf 12819292335) (lf 12819292335)) (lf 7449927759) (lf 9060483112))) (node (node (node (lf 9463472261) (lf 1035933474257109003) (lf 9463472261) (lf 9463472261)) (node (lf 125355869642884) (lf 125357211877440) (lf 125355869642884) (lf 125355869642884)) (node (lf 1663051) (lf 134702926594110) (lf 1663051) (lf 1663051)) (lf 3326221)) (node (node (lf 1433745) (lf 5637472280) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 119853210615860) (lf 3288719399) (lf 3288719399)) (node (lf 1531270608053633044) (lf 7453178237092054122508) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3309887)) (node (node (lf 1237015) (lf 981879287236476956) (lf 1237015) (lf 1237015)) (node (lf 1515702) (lf 105561170018368) (lf 1515702) (lf 1515702)) (node (lf 128108474425541) (lf 1044936279760633894) (lf 128108474425541) (lf 128108474425541)) (lf 3219847)) (node (node (lf 4228128799) (lf 13690634280) (lf 4228128799) (lf 4228128799)) (node (lf 106115557171377) (lf 1103503963624030216) (lf 106115557171377) (lf 106115557171377)) (lf 663601) (lf 11543863380))) (node (node (node (lf 1237127) (lf 15301509131) (lf 1237127) (lf 1237127)) (node (lf 1035923583015338118) (lf 128657491591258) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301387) (lf 1103512763877933126) (lf 121510062301387) (lf 121510062301387)) (lf 3244315)) (node (node (lf 5435957261) (lf 5637570584) (lf 5435957261) (lf 5435957261)) (node (lf 12819226791) (lf 837769591886659638) (lf 12819226791) (lf 12819226791)) (node (lf 1558297154224275482) (lf 8560036929110215540756) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3293511)) (node (node (lf 1261025489527685140) (lf 819740899725983772) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 855787295844155546) (lf 128657491853402) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 131407277777123) (lf 1044939579503476798) (lf 131407277777123) (lf 131407277777123)) (lf 119855827861528)) (node (node (lf 14966579351) (lf 105559559241768) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 1103490770289606676) (lf 14161584323) (lf 14161584323)) (lf 2007269) (lf 13691314228)))) (node (node (node (node (lf 548883) (lf 981884783385329718) (lf 548883) (lf 548883)) (node (lf 105563922071696) (lf 128658296324136) (lf 105563922071696) (lf 105563922071696)) (node (lf 1468229558381068294) (lf 1103486373316771876) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 17181819070)) (node (node (lf 1155085) (lf 8053850123) (lf 1155085) (lf 1155085)) (node (lf 1342097980609806346) (lf 102260219002932) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 6375989319) (lf 828753600028393480) (lf 6375989319) (lf 6375989319)) (lf 3326247)) (node (node (lf 1812111379) (lf 128655745875992) (lf 1812111379) (lf 1812111379)) (node (lf 12282388643) (lf 1035953270835429430) (lf 12282388643) (lf 12282388643)) (node (lf 53332690034767) (lf 828750302701420570) (lf 53332690034767) (lf 53332690034767)) (lf 3539291)) (node (node (lf 18143888236565) (lf 125358017052700) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691405487) (lf 125358956085338) (lf 106115691405487) (lf 106115691405487)) (lf 15638257893) (lf 1035913683047514123))) (node (node (node (lf 7158066364012550996100) (lf 102263641866298) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 100067101540406) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15637995657) (lf 1103509463195516966) (lf 15637995657) (lf 15637995657)) (lf 3383707)) (node (node (lf 385041) (lf 819740897712504856) (lf 385041) (lf 385041)) (node (lf 97318390292645) (lf 119860458373172) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448525) (lf 6272559594774731063308) (lf 14027448525) (lf 14027448525)) (lf 3359031)) (node (node (lf 46731190542357) (lf 15301804056) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015777091735) (lf 1026940574290886714) (lf 105015777091735) (lf 105015777091735)) (node (lf 193520556703776) (lf 828759099465662500) (lf 193520556703776) (lf 193520556703776)) (lf 3359091)) (node (node (lf 103914654638221) (lf 125354795532316) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738356162593) (lf 1103463281693196296) (lf 35738356162593) (lf 35738356162593)) (lf 131407411994831) (lf 126453166161960))) (node (node (node (lf 10000375941) (lf 13690896395) (lf 10000375941) (lf 10000375941)) (node (lf 56628003282983) (lf 119860459044954) (lf 56628003282983) (lf 56628003282983)) (node (lf 120410416455883) (lf 134704134553680) (lf 120410416455883) (lf 120410416455883)) (lf 3260687)) (node (node (lf 1695883) (lf 15703801880) (lf 1695883) (lf 1695883)) (node (lf 4228243499) (lf 119854821228596) (lf 4228243499) (lf 4228243499)) (node (lf 1728663) (lf 828759097855049740) (lf 1728663) (lf 1728663)) (lf 3440961)) (node (node (lf 10256632912558071889926) (lf 819740897712701468) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 34638576050203) (lf 1035933474257371200) (lf 34638576050203) (lf 34638576050203)) (node (lf 1099005867797004484) (lf 882806693846089776) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 9060483083)) (node (node (lf 6375596059) (lf 15301247016) (lf 6375596059) (lf 6375596059)) (node (lf 141300197695649) (lf 1103473177566429196) (lf 141300197695649) (lf 141300197695649)) (lf 974899) (lf 126455380754443))) (node (node (node (lf 22541666230281) (lf 8053751815) (lf 22541666230281) (lf 22541666230281)) (node (lf 26940786663461) (lf 11543707744) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724033677) (lf 1103509466014089296) (lf 114912724033677) (lf 114912724033677)) (lf 3375389)) (node (node (lf 3288604689) (lf 126450682724376) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 864791189650931766) (lf 1450033) (lf 1450033)) (node (lf 121510733439179) (lf 891813891221798932) (lf 121510733439179) (lf 121510733439179)) (lf 3244363)) (node (node (lf 50031738740763) (lf 7084387479601361141788) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107373) (lf 15302492280) (lf 12685107373) (lf 12685107373)) (node (lf 131407277777063) (lf 1044946176573243466) (lf 131407277777063) (lf 131407277777063)) (lf 15704612888)) (node (node (lf 53330676293663) (lf 15302492200) (lf 53330676293663) (lf 53330676293663)) (node (lf 15235375299) (lf 1103473178237517846) (lf 15235375299) (lf 15235375299)) (lf 206716307161192) (lf 119855827861556)))) (node (node (node (node (lf 1138821) (lf 125356540518454) (lf 1138821) (lf 1138821)) (node (lf 2886000675) (lf 102266124582964) (lf 2886000675) (lf 2886000675)) (node (lf 1695943) (lf 1103503965503078436) (lf 1695943) (lf 1695943)) (lf 2105537)) (node (node (lf 1206980094371930122) (lf 15705342091) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 102815948431523) (lf 1035930175722176564) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448519) (lf 8560081958509419560968) (lf 14027448519) (lf 14027448519)) (lf 3195179)) (node (node (lf 12013707411) (lf 119852807913496) (lf 12013707411) (lf 12013707411)) (node (lf 837769598262853778) (lf 864793388674187322) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1576312652513787934) (lf 828753601639006240) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3342687)) (node (node (lf 1279039888305635348) (lf 85768350105628) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953575607) (lf 128658163056730) (lf 12953575607) (lf 12953575607)) (lf 131407411765419) (lf 85771236081692))) (node (node (node (lf 2483101701) (lf 102263642062906) (lf 2483101701) (lf 2483101701)) (node (lf 1315073083908046852) (lf 100067101835318) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1908933) (lf 134702523875376) (lf 1908933) (lf 1908933)) (lf 3260681)) (node (node (lf 385031) (lf 125354794778648) (lf 385031) (lf 385031)) (node (lf 97318390243469) (lf 15705145396) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 7231790286609372577804) (lf 6107603027) (lf 6107603027)) (lf 3359035)) (node (node (lf 46732801187861) (lf 85767544438812) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642742935) (lf 1035930176930496570) (lf 105015642742935) (lf 105015642742935)) (node (lf 15504023779) (lf 828759099599880230) (lf 15504023779) (lf 15504023779)) (lf 3375481)) (node (node (lf 8117288054694580748428) (lf 102266124582952) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691421881) (lf 1103475376321282056) (lf 106115691421881) (lf 106115691421881)) (lf 16040911055) (lf 100067101294603))) (node (node (node (lf 13221666949) (lf 15302492299) (lf 13221666949) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 119858310889556) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314784459) (lf 1103490773108179006) (lf 129207314784459) (lf 129207314784459)) (lf 3211543)) (node (node (lf 1433759) (lf 11543412760) (lf 1433759) (lf 1433759)) (node (lf 7449600047) (lf 8053850164) (lf 7449600047) (lf 7449600047)) (node (lf 14967005383) (lf 7674737324360576057356) (lf 14967005383) (lf 14967005383)) (lf 3178821)) (node (node (lf 10671546515) (lf 981870486713958428) (lf 10671546515) (lf 10671546515)) (node (lf 1414162721943142426) (lf 128655746334784) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1099005867796758692) (lf 1044936280431722544) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 9060024344)) (node (node (lf 10805829787) (lf 864791188308672552) (lf 10805829787) (lf 10805829787)) (node (lf 9445602264933595480224) (lf 1103496267310956556) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1666396739890462770) (lf 11543863416))) (node (node (node (lf 9740061028098481635332) (lf 125358956036107) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 57727649128487) (lf 15704883320) (lf 57727649128487) (lf 57727649128487)) (node (lf 936861435992506508) (lf 5460866824533992112136) (lf 936861435992506508) (lf 936861435992506508)) (lf 3522845)) (node (node (lf 10805715085) (lf 125356539822104) (lf 10805715085) (lf 10805715085)) (node (lf 11215908654132681310224) (lf 125358017265718) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 122610245001371) (lf 1044936278552674324) (lf 122610245001371) (lf 122610245001371)) (lf 3244369)) (node (node (lf 102815008792731) (lf 837755299040804892) (lf 102815008792731) (lf 102815008792731)) (node (lf 12684992669) (lf 125358956036180) (lf 12684992669) (lf 12684992669)) (lf 127008828350631) (lf 94568469200907)) (node (node (lf 53330676293657) (lf 6443139112) (lf 53330676293657) (lf 53330676293657)) (node (lf 178125514752004) (lf 1103509462121775126) (lf 178125514752004) (lf 178125514752004)) (lf 2105589) (lf 15301246987))))) (node (node (node (node (node (lf 155653) (lf 15703900171) (lf 155653) (lf 155653)) (node (lf 87046201075363972919787536) (lf 119853210615848) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13758931077) (lf 1103490771094913056) (lf 13758931077) (lf 13758931077)) (lf 1810621)) (node (node (lf 221195) (lf 119856096542810) (lf 221195) (lf 221195)) (node (lf 57727649128457) (lf 981884780365135924) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436465227) (lf 828744803935240200) (lf 5436465227) (lf 5436465227)) (lf 3195173)) (node (node (lf 14026940553) (lf 102261024309272) (lf 14026940553) (lf 14026940553)) (node (lf 105564995960976) (lf 1035927976699134006) (lf 105564995960976) (lf 105564995960976)) (node (lf 990912328639266970) (lf 828759098526138390) (lf 990912328639266970) (lf 990912328639266970)) (lf 3424597)) (node (node (lf 120409073868947) (lf 8043645193033766928412) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356244511) (lf 8053850196) (lf 35738356244511) (lf 35738356244511)) (lf 1071984270166769830) (lf 837755301658050588))) (node (node (node (lf 1335431) (lf 100063611633675) (lf 1335431) (lf 1335431)) (node (lf 12013838499) (lf 11543511092) (lf 12013838499) (lf 12013838499)) (node (lf 15637995717) (lf 134702523793446) (lf 15637995717) (lf 15637995717)) (lf 3252619)) (node (node (lf 112710479093893) (lf 126451891093515) (lf 112710479093893) (lf 112710479093893)) (node (lf 129205167055019) (lf 981890277923356724) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040714443) (lf 1071957875511640072) (lf 16040714443) (lf 16040714443)) (lf 3260721)) (node (node (lf 12013756563) (lf 119853210615832) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 128656552181818) (lf 1499191) (lf 1499191)) (node (lf 14967070927) (lf 8560081971703559094304) (lf 14967070927) (lf 14967070927)) (lf 3539297)) (node (node (lf 88521223397517) (lf 981870487116922908) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819325111) (lf 15301804128) (lf 12819325111) (lf 12819325111)) (lf 129207784521898) (lf 100059182333963))) (node (node (node (lf 2483200005) (lf 105562176749632) (lf 2483200005) (lf 2483200005)) (node (lf 1026915284114751620) (lf 102266125090874) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15638077577) (lf 1103496269726875696) (lf 15638077577) (lf 15638077577)) (lf 3244301)) (node (node (lf 1187979) (lf 3489988632) (lf 1187979) (lf 1187979)) (node (lf 846773498580074636) (lf 126450682986548) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14698569875) (lf 8559955859918876213260) (lf 14698569875) (lf 14698569875)) (lf 3211583)) (node (node (lf 10000416900) (lf 94568469397532) (lf 10000416900) (lf 10000416900)) (node (lf 855784546461073558) (lf 105559559405632) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15504007331) (lf 909828290939273254) (lf 15504007331) (lf 15504007331)) (lf 3506553)) (node (node (lf 1302559) (lf 100059182432296) (lf 1302559) (lf 1302559)) (node (lf 141300197744825) (lf 1103490769484300296) (lf 141300197744825) (lf 141300197744825)) (lf 7449747505) (lf 13691617291))) (node (node (node (lf 319495) (lf 13691191307) (lf 319495) (lf 319495)) (node (lf 127005875298467) (lf 119858310938714) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634058124478226456714) (lf 1103512763743715396) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3522841)) (node (node (lf 1140957193) (lf 102258474123288) (lf 1140957193) (lf 1140957193)) (node (lf 11745452199) (lf 126451891093556) (lf 11745452199) (lf 11745452199)) (node (lf 1794139) (lf 6493992585651732906004) (lf 1794139) (lf 1794139)) (lf 3211591)) (node (node (lf 13745439023113) (lf 85769960456220) (lf 13745439023113) (lf 13745439023113)) (node (lf 102816351084699) (lf 15705145428) (lf 102816351084699) (lf 102816351084699)) (node (lf 61029808136231) (lf 8560181059691454447664) (lf 61029808136231) (lf 61029808136231)) (lf 102263641554968)) (node (node (lf 12819095707) (lf 102260219002920) (lf 12819095707) (lf 12819095707)) (node (lf 6644342851) (lf 1103478675661520916) (lf 6644342851) (lf 6644342851)) (lf 1859763) (lf 102263909990452)))) (node (node (node (node (lf 286731) (lf 837769590141796363) (lf 286731) (lf 286731)) (node (lf 88521290514576) (lf 126459138850856) (lf 88521290514576) (lf 88521290514576)) (node (lf 1630279) (lf 1103473179177041956) (lf 1630279) (lf 1630279)) (lf 17248805055)) (node (node (lf 1269899) (lf 15704580192) (lf 1269899) (lf 1269899)) (node (lf 10920940892388331913224) (lf 128655074705460) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 5302214727) (lf 828752500516749320) (lf 5302214727) (lf 5302214727)) (lf 3227943)) (node (node (lf 7674638256168252833928) (lf 102262634922008) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959857203) (lf 8486484158687564480566) (lf 3959857203) (lf 3959857203)) (node (lf 14832738461) (lf 936849887629803542) (lf 14832738461) (lf 14832738461)) (lf 3391835)) (node (node (lf 8043618171440365453450) (lf 1053947876390469660) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11732417495893667069982) (lf 128658296324180) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 7047274537) (lf 85770967351324))) (node (node (node (lf 1335443) (lf 102263641767994) (lf 1335443) (lf 1335443)) (node (lf 15235080355) (lf 11543707700) (lf 15235080355) (lf 15235080355)) (node (lf 14027382921) (lf 1103492970520854566) (lf 14027382921) (lf 14027382921)) (lf 3482023)) (node (node (lf 7526974222789667537028) (lf 85764591550488) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8633913991695816810634) (lf 128655745876020) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1712209) (lf 5903624713299868942348) (lf 1712209) (lf 1712209)) (lf 3424565)) (node (node (lf 46731190509587) (lf 15704260632) (lf 46731190509587) (lf 46731190509587)) (node (lf 11437512780695877238806) (lf 125356808503354) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 193520556818512) (lf 6494001601647080685604) (lf 193520556818512) (lf 193520556818512)) (lf 3309935)) (node (node (lf 121506572230797) (lf 85769960816668) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819292319) (lf 15705342072) (lf 12819292319) (lf 12819292319)) (lf 7449927727) (lf 15301148683))) (node (node (node (lf 10000343173) (lf 128655745875979) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 128655746760768) (lf 1368103) (lf 1368103)) (node (lf 1486230763019452426) (lf 134703329247300) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 3162383)) (node (node (lf 1695889) (lf 119852807553048) (lf 1695889) (lf 1695889)) (node (lf 4228259887) (lf 125358956036148) (lf 4228259887) (lf 4228259887)) (node (lf 186922681532436) (lf 828750301761896460) (lf 186922681532436) (lf 186922681532436)) (lf 3350935)) (node (node (lf 30238650343447) (lf 125355869569052) (lf 30238650343447) (lf 30238650343447)) (node (lf 12886417590) (lf 981890278326222912) (lf 12886417590) (lf 12886417590)) (node (lf 128108474425509) (lf 1071957877524906022) (lf 128108474425509) (lf 128108474425509)) (lf 3416479)) (node (node (lf 6375612447) (lf 5637570600) (lf 6375612447) (lf 6375612447)) (node (lf 106115557105825) (lf 1103509461182251016) (lf 106115557105825) (lf 106115557105825)) (lf 7047094321) (lf 119858310889483))) (node (node (node (lf 1368199) (lf 126452897726548) (lf 1368199) (lf 1368199)) (node (lf 1035927981061849222) (lf 119858311135322) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724082829) (lf 1103496271471706186) (lf 114912724082829) (lf 114912724082829)) (lf 3277083)) (node (node (lf 2214731785) (lf 119852807651352) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 8043618185729653817398) (lf 16040452263) (lf 16040452263)) (node (lf 1558297154224209946) (lf 828759098391920660) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3342663)) (node (node (lf 1261025489527668744) (lf 1026920781068025884) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 846779546229620890) (lf 119860458618970) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 128108608643271) (lf 1044942878038360132) (lf 128108608643271) (lf 128108608643271)) (lf 9060483096)) (node (node (lf 14966841503) (lf 1035933474257109032) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 1103496267847827476) (lf 15235326147) (lf 15235326147)) (lf 8121147495) (lf 13690634251)))) (node (node (node (node (lf 548899) (lf 981884780365135883) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 126451891093544) (lf 1335331) (lf 1335331)) (node (lf 1468229558850871302) (lf 1103489671851704356) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 17181687998)) (node (node (lf 9887580933094851559428) (lf 126459138850827) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 10994520702000933650442) (lf 981886979388424244) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449731143) (lf 8560036922513145774088) (lf 7449731143) (lf 7449731143)) (lf 3424553)) (node (node (lf 1812127763) (lf 105561169854488) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 125356540362806) (lf 12282388627) (lf 12282388627)) (node (lf 53332690034719) (lf 828753601236353050) (lf 53332690034719) (lf 53332690034719)) (lf 3162463)) (node (node (lf 18143888236557) (lf 128656551936028) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691405471) (lf 1035947767908532314) (lf 106115691405471) (lf 106115691405471)) (lf 15638249700) (lf 128653329661963))) (node (node (node (lf 1089541) (lf 125356808290315) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 981884785868357686) (lf 1351717) (lf 1351717)) (node (lf 1712325) (lf 1103512761730449446) (lf 1712325) (lf 1712325)) (lf 3178761)) (node (node (lf 647185) (lf 837755296490422296) (lf 647185) (lf 647185)) (node (lf 97318390292621) (lf 13690994740) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027432081) (lf 6493920523659648335884) (lf 14027432081) (lf 14027432081)) (lf 3408183)) (node (node (lf 46732801155093) (lf 15704457240) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107859607) (lf 981886981401952314) (lf 101717107859607) (lf 101717107859607)) (node (lf 1859683) (lf 8560081973902582349860) (lf 1859683) (lf 1859683)) (lf 3391859)) (node (node (lf 121506840682637) (lf 1035913684256079900) (lf 121506840682637) (lf 121506840682637)) (node (lf 175926223028272) (lf 1103469878763061256) (lf 175926223028272) (lf 175926223028272)) (lf 131407411994799) (lf 15704612904))) (node (node (node (lf 11074117765) (lf 119860458373131) (lf 11074117765) (lf 11074117765)) (node (lf 56628540153895) (lf 15302492332) (lf 56628540153895) (lf 56628540153895)) (node (lf 129206509478091) (lf 134705074077790) (lf 129206509478091) (lf 129206509478091)) (lf 3293455)) (node (node (lf 1302663) (lf 8053391384) (lf 1302663) (lf 1302663)) (node (lf 7449468971) (lf 15301607476) (lf 7449468971) (lf 7449468971)) (node (lf 1827015) (lf 8560081960708442816524) (lf 1827015) (lf 1827015)) (lf 3506497)) (node (node (lf 10256632915856673923078) (lf 837755296490618908) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1414164371814629418) (lf 105561170116672) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1099005867797004452) (lf 891813893100847152) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 126452897726475)) (node (node (lf 4228112407) (lf 126450682724392) (lf 4228112407) (lf 4228112407)) (node (lf 141300197630113) (lf 1103478675124649996) (lf 141300197630113) (lf 141300197630113)) (lf 811091) (lf 15704883211))) (node (node (node (lf 79790579942186610048679940) (lf 9060679764) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 22542605918217) (lf 15705342124) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510062301325) (lf 1103512764549021776) (lf 121510062301325) (lf 121510062301325)) (lf 3391773)) (node (node (lf 5436088337) (lf 15703900184) (lf 5436088337) (lf 5436088337)) (node (lf 3288719401) (lf 864791190456238134) (lf 3288719401) (lf 3288719401)) (node (lf 121510733373595) (lf 909828289731313684) (lf 121510733373595) (lf 121510733373595)) (lf 3342667)) (node (node (lf 85231410240267290920763402) (lf 918836589034422300) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685107357) (lf 126457528385638) (lf 12685107357) (lf 12685107357)) (node (lf 128108608413863) (lf 1044949475108126800) (lf 128108608413863) (lf 128108608413863)) (lf 9060679704)) (node (node (lf 35736342732825) (lf 15705145384) (lf 35736342732825) (lf 35736342732825)) (node (lf 8338874188302428700867) (lf 1103478675795738646) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 206716307161192) (lf 119852807651339)))) (node (node (node (node (lf 1204357) (lf 1035927976698888203) (lf 1204357) (lf 1204357)) (node (lf 3422871587) (lf 105564659515444) (lf 3422871587) (lf 3422871587)) (node (lf 1892551) (lf 1103509463061299236) (lf 1892551) (lf 1892551)) (lf 3162371)) (node (node (lf 95118293082253) (lf 15301804043) (lf 95118293082253) (lf 95118293082253)) (node (lf 129204227498147) (lf 128655343173684) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966989007) (lf 8781442887394336833544) (lf 14966989007) (lf 14966989007)) (lf 3244331)) (node (node (lf 14161191059) (lf 15301509144) (lf 14161191059) (lf 14161191059)) (node (lf 169328347856932) (lf 864793391090106426) (lf 169328347856932) (lf 169328347856932)) (node (lf 1576312102422429726) (lf 7674593220167616217120) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3408225)) (node (node (lf 1279039888305635340) (lf 125354795237404) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953575599) (lf 125358956281946) (lf 12953575599) (lf 12953575599)) (lf 129207851638955) (lf 11543863336))) (node (node (node (lf 4630585349) (lf 102262634921995) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565667) (lf 112162669690938) (lf 125905692565667) (lf 125905692565667)) (node (lf 1613961) (lf 1103486374122078256) (lf 1613961) (lf 1613961)) (lf 3293449)) (node (node (lf 385055) (lf 1035913683047514136) (lf 385055) (lf 385055)) (node (lf 846773498580123812) (lf 13691191348) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1794259) (lf 7305577262904345001996) (lf 1794259) (lf 1794259)) (lf 3391803)) (node (node (lf 46732801122309) (lf 981870486713860124) (lf 46732801122309) (lf 46732801122309)) (node (lf 855785096552530086) (lf 128655343681594) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 15772459235) (lf 8560081975002093977638) (lf 15772459235) (lf 15772459235)) (lf 3408249)) (node (node (lf 8117414157133615939732) (lf 13691617320) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115691421873) (lf 1103478674856214536) (lf 106115691421873) (lf 106115691421873)) (lf 16040911023) (lf 100067101990966))) (node (node (node (lf 13221798021) (lf 126457528238091) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120682653817520134) (lf 11543511124) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129207314800843) (lf 1103496270666399806) (lf 129207314800843) (lf 129207314800843)) (lf 3227927)) (node (node (lf 1695903) (lf 15302230040) (lf 1695903) (lf 1695903)) (node (lf 11879702699) (lf 126459138850868) (lf 11879702699) (lf 11879702699)) (node (lf 14967005335) (lf 828744804740546580) (lf 14967005335) (lf 14967005335)) (lf 3195205)) (node (node (lf 12282159251) (lf 85768349843484) (lf 12282159251) (lf 12282159251)) (node (lf 105016045559979) (lf 119860458373204) (lf 105016045559979) (lf 105016045559979)) (node (lf 1892455) (lf 8560145030894435418160) (lf 1892455) (lf 1892455)) (lf 3489857543)) (node (node (lf 10805829783) (lf 100061195714600) (lf 10805829783) (lf 10805829783)) (node (lf 9445602263833815416992) (lf 1103509461450686476) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 2007267) (lf 100059182432267))) (node (node (node (lf 9740061028098951421958) (lf 1035947767908483083) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 57727112241161) (lf 837769590141796404) (lf 57727112241161) (lf 57727112241161)) (node (lf 990906280989769868) (lf 6051198663690790535176) (lf 990906280989769868) (lf 990906280989769868)) (lf 3178785)) (node (node (lf 11879456909) (lf 128655074705432) (lf 11879456909) (lf 11879456909)) (node (lf 106114751783085) (lf 128656552149046) (lf 106114751783085) (lf 106114751783085)) (node (lf 120410684874907) (lf 1071957876316946452) (lf 120410684874907) (lf 120410684874907)) (lf 3260753)) (node (node (lf 120407194837147) (lf 1026922980091314204) (lf 120407194837147) (lf 120407194837147)) (node (lf 864795044787617948) (lf 119854821228628) (lf 864795044787617948) (lf 864795044787617948)) (lf 131407143297191) (lf 85770967089180)) (node (node (lf 53330676293649) (lf 15301509160) (lf 53330676293649) (lf 53330676293649)) (node (lf 13758931139) (lf 1103473178908606496) (lf 13758931139) (lf 13758931139)) (lf 2105565) (lf 15301959732))))) (node (node (node (node (node (lf 286725) (lf 9060679732) (lf 286725) (lf 286725)) (node (lf 106113677910173) (lf 1035947767908483112) (lf 106113677910173) (lf 106113677910173)) (node (lf 15369543813) (lf 1103496268653133856) (lf 15369543813) (lf 15369543813)) (lf 140753864720572)) (node (node (lf 352267) (lf 15301927008) (lf 352267) (lf 352267)) (node (lf 10920940892388331929636) (lf 100062001020980) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 5436465223) (lf 828750301493461000) (lf 5436465223) (lf 5436465223)) (lf 3227941)) (node (node (lf 11879587985) (lf 125356808290328) (lf 11879587985) (lf 11879587985)) (node (lf 105564995944592) (lf 128655074951222) (lf 105564995944592) (lf 105564995944592)) (node (lf 999919527894007962) (lf 7305703369191469744150) (lf 999919527894007962) (lf 999919527894007962)) (lf 3490133)) (node (node (lf 6862900449933387776138) (lf 864776896805077020) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638576148527) (lf 126459138850900) (lf 34638576148527) (lf 34638576148527)) (lf 1071983720075411622) (lf 837755296490422283))) (node (node (node (lf 1597575) (lf 864793387331960843) (lf 1597575) (lf 1597575)) (node (lf 15235063971) (lf 15302230068) (lf 15235063971) (lf 15235063971)) (node (lf 13356277897) (lf 1103486373450989606) (lf 13356277897) (lf 13356277897)) (lf 3318163)) (node (node (lf 112711552835717) (lf 126453166309478) (lf 112711552835717) (lf 112711552835717)) (node (lf 129205167022243) (lf 105559559241780) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966972615) (lf 8560145008904202862600) (lf 14966972615) (lf 14966972615)) (lf 3309873)) (node (node (lf 14161240211) (lf 125358956036120) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 112162669264954) (lf 34638307581975) (lf 34638307581975)) (node (lf 1827023) (lf 1044936279357980704) (lf 1827023) (lf 1827023)) (lf 3457383)) (node (node (lf 121506840682651) (lf 1026940572277620764) (lf 121506840682651) (lf 121506840682651)) (node (lf 12819325103) (lf 126451891093600) (lf 12819325103) (lf 12819325103)) (lf 1071985919098699946) (lf 102258474024971))) (node (node (node (lf 4630683653) (lf 105562445185088) (lf 4630683653) (lf 4630683653)) (node (lf 125355399856260) (lf 105564659679296) (lf 125355399856260) (lf 125355399856260)) (node (lf 1908873) (lf 1103509463866605616) (lf 1908873) (lf 1908873)) (lf 3260685)) (node (node (lf 1187975) (lf 102258474024984) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 15704162356) (lf 1433647) (lf 1433647)) (node (lf 186922681647172) (lf 8781316788803793485836) (lf 186922681647172) (lf 186922681647172)) (lf 3244351)) (node (node (lf 85771907383428) (lf 819749700650844188) (lf 85771907383428) (lf 85771907383428)) (node (lf 12886417590) (lf 125357211156544) (lf 12886417590) (lf 12886417590)) (node (lf 15772442819) (lf 936849888703545382) (lf 15772442819) (lf 15772442819)) (lf 3539321)) (node (node (lf 2214846491) (lf 102258474123304) (lf 2214846491) (lf 2214846491)) (node (lf 106115691323553) (lf 1103492968507588616) (lf 106115691323553) (lf 106115691323553)) (lf 860241) (lf 13691617419))) (node (node (node (lf 581639) (lf 9060483156) (lf 581639) (lf 581639)) (node (lf 127005875364007) (lf 125358956707930) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058124478159274122) (lf 1103496271203270726) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3162395)) (node (node (lf 2214731789) (lf 105557411659800) (lf 2214731789) (lf 2214731789)) (node (lf 12819226795) (lf 15704457268) (lf 12819226795) (lf 12819226795)) (node (lf 52232909840411) (lf 6494001592850987663380) (lf 52232909840411) (lf 52232909840411)) (lf 3227975)) (node (node (lf 18143619768329) (lf 6863008536317934354460) (lf 18143619768329) (lf 18143619768329)) (node (lf 855787295844221098) (lf 13691191380) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 108203214782563847118798918) (lf 8781541988576371720240) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 13691314200)) (node (node (lf 14966579355) (lf 102262634922024) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 134702523645972) (lf 5033746499) (lf 5033746499)) (lf 1728691) (lf 105557411659787)))) (node (node (node (node (lf 548875) (lf 864791188308672523) (lf 548875) (lf 548875)) (node (lf 105563922088092) (lf 15705341992) (lf 105563922088092) (lf 105563922088092)) (node (lf 1468216364241534982) (lf 1103478676735262756) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 16040845503)) (node (node (lf 1400971) (lf 15704260619) (lf 1400971) (lf 1400971)) (node (lf 1400875) (lf 864793387331960884) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 8560027915313891016712) (lf 6375989323) (lf 6375989323)) (lf 3260711)) (node (node (lf 1204243) (lf 105558753935384) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 1053962171786674230) (lf 3959873587) (lf 3959873587)) (node (lf 121510666272924) (lf 1044936278686892054) (lf 121510666272924) (lf 121510666272924)) (lf 3440987)) (node (node (lf 8043618172539877081226) (lf 864776898415689756) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11732412989545260630046) (lf 126451891093588) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 66527500754985) (lf 85771235786780))) (node (node (node (lf 1597587) (lf 102260219002891) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 837769597792239670) (lf 12013887651) (lf 12013887651)) (node (lf 1908935) (lf 1103496269055787046) (lf 1908935) (lf 1908935)) (lf 3514795)) (node (node (lf 7527046280383705464964) (lf 94568469200920) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633913990596238000266) (lf 105561169854516) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6510223439) (lf 6051198665889813790732) (lf 6510223439) (lf 6510223439)) (lf 3506485)) (node (node (lf 46732801122323) (lf 8053850136) (lf 46732801122323) (lf 46732801122323)) (node (lf 101717107957927) (lf 102262635135034) (lf 101717107957927) (lf 101717107957927)) (node (lf 193520556818464) (lf 828753601907441700) (lf 193520556818464) (lf 193520556818464)) (lf 3457393)) (node (node (lf 88521223348365) (lf 1035953269090598940) (lf 88521223348365) (lf 88521223348365)) (node (lf 7084410014100092207262) (lf 128658296471654) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1648378493358686254) (lf 15301959720))) (node (node (node (lf 11074084997) (lf 105561169854475) (lf 11074084997) (lf 11074084997)) (node (lf 30239321546787) (lf 105564659974208) (lf 30239321546787) (lf 30239321546787)) (node (lf 1486237360290619402) (lf 134703463465030) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 3211535)) (node (node (lf 1302667) (lf 15301148696) (lf 1302667) (lf 1302667)) (node (lf 7449485359) (lf 1035947767908483124) (lf 7449485359) (lf 7449485359)) (node (lf 1827027) (lf 828753600296828940) (lf 1827027) (lf 1827027)) (lf 3375425)) (node (node (lf 84022336846697872777953286) (lf 128654404452380) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1573049) (lf 1026940574693539904) (lf 1573049) (lf 1573049)) (node (lf 125909316706469) (lf 8560145025396877279270) (lf 125909316706469) (lf 125909316706469)) (lf 3383707)) (node (node (lf 2080595991) (lf 119852807651368) (lf 2080595991) (lf 2080595991)) (node (lf 106115288670369) (lf 1103512759717183496) (lf 106115288670369) (lf 106115288670369)) (lf 1657385142991847472) (lf 119858311290970))) (node (node (node (lf 1630343) (lf 126450682986507) (lf 1630343) (lf 1630343)) (node (lf 1035927981531652230) (lf 15302230112) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 112713566560397) (lf 1103509465611436106) (lf 112713566560397) (lf 112713566560397)) (lf 3293467)) (node (node (lf 3288473609) (lf 6442876952) (lf 3288473609) (lf 3288473609)) (node (lf 16040583343) (lf 837769592691966006) (lf 16040583343) (lf 16040583343)) (node (lf 1558295504352788506) (lf 855785094202769428) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162443)) (node (node (lf 1269787) (lf 8486322014807327686684) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 13691191392) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 128108608643239) (lf 1044943977549987910) (lf 128108608643239) (lf 128108608643239)) (lf 15301926936)) (node (node (lf 8191210140627843104918) (lf 13690896424) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13624729795) (lf 1103509461987557396) (lf 13624729795) (lf 13624729795)) (lf 8121147447) (lf 9060384820)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064618610742) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 15704457256) (lf 2617548835) (lf 2617548835)) (node (lf 12027736546106338197510) (lf 1103490771363348516) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 140753462083774)) (node (node (lf 9887580933094851559428) (lf 126459139154022) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 102816082665643) (lf 102261024309300) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449862223) (lf 828759097586614280) (lf 7449862223) (lf 7449862223)) (lf 3457321)) (node (node (lf 10134659219) (lf 15302492184) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 1035927977907241014) (lf 12550824099) (lf 12550824099)) (node (lf 12913153249393756454942) (lf 1044936278955327514) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3277151)) (node (node (lf 15944730714125) (lf 112160655999004) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575611) (lf 128657490968666) (lf 12953575611) (lf 12953575611)) (lf 131407411962059) (lf 85770967646236))) (node (node (node (lf 872488965) (lf 1035930175722176523) (lf 872488965) (lf 872488965)) (node (lf 29139809902627) (lf 125356540788790) (lf 29139809902627) (lf 29139809902627)) (node (lf 15638077637) (lf 1103478677137915946) (lf 15638077637) (lf 15638077637)) (lf 3211529)) (node (node (lf 253963) (lf 864776894657298456) (lf 253963) (lf 253963)) (node (lf 103915460059301) (lf 15302492212) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912791199888) (lf 828743704692031500) (lf 114912791199888) (lf 114912791199888)) (lf 3424567)) (node (node (lf 29139004465157) (lf 85765396955164) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015642841239) (lf 102262635233338) (lf 105015642841239) (lf 105015642841239)) (node (lf 6913024067) (lf 1044936279626416164) (lf 6913024067) (lf 6913024067)) (lf 3506547)) (node (node (lf 121506572181645) (lf 128653330415644) (lf 121506572181645) (lf 121506572181645)) (node (lf 175926223028256) (lf 1103472077786349576) (lf 175926223028256) (lf 175926223028256)) (lf 16040943823) (lf 9060679720))) (node (node (node (lf 13221601413) (lf 13691314272) (lf 13221601413) (lf 13221601413)) (node (lf 56628540203047) (lf 15705145516) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410282221763) (lf 134705745166440) (lf 120410282221763) (lf 120410282221763)) (lf 3326223)) (node (node (lf 1433735) (lf 11543150616) (lf 1433735) (lf 1433735)) (node (lf 4228243495) (lf 126450683084852) (lf 4228243495) (lf 4228243495)) (node (lf 1826967) (lf 1044936278015803404) (lf 1826967) (lf 1826967)) (lf 3522881)) (node (node (lf 10256632915856606773254) (lf 864776894657495068) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1414164371814629402) (lf 125357211451456) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9003056068993060733092) (lf 936849889374634032) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 85770966892568)) (node (node (lf 6375596055) (lf 15703900200) (lf 6375596055) (lf 6375596055)) (node (lf 9445602264933595545776) (lf 134702523580428) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 811059) (lf 15704883339))) (node (node (node (lf 9739988966106397196292) (lf 8053751819) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 57727112241189) (lf 15302230136) (lf 57727112241189) (lf 57727112241189)) (node (lf 121509793800333) (lf 1103509466953613406) (lf 121509793800333) (lf 121509793800333)) (lf 3440925)) (node (node (lf 5436219409) (lf 8053489688) (lf 5436219409) (lf 5436219409)) (node (lf 4362477615) (lf 8486367065097252634678) (lf 4362477615) (lf 4362477615)) (node (lf 122610245066955) (lf 936849887495585812) (lf 122610245066955) (lf 122610245066955)) (lf 3178833)) (node (node (lf 85232590831888008332066826) (lf 837755298235498524) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559213) (lf 15705145464) (lf 12953559213) (lf 12953559213)) (node (lf 131407143526599) (lf 1044957171689521246) (lf 131407143526599) (lf 131407143526599)) (lf 8053260299)) (node (node (lf 53328528777241) (lf 13691191336) (lf 53328528777241) (lf 53328528777241)) (node (lf 1613893) (lf 134702523662358) (lf 1613893) (lf 1613893)) (lf 25233924214) (lf 9060483124)))) (node (node (node (node (lf 1335429) (lf 1035927979182309430) (lf 1335429) (lf 1335429)) (node (lf 6644097059) (lf 13691617332) (lf 6644097059) (lf 6644097059)) (node (lf 15503843527) (lf 1103512761596231716) (lf 15503843527) (lf 15503843527)) (lf 3187075)) (node (node (lf 112710479126669) (lf 15301959800) (lf 112710479126669) (lf 112710479126669)) (node (lf 129205167038635) (lf 102262634922036) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040730831) (lf 891813890416492552) (lf 16040730831) (lf 16040730831)) (lf 3309867)) (node (node (lf 10403111059) (lf 126450682986520) (lf 10403111059) (lf 10403111059)) (node (lf 169328347856916) (lf 112162668970042) (lf 169328347856916) (lf 169328347856916)) (node (lf 14967070927) (lf 8560036935707285307424) (lf 14967070927) (lf 14967070927)) (lf 3440993)) (node (node (lf 1279038238836817932) (lf 1035913683047972892) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953575583) (lf 1053968771272458330) (lf 12953575583) (lf 12953575583)) (lf 130857656139978) (lf 9060122664))) (node (node (node (lf 1409392645) (lf 112163071459339) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565637) (lf 102266124795962) (lf 125905692565637) (lf 125905692565637)) (node (lf 15637979273) (lf 1103489672657010736) (lf 15637979273) (lf 15637979273)) (lf 3326217)) (node (node (lf 647199) (lf 128653329661976) (lf 647199) (lf 647199)) (node (lf 792728653582860428) (lf 119852807913524) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728707) (lf 7453151215494289850380) (lf 1728707) (lf 1728707)) (lf 3440955)) (node (node (lf 85771907383428) (lf 125354794876956) (lf 85771907383428) (lf 85771907383428)) (node (lf 855785096552530070) (lf 112163071623232) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 15369789635) (lf 855785095410728998) (lf 15369789635) (lf 15369789635)) (lf 3424633)) (node (node (lf 8117414157133615939724) (lf 119858310889512) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691421857) (lf 134702523547656) (lf 106115691421857) (lf 106115691421857)) (lf 1076488969238724782) (lf 102266124582923))) (node (node (node (lf 1105927) (lf 15705145355) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952419553286) (lf 15302230100) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129207314768067) (lf 1103509464806129726) (lf 129207314768067) (lf 129207314768067)) (lf 3277079)) (node (node (lf 1695919) (lf 15704883224) (lf 1695919) (lf 1695919)) (node (lf 11879702695) (lf 15705342004) (lf 11879702695) (lf 11879702695)) (node (lf 14161600663) (lf 828747003763834900) (lf 14161600663) (lf 14161600663)) (lf 3227973)) (node (node (lf 12282224791) (lf 125354794975260) (lf 12282224791) (lf 12282224791)) (node (lf 105015911276715) (lf 13690994772) (lf 105015911276715) (lf 105015911276715)) (node (lf 61029942616135) (lf 7305793455477668479024) (lf 61029942616135) (lf 61029942616135)) (lf 9060122648)) (node (node (lf 12819112095) (lf 100062001020968) (lf 12819112095) (lf 12819112095)) (node (lf 1597507) (lf 1103512759985618956) (lf 1597507) (lf 1597507)) (lf 2007251) (lf 100064886702132))) (node (node (node (lf 79174032212100) (lf 128657490919435) (lf 79174032212100) (lf 79174032212100)) (node (lf 26940786647049) (lf 864791188308672564) (lf 26940786647049) (lf 26940786647049)) (node (lf 990904631520952460) (lf 6124985639985762959368) (lf 990904631520952460) (lf 990904631520952460)) (lf 3244321)) (node (node (lf 14026940557) (lf 864793387331960856) (lf 14026940557) (lf 14026940557)) (node (lf 106114751766673) (lf 112162400829494) (lf 106114751766673) (lf 106114751766673)) (node (lf 999920078253867210) (lf 8560145015501272629268) (lf 999920078253867210) (lf 999920078253867210)) (lf 3342673)) (node (node (lf 102814874558611) (lf 1053944577855537180) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564735) (lf 15301607508) (lf 1564735) (lf 1564735)) (lf 1071984270166999238) (lf 85765396856843)) (node (node (lf 87045020344130017658339344) (lf 126450682986536) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15369543875) (lf 134702523744288) (lf 15369543875) (lf 15369543875)) (lf 2105533) (lf 126450682724363))))) (node (node (node (node (node (lf 548869) (lf 8053489675) (lf 548869) (lf 548869)) (node (lf 106113677893777) (lf 119854821228584) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907840311429) (lf 1103503965234642976) (lf 125907840311429) (lf 125907840311429)) (lf 17248936159)) (node (node (lf 614411) (lf 126452897726560) (lf 614411) (lf 614411)) (node (lf 10920940888539839889416) (lf 125356539822132) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 6376005711) (lf 6125057697579801018376) (lf 6376005711) (lf 6376005711)) (lf 3162407)) (node (node (lf 14027071633) (lf 1035930175722176536) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 981884780768084022) (lf 1466419) (lf 1466419)) (node (lf 14832853197) (lf 8781442895090918227990) (lf 14832853197) (lf 14832853197)) (lf 3539285)) (node (node (lf 8043492070650799079562) (lf 1026926278626246684) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 96111964126363120197550110) (lf 15705342036) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1908841) (lf 837755301926486044))) (node (node (node (lf 1204363) (lf 112162668757003) (lf 1204363) (lf 1204363)) (node (lf 11476983971) (lf 126455380754484) (lf 11476983971) (lf 11476983971)) (node (lf 1712327) (lf 1103489671985922086) (lf 1712327) (lf 1712327)) (lf 3350935)) (node (node (lf 112711552966797) (lf 15704457227) (lf 112711552966797) (lf 112711552966797)) (node (lf 6862972516324592599178) (lf 125357210992692) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714439) (lf 5534689831825006821388) (lf 16040714439) (lf 16040714439)) (lf 3375413)) (node (node (lf 7748434236364146507923) (lf 128657490919448) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578662) (lf 981886979388637242) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1826975) (lf 8560145022098342395936) (lf 1826975) (lf 1826975)) (lf 3211631)) (node (node (lf 86322065875085) (lf 981870488727535644) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325087) (lf 15704457312) (lf 12819325087) (lf 12819325087)) (lf 1957999) (lf 9060384808))) (node (node (node (lf 4630814725) (lf 125357210992651) (lf 4630814725) (lf 4630814725)) (node (lf 1026915284114751620) (lf 981890283426496576) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044949476048404616) (lf 1103512762401538096) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 3293453)) (node (node (lf 1302673) (lf 13690535960) (lf 1302673) (lf 1302673)) (node (lf 3288719403) (lf 8053751860) (lf 3288719403) (lf 3288719403)) (node (lf 186922681647124) (lf 828747003226963980) (lf 186922681647124) (lf 186922681647124)) (lf 3277119)) (node (node (lf 10470203524) (lf 94568469659676) (lf 10470203524) (lf 10470203524)) (node (lf 12886417590) (lf 128655746039872) (lf 12886417590) (lf 12886417590)) (node (lf 15772442787) (lf 999900283486847014) (lf 15772442787) (lf 15772442787)) (lf 3187075)) (node (node (lf 2214846487) (lf 105557411659816) (lf 2214846487) (lf 2214846487)) (node (lf 141300197744801) (lf 1103496267042521096) (lf 141300197744801) (lf 141300197744801)) (lf 860209) (lf 11543412747))) (node (node (node (lf 1122439) (lf 9328918612) (lf 1122439) (lf 1122439)) (node (lf 819750800901554310) (lf 1035947772606201946) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912724082885) (lf 1103509465343000646) (lf 114912724082885) (lf 114912724082885)) (lf 3195163)) (node (node (lf 3288473613) (lf 13690634264) (lf 3288473613) (lf 3288473613)) (node (lf 16040452267) (lf 918836590779252790) (lf 16040452267) (lf 16040452267)) (node (lf 1558297154224275530) (lf 828753600833699860) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260743)) (node (node (lf 18143619751945) (lf 7084369465202851627036) (lf 18143619751945) (lf 18143619751945)) (node (lf 855787295844221082) (lf 125358956970074) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 108203214782563847118798886) (lf 8781695110963702595632) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 9060384792)) (node (node (lf 12819095703) (lf 105558753935400) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 1103489670777962516) (lf 13624713411) (lf 13624713411)) (lf 134155586912434) (lf 105562444922932)))) (node (node (node (node (lf 286739) (lf 100064618512438) (lf 286739) (lf 286739)) (node (lf 105563922088080) (lf 15301804072) (lf 105563922088080) (lf 105563922088080)) (node (lf 12027736546106338197510) (lf 134702523777060) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 17181819102)) (node (node (lf 1663115) (lf 9060679776) (lf 1663115) (lf 1663115)) (node (lf 10994520702000933650442) (lf 112162668757044) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449731147) (lf 6494001586253917896712) (lf 7449731147) (lf 7449731147)) (lf 3309863)) (node (node (lf 1543675923) (lf 125357210992664) (lf 1543675923) (lf 1543675923)) (node (lf 12550856883) (lf 1035927976699232310) (lf 12550856883) (lf 12550856883)) (node (lf 1826911) (lf 1071957876451164182) (lf 1826911) (lf 1826911)) (lf 3490139)) (node (node (lf 1286173) (lf 112160655704092) (lf 1286173) (lf 1286173)) (node (lf 106115691405495) (lf 15704457300) (lf 106115691405495) (lf 106115691405495)) (lf 8121032745) (lf 125354794778631))) (node (node (node (lf 1597603) (lf 981886979388424203) (lf 1597603) (lf 1597603)) (node (lf 15235113123) (lf 112162401255478) (lf 15235113123) (lf 15235113123)) (node (lf 1630345) (lf 1103503965637296166) (lf 1630345) (lf 1630345)) (lf 3547567)) (node (node (lf 253969) (lf 85765396856856) (lf 253969) (lf 253969)) (node (lf 8633913991695749628042) (lf 13690896436) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513262256791076880) (lf 6124985642184786214924) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 3522869)) (node (node (lf 29139004497941) (lf 15705341976) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015777091751) (lf 981886979791339578) (lf 105015777091751) (lf 105015777091751)) (node (lf 1585320401457250336) (lf 8560036937906308562980) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3482023)) (node (node (lf 121506840682645) (lf 128658162548764) (lf 121506840682645) (lf 121506840682645)) (node (lf 1581121) (lf 1103458883646619656) (lf 1581121) (lf 1581121)) (lf 16040943847) (lf 126452897726504))) (node (node (node (lf 13221568645) (lf 13691314260) (lf 13221568645) (lf 13221568645)) (node (lf 30239724216359) (lf 13691617364) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175256455500754599946) (lf 134703731900490) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3244303)) (node (node (lf 1433739) (lf 126450682626072) (lf 1433739) (lf 1433739)) (node (lf 3154468903) (lf 128657490919476) (lf 3154468903) (lf 3154468903)) (node (lf 1728711) (lf 8560036924712169029644) (lf 1728711) (lf 1728711)) (lf 3408193)) (node (node (lf 10256524826167014998022) (lf 94568469954588) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1531963) (lf 981890279936835648) (lf 1531963) (lf 1531963)) (node (lf 128108474179749) (lf 1044936280029069354) (lf 128108474179749) (lf 128108474179749)) (lf 9060024331)) (node (node (lf 4228112411) (lf 6442876968) (lf 4228112411) (lf 4228112411)) (node (lf 141300197695665) (lf 1103463281961631756) (lf 141300197695665) (lf 141300197695665)) (lf 974931) (lf 15302230027))) (node (node (node (lf 1122313) (lf 15704162315) (lf 1122313) (lf 1122313)) (node (lf 8486322024707295297670) (lf 15704883296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793849485) (lf 1103512764146368586) (lf 121509793849485) (lf 121509793849485)) (lf 3326235)) (node (node (lf 5435957257) (lf 15301247000) (lf 5435957257) (lf 5435957257)) (node (lf 8781505959783715651750) (lf 1026922981836144694) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122610379350171) (lf 882806691967041556) (lf 122610379350171) (lf 122610379350171)) (lf 3195211)) (node (node (lf 50031738724379) (lf 819740902141902876) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559227) (lf 15705342156) (lf 12953559227) (lf 12953559227)) (node (lf 131407277777095) (lf 1071965575314260038) (lf 131407277777095) (lf 131407277777095)) (lf 126452897726488)) (node (node (lf 1318945) (lf 119860458373160) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 1103512760522489876) (lf 14161633475) (lf 14161633475)) (lf 7986798647) (lf 5637570571)))) (node (node (node (node (lf 1106053) (lf 125356539822091) (lf 1106053) (lf 1106053)) (node (lf 2885984291) (lf 100067101294644) (lf 2885984291) (lf 2885984291)) (node (lf 1630403) (lf 1103496268921569316) (lf 1630403) (lf 1630403)) (lf 15973728446)) (node (node (lf 1206973497100812292) (lf 15705341963) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 129204361732267) (lf 125356808290356) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027448523) (lf 7305703361494888349704) (lf 14027448523) (lf 14027448523)) (lf 3162411)) (node (node (lf 10403094675) (lf 13691191320) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 128655075246134) (lf 12550824083) (lf 12550824083)) (node (lf 12913153249393756454942) (lf 8191210137324945391642) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3318163)) (node (node (lf 18143888187405) (lf 981870486714220572) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691372703) (lf 119854821277786) (lf 106115691372703) (lf 106115691372703)) (lf 131407411962027) (lf 85769960259595))) (node (node (node (lf 1409359877) (lf 128655343837242) (lf 1409359877) (lf 1409359877)) (node (lf 29139809902597) (lf 1035927981396901942) (lf 29139809902597) (lf 29139809902597)) (node (lf 14027366537) (lf 1103509463463952426) (lf 14027366537) (lf 14027366537)) (lf 3227913)) (node (node (lf 385035) (lf 981870486713761816) (lf 385035) (lf 385035)) (node (lf 95119232770189) (lf 126457528238132) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 7010429357724455305228) (lf 1728595) (lf 1728595)) (lf 3522871)) (node (node (lf 46731190509573) (lf 837755296490520604) (lf 46731190509573) (lf 46731190509573)) (node (lf 100617327796375) (lf 125356808798266) (lf 100617327796375) (lf 100617327796375)) (node (lf 6913024035) (lf 828755801064947750) (lf 6913024035) (lf 6913024035)) (lf 3252619)) (node (node (lf 6936696433977169445004) (lf 11543150632) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 175926222913568) (lf 1103473177297993736) (lf 175926222913568) (lf 175926222913568)) (lf 16040943791) (lf 11543150603))) (node (node (node (lf 11074183301) (lf 15302492171) (lf 11074183301) (lf 11074183301)) (node (lf 88858040197222780681601030) (lf 13691617400) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129206375243971) (lf 1103489673596534846) (lf 129206375243971) (lf 129206375243971)) (lf 3162391)) (node (node (lf 1695879) (lf 102266124582936) (lf 1695879) (lf 1695879)) (node (lf 7449468967) (lf 15704260660) (lf 7449468967) (lf 7449468967)) (node (lf 1630359) (lf 8560145011103226118156) (lf 1630359) (lf 1630359)) (lf 3547567)) (node (node (lf 100615985488019) (lf 112160655441948) (lf 100615985488019) (lf 100615985488019)) (node (lf 1414164371814563866) (lf 1035933475465379904) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1099004218327990436) (lf 999900284157935664) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 85771235328024)) (node (node (lf 6375858207) (lf 8053489704) (lf 6375858207) (lf 6375858207)) (node (lf 9445602264933595545760) (lf 1103486371706159116) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 679987) (lf 11543707659))) (node (node (node (lf 9740061023700435124228) (lf 119856096346202) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26940786663433) (lf 126455380901990) (lf 26940786663433) (lf 26940786663433)) (node (lf 990906280989769924) (lf 1103512766159634536) (lf 990906280989769924) (lf 990906280989769924)) (lf 3490077)) (node (node (lf 9731940489) (lf 100061195714584) (lf 9731940489) (lf 9731940489)) (node (lf 4362477609) (lf 981896881167351862) (lf 4362477609) (lf 4362477609)) (node (lf 122610245066907) (lf 999900282278887444) (lf 122610245066907) (lf 122610245066907)) (lf 3211601)) (node (node (lf 85232590957989897410068490) (lf 8043618171436002656284) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953559197) (lf 119853210615892) (lf 12953559197) (lf 12953559197)) (node (lf 131407143526567) (lf 1071984267011932264) (lf 131407143526567) (lf 131407143526567)) (lf 9329115160)) (node (node (lf 53330676293661) (lf 119852807913512) (lf 53330676293661) (lf 53330676293661)) (node (lf 1459212463387459588) (lf 1103496267982045206) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 25233924200) (lf 9328918580)))) (node (node (node (node (lf 1597573) (lf 128655074705419) (lf 1597573) (lf 1597573)) (node (lf 11208532131) (lf 11543412788) (lf 11208532131) (lf 11208532131)) (node (lf 14027382981) (lf 1103475378334548006) (lf 14027382981) (lf 14027382981)) (lf 3195139)) (node (node (lf 112711552868493) (lf 128658296324107) (lf 112711552868493) (lf 112711552868493)) (node (lf 102816082649251) (lf 112163071459380) (lf 102816082649251) (lf 102816082649251)) (node (lf 13893198023) (lf 936849886690279432) (lf 13893198023) (lf 13893198023)) (lf 3211569)) (node (node (lf 12013723795) (lf 15704162328) (lf 12013723795) (lf 12013723795)) (node (lf 1387137825643986964) (lf 981896881435787322) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1827035) (lf 828759099197227040) (lf 1827035) (lf 1827035)) (lf 3490145)) (node (node (lf 1279039888305586188) (lf 128653330120732) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105015911309487) (lf 1035947769116541018) (lf 105015911309487) (lf 105015911309487)) (lf 130857656139946) (lf 3489988619))) (node (node (node (lf 2483134469) (lf 105562445086784) (lf 2483134469) (lf 2483134469)) (node (lf 94569074278532) (lf 981886984891613242) (lf 94569074278532) (lf 94569074278532)) (node (lf 1908945) (lf 1103490772168654896) (lf 1908945) (lf 1908945)) (lf 3178765)) (node (node (lf 647215) (lf 85769960259608) (lf 647215) (lf 647215)) (node (lf 846773498580123788) (lf 6443139124) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1728659) (lf 7674512144379207122956) (lf 1728659) (lf 1728659)) (lf 3506491)) (node (node (lf 85771907383428) (lf 1035913683047612444) (lf 85771907383428) (lf 85771907383428)) (node (lf 828762948696850582) (lf 112163071918144) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15369789603) (lf 882806693175001126) (lf 15369789603) (lf 15369789603)) (lf 3449251)) (node (node (lf 8117414155484147122316) (lf 15302230056) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691389105) (lf 1103486371437723656) (lf 106115691389105) (lf 106115691389105)) (lf 7449944145) (lf 102266125246522))) (node (node (node (lf 73735) (lf 15705145483) (lf 73735) (lf 73735)) (node (lf 88859811120685952352403462) (lf 15704883284) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8043708269824413548682) (lf 1103496271069052996) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3293463)) (node (node (lf 7600842271574581133446) (lf 11543707672) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819243183) (lf 15301804084) (lf 12819243183) (lf 12819243183)) (node (lf 14966907031) (lf 828750302298767380) (lf 14966907031) (lf 14966907031)) (lf 3342661)) (node (node (lf 819742003734659206) (lf 1035913683047710748) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911276699) (lf 15302492244) (lf 105015911276699) (lf 105015911276699)) (node (lf 61029942616103) (lf 8781532981377116962864) (lf 61029942616103) (lf 61029942616103)) (lf 3489857547)) (node (node (lf 14966595743) (lf 1035927976698888232) (lf 14966595743) (lf 14966595743)) (node (lf 4765294659) (lf 1103464382010146836) (lf 4765294659) (lf 4765294659)) (lf 2007219) (lf 102263641554996))) (node (node (node (lf 1138699) (lf 119855828107354) (lf 1138699) (lf 1138699)) (node (lf 57727649128485) (lf 112162400288820) (lf 57727649128485) (lf 57727649128485)) (node (lf 990906280989720716) (lf 6493920521460625080328) (lf 990906280989720716) (lf 990906280989720716)) (lf 3277089)) (node (node (lf 10805715081) (lf 112162668757016) (lf 10805715081) (lf 10805715081)) (node (lf 105564995961004) (lf 100062001266742) (lf 105564995961004) (lf 105564995961004)) (node (lf 999920078253867162) (lf 828750302432985110) (lf 999920078253867162) (lf 999920078253867162)) (lf 3375445)) (node (node (lf 120407060603027) (lf 837755300651417628) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356244535) (lf 126450683084884) (lf 35738356244535) (lf 35738356244535)) (lf 1071984270166999206) (lf 85771235524636)) (node (node (lf 87046200935750735069642768) (lf 15704162344) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125907840311491) (lf 1103486373048336416) (lf 125907840311491) (lf 125907840311491)) (lf 2007261) (lf 126453166161972))))))
set_option maxRecDepth 524288 in
private def p29260 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a1639b868504713b5e1608ed581f60c0a769c08b03ca3b22768c2dd06011a660ed80de8ca3087c12240c18182194439487150a290a4e34c82929b1702346c54ecf8ca20302766c04d1b453b2e084849901bd3b260848ec78936037a74cc687012d37e60af801b1bf1196e17083028c9f017c060805f0c9e1cdc32d8e9902993b160428e2c8dcb030432787370dca3a82761c6e10c653b0602f80870c4a3a8a75fc6670dc53af61f2844e9c070b3c7014ebb82123ada75cc6e30ddf1d243774eb7811a0b6c06f4463811e118a325c05f0182192c3a3863300ee00141244eb5820a082a759c0c10c96193c3a387370c661b9403a80070819119604784649d6301ac16e80de9d53073c0418ea89d5f032c756c0dd06013aae192868e9d53044c753c3251c593a9601a80969d2f03b42458e969d47120c02f8e3a881f017c2074e9f9d3e0302750c05f08253a7e327863700ed195632a80c0829f017c0b2814e9d3b031c74dc0d906013a6619182669d2f0a0c311c05f0c453a56312841283fb05940fe4e938c960302124c24904b11cce3a587330bb13a4602f8273007201ca747c6370d413a360b280eb04ee0b243474e8b80be00ec03a4e0b8386031c06c838b075e0c0a347c05f1c721c5c3478257001e00147054e3980be18ec32f8e389d13017c0b281528d8f1ca43634e15818238541014e87818e03641814e859c6619a270bc0150182385c30f469d8e2e1a7236ec7370db93a0e11082be8dd71b2c3754e81877e0c0a343c687018139fe02982b71cfb088411f464d8c9a030270cc351018238640b94e7b9cd20eda73cc3bf0685389610f8e248127017c071809300ea39de31b8642851f0d441474dfd80d637f273ac085051d39ce1428e718d2a1d0235dc74b0d7507f602f80eb038e07f40a68e330cf9398e07d8e629cdf04141814e6d8dfa1b2c32446478d3a1c5c3234e6b85ba0c0a724c08901f60ae47244e698e7a1b42733ce6511e62b1409889609ccb39940978133133d399648f81391179398e15c83009c1f0b7413346958e5e1a52700c0c11c0201d26fac4b91be918b631687049bfb0b746fe470b9c1e1a6a366c74b0e151ae635c874d0d9a398617b83b28e7b1cfc39e46538ca60302380c74b0e01397e185831c8c630ecc31886b89cbb0c2c18d4e5b893a037a72cc06903ce0cc40af4e518616394234cc0c11c2e1a6234bc7470d2d395e10c856304bd1a2e39b868a8c6f1cdc31b4e5580c2053a729c16503f938b60308e2c9ca30c6c6f083549c9f1d3435c4e4d820e083a725c31b0be737ac2f946418e921902724c0530151391e3a486989c7b018c71e4e2b81820254343c64b0e8e18fa313c049009606fa312c6eb0182189c32a461d8d0e1a3c30e86250c661ba47154e458c9e0302311c0c10c96193c30e86230c661b94715ce2b00ed390e060840f0c9e390639b86e49c7f1a3c38b86e89c7b086412c4e3b87ca105271cc0730006053234fc09305f219043a4869e80fb012c03e4e37811e38d624b80de9c6338c40604e2f9c5e0302719c7370cb538c632d87370c9d38be3288dad029938b6060864f0c46196c0aa46a58c4a1a92715c007081d195e3a38656846f08dc5124e1380c2384a714c061007203ac0b28e2780e60304700ce010c653896174806b065e099a335c7290cd5381e70386869c4707340a64e2185d20cfa70fc7470d0d199e3a486668dc31d1c3704e1d8182193c31186e50819386e0608e198cce385e3a4864c9c2b380433d418981160622709c1131c2303043278e0f8c46196c0a74e0d822a057a32ec65d0e521a32705c14d00e6382632b8e078e8e18ca702c6250d1d092634780c10c4a194a120c241003a09220c6c08b0319380e10c8256831b04740c64e018e8e192a6ffc06b05d237f610f82668e5b01ac174821f04d118ae315872c9bf7007c017823e9bf303fc03e46b781160632317c62f0d6d37866f086b89bef08a411585e69beb131c6f9c7050bea18b631687429be307d42964def813a11fa6f6c16f033137566ea86b89bd71cec354c74b0d5118a639e86290da20eca6f4cda7006118c631886cc9bcf088402982429bcb0ed419486cd0d631d343584de383ee0ed2355c6ab076a18a43684de18e9a1a9a6efc6750e071cfc38147098e121d343384ddd8246179a6edc70f0e421afa6ecc74d0e11375e3848dd58e9a1ce26e9c36706d20c541544dd18cea373e39f86aa9b9b08bc17382a89b1f176c6c74dcb85ca0a9a6e4c2e30551371e283845908ed37162958dc38e7a1cfc38e4dc1844608841b54dbf86ce0dac046822105ca0aa215ac221056a0a9a6dec39506cd36ee26f84d9024d36e6033810100f9366e1f68d9a9b6f023c24f83ed08c936d61b8836a9b6718641ba86049b63032c06d820a9b5f1b9c6d6c7290cb936ae2b585e69b53034406b80309b4f088c11285e69b4b12a406f4da381fe1c4e033807c84231d1c389420d8422031c1064b1b949a0dc458d4da1820a367e1e683029b3b12bc37087470de9366e047849f08bd36660ef820a9b2f023c1f38467092e117a6cac5dd1b27142c1bc86049b2317746c7c3771b1b142c3024d8b85ce0aaa6c4c227054d361e2bd8d7a9b0b046c09281ba9b0704940c34d818bda17d26bfc5f50ba20c6a6bec30d06fe0d4a6bdc22705c609ba6bcc2530509) (q (ReplayFast.packedGroup 6 0x3eec41a83a30c2e0d942cb889e9f77020c04283590ba217d27dcc083010a0c1c1878fa09f6f1ff44448619109217f42fd8083010e12dc276870d0e221b3438186790e363e543c8885b0fa2029c4368fb5898e131409483f5038211fc0f784ab0a613ece44f84bb0ffa17ec27e845910b53ec60c08faf897613fa7d6c5e90c093eae73483b48ffb1ff44444fa3827206723fec083010e3e8c3fe86bf0e1e3eaa3fecfa30ffa1e44285885a8ffb3e8c04180870ffa21247ca86711bb23eae42d850710f63ea67c8886c9f3b0df41da47fd9f46020c0438f9d0c26143c3fe86711bb213ac43d850710b51ff60418081033a1ff409c886c9f47224c7d488351f461e4404180850bd21f446d987fd10920c2c7ca83591c9e19c27d4c8930bd218141b887d09f4f0a742cf4fa39f46224a7d2c70f09d53e8e2f4860506f21f427d0c35910693e7e28f86129f3b020c042837d06ae0e5441a4f9b853a0d927ccc30b06b13e5e11082a89f2b020c0408f9383ee066a7c8c4b909d93e3e03186e91c823814722800b04b13e3604480f901bd3e2e18c8f89803608fa7c3c5070a053e1602a80aa9f07015c1224f818c821b8a7bfc3e51efb10547bdcec300ed3de60ef81071d8d3dde030872f1b5e05527bac6570c7d3dce16583b1070d3dc62f482449edf00ec076828300ed3db62a0859c9ed70b2c1d886530d920e1a7b4c0e71ecf01047144f65807610547b1cec300e9012602480aa9ec304740dc451d8a3a12ec27e4f5f83c204740c24f5d89ee360a7adc1d3064a05327acc0e90082025a7abc1850312049427e4f558c6601da0d8c1b10c093d4e0ed83c5041d3d4601c80769dcf151c7734f4f835a01440a34f4d8dd6103270cc08505a23862149c08505a20d441494f4b9c0e09627a4c3d3079618127a3c4b909cd3d16335864501293d0e75486589e8308547488e0704ad38fe71f825a9e7f04241814f3d890e1bb279dc06903ce037a79cc2df1da93cde1e486049e5700d47954f3582023b02799ce591e63006c3894f2f8a761542796c2e106011a6603486989e573af403a4f29878a3c9e16f8e6e9e4b18643084f23877e0b7c18143938726037a790c2df03d63b226d2c1eb1b493c7e2a085a29e3b0f7c2064ee983ce01a47744f1b866a179a6d2c2ed1b493c6629d85a29c7f38fc2094eef806a038c7774f1786160d4a385c323075911ce089870a836b03f40da847301553c5637686550c661bac03b8f13800e10326e0cdc1047d3c460c781449e1f182c3024e859caa3a140ba4f0d869e0eb2785c7150a313c2603b8f079c0e380a782c63700ed3c0e1d682ed0c1d0d1619183449e03158477fc3df08293bf61e083449df707340898e549df3129c06f4ef78dea12ba123c02b048d3bd632b8e229de7046c2f34ef1869e0ebc1d64eef812a191c148470b8e160a42342c10704150fae10b868505210fa61f583e90bcd3bb60e886ec9dd701cc7048e229d9703fc760c04b0e251a7e073803f0d3d3af631a8ea98c820252752c68d1b5a055274cc1651c453a5e71981549d270974746ce3f0829395e08981549c7718dc362464f80d6193a34fc0810d3d38a60408e988493018c124474d810e3a5a3a5c48b1d811876032861c8e93071c714428f810a0a3a3a3c0ef095d1cfe0438ebc8e6f125428d473585aa3aa2398c0651cad1cbe2468e3a81270204049472b80da3b2a0a7c1c7029d1ca60e38e8c881f1214207472581023a92390c057047d01de02f807680e7017c039407980be01e203ac05f00e901ee02f807a82e7020c0b9425780c6095a04bc081012d0a46042829082eb020c0ba4177810605da208c0650821112e043844a881b0194206441580ca1052209c0650825096e031825a84bf018c12f425980c6096212ec06304b90556030815482a301840a8415380c2054a0a6c06102991136043844c812b020404a409981020262227c087089d01f6034807c8d6b1cfc35a46938e7e1a4a339c74b0ce5005639b80148ddb1d1c749461b8e8e186a36bc7470dd91b5636b86d48d831b5c36046af8dae1aba33cc6d70cf1198e36b86628e3f1c8438f470f8e421c3a382c7210e0919de39086768e331cbc39246218e9a1882365c6cb0e311bf636586fc8dbf1b2c36f47178e2e1caa38ac7290e2919fe394867e8c3f1d2430f46db8e921b6a341c7490d05176639a85d88c431cc42ec40158c42005230fc61f0029186e30d80149c07018c7014e23822601847114e0f80d6383a6e6c08d1b9937260468dc89b9702346e542b5811a0ad222fc08f08bd02b604480ac8aa717a42a94d8780d6361a133c06b04cd1186047846084df01ac137426b80d609aa134c06b04d109b6035826c855f023415742a7811a0a9a154c08d05510aae04682aa9b1302346c442ad811a0ab20afc06902bd02ae04480aa8153022405445518bd215422acc5e90ab115562f485548aaf17a42ab4d838116360a0c3c08b030d061604581848317022c0c54d7b80d635ea774c2ed1cb538360348e0c9dcf151401842ef8b6e0bba34dce65153506e603481db02bd06de0dc8603036d1a16342869a9dcb0b2c07883b105f137e603481db1bf11c2e030870a9dc7012407b87129dc30dc41b44edf8bfa184a76ece390d931c5c3644edb8bf6180c1ea46f38d961bca76cc04d1b71199631f87470cc9) (ReplayFast.packedGroup 6 0x430e39d86a90635415e82b85f6a183034c062820f215d3df600980051ef942b61b990aca17f00ec03a90bd87f21b6c31a50af80d2019c85750bb8c661b8420650b99f02025285bce910c66095437650b58d521b3c859c2f7076d3d961ef8f64a163205444382530f5142be67f90af190201a40338c8382c2320a857c06919fe019c6424cff99fe05940b38cda99ff337c0b18cfe9d4b3a9412f4c9984e232627dbc3791f6d42b62848181037542ae354831ca137426c44250a981aa03141815067872a0dbc1ec5065a0ca419a853c5090c09429681c8e5ea14701ac03483a3061e0d0a850c27704e634c284fc249213b004c20a509b80da01ac84cc5390b01425e035806907320d02814c6012051425631c86e7081a001c03a50938b32166c2be4f7383923dca30ec61d04b137960e681cf1bc9424615782a9061e19961b883668c8f03a40e8819509ca02543328646a11f14240e0508d842a422e16b82589e0b12bc78286f88de31b7437850898a821692843c57320114216236866b87ce117a323c111032a05d227bc4f70d6d19166fb826682e70d4432281730006003c32346458cda19ac34e8645051e001404a508386e63632840c4e502ed191e16386469caf073472b507f80c20754329507d897a0fc42f3507b859e097a83cc0590811051e0d38146a0ef074c0aa50758a0e114428e4e85839a044c0c881611d0941ce0fc90719f5617da837c1170d6d41b6251859507e211827dcc36f1f7141a6834906b117204cc4cd506b825e04e448d506991de25740988ac0a0cf1d543b381390eb94196832877b02661e2a832c131025e1fb2384c06b04d200a406f419b89d21c240cd506186de181281ec5eb0be13e862e785d120793c7e1cc902e912b07747ea48218a763c647d0859c903b116423e48198a7241823ffc53b052e167a3eec379014e0afa3ecc3fd080a00c23d6c08f011a3c7a3d0d0350fb21eec1ba808f011202343d685931e320afc16082f1046622a440e85f10e761d0435486951cba1f743ff8d790f411eb6047808d0f5a2064450808f011a3c6444a4819a06a033c014826706920344047808d20ca20842de8f1910312086067802904ce41946bb808f011a169c2d08820a0cb094c6a450638a72413e20d8580a06b023c0468f4b0b1e1eb63d68f190f653d2e047808d206a22723eccf4b011e006404680290fb209127a5d04f0f751f6678c88368f7f3d2c03b47bb8f7e1eec3ec50618b22154282fc08f01161424280505d8052099a2ecc5d90e0a131282dc089004e00640458143037d41668298e5e8f93142c23d47c586fa3c923ddc7bb0f920c342f687c48f9b337c66e819319691f16047808d0bea1cec3e287cd0e6614cc2d187d48f9b023c04584b709723e1c3e650578e761aa472f5055863a414e35787450be94146044808d057d413e1ba9032a09b0c2418e504b8d5e1d146c0481d8bda17ac40e50498e761aa472e50478b1e17c2822c133063a410e81c903ea08304cc81fc4b9098d40f6263903b863a40e63578706a06f022401380190116050c0db50359e3222a2819c08920630234160502f8c32184a816c303057915a62b485e6a0570dd40448019011a00a46d990299ee20b02813c4d50c25409615f80cf01860c0a7bfc48b1efd408e29c85e690bf0064014824490b3023c046885f1e322162810c37d0c25407e2f683290bea18be3178744a03b12ec281462d8c5a131a80dc0cf01860c0280cc60307b5405e25d851f0a094056171822704d1404e74590119c120532807c2dd2011403602a80aca01708b411785e6a013087c134500789160f9420a8eb9089d401603182150c35400e24783e50ac61052800c56308253ffe23084650a0e3eba7fec2831a913fee16a81d71c893fe60f1836103093fde0828ff583ba037a7f9c1051fe3077c06f4fef85b60ac47f6c221054d3fae0ee82df078a0eb27f4c4b909d13f9e7ea80df01160daa7b1cf6308193f96253860e9fc7041c07c8cbe9fc312147bdcf7b08253f7e1e083449fbb00d404a4fdb89ca113a7ecc0570285191e04a86471ce93f5e16f83ac9fab023417280de9fa7365c65e4fd182460d7c28f86b69f9f043c0898ca89f9b048c35b4fcb8c3e18d27e4c6cf076938460308e109f8f016c2a782449f8b016c0184fc385fa0dd404f82be842f0b1c10b82909f83124c2ae84149c63071c71881529f7f078c1b082e507590c161b08dca85ff0c1406482fe9f7b373c3684fbb87ae06bc3024fb9871e0c3c1b24fb78a16029c0e04fb395be3ea62c789d0828f045c0c24141828e006c0a04fa185ce0ad2664c0fd0969228e0c081be913f1af46e78e5e91270a746da48898a76167243dc50708b213f242dc509030213fa424c53f0061206e04180871f2212e43868703098d1ff6200847e8fa31cec2fa47918e361c74380873d098e173c2fa475390b6224c3fe86191092222440d86bf0cee3e543c885fb0ea601fc041808701021f4444f80a7114621ec22c8f1908fa332414d83ff080e05fc01848a390361afc3878083010e3ea2436c53f0a7a00c240dc81b10da147c43d486d8ffa206c30385f9010602147db87d11126227c29d85e70b3e0c1c14e8fa09037020c0438fb310f621b47c8870d0e7a206a41ac4570061206e7d9887b1f6e1ff445185fd0bf2360440d8fb90bce))) (q (q (ReplayFast.packedGroup 6 0x441a6e2cdc50be902b60dd81bf01f202b287fc38f22790a7e14f8a54a04717a4811429f853e3ec628f8fb0853f29e4200850b23e243fc90791bd01120a7c8f085570aa208fc011809d06e637040bc920d074a037c25884770892182c0d1816d23d6466c2c38619237e17dc39d86cd1f2229a28dfc34705fe2c0c90889cb154246fc55f52118aa2161c90851e186e6178c29f836523c2182c87152118aae08cc9088e4aa4270ffc2ab4d7f898a1c1c38286af0e8635fa908c30916092c0e2f685eb1605459e28580a322cd28262c785891411483e285801f0146101c8de520d9cfa08fc18a8364a4172e5c25c8b82a41348041b25171820e37ba14fd17101aa0a7c8f050ff805e007c29e90fea40f1864302520586ce0da40469200a407022c0468368a3c30dcc900803102fa4782900c315062e00c26e9c369011a374a8ffc39507ad47f60dd81bf01f2083a8ded1bd08f947ee16d82a89ba718641ca8dd306d247e617386109b9b0d946e685e6a3ef0f9c23051e78bd2479a8fac5cf09d945768ae84e8a3e7081c1ec51f18bd2420a8f7c16d09d947b618783a306cd47ae18783a306c947a625c91b0a3cf0c5429f85e6a04317ec81051e5a19a17da8f1c1f70a5947861b5836705ca0aa264fcd4504ee327a734c1f71cd1477e2f18364a2e345c415446298c5217c28eec30f06d9474617891d09bdf142c6f751db8266131a8b8c53f22e11f4618487330fa147660999194a3af00ac15451d58bb615f281dd03b09952a262f58a88909315642a984071091474e27d85e6a187430c6c051d183de0eda8e7c3090635451e2848373228d47362ee8604a397128c06f51c986de0c3c1c78366a38f04e48cacfa1232947161f6849f08c1375e6eb8f90a1870c2486151c39cbe0c741848aeea38337ac2fb51bf85ee347a8dec465092e11fa8ddc37f22d546e60b78f98a36f0b6c157519f81b2036c8cf51b582da3e628d9c02d003e050a8d8cfb50bed46be20090c4a35b12cc06f51ab82660c7273dce7b0be93ed6285873b0e861c0438f8fb4a353041c0de51a78c32183a8d2c5390b09468e25182e7233d46861f883e70aa1467e157802f08c946762c4903ca337100440c519983c204740c351978466155a8cac5f522bf1cec354870122bd464e119919187ea155a8c7d0c30bed355e1ca902e99f733ec2e18cf49a3f355468f85291aad4336866873aa30304e48c0518d80620c5c8c5c4bf0bcd462609c81331169461e0ad9185897e049a8c1c05b048946060fb904d1f7b3ef41db4e69876e39a42f8517f9b9e1c328bec01f048945ee0ec83d8a2f3008c06a82aea2ef0bf4161517581b2083a6e1cdc30bed37867cc8de11cb945ce2e483b6a2e308842ab516f8802155a8b6c05b08fd100e201847e843b08746c0516b9f5636028b4c407047a155a8b3c40708fd38c60308e30a2cb0b6c1815049a09217d267bccf519be14a467b516383ee06628b0c0c9018e0abc0158184a2bf131c8aec5d70639456e7af84e09e0b03bc7824173859605ca70cc1cf1c310a4e0e78292a22f128c88b509581de42527fdc0631ff53f860778fe09eef07547bb474b81de1d2a7a9c1051ea5456601f80968c3f018c30f508183a2420240ec507103940062499000a2af03a404a4ff785be3fda8aac0e91e55454e168828ea2a3122c39f473783ae1cda398c2d30e611cbe032872ea29f00d404951498a12452288cc05b2231113e241844ea20b079488250ed807a43b2862c50b218945361708da09da304047684fb18a123ec2799c1011e651c9607187249b7b0dbc6de513b8c3244ea27bc1e509ed443e2b6910e856b0b9415a4f5d83ca3d720dac051036937362cb8dcc9b130b8c6c4514b8ac618728a4c1810a01451e0c0914589fe17941b55143810602147cc514185ce037a89fc21f04cd44f6187833aa2770e64308513985ba09b289bc02b00360912759ceb3000200347b15135843e09aa899c6ed22630034206512f8a76154a896c1651d5544ae076861ca253179419f51279c1201d2892c3df0821448e25182e70b3216f230ecf7d0c3941ee10c907aa243147c7d7511f80ae051288ec5390af9446e08083029b7f0dac1588dbe89ef049427b404981ee012288cc2b10a9e090e1108242889f0f8422751178b323ffa6e4c2271b9144562a284570b39444e10f826ea2230a7415d510f8bb61784886cdf722170b74134510987be12147ac86432117390420646838ac6422a11cc6350d0608e2883c4b90989441627c8186a207177427042b586b60ad2880c6ef089543ee0e390faa1ff08fc2ab50fd86463efa87dc0f11c2143e61db85310e3e1b4a87bc3e5089543d60e390f3821e3952878c1d51ca943be73485f6a1db065c876461f810a086430f50ed81ca0252323c0450c8d43ae1918152a1d30c943944f0b9e161b9a79bd0a9079f0f3c79b50e7806a38a2872c21504ad438e03680690bc21382870c373030d437e2f284e0a1bb17c46f5831ca1b703b413b82c921b31bb47088633000601ca86bc219049138f61678e3c9e8309cc7a050d58be64132869c181061e0d9a10ec73b0d52413210dc21d04361882868c6e71c8236b472280091ca9433e29c8552993332646494eab85aa3aaa866c6a90641432e06980c5041d432632b814ca18f11642ce50c5814e11fa709c1cd1c25) (ReplayFast.packedGroup 6 0x35b2802c2c922553f2e1518295053d38d60ec808b020e38d20d8c1b303613e6e0d381869d3f017c74f479b811a022415e879a9eab07548794ec78206019c0f58ec69c03122c1e3c3e508190aae15582a7045e16721dec3c7077a18126b3c1d502a9359629d859e9117222c3674d63a3c214b26b0c37d23c1357e07680768f5309cc3d4476d8aae1db26aec63900e934862a08fa69a0f03d41db4d0586e60d9a447c59908c1222e35d8884910f04e4826488586160d52432c30d064d21561a490ae908701b403488318976147c270481580d601a43fac5e3067d188618586208f8b32442b18c9c8f5300e48028f548ed73f2c03b405d80ba1ea2316c62d0be11d46186837f064d159e036806b00d216042f1834280bb017444585668bab0dc47cd4567a1360176447805d110e17ac82387410e32162c2d3873b0d521dac8588567110a175429987f506361d4442a476ba14620c43fa876b1cbe04cc432405d911e017442188870bd6411c39c86b12276205485887c5064e0c344188c9b872a3c923e2c7c500b9325e7d3829d23bd210e035806d1085222e2c8888480bb01ac036805d10874694442405d911e01744454751846645ba02ec843110e17ac82387450daa1d043158695018a035418182f70b16358c3a888850a7601741428439232d017617b858b1ac601b4034806700ba094464d8c971a0a359421f90cb087216a46b08d211aba03bc0e381650076380264dcd6300d2019c2b185cd1a0e326c21c80ef076e357c0b283df217d358e036806b1ace358c2b18d3aa1230b9c8059090a49315ec9315095890a425287ac16121e947fe30c91fea48b029c92451a38a1249128acc599234544461b89110a1a3039c8ac4d798a1235e285bc063216d382e16c8e0a9c5f01847174de5838a37927ddc3771f753dae0e48f6a9ec70184868414f82ca42546d6814f0022000c7b14fbd9f7a397a95ac2fd05f6037a959c5bb0c214ac609c8e5ea55f041c72d52ad9bda37466e88e5ea557184417391f906d2048c0c34fab9f5617c2954c12f20a94a9e22884fc9bbf12e409884c71bbe37b2952c2e11fe54a8e1ce839b01bd47fe1b791fea5430b0c16082fb055d4a7e1588368a53b3ee41c782b107b145de04d9176a537167c6c48584a5330224047847ca52f056c19f473f89ca1cfa94ad265231505ce07381728a3b142428e52938bc60cf228ed2470a0614740f280dea52314fc11d8552a2eb03248ba528f83b21ada946c1c1037a045c7ec528b86261ada67fc1dd036d3216018817d2409320e67f8c8519063202944c08b011a0daa943c5fd038149e60479278a50b07ac1b35283869a0cea940d265243135e60bf8d78a4d314ec2a9926924ff016c2a851578082455a916c5e3044648b293ec1e1023a057a93dc1e30d6d3e260158f88a4f30f9c018527780121bb293ac2e5055d0fbe1f7845e8d571aac18d527385d209a2938c17b09fd49be01c8fe0a4db49942f35257806e01d2850d25719164284696526b899a369a934c53b0b4639f42a94a63a20e298a932c31124c9499e26885e6a4c312ec9235257a4c2495a932c3130061498e1758268a1b7018c86d524ba49647f2930c27d04e2324292fcca11ab209dc6a4525d8fb2496e25f83130bcd1f2605387c8a4b3179419d52579a72428464a525586320fa2759c0651d65494e02c81429de7046477952518196036c107524f8a161ff24e2c9c51a7209ec64a524b83be06ea924c50b08f9491e28484fc961f12f41f94aed86160c2457649dd961e162c4ee5173a2e614ba8a2c219052535e626184fe9533057427049c584f20a0c648470d953227141298a7a8d270de429d829d0b3e1a4c0c08509228a18341b446938bd214ec14e859f0b46128c923845f07de0f9c2a892510aae00b4012924b011e11241bc85af2492179c04d82bf05e2041492985fb0b0e08cc5b586931fb206da349c307249e1c346e786931af1494e7ec81c0a48f491c29d829d0b46023c2cf8379014e142c8b487dd08ae0b04170823b06060314082803102fa06f2925d24b24a30a741bc91eaa49714ec14e85a30b3e128c22f83e70aae15442c3823307de00941bc85e92496026c15f82f10b5e17dc39d87410d521a542f383071af30c6c53f89c91af22ada927c16d06be49368f084eaa49714ec14e859f0b46128c0478379249316dc06f83a72491491e2f4924d07260a7429d85a30b3e128c9238379011e117c012924a872717a42858db287230e441c9524d8a1236ca925c5b7072a037c924c17906d1491e1bc809b05fa0afa922c1810a05490e1a68340a4830dcc1d3817906cd47e61d291f906c948fe2eb84e89cdb39b4257523d8bc615f291dc6d70c7d48e6292860e8fa317b43e85225a44a1a9a91bd1f301bd46ae18491aa848f015c123523584a6159a8d6c4a90c2512c625891ac9df301b477c429f853e29ca7cec50f1f3a184a919c1bb037a48c60288142a45f0c24822522d8aa2016c11f522b85ce3c92914c4bd082e0fca231c4a108c5489e25e85e6a44b3764274522385ee26f2910c055037d487e1fa9106a43b1f642a8521b865e0d926e9c3951ba5486625d85e6a42f14e490652158afa48461758266a3f708848fd461b8c361b641fc45558a721552906c41b0af947c627491e18a1e184a8dfc5390b22413a6f9c5ed1be6)) (q (ReplayFast.packedGroup 6 0x3d860ea81d10396329c6548f6119554f1e37093851b0e35ec65d855b08254f162138cbea78715e42f353c1996a389465653bf888a330a9dec0670202037a9ddc34f031e06129dcc1c905961bb29dbc08505a2391275dc2c9059e32cc75d8cb0a76b09cc65a8333195d3f161f48fc4a76732d41998ca69f8310547e0855b0ac2331465792632763007438953af8b96330a9d6ccc12757170c74653a98b8632ca9d3c0ff1fc631e413e93a580724e429d1c28100723dfa9d0c37505814e7e1df8cb4a73b2f3c1158229099d3b1e2488ec719814e6e2e18cbea73339bc9cbc3cd19694e561ef8485081a011c9ca538f850209fc63c938f19654e56375863d272231e49c793938b9632ca9c8c0ef00ed4e3e65a938f05c203fc6cf538f8b7e33129c6c43b19714e2e1998cb4a713124c2095387a5864e161978cb4a1af021486b538386464e066588fbf19514dfe2e08cc2a6cf09e413b8cc318f2170c2218cbe81eb03d416b8277229547de65c846723ed3b1e2458485197a32fc0478ec68f7f157c3df9366a6fb329c9bdc4df19811efe000800b0f7d4de66fc8cb4a6ef390420953538c1a3f8c799c5c319893a363068cc49bf349f465481c5039e32ac77e8cb699b3336466182751db232b266cc43d197210c42218cbb19b2158c1ef8e8d087a32e404282d700c6158c398849307be0c8c6fc8cab196a3ccc65b8443082a4d4c65f53758ac60f7c2498414a6e7227c442537186f2026c0e047cd998e1f32267c4cf0bcd394e26c8df6991b03ac729494786e2323246cd265067922b645688d9128e04cc4a148d9825e04c450f48ad91b222b409c88d4a4e3142493844778a1611da9b7c3df1f812f165e0932d178919462f48650a6db016c2044bd5869a2f529b5c05102894cb602a85e926594da602c8144a65b0f9c996536785ae09ec3255365869a2f923d4c3e50f514d8e9b1855f0ac231a29b1cc330aba30a29b0d015201e0b029afc4950e914d761a68bbca4bf0d1c62a4db59c223d8c695c0110819323e6458d351a9209cc6504c8b991e09ec13a8c8a991f34b41408c90991b36d40f18364917722ec4ce813312bd27164e2925e9913048c0c24c87991a323c6958c87191a323c6958c88991f323413f828104ea323a643c279190d4d6e0fb8dec9ba70dbc6e944c7897204c42634dd59b0237546be482986a220a2944c36f2511376e6ed84eca113023c04690889a5709ec14182811a554d662009298a6af0234045830f1b694d5689f90cea3bb023404583a323b94d4e37592eaa6a302340458ebe9dc302340458ee09d7f0dbc1b4472f8e5e3afc84053078a824c1a282c4bb0a094d3e017802d063145e616082c322f23ada9a6c02d09823e1c96384fca46f0de491b534b8a7600b414e83171f4e3c646da84a30306117a9a4c08d011e3c629a3c29d06e2444416080fb01554d161b185e691ef147c30748e191c223dc09c88b0a68703bc7b25029a5864c623ddc5df0c0200a4046801901124a2481487baa68303bc0768c4282a3043c0a8425b842a09cc12d45f38bda17cc8e7533f9d86104a99ec5e90b254cee0c091c8a46f4ad491b53399d86380299bc29d1f714cd616b82c9188d4cce10a933185920962997cec300f11b6637086d8a65b11b4204532b81d24ca685c8e00a64f074c8795325820a0b0a991c0ef1d154c8611091969f5717b47d5531f934204cc4b1531d88364c6e2f492e4a633106c2c253178a82167a98acf1f254a44ea91ac5ef24694c4e0ef8d56a6230d8c7ae8dcca61f15042d7859ea2b7456c282530d872a0f52985d00b05514c2614c8db4a60f16bc2be53058b5e44ea981c0ff04154a5694a8030a54b12a4952514988b24522980c5270c254a1625484a11ed934ce0f292849a5f16bc2bf4c9989760fba432c25310c932366978c99191934be697827704e634ca697cd2f04fa34ea100c52904014bfe02f80ed058e3b3a34fc3b105961a7a97ec4d10c893e0e10f8f82a5f74b4413e8e8ea5e3180c15f46f187c2112c37883f8a3a7474c1b551058bda411a688c29d06d20d942f18123220a168a663d2f11a22331a97cc68925ef190486852f5822e046c27f52f3811a0b9c9574d17838a072c0e48d16a5e3065c663425d85aa0972749c56105aa3a4a8a5c49322954bbe1e6865aa17b00ec1f090bd25db038c03b52eb839203cc32a51ada35a16f2974c2e7055d4b9e2f782530ea118c66be837f0c6134c66988d351ab209c46a44d319a6209fc13a8d389a6334c413c8d2c999718649518612998f332c0c88cc69a23065468852e594164b945074a0b8b1e162450552e58b162ea282ed05d01bd4b4601c92d0a5c70a0c03d52e1807201d2351c67f0d454b7e6fb8268a5bb044c0ba52db86ee06f296cd00b054d3d5e0f183611ead4b5e2718186a5ab402c6e54e8f9d1e0be270ac2cb1c294b4e2b685e6a5a309f403952cf85aa1bb2966c3e509161052965c03500e947de24b91f6a5930c341aa52c783ca061266cc4890926336292ac02f005a495236fc6df0c914b16026855104894b0e11382e304cd4b068fe81db03754afe0258142a57b3e3c20a800d0026092295dd10f201e155a195c06100c60caa95cc4591f0d4ade175826ca2270bac88951a588ba13f28cbc05b24f133262358cc8a257147c93050b19bb613a284dc5630abe) (ReplayFast.packedGroup 6 0x4fb4658832304fa4ed4662808505a632cc6538cb527e20cbc79f8e31197e32ac9e680ef03b23f3c71741579b3e330c63c805f038603642ad85710ae6331465d849327ae329c0f381e103b632dc6548cab05b2020c0758f650c9a32e4723815704ce4b0c10993f3a2a632c20abc0d3019a2f3c13193b5066e055c7e28caca7af367c6618571198a15cc65d849327ae31e406380d904ce087c656827d19660c0c9f8cc79196a09f465983cd077e38c465553d79976156c0e1832327ad367e63c80c701b20a041418cad196a32cc89f8333065e329c0588d9f19554fbe06c82690ae2330c9248cbb04ce0c8c2ad81c3018e4fbc9f88cc109224e2c65393d7a7ae104a9f8c1e903d6077c65380b119554fbe389843b009a155446653ed995a0a0413e8fd399863f4c65953e78cc21bac20953e58e2a1b9a6fbd3e51bee32aa9f2c0d9179e05946538cb527ca32bc97ec33325f94f968098165194e135c65d80eb0386017c0f38cb705b20784654808325f7391472090009bef076c6fb8ca6a027124c24a8cbb1f8f134c6604e5389ae32ea705ce0b196537de0b28cab196a37dc66180d91b4232cc2e1843f197d37de06380d90b82367c65944cf8b4e0c8c06c8267258609b410f8cb1195a02141698e531bee133c63c4e5386464b0c65882d3010a0364133821f195a08ac13685a70386394c9ce8cbb092636d40798cbf088615f2729cc7901621d2466184930ae632ea718c0b1198631e40758cb70386036402f8e31064644fc961826d195a32c42b985711976331424993b70c6e4b82718c0b1198631e40758cb701b22f3c1478cad04fa32cc7e98cc505b23f1c65d857304d240546588e53010a330424a8e309fa7031c06c85711e5a0c0c80a93a09f8f070c16c84931ec638c4042800d196210542ad9014851f02c46618c7901d6036410f9087201232ec2ad8571198a124c7b28fc7197102c663c80eb196e070c06c80d3019a2f3c0588cc525f60a3c1408cad196a087c89f900f27ce0cb4191855b0aee32ec2f393e5198207946548fcf1d32404c3308dad19721bac31c8fc500ea130c003840f082a32fc2458fd2851f4bec0588cc518f203ac65b81c301b2017c9f683231bfa32b401c92b704ce4b0c039857b042632c4319863719760b449db8697092233040f2828f19514fb663c80eb03864fb465680391d1201ca9f6c0b1198a31e40758cb727ce32ec9f2807b198218cc0f2865727d73a6465452fb98f232dc0e180d919660b2c93b83231db949de63c8cb707620b2c0758e39a27e4bec65640b181624e320f6d2d1195902c663c80eb03da32a40f28cc1092a02c465b81c301b2034c066805f179e38e41408cad196a087c89f93e5201e0c8c1968cbb0af2179c0928fc519723a2c80992770c6538e666084951c720c8c6fe8cad0e924fa69618085196138e665b80eb038638e43648e0a9dbb03ac1d882831dba0e2a9f3c0d90af640229f2c0eb0386031c06c84911d660b2c1688cb319622256158830083db02c40e18c79010607b465d855d0926188c3278281043e32b20f6c1ef029205b40f68bcf1ca6044c05880d918f2193c2448cbf27ca070c06c8c79227e0c8c809841f1971193e08980830386036432740b181b6031c06c80d318f202c416982d9059a32c465b8cb3044e22540f381e31956329c654816527c24f96656803905023bac9f1c32304cd4f866fe83a11fdd4d7e0778e9e9bef07740f58cab26be3302267c2290a862f3c6fb84cf197537de7528cab044e32c466282d3010a150c5e7840b092615f42218df7197e13340798cc103963a52746c2d3198a0b1c65982171d194e8e9d1855b256d4e8e05893e1196637f49d18caca7c30b1c9ed5387a06a4f7c65b93e1270e32c29efc2cb05b24f7a9f0c2c705a64f7e6598cc50212127475853dd8ab63a829edd2c319614f662508cc09f8304047e08712a7af1b9c6d681529f8300cc02784411972330c65f8101085e32ec24283df1f821b8c36d83f8a7ab0b74807826d276a32b2225c48307c2112a9c7c00902993a96752844519863b34656938f27a7110465f53958b7e32fa9c6c5c1196509d6657844519864e34662937f19663b6465682751d494dfe222937ea71b32bc9c6939519654f462e58cbea72b111466182791d4b111466184411d9a32fc2178cad1d4a32ea9c6c2e101fe4e5c1814ea5a72a4e3212fc1d300c20c947528e451c5a1a2c007825e9d4b00240058ea49d2b156c20d8cbb00ca3a5232ec2c505ba0b7c6578cb704320c9412f865d1cad4dee6538339196d085e2b88cc30196031c06480c3042e31e408193bd272632fa10bc5711986038401c828100ee18cc34b937b042e32ca9bdc109197e4dec2428489197615ec662537b821232fc01c855b26f63f8465d537b820a32ac070805f010a15ec66282d30e921bb465381cb26f54f3e0848cbf090a121c9bd8cba9c0f381c03b4e8d820231e40828cab021232fc07080c91d1a32bc9e793cd04d13a267048e88a79f03840808c79021232fc0828cab1d1a32bc06493d119764f3c13453d1820a32ac0808c79021232fc070814ea79f03840808c79021232fc0828cab1d1a4e7465753cd979e12142438cbb1ca63302746c08502ca071c16782730e923aac2438489196e3a3466053cb82ca4f260af8ca69de30b1c97d8ef11ce9)))) (q (q (q (ReplayFast.packedGroup 6 0x388a75dc2d7198a02c424e8ebaa5fb165c2f352ef8e2a146a950c4a30b2a3ffa924c1d71bf20cc465b514d8b264b946614edd8912124c2478cbf197632f4047872a87170b8406f830309523c7a0f6ccab038e0c8c07080c319660bac058806f02ca042c65a832f196e4f7c1d88edd0716330c36285710c6e40240f64fc185a232c2207c1d30c6e018426793b7196218cc370800900221bb416a82cb195e32cc7e08c79202a156c2bd840f19753f0680a85711f813a260e98165224e3a24896c4cf00e9449e0e98061099e000400380030072053465686611c66403c375855b081e32ec2bd8cc51fa7122416c8e449ec732dc0e48cab020a3d8a7e7c0631962021431986ed196a3d8e65b81c9195602c41e6820e9e4f09dc6af4e93a73232aa72dc2e11cb501e63488e1f0dd618cc20a800700f11b9637281d7039632dc655939f1e4d1b96267849300ca0b4c0428ecf0dda19546d686330dd63a4c3728563195e403c89c8cad064600e403b93d5194e34ac6b346e5810a0b4c2498065099e1b92749c065099e195437593dc9c630b741808303090a12841498cbd1d461ba438b8e3119620b4c2d64e3185ba128465e8ea30dc6391c71886eb0c7a0dd426782b12586089c6569285254200e41c78077196e4ed416c8ca703a61d2a718d01504d232c410988c585a60a42149c55b052632bc16e830306020dd49b04293888a31e424284cf00ca02c42b18cc509520b843068cb70d8e3adc06f8cb1011608641498ca88d8f0b540348ca703a60c9465a914d215232ac1d7816507161b143638e33271e3b3a325cf63081909fe3068cb684eb381483d40b1918a32fc058848719823a4c128c4d3197502c605883c918f102c613a8cab118a32fc26780b1195e09440418001001232a40f081e3194e32dc0b291271eb509464628cbf099e09440588caf038638c4661827b04fe192a718ce931bef10b465d4275918a32fc2678251016232bc0e1827503b607640ee8c79194e32a47e78cb701060b54192864b1c5e09dc65a8df71966453466244cf81de03cc2674e239d4a32aa128ce93197609443dfc42f18f1094612887be8857391412ac6dd07f109460588caf05aa09541288cb71c4638c421547bf8ab63a4c65d80b1195e070c2168421198632e413d87bf0076331474f8085010e32c48918cbc9e1700ec65c4e93816232bc7498ca703ce32dc16a81c303c232a404188c5197e076c65580f303d2330403184851d9e1c54780c5290a313b46222843b19863c0465c4e939da2231465f8e9319563f4c65b81eb198214a424281c31e16104a768c8c5197e3a4c655848501e6053c63c80b11da232ba7e9c8c5197e3a4c655848501e6053c63c80b1195e0b5412f8ed18ac24efa749c8c5197e12140588caf04ea07640ee8c79195232dc0778734918b23142208c78918b231471fc43f198523160588caf118a3b440758cab03b6329c0ee8cb713720c9413d85611d26004c71f4ed1918a02c4657827b0386109c65d8561257a09fe16a8cb71c4609fc718ce0900f5388e0ee81e71956059465347bf84f60b5c3df4e0ba0160aba462c0b1195e09ec05988c51b3f330424889b9884e32ea462c0b1195e070c0f481eb03be329c65b912d1955193e07880ed099f32ac7528c7884ff070c0f381e304fe329a21bc0ed25a110ae0ee81e703c632ac9f58ca6816302c406c8bcf25fa32d2058c0b107931114215428fa70a32da115d39d02af15cc13440b182ae33146538c791bee02c41154157994e055c06c83c904d2099c9f78571064610ac63c8165195607640ef81dd19523f3c6608cb7051e359a215ccc31f8232cc22093d08793031c00e8713079202c465343c9843e089c658822902ae031c65581d903ba32a41b68cb7196a0d4497782bd13710a3e32c86611c8e1bac1478213044e4fca147c2692492156c65d8491082508ae65581dd196e077c66081d91952055c06c822b04ce4fbc1918cc51c46125416c865f0c9e1b240768e0a845732ac0ee8cb703b232a40ab8229044e32c41b68351118902c663c815701d605941158cc527de087c656803900e618cc31d86570d4a0a3c65b80b11dca3f4a147c1c31b3d09fe7e78e54845731e40b280eb02ae070c80984cf0456000400180391c5e32b416682d3051e32cc9f08cb0845705940ab84cf01d6070c115807300124042115cdf700be055c0e180eb099e3bac7138ca905b2078c65b4157818e036413f815704564ec4133422b84564eca13fc22b194e031c06c827f18f21c4c00e938b04cd09fe1158ca701b237dc6628cb527da0ccc89f422b81b208ac191843718f2055c6fb8165198a32ac9f681d903be087c8048fcf198249242ad8cbb1ace12449f3422b818e0364133801d043e08ac3898c791bee4fb4662422b81b209b40ab822b086215ec2158cc3272a3312115c0d904ce055c7528cab258632c4042821f195a09b42ad81c3197608ac2b88cc304fe32d465983c9197e03cc24284131b6a1b9c1688dad196e367e72a81e31f9d0f2606c82672586087c79f8ed107920b02115ccbb01b2099c0ab92c319620214115826d0386331424982d30afa3a946558443197e03cc6da44379b3e11141318cc31f8232cc13f8cad009a091429c92c5086e4f426cfc0c701b24ec413441578386036463c8157201209a480a826d195a) (ReplayFast.packedGroup 6 0x36ac6fc8cb3016633626fcc0151ace09ec6ddc42d1985359e6b380769b5709dc7938d67800a095a6aec071194e35740ea8fc69abb01c4653810d02a933660388ca700c200540868cd905be0b6c65b8cb103a6021474b8e45099e4f1266cc071194e00540868021004e02c406f93bd01c2041463c8cab02ca071c0a68e2f120f36b40008d5c8e7f3b74662857b04d11c5e16e868980564f8a336c015021a00ac71684df864609aa226c31323090d6e7b78cc2817319b434e909080e30054086802d179e047408f81211952020c1ad844d00e2331417082ed05ce0bac6598cb7196232bc327835100c602e465d84df19823f0465e9081091a386a05cc35b00e233141758caf05ce32c410c811d19520bb465b8351089a043405c81770cda125634e91528173006c1ad80c900e233141758caf05c232cc00a871318f2018c327844d023a32a404184e3017218d4326848b090a32f465f8f271b2e3c2a05cc35b00e23314176811d05ce32a465b8cb105d632bc10c8e4722a501c6226835b023a32a40418121023e00545e780b919660b6c16e8cb1195e125434480710ab638f466c8c79196a09ec66187171b5632ea38bccaf00c602c4249864d099e03ac379ccbf1956165e1e68e4c80e31254344835b017232cc16e8caf00c6047465482df196e0b6c65883510432047c1b6844d010600546b3864d0b2e32ec2b1868319b231e403889068b2f0d6c05c8cb3023a0b7c08f85a71b76185a24ac11d19520d6c05c8cb305be32dc16d8cb106a20b746578219002a4e7205cc121023e00ac5e78495195e02e465d93c302b609aa05cc495195e193c2cb8c790056047c09086f3196a0474654811f024200540158333017209aa379cbcf0506330c65a833325a609aa2cbc35b01923cc224ad3670c9e13546608495089a018c08e8ca9010600547228e410ca6381426b8cbb0ac64274341444d823a32a40e88dc886b7394c2cb8cc50de6009c01080b1089a037c070835b195e04746548083002a158c2498717195607147c7909e8e2f0384752914b18f1165e01380210162113406f80e10b2e32dc1ad8caf00c6047465480830242047c00a802d179e18342f38cc103a21cfc65e848d09ca4bbc76746f3804e11341ad8caf271e330c6fb8027004202c422680df01c2165c65b835b195e018c08e8ca9010600543798cc50ac64d9c2498cb31fee32ac0e286530e2e16b2379c02d023a047c090844d004e008405880df179e0d6c657938f198615a478280e10b2e32dc0318ca9010600542f3860d1982074476787150de632f439fc59522891bce0e884e50a3511362268597196e02c42678cbf0de631e407680eb196632ac1e28e4c8de7133c9e9444d8b2e32dc2268cb5066237e2226c4810196165c65b835b195e018c08e8ca9010600543298e450caa381472086f30e7e3314226849f1976158c87b80130d064d9c659939f060543de2408414889b0474654835b089a32ba6e4c4d51981113665e84810106005403186550de611342728cc1094a43dc65d444d8902113239fc481094e12a42518cbb19821cfc65e459786b632bc031811d1952020c00a81cf1b92388c2cb8481094e12a425186551976330465e86f30e7d165e6e4811d19520df41ad8caf0242047c013802b179e165c2ad856919864e3c97e801504320d4471e8689273b391c73a538f816209e413d8cb3277a31e22cbc02d1b92388c08e8ca9010600540e7835b195e018c08f81211e0a194c34e837d0056165c3378cb1212308648a9459780c62f3c2f3859721214bf665892fd0cdd451623284610a0e13fa848d14519613c165e78f051982123465e8fc1a542179a782cbcf09be32ec782848b19793c162de8ebb8b2a179a711c021004e02c407084cf01be127465f4dc9823a32a41ad8caf0042009c0588cc51b92038426780df197e126424d84971976330465e84e520064f9439b4dc9998a047465481cf06b632bc0318083002a359c7228e4109ae400465d4d67823e047424a8493198236ec65d466f855e1994154435ba7160d6a05ccbcf01723314249855b01064de43114669997e3f8c0848103195632cc63c816525c5085e0158268802b0054334828f0626085c5e782d905a233146588597231519a600a82c506b700ac1334217802a0b140158267002a085c66282d9051d085e00a82c5021a00ac10b84a70952128c65d8cc1197a0d6c13783230cd2329c6b38daf1c0119a60158015058a0d6c1378bcf023a048419c8cb721223f021adc5b9042f00541628021004e00ac05880df06b60abc65882d1196e09a410b93c086b7009c1628021002a00b400d802b179e480425f8269017315dc2f340b78cca37241b64015858a00b400d8021004e02c465782d705aa0b241678cc5196e32cc6588ebb197e00547fb93bd195631e405b920106c20d6c05c8dbf195a183401c8273198214a405f8f04817332bc1678cb1016e00b4013802100360b5c662802b179e165c8c640b7995e0b2465980b1004e0b1400a82d5196e008406f82cf19620b5c662802b179e0abc6e5859705fa496c1d64015995e0b5c66284a3197a129c65d83e5095233040108ebb197e0b3c65882c919660b5465b80bf017602e405b82c5021a00ac2da82a9055e0ac41a78361195a32a410a84e5210219a433780150d9600e428b8c790a52)) (q (ReplayFast.packedGroup 6 0x32da00acbcf005a0d6c65d80b91952048c09280150902124c248848b198a330465e84f91d76119200ac0b9195201c46538015021a008401380b1089a33040578155198a049c25480df042e32fc7f18ed3020632ac6598c7902ca43ea10bc21704be32aa10bc35b19760554662844d1982085c7528c7900e2329c00a8061015e19340938f1503a609fa10bc155198a085c657844d19820084013825f19563a949528c7904ee32ca12fc0af02aa3314093844d1982193410b8caf06b632ec0388ca700c200540e3814f1c8a31e47208ed082ab113466080af0c9a02e4654835b197601c4653801b004205546598ed3197e097c655814f1b7231e212fc0af089a33040aa8cb300e2329c10b8caf0c9a00541ad8cbb0ac60f1a0aac35b1976085c6578563089a3304057864d00e2329c00a8021004e4d9c95e81c719563a947bc8c7901ea32fa057c217195e0d6c65d8071194e005414780af05c633142b1825f196e0b7c1728cb319624d9c2e18e3d197e1a44375900326ea32f46cb8cb8815f037410b8caf089a33041ad8cbb00e2329c08680af099e193c65f8cb30e7e0b8416d8155198a32c432f856304e90b8e10b8caf00e2329c00a810d05da0b9c65b8cb103a60c94762428f842e32bc2268cc1017232a40388ca7002a043427c8cbd010e0a3c1718cc505da32dc0e98ea685c702e4654844d198213e465e84e3042e32bc1ad8cbb0ac6401a147c0dd089a33040388ca7021a02bc267864f197e32cc39f81550cb21bbc32e4217842e0a3c1718cb1010a005416e8cb30c9e01c465382e9196e074c74a465d817232a41ad8cbb09c613e48a88cbc851f085c16e8cb30c9e01c465382e9196e074c1718cb1010a19b210bc35b197601c4653810d0056085c2ad84130dce36b4133832320ee0a3a326c021004e02c407084cf01be126c65f4519a34e3efa226c07106b6143c05c8ca9024a13821e3c25f196e32d41df8e6e824f02e4654802d005602140438cb1024e32f20c1c59925d105de2b193672579049e2518599055e060c23240b9817211346628071194e020c1ad8cbb002a008401380b105c2388c09380df277a04140848c79195632fc0b284851c25049e2268cc500e2329c0e6808306b632ec03080150902128c32a8cbd0dd60f1a05cc44d198a01c465381cd01060d6c65d8061002a32cc327865d0caa1bac05c84a3078e32f205cccb30c9e01c465381cd002a020c030865d0caa1b2c3268e47024e32bc0bb8cb5064a32dc19180b9089a33143068cc10cd232c40938caf043201c4653844d198a073400a802d01622f3c304851b0a32138c2728cbd08be39d41a783ad07820ee465586050a5211a465f466980e2329c2268cc5196605dc0938caf064a32dc3068cc10c9e073400a808300c2197432a86cb005a146c27184e5197a1664232465d80e2329c0938caf02ee0c9465b844d198a0d6c65d849109bf18346604177996602e40938caf06b632ec0388ca70042009c0588177196e137c24084851d8e037c7f18c790e5232aa26fccb30c9e1a220bbc0b90c9e049c6578071194e1cd41ad8cbb00e2329c01080270162120424280df197e040c7f18c7921d232aa05cc64f089a33140938caf00e2329c0e6835b1976043401680dd05da0b9c65b8cb1064a0d4405c868902ee122c2718cbd0b6e1192226c127195e01c465381cd06b632ec00a85630926113426f8cb30c9e4dfc3348c79064a1efc65b44df889a0d6c65d8127195e158c0388ca705b61974658444d86b632ec0938caf0ac601c4653810d0042009c05884df19b20384267864f089a037c65f8cb3064a126c24b8cb7196a330465e83bf1e1a1cba66cc071194e049c657835b1976124c0e680150106018497d47179d4632f2334c35b0e2e32ea26fc35b1976124c0938caf0ac601c465381cd0106005408683231c5a11361ad8cbb00e2329c0868021004e02c407084cf01be32fc24d849719823ddc65e41278056049c226864f221632ca226c16d024e113401584df0d1111361ad8cbb00e200ac2498cc505d6113413741278056049c174856da70a099a093c0710056049c267864f197e32cc70782dd08823cfc189833d18f20f340758caa824f156c65b8127198615b42b8866906b632ec662871789261a260388ca70106073408680151c5919a61ad8cbb198a124c0388ca7039a020c0308015021a00b401583230e2e32cc32782672586193432a80dd1962199c375835102ee138c2cf8465197a0f9420a412782da0d6c65d8071194e008401380b10b0e049c1758e230d12120424280df197e3f8c3348109020632ac3198cb318f2195c74c8165064649da344c07106b605b42c3812705d6388c65381cd0106018400a8ecf1b5a1a2472b4127a47a15f42f08126920f126465f47bf85be0b946598cb10c9e09dc86b435b88360d6a39fc071194e008401380b10e7d0d6e1ad93c48e7f3c840848cb71d620c94657435b9f8e133c0388ca703aa121c3df8071194e0054086835b1caa241c708435b86b60c8c0388ca702ca32d4655873f195e0c947ef8cb68e7f00ac135435b80e2329c00a810d06b61204252849f0932330465e8cbf03aa021c2678e2c86b735746d68639085e31e46fc8caf0e7e32cc210842d06b632e239fc02b0162336416e873e9bf310bc63c8d5d1b5a18e432f8e05002a) (ReplayFast.packedGroup 6 0x9261e48c79049209cc3444249842e32fc2678cb302e201b409380b1196a107475b825b0902129424f84a7195a330465e8cc5042a021c84682d71c0a15ac124441d996a085c65f84cf196605c4036812701aa330c1e48c7900be02c46588085059e38f43458e0508d2107406f8481094a194c660856ba49241fc653441d811e10743d844699962021426783c918f2017c17082df198a32dc7b18fd2883b15ac2b785a50f65096e3368cb2842f32cc06a8cc3085205c606a8e3f04b632ec09380b1197e107465e81711962023475b8eb1195e165c0348ca7079231e410b874b05aa19a210bc1c703a6085a0b8ccbb024e0f2463c8cbf083a32f475186e91c0a188c0b88caf059e41ec234874b04bf0c8c9bc8ca682e3188c1468cbb024e0f2463c8cbf083a32f475186e30dde096c06a8cc3016201ac88782dd20ba097c75885a51f72331404582d322a232a43a58171106d188e20e8cbd197632fc3118e6b195d188e09383c918f23a8c3718e470432196c4628cc4883b32ec65f8485079231e4267825b024e017c20e859719620c0c65a82df196e3d8c9bb93b68b2f02c48548eb6883b096c058808f1d6232bc65d8485099e049c1e48c7900be107466282e101be008c0348ca708d232c42cc82af072a1b1c65b4469890a0f2463c84cf00be32d41df8cb71ec60c949db868b20f5107624283c918f2133c093805f002a02c416b859704e632b465a83cd077e32ac65b81c90cda32c47e793b71c821a2c20a8731000e0c8c9e5807484b732ec06e825b06063ab4240812701aa0f2463c841d195e4e5c65580eb1c7e32fc3118cc50952128c2348cc1197a39040438ffb0cd34e7c65b4623879231e416b859704e632b465a82b1077e32c47b186e50e9619a22cbc3c918f2133c8a54469879231e471f84a30e2e32fa20ecead0c060354093848101ba330c9b08571198a107465f858308d23a4a2c1d2c31bfa0b02234c3c918f203ac1e38f65086a32e220ec0d501ba330c1e48c791c6233043728cb125864e641c5c2e31955096e06e8bcf06060f3c65a42178f7e32da093c127195e085c32d825a85274f2c6554217824e32bc10b8f2d04b733142b18cbb01aa36ea10bc0d5198637dc06a8127195e38fc65f855b19860a4c6608217229908e699c8076842f32fc24284cf01aa330c1e48c79042e32b42a782b1197232c41ef8085273e32dc8458ffa842f09cc10a803904724e42093c55b05ba403c80a8127197e3cfc9d08300824f156c06a8cc3202a32c40588127198a0b74384825b19760f2463c86e505263302093c2dd0e12034489c806b071503561e48c79206a03542ad8895042e32bc234900f1aba32b401c825b197615746628077094618cc0938cbc84b70b741e48c790ada241a10bc0d5206a02c42af8561198a32ec1708ef881ab0f2463c821700d632bc13d80d50f5d07b612d80391c0d035665a821703da035474041ed879231e40358caf04f601b465d806903da329c2c38015016232dc2b382d503a61874755848527961bcc65a4217a06a0f2463c801501622f3c66c821704f60a046578cad196a3ac416e8dfd043e3894240832d03da3f1465c841d19763d941e38da1195510762528616842f336466290350b0e0f24058872b083a32bc2c18d671d6e037c658821705be021471e8cb70d16134c8098ffb198110763958cd9206a161c1e48c7901623ac4240841d197648f46cb8cbf092e126c9c38cbd1982165c6fe8cad03da367a2cbc3c918f2021c2cb81ed0c45365e1e48c79206a00545e784cf1b3e32b410f8fc51972197401d86eb0c7a4e42395d035079231e40588d97195e11a416e900f195a35746cf8cbb0e5615b465f4d9f879231e401c84811ef5365e66c8cc5079231e405882d71ace3adc65882171c7a387c3198d971976124c30e4d97879231e403b803b084232e26b3c2d7206a0f2463c80b101ba12046ae861d19761cac9ca4d5d8792085a66cd035079231e405880af05c232fc06f84cf0902129c25184a9197632f46608ea3010e1ba47208e050b7222547bf8039195a403c6578ffb1c7a32dc65885b51fde0ad41b0835d1b7d22561e48c7904f60a04657900f19591efe1e28caa8e7f14a46ce472f8df212ba394c04f0e251a266598cad0cdb0b6c44a4669a7b232f2226c44d030919762428efe851f32ec65782c900ca133c24085c3198a128c2548cbd1982021c1f28e1d002a02c40e581d51956329c7528c791c021ba43758e050c7a0a3c6b3464d998a128c65e84a919820f940438065099e12041138cb1058e38747b0859783aa075c9bd456d8ada129c662822b0b7e330a2b6c35b01621c22234c0b106b63ac2226c34f1ee50f1e0b293b286b744e40828cab021232fc171ccb506460ccc1978ca71d1232da147c32302bd09fe29d855684eb3fe4654425f85d615c4384421798f207b60758cab0c9e32cc2678cbf0162165c65a415585ba15b2093c6e11c0102e62148cc3206a02c4395938c816701c46cf40af8212396a038ccab18f201c40578cb300da32ec2458cbd196a03142408bcf1e6e11a425a4071816602c403882e11d9102ce0479035197a330c2458429197502be03580af195d01c66558c79196601c424080b101be02bc657860d03da32dc1d88c7900e2059405980bf1c7102be874827e80e30bac1768caf21d2))) (q (q (ReplayFast.packedGroup 6 0x9dc1338cae82e3035407083c918f20054058825f00e63f8c149415781ea001c6538cb7079231e413e8157195e0c943d14157a7d203d60038ca7196e074c06a80e1018a0f2463c8015064603d46578251010a021c0048cb1197a089c0ab8cb9232e32b41248cbf1fc604246558cb302ca05c2124c015010a32c41138087197a03540629197195a00240008323000e329c1248cb3051e18cc32b9076851f0f2463c827d03fb0354070807682e3053470492d082af094400480010646001c65381d301aa03841e48c7902ae32cc0828cab02ca404403a415784a2020c6548085196200241918007194e074c06a83c918f2005405881571fc632ac0b283b1029a07f432f818f0d9211320abc1710dc24ebc11380d5019240540ab833082e30f2463c86331ede330c0b8901484a30c8c0038ca703a6035407080c9079231e402f86ed1c8a18cc33d8e411c660a3c1248251196632e412f8f6f04fa330c656908720120cc665d855b0cb90a3e0038ca703a6035407083c918f2017c00a80b1197e3f8c0848cab19663a641d88f6b19524eec6464251800e329c0e983c918f2035407080c5018600545e78249196632d41968251195a00e413e8e9e84a3087c7e2424981aa0f2463c8105071503d61918007194e32dc0e980d501c20f2463c805f01ea3aac7a0827b04ee32b46618cb3045705dc3768e2f0c66000c03a417781aa001c65380e1079231e404280091962053488c8dad1972049e31c8e8a81eb0f2463c80d5000e329c0b28cab04960d0465b80e1002a02c439a834319520c3c0c282070699001e06a80e1079231e402f80150162001c0828cab01ea1b84115812727960f1c65a8caf0662135c65b8cbb03920b548994127824e05dc657422b81aa4f3c003421785620bfa093d38b02ee049c65741779ca603d437080d5000e04146558109197e03841e48c79090a40047008413198a32f42ad912319620b3c75981cb1b91049e07a86e101aa001c06483c918f22f3c1ad855b0c8a137465d93cf1d4103d637a80d5000e04146558109197e038426b84d5197633042428529095d001e7298cb3024e32bc16483c918f209dc00386330dc2387c07a822b04b2004c20840f5800e18cc3708cb3024e32bc16483c918f2035413b8e1f002a32fc0858485081a004c12b83230371001e00a80b102be32cc0938caf0646372416483c918f209dc06a849101ea072c6558fe3272236ac0038f4d0d2103d606a80e1079231e402f92bd045603d465f4127802a02c49c5815e81eb3c54000939081ab03d465b8127049232fc06a8177194e07549d640f5824e03d41288cba824f049c658808d049232fc07a8cbb00da0354058821701be0b9c799421781aa03d465d8249197e129c7994127842e03540938caf05920f2463c864f00be021472283c918f203540938caf04ee092465f863704be32e407a84211975097e01d939084bb071c655425183a6075c9be424981ea26e210bc0f51976085c66084872789085e07a825082ef394c07ac0f5017a05da0a5c323002a02c40a593c881eb03d465f83c918f203543278127195e0b2413b822b0c3905de0bb80690492122c10b8cbc849303d465f80d5024e32bc16483c918f209dc32792bd0457158471f421781ea32fc0588e3701ea32fc06a8127195e0b241e48c7904ee193c8a58cc51c7e0b9c2b08cb11c7a1a4470f86eb0c6610440038f2682ef03d465f80d5024e32bc16483c918f209dc3278ca7196a085c2ad8177198a38fc81a861d09223304038822b196e36941e090ca845709dc192825d0d1a387c6d6863320ee000c793417781aa049c65782c90c9e05da10bc0d5024e32bc164864f042e33140bbc49302ed085e07a8cbf01aa049c65782c9079231e413b8e3f0ac21d3465e9123196238f470f86331ede10cc65c40f5881603540938caf05920f2463c82770c9e02c407a828f090a331410b8cb1011a0b9c06f8069194e09243a7822a8493074c12f8cb6842f049c65783c918f2035413b80f5198a102c1478217196e0bb4124825f194e3cec0458ca903a2137a12fc1d509bd096e27781868493049c6578085090a0f2463c80d5059209dc327822b80be3c5210bc127195e08640428485079231e406a82c904ee193c02f8f15090a0f2463c80d5024e32bc1648277042e095c3488e1f0c663c9c0038f4c842f074c12f412781aa049c1758cc52736049c06a83c918f209241758cc50c9e0f2463c85c1198610a421a8cbb1972124c1ef803b217601da093c06b0162049c65f8e37197a08ac10b8cba84930a0c71f422b824e32fc03580b10932037c81a84291985085e0938cbf00d602c410b8cc10936037c81a8e3e842f049c65f806b1c7e03541e48c79016240d406f849d198a1574166874d083a32d2093c0d505e2049c9c98cc2824f035409381718ae23cca093c22b1976035417880b1275209a4326870881ab0f2463c8cb301aa330c0b88217197e049c65782dd0ae615b2093c217197e32cc0b8806d0162096c09384890906331465e82e1011e037a093c469049232c41678085079231e465a8217197e133c659812700be3914345856ba0f60c8c1a44469996a32cc7918f6284b709246588219059e0f2463c8cb5042e32fc2678cb302e2017c24084a5094e3304662825b083b49240ea8ca684b70214329869d1189) (ReplayFast.packedGroup 6 0xaf4161860306e2456423d427584ea2e52149d0e106c909d62f585af172509762938a9884a300b400f813c849304c4099895a8457089c4cb812f1579089e098813312b1085e047806b05d6472a0fec08f09423fc20bbc1d9260505c6187928a82af151491341558b122b820a6c3092551052e14e85a2821711642d140f58152032407e8dc7055103562f1833a817f121c0eb86ec81770bb47fa40b98282320a05ac1171f3502ce0cb869e81630ddc1ec40718bf64a1a00ac1e319fd002e0798f3c8013015493c400788da4032001c009064602cc6578007194e000c06a800b1bfa32b474693da8017002419180b3195e001c65383c918f201c46558165000602fc06a80e11966042c16682c7001633146588cbb1c7e35ec9d185870ab632f47b2909323ed00260598caf000e329c1e48c7900e232ac0b2800301aa038400a80b1001232cc08582c7059632c465b8e3f044e4b8c05a86331dea32a2004c0b3195e000c0038ca701aa02e465b800919623a34656821f02a9002605c8cb7016632bc0048007194e0f2463c80711956059406a80e1002a02c411380b519523bac0198039195a0ac411f40b981aa042465f80b3195e00240038ca7079231e40388cab02ca000c05f80bb01c20b648938cc500e618cc20790c8816b0d847fc83050d6e14249b840b3996a000c1648cb305aa32dc1df8347000e329c1e48c7900e232ac0b280d501c202cc6568e910c66195c00180bb21d502ce00182d5196e0b2465983bf059e085c658400980060f2463c8009195e0b2416a82cf04e632cc65b8cb1195a32d41df8216801301c46558003017e035406183c918f202c40048cb705964f7c6598cbf05c605c2004c003017e0022038c00301aa041465982cb196e0b1c65882cd198a0b2465780bf00e24f1c319407181aa04146598003059632dc1648caf274e4f02005c003059632dc1638cb1059a33141648caf270a361a001c0d50006002c65d80b300e23f8a059c003079202d406a810b001632ec0038ca7019202e40598cc4816b000c06a8109197e002c65d8071890e3f1a005c007194e03541e484850926124465f8fe3198a01c4660400381ea002c657800300134e140038ca701aa038406483c918f209b46ff8cad04fa0a046598cc3021204142b98cbf1956053c65d4003801632bc07a8007194e0f2463c800302ca32d4655832f1df9000e0038ca7000609740018007194e075466080f5001632bc004817719664d4c06a400381ea002c6578009000e329c06a80e1079231e402f8e27000600e47178cad06460a4a004c007194e035407080c9079231e400a80b1179e02140438083016a00040048cb1197a32a4039822706c23fe431983050d6e195c279814d26e20ef4385400b81ea001c65380d501c203241e48c79002a02c40ab8251195a08540fe86330c721a5c70f867f04ae0c8c65a800b045632cc7788cb102960ebc1e08cab038e32343a4818f010609d20a5c3c918f202c41288cad042a035407080c901ea055c0fe86331c3e095c191800b0d2e08ac6598ef1196209640038ca704923efc85b81cd1951002e0038ca704a232b410a815703fa18cc70f8257196a03d406a80e1079231e402f8165029632ac37683c1001507f61288cad079231e401c815703f909460ab8007194e035406283c918f20054128816519563f8c15a863304be32e419886911c0a1bac1a28085010e32c49908cbc868b0f2463c80d5000e329c0b28cab1fc6038483f8cc109a632ec78993908663055c06a8007194e0f2463c825102ca32ac7f182b50c660cc407a8cb507820d1412b4331879231e40029390856b03d41e48c79000e329c1288cb502ca32ac1e0815701aa038402f8015179e387c00586ed029607340ea8e03195233046588ff9056a0694787400b810a020c0058cb1195243f412b425182ae0354070822b196609441d78e8f02ae0cc2128c22b1966055c07a824904a203540038ca7038e32ac7f181d519824eac07a433181aa03841e4807b18f109461158cb3000e329c1e490db18f109260038ca701aa03841e48c79010a020c05a8cb1195243f4347422b82ae03d40038ca701aa03841e48c79020a32ac0e3868f196a0c8c1df8177010a020c9c04177800e329c06a81051956071c07083c918f2017c86c415781ea001c65380d501c2032c06480c3079231e402f8277271e09cc6598cc3195a32d408283bf195605940e381770dda18cc0ab80031c2105de0038ca701aa041465581c7079231e40b2808501064e0c0bb415781aa03841e4807518f103d60038ca701aa03841e48c7900be32dc0e9815719660414655816501ea32bc1928eab04f63d04661822b195903d60ab8cb301ea32dc0b8c3c918f237f4656803901aa001c6538105195605940848cbf03a6038402f92c319624edc31b912c82af03d41e48c7902ae09f413b8249195a087c657415781aa03841e48c7900be001c6538cb703a6055c722868b1c6605c4657832504a2003c83b417181ea0f2463c8171007232b4149c21f01aa0a3e064826682e303d40038ca7196e074c1e48c7900be035407081570dda18cc064913f051e32b20abc0f5196e001c65380d50192031400a8085010e00040058cb1197a055c6568221232e32e412481710c66387c128913f195d094619282568493035406483c918f2)) (q (ReplayFast.packedGroup 6 0x1a6c547853b0c9d0cae1b88379026e24642ba8601065604e44bb87830f0e12e449b858f140617dc39d870112fa25cc262853b07ea193e92d855722d208ec41a882086570dc41bc837505220dc41bc8975165207dc4f1858f21de42ca09bc37506e20de409b8291064617f43278979116636040fc874322d61c7c1be852d26020caa327c37506e20de409b8291064617f4656864f152932b61ba837106f204dc14883230bfa04bc481864f83ee193a54fc50f0b9214ba327cd8122d61d0c1be871f2602478c195c50f09310a464b88a8d025e23f209bc5ed0aea0dd41868291195a17d439d87390e021ac4657832b025604e409b8aa30fca2a9c54f84b9220e466c32783e30a6e2aa2657c37906ea260c4aa89871316441c861853b232532b61ba82910bda17d439d830d15421aa418d8233168e2cf45a28659880209fa148c30d0bda0dfc6c0916b203e1cec39c90f50d761ac432c8d7d064e391c1678219052132ae1bf830d1b0245ac80f873b0e8a05840e5810f21ea1aec36a8e331afa4b241d9867d010a0b1c0c88e8501e243ec28881fe979f2a745e7897e995305bc5bd813915a1329e0b78ac582722b12646d291243932160b792251cbd31e60b784b921624b2246cc0cf24ca23625e7c1391659246653d896502722ba2351c0f105f21a8c10148d99c422362115c22b123204e4475448f891e38b2555cbcf1556238a5e7c12f02622a425cac4831c512e4e0cc86750ce2373c6ec915c965f05bc0978dd103312b96852903e95c316bc0aa4add95ba4c7c098812f158d2b7649088bf027223d256bc0e5012d2b3e7ba809695370dfc9644a8b8bc61a3a2bac37906e215d454d459595a625740fb8aa68aeb12ec30186010bfa147c47b91210c262a2c1d484fd09463d7c2ca857509c12a6e1b883750c0617f428f8a9b22412b166e8872a916b04e445a4ab983f207cc4bc4aab955625d409988b2955704e409789008aeb15d42de4a9b8c26078c24c42d185aa0b4469b426f9af609bc1758d64863f40e418f4a8b8976147c89086130bce078c6444a299ebe3eba4d7c9af02aa2eac8e38b8694072a5c595897b238e2cda4eac5251fc90d4e189835287e30fc4950445588aa4d324dcc3711a21268e1bb91f292c3071c6464923810a4bfa48ec0ed25c5241e0ef820e91e70ddc8bb4173839e05ca462c2771ff922ee2428f1c912b0adc6f3483783b63932401c5411a5d200607192ca8f7f00d497647b1892e33220c6c1e103191d361d292aa8e930dcc642451d89761472398c375253918ae1cd922a894f16742d184a7228117361b792048b53015c6f4451b80d20234110811500ae00c41728dcb1f2e0d740ab428180720a049c8425b83ca045c0d4825a8a2f0b9c2cc8f9685d3145c108867a84db0ba413644e79b8637c20f8c52b09ce12ac224847682ab05543a68ae082ab05545558ad70e9207bc2d481f10b9a07ec28d45cd95ae05545558ae50e621d2455c81f712c240f43a0862b05ea16ac2e68add095646bc51445a995ae05545558ae5158a1cc43a48ab903ee258481e87430e3e1d0438c85eb095a16a42958a2909220de405385650ba63ed228dc80110063b3c38a851a8e932b5c0aa8aab15ca1cc481e87430e3e14c42f585c91cf5146e572873115ae05545558ac5207a1d0c38f88f30e922ae4514851b025204c47db89608a3717ac6fa851a8e6b07dc87c45378a6e186a0aacab915ca05545728ab90f62258439a8acf14522b5c1bb80a723d22b1239ac61915ca1ec44b08ab90a163ec425d851f09fe2a6c3098f1f02da0df454587350e761aec96447b3840e0f6a279c61909e517be2f788648f632ae43d8873b0e6a2b923d8cac50e022b742f48a291b66141c56784c711e51ebe11092e88e9f0bac89f474d95ba466c55c4735a33a1cd4570474983f214b2118c263046118b6098862c8e631cc4572415582aa1cd68cd8adc8e63163c4ea472b8272066238bc50708aa0ffc23e470b8676057a379c5230b6a469a372c51d08b6037c364c52124e11b1e2d78f6c8d3f047c18c469d820a083a34bc30b063d1a3e19e833f05d24b7a346cd191a02059464844f389e6184a344c39509e6355a334c51f1aad197e792859f05c70df4171465b8c320dbc986464f861a1cca326c51f0c8b12ec43d46258216178495c43c780ca0f1a0a7c485029d188e0e381fe8c3b04bc099898081eb14ec085827f103a088402982b701e916962b892b68b2f16e4307456d88021562279c61907ae0f54952861089bf1aec366923f06a9137645d84dd026204e447844dd923a04bc56144cf88fe141c232847889333c0c3094469891a3f6a226c1bd00a206ea20ec05700a606fa208c5511e5e14f48de440f822e061a055c0510155102e2d182c10793128c84242ad805e0a9c15682e722290f1e9b784930c490e2e14e837105810d6e1858e4a86a747247dc838f023a40541a143458b1e411c17b8e72850f163c8238e71050d0cc62fd847e84eb2b2413a85ed160e44ec2f58b930662185c1a68345067a136c8118b90868b09d42f68b0722762d2c491833114060bdc2c786170a4e18442fe85fb0ba20c3c0b88b2f068a268c925812923820c721a2c1f3025e3ef2198ca0304ea17b4583913b16960e8c597837d0bd62e4c2e882f707662e5436793170d760b8e1468352856b) (ReplayFast.packedGroup 6 0xde4072837106ea180c0ce8a9d12c62b440b78aad15b207dc124871b0a5e12ac55d8ac70972066c04887fd15bd092654e896315a205bc3668fe9158d06761ba850f0bfa03942ba8ad115b2184c1be837912c62ab40fb8fc906e22a741bc896302de1aec366835506ae175c14684ed0892055478c8ade826f17f409b819d0a1e2b84307419d81ca0dc409b8a9d033a15d4568816f06ea2ab456c81f70492137c7e4441183ca0622124c5fd06fa2b84308419f8d7a1c0c81f413786ea039409b8b1b033a15d45a7816f0bfa067c1be88850d7e2d642d7860f1eda143c2248fa4833f18442d78b58826f067c0728575033a0dc409b8b3516662cb40fb82490d9e0edc17b89e484931c0481f41378bfa397c35386ad1bb2393c33b824902de04dc5cb4249910a458c1be8b97241647c20cfc0e506f215d40ce83710bfa04e4097892d03ee2f3c654878706fa18442d78b8e833b15d41bc819d01ca269a0cec37901ca06743cc87950c9e26c20cec37901ca258c1bc80e512de22fc91789a082d717b486e41379cbe1aa436786ad0e3e17f44bc40e5849204dc0b5819d1cbe1ab433b80e50aea0de4208935b033d104609b824906f246540b584111cbe1abc3a2878d0f1625a44cd864f133a25f449c4411a096397a0cfc5fd232a397c35486cf0d5a1c7c4cb81f71bc618747de419d849204dc1ba819d232a2d120cec57506ea0de4124816b026e17f48ca8e5f0d4e393c6ec830b168226040b784dc81cb09240b5830b026e15d41bc8375033e10445a58985108205bc5a184b90cea2bcc72f8ca70d4e1ab46ec8e4f0cee1c147c884e906aa0674264848d03ae0e140728f668ceb0dd40b5884500ba092409b864f16a217ac185837521ba16344f44411849205ac18581370aea104433a816f04ea415233ac249026e0de48ca89988823092409b816b1cbe1a9c7278dd906160de42fe835506fa19d420886131332143c7f44675849204dc0b58e5f0d4e393c1858a9b033e01742ba887704ea2c1c86e864f14111046124813702d6397c3568677033e06740488249026e05ac72f86a71c9e0c2c1aa837d1bb215d42fe841116ba12e48f844118c061004208847d0b0e11248fa90dc833f09240b5830b026e15d41bc85fd13522e440b78e5f0d4e3764727835506fa184c28784e909722df20b5c24906e205ac09b9195165105ae1248137033e05aa2e8c2f71cd1067e1bc8371232a17444ba416b86e2092409b8375232a2c620b4c8fd03ea05ac0b48199033e14c40778039159e395a2ecc9370e8517460fb85d9076e39ec36785d1215517662e381f70f0617da124c2490aea0dd409b83710bfa176447188eb11da23940b781f722c619e433b87230da60ed41db861d86fa2a7c30945d984920dd41bc83710bfa176454a8a8d15721874368871d076a35846f8461d86e217642ba8a93026e1c0c81f8a908bb309242ba8375026e17f42ec8aa5159207cc0b78ded0cea19c433b873d1bb21b4c1da83b706fa184c28788348bb3092409b81f505c615d41ba8aa312a609242e285c70e690b8e0fa8ded0cea19e439e87230bee1714298424986f2256c1ba8955026e0834457834d03f2050466f413786f20b8c1ba8137206a1fdc3f3877f03ee254a09bc37920ca17641bc82e304920dd455088e903f2254c09b82e31f5218744e545d986f20b8c124813706ea176447288af03ee254c4618fa90b1a193c47845d985c60de41248375026225540fc85d912a5092655f824911d918762c6864f158517661718379126a04dc7d4858d0c9e257a09bc2e3026e0de44a8837514fa2a140fb89530b1e270a26ec88506b20df42ec924c85c70dd426e82e306f2187448645d988920a3478c8b46865714cc8c842e386ea15d41bc84dd0272260c25c875706560c2c17182330bb2161c2fb873b0e02441c1fa827f131517662ac90cf0aa60fd44c485330bd61762171c3750aea0de426e813913060cac1858e5d0d4e1ab43578e4f0e0a1d1488385f507ea17ac17189888eaf13741bc8375121e04bc4c344dd89ba1d5c83547e38fc642ca3abc4dd02720cac09b85fd0eae08cc72e86ad0d5e1aa438f87450d9e25cc4cf89799bc60df48f08978933f017443389f90c9e2dfc4bec5eb0b1a17c24bcc1f722e525ce09c8aff13b622e60fb90b28eaf1d5c458c591219d1d5e26e81390eae161c89789ff0b1a2e2a3abc75713fe19644f647578eae1b4439e85f10bd62e2c32c8b608eaf42cc0fb8b810cb22d7226ec379065604dc26e896912721d5c4ce85eb0b1a17c439d86a91cba08cc4cd899f0cb2263a3abc3790f161e344cd864f8b2225ca26ec32b061604dc2ba8379026622dc3ab88b120ca22ac32784dd12f21cec2fb858712e622e24bcc30b0d761c0488383f505c5193e2f5858d0bea463c39d8233117a1c0432788b885c7206417149738c024a4440c853924b90b8e1bc89af0bfa16bc30882e3262d254e2fb87430e3e17f48388d610a5924de38f8d6291173c645c0483589d2173c2e385f08fc707dc36786d30ce61b3438f8f9309d614bc0748b948f0f222c1da47838e861c7c2e485308c9f487c13f432b86ea0dc41bc82910aea17f41958a9512a62a4c54881f70972193c1fa84c50d371c1c38086d50e363e748f1464f86e20cac54b837106560de409b891906e21f8c3ef83790c02))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fc600b92788fdb005c9404391802e0e423f4c01724c912c600b84b08fcf005c90047e3802e21223ecc0170fb11f7e00b8ff28f6b005c7ea47b3802e3f9a3d3c0171f191e7600b8f788f33005c6d24795802e3b2206fc01701bd00c600b80308f1b07cc1db477f864e3e9a3bdc3b3051a0bc43ee47738a3e3c7a18fc4b902660c7c8ed476d86fa221226cc4d925b11da615792e905ca18423b3c379014e49140df844923dd1d962a0929a8ec716bc32f4761814e0b02383c01709e60e7438392b50f651d769838d9b0d8d1cd61b887348eb30a748ef814a8eab1d541b092b88eab116430685a08e3b21ec8a485e10a0e11640858f570a01176600b84c1234a00c22b3c37311450fde19385e687870c5c09e4327802e3b9a06bc5af1a41034e2838604818b47b41a440b98b5e183a036c50708b221ec2808d9109860612035c017228e216c14c84c080d34a3c0e0405d865e4b0a012c3610311008e082916480430f7c1fb4017802e1ed43ce875923b21e9a00bc06b002e008c02e83492146210c01087df0fda1fc40ce877b0a161fa2010c0170692210c8518023004220ac439802520ca142c42740258eda416482b85eb0b0e21ac1cc8566804304cc8ca883915ca21fa00bc02300ba034c0628021002e01ac0a190af0416069428585090f3221843f480d7004a117c03480170042050c85781ef00da02e46c0873b0e861c0438f852d0a1e138425b91db109d02e685781ef101e2044099879119e63374272852c80d7008c3ae87670ee6471c3aa850b0ec9019e1388bb68047008c05c83270042005c09f80c501a6082c02e806b00ce0d248328c8119ce33dc13d843f19f10c9e0108017027e1db4036806b00d21dfc27085e520ca0d0c1e183bf064e1e5205cc0230eda01ac0348021002e02e409f90650f3218641cc832706861e542ef83ce8173143c01185d91086034c062820b01720df438e87550ece1d8c3b08c790ed11c760108017027e215205cc021002e04fc035806900ce0d2483280b919b6339c3c68cec8bb3034c3b680c504160d248ff43858b1e17da011c38500ba176443987e30eda1dcc30c81ef108621fc01183c50e3a184a011c76d06ee01ac033801700461f9c85047e38bb20174439876d070a1dcc30c81ef0782210c309887f0e3b143c296871b0e02410440245d98eda0e140f785d9079a0f0402e876d0c320ddc0358067002e008c309850f0a5a1c7439e85f70b0e1f9c64345d980ba1db430c81ef00d6019c19390a119160f142ec85f6870b1db41bb80d300421f8c9198349108647fc35b4327802e008c3fe823e849f0c341278385064d1f8e3b68377102a1f8c1cc80b08fc71db403580690c0a177c73c87e2902b18643b6479580d6019c3ca881518fa09c463f481584e609f467247fd8eda0dd400b80230fcf3dc430247e380d601a42ef833e8f33425c3b6479580d6019c6708c7b04ee338a3c5c37321a51e0e271845e8edb0d343b6416b861205aa3b7c379014e0b0a3b6c7830ece1db43c1875c8edb1e0c3c5805d00da01ac034877320ca1db428787950bda17ac3b0876f0682205430685848f2b17d439d87430e021b3438f88430ed212e488383f503e21d923b6c06d00d21dfc27090e30ec212ec8618769046637cc1fa876c8f1b01ac034837d064a0d043b0478b8f0646543b947838042005c0a190c08eff01b403580692252138229bc5af0b0914d629a85368eaf01649104735853a224c1b485df0bc618143048fa68e47179c1b192d88d130dbc1ca92030d111c1e95184f28e070c341858a848d6b405489e469b8802154233cc53f043e154a317c37f10ca18bc4be464ba34e0eb21c1c3830cb900366da800d0c9519d627c866287df13d425083ee8cc705c4149c2930d6d193e1ef85788c3b489c94a457980ca124c72144c99a16340c2e18d0e8983130c26080308863013438980c9201210ec10f84310ae215dc9624431899210c42bc44c9809a1c4c0649009043e13241224579809a1c4c06490090876087c2bc92c48aeb447c9b485568a5f052c2518fa689d3014c12244df83ea25fa26ec5470536167a1b6c371053a0afa149c29306d913262c8911c891b128c44743839f023d621abc0831dd90d560f1835f19110a4630892a50c25092612481b680e700dc075816700e50926847818c833702141638e4482d33c7401d932e826f454475c8e00826b05b43c340e586f2039409a89a10aea0de40728135134e12e40cd8705026e0a441fa84c4826f04d40728379132a26c44da853b22d204dc4d987950f320dc44bf81690c0208ec410894108ae00c4124925b12dd066e356819b06e20de4072813512fe0c2c4d88995063608cc2008291936209fc4da413581ca15d40b4819b06e204d459a8291025e24b2148cb971cbe1ab433b8ded03e624b209ac0e50aea05a40cd837103ee04d41aa8291216a281a1aac19b02d204d409c81f70bfa1a6c81f4291a5622cca09ac16903ee03942ba819b06e217f45bd8871165a28040b7878706fa0e0c1c086130a1e2e4c09a87e284930dfc97386b50da239820b4c0e506ea2d4c0b4857506ea03945a7416986ea03945a4837506f2066c1b8816923122b920b4c291207e1c1c38086630e3623f491782490e0e19e435791891cbe0c840b489708493410445a903e833b07d46ef419b8aea) (ReplayFast.packedGroup 6 0x1f223cdcccb13811c2606680c3019e034438487130f3533ce258847e99134964644834299cb023404480c3019e40b23cdcc870f35338e2d78d6499c34d246644cdd9dc63b6415f4cdba04e0d0a66cc071036e0d843084ccb85ee2932177c3a505460bba471c45301bd096e332825b0c25146698788e30b5e1462664c5b70b6a037a662c8b5106932fe2d78cbf0d8e366c2c24cc3a0161da2660c61907364aca4eac64d0976147c47b861305da16f44ea84a322b532fe2d78cbda5864c5a65dc28d08923c62657c5eb195d32e622c8507257214042f08607218d32de2588478996b09ac2af867899673abc9de4b55974626c40fb8b549963161c79789368c5718ac7f64caf85ee39ea656d07d08f902a600e80a89953128c30743f387e600c264bc5a30b3a16dc7f649fd93fa168a646c59f0b42151422f4c89897e136c72c8612990306240f181e50c250fce00b83f28ecf2b0c04683270ece00c2588c589162107ce0f9898d03f226aa63fd10714a1263648981f3131915fe2a0859f1b1215fa5a9c36503c60daa496c92d117d0ab62a282ad18f50fce22e83f2960b168c582859c83e707d40f98b52925b24b40fb891298fb16d491c4c7b88ae168a63cc5e516a12f3e25091a696a310b4270456188ae3c622afd2c30b4a35922aec55d0abe15846b7455d9a8215746a54b0585ce0a9a561c59f0b42023c1934a9b81920364105492b856247ea493ce9b0415247e01b803500052446075820292130b842de48fb9ade352c2b08d7691a349cc19f48a38a123eb23e8ce5d15d51dc60468089204911ce81f91070252159a1d0c59115850cae1bf8e6086530324337424f86fe2a6c0c88faa849b1f642ab406b80d623ec0aa91d9160901ae45188dd11462444468806b117a24dc2f685f10e761aa448f888702a901ae49b85ed0be21ce4358873b0d7601ac484830d06fe2a6c3a88dd5049e0ca46f2824d08e501ae0aa891f0ee224dc2f685f10e861c7c39d86a9239e41341d08233025224ac0358927097237cc19587d09147228c49b85ed0be21cec35481551cca4132451c8a3126e17b42f8873b0d522d440aa48a382aa2f3c49b85ed0be21d1436a873b0d52228c8d58b62979f24dc2f685f10e761aa40aa91ab168d2e560fc90b2972711142168439192a354c9a18d5097231dbc0118760953f164454f4b8b858246dc1614aa984a62aa25b0d0c50fe21f225a8c8dd2356297a5a5c115246122d629388b487432e1c8d5892e816f0e8405b498386ee260a317c5eb0c5d2c6e0718fdc95c3121c570420181e608020a7c0eb029d2c1e2c89216804b078c012475986e21d6222ac50708a9241e0838906940714f450141af835e0502205c40b0b3d2bce02f8e268ed7017c3b5474d81b21d32372c4bb0dc908e601d8238829b17b40a640f181e24ee2005c1cb00152b860e58f0083db09cc0f64acf85ae452a100c1cb0401208690188208f670e9c1d287b294230e9c69986128b633c9429288108acf0fd42d8406b8a1242b42b381ef014214b4287806a926f24dc2c7858914212b0e8319211242d2846508919b13e524fe2c4858f127d192e24d849d0c952ae62fd88e4955b3b0c9664a9f88364a4429c921520c52a4e2f685eb16212a4621084e0951317b45444a8d80ae00c2506c263160128261a4868890d707944354a0387fe15424ffcd651e3227f62da845e93b740544ed49ed80a6015c0e048cf8062210c9134263919e098c4e9c58f13a52796472861105d60d0a467c2630b1e27948ec88ce93c7163c4f149eba41e08fa131c9530bd240d42c385390836496c84c826313d31f6440c49e58b1227f208dc11b24a5274e2c489d2933f00bc4cf48cf8b12233a4f1c58913d5267e016801f133d276e13482dd0575270e06480dd096926be2f4853b24b5267e81a85870fb2210c2a8499d84d2498c3ff4997a2ce37bc389498b8bc6262a3f1c55907fe1f8a4c5d22d0aa50f5e10283d685570aac2d045218976148454c4989a4c23d7c28249859c824eda4c1c207037525fe83c8446873f0e7c1d080de92f3179419b84e092eb0aec27482be92e73c7c254913a8f170e8c3c54971895221222ddc5bb0b72037a4b7c2cb017d254e4a9893692bf045419f49558fd218724a9c5871416106c98349378b1e2832486c371192d1d9e22e859c8b67029c28581bc8b63142c3b341e98b6216cc06f40b7861e07a40f280b7068523f68cc834291db0e541b78f1f22764c447dc48e5a35a1842471c5af0c2d23660bc8814916b149406f413789ca04da148c619078a0a422cbc5250b2d01a603481be90e3430c2f6823310e239ea451d1cf209a223e119887f825221ca43bc4590d8d21ce7db91d10edd21c6178876e8ec30de43b0401589320054309486d9dae0aea435cf5d030e0c5c6e644c18b4e48d200bc01709811a2600b86888c3b005c30e45a9802e16a2148c0170521173600b85cc90cb005c46c44a7802e129a430c01719191b9600b86e489e7005c27941fd802e07f242dc0171c6d002600b800890ab005c7e2484f802e465a057c017015d02ee00b80ba9093005c91b4845802e49b2421c01710d9210600b918c9073005c98a4835802e332a415c01725e5208600b9208902b005c95a4811802e4a8a407c017255d201600b8e348ffb005c9524749802e1d2228ec0170a39)) (q (ReplayFast.packedGroup 6 0x26fa118c299046109a620283fd04d21f62347d01524e60d9229ec5e90bc214f4347486581da42fa3f1d291006208f43f1468f8fd21a3c018426982b60f5c432826898f714fc11d8556970f076434e4b638bd214ec8b48d2e86270c4c8c344a78a76431a24fc49f094d2d4e55381f911dd2c9e5c68139136520761fa881c8edb05b43b64b1194c204e44a74aab89a23c6a442c16f11090f5e1899296872f0ddc1cb83d688af115c92246d9861e0e8c2ea42ab88a60aaa010c6d900410fee1fd85ad08ae0adc14b8cb694a70a6c2794a0d8bbe364a4b8c50b014645b2201c50b0146100a4b6c29b0ec1254e22b8030929b39dc3df48398a160dcc4a691cd107125360c08cb889e714246bc84f28a8b115c1fd8545245123ce2598dee8a47148c953457f88a6127423b44298eca10a42bf48e383fa32a223dc50b20560ddc30c8db30bbe1e546c78d95014e3edc96d811711c611ec1ec48e3a4f6431c306887a8f2b18641bb8395248247e46ab89710c2113e6929881c88f7184c30881e505c21e5435b84f908f5236646c836c908b10e421f90c4907311648d147b38b3e16747e588e28f5b00bc8be47a1a4fa057c18b8d048717090401f40a586e20a741c580a5013e16b404487e710422d4c3d98cc908a616823acd1c7164d1d562a085af20524c3a38ec94d1b12297a252c45902961d642f084a48e1300b40c3437b81ca0dea12dc5fb04b51c1e2a088448bb3098c58845b9a32a28322a1c5eb0bda25b21c8c277072108c62a182308b5b151463d44f786ea1c1a279c6b50bb112963aa871c87231214802419f8272067a16bc18f155500fe01f826105ae0e4489d42d7807e44ec16b82e112e626441bb84a509e620e410287a7206113ce17e913b05c23c7c81b88b4894b00fc16b913b04c20b841cc89911e3e0ddc180901b1d3a081c08480fb020213cc25285ad0b7207040db82490bfe05c427b910d068516e62c991b320f2134c22345ad8c320e641bb830f1a22336a252c773007d0b5e01f826122760b5c1c8c5af16dd0b5e1308991007e0e6430c89a3227602c4102859305ae0064384403f9322294c1c8803f0b5a0bf43d085af0b7212923d0c26114a60e441ca85ad007e0bf41ce87a105ad1c9e17482008b5b09844c8837714a641441c8803f073a23cc16bccc916dd00fe4c88a5307222e1c30c803f11e60e7430782d716c612961ca839d06ee2044044917885af1eb49428814807f186413089531322294c1c88395170e3fac1df839b073a063c2c9826d0f4234d46a48d25102a2dbc2408d7705ae183c2508795094a16846b9909b056603cc2d68cd50e4e00fc7544b8787222644529837720a223cc4088b638a4a469a57dc61918f90e461308b6f14a6264430c83d505fa0e4479285af0f424c0466440b792e63c7c1ba933726ae3ee405b8815052a359c161499184c2264455a49b99372184a529c26114a50e46888838b11e6022405088d9072214bc2f1832702fa224a54dd1d916bd27ce8ec8b869327052c297845e932326448e38b5e91b30a743ac8ebf121a128c46c498f8b1e26fa1eac37706920f5245bcc1b186209cc5e548a3a69e41f235ac08b011e1402299c377214d0c261bc88a286070dcc8f54261916208ae1158a9b06f227cc18486b50a6609fc2ab82610bc614fc1a68303067514ce4f98a9b061217a42028ce5087214ca181c3a924ea0b0415d809b06051ad654d89f30612132e1a684ca8a67154c29988428d1f056c347426184c2276a299c15b069a2a2a265c37107461ad48f5422b9a1e264c54d80e50612343c13f853b1a420fd42fb873b0d761c04115840b0a66089c146898e845726bc29d93490bd2486418887d8844f132c8838227045622da4c9cb6302aa36244c94a9b90da29521f7c59d07de185a4f9c8b106120e6457d89f315360bec685c61911c92a6e57d8a9b06ee17a4161861903620f6254dc30907322a6a545c5e115152a6e45889f30612186489d8973121216f454d83d906ea2952644c55716d310e42a94b5b9d5e242489d45759de615d2118c31104612bee4f98a54949f0e3c93a49f384fe10149a4830907fa1fa4458853b0bd227cc30c839913fe179c80a8c8893e717a49a4853b04fe0ff418484050fd923b647691c886130c244368afa86130c2443689f28e6717a46d945338e761c046be430d861a0d62184c86d16c6343c2f685f10e762d6c1848d0b0aae14cc3998a4f10da12e45b44d0b90da2d8c43683f5149e343c2f685f10e761c048838b68998b165c6624a4f949e361c2f4850910da36cc0354a4f94aa44bc2af8a4f068e342a527cd8704fe0fd46878a4f18ff0ddc2f48619214d293e2f685f10e761c0463f8a4e9b1304e47d0915f0be1361e4368afb10da2d8c68785ed0be21cec3548b5b10da221c4c94b5b90da05524c7cb5b163a46e44c74d7d955e441c55845558b2215526b7cdeb12f9359e30c839507b236c498987a69ac733844444d5d86e20a742054d2f88b2042c14d8031002e37747c346a385960ec43514d21a68e01541c543eb859e0faa65fc53b197d14de29d8d210a6d21b613f8439225d098680a826110d934862b78d9b111123f647e86649a23405490d4a2994522d42687c587225e24da685d12f04fe10f417f90a099ff026c8d44cd9a3d60e8c0388cd919123732665cf3f09f6) (ReplayFast.packedGroup 6 0x602f86f90dea18dc005800100e908be0788d451a8e121c070808109ae340403081d50dda3bda084cd390b86352a083c0f10b863512078c0e101fa040c6668c91006a03c433c807481e3040c648805f01fa333401a8081020e34640848d39018e030c611868d02ce130c673811509ae13542688d411952351c0e582f30c6618dc37080f1129a3c742068d3d1a6e34fc1ee8aab045e016401842f380be040c08480e1018601dc85085a907ba0bcc70e468f89aa1a32341c4d70d1919e631a86410206324407e8ccd0c4b00d407080968b67351c2b1c4d51a01130e68c8c910d1a059c7068ce688f719e4908446997da1812232c47b1b6640ac10382050bb63324863445783fa1e743e443cf837e0a348da437f861617dc82b918f079e1d1209ac37f026905fe0bf84c3257110de41c829e88170de416182bb0142294a1e8c76f0f5e1f721c9c2331a1d0ca649c89cb025e2322092cce10b79005e00b8fb706f216cc08b81251fb21d82092c0171f6e0de42d981170652022c05385e9024a35f41ff8717248a41f41b1919f1f99049600b8fb706f216cc08b832901160e4c3b783d1241e210c2ab83ff00620a6409243d18ede0b6c1bc80170b663edc08b8329072617a40c08ccb1c15049674386b6802f005c09283290bd214ec7794329865214ec8b493491afa25b4018432987fe115a092c46906f2142c05381bf002e4d242f4853b081604946ee40178726029c28583790bd24d6492884371b1a11a423283d122ce158c94887e3002e05fc6bc86c9037e182c34e820f02320ca43ee4563a18a0e4c2a78b9087a30e4c2859359120e35e41e84469908a280a205c39307a335f45c84271a5621a9c6ec8e4f1f2232ec7cc419f94ee09c40cf8b39114a2dcc5d6894717510d4628481810e6909c60cf8b3914ee2eb43498ba8833f29dc1a8819f16ae09c458a837f15c604d45b94351833e2d5c1388b1506fe2b8c4d98ba503ee0ed436786a906a109c61388bac879f08cc36a887e871317ec1bc809b264a4dc209ac1350252397c35386a91c9e1b3c3bd8f16826b142c05383791f6e06fc0f7813484e30f3c13883a906fa2b8c0cf8b5707120a3435c8a12879f09c41be89b315c60f441e78885173d09c613886110bf229dc26e88a517522dcc29d9169222a2552138ca770b6e09c4205838917522dcc891843788024912205cae313660f3c7cc816f173e0f4653b834f114a2ea45b9845516c50f3e57186bd1b9e0d465938e5e84e316dc0cf8b5715c60a34138838913662e940fb878716e605b40b78625173d09c614685b706a209c41c4ca7706f2067c4528ba916e614ec2b087610fba17a48b4850b0fd235f42f38e6f1b0909c60cf8b5715c626cc5d281f7158a2e320cfcb7304e2067c59c8a77114a2ea45d6853b22d2175414e85ad0fcd0e1e30c89b886a712c42018b6084e3067c1ca8b38833f09c44d98a77175217a41ba861915c62eb45b9853b01a62e7c5c6816f06b2067c7cc8233051a0a8e205827e84e32ea46cd8b7280f30f84234923b01290016249856300f21a0c0098005265e105211bc1a9053d08ae0c98cd483531c1c1b78fb9054a4c140d482370bd214ec30285e906de0c3c347928923920e3c1a990ff0686179c1e881e1119e48646c189ed1aba08aa11bc70704c60dbc98281a9266e164c12082371836481a11bd30506de3ee4152830f0d1e0e3c1a191c903521c1c99b8241260a164c151836f0c0a098c7dc82a5061e1a3c1c7834f075e0c8c87f83cf07a208dc6a68d3b1a3a3dcc36286c30c6e19048688ccf1dc6321c649843700e623640d38ce8846f098c19182371ab6349c1388d6725f2387c66b86331dc6329421b807311b2069c67e423784c60c8c16a8237070e075c0e484d51a5108de120826306461b14361868b0c8243946b38c87046e348c7718ad719a50a8e383826306de3ee4152830f260a1a3c1519289266e47241c783230bf231746188d9d05aa0e24362868b21ca359c45b8cb318890e26131838f18ba0d3c1d7832307111c1e99b870719b317a453a470786de481c0d4c5ff266e06a499d88ec83531c1c7dc9337054a4c148e481a906de06940d585ff061e1a3c66c470786de0e3c8e493370bf636742ff830f2512061c6c1801b005a1c1c1a94d9d9d3a45ea6cdc3770bd218646c64d9786e60e8c8f691eb0f1605f46ae8d21054a0a6414f48cf8bd2233a6aec40704fe483a690c84324261d22085c53b0d260a7413f8d5d021634820d8c1b11b31363e35487011b1d365609781f52559364634989b89b1f0c742eb91da9b0f07dc09c8fbc8d731ae478b4c7d98fa29226bec23d047600c248fc91f00e935ce2f3869f84461a7a03dc0eb00f5359e164827121c91b7632186dd07be0fe269ac1c1037a045c95f48d9929607d453646978c320e5446c89b886b30c2c0b78697033e11241ac828d1e311a5e09c816f0d2e45fc7c849478bd2129429d829d22d216b43f38893128e360c2f34d2b9b3a19724a6c0e703351d1e4a687248907120c3a3435f86be3f3268dc6570dc2124469590f09a2300ec03a932301d6346a682c29705812e2e5c58f3905752e1e0e08b87037d33ee34e80d91cdd0af696191390579339683e845e9973017c0328c9c92bf33ec675425184a204f43f4895e996f17ec80c4ca99a8212446a34c7d85ee))) (q (q (ReplayFast.packedGroup 6 0x31c0c78193020d01660788d450016351c0128d190a52121c070803d032e39b404a4025804a190c06380c901961e9c66680ff0c4a3242012c05919ce031c06480cb0f4e333407f8c910016351c31b880102c6340426b8d41004a01ca02cc0c70192032c3d38ccd01fe324401a8105000217940788d450186308c08c8059012e088c2d483dd02022714122854f1a7e3d6436f83f88203031c06480cb0f4e333407f87471921025e06380c901961e9c66680ff192200d408280e121421efc31a8641012d016608280c70192032c3d38ccd01fe32440788d4500ae01648508d3f0f7e39dc7ac404b801600042f284e30202012c68984ff0c06141c0ea8ccd0326065468c8ce701fe041412f805721420b0c4dd425f8002138c080804b1a260754666819519ce046478841d58002138c0258d130202063c07c8d190322339c08c936a809704040c780f11a8a002c6a384870002031c0918355030a34f41b1830f03ae34dc0258ccd01ee03ec07c8c911a7234644918529076219fc261891080970004080818f0246031c0c2836306aa34f4168800b1a8e075c0ea8c9101fe34640cb8ce700960f0a0eac0f11a8a002c6a3848701c2017c873410181e235140058d4701c2113c66680810202346407f8105192234e402f803504be00946a081d509ae340424192dd1a26103c04a8d3d12de18fa241c0351e89103e07f8c9100020d540d0914f02c6339a0eac00b004a35046a381d505d3135c680425f820234642278ccd001601cc6a34101889e33340788d450016351c243800101c2031c0f785290396040469e840f04be34fc28a86cb0d0207fc21d868c84bf39b48ab41018016351c0e580f11a8a14a40f7844f199a038417481ff04020ec469c810119221a3426b825f1a810ba60058d47039603c46a28529090e0ba2227c0f11a8a002c6a384870002031c07d80f91a72346429481cb05e6103c69e83b10e4d103e08f833502bd0bce0788d450016351c07c8d190a5203dc64880e11a021a34311867d0cf618dc68d8d11081e35042118d3e801703c46a282f31a7e113c0058c91264618cc37088bb0849113e00584d505e634fc0788d451922134c6a088bb0dc6190406580c701921a343d3872519990bce0788d4505e61214212c4d31a81103e648880100f6333407d89c485e700040788d45018e103c26984d51a82340422782f3192242546d6842485e7113c6a080e1020203fc69c8d19038e003416682f2889f10ec0008c9102c6339c08c9252884b3bec7e88d12881f34f406180cb0192109468c87df1a720b2c2078ccd01fe324401a805f0102000407084d309aa350468081d3001a195474f81630dd642846738e01044604644278d42884b109421d8c90884b03c41f68d44881f03c46a280f701f2324468c83ed89a60fb46a042f38c1a352a083c40f1a250006000800b820234e40788d450b9611146a44001884a33341798d410002032c06480c31922113c68c87df1a72041c00580f11a8a1c94230c6431c8222ea227cc9101e20fb46a2442581e2351400082f31a8203dc64880f91a320fb626a814f1a010bce269800181e235146a380010a5234640828d39004a3504216810781e235142e58d48804b351c06380c9019603c46a285291a321e9c66680ff1922041469c87250c86390431b822f1176002e21c8d3e8003351c0008d41004a33340058d1900e703fc64880f11a8a121c07084af0dee1904392400b810201940788d45090e0384005810701e23514243825f1922040469c82cb058e34f469b82f30df21bdc720864100e638046a1407381c24344696822103060d84039809884bf03c46a2848701c21cbc03781ef01e23514720863710021a340b38ce7022a22ec12ad2531a7d041e6a581071a720414032825501e2351424380e10b561cbc720938884ab346404080f11a8a121c070800b80163bda012c0011a82351c0128d4307ca03dc64880f11a8a351c12a825f1a7d095601d848304aa1be212fcd4307ca03e468c81cb01f634e403280f11a8a121c070825f1a6e422c0cd425f80aa350c07d80f701e23514064825f07da0adc7cb82430a9e49a21f6cc9121424e94696425f87ca03c46a28487217500960788d45090e038421280f11a8a121c07084af01f2346403280f11a8a121c37c86f51c820094898800a804b03ec69c80cb18460b341638d4b1a6e1664012907d08c1009607d8d39058e34dc1668d4b01ee3244078825f1a8900060788d451a8e121c00080251a860fb42278ccd01ee03ec6488d39059a0b1c1798d4b1a6e1be4246863704bf027c23685171a7e428412f444f9a8e03c46a28487089e192437e82f2889f351c00080251a860fb406187251922040407f8d391a320b341638d4b1a6e12342cc8db721a243b42838d2d19ce4bd41108a8c884b18f437e84ae80e7064c689402581e2351424382f30df21bdc31b86ef0c82009469c80fb020a04046668c910d062002012c0f11a8a0b2c1638d3d1a6e01cc66680251a7e108c117842519210096227915709c613940c780251a2508be46287be80e734dc17880f11a8a308c07b80f9192234641178d49138a247414080730d1a34b467382b70a3508be0788d450846112c69f400181e235146a38487045e333407b80f905e6324468c80f11a8a0384341800085e703c46a280e1095d) (ReplayFast.packedGroup 6 0x81469e80af039e352c2ae82d90af101662208c908097002c68c804b035a339c0278c9102c634040118d45106e13540ed808900b202bc1e283d30c2901660118d450016346402581ad19ce013c64884271a8210cc69f83df087e35240b18d0109aa32a40d18d1300f6076c01b80830222022469c89c501da1dac74f8f7d058a203c2ae404f80460162025c00b1a3200041058ee3009e3242011c02300963b8c648404b8096002c68c80010416008c027c00b1a32076c6808163009d012e0258d41090a0194011800b1a320004611818f035a068c0d98ce71a2604440378c9101de058c01b8d0103b6083c03d80731a7e0f7c26a8d47012e34f420680830dc639043338e451fa605d41628d4b09ca1e9c2518d42812f06cc1de407b83a213546a34073992203bc0418c23077a3d2469e8d391c320b2c69b935f138a42842a7889480df3b8c01140619a8238042098d4307921572025c0231dc6008c0058d190096013e7a78ce6809732440b182e8804733340058d1900e60764689806f009e3404648816319ce044c0ee8d3d00f60334025806101d205040c782051c32008c69b406f80de34fc000872880e701ec0058d190d3a01ec0058d1907a6013c6808c23000201bc69f843b1922058c6738f291f76082a027c4d7199a002c68c81db009e3834673803d24fa344c0ca807b02be009c02580e91a820194039932b1a8501ce0058d1903b63834673803d24fa344c0ca815f021a00b400d802b00023d4c69e81cf1c3234dc03987a10b9a0822027c07b0016346479480ab199a01bc69f807b012e02640c78ce7007a0f5c0058d1903b61c2c18884d71a9240d40008d412656350c3f8884f009e323c6488fe10aba0b842518698815733340378d3f00f6025c04c818f19ce00f407480810016346421e8c9100be135c26884d51a82351c654932b1a8602ac7948d3d03ae0b4471540ab831e3334673803d00163464611900b1ea634f489e81d700e502660058d1903b63ad204bc06f00f234fa03dc06f1a7e34e42e584391a9101e608a925280df33341fa84ab001634640378079012e033c794807b1cdd025e0058d191922017c6118f29012e33ec1e983cb01323ad40ed8d0102c6339c0d7860481330bec0058d1907960f4c7ac863f1a7a012c6118205102a026416c8d4b0c0a3eec3fe84a3034a339c6a38d430c8e344a04ccd3d01d202040058d1900021bb405f81d3039e351c6808d130942047493e851d0e160c3c9474097801634647948d3d0096324402f80e90102000404b818f22ae18fc36b83011d3a0b1416d86ed017e074c0e78d47089634046898d43023a19d493e409780163464000892680f734f4045808d011e4d446898d3708f220a203cc06f1922333403c86430e4901e669c8c911c8218dc11788bb085a3502037cccd221210bc6a0404b8912121c6a587fd1a8d002e000800b1922012c68081611d82339a025c00b1922012c02cc4411a89012e07984d7087613546a08d3f1a8e32a4012c73f1175003e7718ccc801707bc037868d09ae002c03781ef0d1e059c673868d00b2012c0a081e7031e03640668d470396045407592531a7e34f46898ca91a82045402f8c2309a200946668051001e0fdc805866e8097016403781ef0d1e059c673868d022a012c9188ccc8097344c6548d411a8e072c0758193006a0454041805f0002494c69f8f1d00f21b8c720804b1a85016603781ef0d1e32a40058d470396059c673868d022a03ac02f80010116078493e870b00f633340408059031e07d48cc8ff909c634dc060851505a61c546a586fb1dd212bc6a2407b8116051c0d380b5073e41d405540599a8200d402c93291a85016604081e1022a017c00092531a7e3c743718e41009719047229157058a216c6a2400b80de07bc3478d470396059c673868d022a03ac02f8001001633340408059061e494c69f84d71a8232a403d804b1a2606347af81e124c2216c8848d44809703ac025407b858a39147208f1c80e702040c18d4b012a0b6434340598016333403781ef0d1e059c673868d022a03ac93e84d71a263504654804b83260954012c03521723c72005c06f03de059c0058ce6801f020c69b82d11c32194c00784948017014434681150285000606180c7004a346402c8ccd01ee3244039818f0002059c2618ce700a20942000c059199a03dc648805f01f634e40058d47004a34640e580f11a8a14a402584870002038406380991a6e025c15b90a100f61a8c31986391a7a19fc1af82031a260bd41ab409980be072c29484871246066c33f863704060bdc03d409780b2333407b8c9100be03ec69c800b1a8e009468c81cb01e2351429484870002178c2f280e10192308c11682a70e460d746898d3d01060ec470a407380b2333407d8d3901ee32440058d47004a34640e580f11a8a121c07080730cfa19fc31b89230b9634dc6a480971a224b8403a8d3f1a5a00cc2a782b70485025e0008059199a03dc64880fb1a7203c46a2800b1a8e121c0128d19039601cc33f89231a6e08b4179811f018e03240b384c319ce0c3c02882a7013604f2039c059199a0bcc07d8d3901ee002c6a380251a32072c0788d450a52000407080c7040207fc1d88d3d066a130a02cc00b1a8e009468c80f11a8a14a424380e1095e1bdc320809900b2339c0128d190096)) (q (ReplayFast.packedGroup 6 0x39fc1348cd51e5e35ac01a87bf125618cc31a8d591c3e1b6c164825700260fe201ec03d002217a402482250446499a024c00b00460f5c8df8011009208f429e88608093008c8df800b04d23cbc00489c516b60bfa01ec0230012271400583d70fea0d04430839905fd002e011800106460024045808d00fe0224047903519aa32846a78d711a2a038c167800b007a34346bb81cd0226123a012cf070f7d002e01191bf004a000401e84d7001500f606880cf019a030c01191bf024900969a488a080470044004821f0046156c20d83a1064632e4012808b011a0224047903519aa32846a78d711ada345407192cd09161b9c7208dad1cae343419c8d69039e4eda012c5e9004614e4008821f0742496c4f440238022087c004900f202a1cb489a900924c6033c06c8025007a0cdc0ad88cf00a6015c11e80230083098c4e0403d802244d480480cf043e09a42f48a8b0aa1009600891352012033c10f82690aa2004489a80092012033c06c821f24c61cb480a900f252614f40ad805300ae08f401182630b16067a011ccd5194235a46ac8d4f1aee33e4456818f163605cc31f8d150422198c26a84e30e6e35d2008c56d04c244bc5ba4009801210ec2ac400f8b62469a004c009009a1c4c061884308761542004c43b0011002e84d88fa801310c400483d71e5e00b401591bf009a3b8c3898ed91d9a032406581031f12039415f84cf055e47fc035819f001e27d41298afc801300240ad834880133b640268ee31e5e00b40138431069a0d243f483430056293c1dc82bf1f1100060078c91001200046a1800b084e10846a28d3f01de0f8485f400f885e0022006c36124e900260008d431a8238040008d4307ca122c88086e280030004666800f1a32008c6738197007a002469f804500160142000c04908d635140078d19001a351c0008d41008219843658ae0801b1094000c00f1a3201242358d450046339c0048d3f001a344c04181c50096013c0128011011e000416280df03d634f416c82d10596352c69c8599056602a4154404f8046339c0078d19001a344c0e28083004a0044024846b1a8a11bc0048d3f011e000486281bb06e6012c16280df03d634f416c82d11a9616646c5404b890a0f7c03280f3008a10aa006c025002201242358d45090a003c68c80f3011e002c00081e501be0b1426a8d01038e0032012c04908d635140048d3f090a003c68c80f3004a351a008c04908d63514242800f1a3203cc0118ce7001612842288d470022072c29481ff095e063c0c886f51a26346c8cc8d008093013c6a2800f1a32002469f802319ce012426984d51a8234042428f1d1b5e43d2024c00f1a32013c6a280f3001234fc0058d47039614a400881ff031e01246489323009618ca008c04b0cf5003e0008011199a003c24b846b0969003e6a280091a7e002c02586332646003c648404b801234fc3708657117601546a0400f801e00460118ce70022110401e818f032a05dc68940118122002469f800b1922038c00884d31a8e01046d68126802332440048d3f0046339c0058d41123e18cc37086571e3a02f465490f30ac500260048011199900f60118ce7007a002c02580931921015626980411a8d012e21d8d451a7e01540258d4080ab11848ab404b81d2008c673803d09a6351c7a180418046339c00584d7008100262108d4100aa11b40008f85201a0f9c0118ce7001610ec2198439192235146a48409006e03bc242929100ea0024319810d0dc2012c0308d0109aa35e2008c08f001600040408421087610cc21c8d41192232e46a28d4901de200424286330dc2103420980110aba012c2518d0109aa351c0378d1900b21a62037c02319ce065c039405981760b1405f8d3c8097002c84a8dad011e008c6738001029e4c9c8788d191a7a351c0fe879905be0422020cf551a01008e037800b0282063c025802308d6333403d8d3f008201460498058809701bc027802380f634fc03780011a86008c08a807d192210fc04b813f00a2015c0258ccc812f01ec69f8001004601f4648803b0016063c04b80931999025e01184d51a8e350c03784271a82122c21f8d49000201f4648807b1a7e002c0da81ad034e3464689850101d613947b2858b1195008e037843f1a02008c6a1404b991e42f2011c07b1a7e01bc0058441084e32446a0848b004638040b48ccd0dce27146478dad0096392203dc43300dd012e0d3804a80e703cc0058f2a80df3514000807300de0504005807b1a7e4c8c31c867f1a3203cc0c79155199a069c68981c503fe14a41f68d4680f7346403d80791a0101ee2108d410876053c64840739a8a01cc7658c9080e70504005818f035a4554666402191760104010406f9d823242027c001092e12d2025cefb1a25008e1f2848b21762002005c04b199a013c64880e300be02040118d4500163464000806f041636640e181dd1a7a10fc21384331a9235046548d3f07be103472086eb1c8a18f416582d10f7e34e43368c8a80df008c6a284331a7e109c6a083df087e352481a818f001634640258ccd009e32440718081000201cc11787bf1a72322c67d8f2900de19b41028d3d1a260b4405781a11a96339c1e3816303ae16ca039c04b199a013c648803501c63af2037d0351a82012c666804f1922038c04080231a8a002c68c8cfb1e52) (ReplayFast.packedGroup 6 0x33dc68f85c9193e04c20c5c20d15ba337c6768ceb07622632038c34d06620afc1708e6f121201c41f9818b0f9a077c56e8cf71355077e2fb873b0d520c6c4ab41d989aa490a0d8d13b224608fc4b98f1f0c3217a41ba8815057e0f6407c81b083ab17a492d87e90062179c10f92830686136c78f41d1880a0ff43f484010bd207443f6861d03aa27fc1108b6883ab17a40e8840507fa1fa430e840103aa08ec1308b7483ab100452a41d18a9a152400841cf97562dd400b8a78801f2bec41a800f0b6e22d2058c205016107365f28604836706cc65b41cb8dba3d620e3c21f09d107160a08ee31d9634d20e1c063259d06ee95b8d7b0b3d0266470809912d204cc4a841b5a26e3f620d7c91715762dac5978b24835b433482341a79cbe03c20d2ce5d01e1068e0be85ad21060c9c41086090b3d066e0cd89048343098c2f841978bda065a0cdc8ff1216004c0cd88b3238e24020cdc01711ad065e6e7873d239e0e4c2f84131865204c40998934832b233446388d31192004c8e388ab002e23020c9d0432099044e30c811281e74d24079404f86f2013a0c8c5a508f5063689a82bc83070de467f413f81b604fa0bfc99f0f5905de283852282eb21ac2084173a53233ca0b4c61909ed055e2ed8a8a828f14dc401413f81ba192a09ec139097205bc6428d6126e504ae8d08840824f035c73e8ce2823344dc0c340d3939e046456a80d315a62a140aa8253196a0d24000411982aa2b640698a851446273c882873b0d76035c0858ad30a7603c4381876281a72b640aa810b01a64c1456a40d384c6042c51185eb01a62b4a089c3951b21042e0858ab280b31c04366805882172b4c0aa8aa502162b5451189cf05ee005c4ad930f0d8e21dc06b828d08922b240788ad902de18c454280491bae0422085ca230fee042c5698ab3002e251c0aa410b95a6042c2008ab282172b4c5118ad9154a273c17b815500fa08f44be87450daa0ecc1be855b18f62674078862f150a1fdc55992830a8a1fa2032c5af19360192084c2630bed041e1fe881881a70dd42f8873b0e0217a430c80131566366c069804912b6131c564410386ee18644d183d903be16ea080c4551a5d03de9a7815681eb3d749a240f380f6042a078cb35152a01240788133120503c60249195152903a68e290de81c7154c01e40e1869a2342066d0a113e9030e664877e802723d400988ee8183186483340bf8bd214ec085916904760a742b08840817b0ff4420401391ce004c00b88d48027239c200919b11e2055403e82330a76230c07a88eb11ce02f42f585f1115e23543a087190d2a1cec36687010e721d7c3ad88e9044e12e481f8045025614d4009861b07be0f842b28f910b4e05bc7d382d68027004c10d828710ca0a1205ec58911e2466c47740bba4fe154a05acd1504563492055c30f11f902a60b78270814b18142ef8364813304c40978a80812f07ec6838530812705bc8f181f71f26144428983b5076e0e047b440658c3217a42d78cc100ca02e203ec65904c101ee29d814b047608f49a5845d006101ce00b843680df094c000406599c613643b24059897211ca02ac051144a2ad40aa8ac100aa1b6406b84a5150e2a245658d811bea12e439d812900e641a202ac0511582055455a8a2500aa04a40a080a700b22b2c6fa85ed0bd62a1c56d930500a22b0455a815500aa28940a080a700b22b2c25c837902521e445698b530a6217148d84059828205fc27c405580a22a5c55a815500aa0162030c64d159501664ae906911de193456582e315a501560288ab50ff60554512850b06f2029c7db81bf03de076402a8059154e119489b806880b32a5c8dd8a8704c617dc3a187450e3e1b541db85c90a622b4a02ac0a706f21dbc682810508ae33243078619041d014602c806500c20144037805480e71c043668567098901be36c80a50466430c47c91d9160101864f9892e80a30184094805120d1018610e85b920ad014602c8065014e0de4285830b037e05b402882330636430c6f086af051a1d142fb8937261e1762028cfb703de142c1bc905b00c21dbc35d82f10d9e0edc148805080cb236c8ec8a5c80c3142c1bc80a7079e1d8202cca9b1229015648291d9165501465538b4523b2243a027c0a1057d012e3e28ca280932e0c0248aff0bda296c55f8b7d0bd2012c5948b5d002e266402785f321aa17c4119873b0d76093c5a183751b66141c5bb816f1f320a34160846f1115013e2c3893708023cba025cabf00922bfc5c18a5b009608cc2f989f9126e163406b8b7e8097296c0858b8080932e0455f8b8304c60124594804b0b5e2dfc2f58b5d0be21cec3548e5d046619645be404b80922ca455f8b7d16ba22242248d65051a14ec2f48a5b10ce005c253911522d226645bb87e902de179c7cc84b71bb5012636c8a5a80831214695403d98fa00d417f803d0b260d346ac403d98fa29d401a85f70e8a1b5452483b705fe156c1a68d59087210b421f84451aa2354c6aa8c95070612146688b9302ce05946758b4b1a0500d64c78a74804b12641d48612804724241ea400b807a008c1eb8011001600944cf8d7d00810096024802300020c8c0048ca1007a00d466a80251a9d0126011801100160f5c2f48053108621846fd87e924ce0cfa01ac03d0012328401191bf0022002c00083230442)))) (q (q (q (ReplayFast.packedGroup 6 0x7842f587530bda065c0f581f310160e5479285af103d07ae0f581f383c201cc08441eba2861afc38781e10bda173c05c8083010e13b440940b9832e07840f581f30bda17ac3a9851f0c3202e440f41f383c201cc2fa41eb8ee6065a0f3d1430fdd06ae3fc91431065029636686bb0106021c05281e7228606aa0f3c6cd0d7620b48a180a483573e4441740a58106021c0f540738e761b3435d81970106021c0f380730c32029439981ab022607f40f98309228607aa0fec6bb010602140fe87db061a1f820d5c6cd035621f4283885c8357020c0438f9110dd029630c837500fe225c3fc914310660e5434b829d13723afc0d580a483fb1aec8a18673010602043c28fa3105901ce04181e10e761b3435d8673010e02043e787b903fa09843db87c722863e8c7c887bd0ef201cc3e541fd8e761aa411991cf0f6d07ae3f78f910fe5079e0cb873b03ce07ac3db873b03c2098c3668083010e186478f850f01a6004c27584e70fe60c243be41eb8e76079c35d914303d507ce00b882683d70784131873b0d9a020c04381eb0c323c7c28787bd01e2066c27584e7105e0c243c241eb8bd201fc1b7830f1f7247241c781a90c3244ec78f91f9235a14e43e9879501e9079e35d87f9228620cc0d48896832f1f040f3873b0d76065c0f986d91095079e0f08109032f1f943e0880d03c201ac03f884703ce065c35e81f3128e20f20f3c1e1010602143498017104a079c13040f3904e03cc42b41e7846637820f0c7d7114e07f40f086711c9e079c41d84a510c507860f0884d03d607fc3cb41fd83d61e5c0f0884d110207f40ffcf95112107f604180870ce237640ff41eb900e07ac44082010e221b040fe9143107507f60fe88230fae1b640e742018106021c0ffcf9110e907ae0fe882303d61e2c41d41eb83c2213440387d7010602148a181eb1bc21aec09482330d9e21cc43141fd900e1f5c45381fd10761a4c44d41fd83c2213409a886283f7224c14e831706d20e9c06141f3904a450c3f241e183c21dd20f3d143100d07860f08881100e079c43a41eb913e450a0f3c133103507860418081100e19a441d91430d7e19dc0f087971f4621d20f0cc7f1135077e1bc8509081627b427941d98a1611dc23f80a302ad07565f58be30b862fba0d3c5071b6500a60d380d28033006401441d190421c241b441b19d060b0a0c5c34907b505c61908154805f00bc0c5402980524d240b8418b8a8e062a0d7c245044a062e14d8130830b00c43f39308801b056c189800d068505c6122903282af023c4a9413193fa167a085c1af132903a618d80d281c32b7466f40d583e624b202bc51f131220c2025d27b2256061200fc011003e0e6442c934926b2180c3b887d4803f00449a480cf003e466c55c9358803f2164008c01103a2002c2aa827f07321864472913b05d6155c2f18cda80230744005855703a2002c2aa834d002214fc0ab80d524c6135430b401183a2002c13f837d0746004463d9275003d0046008858714f2237453790731495007e0728b8a8017002c00f85e9044a2aac00f821f00160e64188834d067d007e0e8800b00ae03a42f4853b1e5e012c40c83a9201226bc1d583a307320d3400f837b22520384306860b1aca181496a850d07f635f2074c5e90a762aaa070c39918f20382025c4bb0a3e3c6c5a8401f80ae26bc00583ab07520e8c93d804b00a6007c258924e8097002c1cc8057069a074440c83a91e5e40242c389af02620e8c1be8233119e00c411f8307066a31e420b850f0c1a22d4561809b088a10fc15881b703de03a40cf804b0992257c0b180130d56244a074c5f70e761d0c354871f0a5a0694085401f803e08f415389fe80af002c1cc83ab075207442f4805724b603a40d881d502e217a492d88cf031600c20eac35313d506c62f484bb0a3e48648958f1b21be2d4434d91c481d317a40e8800b073204c41d1805724b60eac106818503aa06c425d851f2432141478d80e883ab0e642f4919b0d36075493380e083ab0e641a683ab075212c41d1925b030a0dec93a833518f2149445a81d5003e014c26741d5847e337404f8c830f9a22f20d8c00b0bd207441cc805724b605c446789550317179419a8417161e118c2704171847a2952098c00b073217a402b925b1fb1002e005853b0a72178c02b86191e3e13544f240578a76015c083c15514f201c652f91d911b9015e29c853f047a0d3429e400b83a201c411e805300ae002c30c8f1f0ee6143c98085e9099a179c1838171020e004c0698a2b04c617dc27387430e3e14b40f781b71285041e119831b0d5e1d14084823314c2237c18f8a6a804317ec2fe841c801708f417f805700a608cc2f4834d0016161c216843f0262041c3cd818b1aa233ac6a98d5519a2100c48b802102662aea083c5f70e761d1435486d5020d04c6933833c820f0c1c18d801301a6286c5ca89b680e307442f4925b0466075401784bd244e105c587830704ba37ec0bf886100e2041c95d899d201210c419b832d12f206c4064883108c646cc10780171906062c8c7801280e317a492d81d503a2105c5878dfb10c203940bf84bd04ba489c1878307005e08cc8df81b103b2184c30b843f088a448c25191b300e20ae4098809b1992073c2fb873b0d520c6c0aa4131869a08340c585f70e761aa418d801301a6) (ReplayFast.packedGroup 6 0x1b644c0810116322d04185816f1692042439d86a90d760c6c7cc8233051a0394151407d96922d14035807d04662bc44f3858f0be62a820a6caa914f904de11d8230826b0dc42f4829d0a5e052c05f91d319c904862d78539061e0e8c1f79022823f08f48b48260817318641b78d571ba60e54334829f0e9a149c0c391d7017104762f4857480e701cc0e1411980e6186a08ac0730c9d040e0398af281f701cc97540c180e6385a055c07321b500b60398654804f01cc722401b89aa047c09081592046047408a802d004e006c25183f11ffe462c0f486010bfe2f94834898323f9006e05584d702b6047400d8d151ada35c409b8d74803701cc090811f021a006c01584450b4a15a40008c4d18a22ef46278f71181e03bc3d440ab82b2009c2dd80ab0b0e135c0ad811d022a00ac07d8105051e1f340db85810a8224dc4da40ab8b0e047c09084d702b6408c08a802b01560a3c2c08541126e030467a85cb19d503062c3808301822714500813313ad03062c3811d022a006c0158da31dc6331c0db8941048a34c2055c159004e16ea04fc249190501d63da859f191a176c6c9405198f609fc93a403f8e761aa4074402383ce01d404f802300a200fc05581030d260302081c2610466040c2f9801f15ed02ae01f83710046005c8cd8771017e01ac1d191eb202a02aa01fc02303ce046400b803e8233079c01182610466046409a9053239e1f4209ac1a10e761aa472e8b1e823317b40f085910eba030201fc0c100fa08cc081803f0be607848cd85910eb9040e2c781f28183007c035403f80fa08cc2f8873b0d52397401f405180ea027c01181e7169a2d9c0288b79232a471c09489a51f6e07bc4388b090db22e62028cb3116f2471c4d28b67026a0dfc1318b088047079c028802303ce03043ac8977002e2c7a060c1e7004603041198e5d0d5e1d141c289ef1b3607ca060c6190bd20dd403e88b101e609842f0853f1b36330c4ed82bb05f623941cc83bf000207cc5ce8253161900fe3ac89768047079c01183951dc2021c1ba86190e9a239401f8d57072a186430884a906ea1d3477080c126261e743d381030232007c54f4119829a04648e4414d961226940a6892482070ad44c8403f872a3b8430c83750e9a355c17e88b480470e5477083750c32355c3088795095228340118cc1020621240f2929f007d008e6ab83950c3218442548ee10406021c011409f80ea079c04f820084070c3c3ca409f9742027c5cd4087872a021c1c3409f8a7632240898b33061614ec44182331cba1a9c7278b6b0802197c0078fc30966027c8ac8478840301d40f38ba1169e281c5cd82f716f62dac44180bf002e2ccc4d38d87172d01d603a8a6a83fb14ec797869b0cd507862f5801f161501d60fe8201069e079c5238a65040607844de8a512336299c2f5897d0c521cec3a0874514d21aa434a86d500fa42cc11981c90be60d14190828b05aa059c01b80eb071a38ec03a420384c624dc2c48cb114ce100465f420183ce00f41008a6b00fa29a2100ca6b0466294451f919b1cba26f46b78a6683fb079c0fe8a6483ff39742f98aea83fb29ac0ff801f03fa366c52841ff926e163c2c48065140907f6519894902d604e452c41f39276471c4fb41eb846e23b20f3cab103ce2b444e681eb12b2288400b8aca83d72a8c17b81eb04ea411c3a286d50f1a004a0f5c1f721661b4439e897d1596466c56641e795a22ac400989cd01a62af4565858f0bee1d0438c919b1b362b344ac85eb0c5a139c2e9850f1e3e469c2608a8283c3488c52341db9146117a0e8c1331b1d06ae2eb91b0832f076c415417f85ce05fa0c4c2471fb105fe2cc930a826310b46a9401987760e7417e8019102233245e785a081d3034c57680e8824f28bc2f98a1c81e745bc13040e193c216244ef40d5831e07bc08540b98312061c00d81d0814b05b480e4087872a0ddc30c8697053a184c486809b06d2079466440839266245c04189290026021c0cd80a5117e24c40548920814b237c00b8930810f24c43bb80bf11bd02161a6807e810712ec28f891710f624ca03fc141041a0354070407383c201fc39d810900fe1cec05c81e100e6020c2f685f10b0e16243a98541010a343c05d8126810b0784041807f0e7617b42f885890ea601cc05c80d70f9d020e3d181e100fe1cec4be875300e602e406b91050f7101ce03f873b03c2021c03f873b0d6602e40f08073010617b43a885f10496161c40185890ea5020e03f873b03c217dc3ed80850106378411981e11a1e205a043cd8110150206229857f0b3901fe35d80b900fe04c4040885103ce20b405f8868810304c43668083010e3e44052808110f202e425286bb0355020604380830d9a3e4435d86730172020442987eb22863e8c41383510f11029604380830d9a3e4409886bb017201fc2f4853b01e6005c8b480a481e702e43f58853228603ca052c0bf02020292098c7c70f861edc04380830d9a3e443e586bb0ce602e404091431f461ef441c87788173225c05c873b0ce601cc3e9888d1f2a1e4c00b885c8173078449b85f680e707840398197208e1eac0f08073032e411c2f885890ea61e7c49b85870172020c042912f046637840f089370a82161c05d912f02fe1e948cd8131132639f20cbc1e1032e17b42f5875303d61f6c982815483d7)) (q (ReplayFast.packedGroup 6 0x12c00383f504fe3fb46718d652226031c28581292692000c1a382ff1f1200044798045085a00942218996808b3cec76f92c0804b018c02283f5087e0764109811907be342464e813102c602aa003c0590096032406e85b7004a019403485e90a76359444482e50542076c308850b22ce17f40ab8ef3097e179c09181bf000e39f413f40698006016402585b7004a00f4032c0dd09ba0a5c3ff8c8d218a460c3b0402580b2012c2db80d90006270c28580250bfa019405391750381019628584ab00b2012c21480650a76359444480f304421ec43908f8900d1019653680591526000c6e28a251482292452e9195195628d2012c0c901ba016402584ab0b6e03640018611004a1d5417280750a1e35945498dc514d90166032800300b21b6401e806506063f2c18783a300060184130812120124a0a030c53b0bd20c0c152837323da05f4187924123ba142c6cb88550102037c04e91712519016600f8071000604243a286d50e7601640728a5d16561aa45608e5d111e397a02cc071016a289403281090e76016403040b5800601c405a82330a164654094809f06f2029c5c3876e818f16d415540b582121cec354814d02121cec3548e5d04c6290418d8379014e06aa038c1090e761aa40388233003e077a038c07104c22ad48ec8914803314ac00c8f4680e3042439d86a9155e2c7472e823304c22d7a032c065000601c402a8137099501c602a81090e761aa400b807104c1027e001803c80e308cc0aa8e5d164501ae03e89e30be6259c57a89d9027217ac0d64057954e2a1c6ea8a9680a3430c517404b800601aa01fca1f0be628c200cc4ad0de1003e2b8913a8013002430c85af0c220e54001800f040e07bc47b810a801f16bc844800e801300240018b708013000c00480c901fe081c08280f9003244ec6b28cb5069200fc066865b1fd9006600480f9020a081c00c803f86ea0b0c39980570a190066004810501fe032c29d85e9000600641ca8399077a09b41e0860d007e033464b81870bca13c4672403f8a7617a44c592690bce13c40fe4019803e0024103902f000604141a4865b129e147c06a4009a692003a001c055000611140044003807e04941cd800300a2398c11983c5077e0df406383750096006409481b7013e05b40cd8e51002500660018125007e0bf4028866d003224dc2fb873b0d5208cc0b8404b80aa049401f80030c320bf4028866d003224dc1cd8e63078a0efc063804b190201c405a87cd0a960472038c03f024a0e7403880030c3203dc2f685430f02165c40a40f7800601c40638125007e0bf4028866d003224dc2fb873b0d5208cc07b4051824a01c4063803f00060e7402a83752066205409f82611b36014413f8d0f078a0efc29281410bee1cec3548e6719ee00a2028c0550802098201fc125018e0154001873306ea00fc13082bb058611d402840f781ee24dc0aa91cf06b6246207bc9370bee1cec3548170807f01c430c800306ea062c02a800304760dd48288125073a0e6c06387330c320f0401f81b3040e05a497888e31ac61da201fc05500061ccc025803f196215340f4850c807f031c092800300aa08ec1ba839d073600fc93a82bf1b621e9a01fc6190096031c640812503de000c02a8233073a0e6c03887330bd236c4342803f0f4e4bc428780f7234e143488b840108f10496038805500061ccc09283491db500fe0f3803f0bed049600182fd05f6186430881e100aa01c49808a9f0249031e5048071803e0152032c07102a9000e02a81c31b36000c49b816e8023471c5744003800601549a48010800701549a481c31b3617a4025861900060dbc1ca8d570c2205d46de83690bca05fc007898b0cb239fc2a784b308f1000e02a886d00aa019400185ed0bd628da001c6190006184c1be81c300aa012c29d806503d2366c1198023018e289c2f887390d6226dc50b85ef1431031e2f98a2d14620d644a2400380aa000c2f4926a8007015429d81c31b3604740f98c97055a4d2400784bf0192031c42780310aa2014c258842d069222b40018cef19e2442467a41f380aa14ec2f48f8b0bcd070e02581c300aa09843158dfb13fe29520f4c5870d3507060de906f0381079e6e1852c83cb20540f0c613095218420efcab51cba2c820e1c689017206a41a4417787d232b2036ce5d21862bba025c51f0cd218640bb81c303c2031c036804b02ee070c37981e10716081c063905f06ee205404d81b103bd0786379905f1069070e30c866902ee184c1ce806d132208cc0258f1f034b2ad48618af882ef19a40d2817700962dba0bbc6190a0e36cc35a85dd02ee13fc30991a710220bf47e183d122c106960258a728343287472e8a3a82df1c740aa404b8bd21864299816f0ee619a428f84bb034219a430c853913aa015c30c8f9f073a23dc334906d202e3e2402540578c323e7c1cd84bb0a3e23dc33487730bd2069c54f81a10a7641b42de841900ad06860c385e90aa2179c34f8a90830f17a42a58d7316a105be13084010bd20984283861920c2366c2ac85570bc2147c5144159a39e3974573414d834a034a074c14d138d024e35480e90e0219cc049896515d2362453d40939cba2a044a88a830126441a09bc1370a720c3c9ab85e9023e187209ac53b026903965a285e900fa20fc5508b47167a291429d801722d2) (ReplayFast.packedGroup 6 0x3c020833b079a004c008855b09ae13542228bc9176e2ecc5e18bbf0922018c16a843f08262f1c025c6eb01f50106009800f003200442ed83bf00822ef426b84450b010106009800f0022176c26b858100320efc00984d518a6135c62683c517fa03ac008855b087210fc6258c510a520102009c00f003600642ef8e79067d003e00d80190022003c00940458106065473981088027006c125832300320ebc17885e9008a0efc1e68333009631746048bf90392013c0418013032a054c0848e330e8219f434a828912c2471c48d404f8bfe18042fc816502c22f2c79a84688097006c022826301060ccc00885e90bb63ecc5c4841b241a04cc88184a914ea004400d85e90836098c5c48fb3206a00642ef8601102a14846998b3715ca2e6a022c011003600642ff85e90bb618042fc8c55206a098c66c82fd1f662e2420d920d010604cc0e6814123660e5c10b80af0f9207144bf40438bb6161c827401b80321eec008803f05f60bf42fc8cc4803300642f4801b0086000c589401b803200fc3008e87068e00442ed85dd05be3cfc76a8583263218348278b510036057a021c019007e18041a380110bf2312430992b31daa160c000832509aa2fd201fc5e90063000c53a40198bbe006416f82dd2505006673780111e7e3b5488d855b08360d349ae8bd517fa314462684852212053c2098c4b17ea1b8c0ad864124a643b49b240118bd2164c2f492e5003231541df85f9260200640018cd918aa0efc00885f903c900662f492e5069a3152008c5e90bb6023404785a31131001e07382f880070154018803f000e000c0088019009203944fd899b170a16342f585d0803300440018043000e00fc00c8347238e25ac4d68987127a18bc037897b129609b413582290ba900660218011000e011400c91c712f5006608487450daa1d0c38f873b0d9a1c0435487390022000c0218007007e397472f92b1046604ec09689ad1352261c3c7893d132217ac11a80971cc242cc32681c90702269425c91070032188428883e30181011600186d90079010e0018007002200fc4e88595154e32bc56d4011803e000c29d803f000e010c1a3886d196a00041198011009e012c0228051061607a48c7404f868e000403580e880231c34861801112c9012e003803f10da08cc0258e5d21860c2c354918f0d9e24fc07088b913b9012e29d811f0006001c01f8043196a0d1c000806310da08cc9a485e901a6274c2fb873b0e861d1438f86d5009629fc080809280970cac8dd81f71269010e02182a51aca16d4003800326920c5409a8f1923ce00fc64c853b03760d1c43681e9000208cc02740438a764d242f480431e32012c05d812a8097161c021803f04de000c29d800701e608cc1a380010096013e02285f301324792025c53b01e635949a485e9000e251c09a807b06e2143430286090c0e0da48cc8c788087001c001829d007e09bc9a4853b01e608cc0218587068e17dc000873b0d5201142f98099064101165138a1704a626da021c5e9017602f42a8403f80aa00fc2d78b06807f0154018c01f009500be285809d22e206f2012c0a30a1605e40be818101160dcc02d897113da11f48b8880519923f2c1d287b30bc60a4a010c50b02fa022c1b981a3054a0d8c0bb8030800f0164003802506e6012c001803d05fe17a49a4802f0abe0bbc01f9083004205f40bc804303460a941b08e7d1a41010e2858407014605ca010c04b1072000c01e8373008600846ae4043800600f4025853b1b8203ca01fc00300b2001c012803d04c208cc025802f0b0e049a017d3490a7617a41b98f2f225e02ec4c592691f1239f4561836b23a616d40d1866a804b0dcc025818f00061a4c1a8829d01ae00541b682c1201e164c505834724be1dc43d691371a9e335400082cf04323bbc650804d035e068c0c2401586e6022404d80a103f605f40bc80c2800f00bc1bc8059000e142400a8043004a012c54985192241009602c804b000e010c28486b5004a000c00a85f50e761aa401f8045009e16dc0d282330582026c372404f9af2185c2cf8ac30bc2013c3648fd6808b35e42848599052e0a6c30b8767075a078c0ee844c807f012c28486b500061404923817b0bc212642ce85a319920a3402b806d007e470a021c51f000d00fe1198129071100be00a809e804b0164003864d009500560038059009614ec012801508b2325c32c4015800e0164025853b004a098464b845b000617a400a8c991b4d00567c48721047e0c6402985e709ea13ec0108014804b012c29d8017023e098411d851f09e5001e00180590096001c0128055002e0984017834704ce08cc0008147007e010c2fb85f51962274c2e783f51afd010e39c86b100862a3c0748a7f156e4b9c4e440438e761aa40ac403f963a2c0c8248aae804b000c01e8059009614ec2f48007004a161c6878cb11fda495434d89fe804b016402585f70e761aa43808043004a3cbc89783f504660114883803e80871cec38086a900b2012c29d8049029a08cc2ab83f514c500962fb87450daa1ce4358800300b2009403e803f147a28c450f85ed02d637543a8832b00860faa012c5f7004a008a022c23303fe2882012c7430e3e1cec36687010d520164025853b0972441c81f83f504fe08cc64b81a1089207c47c8850f0a2614440b6811100b2))) (q (q (ReplayFast.packedGroup 6 0x170c6188c33002615bc1618c291ea218cc3708ea30cba30ac9968c26805b00440038019004e00e42ad93331c3e18cc79340278ab6001c0028bb51816305c1c885cb0b86305460d856f1839006600c8027176a09dc605402784fa019a00cc00f177630341398c20802717a44df4011800a003c2f4859325ca31142e48c70800f003c2f48601000e164c9729015179631140088c1b057609f44df4011801e17a4300821f009d001e0098011000a00d4008803b005a004c00280190bd209042ad80070ae231c46338c1b04fa49ba003c5e9007a0ebc120855b000e170c60e827d00723f84634400798e6319460b82cd04fa00e401386330c761b8435292cd000e31ac9968bd8803317a401d802d0482004c2ad8005088e15c400c804118c9006600c855b0b8631a46318c1d0cba3b0c013403b8026004400285730af631c42e18c76805b004c0088005005a00d65e58571179a170c5e3402d80260044002802d18ca319c2b885c318d100b600980110ab600140078601007615c46388447005a0b0c60d932d0072009c01a8c6c8077004c2ad80050bd200fc020804518c600ec32e86e30dd6190431e8f59004e2f740e38c1c808b170c0094041801e4d046398c5f059a04546288349065e0ccc62d81d317ed00fe0078601005a0b0c996803f182e31ac01c8aad004d00fe2e18c1d18de00e401380359d863a8a009c0110ab600140078601188a310c5dd85730ae203bc61f8c47002601045e9803f05764b0c61c805d066630ec5f982d903a604543a58035187901060078c43002617a43008091058600c2009c00f0bd200b432881c7187a00cc0e58bd28023003c0088bbb000a310c2c3855b0b7e311c2bd8c3f088e003c0168c0d00260a0201ad32d1881004e242933e8023161c2ad8005002217042e58c730af631942238013005b016c32840138506003c9a085e90c02305c01c8f7f18d64cb41618034802300142e58bc6800b004c81a8005001e18042138011005a010424e82eb007e0b0c15d80fd01be177454c92c28083109c00985870bd2176c020402d884e004c2c385e90bb600b4020c57d25c900b6213801105d600b2008c0130b0e17a42ed8010805b004c306849b206a17e43ce9301001e18042fc83d9002640d42c380050bb6037c07e82c301c5004e002800f0026109c219843f003231845e58c451836319c01386330dc23c74248849318ea183463b402784fa357a009c02d0026156c00785db0082109c219843f0b02319c8ea8c61188a0bac1ef827d01da3d44319863b0dc21a9420a92cd092231b463a808f0f3a009c6044041800a10fc60d40138bf2184c2ed85f90026023404780cf0b462392009c005001e004c00c933d18c22f2c6228c1b01da09f403b86350c8243445ed87b118da109c11c8c66804f003c6228ee518b9006600c8bc1008e2ed2009c41f086a00140078bcb188a306c62e8c6701da09f401c80130f3a270c03b84710c6a4bdc5ed4013979600e40078c4504fa0b2c2ff85e90c0217e460481c90026122c636932d07ce119c5ed9079016611a2009cbcb001e311407680130205001601380048037003c13d8279177500160028587003617a42ed804b0082011402985811f0601445ef4053a6360012022c01b000a012c02085870bd2176c02280551761010681a8587001e17a42ed85f925ca41a48ea8581008212747128265069a268c05880de808b003c0298c3d0506015c0228be680af161c2f485db00ab3e0c2c0931a80a70d240a482630106058c02a80530281015600785e917d22f8c7b786330dc244942ad92e480a7098c81a85870bfe17a42ed85df1f063f640c485810686045c0c1819f26c6127417683ab01bd012e98e8004808b058c0ca4005884e006c00785ff0c0217e4016843f188a3184633803b07be0114234800517f20144618804b0c6a3c9a028c00f0bd2180410f83332586013e4ba82408097003c62280ed18ce17fc2f48601186209dc5678c77009630dc784861f064604340dc927d246641a2025c197000630240b38082808b003c62280ed0bd23e0c0c4814118623f640c78f27021a18d430f8641186e025415b8bda800b003c62280ed02c6495c3198657000a0c8c0a8400598ce01040029135186100160b1800f188a03b492b86331a3631d432b810f04ee00147ad8c770c1a3172020c5db23aa1d3c2c0402d887e2f2a013c05b001e17a430082410f5a3dc420484710361006e00d843f18a9006e00785c71871006601d80391825004e2ff86010bf22f2c604816702ca11a403c8bf880231604972400f803200442ad85df00360c8c007801302b6010419d83cd009e014426b84d5087210fc01680eb004e07b46148c2f184e30b42488f650706059c5e8923117c100b602f8bfb18062ffc6038c0518020b540eb849101de4494375802c804f01442f480190036177c00780410676176c008801309ae161421f843905c213542c3804f00be0f340ad815d0ab60bc42ff86010bf2012c73182410e623f64029928d09023d7c68b8055004e2f840b3804480ab316c62b8c5922122f5a013c0eb00be0b5403980270c66390448f841302ce2fa2025cc0b183230546088c13182e124416a804b2249014e2f4885f102a0902028c00f002600442ed8050809f003c00980110bb6013c028c4d70b01013e00c801b0bbe) (ReplayFast.packedGroup 6 0x7402b8193009500760078d56802702a4038400180e6025414f8075006201ac00e80010c12182c6b28889054a0c14009400186e60a7c29d802124820d9c1b28fcb054a009c040855701be009404e800080430c54010802787fe101c3a44021862e0dcc14f853b0aae009c1b18020804f0dcc14f853b0aae142c1b4841d054a02343ec8dc104fd004e01e809506e60a7c1528fcb011a448c2cd86170c1e0e9c1ae85fb002600cc01787830056024c013841d0c4e1d5c13f8593088d00be22980df005e027408d81be804f36a401380ac807b025414f8087007a025414f930f1f9601842c893551005018604a83031f960a7c03580610021025604a801080e701cc0348022812f019c17b8046812b1a4c005409381b6032c068849e80b735f4126402b892e1e0a00ac091000e2c14049801500564b1a011c05b001e13fc01140938a06008a048c4590045023e22e8022811713bc01140738302008a034c5090045016e25d802280b34d2409a4005800a32d2021d349017d00d6034804502aa01cc00880bf00b614ec8b48043031e034c01a802300b206740414043808601140348017802e0042044c64d0045021e2d78c9a801f147c01140038006003a042c003010901fe001807e8107000c041407d8006067a03dc003162101e6001879a80ef000c5b8407580063d2a039c003101101c60018b6480db000c57e406b8006295a034c0031575019e0018b3e80cb000c5b640638006265202fc00313550176001894e80b7000c54e405980062b1a02bc00314c101560018a7080a7000c526405180062c92027c003148501360018b2c8097000c51c4047800627d2022c0031455010e00189628083000c4d0403f80062dd2005c00300862d6401f8b3b0172000c008804316b200fc59d8689006e22a41a4800b016d00fe001804316b218640aa8037136a2e3c0208003020e010c5ac803f16e9004600180108087000c0aa8043008e0e8c18781070cca05b401b89b5174e07dc5c7872b0cee1b4c022404780062e9c0018155006e26d458b8b8f110e1aa4367804591722852021c003174e000c59d8155006e26d40fb8b8f2562329c56286a9004605b436791210a3e40841da40378006073a016c6450045005627e80228023004401b8ade8023004400a8baa802300b40088baa805b29d4016889d010e2eaa016c02d007e2dc2016cadf166e1864011802d136204f45c4402d8c3200b2020c13d004500de59b830b12622e8c5d58b71006e26c46ca81f5025e008c18e850708b21ab433b80a5033100de5b88bab14ea2cdc1858931014e00dc5c49045207620740114037926204cc5c4402d805a2dc200aca75113a035c00a86d90d2e067c0c68b13068e01bc5074021804a00da008ca75002219345b8401193622b7c5c481390046004436c8193162500060008020807f00040d3403b800207aa01cc00101e900de00081a2806b00040804033800241f2016c0011b25009e0008ef2803b0004841401b8002418200cc0011b65004e00085e6802326c45aa8adf255a2cda007c4df01e1001e2838022800b064465e40018002180400285e9048201347b8822119b900160018001001e180477182c319b100060038005001e00442ad8027003200045dd8c3518424d0471e8e1f0c66003c2f48f5100ee30340198037226e050c5f140018032009c008855b000e001400785e90c02004c120913712ea0074109801b2682000461682c926621a2c70f86a10c660be41d7802c8003003c9a086010bd209044ba8213003a44dc2ad85ff0bf2172c00083af006a01dc01b814317c211a40ea83910ade2fa201ac6330c76387c352933105f20b1c60f4001801e18042f4824112ea084c00e91370ab600b43198e1f26620d34000402d80ee00dc0a193648037009c00786010bd2004c120897504260afc00c80110ab6001c0028bc7176e172c2e1933117962f34348856f0dd600d200cc0270022001c002800f0bd2180400c8241057e00b401c8bc7176e2ef45dc801b1796156c1a4832320f61a4437585c3179a15bc01a4039801e18042f4824112ea007415f87ad226e156c02f9341050609dc6168c310002307c01c81b5069a2f840b3816317f62fc421c842d078213546138c29184a30bc242865d03ae261201ccc310ab600e461393230c661b8432e841b185100e62f48423265a4db46148c2b014e3a8c0a286eb00722f82016c027001e001c0088005188630d46108c39003631140168439187900e631e9256805b156c007841b187e19743748e050ad5009e0038005001e009c1108e7f1ee200cc02d802d0072310c6108bd3187a006c7ac8c450dba10b461f4039805a009c1108f7100b600cc73f8007000a00e41418277185a2f446138c311eb21b742168c28807300140138e7f005a08847b8805b006600440038bc7176e2ebc5e0801b007100b60138e7f000a08847b8805b005900e62e18f5917962f3436e856f178500b62ff847f0bd227c2013c011000e003c009802700863112013c00f002630340038c21042a2eec01c80052682310c00c80110ab63d443198e1f04b24cd42b78fe1187d004e00380190022156c002800f0c02009c0168bc7176e172c2e1933317962f3434880130ade1bac161803597864b3432e8bc4805b00440038019004e156c002800f0c024d040168c2d0b96)) (q (ReplayFast.packedGroup 4 0x1c00780090045003630c8084801700740428689001a0d22001c00501060064001801306de1a246ab800b0a1e001c82086ff1bb23fa40b680c4802701fc00f834a8017186400d40038032020c0e8871b0266001400a8003002614b4356800b0a1e1c1481f802c802b020c00c8133000a0c2c5728e5f20761ab41fa870523b612dc00a81070042021200ac0070a76024413f801508fa0adc78c401981060014024805700320104008800b008601346ca80888033005c00240138266001419082330cb2002a004c76d0c25001603a8077007e01ac29d80050012014402c814b26960c54047805a8013019401a80710012019c04b8083026607e47de400980e200140358035003200240348062800b00fc03b8035004a018c002801300a10016035803f00ee1b6406b811300da0d1c002807d00de011a012c07100d600d404a8051061641140414009831e01dc01f853b023a04e4032803f001201dc04181f5003e0d2466f4021800e0062006c371061e00048e48fb9071e06a414c80210032355c64d86191422096c045803925ae15dc0064021871e3ee414a81a91a150076000802100760072010c107008a01ec02e803100d6008419082330cb1008602986a90d9e01e43c68082803b012c022801d00ba015c02a805300f2460200ec8ad008a) (ReplayFast.packedGroup 1 0x1a80830032000c0028017000204cc0028037009e397c356870520820222001c0110106006409980050006017c00580f100521a9c727800d027a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29260 : (runProg 6 (evenMask 217) (s29260,get4 s29260 0) p29260).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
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
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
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
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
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
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h76 h84 h90 h100 h107 h108 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u100 Z2270 100) 107) 108)
  have u112 := (R u108 (R u107 (R u100 Z2273 100) 107) 108)
  have u124 := (R u108 (R u107 (R u100 Z2276 100) 107) 108)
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
  have good : Claims4 f s29260 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4297 u53 53) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z782,(R (R (R Z5155 u84 84) u106 106) u124 124),Z782,Z782⟩,⟨(R u100 Z1750 100),Z6318,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4643 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z986,(R (R Z5317 u90 90) u106 106),Z986,Z986⟩,⟨Z1977,(R Z6738 u28 28),Z1977,Z1977⟩,Z3475⟩,⟨⟨(R u71 Z366 71),(R (R Z4816 u76 76) u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5467 u50 50) u106 106),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2345 u125 125),(R Z7217 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3708⟩,⟨⟨Z635,(R Z4981 u106 106),Z635,Z635⟩,⟨Z1555,(R (R (R Z5770 u53 53) u106 106) u112 112),Z1555,Z1555⟩,(R Z2663 u123 123),Z4064⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4356 u53 53),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),(R (R Z5200 u22 22) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6406,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,Z3321⟩,⟨⟨Z290,(R Z4696 u53 53),Z290,Z290⟩,⟨Z1062,(R (R Z5342 u90 90) u106 106),Z1062,Z1062⟩,⟨(R u71 Z2018 71),(R Z6846 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3547⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4866 u76 76) u106 106) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5536 u38 38) u50 50),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2440 107),Z7437,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3763⟩,⟨⟨Z679,(R (R Z5019 u106 106) u124 124),Z679,Z679⟩,⟨Z1591,(R (R Z5833 u53 53) u124 124),Z1591,Z1591⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4441 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5229 u22 22) u50 50),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z6510,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,Z3373⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4751 u22 22) u76 76) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1127 u118 118),(R (R (R Z5376 u50 50) u90 90) u106 106),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2126 121),Z6898,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3596⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z4919 u84 84) u124 124),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R Z1392 u123 123),(R Z5609 u106 106),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u121 Z2544 121),(R Z7590 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3862⟩,⟨⟨Z704,(R (R (R Z5071 u22 22) u84 84) u124 124),Z704,Z704⟩,⟨Z1638,Z5998,Z1638,Z1638⟩,(R u56 Z2885 56),(R Z4203 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4546 u38 38) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z954,(R (R (R Z5275 u22 22) u106 106) u124 124),Z954,Z954⟩,⟨Z1920,Z6622,Z1920,Z1920⟩,Z3430⟩,⟨⟨Z334,(R (R Z4784 u76 76) u90 90),Z334,Z334⟩,⟨(R u71 Z1165 71),(R (R Z5408 u53 53) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R u107 Z2241 107) u123 123),Z7082,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3642⟩,⟨⟨Z547,(R (R Z4948 u53 53) u90 90),Z547,Z547⟩,⟨Z1487,(R (R Z5712 u38 38) u106 106),Z1487,Z1487⟩,⟨Z2623,Z7713,Z2623,Z2623⟩,(R Z3990 u76 76)⟩,⟨⟨(R u71 Z742 71),(R (R Z5100 u84 84) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),Z6118,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2961 121),(R Z4259 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4308 u90 90) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z805 u76 76),(R (R Z5173 u84 84) u112 112),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1763 u106 106),Z6342,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u127 Z3246 127)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4655 u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z995 u28 28),(R Z5322 u90 90),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u7 Z1987 7),Z6795,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3500⟩,⟨⟨(R u71 Z370 71),(R (R Z4822 u53 53) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1239 57),(R Z5482 u50 50),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2384 126),(R Z7250 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3733⟩,⟨⟨Z649,Z4986,Z649,Z649⟩,⟨(R Z1575 u63 63),(R (R (R Z5777 u50 50) u106 106) u124 124),(R Z1575 u63 63),(R Z1575 u63 63)⟩,(R u56 Z2671 56),(R Z4079 u38 38)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4380 u38 38),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z851 65),(R (R (R Z5204 u22 22) u53 53) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1850 100),Z6422,(R u100 Z1850 100),(R u100 Z1850 100)⟩,Z3333⟩,⟨⟨Z294,(R (R Z4716 u53 53) u124 124),Z294,Z294⟩,⟨Z1072,(R Z5347 u90 90),Z1072,Z1072⟩,⟨(R u71 Z2023 71),Z6885,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3564⟩,⟨⟨Z440,(R (R Z4881 u76 76) u124 124),Z440,Z440⟩,⟨(R Z1364 u28 28),(R (R Z5544 u106 106) u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2463,Z7486,Z2463,Z2463⟩,Z3823⟩,⟨⟨Z685,(R (R Z5036 u50 50) u112 112),Z685,Z685⟩,⟨(R u127 Z1597 127),(R (R Z5855 u50 50) u124 124),(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R u56 Z2831 56),(R (R Z4162 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4451,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5241 u22 22) u50 50),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1871,(R Z6534 u28 28),Z1871,Z1871⟩,Z3380⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4758 u76 76) u84 84) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),(R (R Z5390 u90 90) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6926,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3611⟩,⟨⟨Z493,(R Z4929 u22 22),Z493,Z493⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R Z5615 u106 106) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2589,(R Z7595 u28 28),Z2589,Z2589⟩,Z3868⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5077 u38 38) u84 84) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1643,Z6018,Z1643,Z1643⟩,(R u56 (R u54 Z2894 54) 56),(R (R Z4216 u22 22) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4567 u50 50) u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z966 u84 84),(R (R Z5288 u22 22) u53 53),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1952,Z6650,Z1952,Z1952⟩,Z3445⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4789 u76 76) u90 90) u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),(R Z5421 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7105,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3649⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4956 u106 106),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1497 u125 125),(R (R Z5728 u38 38) u53 53),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2640,(R Z7739 u28 28),Z2640,Z2640⟩,(R Z4018 u76 76)⟩,⟨⟨(R u71 Z749 71),(R (R Z5120 u84 84) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),Z6142,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4270 u38 38) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4338,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R (R Z5183 u53 53) u84 84),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R (R Z1789 u36 36) u43 43),Z6366,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,⟨⟨Z247,(R (R Z4667 u112 112) u124 124),Z247,Z247⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R Z5330 u90 90) u106 106),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u7 Z1995 7),(R Z6808 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3506⟩,⟨⟨(R u1 Z392 1),(R (R Z4834 u53 53) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),(R Z5494 u50 50),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2403,(R Z7297 u28 28),Z2403,Z2403⟩,Z3741⟩,⟨⟨Z653,(R (R Z5006 u38 38) u50 50),Z653,Z653⟩,⟨Z1581,(R (R Z5817 u50 50) u112 112),Z1581,Z1581⟩,(R u100 Z2695 100),Z4103⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4394 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z859,(R (R Z5212 u22 22) u106 106),Z859,Z859⟩,⟨(R u100 Z1854 100),Z6442,(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z3341⟩,⟨⟨(R u7 Z305 7),(R Z4736 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1103,(R (R Z5365 u38 38) u90 90),Z1103,Z1103⟩,⟨(R u100 Z2057 100),Z6889,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z3572⟩,⟨⟨Z453,(R (R (R Z4892 u50 50) u76 76) u124 124),Z453,Z453⟩,⟨Z1373,(R Z5560 u50 50),Z1373,Z1373⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7512 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3833⟩,⟨⟨Z692,(R (R Z5045 u50 50) u124 124),Z692,Z692⟩,⟨Z1614,Z5958,Z1614,Z1614⟩,Z2863,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4515 u38 38) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z924,(R (R Z5260 u22 22) u38 38),Z924,Z924⟩,⟨Z1899,(R Z6550 u28 28),Z1899,Z1899⟩,Z3386⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4764 u53 53) u76 76) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),(R (R Z5395 u90 90) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6982 u28 28),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3616⟩,⟨⟨(R Z517 u43 43),(R Z4937 u90 90),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1461,(R Z5633 u112 112),Z1461,Z1461⟩,⟨(R Z2607 u118 118),(R Z7689 u28 28),(R Z2607 u118 118),(R Z2607 u118 118)⟩,(R Z3947 u112 112)⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5082 u50 50) u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1651,Z6050,Z1651,Z1651⟩,(R u57 Z2941 57),(R Z4235 u22 22)⟩⟩,⟨⟨⟨Z158,(R (R Z4581 u106 106) u124 124),Z158,Z158⟩,⟨Z971,(R (R (R Z5296 u22 22) u112 112) u124 124),Z971,Z971⟩,⟨Z1963,Z6682,Z1963,Z1963⟩,Z3451⟩,⟨⟨(R u7 Z342 7),(R (R Z4794 u76 76) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,(R Z5433 u106 106),Z1182,Z1182⟩,⟨Z2326,(R Z7130 u28 28),Z2326,Z2326⟩,Z3665⟩,⟨⟨Z615,Z4966,Z615,Z615⟩,⟨(R u126 Z1535 126),(R (R (R Z5741 u38 38) u50 50) u124 124),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2646,(R Z7757 u28 28),Z2646,Z2646⟩,(R (R Z4036 u53 53) u76 76)⟩,⟨⟨Z768,(R (R (R Z5142 u38 38) u50 50) u84 84),Z768,Z768⟩,⟨(R u65 Z1704 65),Z6182,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z4282 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4348 u50 50),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z823 1),(R (R Z5194 u22 22) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 (R u100 Z1796 100) 107),Z6390,(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4680 u50 50) u53 53),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1054,(R Z5335 u90 90),Z1054,Z1054⟩,⟨(R u71 Z2010 71),Z6837,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3519⟩,⟨⟨(R u65 Z421 65),(R (R Z4860 u76 76) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1282 u90 90),(R Z5511 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z7413 u28 28),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3757⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5014 u106 106) u112 112),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u127 Z1586 127),(R (R Z5824 u50 50) u53 53),(R u127 Z1586 127),(R u127 Z1586 127)⟩,Z2761,(R Z4116 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4414 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z887 u22 22) u50 50),(R (R Z5220 u22 22) u124 124),(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z6494 u28 28),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,Z3355⟩,⟨⟨(R u7 Z312 7),(R (R Z4745 u50 50) u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1114,(R (R (R Z5369 u38 38) u53 53) u90 90),Z1114,Z1114⟩,⟨(R u57 Z2089 57),Z6893,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3589⟩,⟨⟨Z459,(R (R Z4911 u84 84) u106 106),Z459,Z459⟩,⟨Z1384,(R Z5579 u124 124),Z1384,Z1384⟩,⟨(R u121 Z2535 121),(R Z7578 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3858⟩,⟨⟨Z700,(R (R Z5059 u22 22) u84 84),Z700,Z700⟩,⟨Z1633,Z5982,Z1633,Z1633⟩,(R u127 Z2868 127),(R Z4195 u22 22)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4532 u38 38) u50 50),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z940,(R (R Z5269 u22 22) u106 106),Z940,Z940⟩,⟨Z1905,Z6574,Z1905,Z1905⟩,Z3424⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4774 u22 22) u76 76) u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5401 u90 90) u112 112) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2226 107),Z7017,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3632⟩,⟨⟨(R u107 Z532 107),(R Z4944 u90 90),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5648 u53 53) u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2612 u118 118),(R Z7695 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R u71 Z733 71),(R Z5089 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1656,Z6082,Z1656,Z1656⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4248 u22 22) u124 124)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4627 u50 50),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z977,(R (R (R Z5308 u22 22) u53 53) u124 124),Z977,Z977⟩,⟨(R Z1973 u118 118),Z6713,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3458⟩,⟨⟨(R u71 Z362 71),(R (R Z4807 u50 50) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1203 u22 22),(R (R Z5458 u38 38) u50 50),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2336,(R Z7135 u28 28),Z2336,Z2336⟩,Z3691⟩,⟨⟨Z628,(R Z4972 u112 112),Z628,Z628⟩,⟨(R u126 Z1546 126),(R (R Z5762 u50 50) u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2655,(R Z4055 u22 22)⟩,⟨⟨Z777,(R (R (R Z5150 u84 84) u106 106) u112 112),Z777,Z777⟩,⟨(R (R (R Z1735 u36 36) u38 38) u50 50),Z6226,(R (R (R Z1735 u36 36) u38 38) u50 50),(R (R (R Z1735 u36 36) u38 38) u50 50)⟩,(R u126 Z3200 126),(R (R Z4291 u50 50) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4299 u53 53) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z783,(R (R Z5165 u84 84) u112 112),Z783,Z783⟩,⟨(R u100 Z1751 100),Z6322,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4644 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z989,(R Z5319 u90 90),Z989,Z989⟩,⟨(R u7 Z1981 7),(R Z6754 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3489⟩,⟨⟨(R u71 Z367 71),(R (R Z4819 u76 76) u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5468 u106 106),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2346 u125 125),(R Z7238 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3710⟩,⟨⟨Z644,Z4983,Z644,Z644⟩,⟨Z1556,(R (R (R Z5772 u106 106) u112 112) u124 124),Z1556,Z1556⟩,(R Z2664 u123 123),Z4066⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4363 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),(R (R (R Z5201 u22 22) u90 90) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1847 100),(R Z6410 u28 28),(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z3322⟩,⟨⟨Z291,(R Z4703 u124 124),Z291,Z291⟩,⟨Z1064,(R Z5344 u90 90),Z1064,Z1064⟩,⟨(R u71 Z2019 71),(R Z6847 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3548⟩,⟨⟨(R u65 Z430 65),(R (R Z4876 u76 76) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,(R (R Z5538 u38 38) u53 53),Z1341,Z1341⟩,⟨(R u127 Z2441 127),Z7442,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3764⟩,⟨⟨Z680,(R Z5029 u112 112),Z680,Z680⟩,⟨(R u127 Z1592 127),(R (R (R Z5841 u50 50) u112 112) u124 124),(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R (R Z2770 u118 118) u125 125),(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4442 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z913 u84 84),(R (R Z5233 u22 22) u124 124),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1863 100),Z6514,(R u100 Z1863 100),(R u100 Z1863 100)⟩,Z3375⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1128 u118 118),(R (R Z5377 u90 90) u106 106),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2128 121),Z6899,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3608⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z4921 u22 22) u90 90),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R Z1393 u123 123),(R (R Z5610 u106 106) u112 112),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u121 Z2548 121),(R Z7591 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3863⟩,⟨⟨Z705,(R (R Z5073 u84 84) u90 90),Z705,Z705⟩,⟨Z1639,Z6002,Z1639,Z1639⟩,(R u56 Z2888 56),(R (R Z4211 u22 22) u38 38)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4547 u38 38) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z958,(R (R Z5285 u22 22) u112 112),Z958,Z958⟩,⟨Z1921,Z6626,Z1921,Z1921⟩,Z3439⟩,⟨⟨(R u7 Z335 7),(R (R Z4785 u76 76) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),(R (R Z5410 u90 90) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2295,Z7084,Z2295,Z2295⟩,Z3644⟩,⟨⟨Z548,(R (R Z4950 u90 90) u124 124),Z548,Z548⟩,⟨Z1490,(R (R (R Z5713 u38 38) u53 53) u106 106),Z1490,Z1490⟩,⟨Z2632,Z7716,Z2632,Z2632⟩,(R Z3994 u76 76)⟩,⟨⟨(R u71 Z745 71),(R (R Z5105 u84 84) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1669 1),Z6126,(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R u121 Z2962 121),(R Z4260 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4315,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z806 u76 76) u112 112),(R (R Z5178 u50 50) u84 84),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1765,Z6350,Z1765,Z1765⟩,(R u127 Z3247 127)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4658 u53 53) u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z996 u28 28),(R (R Z5323 u53 53) u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u7 Z1990 7),(R Z6796 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3501⟩,⟨⟨Z386,(R (R Z4824 u76 76) u124 124),Z386,Z386⟩,⟨(R u57 Z1242 57),Z5483,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2394 126),(R Z7252 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3735⟩,⟨⟨Z650,(R Z4987 u53 53),Z650,Z650⟩,⟨(R Z1578 u63 63),(R (R Z5779 u53 53) u106 106),(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R u56 Z2673 56),(R Z4082 u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4382 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z853 65),(R (R (R Z5206 u22 22) u90 90) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1851 100),Z6426,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z3335⟩,⟨⟨Z295,(R (R Z4733 u76 76) u84 84),Z295,Z295⟩,⟨Z1073,(R (R Z5348 u53 53) u90 90),Z1073,Z1073⟩,⟨Z2030,Z6886,Z2030,Z2030⟩,Z3566⟩,⟨⟨Z447,(R (R (R Z4885 u53 53) u76 76) u112 112),Z447,Z447⟩,⟨(R Z1365 u28 28),(R (R Z5545 u50 50) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7490,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3824⟩,⟨⟨Z687,(R (R Z5040 u112 112) u124 124),Z687,Z687⟩,⟨(R u127 Z1598 127),(R (R (R Z5858 u50 50) u53 53) u124 124),(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R u56 Z2832 56),(R (R Z4167 u50 50) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4455 u53 53),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,(R (R Z5243 u22 22) u53 53),Z917,Z917⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z6538 u28 28),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,Z3382⟩,⟨⟨(R u71 Z322 71),(R (R Z4760 u76 76) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),(R (R Z5391 u50 50) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6936 u28 28),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3613⟩,⟨⟨Z499,(R (R Z4931 u22 22) u50 50),Z499,Z499⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5625 u112 112),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2590,(R Z7596 u28 28),Z2590,Z2590⟩,Z3875⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5078 u84 84) u90 90) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1646,Z6022,Z1646,Z1646⟩,(R u56 Z2897 56),(R Z4223 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4570 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z967 u84 84),(R (R Z5290 u22 22) u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1954,Z6654,Z1954,Z1954⟩,Z3446⟩,⟨⟨(R u7 Z339 7),(R (R Z4791 u76 76) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),Z5423,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7118 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3651⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4960 u50 50),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1498 u125 125),(R (R Z5730 u38 38) u124 124),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2642,(R Z7746 u28 28),Z2642,Z2642⟩,(R (R Z4022 u76 76) u112 112)⟩,⟨⟨(R u71 Z751 71),(R Z5122 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),Z6150,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z3020 57),(R (R Z4271 u38 38) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4339,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z811,(R (R Z5185 u84 84) u124 124),Z811,Z811⟩,⟨(R (R Z1790 u36 36) u43 43),Z6370,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩,⟨⟨(R Z268 u22 22),(R Z4675 u50 50),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1049 u53 53),(R Z5332 u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1996 7),Z6816,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3510⟩,⟨⟨(R u1 Z398 1),(R (R Z4836 u76 76) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),(R (R Z5497 u50 50) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2405,(R Z7322 u28 28),Z2405,Z2405⟩,Z3750⟩,⟨⟨Z654,(R (R Z5008 u38 38) u53 53),Z654,Z654⟩,⟨Z1582,(R Z5818 u112 112),Z1582,Z1582⟩,(R (R (R Z2714 u84 84) u120 120) u124 124),(R Z4107 u53 53)⟩⟩,⟨⟨⟨Z35,(R Z4399 u50 50),Z35,Z35⟩,⟨Z864,(R Z5214 u22 22),Z864,Z864⟩,⟨(R u108 (R u100 Z1855 100) 108),Z6446,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,Z3351⟩,⟨⟨(R u7 Z306 7),(R Z4737 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1105,(R (R (R Z5366 u38 38) u90 90) u112 112),Z1105,Z1105⟩,⟨(R u100 Z2069 100),Z6890,(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3574⟩,⟨⟨Z456,(R (R (R Z4899 u53 53) u76 76) u124 124),Z456,Z456⟩,⟨Z1375,(R Z5564 u124 124),Z1375,Z1375⟩,⟨Z2507,Z7520,Z2507,Z2507⟩,Z3835⟩,⟨⟨Z693,(R Z5049 u124 124),Z693,Z693⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5970,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2864,(R (R Z4176 u53 53) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4523 u38 38),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z926,(R (R (R Z5262 u22 22) u38 38) u50 50),Z926,Z926⟩,⟨Z1900,(R Z6558 u28 28),Z1900,Z1900⟩,Z3388⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4766 u76 76) u84 84) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5397 u50 50) u90 90) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6990,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3618⟩,⟨⟨(R Z518 u43 43),(R Z4938 u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5636 u112 112) u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2608 u118 118),(R Z7690 u28 28),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3955⟩,⟨⟨(R u7 Z722 7),(R (R Z5083 u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1652,Z6058,Z1652,Z1652⟩,(R u57 Z2945 57),(R (R Z4239 u22 22) u53 53)⟩⟩,⟨⟨⟨Z162,(R (R Z4582 u106 106) u124 124),Z162,Z162⟩,⟨Z973,(R (R (R Z5299 u22 22) u50 50) u53 53),Z973,Z973⟩,⟨Z1965,Z6686,Z1965,Z1965⟩,Z3452⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4795 u53 53) u76 76) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u56 Z1189 56),(R Z5436 u112 112),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2330,(R Z7131 u28 28),Z2330,Z2330⟩,Z3670⟩,⟨⟨Z620,(R Z4968 u38 38),Z620,Z620⟩,⟨(R u126 Z1536 126),(R (R Z5745 u38 38) u124 124),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2649,(R Z7761 u28 28),Z2649,Z2649⟩,(R (R Z4042 u76 76) u124 124)⟩,⟨⟨Z770,(R (R (R Z5144 u38 38) u53 53) u84 84),Z770,Z770⟩,⟨Z1706,Z6190,Z1706,Z1706⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4283 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4351,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z825 1),(R (R Z5195 u22 22) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u107 (R u100 Z1799 100) 107),Z6394,(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,Z3317⟩,⟨⟨Z287,(R (R Z4687 u50 50) u124 124),Z287,Z287⟩,⟨Z1056,(R (R Z5336 u53 53) u90 90),Z1056,Z1056⟩,⟨(R u71 Z2012 71),Z6838,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3521⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4862 u50 50) u76 76) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5519 u124 124),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2427 u43 43) u63 63),Z7418,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3759⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5015 u50 50) u106 106),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u127 Z1588 127),(R (R Z5826 u50 50) u124 124),(R u127 Z1588 127),(R u127 Z1588 127)⟩,Z2764,(R (R Z4124 u22 22) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4415 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z897,(R (R Z5224 u22 22) u38 38),Z897,Z897⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6498,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,Z3357⟩,⟨⟨(R u7 Z314 7),(R Z4746 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1124 u118 118),(R (R (R Z5371 u38 38) u90 90) u124 124),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6894,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3591⟩,⟨⟨Z460,(R Z4913 u84 84),Z460,Z460⟩,⟨(R Z1389 u123 123),(R (R Z5582 u53 53) u124 124),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u121 Z2538 121),Z7586,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3859⟩,⟨⟨Z701,(R (R (R Z5062 u22 22) u38 38) u84 84),Z701,Z701⟩,⟨Z1634,Z5986,Z1634,Z1634⟩,(R u127 Z2869 127),(R Z4196 u22 22)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4535 u38 38),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z941,(R (R (R Z5270 u22 22) u106 106) u112 112),Z941,Z941⟩,⟨Z1911,Z6582,Z1911,Z1911⟩,Z3425⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4778 u22 22) u50 50) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),(R (R Z5403 u50 50) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2228 107),(R Z7043 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3633⟩,⟨⟨(R u107 Z535 107),(R (R Z4945 u90 90) u112 112),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1475,(R (R Z5709 u38 38) u106 106),Z1475,Z1475⟩,⟨Z2613,Z7703,Z2613,Z2613⟩,(R (R Z3985 u76 76) u90 90)⟩,⟨⟨(R u71 Z736 71),(R (R Z5092 u84 84) u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1658,Z6094,Z1658,Z1658⟩,(R u121 Z2951 121),(R Z4255 u90 90)⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4631,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z980,(R Z5313 u90 90),Z980,Z980⟩,⟨(R Z1974 u118 118),Z6734,(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3469⟩,⟨⟨(R u71 Z363 71),(R (R Z4809 u53 53) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1210,(R (R Z5460 u38 38) u53 53),Z1210,Z1210⟩,⟨Z2339,(R Z7136 u28 28),Z2339,Z2339⟩,Z3692⟩,⟨⟨Z629,(R Z4973 u50 50),Z629,Z629⟩,⟨(R Z1547 u90 90),(R (R Z5766 u106 106) u124 124),(R Z1547 u90 90),(R Z1547 u90 90)⟩,Z2658,(R Z4058 u90 90)⟩,⟨⟨Z778,(R (R (R Z5151 u50 50) u84 84) u106 106),Z778,Z778⟩,⟨(R u100 Z1739 100),Z6298,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u126 Z3202 126),(R (R Z4292 u50 50) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4306 u90 90) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z787,(R Z5167 u84 84),Z787,Z787⟩,⟨(R u100 Z1754 100),Z6330,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4650 u50 50) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z992 u28 28),(R (R Z5320 u90 90) u112 112),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1984 7),(R Z6783 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3491⟩,⟨⟨(R u71 Z368 71),(R (R Z4820 u50 50) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5469 u53 53) u106 106),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2347 u125 125),Z7241,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3713⟩,⟨⟨Z646,(R Z4984 u112 112),Z646,Z646⟩,⟨Z1564,(R (R Z5774 u50 50) u106 106),Z1564,Z1564⟩,(R Z2665 u123 123),Z4067⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4371,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z847 65),(R (R (R Z5202 u22 22) u50 50) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1848 100),Z6414,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z3326⟩,⟨⟨Z292,(R Z4704 u124 124),Z292,Z292⟩,⟨Z1067,(R (R Z5345 u90 90) u112 112),Z1067,Z1067⟩,⟨(R u71 Z2021 71),Z6854,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3550⟩,⟨⟨(R u65 Z431 65),(R (R Z4877 u50 50) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,(R (R Z5540 u38 38) u124 124),Z1358,Z1358⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z7451 u28 28),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3789⟩,⟨⟨Z682,(R Z5030 u50 50),Z682,Z682⟩,⟨(R u127 Z1594 127),(R (R Z5845 u112 112) u124 124),(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R Z2771 u125 125),(R Z4135 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4444 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5237 u22 22) u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6526,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,Z3376⟩,⟨⟨(R u71 Z319 71),(R (R Z4754 u76 76) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1129,(R (R (R Z5378 u53 53) u90 90) u106 106),Z1129,Z1129⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6900,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3609⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4922 u22 22),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5611 u50 50) u106 106),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2550 121),(R Z7592 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3864⟩,⟨⟨(R u7 Z707 7),(R (R Z5074 u84 84) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1640,Z6006,Z1640,Z1640⟩,(R u56 (R u54 Z2890 54) 56),(R (R Z4212 u22 22) u38 38)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4562 u106 106) u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z961,(R (R Z5286 u22 22) u50 50),Z961,Z961⟩,⟨Z1923,Z6634,Z1923,Z1923⟩,Z3441⟩,⟨⟨(R u7 Z336 7),(R (R Z4786 u76 76) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5413 u53 53) u90 90) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2310,Z7096,Z2310,Z2310⟩,Z3645⟩,⟨⟨Z551,Z4952,Z551,Z551⟩,⟨(R Z1495 u125 125),(R (R (R Z5715 u38 38) u106 106) u124 124),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2634,Z7717,Z2634,Z2634⟩,(R (R Z4006 u38 38) u76 76)⟩,⟨⟨(R u71 Z746 71),(R (R Z5113 u84 84) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),(R Z6130 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2963 121),(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4319,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z807 u76 76) u112 112),(R (R (R Z5179 u50 50) u53 53) u84 84),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨(R (R Z1787 u36 36) u43 43),Z6358,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4659 u53 53) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,(R Z5327 u90 90),Z1023,Z1023⟩,⟨(R u7 Z1992 7),Z6804,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3503⟩,⟨⟨Z387,(R (R Z4828 u76 76) u106 106),Z387,Z387⟩,⟨(R u57 Z1248 57),(R Z5484 u53 53),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z7255 u28 28),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3737⟩,⟨⟨Z651,(R Z4989 u124 124),Z651,Z651⟩,⟨(R Z1579 u63 63),(R (R Z5781 u106 106) u124 124),(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2675,(R Z4084 u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4383 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),(R Z5208 u22 22),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6430,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,Z3337⟩,⟨⟨Z296,(R (R Z4734 u22 22) u76 76),Z296,Z296⟩,⟨Z1074,(R (R Z5350 u90 90) u124 124),Z1074,Z1074⟩,⟨(R u56 Z2038 56),Z6887,(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3569⟩,⟨⟨Z450,(R (R (R Z4887 u76 76) u112 112) u124 124),Z450,Z450⟩,⟨Z1369,(R (R Z5549 u106 106) u124 124),Z1369,Z1369⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7491 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3829⟩,⟨⟨Z689,(R Z5042 u50 50),Z689,Z689⟩,⟨Z1600,(R (R Z5864 u53 53) u124 124),Z1600,Z1600⟩,(R (R Z2851 u53 53) u63 63),(R (R Z4168 u50 50) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4463 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z919,(R (R Z5245 u22 22) u124 124),Z919,Z919⟩,⟨(R (R Z1895 u38 38) u53 53),(R Z6542 u28 28),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,Z3384⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4762 u50 50) u76 76) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),(R Z5392 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z6961 u28 28),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3614⟩,⟨⟨Z514,(R (R Z4933 u22 22) u53 53),Z514,Z514⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R Z5626 u50 50),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2596,Z7603,Z2596,Z2596⟩,Z3881⟩,⟨⟨(R u7 Z716 7),(R (R Z5080 u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1649,Z6026,Z1649,Z1649⟩,(R (R u56 Z2903 56) u64 64),(R Z4224 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4571 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z968 u84 84),(R (R (R Z5292 u22 22) u50 50) u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1957,Z6666,Z1957,Z1957⟩,Z3447⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4792 u76 76) u90 90) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),(R Z5424 u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7128 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3661⟩,⟨⟨Z599,Z4961,Z599,Z599⟩,⟨(R Z1499 u125 125),(R (R (R Z5736 u38 38) u112 112) u124 124),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2643,(R Z7752 u28 28),Z2643,Z2643⟩,(R (R Z4026 u50 50) u76 76)⟩,⟨⟨Z754,(R (R (R Z5138 u38 38) u84 84) u106 106),Z754,Z754⟩,⟨(R u65 Z1698 65),Z6162,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z3022 57),(R (R Z4274 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4342 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R (R (R Z5188 u53 53) u84 84) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1791 u43 43),Z6374,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R Z269 u38 38),(R Z4676 u50 50),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1051,(R (R Z5333 u90 90) u112 112),Z1051,Z1051⟩,⟨(R u7 Z1997 7),(R Z6829 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3512⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4853 u38 38) u50 50) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R Z5501 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2423 u43 43),(R Z7360 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3754⟩,⟨⟨Z657,(R (R Z5010 u38 38) u124 124),Z657,Z657⟩,⟨(R u127 Z1583 127),(R (R Z5819 u53 53) u112 112),(R u127 Z1583 127),(R u127 Z1583 127)⟩,Z2757,(R Z4114 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4403,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z866,(R (R Z5216 u22 22) u50 50),Z866,Z866⟩,⟨(R u100 Z1856 100),Z6450,(R u100 Z1856 100),(R u100 Z1856 100)⟩,Z3352⟩,⟨⟨(R u7 Z308 7),(R Z4738 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1107,(R (R (R Z5367 u38 38) u50 50) u90 90),Z1107,Z1107⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z6891 u28 28),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3575⟩,⟨⟨Z457,(R (R Z4905 u84 84) u90 90),Z457,Z457⟩,⟨Z1379,(R (R Z5570 u112 112) u124 124),Z1379,Z1379⟩,⟨(R u57 Z2521 57),(R Z7529 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3840⟩,⟨⟨Z696,(R (R Z5052 u53 53) u124 124),Z696,Z696⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5974,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u127 Z2865 127),(R (R Z4182 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4526 u38 38) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z935,(R (R (R Z5264 u22 22) u38 38) u53 53),Z935,Z935⟩,⟨Z1902,(R Z6562 u28 28),Z1902,Z1902⟩,Z3390⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4768 u22 22) u76 76) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),(R (R Z5398 u90 90) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6999 u28 28),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3619⟩,⟨⟨(R Z519 u43 43),(R Z4939 u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5641 u50 50) u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2610,(R Z7692 u28 28),Z2610,Z2610⟩,(R Z3974 u76 76)⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5084 u53 53) u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1654,(R Z6062 u28 28),Z1654,Z1654⟩,(R u57 Z2946 57),(R (R Z4240 u22 22) u53 53)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4583 u106 106) u124 124),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z974,(R (R (R Z5301 u22 22) u50 50) u124 124),Z974,Z974⟩,⟨Z1968,Z6702,Z1968,Z1968⟩,Z3454⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4797 u76 76) u90 90) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u56 Z1191 56),Z5438,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2332,(R Z7132 u28 28),Z2332,Z2332⟩,Z3689⟩,⟨⟨Z621,(R Z4969 u106 106),Z621,Z621⟩,⟨(R u126 Z1541 126),(R (R (R Z5748 u38 38) u53 53) u124 124),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2651,(R Z7766 u28 28),Z2651,Z2651⟩,(R (R Z4043 u76 76) u124 124)⟩,⟨⟨Z771,(R (R (R Z5146 u38 38) u84 84) u124 124),Z771,Z771⟩,⟨Z1712,(R Z6194 u28 28),Z1712,Z1712⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z4286 u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4352,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z827 1),(R (R (R Z5197 u22 22) u38 38) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u107 Z1808 107),Z6398,(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z3318⟩,⟨⟨Z288,(R (R Z4688 u50 50) u124 124),Z288,Z288⟩,⟨Z1058,(R (R Z5338 u90 90) u124 124),Z1058,Z1058⟩,⟨(R u71 Z2013 71),(R Z6841 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3524⟩,⟨⟨(R u65 Z424 65),(R (R Z4863 u76 76) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5532 u38 38) u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2438 107),Z7421,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3760⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5016 u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u127 Z1589 127),(R Z5828 u53 53),(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4427 u38 38),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z909,(R (R Z5225 u22 22) u106 106),Z909,Z909⟩,⟨(R u100 Z1860 100),Z6502,(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z3359⟩,⟨⟨(R u7 Z315 7),(R (R Z4747 u53 53) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1125 u118 118),(R (R Z5374 u90 90) u106 106),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6895,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3593⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4915 u50 50) u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1390 u123 123),(R (R Z5598 u38 38) u106 106),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u121 Z2541 121),(R Z7588 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3860⟩,⟨⟨Z702,(R (R Z5065 u22 22) u84 84),Z702,Z702⟩,⟨Z1635,(R Z5990 u28 28),Z1635,Z1635⟩,(R Z2874 u120 120),(R Z4199 u22 22)⟩⟩,⟨⟨⟨Z88,(R (R Z4539 u38 38) u53 53),Z88,Z88⟩,⟨Z942,(R (R (R Z5271 u22 22) u50 50) u106 106),Z942,Z942⟩,⟨Z1914,Z6594,Z1914,Z1914⟩,Z3427⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4780 u22 22) u53 53) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5404 u50 50) u53 53) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2230 107),(R Z7058 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3635⟩,⟨⟨(R u107 Z538 107),(R (R Z4946 u50 50) u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1484,(R (R (R Z5710 u38 38) u106 106) u112 112),Z1484,Z1484⟩,⟨Z2619,Z7705,Z2619,Z2619⟩,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨(R u71 Z739 71),(R (R Z5095 u84 84) u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1659,Z6098,Z1659,Z1659⟩,(R u121 Z2952 121),(R Z4256 u90 90)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4635 u53 53),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z982,(R Z5314 u90 90),Z982,Z982⟩,⟨(R Z1975 u118 118),Z6735,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3471⟩,⟨⟨(R u71 Z364 71),(R Z4813 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1222,(R (R Z5462 u38 38) u124 124),Z1222,Z1222⟩,⟨(R Z2342 u125 125),Z7143,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3696⟩,⟨⟨Z631,(R Z4975 u53 53),Z631,Z631⟩,⟨Z1553,(R (R (R Z5768 u50 50) u106 106) u112 112),Z1553,Z1553⟩,(R Z2660 u123 123),(R Z4059 u90 90)⟩,⟨⟨Z779,(R (R Z5152 u84 84) u106 106),Z779,Z779⟩,⟨(R u100 Z1741 100),(R Z6310 u28 28),(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u126 Z3203 126),(R Z4295 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4307 u90 90) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z798,(R (R Z5170 u84 84) u124 124),Z798,Z798⟩,⟨Z1757,Z6338,Z1757,Z1757⟩,(R u127 Z3245 127)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4654 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z994 u28 28),(R (R Z5321 u50 50) u90 90),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u7 Z1986 7),Z6793,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3498⟩,⟨⟨(R u71 Z369 71),(R Z4821 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1235,(R Z5481 u112 112),Z1235,Z1235⟩,⟨(R u126 Z2382 126),Z7247,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3715⟩,⟨⟨Z647,(R Z4985 u50 50),Z647,Z647⟩,⟨Z1574,(R (R (R Z5775 u50 50) u53 53) u106 106),Z1574,Z1574⟩,Z2666,Z4068⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4379 u38 38),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z849 65),(R (R Z5203 u22 22) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6418,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,Z3328⟩,⟨⟨Z293,(R (R Z4715 u53 53) u124 124),Z293,Z293⟩,⟨Z1070,(R (R Z5346 u50 50) u90 90),Z1070,Z1070⟩,⟨(R u71 Z2022 71),Z6884,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3563⟩,⟨⟨Z436,(R (R Z4879 u53 53) u76 76),Z436,Z436⟩,⟨(R Z1363 u28 28),(R Z5543 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u127 (R u107 Z2446 107) 127),Z7459,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3820⟩,⟨⟨Z683,(R Z5034 u124 124),Z683,Z683⟩,⟨(R u127 Z1595 127),(R (R (R Z5848 u53 53) u112 112) u124 124),(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2825,(R (R Z4150 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4447 u50 50),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z915 u90 90),(R Z5239 u22 22),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u100 Z1867 100),Z6530,(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z3378⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4757 u38 38) u76 76) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5380 u90 90) u106 106) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6922 u28 28),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3610⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R Z4927 u22 22) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R Z5613 u53 53) u106 106),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R u121 Z2551 121),(R Z7594 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3866⟩,⟨⟨(R u7 Z710 7),(R (R Z5075 u84 84) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1642,Z6010,Z1642,Z1642⟩,(R u56 (R u54 Z2891 54) 56),(R (R Z4215 u22 22) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4564 u106 106) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z964 u84 84),(R Z5287 u22 22),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1951,Z6646,Z1951,Z1951⟩,Z3443⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4788 u38 38) u76 76) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),(R Z5420 u38 38),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7097 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3647⟩,⟨⟨Z557,Z4953,Z557,Z557⟩,⟨(R Z1496 u125 125),(R (R Z5726 u38 38) u50 50),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2635,Z7732,Z2635,Z2635⟩,(R (R Z4010 u76 76) u106 106)⟩,⟨⟨(R u71 Z748 71),(R (R Z5117 u84 84) u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),Z6138,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z4264 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4330 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z809 u76 76) u112 112),(R (R (R Z5181 u50 50) u84 84) u124 124),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R Z1788 u36 36),(R Z6362 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4666 u112 112) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1044 u22 22),(R (R Z5329 u38 38) u90 90),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u7 Z1993 7),Z6807,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3505⟩,⟨⟨(R u1 Z389 1),(R (R Z4832 u50 50) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1274 121),(R Z5489 u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2401,(R Z7256 u28 28),Z2401,Z2401⟩,Z3739⟩,⟨⟨Z652,(R (R Z5002 u38 38) u106 106),Z652,Z652⟩,⟨Z1580,(R (R (R Z5784 u53 53) u106 106) u124 124),Z1580,Z1580⟩,(R u56 Z2684 56),(R Z4097 u50 50)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4391,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),(R (R Z5211 u22 22) u38 38),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6438,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,Z3339⟩,⟨⟨(R u7 Z304 7),(R (R Z4735 u76 76) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1075,(R (R (R Z5363 u38 38) u90 90) u106 106),Z1075,Z1075⟩,⟨(R (R Z2052 u36 36) u38 38),Z6888,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,Z3570⟩,⟨⟨Z452,(R (R (R Z4890 u50 50) u53 53) u76 76),Z452,Z452⟩,⟨Z1372,(R Z5559 u112 112),Z1372,Z1372⟩,⟨(R (R Z2478 u46 46) u64 64),Z7499,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3830⟩,⟨⟨Z691,(R (R Z5043 u50 50) u53 53),Z691,Z691⟩,⟨Z1606,Z5954,Z1606,Z1606⟩,(R u127 Z2862 127),(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4514 u38 38) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z922,(R (R (R Z5258 u22 22) u38 38) u106 106),Z922,Z922⟩,⟨(R Z1897 u53 53),(R Z6546 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z3385⟩,⟨⟨(R u71 Z325 71),(R (R Z4763 u76 76) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),(R (R Z5393 u53 53) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6969,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3615⟩,⟨⟨(R Z515 u43 43),(R (R Z4935 u22 22) u124 124),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1447,(R Z5630 u124 124),Z1447,Z1447⟩,⟨Z2602,(R Z7650 u28 28),Z2602,Z2602⟩,(R Z3903 u84 84)⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5081 u84 84) u90 90) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1650,Z6030,Z1650,Z1650⟩,(R u57 Z2940 57),(R (R Z4231 u22 22) u50 50)⟩⟩,⟨⟨⟨Z141,(R (R Z4575 u53 53) u106 106),Z141,Z141⟩,⟨Z969,(R (R (R Z5294 u22 22) u53 53) u112 112),Z969,Z969⟩,⟨Z1959,Z6670,Z1959,Z1959⟩,Z3449⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4793 u50 50) u76 76) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1177,(R Z5425 u50 50),Z1177,Z1177⟩,⟨Z2325,(R Z7129 u28 28),Z2325,Z2325⟩,Z3663⟩,⟨⟨Z609,(R Z4964 u124 124),Z609,Z609⟩,⟨(R u126 Z1530 126),(R (R (R Z5739 u38 38) u50 50) u53 53),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2645,(R Z7753 u28 28),Z2645,Z2645⟩,(R Z4030 u76 76)⟩,⟨⟨Z758,(R (R Z5140 u38 38) u84 84),Z758,Z758⟩,⟨(R u65 Z1703 65),Z6166,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z3033 57),(R (R Z4275 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4347 u50 50),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),(R (R Z5193 u22 22) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u107 (R u100 Z1793 100) 107),Z6382,(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4679 u50 50) u53 53),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1053,(R (R Z5334 u50 50) u90 90),Z1053,Z1053⟩,⟨(R u71 Z2007 71),Z6832,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3517⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4857 u38 38) u76 76) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R (R Z5504 u53 53) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2425 u63 63),Z7367,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3756⟩,⟨⟨Z663,(R Z5013 u106 106),Z663,Z663⟩,⟨Z1585,(R (R Z5821 u112 112) u124 124),Z1585,Z1585⟩,Z2758,(R Z4115 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4408 u53 53),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z878,(R Z5217 u22 22),Z878,Z878⟩,⟨(R u100 Z1857 100),Z6486,(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z3353⟩,⟨⟨(R u7 Z309 7),(R Z4743 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1108,(R (R Z5368 u38 38) u90 90),Z1108,Z1108⟩,⟨Z2083,Z6892,Z2083,Z2083⟩,Z3579⟩,⟨⟨Z458,(R Z4907 u84 84),Z458,Z458⟩,⟨Z1381,(R (R Z5575 u50 50) u124 124),Z1381,Z1381⟩,⟨(R u57 Z2522 57),(R Z7568 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3854⟩,⟨⟨Z699,(R (R (R Z5057 u22 22) u84 84) u90 90),Z699,Z699⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5978,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u127 Z2866 127),(R (R Z4191 u22 22) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4531 u38 38) u50 50),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z938,(R (R (R Z5266 u22 22) u38 38) u124 124),Z938,Z938⟩,⟨Z1903,Z6570,Z1903,Z1903⟩,Z3422⟩,⟨⟨(R u71 Z329 71),(R (R Z4770 u22 22) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5399 u53 53) u90 90) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z7007,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3620⟩,⟨⟨Z531,(R (R Z4941 u38 38) u90 90),Z531,Z531⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5645 u124 124),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2611 u118 118),(R Z7694 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5086 u84 84) u90 90) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1655,Z6066,Z1655,Z1655⟩,(R u57 Z2947 57),(R (R Z4247 u22 22) u124 124)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4624 u112 112),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z976,(R (R Z5305 u22 22) u124 124),Z976,Z976⟩,⟨(R Z1971 u118 118),Z6710,(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3456⟩,⟨⟨(R u71 Z361 71),(R (R Z4803 u76 76) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u56 Z1200 56),(R Z5456 u38 38),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2334,(R Z7134 u28 28),Z2334,Z2334⟩,Z3690⟩,⟨⟨Z625,Z4971,Z625,Z625⟩,⟨(R u126 Z1542 126),(R (R Z5761 u106 106) u112 112),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2652,(R Z7768 u28 28),Z2652,Z2652⟩,(R (R Z4044 u76 76) u124 124)⟩,⟨⟨Z774,(R (R Z5149 u84 84) u106 106),Z774,Z774⟩,⟨(R (R Z1734 u36 36) u38 38),Z6214,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z4288 u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4355 u53 53),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),(R (R (R Z5198 u22 22) u90 90) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1845 100),Z6402,(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z3319⟩,⟨⟨Z289,(R Z4695 u53 53),Z289,Z289⟩,⟨Z1060,(R (R Z5341 u38 38) u90 90),Z1060,Z1060⟩,⟨(R u71 Z2016 71),(R Z6843 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3546⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4864 u53 53) u76 76) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5534 u38 38),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z7434 u28 28),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3762⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5017 u53 53) u106 106),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1590,(R Z5830 u124 124),Z1590,Z1590⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4432 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5227 u22 22),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z6506,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,Z3372⟩,⟨⟨(R u7 Z316 7),(R (R Z4749 u76 76) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1126 u118 118),(R (R (R Z5375 u90 90) u106 106) u112 112),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6896,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3595⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4916 u84 84),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R Z1391 u123 123),(R (R Z5606 u38 38) u124 124),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u121 Z2542 121),(R Z7589 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3861⟩,⟨⟨Z703,(R (R (R Z5067 u22 22) u50 50) u84 84),Z703,Z703⟩,⟨Z1637,Z5994,Z1637,Z1637⟩,(R u56 Z2884 56),(R Z4200 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4540 u38 38) u53 53),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,(R (R (R Z5273 u22 22) u53 53) u106 106),Z943,Z943⟩,⟨Z1919,Z6610,Z1919,Z1919⟩,Z3428⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4782 u22 22) u76 76) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5406 u50 50) u90 90) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2233 107),(R Z7072 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3641⟩,⟨⟨(R Z540 u76 76),(R Z4947 u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1485,(R (R (R Z5711 u38 38) u50 50) u106 106),Z1485,Z1485⟩,⟨Z2620,Z7711,Z2620,Z2620⟩,(R (R Z3987 u76 76) u90 90)⟩,⟨⟨(R u71 Z740 71),(R Z5097 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1663 1),Z6102,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2953 121),(R Z4258 u90 90)⟩⟩,⟨⟨⟨Z194,(R Z4642 u124 124),Z194,Z194⟩,⟨Z983,(R (R Z5316 u38 38) u90 90),Z983,Z983⟩,⟨(R Z1976 u118 118),Z6737,(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3472⟩,⟨⟨(R u71 Z365 71),(R (R Z4815 u38 38) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5466 u106 106) u112 112),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2344 u125 125),(R Z7192 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3707⟩,⟨⟨Z632,(R Z4977 u124 124),Z632,Z632⟩,⟨Z1554,(R (R Z5769 u106 106) u112 112),Z1554,Z1554⟩,(R Z2661 u123 123),(R Z4060 u90 90)⟩,⟨⟨Z780,(R (R (R Z5153 u53 53) u84 84) u106 106),Z780,Z780⟩,⟨Z1744,Z6314,Z1744,Z1744⟩,(R u126 Z3205 126),(R Z4296 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29260 ok29260)
