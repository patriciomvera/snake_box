import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s40760 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277151) (lf 828759098526138390) (lf 155653)) (node (lf 2214846487) (lf 126451891093515) (lf 2214846487) (lf 2214846487)) (node (lf 46734412128261) (lf 126451354222632) (lf 46734412128261) (lf 46734412128261)) (node (lf 128108474425541) (lf 963886876543598676) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 106507) (lf 702645114081869848) (lf 6494019613846566944800) (lf 106507)) (node (lf 1368103) (lf 954846690329395224) (lf 1368103) (lf 1368103)) (node (lf 936859236700815496) (lf 1035922479141093420) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13503521126143398363182) (lf 126451891175526) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14027202705) (lf 900814492802809900) (lf 107763548586026) (lf 14027202705)) (node (lf 3288719403) (lf 7527109337371195686940) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 1035927977370370102) (lf 16040845519) (lf 16040845519)) (node (lf 16040845503) (lf 84671522357256) (lf 16040845503) (lf 16040845503))) (node (node (lf 18143619768329) (lf 981901273039798279) (lf 1071984267817238596) (lf 18143619768329)) (node (lf 12416630936) (lf 981879282806915112) (lf 12416630936) (lf 12416630936)) (node (lf 999917328870719638) (lf 954873078608461896) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3260715) (lf 7453250294686092181516) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335431) (lf 3457383) (lf 111060741341206) (lf 1335431)) (node (lf 12819095703) (lf 8633778871607937433624) (lf 12819095703) (lf 12819095703)) (node (lf 117111478853765) (lf 7527109346167288709164) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108608643271) (lf 1035944470581657684) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 112710479126669) (lf 1026904287253135384) (lf 7674728328156437577760) (lf 112710479126669)) (node (lf 26940786663433) (lf 83570400690200) (lf 26940786663433) (lf 26940786663433)) (node (lf 129207314784459) (lf 8043618185729653817398) (lf 129207314784459) (lf 129207314784459)) (node (lf 974947) (lf 10738376736) (lf 974947) (lf 974947))) (node (node (lf 46731190509573) (lf 954863182198259719) (lf 1071957878195994672) (lf 46731190509573)) (node (lf 16040452267) (lf 8486403079600620503068) (lf 16040452267) (lf 16040452267)) (node (lf 114912858317001) (lf 8043699252721969889338) (lf 114912858317001) (lf 114912858317001)) (node (lf 3293449) (lf 1044928581165465608) (lf 3293449) (lf 3293449))) (node (node (lf 828750302635278472) (lf 116557561659476) (lf 122059347443786) (lf 828750302635278472)) (node (lf 499741) (lf 918836583665713192) (lf 499741) (lf 499741)) (node (lf 122060489244874) (lf 981894677446475848) (lf 122060489244874) (lf 122060489244874)) (node (lf 3522875) (lf 1044949472155140108) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630683653) (lf 3539313) (lf 7305658335394219212826) (lf 4630683653)) (node (lf 88521223381137) (lf 8043555118842196099096) (lf 88521223381137) (lf 88521223381137)) (node (lf 98530627489893313900199942) (lf 8486403088396713525292) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394278) (lf 1035945570093285462) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1433745) (lf 918820095219302428) (lf 7305658340891777351716) (lf 1433745)) (node (lf 129204227498147) (lf 981870486713860124) (lf 129204227498147) (lf 129204227498147)) (node (lf 1495237412451287052) (lf 8412634131997808754742) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 958549) (lf 11812118576) (lf 958549) (lf 958549))) (node (node (lf 10537312389) (lf 1035930175722176523) (lf 130853695766576) (lf 10537312389)) (node (lf 11879694508) (lf 954848890426392604) (lf 11879694508) (lf 11879694508)) (node (lf 14295916739) (lf 8634040099078023069754) (lf 14295916739) (lf 14295916739)) (node (lf 3162391) (lf 114358336749576) (lf 3162391) (lf 3162391))) (node (node (lf 120409073885339) (lf 119855828107354) (lf 120409073885339) (lf 120409073885339)) (node (lf 860289795624386718) (lf 109959216431144) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14967070927) (lf 8634031101774372962380) (lf 14967070927) (lf 14967070927)) (node (lf 3227975) (lf 1044931880505704468) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122439) (lf 3375485) (lf 108861986488346) (lf 1122439)) (node (lf 1351717) (lf 7822257240352062128152) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 8412670155297269645356) (lf 1646665) (lf 1646665)) (node (lf 13355992209000575352874) (lf 119854821408858) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 5435957261) (lf 94567328481320) (lf 828759099599880230) (lf 5435957261)) (node (lf 33538393350181) (lf 8633850931400998748188) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449747535) (lf 963870383332311094) (lf 7449747535) (lf 7449747535)) (node (lf 206716307161204) (lf 1900667) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 100615582834835) (lf 1035937872303685643) (lf 108864402407486) (lf 100615582834835)) (node (lf 65425170161687) (lf 8486529180390187106332) (lf 65425170161687) (lf 65425170161687)) (node (lf 14295908500) (lf 8634112156672061128762) (lf 14295908500) (lf 14295908500)) (node (lf 3522845) (lf 1044917586317459468) (lf 3522845) (lf 3522845))) (node (node (lf 18143888187405) (lf 9329115232) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161584323) (lf 117655261069352) (lf 14161584323) (lf 14161584323)) (node (lf 6913024035) (lf 112157703012428) (lf 6913024035) (lf 6913024035)) (node (lf 3342673) (lf 8781343815899115896854) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548875) (lf 3440993) (lf 12349259798) (lf 548875)) (node (lf 4228112411) (lf 9060679792) (lf 4228112411) (lf 4228112411)) (node (lf 97926681079912863791333380) (lf 8053981224) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 127558718603460) (lf 981901274516242516) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 1155211) (lf 819738704125280280) (lf 7305703374689027883040) (lf 1155211)) (node (lf 88858040197222780681601030) (lf 954846691940007960) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1044949476249731208) (lf 8486529189186280128556) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040943791) (lf 720652914045222924) (lf 16040943791) (lf 16040943791))) (node (node (lf 1812111379) (lf 963864887317676076) (lf 108863060230186) (lf 1812111379)) (node (lf 3154468903) (lf 837755299040804892) (lf 3154468903) (lf 3154468903)) (node (lf 53331750412361) (lf 100063612108854) (lf 53331750412361) (lf 53331750412361)) (node (lf 3195139) (lf 828750301493461000) (lf 3195139) (lf 3195139))) (node (node (lf 84122774184073) (lf 116554675683339) (lf 1044946177512521798) (lf 84122774184073)) (node (lf 94905178124558541550665770) (lf 94565516541992) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076798001593970114710) (lf 954873079682203720) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3440941) (lf 7453277316283856453644) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597579) (lf 3441003) (lf 122055857782806) (lf 1597579)) (node (lf 53328528793629) (lf 819738698689347608) (lf 53328528793629) (lf 53328528793629)) (node (lf 125907840311429) (lf 837764095133827116) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407277777063) (lf 981902372954128470) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112711552835717) (lf 1053925885017407512) (lf 108862389141536) (lf 112711552835717)) (node (lf 1333088032240467976) (lf 1026904285441196056) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 8043708269824413548682) (lf 8633913996089433210934) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1007699) (lf 792724801734443046) (lf 1007699) (lf 1007699))) (node (node (lf 10182981046451145187332) (lf 981884783385329718) (lf 107763951239216) (lf 10182981046451145187332)) (node (lf 8781505959783715651750) (lf 7822338307344378200092) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912791167120) (lf 8633995063081749282874) (lf 114912791167120) (lf 114912791167120)) (node (lf 3260685) (lf 12349145096) (lf 3260685) (lf 3260685))) (node (node (lf 32437539397651) (lf 1035945568885194763) (lf 122059750096976) (lf 32437539397651)) (node (lf 4228341807) (lf 102261024309288) (lf 4228341807) (lf 4228341807)) (node (lf 999919527894007962) (lf 109958679756872) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3375425) (lf 82473304375316) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221568645) (lf 3506547) (lf 93468823470106) (lf 13221568645)) (node (lf 88521290481808) (lf 774702706307989528) (lf 88521290481808) (lf 88521290481808)) (node (lf 118210990497987) (lf 7822338316140471222316) (lf 118210990497987) (lf 118210990497987)) (node (lf 9076870067985174806694) (lf 1035947767908532314) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695883) (lf 981870489734168604) (lf 93469494558756) (lf 1695883)) (node (lf 129205167022243) (lf 85769423487004) (lf 129205167022243) (lf 129205167022243)) (node (lf 112713566560397) (lf 7896161326730020814902) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147447) (lf 127555160989744) (lf 8121147447) (lf 8121147447))) (node (node (lf 7822122132367603810436) (lf 918844284206678088) (lf 13289062470) (lf 7822122132367603810436)) (node (lf 3959873587) (lf 8634040082585348653084) (lf 3959873587) (lf 3959873587)) (node (lf 14430134419) (lf 8486484160886587736122) (lf 14430134419) (lf 14430134419)) (node (lf 3293463) (lf 130851011411976) (lf 3293463) (lf 3293463))) (node (node (lf 120409073868947) (lf 125351037239307) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926021685296) (lf 1053954470104891432) (lf 175926021685296) (lf 175926021685296)) (node (lf 1004422578034032798) (lf 963882476886474828) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3457353) (lf 7674728321559367811092) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1122313) (lf 3473789) (lf 114359544709146) (lf 1122313)) (node (lf 55528088969221) (lf 837753101628162072) (lf 55528088969221) (lf 55528088969221)) (node (lf 44535120437257) (lf 8043744281021662281772) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411765419) (lf 125352379449440) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288604689) (lf 116557292929064) (lf 12349390886) (lf 3288604689)) (node (lf 11068316684945203691532) (lf 7379517370382741323804) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 6375989319) (lf 8634058111277509328950) (lf 6375989319) (lf 6375989319)) (node (lf 1007675) (lf 7674476113383164837896) (lf 1007675) (lf 1007675))) (node (node (lf 118209782161559) (lf 109958679560203) (lf 130854635290686) (lf 118209782161559)) (node (lf 105015777091751) (lf 8634112140179386712092) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761367) (lf 1053944575440011322) (lf 1761367) (lf 1761367)) (node (lf 3195173) (lf 7674539165976971395084) (lf 3195173) (lf 3195173))) (node (node (lf 10478020867438799962124) (lf 1053967664244621323) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 15235342531) (lf 1053962166686400552) (lf 15235342531) (lf 15235342531)) (node (lf 15369789603) (lf 1026932872743518284) (lf 15369789603) (lf 15369789603)) (node (lf 3473749) (lf 7305631311597431685142) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391845) (lf 1044939577221431318) (lf 77978150488493595035746308)) (node (lf 6375858207) (lf 6715317487938654404632) (lf 6375858207) (lf 6375858207)) (node (lf 125907571876035) (lf 7896026213243641315372) (lf 125907571876035) (lf 125907571876035)) (node (lf 127558718357668) (lf 1053958868151566420) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 1155085) (lf 918817896196046872) (lf 8781442900588476366880) (lf 1155085)) (node (lf 127005875364007) (lf 981868288093667352) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979639883) (lf 8634112148975479734316) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856716849) (lf 792714906532446228) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161191059) (lf 1053936877918584839) (lf 1044949474168406058) (lf 14161191059)) (node (lf 7449468967) (lf 837755300114546716) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192781) (lf 900822186498523194) (lf 62128917192781) (lf 62128917192781)) (node (lf 3449251) (lf 7231862342004387381256) (lf 3449251) (lf 3449251))) (node (node (lf 88520954912905) (lf 1035944469373550603) (lf 1044949476047454278) (lf 88520954912905)) (node (lf 12752216234) (lf 963870381587218472) (lf 12752216234) (lf 12752216234)) (node (lf 12765696389844703002698) (lf 8412679177889687191624) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3359031) (lf 936849886958714892) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 3244399) (lf 6493974574551758274586) (lf 7158066364012550996100)) (node (lf 53328528777241) (lf 1026904284635398168) (lf 53328528777241) (lf 53328528777241)) (node (lf 8412634141899923931268) (lf 837764096207568940) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143526599) (lf 981902374564741206) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7527046280383705464964) (lf 85770966990876) (lf 111061412429856) (lf 7527046280383705464964)) (node (lf 58827831894059) (lf 1053925883742339096) (lf 58827831894059) (lf 58827831894059)) (node (lf 8634058124478159274122) (lf 8412616117599299239990) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 679987) (lf 127554489851942) (lf 679987) (lf 679987))) (node (node (lf 10537312403) (lf 1053942375476805639) (lf 108863462883376) (lf 10537312403)) (node (lf 3288703017) (lf 8633995046589074866204) (lf 3288703017) (lf 3288703017)) (node (lf 6107603027) (lf 954865382027067450) (lf 6107603027) (lf 6107603027)) (node (lf 3211535) (lf 7674728314962298044424) (lf 3211535) (lf 3211535))) (node (node (lf 85231410240267290920763402) (lf 117657073287254) (lf 15571075166) (lf 85231410240267290920763402)) (node (lf 34638576148527) (lf 102262098051112) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690034719) (lf 1026930673720262728) (lf 53332690034719) (lf 53332690034719)) (node (lf 3506497) (lf 7305631310497920057364) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074183301) (lf 3408249) (lf 96767358402586) (lf 11074183301)) (node (lf 2886000675) (lf 7822239225953552613400) (lf 2886000675) (lf 2886000675)) (node (lf 127008023060679) (lf 8412634126500250615852) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108541542600) (lf 8486529214475047567450) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1433759) (lf 1035913685262712860) (lf 96768029491236) (lf 1433759)) (node (lf 8633913990596238000266) (lf 7379472334386467536924) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 936861435992506508) (lf 8634031089679745056822) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023655) (lf 12751691838) (lf 2023655) (lf 2023655))) (node (node (lf 30238650343447) (lf 963880280480464968) (lf 1071971072872398928) (lf 30238650343447)) (node (lf 1507476) (lf 8634058096983858167836) (lf 1507476) (lf 1507476)) (node (lf 1744981) (lf 1026922976333529146) (lf 1744981) (lf 1744981)) (node (lf 3162395) (lf 7674512144379207122956) (lf 3162395) (lf 3162395))) (node (node (lf 8043618171440365453450) (lf 128649974775815) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 175925887369248) (lf 116554675683368) (lf 175925887369248) (lf 175925887369248)) (node (lf 1585320401457250336) (lf 963882478497087564) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3391821) (lf 8781541973183208931348) (lf 3391821) (lf 3391821)))) (node (node (node (lf 79791760605864921497911300) (lf 83571943604235) (lf 6125057710773940551712) (lf 79791760605864921497911300)) (node (lf 10773348923200854310916) (lf 8412616101106624823320) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 128107132035271) (lf 963864886311043116) (lf 128107132035271) (lf 128107132035271)) (node (lf 130857655943338) (lf 128650377511008) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 10805715085) (lf 126452897726504) (lf 7674737338654227218470) (lf 10805715085)) (node (lf 95119232770189) (lf 8043600157037493141532) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448519) (lf 1053942375477149750) (lf 14027448519) (lf 14027448519)) (node (lf 2023647) (lf 1044916486537379848) (lf 2023647) (lf 2023647))) (node (node (lf 6715326495144419672198) (lf 112156629106699) (lf 1044943978355015748) (lf 6715326495144419672198)) (node (lf 105015642742935) (lf 1053928082765594652) (lf 105015642742935) (lf 105015642742935)) (node (lf 12618104422856248672326) (lf 8043699260418551283784) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3309863) (lf 7305631306099873546252) (lf 3309863) (lf 3309863))) (node (node (lf 86322065875085) (lf 125352379449351) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 126450683084840) (lf 1613893) (lf 1613893)) (node (lf 15772442819) (lf 1035940072535146572) (lf 15772442819) (lf 15772442819)) (node (lf 3424599) (lf 8781370837496880168982) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335429) (lf 3539301) (lf 7674737329858134196246) (lf 1335429)) (node (lf 14966595743) (lf 7895909108658213191704) (lf 14966595743) (lf 14966595743)) (node (lf 117111747322053) (lf 8633895976193365557292) (lf 117111747322053) (lf 117111747322053)) (node (lf 13208400242012121219142) (lf 8634103163766457532500) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 81000834017446539126980612) (lf 981868290979348504) (lf 7305766425083811184672) (lf 81000834017446539126980612)) (node (lf 1035927981531652230) (lf 981868289704280088) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410416455883) (lf 94566053969964) (lf 120410416455883) (lf 120410416455883)) (node (lf 202317723467824) (lf 909811795379175450) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 945840594210685075) (lf 94566053412871) (lf 855785096081817648) (lf 945840594210685075)) (node (lf 12819243183) (lf 7896107269240841109532) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192721) (lf 900822187572265018) (lf 62128917192721) (lf 62128917192721)) (node (lf 3383707) (lf 7305658325498614562824) (lf 3383707) (lf 3383707))) (node (node (lf 6789122479188201341064) (lf 116557293158484) (lf 1071984267951456326) (lf 6789122479188201341064)) (node (lf 499771) (lf 1053942375476805672) (lf 499771) (lf 499771)) (node (lf 122610245066955) (lf 981894676372734024) (lf 122610245066955) (lf 122610245066955)) (node (lf 3359035) (lf 108861046964236) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630585349) (lf 3441009) (lf 87971265249306) (lf 4630585349)) (node (lf 6509830169) (lf 6862963498122637312024) (lf 6509830169) (lf 6509830169)) (node (lf 1630279) (lf 7896107278036934131756) (lf 1630279) (lf 1630279)) (node (lf 135805726941351) (lf 117655798022230) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 81605370723245044590002182) (lf 837755296490422279) (lf 122056528871456) (lf 81605370723245044590002182)) (node (lf 96218878664867) (lf 837755296490520604) (lf 96218878664867) (lf 96218878664867)) (node (lf 42336231399437) (lf 900819989085880374) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859795) (lf 855780694075883568) (lf 1859795) (lf 1859795))) (node (node (lf 117108525703317) (lf 100064618807350) (lf 114361021104176) (lf 117108525703317)) (node (lf 7583703081) (lf 954848889352650780) (lf 7583703081) (lf 7583703081)) (node (lf 6107586627) (lf 954865383100809274) (lf 6107586627) (lf 6107586627)) (node (lf 3326223) (lf 1044943974328483848) (lf 3326223) (lf 3326223))) (node (node (lf 102815008792731) (lf 1026940570868416602) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325103) (lf 1026930672914726952) (lf 12819325103) (lf 12819325103)) (node (lf 12913148743045081579550) (lf 1053952272021405768) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195205) (lf 1044926382947483668) (lf 3195205) (lf 3195205)))) (node (node (node (lf 73735) (lf 3506553) (lf 7305793443383040573466) (lf 73735)) (node (lf 11476983971) (lf 8633895965198249279512) (lf 11476983971) (lf 11476983971)) (node (lf 8486430125394151096454) (lf 918828890037256236) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030076801099) (lf 1035947768579670106) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1187857) (lf 85770967580700) (lf 7674737337554715590692) (lf 1187857)) (node (lf 33538393350187) (lf 8043555121041219354652) (lf 33538393350187) (lf 33538393350187)) (node (lf 1695823) (lf 963870382258569270) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 13556998218) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517438318590189256710) (lf 981894679258415176) (lf 1071978769453793374) (lf 84023517438318590189256710)) (node (lf 1499191) (lf 1035913683048071196) (lf 1499191) (lf 1499191)) (node (lf 12544308434414017740820) (lf 102262635233338) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3375389) (lf 7231799293808627335180) (lf 3375389) (lf 3375389))) (node (node (lf 18143888236557) (lf 9060614240) (lf 18143888236557) (lf 18143888236557)) (node (lf 5570601027) (lf 116556286296104) (lf 5570601027) (lf 5570601027)) (node (lf 7181475939) (lf 981896876469731404) (lf 7181475939) (lf 7181475939)) (node (lf 3539277) (lf 5903651740395191353366) (lf 3539277) (lf 3539277)))) (node (node (node (lf 900799099506311300) (lf 126452897726475) (lf 828753601639006240) (lf 900799099506311300)) (node (lf 11611185285) (lf 8633995044390051610648) (lf 11611185285) (lf 11611185285)) (node (lf 114912455598217) (lf 8634058105779951190060) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856929895) (lf 1053967664647323748) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 11879456905) (lf 9060679720) (lf 7305703380186586021930) (lf 11879456905)) (node (lf 96768634470540) (lf 8633895967397272535068) (lf 96768634470540) (lf 96768634470540)) (node (lf 14966972619) (lf 8634103147273783115830) (lf 14966972619) (lf 14966972619)) (node (lf 1827007) (lf 8191029983444245594120) (lf 1827007) (lf 1827007))) (node (node (lf 7896026205551422750854) (lf 1053954472319729740) (lf 114362363281476) (lf 7896026205551422750854)) (node (lf 1107989974287310998) (lf 900814488306286632) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 118211661586583) (lf 8633995070778330677320) (lf 118211661586583) (lf 118211661586583)) (node (lf 3522857) (lf 90169349013516) (lf 3522857) (lf 3522857))) (node (node (lf 86321998758028) (lf 1053968763756265483) (lf 86321998758028) (lf 86321998758028)) (node (lf 46734412161093) (lf 1035953265466703912) (lf 46734412161093) (lf 46734412161093)) (node (lf 1603345245797105732) (lf 963886874932985940) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3440987) (lf 1044926383081701398) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 96767089967126) (lf 286725)) (node (lf 4228128799) (lf 128651921064042) (lf 4228128799) (lf 4228128799)) (node (lf 55530505150469) (lf 126451891093544) (lf 55530505150469) (lf 55530505150469)) (node (lf 128108474425509) (lf 8412697198885266473044) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 221195) (lf 83571943735320) (lf 93469226123296) (lf 221195)) (node (lf 30239321546787) (lf 8412670144302153367576) (lf 30239321546787) (lf 30239321546787)) (node (lf 8560226109437932765320) (lf 1053936877919010860) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13503516619794991923246) (lf 128650914431082) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7674638256168252833928) (lf 918828891043889196) (lf 1044942877098541098) (lf 7674638256168252833928)) (node (lf 3288719399) (lf 7822257242551085383708) (lf 3288719399) (lf 3288719399)) (node (lf 8781650092566125297862) (lf 1035927977907241014) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 135255903944894) (lf 6051252706886319079432) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 18143619751945) (lf 981901273039798283) (lf 7674755370644922777670) (lf 18143619751945)) (node (lf 1531963) (lf 94564442800168) (lf 1531963) (lf 1531963)) (node (lf 1108007568553951382) (lf 8412670170690432434248) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3309867) (lf 93467883945996) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597575) (lf 3539303) (lf 1044946174291296278) (lf 1597575)) (node (lf 14966579351) (lf 702645112269930520) (lf 14966579351) (lf 14966579351)) (node (lf 125907571875973) (lf 7822257251347178405932) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108608643239) (lf 1053958868554301524) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 112711552868493) (lf 1035911486239457304) (lf 107762877497376) (lf 112711552868493)) (node (lf 26940786647049) (lf 83570937561112) (lf 26940786647049) (lf 26940786647049)) (node (lf 129206509461699) (lf 837769592691966006) (lf 129206509461699) (lf 129206509461699)) (node (lf 974931) (lf 10738425888) (lf 974931) (lf 974931))) (node (node (lf 10182728842672787832836) (lf 954863185621057590) (lf 7305766433879904206896) (lf 10182728842672787832836)) (node (lf 12819226791) (lf 8633977032190565351452) (lf 12819226791) (lf 12819226791)) (node (lf 114912724066449) (lf 918836585008037946) (lf 114912724066449) (lf 114912724066449)) (node (lf 3178765) (lf 828759097586614280) (lf 3178765) (lf 3178765))) (node (node (lf 828750302635262088) (lf 117656804655190) (lf 15570911306) (lf 828750302635262088)) (node (lf 4094009373) (lf 954865381221548072) (lf 4094009373) (lf 4094009373)) (node (lf 122060489244826) (lf 981894677983346760) (lf 122060489244826) (lf 122060489244826)) (node (lf 3277119) (lf 122055186694156) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9463472261) (lf 3359091) (lf 6494019610548032061466) (lf 9463472261)) (node (lf 725166411895472272) (lf 774702705234247704) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 98531217785703672605851654) (lf 8633977040986658373676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8781695141208057757862) (lf 1053959968602800214) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1695889) (lf 954848891969896476) (lf 91270471270436) (lf 1695889)) (node (lf 129205167038635) (lf 85768349745180) (lf 129205167038635) (lf 129205167038635)) (node (lf 1495239061920055308) (lf 8633995060882726027318) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2023543) (lf 11812167728) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670533) (lf 1053944574500093959) (lf 13154844740) (lf 117108525670533)) (node (lf 97318457409680) (lf 954848890963263516) (lf 97318457409680) (lf 97318457409680)) (node (lf 14295916691) (lf 963872582892437562) (lf 14295916691) (lf 14295916691)) (node (lf 3211543) (lf 1044949471886704648) (lf 3211543) (lf 3211543))) (node (node (lf 102815008776339) (lf 119856096542810) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228259873) (lf 981896874993221672) (lf 4228259873) (lf 4228259873)) (node (lf 14967070879) (lf 954875278705459276) (lf 14967070879) (lf 14967070879)) (node (lf 3260743) (lf 936849887495585812) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1237127) (lf 3391869) (lf 8781541976481743814682) (lf 1237127)) (node (lf 55528088969251) (lf 837753100017549336) (lf 55528088969251) (lf 55528088969251)) (node (lf 44535120453701) (lf 8634031084182186917932) (lf 44535120453701) (lf 44535120453701)) (node (lf 13355992207350703931434) (lf 1035953265466703968) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 2214731785) (lf 102263641554984) (lf 7305703377987562766374) (lf 2214731785)) (node (lf 26941055082509) (lf 774704905331245084) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 963870383869182006) (lf 5302214727) (lf 5302214727)) (node (lf 25233924212) (lf 15972917358) (lf 25233924212) (lf 25233924212))) (node (node (lf 118207768879251) (lf 1053952273028038728) (lf 1044943977952362558) (lf 118207768879251)) (node (lf 11437512784544503578662) (lf 8634103132980131954716) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 117112082825364) (lf 1035930176393625658) (lf 117112082825364) (lf 117112082825364)) (node (lf 3178785) (lf 6272586616372495335436) (lf 3178785) (lf 3178785))) (node (node (lf 33537319477269) (lf 1035953267681312868) (lf 33537319477269) (lf 33537319477269)) (node (lf 15235326147) (lf 117655797940264) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 112158239883340) (lf 15504023779) (lf 15504023779)) (node (lf 3375445) (lf 6051252714582900473878) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 286739) (lf 3490145) (lf 127555698081814) (lf 286739)) (node (lf 6375596059) (lf 9329115248) (lf 6375596059) (lf 6375596059)) (node (lf 97926681115941660810297348) (lf 6863008545114027376684) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 127558718603428) (lf 981901275053113428) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 1269899) (lf 837753102634795032) (lf 7453277327278972731424) (lf 1269899)) (node (lf 88859811084653856798556166) (lf 963853889584152600) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 8634103141776224976940) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 720652914447876108) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812127763) (lf 981879285827190828) (lf 1044943976610185258) (lf 1812127763)) (node (lf 4228243499) (lf 8412553052910864777244) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192783) (lf 7527172404258653405242) (lf 62128917192783) (lf 62128917192783)) (node (lf 3227907) (lf 87970057289736) (lf 3227907) (lf 3227907))) (node (node (lf 101715094462613) (lf 1026937272333533268) (lf 8781560015069509140550) (lf 101715094462613)) (node (lf 94905178124558541550665754) (lf 94566053412904) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1794139) (lf 954873080219074632) (lf 1794139) (lf 1794139)) (node (lf 3457325) (lf 96766418878476) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335443) (lf 3457387) (lf 15570485270) (lf 1335443)) (node (lf 2214846489) (lf 837753097467265048) (lf 2214846489) (lf 2214846489)) (node (lf 125908377182341) (lf 8412553061706957799468) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805324288199) (lf 8412697199984778100822) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 112711552966797) (lf 83571944325144) (lf 8191246169420499304480) (lf 112711552966797)) (node (lf 1333091880732491784) (lf 1026904285978066968) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 8634004080183119200394) (lf 837769594302578742) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1007667) (lf 792724802137096230) (lf 1007667) (lf 1007667))) (node (node (lf 86321931657363) (lf 100064618610742) (lf 1044942877501194288) (lf 86321931657363)) (node (lf 1450033) (lf 7896125283639350624284) (lf 1450033) (lf 1450033)) (node (lf 114912656949392) (lf 918836586081779770) (lf 114912656949392) (lf 114912656949392)) (node (lf 3293453) (lf 127555697967112) (lf 3293453) (lf 3293453))) (node (node (lf 50031738724379) (lf 1053959969609433174) (lf 15570960464) (lf 50031738724379)) (node (lf 4228341791) (lf 1026922976333217832) (lf 4228341791) (lf 4228341791)) (node (lf 1826911) (lf 109959216627784) (lf 1826911) (lf 1826911)) (node (lf 3408193) (lf 1044917586854330388) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000375941) (lf 3539315) (lf 8191120065332397817882) (lf 10000375941)) (node (lf 88521156264080) (lf 774702706844860440) (lf 88521156264080) (lf 88521156264080)) (node (lf 127007083520195) (lf 7896125292435443646508) (lf 127007083520195) (lf 127007083520195)) (node (lf 128108608659657) (lf 1053962166686449754) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1302663) (lf 85771235885084) (lf 1044928583044513828) (lf 1302663)) (node (lf 6862972516324592599178) (lf 85769960357916) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724033677) (lf 8043735279319965663286) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986798679) (lf 1507451) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 918844284475113544) (lf 13557497930) (lf 1237015)) (node (lf 3691405347) (lf 963856089681149980) (lf 3691405347) (lf 3691405347)) (node (lf 14698569923) (lf 8634058113476532584506) (lf 14698569923) (lf 14698569923)) (node (lf 3326231) (lf 1071984263790706696) (lf 3326231) (lf 3326231))) (node (node (lf 6862900449933387776138) (lf 125353654517856) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 175926021685280) (lf 112157702848552) (lf 175926021685280) (lf 175926021685280)) (node (lf 53332689952801) (lf 8412679180088710447180) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195211) (lf 107762072190996) (lf 3195211) (lf 3195211)))) (node (node (node (lf 22541666164741) (lf 3506557) (lf 122056126218266) (lf 22541666164741)) (node (lf 55528357404677) (lf 7822320290746845429784) (lf 55528357404677) (lf 55528357404677)) (node (lf 1477224663142154308) (lf 8412679162496524402732) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 129207851638955) (lf 1053968763756265568) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5436088337) (lf 117656804573224) (lf 127555698212902) (lf 5436088337)) (node (lf 11068316686594672459788) (lf 7527091322972686172188) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 7449731143) (lf 981884781841825846) (lf 7449731143) (lf 7449731143)) (node (lf 1007677) (lf 76974940848136) (lf 1007677) (lf 1007677))) (node (node (lf 100615985488019) (lf 109960223457352) (lf 7674737355146901635140) (lf 100615985488019)) (node (lf 105015777091735) (lf 1035913683719208988) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232641470487) (lf 102262635364410) (lf 52232641470487) (lf 52232641470487)) (node (lf 3309861) (lf 84671790792716) (lf 3309861) (lf 3309861))) (node (node (lf 10478020867438799912972) (lf 1053967666459263076) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 14161633475) (lf 119854284357672) (lf 14161633475) (lf 14161633475)) (node (lf 15772475619) (lf 1026932873280389196) (lf 15772475619) (lf 15772475619)) (node (lf 3490133) (lf 87970996813846) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1106053) (lf 3424613) (lf 7453367393773962166294) (lf 1106053)) (node (lf 10805829787) (lf 6862891440528599253016) (lf 10805829787) (lf 10805829787)) (node (lf 117111747289283) (lf 8043600165833586163756) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892455) (lf 116555749523540) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 954846692946640920) (lf 891813892027105312) (lf 42334217805837)) (node (lf 819750800901554310) (lf 8412697165899917639704) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99739700883462732043010058) (lf 1035922480349102124) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 202317723713616) (lf 9933119508) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 10403111059) (lf 1053936879865249836) (lf 122057199960106) (lf 10403111059)) (node (lf 7449600047) (lf 837755300651417628) (lf 7449600047) (lf 7449600047)) (node (lf 62127843418129) (lf 8412616119798322495546) (lf 62127843418129) (lf 62127843418129)) (node (lf 3482023) (lf 90169080578056) (lf 3482023) (lf 3482023))) (node (node (lf 101715631349909) (lf 1053958870097805396) (lf 122059079008326) (lf 101715631349909)) (node (lf 12752216218) (lf 981884780365135912) (lf 12752216218) (lf 12752216218)) (node (lf 12765696389844703002650) (lf 8634040106774604464200) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3408183) (lf 12349177868) (lf 3408183) (lf 3408183)))) (node (node (node (lf 872488965) (lf 3285391) (lf 7010483408616565243930) (lf 872488965)) (node (lf 53328528777233) (lf 1053925882802274328) (lf 53328528777233) (lf 53328528777233)) (node (lf 8412670170696942895236) (lf 837764096744439852) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143526567) (lf 1026938369496318038) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7527046286980775231620) (lf 85771235426332) (lf 114359947362336) (lf 7527046286980775231620)) (node (lf 58827831861283) (lf 83570937692184) (lf 58827831861283) (lf 58827831861283)) (node (lf 1679437) (lf 8486403093894271664182) (lf 1679437) (lf 1679437)) (node (lf 111830139851395718072385586) (lf 127554489901094) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 117108525670547) (lf 1053942377423388726) (lf 1044943977012838448) (lf 117108525670547)) (node (lf 62125695672361) (lf 918820093944234012) (lf 62125695672361) (lf 62125695672361)) (node (lf 5704933443) (lf 8412670162993851039802) (lf 5704933443) (lf 5704933443)) (node (lf 3244303) (lf 107761266884616) (lf 3244303) (lf 3244303))) (node (node (lf 85232590831888008332066826) (lf 119853210615815) (lf 130856782774366) (lf 85232590831888008332066826)) (node (lf 11732412989545260630046) (lf 102262634922024) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690001999) (lf 1026930674257133640) (lf 53332690001999) (lf 53332690001999)) (node (lf 3522881) (lf 7674566191972782178324) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221666949) (lf 3424633) (lf 1044931880908357658) (lf 13221666949)) (node (lf 11208532131) (lf 819738701508034584) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044291) (lf 8486421102795223040044) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108541542600) (lf 8634103167064992415834) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1695903) (lf 1035913683047514123) (lf 1044931881579446308) (lf 1695903)) (node (lf 8633913991695749628042) (lf 7527046286976412385308) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114362968260748) (lf 954863184077553718) (lf 114362968260748) (lf 114362968260748)) (node (lf 2023639) (lf 13154345028) (lf 2023639) (lf 2023639))) (node (node (lf 47830836387863) (lf 981894675969933319) (lf 14899675230) (lf 47830836387863)) (node (lf 12349374612) (lf 981870488190664732) (lf 12349374612) (lf 12349374612)) (node (lf 46734814781461) (lf 1035930175722487866) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195163) (lf 81373255860236) (lf 3195163) (lf 3195163))) (node (node (lf 8043618172539877081226) (lf 128651921014880) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1597507) (lf 1026937269984591912) (lf 1597507) (lf 1597507)) (node (lf 193520556703776) (lf 8412697194487219961932) (lf 193520556703776) (lf 193520556703776)) (node (lf 3440973) (lf 7674755343157132083220) (lf 3440973) (lf 3440973)))) (node (node (node (lf 84122371432581) (lf 109960223064075) (lf 6493992592248802672672) (lf 84122371432581)) (node (lf 11611185315) (lf 900803495874592792) (lf 11611185315) (lf 11611185315)) (node (lf 114912455614601) (lf 981879283209945132) (lf 114912455614601) (lf 114912455614601)) (node (lf 129207784521898) (lf 128650914381920) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 11879456909) (lf 126450682626059) (lf 108862791794726) (lf 11879456909)) (node (lf 97318390243469) (lf 819740900531290140) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966989007) (lf 100063075106870) (lf 14966989007) (lf 14966989007)) (node (lf 2023615) (lf 5682272789415183171592) (lf 2023615) (lf 2023615))) (node (node (lf 7895918115861830975622) (lf 1026932874287022156) (lf 8781541999571487998020) (lf 7895918115861830975622)) (node (lf 135802505322663) (lf 85769960947740) (lf 135802505322663) (lf 135802505322663)) (node (lf 12618104422856248672278) (lf 918844281589432392) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3408169) (lf 7453205258689818394636) (lf 3408169) (lf 3408169))) (node (node (lf 720662262378037388) (lf 125353386246244) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 46734412128323) (lf 128649974775848) (lf 46734412128323) (lf 46734412128323)) (node (lf 15772442787) (lf 1053954470507790412) (lf 15772442787) (lf 15772442787)) (node (lf 3490135) (lf 7305649325995941199894) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1597573) (lf 3359079) (lf 108861718052886) (lf 1597573)) (node (lf 10671579287) (lf 702645111196188696) (lf 10671579287) (lf 10671579287)) (node (lf 125907840344261) (lf 819749697698054188) (lf 125907840344261) (lf 125907840344261)) (node (lf 13208400242012121219110) (lf 1026937270790029396) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 81000834017453136398098442) (lf 83571944194072) (lf 7674701306558673305632) (lf 81000834017453136398098442)) (node (lf 8486322024707295297670) (lf 1026904284635856920) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206509478091) (lf 7379535399074901999670) (lf 129206509478091) (lf 129206509478091)) (node (lf 958563) (lf 792721503199559712) (lf 958563) (lf 958563))) (node (node (lf 1220629) (lf 94567060668460) (lf 936849889374634032) (lf 1220629)) (node (lf 16040468655) (lf 8043681221830785957916) (lf 16040468655) (lf 16040468655)) (node (lf 101553310987325458780586000) (lf 900822188109135930) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3178761) (lf 91268592222216) (lf 3178761) (lf 3178761))) (node (node (lf 720660063086346376) (lf 116556286296071) (lf 114362765934666) (lf 720660063086346376)) (node (lf 4094124077) (lf 100063074762792) (lf 4094124077) (lf 4094124077)) (node (lf 122610245066907) (lf 8412697192288196706376) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391803) (lf 8781541968785162420236) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409392645) (lf 3457393) (lf 8191075029336124031002) (lf 1409392645)) (node (lf 6509830161) (lf 7379472332187444281368) (lf 6509830161) (lf 6509830161)) (node (lf 56630687899719) (lf 8043681230626878980140) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143297191) (lf 8634103164865969160278) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187979) (lf 837755296490422283) (lf 15570567200) (lf 1187979)) (node (lf 102816082665643) (lf 900805692213231644) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388872717) (lf 7822338321638029361206) (lf 44535388872717) (lf 44535388872717)) (node (lf 16510632146) (lf 882802292242808880) (lf 16510632146) (lf 16510632146))) (node (node (lf 10268876933) (lf 900822189384204346) (lf 1044949474571059248) (lf 10268876933)) (node (lf 7583703057) (lf 8412670146501176623132) (lf 7583703057) (lf 7583703057)) (node (lf 6107586579) (lf 954865383637680186) (lf 6107586579) (lf 6107586579)) (node (lf 3178773) (lf 7674755336560062316552) (lf 3178773) (lf 3178773))) (node (node (lf 120407194837147) (lf 1035947767908483083) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325087) (lf 1035937872303685672) (lf 12819325087) (lf 12819325087)) (node (lf 122610245099727) (lf 109959216758856) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227973) (lf 7305676346494193844244) (lf 3227973) (lf 3227973)))) (node (node (node (lf 188423) (lf 3539321) (lf 7674728324857902694426) (lf 188423)) (node (lf 15235080355) (lf 819738702581776408) (lf 15235080355) (lf 15235080355)) (node (lf 8486466154191170060422) (lf 7896161321232462676012) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 61030076604459) (lf 1035947769116541018) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1140957193) (lf 85770967646236) (lf 108862657576996) (lf 1140957193)) (node (lf 26941055131661) (lf 774704904257503260) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 8412679167994082541622) (lf 5436465227) (lf 5436465227)) (node (lf 16577650871) (lf 13959602256) (lf 16577650871) (lf 16577650871))) (node (node (lf 84023517546408279848181766) (lf 109960223260744) (lf 130857454469230) (lf 84023517546408279848181766)) (node (lf 34638307680279) (lf 1053928081825988636) (lf 34638307680279) (lf 34638307680279)) (node (lf 1531287650685190164) (lf 8634103149472806371386) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3391773) (lf 7453160222693544607756) (lf 3391773) (lf 3391773))) (node (node (lf 33537319477275) (lf 8053850119) (lf 33537319477275) (lf 33537319477275)) (node (lf 5033746499) (lf 981902372551442472) (lf 5033746499) (lf 5033746499)) (node (lf 6778806339) (lf 981896877006602316) (lf 6778806339) (lf 6778806339)) (node (lf 3178833) (lf 7010456384819777716246) (lf 3178833) (lf 3178833)))) (node (node (node (lf 900803497552822404) (lf 128652189450247) (lf 7305658338692754096160) (lf 900803497552822404)) (node (lf 15369347237) (lf 918817894920978456) (lf 15369347237) (lf 15369347237)) (node (lf 128106595131529) (lf 981879284283686956) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129856929871) (lf 1053967665184194660) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14026940553) (lf 9329115176) (lf 96768432144426) (lf 14026940553)) (node (lf 95119165653132) (lf 819740901605031964) (lf 95119165653132) (lf 95119165653132)) (node (lf 16040714443) (lf 1026920778115612726) (lf 16040714443) (lf 16040714443)) (node (lf 16577847519) (lf 1044917586049024008) (lf 16577847519) (lf 16577847519))) (node (node (lf 1253401) (lf 112159246647372) (lf 1044949475913236548) (lf 1253401)) (node (lf 1107986675685179542) (lf 918828887084204072) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 135804653068487) (lf 918844282663174216) (lf 135804653068487) (lf 135804653068487)) (node (lf 3162411) (lf 1044925282898968588) (lf 3162411) (lf 3162411))) (node (node (lf 87971467526284) (lf 126452897808486) (lf 87971467526284) (lf 87971467526284)) (node (lf 55530505183301) (lf 1053967664244621352) (lf 55530505183301) (lf 55530505183301)) (node (lf 1603345245797105700) (lf 8412679184486756958292) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3473755) (lf 828755799991205910) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 548869) (lf 3375457) (lf 1044931880639922198) (lf 548869)) (node (lf 6375612447) (lf 128651921129578) (lf 6375612447) (lf 6375612447)) (node (lf 55531042021381) (lf 128650377510952) (lf 55531042021381) (lf 55531042021381)) (node (lf 125909316706469) (lf 8486484175180238897236) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 352267) (lf 774702707851493400) (lf 1044928582776078368) (lf 352267)) (node (lf 30239724216359) (lf 8634031073187070640152) (lf 30239724216359) (lf 30239724216359)) (node (lf 1044945627757707400) (lf 94565516967980) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943847) (lf 9127813128) (lf 16040943847) (lf 16040943847))) (node (node (lf 1204243) (lf 954857684640038919) (lf 7453376411968333201450) (lf 1204243)) (node (lf 4228259887) (lf 7896044218846057807900) (lf 4228259887) (lf 4228259887)) (node (lf 1712209) (lf 1053942375879884854) (lf 1712209) (lf 1712209)) (node (lf 3162371) (lf 6125039683181291503624) (lf 3162371) (lf 3162371))) (node (node (lf 1261025489527685140) (lf 116554675683335) (lf 111063962566726) (lf 1261025489527685140)) (node (lf 34638710399003) (lf 1026915279751708712) (lf 34638710399003) (lf 34638710399003)) (node (lf 1108003719927611542) (lf 8486457146985404858440) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3375405) (lf 1044928581433901068) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1204363) (lf 3359083) (lf 114359276273686) (lf 1204363)) (node (lf 14966841503) (lf 702645112806801432) (lf 14966841503) (lf 14966841503)) (node (lf 125908377247941) (lf 7896044227642150830124) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805726957799) (lf 1053958869091172436) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 95118293049477) (lf 1035911484024225803) (lf 1044942876427452448) (lf 95118293049477)) (node (lf 10920688686960707141640) (lf 8486529178191163850776) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 129207314800843) (lf 8412553067204515938358) (lf 129207314800843) (lf 129207314800843)) (node (lf 974899) (lf 1071944680097038368) (lf 974899) (lf 974899))) (node (node (lf 83418980732527781374738436) (lf 954863182198259723) (lf 104465416306736) (lf 83418980732527781374738436)) (node (lf 16040452263) (lf 900805694897848348) (lf 16040452263) (lf 16040452263)) (node (lf 114912791199944) (lf 8412634134196832010298) (lf 114912791199944) (lf 114912791199944)) (node (lf 3195149) (lf 96766150443016) (lf 3195149) (lf 3195149))) (node (node (lf 1269787) (lf 1026938371845161046) (lf 130855440597066) (lf 1269787)) (node (lf 1564735) (lf 963872580610506792) (lf 1564735) (lf 1564735)) (node (lf 122060489179290) (lf 1026930672914923592) (lf 122060489179290) (lf 122060489179290)) (node (lf 3309887) (lf 15570403340) (lf 3309887) (lf 3309887)))) (node (node (node (lf 10000343173) (lf 3391859) (lf 828755800259641370) (lf 10000343173)) (node (lf 88521290514584) (lf 8412490000317058220056) (lf 88521290514584) (lf 88521290514584)) (node (lf 98531217821735768226848774) (lf 900814490990870572) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076843046387410583718) (lf 117655798153302) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1302667) (lf 954848892238331932) (lf 1044926384021225508) (lf 1302667)) (node (lf 129204361715875) (lf 1026906483658653724) (lf 129204361715875) (lf 129204361715875)) (node (lf 114912724082885) (lf 918834387058524214) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121147495) (lf 999895882152001584) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295474325) (lf 1053944576715079738) (lf 127556503666756) (lf 14295474325)) (node (lf 11879694480) (lf 963856088607408156) (lf 11879694480) (lf 11879694480)) (node (lf 14698602707) (lf 981886979791339578) (lf 14698602707) (lf 14698602707)) (node (lf 3227927) (lf 122054918258696) (lf 3227927) (lf 3227927))) (node (node (lf 120407194820755) (lf 125351037239303) (lf 120407194820755) (lf 120407194820755)) (node (lf 4094042145) (lf 112156629106728) (lf 4094042145) (lf 4094042145)) (node (lf 14967038159) (lf 954875279242330188) (lf 14967038159) (lf 14967038159)) (node (lf 3293511) (lf 7305793440084505690132) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1368199) (lf 3416479) (lf 7674755346455666966554) (lf 1368199)) (node (lf 55528357404707) (lf 8412553050711841521688) (lf 55528357404707) (lf 55528357404707)) (node (lf 40136939708425) (lf 954857686519414828) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411962059) (lf 1053967664244621408) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 3288473609) (lf 109960223064104) (lf 96768163708966) (lf 3288473609)) (node (lf 11068316686594672508964) (lf 774704905868115996) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 6375989323) (lf 981884780768084022) (lf 6375989323) (lf 6375989323)) (node (lf 1007723) (lf 7231754255613330292744) (lf 1007723) (lf 1007723))) (node (node (lf 100615985504407) (lf 1053952273296474184) (lf 114361960628286) (lf 100615985504407)) (node (lf 11437512784544503578646) (lf 1026906484464451612) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 117112082825364) (lf 1035930176930496570) (lf 117112082825364) (lf 117112082825364)) (node (lf 3211553) (lf 7305604284502109274124) (lf 3211553) (lf 3211553))) (node (node (lf 33537050976269) (lf 1035953265466703883) (lf 33537050976269) (lf 33537050976269)) (node (lf 13624729795) (lf 119853210615848) (lf 13624729795) (lf 13624729795)) (node (lf 15772459235) (lf 8486529206778466173004) (lf 15772459235) (lf 15772459235)) (node (lf 3391829) (lf 828750302432985110) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548883) (lf 3514795) (lf 1071957876451164182) (lf 548883)) (node (lf 4228112407) (lf 702645107438092312) (lf 4228112407) (lf 4228112407)) (node (lf 112713432342723) (lf 7379517379178834346028) (lf 112713432342723) (lf 112713432342723)) (node (lf 1044961022799544484) (lf 1026937269984690260) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 1400971) (lf 837753102903230488) (lf 96767761055776) (lf 1400971)) (node (lf 88859811120682653817520134) (lf 8412679151501408124952) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 50033081294923) (lf 1026915280557473836) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911023) (lf 792710508485935116) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 94567060471852) (lf 111062083518506) (lf 10134659219)) (node (lf 7449468971) (lf 8486340029205837201436) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395977) (lf 7822320309438543102010) (lf 53331750395977) (lf 53331750395977)) (node (lf 3260675) (lf 1044923083607244808) (lf 3260675) (lf 3260675))) (node (node (lf 101715631349911) (lf 1026937272601968724) (lf 114362497499206) (lf 101715631349911)) (node (lf 94905178115550791936065562) (lf 900819985864507432) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52232909905995) (lf 8043744296414825070664) (lf 52232909905995) (lf 52232909905995)) (node (lf 3522861) (lf 8191147079233580695564) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597587) (lf 3539307) (lf 130851950936086) (lf 1597587)) (node (lf 6509830175) (lf 954846689523728408) (lf 6509830175) (lf 6509830175)) (node (lf 8412670172896167502018) (lf 8486340038001930223660) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 135805324288167) (lf 8634058128869695373398) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 6346382602072256233604) (lf 83571944390680) (lf 8781541979780278698016) (lf 6346382602072256233604)) (node (lf 1400875) (lf 1035911485232824344) (lf 1400875) (lf 1400875)) (node (lf 8634058124478226456714) (lf 7822320307239519846454) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 811091) (lf 936839989810561062) (lf 811091) (lf 811091))) (node (node (lf 10268876947) (lf 1035927978913873974) (lf 7453376415266868084784) (lf 10268876947)) (node (lf 62125695688745) (lf 8412634117704157593628) (lf 62125695688745) (lf 62125695688745)) (node (lf 1728595) (lf 918836586618650682) (lf 1728595) (lf 1728595)) (node (lf 3326221) (lf 104462731952136) (lf 3326221) (lf 3326221))) (node (node (lf 50031738740763) (lf 117656804786262) (lf 130855843250256) (lf 50031738740763)) (node (lf 4228309039) (lf 1035930175722176552) (lf 4228309039) (lf 4228309039)) (node (lf 53332690034775) (lf 8486529204579442917448) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440961) (lf 84672327663636) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 7305703371390492999706) (lf 11074117765)) (node (lf 2617548835) (lf 7379517368183718068248) (lf 2617548835) (lf 2617548835)) (node (lf 118211393167559) (lf 8043699245025388494892) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108541542600) (lf 119854284406874) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1433735) (lf 1026906483658555399) (lf 828759099465662500) (lf 1433735)) (node (lf 8633859947400709554314) (lf 6715389547731715719196) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114362968260804) (lf 954863183003811894) (lf 114362968260804) (lf 114362968260804)) (node (lf 7986798647) (lf 15570763893) (lf 7986798647) (lf 7986798647))) (node (node (lf 30238247673875) (lf 954873077803057159) (lf 127556906319946) (lf 30238247673875)) (node (lf 12416491669) (lf 963856090218020892) (lf 12416491669) (lf 12416491669)) (node (lf 14698569875) (lf 981886980865081402) (lf 14698569875) (lf 14698569875)) (node (lf 3490073) (lf 7231790286609372577804) (lf 3490073) (lf 3490073))) (node (node (lf 8043492070650799079562) (lf 126452897726560) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1441185969645944864) (lf 112158239719464) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 193520556818512) (lf 8634040108973627719756) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244363) (lf 1044942875622146068) (lf 3244363) (lf 3244363)))) (node (node (node (lf 79790579942186610048679940) (lf 3539325) (lf 15570518042) (lf 79790579942186610048679940)) (node (lf 88255274378863047984037892) (lf 7896107267041817853976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128106595147973) (lf 8634040091381441675308) (lf 128106595147973) (lf 128106595147973)) (node (lf 130857656139978) (lf 126451354222688) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 5436219409) (lf 9060483112) (lf 1044939578295173158) (lf 5436219409)) (node (lf 97318390292645) (lf 7822239228152575868956) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 981884782378696758) (lf 7449862223) (lf 7449862223)) (node (lf 208915397509180) (lf 1044912088490803208) (lf 208915397509180) (lf 208915397509180))) (node (node (lf 118209782145171) (lf 981896878013235276) (lf 108864805060676) (lf 118209782145171)) (node (lf 101717107859607) (lf 1035913684256079900) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232641372183) (lf 7822338331533634011208) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162407) (lf 6493974566855176880140) (lf 3162407) (lf 3162407))) (node (node (lf 88521223397525) (lf 125353386180708) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235375299) (lf 119854821228584) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 8634112166567665778764) (lf 15504007363) (lf 15504007363)) (node (lf 3539285) (lf 8191075027137100775446) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1138821) (lf 3457381) (lf 7674728322658879438870) (lf 1138821)) (node (lf 10805829783) (lf 7379400274593406222360) (lf 10805829783) (lf 10805829783)) (node (lf 125907840311491) (lf 819749696624312364) (lf 125907840311491) (lf 125907840311491)) (node (lf 56631493189671) (lf 116556286394452) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 80999653353768227677749252) (lf 963853892201398296) (lf 12349341728) (lf 80999653353768227677749252)) (node (lf 1035923583015338118) (lf 8634058094784834912280) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291179273090748661770) (lf 1053936878321745964) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 202317723713584) (lf 10067288086) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 14161207443) (lf 94567060602924) (lf 15570649130) (lf 14161207443)) (node (lf 11879702699) (lf 7527172387765978988572) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192777) (lf 8486403096093294919738) (lf 62128917192777) (lf 62128917192777)) (node (lf 3514795) (lf 1044925282630533128) (lf 3514795) (lf 3514795))) (node (node (lf 101715094446217) (lf 1053958868151468043) (lf 15570878534) (lf 101715094446217)) (node (lf 104466155389082) (lf 100062001020968) (lf 104466155389082) (lf 104466155389082)) (node (lf 12765696389844702937114) (lf 963880278936961096) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3424567) (lf 127555697999884) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409359877) (lf 3342703) (lf 7305631313796454940698) (lf 1409359877)) (node (lf 6509830173) (lf 83570937102360) (lf 6509830173) (lf 6509830173)) (node (lf 8412670172895966150788) (lf 7527172396562072010796) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 127008828350631) (lf 1053959967663194198) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 385041) (lf 774704907143184412) (lf 8191291205416773091360) (lf 385041)) (node (lf 90067113590792198824411146) (lf 774704900767809564) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921925) (lf 8633977046484216512566) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023651) (lf 101166881873968) (lf 2023651) (lf 2023651))) (node (node (lf 14295408787) (lf 1053942375476805643) (lf 111062486171696) (lf 14295408787)) (node (lf 7583703085) (lf 7896161312436369653788) (lf 7583703085) (lf 7583703085)) (node (lf 5704933395) (lf 8486457139288823463994) (lf 5704933395) (lf 5704933395)) (node (lf 3260687) (lf 1044942874816839688) (lf 3260687) (lf 3260687))) (node (node (lf 85232590957989897410068490) (lf 119855827910746) (lf 15973810286) (lf 85232590957989897410068490)) (node (lf 105015911309471) (lf 954873077803057192) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332690001951) (lf 1035937873511891016) (lf 53332690001951) (lf 53332690001951)) (node (lf 3547567) (lf 87970862596116) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 936849887898239002) (lf 13221798021)) (node (lf 11476967587) (lf 8412535036313332006936) (lf 11476967587) (lf 11476967587)) (node (lf 127008023109831) (lf 8633995055385167888428) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638249672) (lf 1026940569324912730) (lf 15638249672) (lf 15638249672))) (node (node (lf 1695919) (lf 1053928081825431563) (lf 127555698196516) (lf 1695919)) (node (lf 1417261) (lf 7822194192156302082076) (lf 1417261) (lf 1417261)) (node (lf 112713499443340) (lf 954863184614424630) (lf 112713499443340) (lf 112713499443340)) (node (lf 2023607) (lf 13288562758) (lf 2023607) (lf 2023607))) (node (node (lf 47832447000599) (lf 981894678989979720) (lf 1900728) (lf 47832447000599)) (node (lf 1343636) (lf 981870488727535644) (lf 1343636) (lf 1343636)) (node (lf 1531287650685304900) (lf 1053944574500405306) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3244315) (lf 5903633720499123699724) (lf 3244315) (lf 3244315))) (node (node (lf 1286173) (lf 128649974775819) (lf 1286173) (lf 1286173)) (node (lf 4765294659) (lf 1053958868151468072) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 8486484170782192386124) (lf 1859683) (lf 1859683)) (node (lf 3457357) (lf 114359142055956) (lf 3457357) (lf 3457357)))) (node (node (node (lf 110511187435657) (lf 117656804573195) (lf 90170691190816) (lf 110511187435657)) (node (lf 125905692565667) (lf 900803496411463704) (lf 125905692565667) (lf 125905692565667)) (node (lf 128106595147913) (lf 8412697176895033917484) (lf 128106595147913) (lf 128106595147913)) (node (lf 1071985919098699946) (lf 8053981280) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14026940557) (lf 128651921014824) (lf 114360350015526) (lf 14026940557)) (node (lf 792728653582860428) (lf 8412535038512355262492) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040730831) (lf 100063611977782) (lf 16040730831) (lf 16040730831)) (node (lf 1958111) (lf 5903633718300100444168) (lf 1958111) (lf 1958111))) (node (node (lf 7896026202252887867526) (lf 1026932874555457612) (lf 111063828348996) (lf 7896026202252887867526)) (node (lf 135802505322647) (lf 819749693805658152) (lf 135802505322647) (lf 135802505322647)) (node (lf 12618104419007622332438) (lf 8412634141893413404744) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3424553) (lf 7674566187574735667212) (lf 3424553) (lf 3424553))) (node (node (lf 87971467575444) (lf 125352379449355) (lf 87971467575444) (lf 87971467575444)) (node (lf 55530505150531) (lf 7516979240) (lf 55530505150531) (lf 55530505150531)) (node (lf 8634112179769926238370) (lf 1053954471044661324) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3359067) (lf 90170020102166) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138823) (lf 3408231) (lf 1044943975268007958) (lf 1138823)) (node (lf 12819095707) (lf 8412417942723020161048) (lf 12819095707) (lf 12819095707)) (node (lf 112713432342661) (lf 819749698234925100) (lf 112713432342661) (lf 112713432342661)) (node (lf 13208400238163494748198) (lf 1026937271326900308) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 112709673787525) (lf 83572212629528) (lf 104464342564896) (lf 112709673787525)) (node (lf 26940786663461) (lf 1035911484024815640) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410282221763) (lf 7527109351664846848054) (lf 120410282221763) (lf 120410282221763)) (node (lf 958547) (lf 792721503602212896) (lf 958547) (lf 958547))) (node (node (lf 46731190509587) (lf 94567329103916) (lf 12349472816) (lf 46731190509587)) (node (lf 11745452199) (lf 900805693824106524) (lf 11745452199) (lf 11745452199)) (node (lf 101553901283135817486237712) (lf 7822338323837052616762) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3211529) (lf 1044926382142177288) (lf 3211529) (lf 3211529))) (node (node (lf 828750302635278484) (lf 116557293224020) (lf 8191291228506517274698) (lf 828750302635278484)) (node (lf 4094124061) (lf 100063611633704) (lf 4094124061) (lf 4094124061)) (node (lf 122610245001371) (lf 8486484168583169130568) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473723) (lf 111060070252556) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 8781370839695903424538) (lf 2483134469)) (node (lf 87046200935750735069642768) (lf 7822194189957278826520) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 56630687883331) (lf 900814489917128748) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805189808295) (lf 1026938370301657174) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1187975) (lf 900805696709787676) (lf 130852622024736) (lf 1187975)) (node (lf 129204361732267) (lf 918820090991149084) (lf 129204361732267) (lf 129204361732267)) (node (lf 1495239061920104516) (lf 7896125297933001785398) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 991349) (lf 909823889604427824) (lf 991349) (lf 991349))) (node (node (lf 117108257235077) (lf 981886982677020730) (lf 122057602613296) (lf 117108257235077)) (node (lf 91882494582086001678942224) (lf 8486457122796149047324) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430150867) (lf 963872581281824826) (lf 14430150867) (lf 14430150867)) (node (lf 3195157) (lf 111059801817096) (lf 3195157) (lf 3195157))) (node (node (lf 102814874558611) (lf 1053962168632688730) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819292335) (lf 1053952271081603112) (lf 12819292335) (lf 12819292335)) (node (lf 14967070935) (lf 8043735291414593568844) (lf 14967070935) (lf 14967070935)) (node (lf 3162439) (lf 7305703368091958116372) (lf 3162439) (lf 3162439)))) (node (node (node (lf 319495) (lf 3187075) (lf 7453376403172240179226) (lf 319495)) (node (lf 15235113123) (lf 819738703118647320) (lf 15235113123) (lf 15235113123)) (node (lf 8486466157489772093574) (lf 8043735273822407524396) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13355992209000575549514) (lf 1053962167089184858) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 2214731789) (lf 85771236081692) (lf 114360215797796) (lf 2214731789)) (node (lf 33538124898341) (lf 8412490002516081475612) (lf 33538124898341) (lf 33538124898341)) (node (lf 5436465223) (lf 8486466144289054965814) (lf 5436465223) (lf 5436465223)) (node (lf 206716307161204) (lf 13959651408) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 84023517546408279781031942) (lf 1026930675263766600) (lf 7453376422963449479230) (lf 84023517546408279781031942)) (node (lf 30239992635415) (lf 85769423945756) (lf 30239992635415) (lf 30239992635415)) (node (lf 117112149942421) (lf 1026922977138868282) (lf 117112149942421) (lf 117112149942421)) (node (lf 3440925) (lf 7674521151578461880332) (lf 3440925) (lf 3440925))) (node (node (lf 15944730714125) (lf 9060679776) (lf 15944730714125) (lf 15944730714125)) (node (lf 13356277955) (lf 117654187327528) (lf 13356277955) (lf 13356277955)) (node (lf 6778806307) (lf 1026932871938179148) (lf 6778806307) (lf 6778806307)) (node (lf 3211601) (lf 7305604289999667413014) (lf 3211601) (lf 3211601)))) (node (node (node (lf 900803498022609030) (lf 9060679691) (lf 91270202834976) (lf 900803498022609030)) (node (lf 15369281669) (lf 7896161310237346398232) (lf 15369281669) (lf 15369281669)) (node (lf 128107132035209) (lf 981879284820557868) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129856929839) (lf 125352379547748) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 11879587985) (lf 837764092583575559) (lf 1044931881982099498) (lf 11879587985)) (node (lf 96768634421388) (lf 819740902141902876) (lf 96768634421388) (lf 96768634421388)) (node (lf 14966972615) (lf 1026920778652483638) (lf 14966972615) (lf 14966972615)) (node (lf 16577847487) (lf 5903651732698609958920) (lf 16577847487) (lf 16577847487))) (node (node (lf 18143619768341) (lf 112159515148364) (lf 15570862148) (lf 18143619768341)) (node (lf 1107989974220062870) (lf 954857684640038952) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122609976533143) (lf 918844283200045128) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195179) (lf 6494001588452941152268) (lf 3195179) (lf 3195179))) (node (node (lf 1302559) (lf 126451354222603) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 125351842578472) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134604253569890156580) (lf 8634040113371674230868) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3490139) (lf 93468555034646) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 155659) (lf 3408225) (lf 8781442895090918227990) (lf 155659)) (node (lf 2080595991) (lf 128652189565034) (lf 2080595991) (lf 2080595991)) (node (lf 97926090784102505085681668) (lf 128650914381864) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108474179749) (lf 8634058127770183745620) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 614411) (lf 774702708119928856) (lf 828759099197227040) (lf 614411)) (node (lf 56628540153895) (lf 954846691403137048) (lf 56628540153895) (lf 56628540153895)) (node (lf 1044949476249747592) (lf 94566053838892) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040943823) (lf 127552476635144) (lf 16040943823) (lf 16040943823))) (node (node (lf 1543675923) (lf 954857688062918700) (lf 7674737340853250474026) (lf 1543675923)) (node (lf 7449485359) (lf 8043618171436002656284) (lf 7449485359) (lf 7449485359)) (node (lf 62127843434573) (lf 1053942376416755766) (lf 62127843434573) (lf 62127843434573)) (node (lf 3187075) (lf 6493974564656153624584) (lf 3187075) (lf 3187075))) (node (node (lf 88520954929301) (lf 116557293027412) (lf 8191264204709729747014) (lf 88520954929301)) (node (lf 34638576050203) (lf 1053936877918584872) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108007568553853078) (lf 8634031099575349706824) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3391789) (lf 828759097855049740) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335435) (lf 3391851) (lf 1044949472826228758) (lf 1335435)) (node (lf 1318945) (lf 774702701744554008) (lf 1318945) (lf 1318945)) (node (lf 117111747289221) (lf 8043618180232095678508) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407277777095) (lf 116556286525524) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112710479093893) (lf 1053925882802143239) (lf 7674737335355692335136) (lf 112710479093893)) (node (lf 1333091880732508196) (lf 8634103130781108699160) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 129207314768067) (lf 8486340043499488362550) (lf 129207314768067) (lf 129207314768067)) (node (lf 1007715) (lf 1071944680499691552) (lf 1007715) (lf 1007715))) (node (node (lf 10182981044251920580612) (lf 963870384875814966) (lf 1044939578966261808) (lf 10182981044251920580612)) (node (lf 16040583343) (lf 900805695434719260) (lf 16040583343) (lf 16040583343)) (node (lf 114912791199888) (lf 8486421110491804434490) (lf 114912791199888) (lf 114912791199888)) (node (lf 3244301) (lf 1044931879700398088) (lf 3244301) (lf 3244301))) (node (node (lf 32437673631771) (lf 1035945571099918422) (lf 1044957172897398858) (lf 32437673631771)) (node (lf 4228341815) (lf 981886979388424232) (lf 4228341815) (lf 4228341815)) (node (lf 120410617757850) (lf 1053952271081799752) (lf 120410617757850) (lf 120410617757850)) (node (lf 3350935) (lf 130851279847436) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3424627) (lf 7305676349792728727578) (lf 11074084997)) (node (lf 88521290514576) (lf 8633850929201975492632) (lf 88521290514576) (lf 88521290514576)) (node (lf 98531217821735768159698950) (lf 900814491527741484) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266164902) (lf 1026940568519573594) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1433739) (lf 963856091224653852) (lf 7305676355290286866468) (lf 1433739)) (node (lf 129205167055019) (lf 1053928081825529884) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912724082829) (lf 918834387595395126) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147479) (lf 127555160940592) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295408773) (lf 102263910498362) (lf 936857586492899398) (lf 14295408773)) (node (lf 11879678096) (lf 8412679153700431380508) (lf 11879678096) (lf 11879678096)) (node (lf 14430134467) (lf 8412697184591615311930) (lf 14430134467) (lf 14430134467)) (node (lf 3277079) (lf 15570370568) (lf 3277079) (lf 3277079))) (node (node (lf 120409073901723) (lf 125353386082400) (lf 120409073901723) (lf 120409073901723)) (node (lf 1441185969645944864) (lf 1026932871938015272) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 14967038111) (lf 8043744298613848326220) (lf 14967038111) (lf 14967038111)) (node (lf 3342663) (lf 7453367392674450538516) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1630343) (lf 3441021) (lf 111061009776666) (lf 1630343)) (node (lf 55528357437477) (lf 8633913979596758794264) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120453641) (lf 954857687056285740) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411962027) (lf 125351842578528) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5435957257) (lf 112159246352424) (lf 1044931881713664038) (lf 5435957257)) (node (lf 11068316686594672508940) (lf 6863008536317934354460) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 7449731147) (lf 8412697182392592056374) (lf 7449731147) (lf 7449731147)) (node (lf 1007707) (lf 7453115184498247565320) (lf 1007707) (lf 1007707))) (node (node (lf 118208171548823) (lf 109960223391816) (lf 15570812990) (lf 118208171548823)) (node (lf 11437512780695877238806) (lf 1026906485001322524) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14295793812) (lf 1053944574903140410) (lf 14295793812) (lf 14295793812)) (node (lf 3277089) (lf 7453178237092054122508) (lf 3277089) (lf 3277089))) (node (node (lf 10478020867438799962132) (lf 1053967664244621319) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 14161600707) (lf 1026940568519524392) (lf 14161600707) (lf 14161600707)) (node (lf 15369789635) (lf 8634103159368411021388) (lf 15369789635) (lf 15369789635)) (node (lf 3424597) (lf 7010483406417541988374) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548899) (lf 3375461) (lf 104463671476246) (lf 548899)) (node (lf 6375596055) (lf 6346382606463792283672) (lf 6375596055) (lf 6375596055)) (node (lf 117111478853827) (lf 7822239236948668891180) (lf 117111478853827) (lf 117111478853827)) (node (lf 125909249589412) (lf 1035944469373648980) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1663115) (lf 900803497418096664) (lf 1044931881311010848) (lf 1663115)) (node (lf 127005875298467) (lf 963853891194765336) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979623499) (lf 1026915281094344748) (lf 58829979623499) (lf 58829979623499)) (node (lf 1076488969238724782) (lf 127552745070604) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10403094675) (lf 1035922479140667403) (lf 114360618450986) (lf 10403094675)) (node (lf 4228243495) (lf 8633913981795782049820) (lf 4228243495) (lf 4228243495)) (node (lf 62127843418185) (lf 8043681238323460374586) (lf 62127843418185) (lf 62127843418185)) (node (lf 3318163) (lf 828752500516749320) (lf 3318163) (lf 3318163))) (node (node (lf 101715094462601) (lf 1035944471588290644) (lf 8191291226307494019142) (lf 101715094462601)) (node (lf 105015911211163) (lf 954863182198259752) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909840411) (lf 963880277863219272) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309873) (lf 1044931879968833548) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597603) (lf 3162479) (lf 1071984264730230806) (lf 1597603)) (node (lf 2214830105) (lf 83569326489624) (lf 2214830105) (lf 2214830105)) (node (lf 7822338331541218279556) (lf 8633913990591875072044) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108608413863) (lf 981902374027870294) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7526974222789667537028) (lf 83572212826136) (lf 7674755349754201849888) (lf 7526974222789667537028)) (node (lf 58827831877675) (lf 1053925883205468184) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058123378647646346) (lf 7896107283534492270646) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 811059) (lf 11141079078) (lf 811059) (lf 811059))) (node (node (lf 117108257235091) (lf 1035927976698888203) (lf 7674737344151785357360) (lf 117108257235091)) (node (lf 7583703087) (lf 8486421093999130017820) (lf 7583703087) (lf 7583703087)) (node (lf 5839167571) (lf 8043735281518988918842) (lf 5839167571) (lf 5839167571)) (node (lf 3162383) (lf 7453367386077380771848) (lf 3162383) (lf 3162383))) (node (node (lf 50031738707987) (lf 117656804851798) (lf 1071984268622544976) (lf 50031738707987)) (node (lf 4228309023) (lf 1053944574500093992) (lf 4228309023) (lf 4228309023)) (node (lf 53332690034767) (lf 8634103157169387765832) (lf 53332690034767) (lf 53332690034767)) (node (lf 3473729) (lf 6493974571253223391252) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221601413) (lf 3375481) (lf 7674638252865355120666) (lf 13221601413)) (node (lf 2885984291) (lf 7527091320773662916632) (lf 2885984291) (lf 2885984291)) (node (lf 127007486189767) (lf 918828888426643500) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638249700) (lf 119854821277786) (lf 15638249700) (lf 15638249700))) (node (node (lf 1695879) (lf 1026906483658555403) (lf 7305703376888051138596) (lf 1695879)) (node (lf 8633913991695816810634) (lf 6862963500321660567580) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 936861435992506508) (lf 8412670160794827784246) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7986667575) (lf 15570763899) (lf 7986667575) (lf 7986667575))) (node (node (lf 47830433718291) (lf 954873077803057163) (lf 13960151120) (lf 47830433718291)) (node (lf 1507492) (lf 8412697168098940895260) (lf 1507492) (lf 1507492)) (node (lf 8043744303020015894674) (lf 981886981401952314) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3522841) (lf 7453151215494289850380) (lf 3522841) (lf 3522841))) (node (node (lf 8043618172539944263818) (lf 126450683084811) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 175926021586976) (lf 981901273039798312) (lf 175926021586976) (lf 175926021586976)) (node (lf 193520556818464) (lf 963882477960216652) (lf 193520556818464) (lf 193520556818464)) (node (lf 3342667) (lf 108861583835156) (lf 3342667) (lf 3342667)))) (node (node (node (lf 79791760533807327459983364) (lf 3383707) (lf 130852219371546) (lf 79791760533807327459983364)) (node (lf 10773348921001831055364) (lf 900803494800850968) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 110514274869385) (lf 963864885774172204) (lf 110514274869385) (lf 110514274869385)) (node (lf 130857656139946) (lf 126451891093600) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 9731940489) (lf 125353386082344) (lf 1044942876830105638) (lf 9731940489)) (node (lf 97318390292621) (lf 7896026204447548293148) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448523) (lf 1026920777310273590) (lf 14027448523) (lf 14027448523)) (node (lf 2023663) (lf 81372987424776) (lf 2023663) (lf 2023663))) (node (node (lf 118209782210711) (lf 112156629106695) (lf 8191246189211708604484) (lf 118209782210711)) (node (lf 135802102669479) (lf 1053928082228723740) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 7896125307828606435400) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211559) (lf 7231844329804901122060) (lf 3211559) (lf 3211559))) (node (node (lf 88521223397517) (lf 125353654616164) (lf 88521223397517) (lf 88521223397517)) (node (lf 8338874188302428700867) (lf 125351037239336) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007331) (lf 1035940071998275660) (lf 15504007331) (lf 15504007331)) (node (lf 3359063) (lf 1044923084546768918) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204357) (lf 3506533) (lf 1044942875756363798) (lf 1204357)) (node (lf 12819112095) (lf 7822122132363240767512) (lf 12819112095) (lf 12819112095)) (node (lf 125908377182403) (lf 8412535047308448284716) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808136231) (lf 8486529211176512684116) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81000833945388945089052676) (lf 981868290710913048) (lf 127555698163744) (lf 81000833945388945089052676)) (node (lf 1035927981061849222) (lf 981868289167409176) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385788735498) (lf 1053936878858616876) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657386792661942320) (lf 10067337238) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14161240211) (lf 94567329038380) (lf 130853293113386) (lf 14161240211)) (node (lf 11879702695) (lf 7822320292945868685340) (lf 11879702695) (lf 11879702695)) (node (lf 53331750363153) (lf 8633977048683239768122) (lf 53331750363153) (lf 53331750363153)) (node (lf 3547567) (lf 828753600028393480) (lf 3547567) (lf 3547567))) (node (node (lf 101715631349897) (lf 1053958870366240852) (lf 130855172161606) (lf 101715631349897)) (node (lf 12550750362) (lf 1035927976698888232) (lf 12550750362) (lf 12550750362)) (node (lf 12765696388194831515674) (lf 963880279473832008) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3522871) (lf 7674737324360576057356) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483101701) (lf 3408241) (lf 7674566195271317061658) (lf 2483101701)) (node (lf 2214797329) (lf 6715389545532692463640) (lf 2214797329) (lf 2214797329)) (node (lf 8412670172896167501956) (lf 7822320301741961707564) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 135805726941383) (lf 117655261151318) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 647215) (lf 819740903148535836) (lf 8781587015776552484896) (lf 647215)) (node (lf 90068884478223274941366282) (lf 819740897712603164) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921869) (lf 900819988549009462) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023635) (lf 101166881923120) (lf 2023635) (lf 2023635))) (node (node (lf 10537345173) (lf 100063611633671) (lf 1044946176036126768) (lf 10537345173)) (node (lf 3288670225) (lf 8043735265026314502172) (lf 3288670225) (lf 3288670225)) (node (lf 6107619411) (lf 8634031091878768312378) (lf 6107619411) (lf 6107619411)) (node (lf 3293455) (lf 108860778528776) (lf 3293455) (lf 3293455))) (node (node (lf 87421711769747) (lf 119853210615819) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819325111) (lf 981894675969933352) (lf 12819325111) (lf 12819325111)) (node (lf 52232909938767) (lf 1053952271484534856) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178821) (lf 1044923084412551188) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1105927) (lf 3473785) (lf 127555698114586) (lf 1105927)) (node (lf 15235063971) (lf 8486322012608304431128) (lf 15235063971) (lf 15235063971)) (node (lf 7896134315035445444742) (lf 918828889500385324) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638233288) (lf 1026940569861783642) (lf 15638233288) (lf 15638233288))) (node (node (lf 7600842271574581133446) (lf 1053928084040663068) (lf 7305766427282834440228) (lf 7600842271574581133446)) (node (lf 26941055131685) (lf 7895981168451274506268) (lf 26941055131685) (lf 26941055131685)) (node (lf 114362968211596) (lf 8043744286519220420662) (lf 114362968211596) (lf 114362968211596)) (node (lf 16577781975) (lf 936859781019861066) (lf 16577781975) (lf 16577781975))) (node (node (lf 84022336846697872777953286) (lf 981894675969933323) (lf 15973417070) (lf 84022336846697872777953286)) (node (lf 12349374612) (lf 1026906483659112476) (lf 12349374612) (lf 12349374612)) (node (lf 1531287650685304852) (lf 102262098362426) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3277083) (lf 828744804203675660) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236565) (lf 128652189450336) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033730115) (lf 116555749425192) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 8634058123372137234508) (lf 6913040483) (lf 6913040483)) (node (lf 3490125) (lf 15570468884) (lf 3490125) (lf 3490125)))) (node (node (node (lf 684626317392527492) (lf 9060483083) (lf 6494001599448057430048) (lf 684626317392527492)) (node (lf 15369281699) (lf 918817893310365720) (lf 15369281699) (lf 15369281699)) (node (lf 128107132035269) (lf 8486484153190006341676) (lf 128107132035269) (lf 128107132035269)) (node (lf 1957999) (lf 1035953266674679908) (lf 1957999) (lf 1957999))) (node (node (lf 10805715081) (lf 9060614184) (lf 15570616358) (lf 10805715081)) (node (lf 96768634470564) (lf 8486322014807327686684) (lf 96768634470564) (lf 96768634470564)) (node (lf 13893198023) (lf 8486529194683838267446) (lf 13893198023) (lf 13893198023)) (node (lf 1958079) (lf 82472499068936) (lf 1958079) (lf 1958079))) (node (node (lf 7896026205551489900678) (lf 1035940071326973963) (lf 1044946177378304068) (lf 7896026205551489900678)) (node (lf 1107989974287311014) (lf 837764092583575592) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 122609976631495) (lf 8486421118188385828936) (lf 122609976631495) (lf 122609976631495)) (node (lf 3457321) (lf 87970325725196) (lf 3457321) (lf 3457321))) (node (node (lf 87971467575436) (lf 125353654681700) (lf 87971467575436) (lf 87971467575436)) (node (lf 55531042021443) (lf 8053850152) (lf 55531042021443) (lf 55531042021443)) (node (lf 1876069) (lf 112158240014412) (lf 1876069) (lf 1876069)) (node (lf 3391835) (lf 91269531746326) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204359) (lf 3424615) (lf 7674755344256643710998) (lf 1204359)) (node (lf 14966579355) (lf 8486204919017992585240) (lf 14966579355) (lf 14966579355)) (node (lf 125908377215173) (lf 7379535393577343860780) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407277777123) (lf 8634112170965712289876) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 95118293082253) (lf 1026904286984699928) (lf 7453367399271520305184) (lf 95118293082253)) (node (lf 22542605918217) (lf 1053925882802733080) (lf 22542605918217) (lf 22542605918217)) (node (lf 129206375243971) (lf 7822257256844736544822) (lf 129206375243971) (lf 129206375243971)) (node (lf 1007735) (lf 936836691678330912) (lf 1007735) (lf 1007735))) (node (node (lf 46731190542357) (lf 900819990092513334) (lf 127555698294832) (lf 46731190542357)) (node (lf 12819226795) (lf 8412616103305648078876) (lf 12819226795) (lf 12819226795)) (node (lf 101553901350691461298454544) (lf 7896125300132025040954) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3227913) (lf 93467615510536) (lf 3227913) (lf 3227913))) (node (node (lf 828746454143238280) (lf 116556286296075) (lf 1044949476315889738) (lf 828746454143238280)) (node (lf 499757) (lf 900822184887795752) (lf 499757) (lf 499757)) (node (lf 120410684874907) (lf 8634058121173113978952) (lf 120410684874907) (lf 120410684874907)) (node (lf 3506491) (lf 114358605185036) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630618117) (lf 3506545) (lf 7305649328194964455450) (lf 4630618117)) (node (lf 88521357631641) (lf 7895981166252251250712) (lf 88521357631641) (lf 88521357631641)) (node (lf 56630687948871) (lf 8412616112101741101100) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266394310) (lf 1026938370838528086) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1302673) (lf 918820090991050763) (lf 828753601907441700) (lf 1302673)) (node (lf 102815948431523) (lf 954848888546983964) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495239061920104460) (lf 8043699250522946633782) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 958565) (lf 936845487368699952) (lf 958565) (lf 958565))) (node (node (lf 14295441557) (lf 102263641866298) (lf 15570698288) (lf 14295441557)) (node (lf 97318457409680) (lf 8634031075386093895708) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698586323) (lf 8412679170193105797178) (lf 14698586323) (lf 14698586323)) (node (lf 3227925) (lf 1044946173351772168) (lf 3227925) (lf 3227925))) (node (node (lf 120407060603027) (lf 119855828041818) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819292319) (lf 109958679560232) (lf 12819292319) (lf 12819292319)) (node (lf 122610245099679) (lf 8412670172889455689804) (lf 122610245099679) (lf 122610245099679)) (node (lf 3211591) (lf 96766955749396) (lf 3211591) (lf 3211591)))) (node (node (node (lf 581639) (lf 3219847) (lf 7674737332057157451802) (lf 581639)) (node (lf 1017906985415508131) (lf 7379535382582227583000) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 8486466157489704943750) (lf 954857685445673004) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13355992209000575549482) (lf 1053962167626055770) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 3288473613) (lf 94567060045864) (lf 15570599972) (lf 3288473613)) (node (lf 24741897609229) (lf 8486276978811053899804) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 8634040096878999814198) (lf 6376005711) (lf 6376005711)) (node (lf 206716307161204) (lf 14899175518) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 87421443301523) (lf 1035937874518523976) (lf 7674737351848366751806) (lf 87421443301523)) (node (lf 34638307581975) (lf 85769960816668) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295908548) (lf 1026922977675739194) (lf 14295908548) (lf 14295908548)) (node (lf 3490077) (lf 82472767504396) (lf 3490077) (lf 3490077))) (node (node (lf 33537051025429) (lf 8053850123) (lf 33537051025429) (lf 33537051025429)) (node (lf 13624713411) (lf 1026938369496236072) (lf 13624713411) (lf 13624713411)) (node (lf 7181492323) (lf 1053954470105055308) (lf 7181492323) (lf 7181492323)) (node (lf 3244369) (lf 1044919786011836438) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1138699) (lf 702645113813434392) (lf 1044926383752790048) (lf 1138699)) (node (lf 1026915284114751620) (lf 8043735262827291246616) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044949476249747652) (lf 1026915279752134700) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 62129856897071) (lf 1053968764695822438) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14027071633) (lf 900814492534374444) (lf 12349423658) (lf 14027071633)) (node (lf 1433647) (lf 7379535384781250838556) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 8634112154473037873206) (lf 16040714439) (lf 16040714439)) (node (lf 16577716415) (lf 6493947543058389352456) (lf 16577716415) (lf 16577716415))) (node (node (lf 13745439023113) (lf 963886877818667092) (lf 130855037943876) (lf 13745439023113)) (node (lf 12416639129) (lf 963864884028997672) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568553951430) (lf 8043735289215570313288) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3244331) (lf 1044926382410612748) (lf 3244331) (lf 3244331))) (node (node (lf 2214846491) (lf 126452897874022) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 125352379449384) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603345245796859940) (lf 963886876006727764) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3539291) (lf 1044928582104989718) (lf 3539291) (lf 3539291)))))))
set_option maxRecDepth 524288 in
private def p40760 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e205cc73501714c06023920ea5ff040427880d6a5fb14bc8f452fb89e6035a6e3c56d1b8d1c3e3878098a5f31a4428e52f78f7a1c6a97ac8410f6a1ecc1e852f386124a3a978c7bf0f97217c3e552ef811a0c5406b44ad811e12b2955c0b925560562258c08f09610a261af8288a5db00cc04c52eb8e3e1dfa973c4db00b20f6c97352e980b24b9e23384428e671ccc05c47db8fb61472399c7330e3e01c239cc73901714b3e1a683788a3f01640c0815886c3172c28f435b86c20d6c8f4472f8e5e02e2949d29305151e8e3d180b8908b219442286b28ee302549678770a55f016414f803700d94a660c080e305420c0c144528786fe0de2390c0d101964a1a144c0590e42200c3b882890016000c94c472180b21c843a492ae8f471cd441987a2a537004405c929b0e111e0e40187828f7721343dd51fd821a4aea3e3c7a70f8d1c3e38780b88e631cc405c451f8172147c8fe872ea5cb00d402c80e303ae01bc971c73d02454b8696683d0a547094c95152df80b2036c04a806f25bb1c7c39342b5870e0ad296dc5370b5a164a963c065258d4b6604282b4a5af0a9c96ac77710ad4b4e1cf833107a11e6e432879a8fc31f843d3872ca5a31e0c967c8030e551f1604480f305e61f12966c8530f594b2e13083548dbf1b7c964c6ed10a221944314777907a1dda03bc0bf019601da370c6bd0a621b8238ac7150fd54b1e18b92868fef21943fb52c586720f223d4c7450efd1e663cc886f0f51214e42a88528e6f1cdc05c52c382360d423f2c8650fc94b0609b8350a57f0f2438cc7190f311cf639e885f0e394af627a80d68e0f03bc383528b817e031494552bb80c608841b581708efb0adc05c929b0ef91dee42e877a8e3f213438f52b780ba0a8495b52b990de1e6295bc03500d91c9642f8724a3d31acc37691e910851f1602680ac8edf1dbc3b6c85f0ef91c3e397885d0e451c1e0448043015900163b687710e0e1c3c38d87c500094ad639980b8800b001403852b38172110c39987c1909a1f02958c10b25514abe036800102ad482e023920a80ef011403b52ad89de035a954d2a901711d164268744a5571d144268732a5531cd43a381568f1f1c3c3c74005800a110a3a0c85d0e814a9e02d803701c60604952c06d251b02e4946871aa5470c8c032836905251d5e4198756a52f4a5c3b652a1840e055a94fc85d0ed94a7603080768ea7217c3a947bd90ba1ef294dc85f0e611d8e3b1823c839f022c0e7529982ae01b43a0929790ba1c6a3b2c1230eca4a5642f873ca52302349485217811e485a413c865104d4a4e3b880b90e1e1cda948c31f059d074e04581d2a51f094414441d38226074a946c85d0e5d4a2e02580aca5130194191928784a60a4a03dc06100f54a16032832304a60a5241dc6950e271c4c41d4479809211e2941c50509994a0604581d2a4ff145491b47978832157a38bc7170f2d49f612d86ba8dc3155c3f586e10e2b1c5442c47a98f520f2a93dc16906f549e605084d6a4ef1b1436e52758356079a939c24103f5492e92587988e23214c38887ad079149c6365843b0ae111ae28a846aa4df095c01847198e321ea2936c5cf0d8214bc40487e70aad49ae12a804d04fd49a629e9267828a1582932c3cb06ca498e3d4879190de1e42930c51124bf0a1c87a525d896a46f292dc53d24b304e42b05257827e0d4292ac15506c9211e42386b2a4a71d743f3c8550fcd1fd63fa886f0eb11d3638a874ca4a31ff4406879ea49f1f8c926c86f0fe9492e437884ea493164c35987f910aa211a923c7e30fdf21bc3f75245805600b42fa524384ba0c8416652418d9e05542b9523f863e0b2a91ec31d059948ee21284cc8e0b14c429d840700221edc42e8704a473128426652378dba48d62e6852b90a6215440445258a4a030c29552338d8214bc2aa5231802e00b4217522f84aa0e5a916c393072e48ae0468255063e0b32914c06101f201da8fbc3e523ed489e04784f707ca12c2912c0bf0186172436985848afb13f4111857d0b91488690892210b09488e3e1874790661d1a315c6210c561aea910c6d32421487e06480cf0061487635f85ff24371bb4409885510cd095e12b86ba8b031b5c2c0806709ee116290cc06709ee115a90bc4f909614856088854ea4271ad435c8582a42308642e4520f81ee01840cb8076a41b04340a4424b817a032c1234245849602fc122520b80c211f403c520989e614a2903c345240b0344123520380c203e403c520180c211ec03c51ff81fa0d128fec85d0fb547ee0968273006147e6368864ca3ef023c27b84a88b0f161c35b858088f3018407d847900f147d62a3854923e20d3a8f9c6ed0792218c43287aaa3e309f413b8030a3df1b9c24791ed8b2247ae37687f523d321bc43051e786420b3a8f2c2590595478e35e86df0bf64786428881190ca20428efc6e723bb0b948edc6ed0f1620f443451d98d6e086c10e8378a3af1a2c31f51d58dce123c2cb51d38222045c0fa51d18d7a1b1c37051cf822e07328e6c6b90d6e191431f832505251b8e35e86e2a3971af436486e0a3930e641d08b10a38f0e7c63251c5873e2b8a8e1c5410a8600c28e0c3350d3146fe3748349074e0e641c4429b84b20c7414d51bd8dce16b429b8590a3770cd417251b9850e0a9a36ec6bd0db946de28785151bc5) (ReplayFast.packedGroup 6 0x47ac2cb475d8aae155408d83f103f6135c11385050ba512fe50089cf10f201fc0438081272e27e43ec86b90a8a26a436384bf12ee12842d286730cda0c8434393930eba4dc446981bb01ae02847ce44bf93fa28044e78087010214449b487d3097d1f6650086bd13fa273c04380810b42168c25089770a2212fc3ec87d50ec2212c9b886e9271d4e6629f85a0a72f1b9450086bd010e0214430880d1036214433193958d421b72330c087010a19829c9d36914014e4696683caa71f25040e088d2a71b05141aa538b866a0b9a9c4d2b90eb14e1e161866ea70b1bb434f86dca7071f543fd538186424dfe12a82cca6fb021c0409374a6f7021c0429366a6f31b749bbc85310514dd628884bea6e71bfc1c95371810602049b7c3a126db08d40f4536ba5b61fe49b4c8530db94d9e2ec8662a6cb14c42cb53638da61c0a9b0c08901e2035a9afc04f015d4d7607f8246a6b71c943df52f788864bdc03852fb843203fc97d53578076016c06e935710ba4d663a08722a6af078404a53558bd619b29a9c0df097200fc387509f8072119422192f700dd3dce7b984bb213d0c6618c9338a6a3010c05745bb8b764d3e2a285a0a69b086c08981caa697166c8e75201809248029a4c21b031605c29a3c20d06be055a9a2c6070ac210d29a1c10f042607b40e5534181c200fc25d8098a56f072c0e781170b414a9e392876d254d46762f992b6a30f461c26f84e92305461e8ce84dd230d18de31886370d754cfe2fa86ba87d30fa41f386baa67b0f8c217533b89e2116299cc10106894cde27e845ea66b137c3975333806611a425d806f25ba025a998c22302e14cbe07c9310a65b17943045311808a4c42995c387041206c239fc1b10e7e1d52994c5eb0ce54c9e29e8796a64b0f542205323821a05e2990c3e308650dd61ba86ba8e77179433941238e76048a98fc4bb012d4c7692688050b994c6e278845680231d1c008531981e214a298bc3dd085d4c560178430a627095c13f473b8e821cea3b1c72f0ec51f6e39787daa623065494e47658eca08f2987c04725394c361ea8442a61313c422f52ff84424bb60868170a5d31ecc37652e587ba11b421952df8c0e10ca953c09500060ada94cc0950e4e1cfe39f8122a5271c5c359520781ea132c05851fb8dda47163d983ca87c70f8c1f086ba832303dc0c88045253946ee433880b0b9921be3eb88668b6f08442db477181021dc2387c0810e1d21b602e92928e0b14e4382400580be0012435c201254d16062c0858290d304ec8fd42b5810a0ad2432c10925c9218e04092de90bf03f4903485d84024c2242ac06725fd147e100851e909b080494c484789ba4ba241ec08125d901c602c807080db0164036406f80b201ba330c6e50cc1198e37286628cbf1b9432f465d8dca19722cac6e70b29164637385908bfb1afc2fe41b1810606c204cc08101310ade04282b68367020c0d941b5810606d2221c05f088502560408094892b021c24a444180be1102223c05f088d111602f8444851b0174146428b80ba0a2a0aec05b02b9056602d815882b7016c0ad415780b6055a249c0870925025e04080968137020404d48358a2212f22adc6c10ab5156636085588aaf1b042ab4497810e125a1c4c6e90711165e37385968b271b9c2c9438d8dd20e321c5c6e907151556360855490670e848e2482f873e46ea2ffc6bf0bfd17e635f85f88bf71afc2fd482b90aa211a40fc855103d1fc642a87f08f2b21543ca477590aa1dd2409c8551025203643288628fa321943e8478790ca1e1a3adc8650eb51c2e426870a8e7f213439f472f90ba1cba3dac85d105d1ece3da87b28f431ed43d0478d8f6a1e323bcc7b50ef11d863da87608e9f1ed43a7480b901a202a3fec80d0ff91fce40687f28fd720343f547d7901a1f5a3afc80d0ebd209641e882a904320f441047d5907a1f523e4c83d0f91205641e88148e1b21bc386481b90de2092401c86f10351e9e3d388348ed7200c3b54801906620023b3c8330ecd1c2642f87088f73217c3dc476990be1da2376c86d0dd9219e43586ec90c7218c376486190c21bb2425c8690dd9212643386ec8d67212c359484390921aca386c8430d65004638680108e171c2c00847098e120042979c05d25e54a86085805b25414c2e077804325394b6e37392daa4870234921523d811a48f291fc08d247d12a604784a88167022405940b1811202c2149c065052512ae04784aa895f023c257429780ca0a5a14ac06505290a66032829885a7023416942cb811a0b2a166c08d05990b3e04682cea3cb02348f242d1811a0b4222cc06708b105c6031817082ef018c0bb417980c605e203ec06100f902be04480ae815b0224056417580c605d20b9c06302e501e60308078a39f022c8e741cd811607320e5c08b0395074604581d088b7019c22d445d80ce117222bc06708ad47f60c591fca4330f9490c5203808e480a905c0fb24150a6e032829aa5c7018c10a818d02e14ade2f88030a51f1a2419447a581ca4b8c95b478b907a1e2a3a4c0e5256d16de2db815d07671d243d283b28b6f16dc3d1c7a30765117e033845e8f4b200c3d247cf8f4e1f3a914c04724511d4642e87508ee30c0c06f928f05b61dc2984c10702fa055a983c02d08694c16129827ea60711442c251e7811a479a39ac061008e)) (q (ReplayFast.packedGroup 6 0x19c03294cd8bc61912a65c30310d90016002828aa4cb081c1049264a993498c1e554c78d72097a3ddc39305a51cb606d84e50b1e0f5c25c84930f9a1f3c38f87bb0e5a01c420482670131101e26d84b50926101c3dd87cca98b17ac33a54c38c5e5042a60d08f054241faa5fc4c9297b0f7c25454bb8b364a02a5cd27d05254f8618093e082bb081c085815ca96f03c40f780aca96b151ca59c3ed0d75061e0c38172a96312642dd54af81de01e2a56c23929574e44371466589f619941f684aaa953212c412865ca94f20943fd54a582e60df2a51c065052a009c06b54a190a220442fc52498dce0d240d592488feb1fd40f4549f8a7a527636d86baa61312149848488a937011403d549987fa525e2ec85f8a92b0dfc1a854938a8a16849d48588a9230fec2fc548f87fa4e5aa46c6ad0aa617f2a45c4a109a951d62f19474a73f182c3048055273d130e42587d50985522636d857e90df04d41aa483590de20d2a43c6790bbe1972a42c0ab05f1520e208842300614c1e00b9306a9030e7c133833105d551fe02780b2a8fb023c0469328a8f709842fd5479902620e288cc41f0909400680090e106be4462a3bc11f276951d63258608a8e7099c2ff54718236155a80ac5d70d7e47a27aec08f011616927acd0151eba12d47ac5015896e12e480a546f8a2246eaa36d3d90b9d210e421946b8fd61552a34c48f2379519e406946590a21b8aa31c6e928ad51863ec85cea8bf046c3eb543d81120234a1e545d8bb21b248f1545b8112022c0a281f8a6071b5c98154598d92515e35e86de8faf1af443388490fd61f5aa2ac48f0b21514e047808b289949563679254a8a314c42ab544f8bb20abc2478662a89b14fc2d3544b8c3e1aeaa24c84b288f1c4c349479d904a1e7241dc83b1095511642588150bf1510e412865ea8830234a1fc08905f202ec1a2543d84f60bea7cecf9d0cbd5066374839b283150ee42587130d2d50e62ec85faa86f1ba4a0c543587921eb4a19c8530dc550c63cd8792a85f1c5c42d542d90b2472aa0fc52909a54b76047808b283d20f6019806f25ba20f2a15c7150aad50a6044808b03f11e7e3cf8848a84f4e742aa54258d7a1b7442894239022203435385faa84307747bb541f8a8a16f42d4541d863a096414a541b809e02c2a0cc2af10c24ae41c4541784ba1aeaa0ac6bb04ba0e5aa09d1bd0b5a1fdc40385ce8e6f02141808736a823094c14a540fa5e2125aa06c3e10a7a10d4325842ea81704042935409810e139439745798af20f9c22f540781e60bbc0585405843a0e3c0e5540389fe1172a00c25505954ffe01693cf23860522987c0f7261d4ff62ec91e2a7f717fc9fcd1e10db94fde1cf83caa7eb112401853e380c64f8a9f9c545121d4fc62ec85fca7df4f5c06b93ed81160e5a7a6c4b7096a3d329f5c6bd2593472c1cf92c8a7d30e7c19a91f2a7cf1a549f2c71310ad4f8e0338586a7c30b6c04a92d125b14f7e32d84948e531d5c39480968363081c08581b0a7bb1b048f953dba5ba02529ecc80b10cd4f5e046831f01ad4f5619182928e131c2438e52ab80b64aaa975d2eb25b14f4e12892d8a7a3015401853cf8bda4f3636c86baa79703540618295003201e29e4c21b022605e29e3c4fd08b94ea627b93a8a78b08741c793c3863e0f029e0c38f247d4efe1d28347855a0e421a0c34701820d029dec0ab03f54eee1d08b02a77320549dbc5d70bf54ed62978556a76715142d153b1821e072a9d7c41b0c114eb629f855ea75703d429353a987ca11629d3c813105110de07f8248885b10b400d8436a74b212c9d1c7130d314e8602784c9273f0f7c217539d8fd6219a9cdc53f0ac14e5e3f288110bf21ab42aa53938a7e15929c7c27b06a94df6055927f838207e274cc6db0b11280636d837893fb14f42b149f9883e159a4f2c84b104a198a4e7c53d0ac126ee212860e93531b6c0b4837893230b0c1cb49778bca19b24b0c4a10b4125063af8866921f07042d148f38a561b72469c5e9006122963f5887990b21b723cfc7e70aad198642886dc897f21e403f89cf140227f425f83a107320e7c4698941121e19844bb80ab0f3e0d5417d811b028a04c409b8141057e264401888a504721f642e985050a2a135c20689608fb3201c40487e50faf214c2ab87d38d461b723cfc4bf073e243c1d088d30cc225dc05589fd0102021413d88f30c9e0ce47c282ed1f1d19864fe89cf0a224df43eb883f11e60ce434c44bf93fa273c0438081097e1e743ea866126ea25da330c9cf097e1e7c3af937111a64ae450086bd10c2020c04386e70dd21b944dd894113f212840e08e98897f12fc3ec89e4897f273c3e9885110b2202c41387d11022214c50084bf0cc226ec2d586bd13fa4dec4fc85cd10924df428286a712ee48e41f885f8925f17a42f380308fb3273c3e988510eb64dc4469885910161e1c50084bf0cc226ec2de89a90d8e16ac4fe8081010a49fc2e689610a0a14444bb841b09ae02ac9c5890e8fa7280425f8661137616f48e889a88cc312fc2d58a010d7a020c04386e723d6165225fc4bf13761f4c42886608fa71b9c50086bd1019198625f89bb0fa61b9c50086bd239624bc36a86bb0fb225041db8703072219dc33389f90cc23e7640d88608fb3020c042838d0d4a1b723e9c6e714021af404180870a5a) (q (ReplayFast.packedGroup 6 0x38c01a806700ae1cbc39892a90e361db403687491e320a0ca8292d921f121e60eb81d50306038c03380bd00ca018c02b80131ee241047ee9059015e0804264905d29ae021c26d904d0e920c0c94647f38d8e15c62b887f310f13c668b080671e320a7c86744478b96111aa81c1e12a05541605e801305e202b2a81c0dd012d53ee35c8564a9eb215c36e54d58d0a1922a5bc06700ca1b5c32250c185c602627eac8570dc53f3e15791be8e2b1c54371486b80ce018c35c86b50b11145e28b94d729ee53d47e7886b137e032c05e90c129a921aea7a8fd500ce5404031918d2262406c26f82a106060d3486d95052152172c43b886a9fab16ac9f1806500c6119c87a9025227252dc43ac4e900ae083c2b688750003039415083030e5e4aac38d800100d93f3e03394fb1faa3f3aa7fd4f529ef1184a6e54f580ce53d48a48467229d3d26a658f48a9e311948be54d58b564f8c03180611e163d0477b85cb0ada268aa65c46723554ee619a8998a2c30cac1508f189e770a74a654ee99e7612e4774492d83820e4a323c6d529a9145ea81851713ba019c0328647125a119ca839509139a45849dc89a30d8e1b74428885710221c4ca7b86d10c9219dc34989d8925b01847a386472a06145c4ee94ff00c601847a28ef729e21574a8489cd2772268c2b7892d0dba214440894f70d75542621d800f1345191ea818461019e02f403086472a123ccc23185291e81542628b89dd130e0fc437188510fca156a323c5172a06118406780bd08ce541c32380cf017a0194284852921ea53f6a7e90dcaa0f11942338461019e02f42949178aa0b032c05e90c0aa07145ca7f950100ce018479b9149069a53f486d550180ce019487954ff80ce3f3ca7d846129ba3f562338fd4a9fb0a7c476470d8e1a213aa7dc0611ddd53e6113819aa9ef0fc42ea86010bf2271a003c7c30f821d1c95a800702b153d60308f28a9e7178c30554e78d721ad42c254dba9b63c7228bc0cf017a118428b852929cd53c606780cb00c2157c29e853f0b923d12a73c44700c23d028b2c6570caa27ee2f1860e8a2f27ec28b844708c2539c3718859101617441a69164a9bf175c2fc516581c6033c06680bd00ca018ca6f8529204a43d486e8181006e0a7c126806d0e364a7c8b283452271459603290f500c64094181884d22ca0a2aa73c9fb0a2e111c23080cf017a019429490f5069a437414f88f8a96f018c81280cb017a05ec0c0824921654ee636b94e6a5bf019c8ca516188c2033c05e86478a5246aa321c6470d6a190a4fdc44708c253747ea4517888e118406780bd0a52453a284c02300264b7a223c067088e452422385171df214244fd916127713dc6a5b903503ba3dc2a5bc1e103ae3d928b0c17b08d2118406780cb00ce019403180230026438c8ca916d203643cc7e785c9020e4e6c219860721b64abc38d8741268e1be48b053b993f6142477c8469088e033c065806700c6438c80d8fcf0b9205fc9cd88ad112a224c97bc6e30e2a48ca4fdc0cb017a27ec860c193049127ee2848ef92182438c23085150a1a111c033919508d245b497b90a90236008c00989fb086604e411a88d893f7019c0328601084a1bc437a89990c9227ea97bc06700ca43cc01180130862181c86d829f11cd430677c8515218222aa284cef90a1205ec8609221819602f41244fa983023ea27f4c06700c63fa40bf8fb08a133be423484470a1a145c23080670046004c28492f724424ee4219916ca443033c033806300c214f4871819b273648829dcd3b908d2019c8b653b980ce46542fb85690c0e019c032806300c2004c80d90f31f9e066c86d8035020e093414f92af0e361c743a087250ed20564136820705aa4184a5b824b1f32075404b52f78a2a22aa28fc4a10cd9142677c8469088e142428b851508c2147c45552719126051443f451f8ad2019c0118013032646548b690a90a3e10cc93884308a3f018c033901b0402019487980210bee181c86d829f006e4abc126871b0e3a1d043b4851f02b609b4003810b06be0b54435906122c20c249e09108a4e3539c21286d70ca53be622389bf80c2019c79b45338156135a223c5090a2a119c2318a090dc6214442c87e5101649c497b89992466156c2aa85cf0a6a14cc29889bf1df205f422388aa9df326b403180610b7a3be2223c17b08c208040ac874b0f8e111c3098654a5ef49c428a850d12f6118c233846100c23ccc2128656a4e3119c7a4c0611e8d124e1ed8492925b01940308f1b00c63bdc36a86fb0da21bfc7a4892d1e59003e36994e68007003c00192f6a48f099c9dc49fb93f626b42979271248e4ed2a72d4e511d105360a8814d2535464e9ad8096925b0d7c49650e380ce01847a2846723254306033806308ce406c0c090a8a13f0f5484f4f1980ce01940308f1921820a8c87154ef853a0a7c7924f4980ce01847a486171e6d45960338063204a46341af861722ca1c048d654ed9fea3c4c0c09074a9d7019403180611e3653a67fb818120f9539e03380630a7a1612a72c98f050e248aa71c92b139a0a1c47654e180c23d12a6fc0cf017a14a48d454dd817a033c29454db853a3c9aa6cc1c103e93eae0c081831f55535e06680bd06895306a608f0ca9ab019403183b706f94336150829f2199534e13d834ea9a30194031837aa99f) (ReplayFast.packedGroup 6 0x21643f2880b0eb954ce36a8702aa631b442f18648aa5f1564a96c7eb102d45868b0869b0d3a198ca538596a2c321844f2924d22c154ae3688648aa5349340d59364aa4f0b4c01784b0a6f31b149bc9486aa4b15240185523883651d2a90c3792a3f086c08981ccaa3b0fc4307551b81fe14a2a8cd4b50961545e1f88558aa2b06941c95513928207aaa88c7eb0ab151162eb9444aa1f145438e550d904e20dc349550b80be1c3aa84c339158d541e11a8b70aa0b485435d5503806254062a486baa49f14c49b2924f0aa953fe2a4816d1d3153f69cb88508fb703b43ed4805a49a2012a7bc451218d53c69db8d52a9c3008406682d2a9bb4ba41e654cb8ba614ae29586e2a97710ec30c54af914a4ed2a50c2550c1d50861fe9232a7c347143f653db8a46107426b53d9846a4e469c891ca93cb1b944f253d3846a1c729e0d3a70bf54eee18a8344a6bb1afc98f5351846a079a9a5c6c726d14d2612c831d05a54d1623886490c9d4cce1098246a63f1b942ec89e48e5b00dc39652eb80aa4d123b8c05d0ee1101e1eb8406a5bf037c9f047c58a0a1f1293ac39d24e9430601e90c0a57753c48ca52af81c24c7a94fc0e126650ad618582b490cb060c43248638066218a94ac03b2a05061e10a8186a51b044c9a4524384324d7242ec05b10b93dae10f8f6aa47b04dca4a5235808652ba910c21f269547963339242a2e30c748f2516f895a12ac29f83df0ac9000e30b8002a2c31ab42cb515d83821692896c1c1072d448e0e08ef8a20b094c14950f9a3b60b9a87ac6a10cc543c641b8694a1c7099c9db50dd862e0a6286cc253052d435e2f2860aa19f1a649f286e2800b13ec19086690d1d000e0018004a18f1b4c2a285bd0afd41ee2de93b2a0bf0e649dd504d87fe4fc2284c509284240e23e2c4670f89410636c85e30c7d40fe07c8344a0330e5c176922c9fe73d1c7f4d4cb23293f7671083ff1be11e9601987a49ee351e434a4f6b822e52ea7a4c0ef26a13cee5698add07fe2b5278cc25504fd3be629f85a2937f087c9d849a381c21384387489b8d760f8c43cc5ef00611ec612c923c8f4b036c9ed806c8f07045c2cf92808ef7044c95d473d8be2127c3364129886210d4230855100de1cf4094476d85860bda3b4c31705291d9602780ac84df1b142eb94a10db904962938480819f033c05e806308c20494137876508ce14a4812476580c6018477b474983de02ba3a0c5310aa91cde1268f3a8e3b4f642e94651a5b21e0c39b456f8fca155228bc54f0d7514260f081d71ed509be092850904de145c0bf8467006a041c08d80cb017a01940318061115a066ca7b90f5048e0754a6b87a52271142623080cf017a14a4137812508ce1194230806700c63d248bc856f0b0e16ac0078509246a1b8a284c06521ea1424a7e456f824a09bc233846522f2019487a8f490a2e046c23080cf019619442b6856f23521b742e488592736202c28490dd053e173447646518a2e09bc0bf812508ce046c031806113462254371819b10b2089c223c80b0ba509be137865108c2537403085170236018c0cd8f0b1e82111c44d4651824a53dc3a48517020e09bc0308f4109ba033c06680cb017a015c12381d50ca21d04796871d0eca0d641e083830ed202e495587570ad215b4a7081b124220704780476980c2145c083826f024a53dc7a084dd0e823cb410786f921c51d96a7f812529ee01847a08517020e09bc26e871d019602f4123865104921d2402b92a9041e3be41bf892a8e9301940308f1b019a0c0c8ff8f248e3b018438e474180c2032c05e82470ca2019478d8057061e0d7c10692a90e3b03b4a6b8f248ca302040418eeb03de3c02145c3d10ba60a2640587b084df018428b817d1e1609b60bd9220824f1d140ac41258512019c3b6913108c21d9428b89bf006a019c01180130ef605fc083826d25be540415083030e921c6c38e929f252a1da409390db049a0a2c3098125086617dc1374125824a10943284125817a008c00980af085e0754092426d80ce46543bd810702fe039401a846100ce540415087490e361c743a08725252a1da409390db1f320934011801310f20b8c259826d0bee10c243cc0670042025c04c81dd21820b5416d8879207e4f0486341278a121544093487980ce018c7f990d7020e4d1a3b2c9bf00ce53dc3b24877866a0e7c1e847c5a2e211a48c8476d819a47fa3b2d16d08d24632144c06705121d94a6b90888ecb145c4df828900ce046c032907b05423fa403080630336220a092c55102490a263b68447137e0a2428b818301c600d43bd810704021d923bdc06700c6406a3b6d4f700ce4632144d4f7137e145c0c180e3019602f4033806500c6007c00981d503c2075c3b690f120323e5c82f8201015a072c16a838305121f1417790d9220e4abc126830925d50a2600f80cb03960e0c031806720320194878912f1e321d2415082890e36457c3bd940527a6441a3b6c06700c6406ca80851703aa26fc234887903c2019c7cc89bf0a2e535c7b88f19017a004c05780cb003e07340e5838308d2019c264859d22de172c26f88770ed93dc678c80cb003e08040e583830306038c0338f710eda136c8c24f71810a021c882912d071e0a84144915c9e33019c00f8303061e0c24891940521f11db605e8013015a0b5410081070306)))) (q (q (ReplayFast.packedGroup 6 0x4e8c3fd56a98da2112c31f56a78a221b0437396a5866a5a02b51c67728755a7eb47967b14fa5a7c62c891b0472123c28896490ba657e44038c710fca209cb49948719255a7eb4f8bcd0d821b9cb50c5112b915a7e36086e72b255a3e215968f1c4d5a762a39560ad1f1b9c6fb8c9918120cc4b47569b89164a0ab4cd36910721a4ab4bd3e50d315a5608d86e0ad271b5c35d852d0a92151c2ab91f12d23046c1aa543b866a0e7ca1d4a9798f62facac98a96ad1f1b0498ec39f10c247cc92683a52a2a595275ed31d0b2112b675e84ad1d7d564e1cf82392b261bb2b46c5310dc6433c42888570fca1ddc2ab8741023611a41aa826105555a2e2a386ba895b13bc25656898666433ab43c48b26c95a161cf9466ad0759340de967b14fa5924304860b082a47c2b40c39f274920ee19a883aacff49342c9567d847251b2b3dc1412cf309f41aa5677873e31a2afac5112be920fe405883eaceb013c0fc52418a6e16b49205673866a1a52306c4230c1959c6048826105d559be27c84aaacdb14142d585ccaccb178cb3255e5834a5792ab6d56d064a0a4ab35c1692c0d59a6127870b0efe4b6287ac48f23aa1fe43fd9369104a43d2b33c6e72bc6069443395a70ffa0fc4b2d85ab2c015996228956c8d2f320c29895e32bc2069415693650b2639c42d583352a660b9c33b84b70d2d58f6b1e864b08a21b5c32287b1072d598e11c83d0acc314c424783f90a1a155425e87d50fd1597e19a83d0914b1b24452565d834a07ca452c8a50e81576eb1e95daacb714c42c956599bc658e472791d51ce5595e0fa81f901e202c2b2ac53123a9594e00c802f085d594637386e51c95593e3519426ac9b58f4916860aac97178c9e656498bd2179cb1253f38b7a4fca435c5e90722589437c886a8adf15bc37156478dce1b947035645a44e15fab21c01b014e10a4aaa564186664e92b1fc33305c91c5638a8558ac7b17a4ae3456f8ade2142b1dc331079158e672785311c29507e044808f01760324a0f56378a5e509a447c0cf111d58c66c58e271c16380428a9634abff46ac85d85cb236157ee015854f2bf5506eb18962494fb022c01395c692c703fc93c495594fa4b6c53f4949891e466a215d62b2bfe10ac20f8417084a0514a14835504ee506cb128227019e25244b1895b12aa273c247941312a157fe29f91230382169c27c95feac6b4b6c2d6931cac67177c33c865eac630334166562fac260e4cb16c21703e958ae0a28566ac5314448a74395811602341ca56278a7a5582b12c031037a571ab11d5e3037a578cb0381b902e5588606185c8ac3f16b4722561d98fa4b6c638541ba85207ec0fa941b037a02f4018561b9cbe16b47215619848207ec077819aac2f09240fb561581aa030c1a1561383ea07e40788248ac23475496d8dd0ac1f3a0c19a8c96ac1b1b9c3728e5eac171b9c3728ce8a70b216c9c25555aaaa1352b04c4ef0961336636386c919b1581e1db86d52b960df2b02c39123ca1aeab00d533076e0e441909600ac07218492691d4ac0352841c855ff884a57f61ef84aaabf717a435d55f98b5a4c748de52b180b64ac2afbc5110a1a3682afac50d188957ce0f6922cabe304e42b355ef8a7a157aaf6c6450c8213fc22b55eb834a165aaf4c7890f5a0f241e883a5044e0e440fd82ad01220b9aaf3c3350f121eb441782eb055a02441c881fb074a089c1e655e5844e07d2af1c3b7072557861db8390ab4f1b9cad355df901a57763d583d099ff1b143648cfeabb748b430755d98da2226a3f8c7f90fe24902aebc3df095d575602580acaba705c42c455d18db2573e2f786baab9b214c93b55cb8f620e42ae2c6b90d6e5712ae4c39f2b2d571e1cb8393063e0b32ae2c28f0c91570e049936cab831b5c35d55bf8a7e01540288564ab7b0cc48f954a1a9420b32addc53718b51c4638886dcab734fe4a4b55b784c2478aadad49728d751ac40b55b38a6256c62978e30a94317a4a5055af87fe509aad6c8130f5956ae02a8432ab5306941568396ab4f14c4a1355a587fe4e5aad1c26723c556861cf8866ab3f03c4056559d855a4d9aabcd579102d566e2eb86c523c5234e308860b0852234aaccc5050e39565e11c871cab2b1b641bd55938f664b4aac8c59f0d75563e0688242a84f1b04a13558d81220baaac5c04d016552ce1f594b2ab1314b42ab5587a3b60ba2ac2c04d015d560e11a91faab030cac17b557f853a0f22abec7610f6608d41d08397072206941d2936d079a024419582f8aaf703d405755798fd6156aabbc3ed0be955d61d283c8aae715340e485a2a91b1b7442888110fca52342aa557181220bf2ab7c3ff04dd4e769ce855aaadb1b5c31f556b87ca13dc255556988fe012424355678dca55962ec9563a43617eaa54c6e50bb252a2aa9c0bf2aa5558636986baaabf13bc29455278182030ca93555d846a08bc54d555b8dae1922aacc08f2386157c2b083df026600c2aabc5ad28d9555625884ef09ad288611a8a2091e723cc2e75553839a030c01684b0aaa320a44099496aa9f14542e9554d819e258aaa5d2510719552636386deaa8f00ac01682d301aa12c2aa2c0d101a6549aaa1c75d0dc555060159280aa7f148c06b553d8a8e00c2970d2e10db954ee1f895398a0a14caa9bc23f01ad54d61f684b0aa670edca99475d90a2) (q (ReplayFast.packedGroup 6 0x244c964893288d714c43738447095a29f4b219649136e48b413b81a52c4a2624b4e896f18d9111e215846b0f92111c7058e0918ba260c4c08383179e1b9433e47c9895a10ac2358c5f073e384c19a8e150f920d5437190cf10ae216c28287130f661a541e486770cf20e9470783932b9607c4a98922709a51f26256842b130e5a0c62f839f1c2a384c130922d0c0e21ac5e8444788d612b42158a7d2c86111c7138c67133a0cd4b24839f0f920d54307813708362a246c582390a2a0f448e089038e261eba3e4ca7d2c86111c4ce96492d06389c91682770c0e0694b12969d1c0258c4b1a92db2a4614143fd8e21099a20942459486888f1b9435e84470c8e241c9648922888f29f4b2491ef18ca1f241aa860f026e106c3718a3d186e216411c8515088d1f2653e9649245a09dc0d296252d3a262462d446b895a11ac3e484ad14fa590c4da96491212393c48189b6921314b429795611c51240e25689b52d0631cc1cf8e4f1c9a0984916860717ca21ae62986e30a0a214c26b81f12bcd1f2653e96430f92242c63d8c7d2d06592443589b70a5a14bc481486b8c0e2e0462985050a2a133461d848b2a464de463b47c98d821b941cf880d106e15bc730833523821a5428a86791b46548c72d456f8d82519a235c6e5095a29f4b21846b12de24346428c872d06592429889b7245a181c0d28a3f170511ae4c284ad14fa590c23596832c9a0084011891b034a506c4c480cf121223fc43593ae88d726142568a7d2c8611ac01080231236571ca0d81a50722262437c93e3121111ae4c28531095a29f4b21842b2c9226cc1c9922d2b8e1be4379834f06aa25c4307802f2bf647f43f483f10836161c3e4856f188e10e42358c98936706940de89b319322a5c1aa89710c1e04dc3f2841b1496201c62382392a9d2a5e8f88b8b2d3a0ce4b0e8c710ff658d438985150d2a311c33c9523192526ce0de81a50a6226244d9860723e25a746378b7f147f314c371850510a213343fb9686936f183c1f8856e93670d540f8954293131b1c9b549858dca25be36084ad073e203443088670dda20dc428924d0fd61e344b749718a620d54307811b2a2d25be1cf85312b4e155c1f8811b06aa098491686e3034a4d9424584cd09aa141404891c105d60cc46044903aac231a234bc331237112b64819651095a1af4215896f1c9638446418ddf073e515c40688610dda1b2441b924d0f1a1a5c678496f92065944256842b070625bc62f89851312384c33e8bd092df240cb2884ad070625bc63989b71366393433e8be492df240cb2884ad070628fc54b897112de313c5e2867d8d7a0e7c40688370f560cd4a2b92d3274a1a548f986c904061384075867d0f452a5e24784ad1206594451f967b14fa0d0454b890d1706592419c968d187a31249bc8c8098931b4432586bb226e0fac2574a97aca21af419a931c9493151c8f84a3f8d7a3784642839f10c24934b2a81a52bc648b467983550d925a524b6c53121e9240e25686bd0856240c4b68a492c8e318c51f8dc0949329246eb851118a62fa2524ca4918aa14446298b8694931b9c35e967b14fa0e7c96488671092599c49987eb26d259243638cff2d26337a4b6c6bd085639747118c950dce0e7c96496671a09240e25686bd08561b94524890312da31746de8a3f866a1444b40496d8d7a59ec53e8a3f12da3134b24839f259220344338cbf10a21fac91e92772c465a4c6ea4a3f8a2228fc6298b80947f144454b490394921b9425686bd0856240c51f9685189128fe2158511147e2df4629c339219d28fe19a85110dca1af4b404903949212b4ae48a3f16f629f4b3d89032c920ce4371885110ae1f943fb87130e821a541f886792bb6314c0d2969325b6312a51fc48f0a62144475e85ab147e578cb0081a507e2493a51fc48f0a2257e4b1e8a3f026e0d5491681a52caa50cc3fc4a3facf629f41c08885147e5924aba563d82f608e41c085d306a2046c3ec55c9895a47be3728cc58d7a5a1254bc6bd2d49292637284ad0d7a292463d92c919d648f454b4a498dca12b435e967b14fa10ac5248dc31332471c2479649101a2184428924d237a37fcab0852d23aa0694af191cb19a5292637284ad0d7a292462b839f2592599c6624a49895a123c8f795c92c7a2922ae4c137247a0d54ae48c1aac7b29f4b3d89152c9205ec11c941318de55842a491f50a8e0e0425791f12bc60d540f690b0ab9348b436481a526d21fe4b2a51efacc212b429886e50d7a0e7c9648861109247bcb338cb7249a4da42d696550d8a33840d2963d1a0155d68fa9560895b12b421596511cea321c70a86c1066a0e7c40688610f564934b2c81a52aea0e4a256c4ad1cbe1b94256842b1bb631f47058e610a221b04b5244ad895a5722b07c83f0b995726373842b1d06389464b8df50d821444b07839f2b922ac409b835504c247cc9df91deab931b04ae453a38d82564a256c42b274612b4633469d81a6149a256d3a32d1e1b9c21584ad1512371419a839f026e123c1aa922d034a45841568391074a0f248f987ab0d3a1fdc8ea44ada7465a3c373842b1b8a0cd4247851117b20d042569592a7475a3cb4f96a718b2292c288813706aa2e2c916833927455a9eb4f86c12d1e1b9cb538a7b066a0e7c09b86ed06aa1e3413091f3277e20ba9d1c1a52caa) (ReplayFast.packedGroup 6 0x1244b358a892b262f62248ccd51c4a17644cf899b18ce1afc1cf880d10961eac3c587e90a7614e4b4683a5075a0ebc1c882ad13ca1244713882f2cbe09ac132823b25351fa635f8c67073e20343d58cd51c4a17644de834f06aa1fa409b83a515120e4c11c835b251a07c40f683d11eaa0b8c7f149bd8d7e319c712846b0ffa098491681a523aa165c6e295751c4d1fa61aa813727ee08e454447d7a3c250e23a7c4470e9e59443f487d7247a04dc66c835504c21afc36e86df10a20e7c408943919051f5e223874f0fae1fa4b118cd92ca21afc4de8a878dbe0e7c64186e18bb21b84a1d91e2937b31cc9648ce4930321443f8c8110fca50e43f6d43b0aad1fa6223874f2ca21afc6438e75073e203442587ab0f16597c11387e9026e2fdc0fd809129011fa6b118aa32c9a33d41a096668faf1d3c70a8df90d8e38442ec8c5f2b462f423a7c4470fda1d3c91e813706aa098491681a50fd21f5cb0693af2c8614c4b08961b2cb51fa63a7813706aa48b40dc81a504c248f422387ed08561afc5439517074a0e4412a82cd04fe030406a83210036015402385270b921c0c368864f08be120c7f996311cba30da3a7c4470fda1afcb11874f0fd21fc40d287d7ac161afc36487d702360d54130948d07fe260437389892592312a4c0cc4d1bae255637292c88fe3260491686c306aa046c3eb47e9ac8e1fa40d2951723962164964880b13791fa6b23969507251d3e35f960d12aa1d3c0d287f08e9f583435f8393245a0e941aa811b2d3e1d3c66387e91a0d25566338e2715125a846e247ed888e25543f6923d026e0d54130922d034a5874b058355245a069413086bf239621444088e5d2cee2624ae44e5da396214c1cf92c92bce3972b3bd43918f15876b0693af2c865874b2d936525b6586caba8e44ac871afc3fc87fd1026219c1cf9439192d4ebe35f8e5f121631f23f6c955088e1afcb1187ed034a4ebcb3b960bac161afcb2189892d0a3042b21ccd718260e7caa453af834a1afc3f8d68f2c1a5a7c3f88ab1151e4ebc52547f18a6208e43f88e452c8631c2b4fca9918fa3984b49c2392c870e7cb21568f9a0e307467193af19d959de36487d7023658be1c083508fdb588c4c083932c5e1b0c1d2811b0fae58343a78d0927d230723ebc6dd10a21f949da85570d5214c4b3b87d68e9f58343a78ab327d2292a3a7c2392d1e1fb43d9874f27ee06140aa8c70ad1f4ed4a288e3092ab10ac2238955247a04dc1aa8261245a069454383a50722095413f801b014e0154aaa4a87ac8e1afcb4796930d92198440887f723c650e43568e071bfa16b42c94955888e591c21586bf2c465a7c1c98391034a1ec4a8b8955150d545e6658cc919a24ebc60749558d7e591c0d289552a2e5a924aaca3d12aa0e7c8f555178d92472c11c951710b217643a691e304c20d5408d81ed030a0d7c83e56a59c02382c4da8a88ad3f588c22396470d7e5a561d28a87ad1e2a1cb4991cb047221649c8880b073e26f64de8c5cad27334c9f48c0e950f28f49f48a86ad1f319cb46d3e91c4d599e6438e391cea0554b33482d869e0d5409b8380905320a441688530f66472c9fb8c669af70ffc1fe8d7aad0f54b48265683aa5a4fc29c1d3830979572eae583769ee30ce47b89438ab5356a42cb55db8662576caf45681873e47cc9f4833117e959c605381faaccf0cd4801566390264edab2cc39f18bd59369e481750056571aa1dc11b25954f06288871c9d7b16b475e42e1866a50ec2e583d085b3176434a82d905c24f04b1e557589160cd41cf86bf0dda1e341758091105e212c40a93f10cb60fc4aba943aac930cd41cf9662ac8720343d5965eac7b176432f5601ac0250e2a0ad4152b8d58d6372921b292d58063c68818abf70e7c19a90f8abf31b9c3728c78a5eb4bd434c4903873e0cd48e089030791576e4099438ab9350e46365479a8f21a62ad0d593177d397637386e51cb9567637386e51ca555d628284ceaa7f313ca21c84b0bb2510aa8bcdfd2c8e38647038c63150a16b435f839f2cf921aeb23886aa89b0ce464a54338bbe1b3433c941b850e186a9d7d2db0ffa11aa8f7c1b9011633fc8f793eea6d7062c0c681f4a63b1064af8524f850e3aa28f7c0a1099d44de2e2844d0b0d43d627c85c89c530e7c63a4dbd89f652cc2584cff8a4254fa65fd3651903529c32e4c69805e153a4c3c9870ab1316e0e0944c989f1b9c6308bd32b262a0a3f4c48f07fe1d0492787e9034a2094ace839698930f8c2184a978a6e29fe36791e8947f333c54181551bf526f651e8c5b047226de2d685ce936b14dc3f849b397f6564c55349878fd22054a4b49338d8224ca4c0d5c7072e00ac4c047f18b5a1fc496d49858bb217ec96d924d101d260e1f4845e930300bc2a7941692e31afcab3496f87fe1d04a9685fe92672a4c5f3959318e9246e1ff95b4921b0a1c872490b873e559a435ce1918c62a144358bd49213380c62e8bcf14fe21ae35f95928f9300bcafd442b888e10aa235c6e52b41111e0e0922d069e0d5409b95e3070110ae215844708d6591c6318cc51c4912b635e946688d7111c2568a7d2c8611ac72589bd18f2397472f9649073e0cd42b7869f0d521b749b489b70eba1e24b38446b888e1b9c235896f190511ae23586e7088e25bc64b446b8dce111c360846b0c8e))) (q (ReplayFast.packedGroup 6 0x16bc91e867d18f22fa4674839f2396124619884908cfb496c9fe86598d8e1b2466b45af828a146c2c6c1452c5d14e60a28355245a0704b0681a50d7e14e472f8c97073e2184603924d2b264b6c558925b1c8514e62ec814506aa48b40e081a504c20d4435f842b0bf6559c407924d0a724b6c2c6925b0a7a0e042b286db00aa4c4a2c6c39f18e114e61cf8c7c8a37273cb1144cf8a8e17b4ae0446b87fe55e482642e18a8e4f3a16ec15105ba0b842158bef085631fc73286e5139227141c1867d1ccd0b8616e815108560b84235842b1916146c1db86d52bc6578491e95cb034a07040dc82ad18ea14c44b684cf18a1146e60b91cb10a21f943fb853918ea14c428d855718d6046c3698355245a0694b2d85ab191a163460b91cb10b61ecc1d28b850672314c2e583ce8a7307049f9922d04d631aa235c2dd0856054417086bd085611ac29c959d259233e491e89b28a73070429c95e30fd650b467c453983824fcc916826b1c7511ae35e842b0dca0e7c23583b70daa578caf0923d034a070415686df12661a84351853888d71af4372839f10961e2c23587eb10924b242d78ce70a62155c08d835504c233ec41793bf27d116be9f9934b19b5133e267834d04aa0b3413f80c1014e09240fd458d87224e0438142e198c2386437282e11c061af42c68ccf247a313a2c6c6bd12a90b8635e81c12bc64b2466742dd82a210ac70e842b191e39ec3728e690d820e7c235880d0fd61ff43d582dd1cae14c428d8e3f0da616341c98391034a0ab49b2965b0a7219641708e7c8b1b0e7c1d291f306622ffa28dd3b525b6046c0d2922d06a90b760e093f3245a38fc135c35502364ed20a8c7d705ba05443a793f30da609ac6418c730a62146c60a83b72bc657840d282ad0b5d146e16e815104d61d3c9f98c730fae594436486bf150d09ae3eb874f27e60544b2886d30d7e24141c981a5073e09ac725853110ce20343fe88370b2616ac38186772ce639c2135c5d907220ab435f81d504d63934298858c84d70e7c9ae85d90d7e218440d865f09ce21244099499101a20dc19a886b2bf658d434c826b01c24abc1ff87e10a3516be2d79464920b4fccb2883a50d7e5a02435d601105d1f5e0a8965918be384416e87d707220ab4709833517a2099cb0082e48faf0e941db8ccd0d92384c19a871085bb1d3c9f981512ca21b4c727963905ba39cc2ec8c870d7e16361c98391034a0ab429cc39f08d621843fe881b0b2614e432f42dd82a21d3c9f983a5190e594435f93e91ce905463a782dd02a115be926965a85bb0b742c6856f27e621ac63c87d72cd6581c520814b04721b8c428885910221d34a1c943b030915be2b782dc90d70e4c0d283910a62133c1308255059a0c849b185ab2cb61fe440993690d4217ea2c6c56f076e0ee41dd8a7d27e61f5c63c8c19122614c436491cb099e4da44288261245a1fe4408948f272e25bc9db81a526ca164c62183f118aa324424585ab19fe16323ebc7d7105314c4267826104c91fa640a8fd48faf304c3e9c6c90e0b4ff4328c261105915be1cf856f0d3e16c6354942504c2133a2c6c45123de14ee3458502899f0d5408d942b0dc50b769f982dd07260e442c68c990da60ab40d28c7d0a62325c2d78837099e4d8c2d585c52cb654643fc8813292e50e41f883ff04c231641aa81f109a9133e64b85d918fa0ab40d286771b7a0c8465f853b0d260b3424783f10a0a095462c835503e2133a2c6c2dd07220ab41c981a527e658342c68e8327e61afc1cf846b10c21ff440d963d0cee4d8c2d5965b1cc116361c981a527e6583436986bf0b1a397c1cf8531101a219c3d587fd0b26597c2d585cb2d461c0a2c6d3f32c1a0e441568393034a4fcc35f839f08d6218442587fd10361e2cb1e882f0cee09849b183550b5604dcb2d969e85bb0b7464c93f305ba31f464b960d0b1a292c09b835506822e2c130922d0672590c7b881a5071e4d9432d90fa8b1b0b741db817b04722e2c19c834107020d3c1a895f3210d0b761d293f32c1a1afc16e839f2ace099c9f48c0885b31afc16c880d10c2559c41b881b0d2a0b5cb1e42dd873e47cc1988c0685b30b6441b8811104e50e416e963c8a775544b1e449190a657a20a8c4910e9e4fccb2386d3085605441db966b2bc657840d282ad10d624242c68a3d047214ec371458d8d7e0e7c235880d2a7e1ff4428867726c616ac3e9859284cb1f5c3714151a7e61b4c0a8839307220694156826518c6317460785d90d92266c51e8239239614ee4288859104e16bc40593670b1a173a132c391055a0e4c0d293f32c8e1afc29d8cd112422494665839f08d6218498f87fd1036123cb1e8cbb0cee4d8c66985ab066a57ecaba8593274a58d401f82650a2a1c122d7c7f7104e164cb1e85398b5619dc3814151a7e6591c35f8383074a14e43f48c63120a303c2ec86c9133628f411c91cb1052213c42c885b0f22202c3d985d30b9e0f3c2d780ed02a216c436f41518d620d941b181510b1a198c1288650933704dcadb83548b631b242ec89050d7e0e0c11c91cb1052214442c885b108a202c3d9834b0ba6173c1e785b10b5e03b4328963d0d22471a328c3010ca11fa61d293f32c8e1afc29d839f23e60cc45c7453b8d7e4fccb2392c88a7331741cf91f306622f3a248c74f27e6382c63396470d7e) (q (ReplayFast.packedGroup 6 0x5f478647098e1201c2476c92b11d92736a1586dc938f0d241d3836292b7204441393b7127f58f413082ad05ed24ae495867713b25a0c4ee492b80ca019c4e69531138e27644ee895b127e24aa4e6c9d9139a02f4066834506720194872833900ce44c430b914092b7276419c80bd019a0d142fb806506b2256c4e9968529c6193c873568580ce01942f5952a92b71b24067895b18a6141403380612b720fc4240493f80ca018c36c837d074a1b8c42d86470f6624fc19c839907915a0e371833927cd5a0620f9474acff18ec66c535187424d4298fc17d263d461e2d59186acef02ac26a50c181be43020c3c10d030d4ffe01793fe825300d4094414d80b605322dbc05b0b6d59ae35f946ca553016c954526583fe4992003c05b000d4c7e100931eaccf11a401c806eacbf011c93756598d7e2032b26c6c107324e72a11c6bf284548c602992310291591e2f68456ac8708bc92953e58d264f948e8563bad2e1b72b1ccc53173158c619c91f2885f014c2175625a5a62e62929c531023e155c9299274ac4708d42e74049809201eab0ec66f22e21922a8bc08b0112545ab0dc089011e1352b0bc08b011e169a95dd2bb1e8d58460b694e6ac1705841bd5607874e0f22b01c6b7023105760d8856d0eaa1d140ae55a3806204ac0de85492b45580607780b0abf7179c20b8608a97702fc12094baabe71ad41bc55e98c721aeaaf3c6d90c89576e29f85432501572e2f482750c15572608881f8ab77084c94055b1806206f41c955a382c60462953d2a70e61564e36d968aaaeb437c7a3829f21ed55a61298c78aa8307ec0fb81312a81559e15782e4aaa3105c2a085649f5309547d455018dae5402aa0c08b006154fe7609592aa6f550416550ffa1fe447416d8f92aa2f02ec0629616a9774a040fb5381811e4e02939c13724e508961128392a19306f409881f89f073e0c87d8f8b05be43427c1d0c905ae0b8c7c150c99ef20b6c86454a7826e092219fc0bb018e0cfaa48c131037e07e2608c1bf182152362a2949ca8e30d348aa545d843605caa16c25505a14efe1cd945682e3086c0898170a75f0874940538187be00c2998c4af0bce0f7c3074fa981aa0b2a777d2fd1f6a3ea4777531f820e056297ed2fd1dee060c7f552fd82fa05fc785518789ca461a964c31f05a54abe1f584a8a51b018c11081152a7a05e293dc37b06ee08840b951df86621b048ef5207a93a29267148a48a3df0e7cb1d51e19e52447415090e8a3ab05a463c8a01238f0c8c14a50e189fa1162426d0bb1e8e44fc815884d21ed43360db81f5042a046285fc4690555413624e84cc9fc7129c4bb4fd58a9a06fc7ea966f0b4d3f562d085a3095606fc90f4f5585ba56c47054f238376168a78bd1f102620d42787c81b0cbd3afe11c92d298bf317c78790cd217d39761bd8e4d822a1aea714c6db2a01380e30585e70bd20d546fcc1310061335e027920698bf335c62f4ce5819e239266cc3250529000602e80009887310cb094cd785460a7478b4cd3874e0e649c84ccd828a0d5a11fc1bb047e07d2665cf2b223e0a848754133a38600c40998560997f07ec0fc823f2501324613d82fc98f31b6c93d4c738156134a636cd4f237e33b2630d11d0786425262fd0e1219a3c8a62ec053267931460b78e98989f044435d4c4d8186034c1244c4b848254da621c21903e9305e7a388631f492fa62868be8982b3afc9d24c118a9a168a607c31b06892fa61fc917897b709ec3074bcf8a6224225c7c6d70c812a1e9e4819a94ff1614998857e94fb121cab4929c94831764a484a3d8cae455247fc0cf11fd272615689c893cb07042d349c98916198a4e2cd071c86055455849bd87ba116a4d9c5d90cb9267e298852f1c5d266e2978bda92db0ffcad34955876a4fba499c6d90c81249635f94668ff70ffc3fd49218bb229fa489c6792975242eb418740921359fc43047ff877606e41c947fb87fa35f23a7c3ff07fa35c232cc5312b7510ae36792fc85bb14c429b8e0085b319e416c4151a94e47520a1c2dd02a210ac0a18e650dca31fc73486bd028a0d443a792c9247a33ba0a1c1510856050c16e86591ca639ec0a28355245a06944c492691c75196629f81c12246169c27c8145121112461988be6888f1af4aa4414385ba111c0a1923d2c45111e22382dd0ff61af43728151085605141a8835504c248b40d2890b0ffe12444c48c6b101a212c5ef87ab0f160cc496982eb044e02440fd4491828a0d444858c750cb21b742488be68fff38a44c487fe9217496c1c047ff873e31aa3fdc15108560b740a28355245a070472b81a504c20d446478bff0e9e0cc41cf925b1c7e4b6c3fd87ff0f161ecc17293bf079124262b281f9099245ba482c6e52c0521e636b86bb0faf17b443c45afaba200c229cc53128e20d520a8c7d70a7216bc0a8814506aa273c2b382611c6a0fc436393fa8b5f1f5c16e85d9028a273c0a2835504c214e42d7923d19b2478a435c4130ac91f5e29c82dd028a0d541308c871ce62fdc1cf95da8a371fa42fd41438c8e527c29e925b0db629f4af0851b04ba050c2af83e32c4919f61f885668a730b7429c814506aa48b40d282610cfa1b9c4c485af247a496c3eb8c6d28ba30423ebc6bf0fae4b2466f47d784c21afc485474f8a360e0233ec539028a0d5491681c104c2) (ReplayFast.packedGroup 6 0xe64a6e401d915e2784a2989a1018a007405d80890052009400a8027049208e47da954102913ed6044808b03e63ed408f88dcae47022404682f8ae4304fc4e74c81891e32042c854c58112023417d430b86164aa2a54c6bf295140c6047808d29893c3eab382af1e1e1e127d7d2b9237d3db67d78f6d03ba40c2b8fc39d0dd208d4aef41a7834e06a494d571da83e106cb0d53ed811a4fb2b83c6d10bd65c1ab8cc5e32e3153ee21294fb1375573e372880ca9c31b44ae752ef85f60bf4a7092eeae3700b42a596db8b4e5b6c2d05713ae260afc1c85713806207241c95691811a023c39d566785861db4ac0c2fb01e602ba13ac5e904ea26eaaa9c6e528ad54a61a7835100a22a02a57c3ff292d5266551851114f5506e073909e851b093414f828c90471c5c4114385870a164a966d2cd24ed4d7e3de87b681df121424380ef0997132c9af4e99831a160a077c0f501de121a714c4550b0d2e3e36c837c95232e3caad84510cad2a2e2f5866e95030b0c164827e94ef1b34a0d4a638bd6290e342866e94370e641d391bf07920ab4ac0493f874e2276374839923e51ed6195893e8ef71dec1c097128ef75a4454d8a2f0d7e227447687b504c2099c52183551546046c3bd8a8b0d8e1b744288a77150221bc0a3814527fe00c450d95d1051e14fca638a91057e1b9c9b68a6294ef2a2c3f4c6c7295d1dee5178aa10f6a2a8c1308355113a23b43f48a810ef619dcb4147e9a93e21bc0a387d68ef71fa4b899691153628bc3da826104ce290c1aa86bf0da254a454f949914de114453b85450b7a41ec381877b1d3129de3f4969115361afc51787b504ce290c13083552a522a7ca4c8a6f08a2525c1ff8a7707e222744768e290bda17bcaa996110061554e025814105f60bf418a82d326720d141db83932aa61342714c6d10d7638a4ac995c50062012caaa5529913a23b42f5866f05864d54a468e292b260b04531848b152200c4374839902822184a948a1a8fd31fa455147b5ad222a6c5178aa304ca2a8419c96911536184c3f485ff0bf61a8436e88570eee1c4c15582a70d2a1a6407396670622138438d87b50d055c4eb898aa2ae330964324571784ce50e2b8ac3eb0b3212c2b89c6d1113a23b4b898a9f0bd61a1433793550d760fac1a7835100a20954b87cc4f006153d62ec94f5102a5c3aa7ac6c929e95c4eb488a9b2e231764a3288112e1f17ec130834e937f169c4df85a0aacf0e6cab3570da72e1982b85c6e92e130e74a2b57078d0a18fa98ac019262945ee32b917aae0b012c059569195461af4b8296912e06290c1a0839f1d92519ab82caa12d2228bc1998a432e0709eca795691954228bc19c8aa31542192c37188570e2629bcb488a770a1e1a62b48d7030a5a178c476889d0c965a4454085410a8647c44dd569195462a8437188570e261ddc42887e5145e29bcb4882610c0e09ec1558a43068247042349128ad2345941f896910ab15c0e2f186d10d755c061cc9606adff10942af56fd9c5200c2b7dc6352c215be6250915c844b087c11254db8da21a14320542b8a8a4aba862c28728553c5686294db1e29431686282a1053e434a862d0c50546439a7f6c20703fe082c7f656f796fa0ce46324ef5840e07fc77a4f1d853a3c72b00c6c70b5a48da021c0432c014fe69fc9498a8ab14dca2a5591ab220e5a9eac49d07dd0dc6129837127a9000e2758002adeb080c0758738ade70c8416956f18d9a0a1c4e3445d89e2117295fd1bf074e4afab77c6c110193eb67a98fad03b23ed23b5c76b0e553dfe1508f7e80db00dc03656ed9e52060480456eba0060604792436f85320a541b7927cadd3505c16556e7843a0e3c95b56e5a82e48fa7edc2031fb501b6151806cadc70f6c2718442adc300cc0374caf8d921b1c65756df822a05e2afec4ef2bf95b761a4838aadb7087c0e556d994f637440aa8cc6812f00f404b4a1f96b208e450f425984b20c7414956d7a20a011c060929c81f303e4b6ac31706890856b09821503e95176089945c89ef03dc12443e589ee0f9422f56c380b601741b3401186ce5b0c02d8010ada712842d356d183165b3e0868174ad9b0c9414c4177844205dab65c16903415b2626d851caad300c40968350a3ab0dfcab491d4ad8f1afca1286a10d3e558ab62c13f0ac559be35c85a30b4e0fb4b3756c386c60d9c1068158ad8313e425456bf828a4e6ab5ec1372c315aee24d84d4ad73129c2d056b78c7612129b6c39d101924fe2ec8815104a24fc2fd475986920e749b683a70eb24ae41c556b58d7a0e84a3356b3aa1a1972b22d2172c895ac602a9380a3ab0dfc8ea53ab898e4eaab57c5bd269d49469288592a8871afca2156ad8dd208c41ce871c97772eec5de8679177d5aae0318393022600c29b0c2c70576050a956c213011603fc956401f83de084c0e5801f26c14be607692f88af715ec2bb94168e67016439956a7a4fa0a5a470c08d01120bd447056a5811a0c7406b56a389c60f6c2205359859e0b2c12e866ca52b4a549ac885cad431794337569f849208e4b4bc06700c63fac2b690a8ad2b17ac9c3568f830242e29b9c6b703824dcc487568da4663c342e9568580ce018c2c38926a9c706ac96d542b86920d8a786c3f10a0a12024eec46522f5276613093b693a71b4c03380630a8a16f42c4492b82fe))))) (q (q (q (ReplayFast.packedGroup 6 0x4f9c36e57e18bc626ea7c2c6c11f095f7e08f89ccac630e84b1857dd87422122bedc11f0fd15f661cc9456aa27544c8c655bf8a7e56fc98957d786fe55a409d8350afab128433986710d721bd42d057d38b8616942d0821d0d6e1c0abe8c5a50b424adc35b86b92a661c0c9e286748b7f16fc79151db8746024c8ed82eaaf9f1a149aa57cd8daa49eabe5c6bf0d82360abe4c5eb0bde0b4abe3c4a1137e15340a480530096522a3bec0850ef95f16143815506cd4e26164825ea4fb0de41bd832324f949d60d5839d045e0e9c93a93892db95f0e19c971eaf8315042a191f12e9a15741aa57bf891e054432e57bd83565b720f1c7fd0fee219c40381e30b9d5eee130959aaf73498c1b151d5a3aa0d3abdbc3a50e054bd611a92f4af6b3dec34c42e185c200c2bd9c6e906922112badc5bd0a8a258240fc839103e29dab66d0910d725b4a6e1c4f309a535ee6bd8d8907f6370a0c0c1811dd51ace2eb86cb0d6552262f290912e9a522c12a804d05e25d6a9fac6292d99184620d86109e9f3d3ca44816d27e92b3e1cf8399159d4f7e1d1839d18654e76360939c9e63139c9ef4f2f9e6212dc79752e79eb2404a8c9c0e10066464c9734f11806600f401f8f10af630fa422b57af803200ac0a4558f8182563abd6c14102621f5a9b6c6e926d95eae8fb97a709015ea611c8d10af4f13bc25457a580a201340fc52a580b20a8418192a4842f085c12380c107815e8e05d80c5048d5e861579632af3f212435385f8aa7b0444a9e4823a18a208c53b465f8cbe1e741c4579d8c124cb42f395548b5f4f3c2d74bdb925e2f6abcdc39d128249d2abdc10f039942be025957a9eeb42bc25c8f74815f012c057507787d2116a839c54d0a9647c2838c24521291c661d391bf0e320f32783c02f05960b44190873c9e0b17cc8484f039e063c14783829f20ed3c16151829d1e093c0e8398f03054241c2394c03f01ba076439481b2af330e3c7b557978056005c13f5795808e01eabc9c2c305f55e462888692af1f0fb4257577d82825df2bc6c14106a94b5e36e833925ad4b5636e92d505515e2e1ff85f8af13109c2b257878d4e478a306c5e30c961832500c34f140209e40b6803093530dfc4d45785845e52aabc1c6e3030a1d3442c578186fe0d3abbfc051008e067a63cc37f18f1533622894ccaefb09e41aa577b87420e6458350f58d3e12b27c2c11f0f3d31462e38c509ef73264643851118b10b8e1718f8f1ef60b5c7c2421f843e43d2bbcc6b706f15dde66c866eaeeb034414a5513ae6611a479b54558bd617943264e8b846a3a8c8754e899d123a2ca895383891e4e0ca2a56c980ca5b22bb9c10124115bb6b769094aee314f4b7f576fa962151418d868f0b7a2582ac3c3a30126561abb6c6790d25106620c8566aed706f41cb82f103e55da6164948326595d9e87b835f20555d9629783ff0aa95d8e1cf9658aec3005c0989656aebf0b0c339575d828e56fc1aa5091894219ca845c279028e0d52840c22f066a422c848865b21015d6e05680c101ea48e416657598062470c4355757817a258c07f96b109a55d5626684d5256b03d40564bcf8dce1b045e74f0f8cf2177c78750fd89be084439750cb81d24ad26e3c58f1b8d0b8e17190fd05be434a171c2e305b6432a99ac0eb26694f7e1eb93deaea703cc60757518112029cad8574f81820a4ab64c25327a10d0e3e0930c851b0c541a14071851a00dc038527da4fa0a529e5c07927965b2295ac30725694c3626e846326195d362f2860ea8130814a04444182021102ba5c1172e9318d431e86baabd318ccaf457478dfa199c35d55d188e24c6aae2d5c52ba14af627083132569110618d92bc800f001c220532588c64c9295fc399257d5d16a0b82d2ae8717ac334864080db039403657418c5e0a52222c74b0f8e1112b9fd22302b513fe2b6844486870bb41a1445f89fe117a110c22102f14a5e1ed84428fb71a443ed4071a52e01c21b0c4df06c15cf623a862f279611629e8c3e327a1088e1118172ae7711f403e573981ce01c2b8ac4f92e2905960b28378abfb03b418882a108ce000aa25c4c52bf91896312944aae6f192c8b25735813e07eab99d7331e66119c8bc573388c611947a04d4b8dca352a953c34f06a23f4e02881489f930a8c86f4f519efe07427a7c6db0b05352e37386e91a953d367a68fc890f721ec7e984b91ea121ee25d84b51e9d01fe03f830d0cb6139c43d92a68fc3038425b84db0fc202527eecfdd1ced5b2600d845886170214185483d80aa10d23eec0db1079125625a96c90cb61f743e58494ad9312d4b64415f82be04623f0c7e10a394f4e263956a85170e8414552ab838e0e4a875c3a127a543569558007001a1102795d0d521d60a7c7954f7f872e08741c84eed9f1e3dfc7764a2f945e08e41178ac2945f28bc11a8a0c9f733f0477882a11f715cc61d0839915fd2b461cf83a115a13cd623384631e694cae0ec932aae5f08d493a572d8a7a57027c4c0931f115cae09b9428a86f0e641a483a7286d251637486e512891c76372871cae5314442e9572787360abcb92c335257d57be35e822f10ce1d7c0f355418a62047c2ab524ba396492c8df4f63855e023c044808d0116024c7c08f63091e06ac4a24fad8a123eb2a6ec4252c353ed620f95ee927b1b9c374893c93c3) (ReplayFast.packedGroup 6 0x674129901ea04b1ae4c0b501f88fe112c228803127963d6e2e4870281375b5c7ab92a3008e4a74060941101f6036406180bf01764c2c914819d08c2094c030862f0c96188c3149305069a0b5404d86d90d760be43dd935507d600c49e584d7255d026e36c809b1eb3045c35d409b8c2600c41e993cf0a960fac0e681d50e4e026c7af47279eb24b9c3938f5a9eaf3d5cb6b8047253a0304a0886d9017601841bc901f0fae043c1a8501f808e4a74b6b80c128221b6405f80bb261e094c03086bb06a2045c8e1970f0292152ca9b95e125013d5e023929d0182504407d819d1eae18a4809c63b08fd3d5e7f396d7008e4a7406094110c2603ec06c930b033a1184030984b260a0b541a8901307a64f3c9ff83eb03aa3d5c04d8f5925ce1c9e25d901e8137026c81284790e4e1f04221901aa0275b5c023929d0182504436c80fb01b2030c05d930b24524c3c129970f0c4617ac80b9027200a3d847f78fdf205e4074809803f03fe1384183950aa02712cc7ac84ab202612ec7ad4fe7adae011c94e80c128221b6405d82530c6a112cb878350833b11ec0ce485d829608047f6820f207519a65948b332a922caa319c6d904a618fc2f697d689b70214043910c88f3137427084db231511be6048335171506760ce947106a23f6c815419d833a42ec980915486174a5c14a419da8e211bc230847920820d640ce941d1fce18cc7eb885d0e961f1c8ca8613207a13fc33493cd2e2a46c20ced04128e20674a4a9228833b614ca08846108de11e48208fe70db2184c1ac8227029651c4023825300c2458cb70841b033a4a7405d93d1020a613c18592a306a10c2e07582011fae05f442e9223061506761bf819ca2c74104a389854861740f488591632312136c185503d89ba40f2c2ad49526160be27f3d4711fcd614e8209471008e4a5e0609495253941069639289227e0f0e1e1916688f311e48d5503da52e468a819c1d911813fc60c4810d00ee05ca7f3cfe7008e4c1416a83591fe252541a8922926164a8c7ed90bb206640441e19004a0673f5c9ab8fa49fe352549874fe7a08211bca3a4fdb831e0db4b6b4fd98aba4852640c5df0cf2320227dd75f09f64e1a77ed1cf0d753bd61288309056d3bce77a8efd04023bca2f9c5f3058219ba104c209040e0804106903284133f640ff82091fcd3f667ed8fd89fc340f47f881ff1fc140f610382012079614616182f8b09f13ec66c94bd0a9a57a2c26cbcb01262b22c25c64b20815cf60e493cb8a9a0462317c4752e7a18bc01793cb01820a52992d32526b74d6c9a05849817e034c2945847896a1972b36d2392cda25829bbd27726ee58ca8c0d1812206196c8bb56ddadba484ac22c05b00ba3fe2ba7d74f00f15c3e03080452e1d610e1d18c228fb713843ed58418076037c16d92998212077494c4123820e048c950583f881a4132b51c3510d76157499052f1820214a2249c49325e25a8a4a0c94126a155e61ff95792f151d962698765099960f60559554af7f14dc0d597beb0770b0412f5839af6219224ddd6ff0d7226eac1bd0d7306b106c32a57b9af720f2ac19c6552659494e1189252b06306ac3cc582f8356604ac16c6bf26d960aea6496f0a863604ca1896f0b053063412258278d7e58d2c12c5310dd21e7a3ccc3a70f32604ac11c6bf2b052016b2d88052c4503de07b8734aa33192ca7944ef89ae13bca8c582195960ce45b9581f852a507418b82f4b03b0ffc6af581b8d7205b408c4d639ac609bc6ae577981f64a7236dc6db2ef15b7687094e6a4a306ac29892512db95de62c29733aef20c8cb995819a0a21a44837407f83b207fc06e807eae7703ecb9d581782321f5ac0ac6e90959604e1d396dc89875bbc40386c107f214349ce85d303c2130a7dbcfb712563fbac08c5150515603e11c822f161160362a285bd20f61b4c9a68582953f28845ad822f153d2a86550823514452c7673a823516e5285650a823916393e8e8d091a91f463d1425b87dca7071b1c29b85ad0ae104f62d68511270504be097813d006113fe27484feae371274b8d4f1d85463c7210cc21904914be627092f89fab00ac7ea449389c6124a992c4dd2649602e0a39678a4d70bc493556e1808e4c12a6dc5eb29b55a9606d96e0a75713bc9d5565f80ca5a920e9c21b03a5132e07a84caa7ff00a49ff5345a68a195aae1c0612cbd5526360954890871b0442151618dce45829c2c6bd27094f6e1cf95c29fab005c7ea42d98dca0b6204ec09d27b51d260788748843f167410f526f80a249bac04c297052a0d6417f92a887bf013c1ef84c9086154de1c780bf01824ebca9b810f2e69601e2ce9216b00b0c84334937eae671adc1bd5513ae66544c8b6520b88361332794cf292416453ac01d2cb0bfd288611c8a20ae1b1afcb8f49e18dd22782b4dc3ff2e19593eb279456a9971734b4d8590878b0f14a6554fda9fa1b8a397c3c50d3116d638d85b50e5d19fe197867f0d290a2e11a828ab0030cacbffc5050d3154b62eb97652a5a5e2abfec6bf27495fee1d39254aff31afc19c95deaf070554bc157f7a5725b72bfac6cd21895fce9a6837cafe31b14a2b57ef8f160baabf6c451090156b687195ad25a55fae11c85ceafd30a3c12f525586924952bf3c6c10f3d5f96207855eaa431b54af183b72a415f8e0d58908a7cf)) (q (ReplayFast.packedGroup 6 0x1d4c07c814b08c2094c1da82932512031c06880d50722410488685c91eb20e1c42e859c876b04dc309817b06b21aec91188c1076a0f5c24ad6e3261a45d21ebc7db20ba41641eb84949183022c8ec910d2af512562709051208e417482c869101da12523edc4e100b6020c103810b0fb64aa43e7c0eb21111d4e129832502ba188c33b807f0296018412c901f244619b47ef43b58f861f043a387df25424be482841578616094c02383250412192c0ae8137025a4c1416a86230c5a184c33b862f08fa01d40bd819100fe052c0ce846100c2055c046828d04b249acb878359203e488c33683d3280a4d241da965f09b21b6c22187c30e8e4a8483446db9f2e45aa273d05b209e3da49a9906482af184c33b82531516055c045910d1ea207320abd1a920d2081c02d808302161b6c883916b214e1aecb8a918309ce3cc43e687cf0e8a1ce40ab80e906b24b1c89746db89d645e488786bb07aa5c54221919b0f7e1f2c7984445888a05622cec05b0fb644f21c3c0850106412a104c25300fe052c0ae832521b2471c18581952be606443b4862f052a1b6cb9980d501a2031c1ac941d0cee11f40bd819d08c21b54381970f0b920fbc2c5859d1182052c104911b20aa016c041810b25421d0c3a28753036a0e1c27590cb21650e1e883838722bd23068e3814b0412507402d84e111824144041810b30122dbe075908c91831f6c042808320890c960ae807f0296094c5b7832502ba01fc0a58253033a407c14886d9008e0c2c09b812d032a01d40c88061076e0efc91181cb1b8e02248a69057228a425c7ca84d503b212e44604dc78fae00c406b844b23ad0c96023815d0616094c09680610526031c19287d72d5200c2239d08f1f1e0764829415d86160d34b6b8047253a0304a0886d901f6036406180bb06b20c2c03b930b2452064403f814b033a118412980611fce18bc325862308e64c141bc910d0d765c3c1f583d327fe075431486230c26172426882f90cda4d241c1838f10ba371c0ae808720c23d5c8d6903d231941868bf916d207b0c1c811415da30a46840ae90669eaf016c25a903d2dc6465c1838f56a07b1efc3e087530fbe06c497c906e9b8f44c4894913d226a44e482884b51b8d3f9e023929d01f606747f3847e9fbf0edc9a44f9780b644bc7cb9183214e0c1c27387b984024d4a340c4e1060e1a443404473a9ce3fba185c25308e64364023830a8c731ee420444db9cf2395470d96551bd111ce1a88253033a18e42398505254601fc0a5804700c2136c0ce86391fbe11cc282847ea06711bc817c33106723262808c6bf0d8238727efc04700fe052c1a892a304a6407c94e80c3017e02ec36c80612cfe11447ef4f81810a02040438f809eb344347ac4fff81c203ac7bb472186720cd455a463da386159226dc2930e42031c06a8325208218f423f447384a60d440ce863920220dfc7ff8473008e0a4c03f832505fe03549518259258e01d4980861308c2149ca91930505f24eac89f84db236a459c85d919522fa0834074901d87aa408a808c047253a03ec7ffd1ab0c730d44951804704a6018431686230c5218e4a4a929d017602fc061910d1eb63fbeac996fc9fdb3e2c84693571f7d18e61a88253008e18a4311862d254601fc0a5806105261c8406380d5208218e27accf592501026e02d8f570ada46a483591b3013644f27abd18d20c2465c898809b81061f6a03fc09b1eae026c129807f16df43648e384f58daa4a1a03fc07f260206441a8407f84a6026c0ce8b6f00fe407c7f692c705260bfc12c84f50c2611847f79011200a40bc0749017203a3ffc1ea8085204540461019010a047017c27592b29fdb026c129807f203e01840238293018e410406a80d109ea18f631e8fdf8c6a18e68868f5a80ff13d4129819d16de026c023806125464a241a8923d032201fc239844b2ad2022c044808f09a21c9c7b08fef20663f7a03fd84b0c664c14045808d0112023c81882d5205e3d847f790231ffe01fc7ef44f5833a2dbc04d8075008e0184192910506fe0d440c894750c724a1c31d847f064a4c1499c847f09ea3fb41df80d69fdb0b54045808d0112023c7ef9017200a3d8480e90231ffe1c047f6805f09c60c049a9501f8db24a1a5b7cb6f21b21b5480f825316de471c86c92870135407e5b790d90136404e0c4949496df40f48098253008e192c04d837f292a064491e93050c520984140806900c2462c04482f305e25f5c8208a8b204e407c5b790029ff71b1c9fe4b6f9ff654245b7501f9ff63fac11a8e351ce6407c5f9500d873a60927fdcffb201a196c810518b84a6026c81e80612316488e04790272fad462e81e9013008e192c04d837f0c5a0de414893050c524d541db903f22c74d2417c503d8c524a24316903d0b561c0a81ec061008e094c8098293018e410406a80d10c4618b481e910d8d7640ee2a6903aa0834c0c2a39524a07b1724814503b8a9600c2809c09b1eaf06247ed835085c334241d38d6a8137026cb6b8fdb008e4a7406094110176094c0308351021a0b847f8409b8136011c94e80c1282203ec05d819d04a601847ab901308fd409e1f593cea027112cba580309eaf026c023929d0182504407d819d20263d5a80fc6c725a93d5e0308047253a02ec06094112dae3d5c1a6809b25461b6407d80c3017e) (q (ReplayFast.packedGroup 6 0x18c0cf40f9a43225da07bc679308e1a4a074c5e904a6182a05bc3a7218a50bc93b409ba92e01fe9d389b28013011c129800900f25d3cbca80c1282201fc36c80bb00c20fa4beb407f84a6011c004974f00f20304a08809b00fe02da06cd32d150102debca86f7203d02d68be919508c646aa04dc0092f2a03a404d81952291026e0748009246a3e640ad80e9016a026c023800900f20304a0880612f2a02ec129974f0c66188c36c817b06b2036407b8081016e3ec4856810709c24aa4103820d041e40d484c8157215502de0ad80e9016a016c0238009246a094cba79795240601e406094110db2018405d86330c4603e404d817b06b20364100815d1fa23f147de84e1097600fc38782d505b602dc7dd415d840202040839295255213841da415b81d2011c004807901f64632074c0470012094cba7979506fe011c00480790182504403097950176094cba78633246a03ec36c862301f203a47c88047001201e4060941100c25e5405d82532e9e18cc07b80d901f60d6436c8623013603e405a80e902b605ec040815d1f6642dc08384eb2552081c10784b9206e055c85a415d81020024bca817b04a6011cba7835900f203ec06c815d09d646b20aec2012552041c7e1415b80d2065479440f98c0e52541a696a281d3011c004979504a65d3c91a80e9292a06547c940e984a60024023974f2f2a03dc03c80d901825044309809b016a020407480f882af1aecbcc95e11ed503e626e817b06b2428c10092a9020e3f2c0ca914281d34c3407487bf0bee1c9498282d5268103a625d803f08c60f54986935f081102d603f80470012094cba79795292a0654804409b80c2011c129800900f20304a08979501765d3c3198623016a480c04d80b7808e002403c979504a65d3c1bf96e10182504436c83510f621f6c4bb40b5816a0024bca804704a65d3ca4a819522ad02d618380b500c2011c004807901825044bca80bb04a65d3c31982d50c461b641ac920301ee48d405b8fed0fb60edc10440b7860e0c4c89240b58012480c05a8313060e02dc1b89124816f00249019002816b002490180b5200e3f6c89040b5860a40b41b891688137026c186830721f5026e8a08301222d01fe023800904a65d3c80997948013011c129806108c2067403f830b02ba05ec03a8195064a11f4317800905fe504488286130c5a192c311862906b24c1409b80e902ae026c04482f305e23d2443484b3204e02dc05a80f9092a44c4180910881f31f0c3e087470fbe4a84c0c851c813701840238253061605740ca83250c5e002417f9411220a18b431186290c9604dc03f815708c205ec03a847d01d24c1416a83590c26067404d80f9232e45fc7d3935b092903e6186830701f24a843a587c7092a44c4146910882af230435d40f9a0a20a3482440e9a35a0c34183910f051a44e204dc15d00120bfca08910504a60184911400981f20022006c20f0ada5cfc27f400981d205741858253008e0c9400491c70c9604dc096813f260a18a431181950c264a241ac837308fa064400685ab0c5e01fc0a58587041e05ec0ce846100c21aec3ed88c1052621a41e983611e9212cc04d815b0e861d2c3e587c709fe055c8c1847922d63cc488343618c52184c1ac820f02f611847c08361070e055c7ff902286c3461c325930505aa184c107817b00b6118423c84e70db6042c2b68444852700a42d2854e81d30c2c1298047064a00248e3864b260a18a4311928906e60c8c00685ab0c5e11f40ae807500c249ac14687db0412140c4aa400982ba01fc0a58009283a407c12c4009864a00342d580090c5a18a4381400982ba0c94317807f001a083c23e830b032a05ec0c8846104a61da486c829519b20d64068800901d2137c0ab856d000e03b45b7415782ae03b43e7415789be083c02d8dc720c6414481a90470d2202141b040e982f6454488d914709da083c2b6800701d242ca006c15d00fe094c00690d9238e0a4a004c13702ad001e86a8009000d12e6100820d21350a4e0a584f482af0e449d8400d864a0c2c0ae8195008e094c030862d0c4604b409b86bb001a022c460910d04b24a241c881d0801b055c25982930cee011c230819d00fe0c2c0c8815d02f60c9423e862f0c2618b431182530c9604dc7a484b909c21d4c100885d01d64c14006835904b24b1c1cb8208801b016c6e38f510e724aa43e3800d0886417425b8f649ea302040438f669b8f020c958485d8616094c19286230c5a1f6a3a9c7531ee61f6e04786bb07d65c3a3a9c4b7096a3dba25cc4b30972428485a86bb07ae3dd225ccf9f040203748bc8081096612e480e918f2306167635d83d78b3213e4957429382ae12cc192847d02ba0c2c0ce82930c5204dc7a491ad22fe12ec7d343b5a2e612ec7cd4293861605740ca82530769055e192847d061605740ca825302ae0a4c1eb847919b2454223cc62923590a4e192830b02ba065403f814b008e094c03093f50526436406380d101aa18b43119041221a17248ac43d782ae03e4192862f061605740ca819100fe011c1298061070e0ed666c9156870f0d640bd814b08c2094c309862d0c4618a409b86bb2446230423c8fe1228203b48d2808700b61ce495487c702165b8c83142098cda458a0abc3250c5e0c2c0ae8195032201fc0ce804700c20824316862302ae) (ReplayFast.packedGroup 6 0x68600988ad019602f4b4f88ec825323c4070c8f90026220ca6b86c511ee1b7442d87b310a2209c09480e111be09ec17b82ad2c6623d43b688e303331ba4bec40e181c223ba094c06300c20cd4b75887681c3033c472927710a220442eb85f907e217dc309806700c2193c24240238c9e3c52010c6c50045004e000837f019e0084009896a819b0ce48dc40238cf24f9a009c1290042033c4b3891f0d9205ec06680bd00ca0184472834523960ce4428885710b61e1c3bb87130f66004c0708f150caa008c33b93e68047019c03295308027033c4b388e50d92019c03280610046004c2198657225644cc8738f272c761374143941a825300840678967123e1b240bd80cd017a019c0328061025225744728657068a0ce478a913321ce3c9cb1d826109ba0a1c073909f27f504a601080cf0252259a0abc6e7109104a60678021123e05ec47291cb027e214442b885b0f0e1ddc38987b306aa038619c80cf10e6015c130827b055623fc1cf82eb2ce647048f780e12d4a0ebc38f92bc8043055c0cc81a104c2008409486c904f60a2420f824b04d90a26033806511d2266414492d727ce539433b864b0c8504a60cc899d0042055c274864b09ea27fa010c1a104c206640bd8001019a02f40118013069a008447c899d13e609b420c939b049627041f886e7068a282424a921d1f7e17fc1d0881910221de441b82ab0d32039c094402182ae1b240d08001069a09840bd80cd017a0d14010826d08324e6c12583f109da4fec4f644ed87e21b24011801327f625cc4dc88ef0dce472c19c945710ae58ec7df83a10eee144c09482aa849757c4125402182ae1b240098021034209fc16a82610332019c032898b11d2266419c84ed27ce478c33b85d52a5513fe9fd89e289d3019c0309118834306840cc80cd017a0d14274806700ca018478a911911d113a606680bd068a068427485030332055c032864b04da266446188e9133a539419c83a10d923aaca2b44eb87e24eb20d0c0cd017a0d1427485030332055c032806103421af436486dd10a209b446188e90742573c78a84ff13250686274819900c601840d0899c89d3140c1254289a772241a0ccc1990a0609840ab84e90d920a240cc81d502f6033c03091cb10a223b427588f70662245413d89ed27fa5694501897b0156305c27fc3b50c9d13ae13083350672237c13d88ef2d8e4fecad283c507e254e447344e9892a0a221aec0ab05f90a261ae819902ae033405e8345026e019c032806300c2066c11388ed22624394801856d06be173c14483ce86bb0664033806500c60d744d794e7141213a44ff94b72ab6192c33b88f913e604dc1aa82611ee20ed450244e986ba13a40ab435d82ae1b240cc835d135a13fc27589a689ff055c36486dd10ae1c4c27f89a52ffe019c03084870902181c281c13706a913fe033806104de3c34b1d44eb80ce019403083b5135658ec9f385050cee1204a9883f12b7226921aec6c900ce018c2c385ab00c6018447688f3026e53e20ccc15700ce018c03081990d9213ac1ae84ff118e161c2d589d3119223b44528f0d246d13fe1d080cd017a019403191cb10b61ecc1e4834521ca0d7c801435d8332055c8e5885b0f66214429784eb0d921b04a6b806700ca018c89890e51d86400c1af835d0ada44941e48845227a0e842ea86150e0254ac46844eb8332055c27f88ed074201940318235049641f42758fea89ff22c419c88d889eb1254274c0cd017a019447c834512191256504833911f106660ab86c129ae236c504819911f1111674e92e883330ce4032806321ca3b0c801835f2c61001e27480ed0ada001a0abc15700c601840cd811b0332248c136c06100c6068609f819a833306649da87eb10b2474449c419982ae23b403180612d0a16ac0cd811b127204fc49187d92c4604dc45b415791da089c0ab96850b5624e429585ce82af00040c9822711da24e4033806123a2214442c87e5101626dc494939b2d1a248a000c26d00020664449800f033209b400088930972055a0cfc3993025055e1368199115a23b444a91d110b2202c363887f046a055cb114199819602f424a81a08003000413688ad00c601840cc8137033d0666000826d115a092c0d0400191da1114000415780ce092c84980631fca15b4281400189fe06640008157051a13d4960850384da019c032806300c2092c4638fe5212641e478483a110ea4b820abc06700c6161c0ab85ab02365182000c19909fe09b406580bd00ce0194031806110e209244448fe5212641e478486c923960d7c479885b09d2083c3d98001079d066627f826d044e08d40cc81a11112472c42887e5258609b4a2889d3112d06660318061112a231c09b819889ff474429788510fca4b0c2ab44f5851a23ca273c6e728ad09b613684e689db09844c789072b3609ec4c544eb86be4e42273c06300c25bb20d0c06300c2068225cc14506a11256123813702ad11e62f58648888b1b54a68440995020e421dac06700ca17ac342952a870f01940318b8f07010dce1518f1a86e304fc9cd436183822642192c0532ce90c2e37b938685271afca22428d8d8e1b2449342098b823be2103c39b073a2b920aec15d1e8627748c8415780c2055a0cec66d0ce60c84b74415d8f8a3cd479c415b82b6342c2888d1882b7143428a8d2a82af)))) (q (q (ReplayFast.packedGroup 6 0x1cca100c097076a16f407c80970dca080430985eb0d0a147c771842d0a4a3b4c76e84e100b63b4418993550d06486441883431da90ed6100829b8da21a1402d87028403193477041c7800240ecb5c803081f3025c9cd8001038e025c29f832f0abe014c10081c1224603e4aac4201827e091475184dd1429071e10081c7027e025ca29853f065e1b94373939913ca169c9e3824503923b547518ed92eba0f6c27184970f9a1f04b7183b5097e1aec36a86fb12ee19d477191f90536185c87b44bf800246721daca211b4d080604b94530a7e1b442af800100a604d444d41c7827e025c197975d000241ec0e385bd2ae64e6436994530a7e21e4a5a949300624bb4a0b95e081f30e4c1cb86ff282d016e1da832f07760edc1d280970dd603e437984bf0c261a142f596950a3e1aec1a085250a8a5b7c9c28e971d863b8c76e87b300b61a04270830701da1a441e587a712d2080439c44bf80021bcc07c83b5065e4fb41dc83b7074a025c14c8655097e179486b827704fa443225fc655065e1a7c37584e90dba3b3c130885b07020d543d9819507920cac78e876d097e2efa274c6550d3e5e1c7598bb919620a1c6d644dd846a08bc53740f9876a0cbc1dc83b701f21ad436886fd053236d465c8dbb17824e1c143833906823aaa07cc3b5065e0edc1d280970d561a7c3758cb91b762f0419c83c90f5a1e541b18281050e36d434285eb29b61aeca9586570a8a03e225fc33516f111e63429694876b1b946db8db90dca0e945de869f0dd60ce4388424daefa0a2204bc6e71b4211e43738d990dca367c4ab8953065e1a7c3758da3076a1b74428885710b61e1c38987b3049a51549c38c3b066a470443b83c92bee142c28c8203046a0c4c398866f0e4a0ab4417809705cd093634f86dd10b61ecc373895712a61ba437584bf1b3a2edc19c83c907a23b241268359050e437475944bf88f21b9c3728d9f065e5a5461d833506823b2223cc6e71b461b9c23c4495846a0baa23cc677076a3682175c2eb10ed0ed634f86e727ce0ce45db43b18caa3b821c3c83f2f210cbe19786e9173e089c37483872f52297a1c3c387026e1b9c3748d0f070e07ec0488d1b0dca345c37593850f1a344468c8c530672056c9de97d5183e0ab417343878dd234443748aff046a0cbe3748d191a361a7c37592e106722e7a175c7af0e2659ca16fc8072c450ad62de8582851b0afc055828d07c20fac26a428d800256c4018838f2b910a26000912d121e0afc81d426dab7607ea127c3a11211093610193e72c760c4c27080eb0f45092e37391ec846f104c2af4095871e073a01ec03d05be093c04a92d1056906862b6932482a700040a08df8829f03f49dd4129851e24ca070c10d02e5033e726817281973cbc77240bd8bbe244a038c69f0d522732033c52f2fcd018e08d945080c314bcbd94057873a4942009c349050a0ec41b140038a623e12000c05711da08e40658013017a0924001806300c23c2c77794eb00020a7c83a4001869a0002032d4c103c23bb202bc00100260e04323888b07321ba402b889f124a22b202bc0130002223c02b83810c8e222c45689d3112e1b4c476806500c60df41d28067271e09ec08d9519114649dc428875b0fca5cbca28927080cf004c02b88ad0d7a274c44b86e7110a4fa44554057802622b400988950002000c032806323a20e0442d86470daa1ecc445837d07320e941e483391155003e33c96728007000406780e1025223dc0a7801300ce019403188f111f20e041c3800f0db2000c47593e329ce1c049a240038252033c07088f711f2003c2828013029e23bc44186c723a258ec428885710b20cbc19d88110e26202c3498677046e50e4130800300ae23b2001c06700c601840018f370ada3bda001c06700ca018c00190f32036436c0aa80708007019403180030ada3fda02bc2390ba1003e00080cf01c204a40a7801300ce01940318057001e23ac9f194e70dae19243808386801f033c033806112be269c24083f10026228c06580bd00ce018c03086d3001e16144c782490a5a4bf438a414f91e2192c4724057819e239412581a100ce018424083f100ae0ed447a40578d8e1b7442b871310a220440708013019e019c032806300c2228c25f89e309fe17e434a86930bba176c07680571e6e3c6c77b84dd02a61cda02bc06700c6015c01b97390e121c6c0a787bd108e406a125c1a10cee08de09480130002019c03283810c9e23d436c847883431b1c672806700c212041f895b911dd04a60708013019e019c032806300c204a43218677076a1b44a67864529ce068411b8487111e259c4a8954d12ba1b1c9fe902b21ee3d1c9f3815501ca01c211bc1a100ce018c03281290da21914a7383b5299e190c33b80cf00c2141411b824b049a25444d589a5090a1a4c1f888371022525a126c50527c9092e00980cb017a26b412582492d2d08de11b91b08497004c455823911d908de282806700ca04a4321870102521b440d088f700ce018c032864529ce2e3c14686430cee5a620d0c06700c6019409480e10da21914a7383b50c86004c00080cf017a01844b588ad10fa26bc24284872896068412582190e023bbca758b8f12720d340aa8ff5201e408480d8feb049a0ebc1d684e3046e21b2125c013115a032c05e806300c240a47a282492d1d) (q (ReplayFast.packedGroup 6 0x36cc3558d750a5e016c9a58849073e18bc61f46ab9b621a062888c531771197611c97288c8f1b1c9b4969b00b65f7458a462d84c225c22cad2190c911476ab590c689bb4e44658438b834a41ea158c05b2b4105de1b58176835b18b40d697cb09ba16541588dbb1b16016c1cc8dab101a212437688070fce1e341c585ab0b7a365ca3685cd2c464ed491982270a0a2c9c08d83f103f648e49de80911b72311c157938a871736ac3238cb90716311c36a805b0a3a0e641d287030cee20ea1c5cd8b0c8e32e436a839900b6218440d92b910921f9c3558d970a8a5d6c83d85a11b72069424585d90cba19dc38183a507161ac42aa855707e21a02355c05b1b1621243f3852f276a48cc08d83f10d4a2c9c7c2949514e91a969de8533044e5662340c11b00b60e941de867b2b062c9a33dc00101564ef42999677255a07e2323c39900b6218495c8349302646fc0d282ad20f6168cb668d970a5a24846dc4639855a0caca4246338a5e18be36380ab0eba1b72158c2b10c59126605588510eba20449cb852d0d5a0fc42d085fb0a66126413092f105f90d0e6be8dbb068636ac288917a8b2b18b4be5805b0b2a362c1cc94668b2b1374316805b073216546dd8d7b2c9d16563168399035a5f2c02d88490fce16546be83431b5620d4bb2848b2d5e365a26ec4dd0c5b344c68c8d1b1a1a5f2c02d862d0c5e326c319973128cd0d4e08d83528c67344402d923d14be5ea4371946710a221641cf93971016307c1f895390ba518be686805b0d921b744288d1128ae4e5c9f5973107e2307c2998505078a433a316cd131a3634342cc8d0a878f0e941e346158b5a20122b7c0a12975078e055967703f2122caf541df8bd658720edc5ad03be514493687e303b615ba0efc1df03c6596a2eed3052f99176e1d393e88b830e9cac1438983565fda0d6c1ad2f960e24686442989d2362a1c4c4291b1506b61c481ad0b82366c6d18d9f073225c4130805b28be0d522e0d7cb071206b426e85c1073236e44b8826100b6219c3f585388ba302ac17d45c1835a0e642cad7cb09d115c638987b50d2913761cc840380b612b46d941ad835a5f2c2014389835a5f2c20183891b4610a61cc84e887eb016ca2c43898a625f2c0d683f50806016c21486d50732212c43386ed102a1fac3d084dd09ea36d42f597cf0d0a19bc24582ad049616ac38183a507121abca3d853889eb016c25644e980b6519a26ec05b08060e6443387eb109620549db943b28a10406299967706ba0404aaf444386722f02214c53100b610a41cc86ed0f42110c02d91bf055a51645318db48887016c37687a1196632e436885eb2f9e1a14337848b055a092c2d58703074a515c3528388885314c402d85d708520d24366839923d110a602d84e91971100e02d8d0f1a3614c4a339731073e307c05595431a210fd66cd8d1307320fd465884031b5a0004be7849b09161a142f5866f0daa14c402d844304961e7cad381a5035616ac08d83f1163e1c0c1df93d712c607d2201cd13073236cc02d97f087eb36c46d9805b06921b241d393e9187e1b741cc885110b61e6c3d9838b07120f240d582ad0656521458f433b850e43da04dc48f01350ace29795b4835b06b46be8d0b0563016c0d7c399095906b621497cb00b613746bf8d0d129e361c6c4894d1b06362c24784f51b0a1b44247839910c258d49ae94a9249a4ae41fa840305660ac433b867b067606b448285950d6216acbdb838a835b06b40d7929a8677144c19d93a489eb4de46c444ddaf9610a426e84f52f96016c1cc884b1092205442983ff292e5e2c9ca8db889eb36bc6d88d9b091e14c402d8399120a212c4248867034a06ac3ea87e710162c7c6d294512e524dd408d8227012207ca26ecd171a26343c298891a885315c421444438d0a17ac430924d26ca122c3364429885213d426e84f508860ffc02d85c11b3a14c41cc94268b83016c27645b1805631a22b8c6570ae11666ad294648ae35c1c295d1f72f9d13d668984f51a19147602d93e889ff307c1cf805b0526345227acd1b2ade3452276c399052513a636297d8885335f468584291aed13766c584291b09110e6898db31b5a10a6362805b2fb10f6e1ce97f087ab0ffca2243b185920e42100c0b328fe0134ba6418782c65cf204bc9612df21ae404b40f987fe3b4a04bc4a121225b9c2d2405b8dca08046dc80f91b0e025c21483b10c261b442f181871b26016c2d583d5065e137476c43d58d521a7c2b8432f8dca1b9c1ed96e309c6503a0c3c09704021b9407c8d8708520ec42f185452ac1016e04b82010dca03e46c3842907621b443098db71b720cbc6c9805b0e06369c33b868b1dbe16cc27492191daa15b474b83d5030e3a8c496823516450f562fb86a91d26474442888570fca1c4c2aa804107aa110c3df97910c7113a60008edf0dca364c4b2832f0b42457459197b1046a3b54751856d20e63a5c0c3835488531b946dc869f0dd616c46d7429ba87601c2100c2010bca025c21486d10d0a25dc14d84dd8b321aea214c4290dea025c10085e501f225dc28f83b4885308042f280970852147c26e44298002025c100832f30665a442f286ef09ba424421482c92219137604b8201065e55ccc1996910bca03e4b2981c700aa125e32a860a876b19549cf43439b161fec6d940398072) (ReplayFast.packedGroup 6 0x19bc43485ff103220543d988570dc636ec43b8c4690d3344c4348dae90f3499c0804875a3ce4a4438148738d0a479a436c0ab197d21a66d88cb12e4e30fa41fc2af257d0c9e3478702864704040a28323064e1b5491e83550ac214f42a185672d920df41efd45d04290c9e0808145064e1adc2b0432782020c8c2c69721028a1c0c33b8657064e1ae429f85430a824e3465f826124d60134018827304a657b42b383f107be19cc41f85ff103220543c688570dc6346c8198c472ace36e241fcdb31b6230fc6d686c5066a4f9a27fc83f1b6513761cc839f183d0c9e08092590b190c8e0808323028a21a491e8872864704040a28869074a0f0406a8327064621d4b9086f324ce150c2a095db10da4e340fa97a504c2089c018856704e60fc427f84dd0bfe471440c44dd89ba36ca27fc39909fe344a43ac101028a21a4439d6132bb61582438c0cf06f921b635c983890d30874b16485daf5e0d52423c1cd2af65e5c1aa483f9b4a36444c48d9a9063578c658463d87d2431a000c0010c7920a6000910c9013000481d4805800240923fdc0011fdd1f8e00092228fbf000482047db800249ba097c001025d1f6600097c08faf0004beb47d580025da23e7c00120e51f360008bda8f97000450047c7800254f23e2c0010fad1f0e00088788f830004bd647bf80023d3a2d7c0010b5d1ef600097508f6b00049e847ad80025ac2220c00108811e8e00097588f3f0004b894795800224ba3b6c0012a051da600095688ea70004ad8474f8002568a3a5c00118951d1e0008e028e8700049c047398002292239bc0011e2d1cce0009206826700040994731800233fa397c0012bb11c9600088d28e3f000444d47118002520a384c00127fd1bee00093d68dbf00049f746db80024bea36cc00110d11abe00091f08d5700048fa40d78002035a018c00100611a0600091c289df00048e644298bae55e20d6c81d14ed047e413881c82035f2c08f8101162e0e842144101835a360c0808d891b06362c91e8137195a0d5432b8bb50d920984acd91e325ae36142ec828129b6361a080cd891b16360453582390dc6214442c885b1022202c3d9972910ee35b461b80ab0202361c23c97932f763612080d49728720fc4130810089d308d443b43f587420d8611783d0868717c4b4e430babc651741bc411f89de0c2c1b081ad2f96047c6dd8dab00b62c9c1d096ef0f561bb411a86d321d651b42d58343078f08d41d0805b10ee311cabe82c3055a510c6dc43438cee1a441e38702823f0c2c1b081ad00b60d0c59283a107ea32dc1db95e313520694539811f2bdd0d0ebe584e906160d840d683a106862ba41db89a909f7195c1228a1521750d0e000830b0742472c42988570d9206b445e834315a213bc1b097cb0db62c8c36f857104ca14b429886770cf2098458d8b210b7a55cc83d936310f2501405482fa89df36cc1858b1f1b4a0e8411a8361035a5f2c02d97dd21d651b442985050b56472c65883b71352195c12295fe86875f2c18584fb0a4a10b41a184e90b320e8458a430b89de0c2ca0f83610d0236ec0d693f31b4614c436997cb0db21aaa340c4ef0616507c1b097cb00b6519c0d693f30da61a04355c1432efa4c84b3b94b530791a06000839f27e61abc61e8c3b0a621a0460695e12bc60b240de9543014e12fc7f7468180024fcc61d85310ffe1b2445291cb139a4da4aa183f110a2046c3fc8809014220441aa94cb04c216ac9db8c410d0a5f3c531936309364f5a277c1ad0616507c1b093f31b66366c27785311b4a06b4be5805b10ce2124ad3879f0ffa202c42983f10236532c93b91cb03c616ac6d68cb102861a14a9944ef835a4fcc369839f187e5df405586af264213bc26a430b86c210b42928681068606b4be593f309d216641858d71105235e2185c599073e252c61a977d058626441c881bd06151a9625f93868d0336cc6d88da50d0235d2323c9b7269620221b0c3610c8e1a946cb46478d56191c1b097cb00b614bc37d8b271b560e8487596ef046a509c3cf8505100e26dc1f8811b1b4648e41aa862d1b711bee29797cb035a0d84355864700b61b1c9a5884915a21b6c36fc05b0dba21443f897dd16451b6e161899107225f547bf91cf0de655ec35d83550baa56da355c3612f96016c6d98d91163e1b1c1d086de8c8f0d84be586ab09f6191c352cb190c5f0e8427a44fb80b636c46d28b1f1aea126611a83a127810d860d6862f06c2507c27d8d971b2a363c27a839f18721abc6c986db0d4614c436e95b927fa36341f88261093214ccbb9835c89f714bc1b081ad283e18bcbe5805b09f636ec6d586d9028636e4ada86db07e21e7c08d86a48db71fc4ada8807106e0fc429985050e5e174a36cc05b0d5e311c1cf9659066a1bb43cf87ab0f1a046c43b8355044e0984ac681fa8d5f02acbbe82c321920e44185c4bf061513ee29786c709f6050c05586dd10a21d743f88da689f7016c9a5884926961fe4363852f0dba2734428811b10224e5c1aa83f104c24edc28d85d509f60e7c61e8c410d0a4d5428f848b237a30ea27dc0ab0a6613ec978985086c318bc35583610b3235ba1b0c3610d8e14bc2cc86dd130235e2355c525085a0d0a1b0c1ad2f96016c9a58849073e1b1c2cc86dd1ae630d44288991272e0d840d289890e9d18bebe58d911b4a))) (q (ReplayFast.packedGroup 6 0x562435d4c69828627fa0c2c2390b9e06142d58155049a37eca288e2a91471f044514c5b82862772588cc5b16220e6c5714c5b873a0e8c6184c4b87422cb2623c3a116ad30fe2f6844b081a152c9ea4c378da220a250ac6d1186d15962a086ae89df159413e8a14868f00bc1f384ee85cf0e941a382e697231b245c8460d84fa183261eccf90d923b2ca2b4c3ba4421aea61cc87716f930de3468640986b1b940334c0b96764ed45a3499f933e15525edc6c70d9233825dec4512b96178cab68a6e977310840288566825f1584bf2812e83730e4c1c881b926c2035a5dbc6c519ed2ed66a385ad1a7d2e3e2438489089610d25b7c279164f04ec1aa48ad915a0d420b3c45102ce08942c34b2196422b1a592c39f073230b2591cac7170e2c860498bc896371ba43728bae9633515c510c6c514412b7e58c8adf073a30b258cc3a307362c3258ac3a1073e2b7a57fc5bf0a8a3044ae94ae9805a151c53f4acf82a60d4255dc39f0732302a54ec34f26fe0e42539c34f06a25e5c7e94a71846a2782537c6d7299929ae11a92d294931ba43728d6094431b1c3648cdc92bf257c17b4a1584ee1a02504c1452aa24e342b085430d5d281673c8cfb191a27646ae4a0386aa0d3c09f8380940303d4ac2415f8386057a4ffc399073e30c24f9c5490d5d27b637486e51acd278eb2786a90aa91fd61a487f493bb0e641cf8c2a93b30abc92549d38dd21b9461749c189ee26e602181fa936b10543044165877e05924d7c2fb05ee03cc05749adad421cec4d5c68709512606a0e898091d31b541db95e1283a23a24d4cc4f0291269e026805103f526963a581fa933b01d40cd4999884a18224c9c6810abd04ae09588de931f043c916498b82da25724c0c295062e0bda4bdc0c101aa149a4b9c8ed271d25aea0e977691875174461496982da0df24b3c4892486066a4b0ca1f045e08d454e495fab0a0be24aec6af0bce1cca4abc5e72db90dbe18b836e848f030c069824692ab49146274953873e0e8456e49518a5e56ba4a7c009090925362d683a128d924e6017801b04fd231e37488c692673be427c892e8b7f15142df492f8a7e26fa494c6810d75249e1d08b04924714fc35d49218d024f3248fc44b0a9e5d2248ad7970a9d244e1cf8c288e13006c384490fa8ba0e4a486cff3020123b60a388ec92131504340812f084e159a483c5ef0d7217b4097856089fb190c32084fd2c8d24161d08ace8c7f1ae42bb863e91ff054c0fd48f98d7218d42c448f7889e190a47ad305118123c608781d0911f1ba444748ef87d21212476c135006123ae2978f8491d323941c948e7abc60edc472d45d06f9238e1db892c91bf06fc9e548db8d1a1a2c06b48d9901216ba469c3e92bcd23463729582919353fc3e248c78dca356a461c10d1f59230672e927a916f08d432348b1a92a0dfc456c6d9069d22ae1d096ee91471f1cae0489f8a8e1f0a44dc10f0291225e3408236912b127cbaa489384c24e32352d77d132206f4352488f87365962158d3b30a8a0ac49a74581894e19b2158c1710b0e160422993a8809f013c05582b0911707d491a81d3033516562ca93548feb0abc3fa4889a82e0b42442c2351107024c744487f8b5a14dc9244151835614dc0a847f5891e14dc0d5954b0b2d19f60d589888c5f0dfc92b44fb891e504a1e3c7f50b2d05460a8944e850306ac4da424b901e206cb1e4101878e092c080805b24ae0dfc1408dbb164a32dc221c3a128b10a061e3810124ae195c09f835504c20dfc125828108860e84130805b0cfa4872221c24b02020f1c92b837f027e0d54130865705020e8402d8db328b232c2140cb27163e2ba455d86c90672566c8f192d727ce2c842ea82810cee1b4432043c7849613ec1e3862e8807193485d43c78886092c20183c709f5100e58f83a1080513d629e87c28887092c43f86bf09ea346c6dd8dab08862c9a27ac24b2e6213d243fc24b2e62100a317c62f1b750f1e1d086bf00b6519c40686ed14ea36ac3d5822f21d60f4434883c690f31b443e286ba8887110cb8f483182325e2401844ff8aca0d542a1854104f209cc018443181824812192c6d10d0a1c0a191c5c501ad0ac69cd85610a8609b2065c0cb1dd212d425d8ee684db09b40fc404fa73615842b385430a8210c4192804f04d9092e43c832302020ac44418143110a496c09c805b09fe1afc43f8dab188e365c6d1839f0a6e16b4424824b1026122cbe78db513b20d5227fc05b1b6630fc27f81a527d620c2441c101056204e4a1492590ace1adc2a193150f6a0d5243fc10102720d54130923d24b632bc33e93fa8f4702ac0fc81bd28525df41aa82730f4521e61588879020108260e08c5b041226448b74879827250a4bbe835524b209cc34042b190f221fc6d88a73188a36a435f82b090ff0c8c43c81430202016c44186bf10fe29d46d59693188d22162508c5a910736cc5388c3f1b4a0e7c19a823925c21b1436486c71b5a32c46c885eb293d21fe3718851102205149c682610cfa17fa43ed8010a6521e6191810128b60514bbe938d0b1a09cc36a83b70ea60f8c00045db8d7e176a434d6eb211914061d3823929924952191c10128b60c8a192c32508610c8e0808145064621e435c853f0a7a3dac9c68c4303ea07e4bd28261247a089c908926b0d02159c280827307e2) (q (ReplayFast.packedGroup 6 0x17ec1e98e1f05060a1403586ad1146053480e85751bf928de1d2892d118d28a635e8e1102ae08e4a568e0719a60e944968d3694232f54ad28bc8939321443f280630baa1ab42ab8d7f2d3a37f20c2d4570d52550a031c6e5030a018c4e48cc5146d27260c2806314521b941c08a5b13925ad450849c98672008452b8c53139229546df8a530a2a29324e4c6e310a2209c40885d90a36525c13083f1199a272452895a5149d018e031818507022dd43728cc50682369460d4b758dc6216c3d98b9b16ea21dc11c8b9480c70e04a698063030a0e046f2824d87425c4457a40638702534c0c283810b1a1b8c42c880b10a21f943729711199e33bc25697eb073216ac652824d06a2018c6734185977a0e04733818506821b946d286c90dba216c3d98a2f10ee5ad455a4ebf8bc65cb2733cbbd030a20cc6f2c6e5095906164f7818496bb08bc5ae4dbf8c9645526d9c333223908ae1d7822b079d3376199911e977b06141c089ef06822ef466e8da58672447266ec18513de050c3648e932aa52ef66348dc695531b5c2298a7e954b09dc41649ef8702534a4ecc35d029f053c2e847d38c962ef23a6c65522a91d0e5e988ab158906161c08185048a36941c094f4883b09145179094830b1b2436e88571042214440886e507021d0c25c874d0fa62aa44ec8a9b15060614629943328ae14540558505154a0e64080875d0a661b44532852d083a432466e474d9d7e28c23a1c381147a1b2436e885110221d0c75f89d88e8716343a186c90dba0e043e981852a2e1d3462985050a6610344e5c34f04e62b3a3a6c0ab10b2202c70d8e670eba08e4bf5853119a616ac72a824d1ab9061636486dd10b61ecc42b88210dca0e044f7833918a650ccb8086c90dba2164405874d10a21f941c089cb12ea37940c28d2493971b2436e885910161d3442887e5070236cc28889cb1aa20616bbe88a30309326e6df85111c1927be36486dd10b2202c3a688510fca27bc73384ad0732357464d83509dcf34742888d309dcb0e646b6969b1a551d0e372874302863a4ca2c47438d921b7442c880b0e0a2ff45f782392e52334c2e98bc717561414055882d2efa43242998c7304e61d0a769cba31da35a6c5d04ebf8ca250e2749c399073e2dda615c3492f89291694482590721276636486dd10b61ecc428879b0286316c52289d918562eac75f8d50947f14cc3a18c72830b0d44098811b02ea402451f93b50309397636486e51c9a5a6c61094589c9b1b94611945890fb21f41ae4e2b9b0e425a701c02d113d2abe36486dd10b61ecc0a18e03155e359c738823919a5380e6bb86c928c630bc53396491aa937ee922956092ab25540a44df99ca616646eb4dc78dca51626dcc5152ed936de62d945698430e641cf8c209b6b37940108de89b6758ec01085111cc5326e08d8c9a98ff122cb5749d993b20e9ca568c7e9b6319e4bc84a45948a3f3c53243238b8e0c8a6d7c24d0df224b230cd43d0c3136b69fe85d92b72369e13083f1139130969f584ad16830e646124ad5ad6a2d023a3c3a1073e2b5230cd67b0e8d124e249861895cf0e841cc8ae6959b0e841cf8acc98d731ac7e78d3e8c734ddc31c80209b4b361c84a4b5d84722d726d1c86f21161f324b9d43d2bf6572c4b94d87aaba361a4abc5e312ad1a969f686a48f4705143d148f98d6a23e231fc6d70c7d14061cc85009b430e64a18424d9eba093205bc6c5016d367e34f97868e4b26d43924a6f8c965992504c64b14dd0876a2d8a08825317bc0944095843a02526cec3e11fb1086607f82189b3700b47ea49b58bce26d26ccc6bd202121ae2a0886a834f020c0d34d978dd25f8a6cac6e51f39364e35f979e9b231ba4bcd48238d9a208a6c7c0a12ead363607292a48e731ae439c47d5811a1f526c4c6e528851c661cc87188d671afc35944b7896e464a102c20526690e561ca96aa8fb35a443ec47cda87a1f323cfc3950f3d02f636580bc8e6f1cdc1a749c98ba22724b3b4d87943a08e45ab4d859b0a0e74c214d8596060e6c56a4d839b060e8c1cd8b0e9b0730bc1ce8ae0924f0e644934a39873e0e6451c4c23873e0e646114d8187420e645094185a7da2a34719818519b535fe7088cd1150a08e4bc14d7b967e4ed45a44d798a5e1fc26bbc39f073230ba159c5f7073e0e8456b8f3b05662b52569c39f07422b4a6bac39f07422b826b9cb012d36417a6b8c3991a5135be1cc8d369adb0e6469c4d6187420e645874b0187420e645804d1987422ca268bc0a900a6555268ac3ef0d6e1912499c92f0956034c9d889329a27352c2564cb7996e12b2688c3e31a1f014c21a49298da224a2624d08b1891342e36b8d0a9a1b108443783550aba1cba685c4510a7a29fa217c6bb07c6157421743c3878642ea67fce1b11562d92494c7c5125133960bf902a99c34b742a287c299bb4fb438f4cbf8d921b7442b871313b2470428a8d50997341b47eb90bb10ca3d1a36fc3bb07721b7a65bc6e90d3e1aa43728b0f1a6e5f7c5334cb38dd21b944e98e8f161e024c6944cb1890a5de423f4c0b87422d0257bc3a115ed0a261d08c0a83c70fc40f140a5a9b249fc11380a50b9e16ac1444caf8d02496256ecadd16160e8c6154add87360e7456e4cad87320e8458548a3870220b41a882731145326e5548e1b030a51449f98e54991b) (ReplayFast.packedGroup 6 0x213c3c888510fca0d541a7811b025a065421c93b50ab6155c35883d90a6a5b0c4f382892aa5279e1f882d50d921b7442888270dca4ff4202945911560c345a58b4509164a0c1e244398d921b7442b882110a21f94372945907420a246058b39157e56e41e2943308720fc42828b3d099a413436887c500620afcac849d5931246f4b0081a5091614141cb82f109a1118e43282aa88730fc459c8b35166e4e0cb00843908c61414240810089b7178c61b414f8026136c05e82b3029e18ce36486e528ae050c36486dd10ae20841cc839f1d2630a46348c53286614546169523183d136e00980bd0566053c36486e528ae050c36486dd10a21b946118c5b1af230920a7c1370d921b7442c880b10a2209c3fb87e5277a36b4055822719a6136c319827b029e3242319cd331aa218cc69f44db81565df4416937d21924e3c1398a3f0a0a4ef411385d31c1a38cc723852f03c648ca159c013017a0acc26d89d50d921b944f2d45707420e7c5698adb156a1e8c57148a3a0be228c49349d584f61b2436e88510fca1b945b78355023604b43e683f10ab6371c4d9c3a11a322ce455f87a315a9136e372945909b6050c1cc839f18423a4c6148c690f47144462944db802604dc9c782b3817a1b9436484db0f4613bc15994568f471b9436481431cba36da26dc0bd0dca1b2426d87a3136632b4a2c49b38dca35cca2b47a389b602f436486dd10a21b943d194591896229e623899519fd1e8e0098b6f27da02f426d82d50d921b7442888110dca05ecadc93fd28ae0fc413083a106aa0d3c08d812d032a1e8c08088a728ae0e8436e88510fca193c36887c50d7614b42ab8b291672265456a48a7982e42bc24447a3a7f2290459444db89b6371a186d37b13664d9c186966889b7136c1cc80bd0d921e8c6a88d25132a35723d1c3991dca1e8c698969b1a451e8e1cc86dd10a20f1477385111af2347a392c8050da2113c345864889b74fb4bbe8013105a09cc1f686c904c24ff409b80bd09b606940fc926b072d136e36e88510fee1c9426d83c50a22372c96d8dd287db366c40489e526e620a41f680308e4b38346ee96551c8d13be4a99456881f26eca6e842509dd02f600986c90dba21443fb80bd043a103caa9470f875a1c3a341c6810ac1103e09f938f07420e7c48288b515ae2b6c501922d034a4f2496d8ad92e7a1c9205ec013027e02f420784191b8e1b241d0868316ae2c7c4538b64881f02f40098dc707421b2436e88510fee0dc411e8b47165a311ca348b4e847b06cc9fe40bd802604fc36486dd10ae2084428879b28b608f4207886b08324e3402781432f2e31ac08092590ace1adc35c96c9140a195c05e8cbf2bda3222027c13f08321e8c027440f9b8e004c364840f047a516c09f8c5b09fe4c549c6925904f21a02207d45b027e1b94af89259271a0fc420780550a8656e401887a71b6d274606087ba836b06d49b749c9966a2cf421d8b16932b14441e248a78a2a0f161e2963a91474ed408d938e91272414a2b487d87ca12023d3c27306a91e0613d8b6f06aa046c3b3c12d0ab60fc43e64725aaa21aba341c5d92596146a2bac2bf0a0f0e5c7bf957a891b26d43578724866f098443e42b78156550a141d2cb287108f644993fc81370ffc04d41b384c2280a035c27b083e368a031c27b1059004e031801317322964371885b0f6601ac60c92d3047233c2035c063002601ac6548399302901ae031801314b22e64371885b0f6601ac57c83f506723412035c06300261b8c42887e507020d4425c811b19a251446d78ce88027018c1c086c90dba216c3d9806b1466004c523833123de0e941d38a67069e291454e839107260c540b8900080270e04031806b1466141c16a88a70d921b7442d87b3109e1e4442887f70f3607542ba8a6707320d241d3819f19a6271c925801306ca0f249328283055a0adc085832b066e1dfc3c094850efa1d143ab876714f205640d9823d091a46f22bac8a90d921b7442887e509722a141a7835104f609cc08d8acf154e5144ad28a9514f207042a5849d0b4d144e0288f1880d7018c035850787022a7c838406b80d6018c557422ba3de51341e44185970e30145d783352c0d01ae1c094d300d505362ad8d3680d7018c035858d029a08ac05586c9030a2fcc73286c90156061436486dd10b61ecc428881113aa39c44e8833918a64b841e493e70a0a13841d685332dea0fc43d394df0d0508ae3648bd51c460ce497082391c21053636486dd10b61ecc42986bd029a2fec73c81570672394ca2c8a370791053636486dd10a228440a695a51be60ce497082391bbd053636486dd10a628a2035c0630d921b741c08399097201ac055822b17f639e40a68d5a84570e04031822b10a220449cb83f12c360d3c1a8826104e6046c0a989c90bf508ae0558bd51ade388c0a6c34f2efa432462982730a0a28fa035c38100c61b2436e84b910b61ecc42b8777029a2fec4f489e71bce38644f58e790672314c1a783510456144c283826104e6046c0a992d7055627341e98283050a01ac29a929a829b1b2436e885110220e040a6834f06a2098408d85fb0d5a27320a6c0630d921b744288a1110b61ecc42787ef10ae1ddc4088381132a265c7118dc1069e0d44bbe833918a609841398153045646e49f382a70556144c283850f0bfe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35c436b968b0e9d0cde00980a524b6008436486dd10a204dc40883371cca38441ff830c866f029400980210d921b7409b8859101610e4b4d89eb066e12b44ca8e788873496c36486dd10a204dc4088e190872082692d899706aa2dbc1308273276e1d3c7018e1e814b082405280130d921b7442887e50f0102961048021096a373436486dd10a21f946ef93b51bce50844bc855110b2202c42b87771be6284419c80a51ae2518c69440a5823602941aa8df904c226242318646896b082436486dd10b2202c42887e5004212d4b4d89eb1c764ed408d83371cf2265422344b59c6a5d947324337918e0294ace42098042004c10482891c223704711851118a62f52104c6c90dba216440588510fee204401080130412265c7088dc11bfa386409b8337014a10e669b8d6f28c50cde70391bd2c0212d4c0142098d920084009813928b613fc1f882091bbe379c6f98bc927f609bc1308ded18a634343874209802604e4a2d84ff07e21b2436e885110220084104830db0063992104c013027213fc1f880210d920cdc00981390dba214c4289457061a082219bc6dd10a220444ca98031cf1082646382092b390c364088d9307e257c205ec811272e0cdc2fd406f8a5e1d72010c5b500de02f418684392ee21b2436e88510dca1f4427788ab0e420084b1d9457073e2c5456d95230a2a2b42277c6c90dca13ba2dac0bd061a10e4319430d8dca516436486dd10a210e4009806f061a5c843e88811120a254ca1c8261164e18e2277c83328ad0c36009806f0d9210e40a1925b0dca3934a2c86dd10a2209c4088399073e277447e95b928721fc420283f70a6214d46138c7f061910e636486dd10a21f9405e806f002610e4bb884ef271e0a1439f44ef881e10e603780130b6a10e4b9086e509de516436486dd10ae0e841cc8cad23921b849fc85710cf20404a7b8b0c89df1b9482f9458887316d4037801308721b2427795528e87048404c44ef87422dbc9f685510d921b7442b871310a21f94372863919fe311c27787430cf22d8462984cf0a0a1454456810108a253dc5a79451114a046c1f887a70902063c3ef463987424fb436486dd10a22044a1c8261069e0d540c58195023604b4408943904c21b4c3f294510fe214b43e185830c9e5a9c2de9575158110e62da806f00265c8437294590d921b7442b882110a220441d08c0b08722ce455f95b928720ce4a1983f104c258ec59e834f06aa141428a81952fda04022dac0bd00de1b2436e884f0f2221443cd80130b0e02ac31c87f3026e07e40d2819f1aba35445d58503056e314c6a386b10a2a16d408047f3815604dc9f690c916de0d5413986d300621ed4a5a96768c731b2436e885b0f662144055858724b61e6c70d898d0c7204dc70b93bd03f22f4c3698227034a0ce40cf83cf2c7634cc1d2850521922dbc1c88533051a1c7a3e8c6e50e8e5162370c6c90dca516465686e12ef51d9e13b86d70bc6540444f876c8e7f1cfc82f95528e7f046c09d87668b0f1b7442888271022161a387c51502010cde1f883368b6b16f436985452962160ca7b814b06ca0e949b1976f0d1e0c84a4245878bb256e46d394388a0714c415b44ef99fe1a5419c874289834a342c344bd8732244a11ec3a72afe271a05ec6e50d9202f44f280bd0dca050ca2c86c902130e641cf8c21185226544ff40bda396216c3d988510fca1e6c37286c9002602f4084827b1436515c144827b074208f425e8b0107b2346225ec28904f626548e483d9181508f659c83d91611042637286c928ae02f403791cb109e1e4442886e50d92004c1d0810916de08f44d9969b114d08f6364823d27da15a40bd8c4b117e2af468c95b927fa098c3f8840507ee098429686b10a6a0d54008812d050e1f0c597423d9ae632b2084c2d50fa2004c0bd813f273627f411e83f12bae312c6238b4f091e12f48d184c10a1a218c58f847b1e7902f60098137271e1b94a2c801300de496c8e588510fee1f94364817b07321c1427780bd12ea34945b7882d04e6133c3a740bd82120e640ea8041017a4fcc7238be70f463952277d25b02f613bc5e38de9067236d2277c64f02120e640ea91cb10a21fdc3f286c9008202f44168a4527e643dc5f382871ca102f61cc80bd041726546a8410997a6386c64d8c52808314c4a2887412caa123c2c880410212082c39f440f80260f1613d8502856704fc2074289827e4e3a0a7c1ab033d02f67728d5c80df02f400982b3029e01bc14483c5120a371a1e2c013017a0acc0a7806f05121b2437283c528ad110e26f80df075e1c3a1ecd3ed06aa046c09d812d0ab61e54a8e43c5a7da1b2436e8857104221443fb87e507420e7c3a38adb15ae4ed408d83552cf209dc9168ab5034a4b6c56c84db162a50cc41942898d921b7442887e5050a228caa9428584f650f45b78355025a1f343ca841500620afc17b82fb04be03ccb6a406f80de1b2437284ef0d921b7442886e52ec651641d087471af22b5a037c6e50d9201bc1428cad28ad0a1636486dd10a21b94a2c905f1af2249a037c6c90dca05ec1ec826128ae1b249fe84390dba215c410877710a21f9437283a10512311c67f8743119e2d1c46683c5067250cc96b92330a5e1454285851905560a14020909f00de16d43f944398dca110c59d43d996de4fb41c186c90dba) (ReplayFast.packedGroup 6 0x1fdca1c8bb7024d05360ab93ed03aa0fb40a64157993e32942cc8c9c824f004c09b81d5002205ec382812719810536371885110221f943fb8127197633046bc8cbc824f0a0c667804119cd04860098011026e516c92d84ff07e21b8c4288811292e336c6778cc119f61b1c4ca40df874e08aa04cc2871d5500861988ec28023004401080df1aea02640098127029a0acc36486dd10b61ecc42887e50f0e04846418bf31c2247bc1d28391055a0f64130882f1ce1048615986c90dba216c3d988510fca12cc0ac83d9245a0694090827704fa09849f686c90dba216c3d988570eee51643738157046a21dc9698c0482431b2436e885b0f66216440588510eb62444570823526a2588c9b783d12722174c090844282b32cfc6318a6b17a9049e008802101be35d4093814da8b21b2436e885b0f661ba44e98b0f1aaa08d49698bae824f026436480210dba216c3d988510f0e004406f8d7528b2049c0a6815916b62fcc6ef91ef0662024c17341598dce4fb436486dd10b61ecc42b877710a21d6c0c2811b2cf20d541308277245a055c0d28158830b06140388b3e830b08d49698b2103d5053636486dd10b2202c6418ae118aa08d4b948c94824f1b9c009809927da1b2401086dd10b61ecc42b877710a21d6c06f8011027e280cb3c826104ee48b40d2814d02ae0564b288ddf0126049a0acc23526de4b4c5904157958e2d4434b84db16d105361b895f8824f04fc501975d0a7e4e4c059841725d63a3a06fc0110042050c6bb80990d921b7442b885b0eee1ecc06f81852e3a08ac41683a704c209f413b8c2f0d2e515c52484db1a95037e36486dd10ae1c4ca2c81430dd2274c6aa8d291ace029628891c081331b2436e885b0f6600440108013014a02645b18c8b1cca08d49698bfa8133037c6ba809881bf35d436486dd10a20166a11805901be099c1048bd481bf082463140a58d921b7442d87b310a21e6c0088021002604dc0a180a51ab6322c1d3819f2bca4fda052c0210022050c6bb80998d921b74428942328ae1ba44e98267175d016609f814306aa35d4130942480230084364801302ae004413d8289271e0a1408d812d02761f341f886dd10a2216c3cd87e50f66286c0a6401182ae029416a8021002605ec0088d6100b2026436486dd10b61ecc427879110a21f943cd80df1c2235541a483a7033e46fc4e38365079649940d48ef503ae1dfc9da812681bf1b2436e885b0f66216440588510fca1d6c11a937107a24e441d783ad074e356c69b89430ba623cc07690fd09be1c8c05c87571002037c2dc86e71249037e11a85d325ee4ed44db9341023a06d204ccd610d921b74427879110a21e6c58786e906920e9c0cf91bf138e111c1b2926502163bd43d4815880b31b2436e885b0f66213c3c888510f3604fc20c810100b2026443589d71aaa13fc1a483a7033e286c2138365034a09cc0a586811061026636486dd10b2202c11a8cd30ba614546b340599ac21b2436e885b0f66213c3c888d716c62c3c56384ff074e271c1f883c9053a4fea008c02102ae0294009829b00220e8436486dd10a6214402c8e651c221f9435e8849284659441308355069e046c21c93b51c6901661d086c90dba216c3d988510eb608d49b883d127220e941d68393034a079c9b7811b00760d54130805906722f541048bfa80b312cc16a80df01321cac3c787230dba216440588570eee0cf42e988f321fa017402c82a880232d8c59f8b5b158e2dbc9f686c90dba213c3c888510fee1f94408939707e210141fb801102360d5413082732b36478c5b485d50da220a45a889d516925a743b64011967e2354364817b1af651449da855716a21ab435885350bf609841318355002204b41438ce116d10a6e0098b6f27da04fc50182730d050826a2b829b2845055e0098021014a1b2436e88510fca055c10483370742516436486a904f61b7442887e516de0d541a7811b025a064c3e683f10ab20c3219bc781167d082601080a50d921b74428801302ae08241d087e528b21b9c19b8de71b82375ca11826106aa0d3c08d8439276a373219bc021014a1b2436e88510026055c10483a128b21a9c35e936d10220cdc69b978b1ab50cde0108013014a055c36486dd10a208241d0945910b2202c3f2875b066e0d541308d9f1cca386411a85d32722278c25d83a52a2a4dba21cc18b05690cde1d08013066e0d3c1308d9f18790cde08d8193066d0ad62a286d305690cde038830d9c2208d4751420990222cc45b18b3f07fe17fca1d830c82af082414483a1027e1b2436e885110a61af40ab939b1ca60d54130942284131b2436e885110220a245b188d704110c3640887e50bf21ab42ac4209827e2dbc1aa827330061a040f1c3f12d89029601086c900261b74428879b026e029405581f9034a067c9c7804f277a089c42c880b10a220440f18209061a356c6aa85d32a764e5a186d38f277a089c05581f928522dbc0de835504c209cc51f80310a0a227c2e98e65276e39aa0f1d3bd044e02ac0fc885910160cdc0f1937d1a8201bc6aa41e3a71e02ac42887f7102210e4281853103c60c3221cce4b00de38b219bcdfd1c2226dc19b4209a4b638641048d36866f34dc0e08e06814b103c0108337002602944bc8de70d921b744288811105a098413982790bf64edca1285d51bda)) (q (ReplayFast.packedGroup 6 0x34245b98e6124a235aa4acc49f0ce5253e2f88674929720449db4901920237d24a1c44b07c6253c322493baf4e47dc23f44a59c36514472a43a3894a16ea001cb6d155a388472d83a3000524d66fb8e7d1d0210a4713493187fe389a495c8f90fe5244e2938b8e922314449d2490f96e6389c7308d6b1566494c73a49019c4a39fc2148e7a91fb14bc48d458587d2161246bc02d15510f761ee8468846329841188b0291ab1afc6c848cfa8fa2002466c53d026a095c2ac94dd04fd22fea0f84be840f081c9ef8b128f4f1e9ca2b4159935206a40ac48bd9622515a32dc6550a4a14347d09111233e46bc32d8b22914f57ec35743dd87ba10ca452c13102821e5435d48a39fae33947a3489fa3ee00b453f428398820a1c60641d98506301a01ecf011e5a3d047758f1f1e263c2c7ff81d90079223ea76829f29d113d60a384f490f7132417c866b2a8d20c67d58fb690475584b4e89f2903f3fcc98b8468900317ac3f9406580ca3ee23f9d501113e00c23f8c87b1e9a3f1a3b5c5eb2e59143e26693a902b91436287850d0a2a2f2a287cbf50a1e2f12138c76b04e106067af81811eed0ec61d8814284bf04c40a097b1075e0354167825e8fa336ec6be85111b551f0e02d8a3b14be29d4536839b088d1ea64958efa8f4f360c9fe8adc856f28d415b8b9c8f1f459cbb3884c892745f495d84931e8d1e0623481008ebb194c2c3472ba432500c4bb472984b24fd4b504469a2fa3d1c23491aa8b1f3c0477b8f3d1dd63ccc7a2872b1de63c2c2c7810b0e511d0e06394108e7f104ca0f88ec8e573ccc77584bb1e811c868db8df71c4e2fa473a470f9e3218e2382c6c123b51b8690c862712ed05de0bb890e8d5b28d45158a0d14620e74b63465186420b2a31cc66f0ce2023c25f46338d0a5a821b9c37329de3c4c15090d086e743941b990c28b9f014c4d445b980a610ca2dad2bb02010eb67eb911521763d1c7d290f7227e09440f083ad25bd161e22e81008ab3014412b86bb0fb6179c13f453592ca252c49d8901117a3d8c4ac44ef815a135a26fca85154e2a544b78a7888bb45f47a392bb08d211748d543dd87ba3fca25ac02d00360522249c469263646aa231c8510fca214c2ad844288af046c64644439b0a21220d0d0ff2012454c7c99149229e06848a1443b8cf21a521b2d3ed10510cf61b2918108ca0cf2207c6c127810fb622b951287b303542e443af87d2487cbd8407f80fe50e21d6c03500663d4a1abc05300aa0d5a1b2cf3f1e42196c7a5433da332462432d910a866f526cbca835680fb03ec03e430da36a44fc34891aa860b60b487842e791da0d4215bc15517c50aa671f8aab02aa33f214dce0102aa3352141cbcd091e2fb213acaa302aa33d2126c2af18cd015e5b38d5f19fa015c72b422b80aa4b92104ce6d1c6e10ec6d441e9ac1e1a620f3cdff1a72538c70441b58bbe19e441141a9869e0d44028920c830b114436b8585069e0d442a48fd282b318d41bd414d8dd20e74bf34139a1b20d3a093c81f2f210486292914e81db4de407b8679092502f69cd94fb29ba1094aa89555009a000413a80ad018603d4258923a80b30d742e883152e89004eb57907b093a06fc0184011802204840378af9002633c411a80bd00b20acc66886e310a2216c3f287b30f02589460c4059802203b4090801300de2be41d08cf90dc612b442886e90d3e016465440ed80220484678801300de2be411a80bd19f2049c66884b305aa08d41d08931126a1b8ca55885110b2216c1d2875b10161ecc2e985cf07a20c1407690fd0e4605640d28393305a32a2093ccf12e4204fc66f84190d8e32d436e88591016174c28a8d04817b0044090806f15f233c411a8cc30dc6216440597291a0901be008812100de049c0a19815195101be2078011024233c4009806f19be496c668814d1986341467c80bd1832049cb638267173102f637182b710a2215c3568713017901be008812119e21b1c36e8853029a330c00986bd030a01bc0a18ca90dd2049c424406f815604e403741858022048467886c70dba21440a68cc3002633e40c28c190286223c65441858156013c037c06f19a1053600881211a0a33c42889638824300440098121029a06140938de4830b1b949c78137050a2b9c2564159846a4d443a181e8829b379409080110026049c0a686e310a220440ac8cef074250e43288af282b31b8c4288811030a05640d483a1049a2bd43f894390a620984578843906a906a609b82b70a061a8c2c38ce707324df46524185999e0e84a1c865115d90566371885102b206141d08af51af22bba0c2c0ab056e01bc351858719b505666678cc907421b1c2c38aec824f049c566414d80260484b90804f029904e621281392cee14ccaa893932c1104866f286e310a21f940ac81210022004c0c28acd0f020e84576418582420044207812682b337940908011002605641448acc82b300440098139271e049a090c6e5095a0484008818502b22b320c2c3a115d62bd42cc8aec82b304840088013027e053429e89fd07e22b9c1d093ed14062bd413995b904de1b0c57b8c490f6a058c981414d80220e845018aef15ea09847fd41219bca0044090812782862aea090c01300220e6409b817b0242055c9f68b6f105a0984139814d27e61d3c016889f00221b8c42888110fca) (q (ReplayFast.packedGroup 6 0x267c5de8a470d7e20345e48be90f560d8222cc10108b24aea640c1010a4a116405a4c7f8a9237ea635ca4d23f621dc1704c658d82560a631ccd51c0234ec2808e1498b732ac67e8c1d19da513c6834c558bfa4fc42eb8e7e8ceb0e3c37e867495332acc53d8aad151e2a645518ab10a6e16b46404c4b95ae2dc45af86e528d9310656b8b4d16be555c5aa4ae198e231f4aab8c8693d730745708c86910727ac1228c4115ae220a623c6e92b050f1e04983c698832bf45a68b130a022d7a61ecde31a5a331c2808dd0985f08bc6174885949629ec5128885154530de58e8882985f2bf45a697fb16252b567418df71a12391464c8b731cc21fd46b54a479b0e2fca214d33d0f9903deb068d99120210a42ec8399101a21244308a47106e1f9c40d8fdd15aa03dc6e24c2d9c3a357cad98c2587325f9a214cd651a5a10a469d4c1fa87a1e5260cc90118320e845b68b3308522d0a60cca471b1219e47ee4c0d8dca3a9c74f8e9d0d223a0a27dcdeb1cae38fc73d84fb1cd1291e1498a46980b3014605c6e90dca35a2602ca4d1b321bb442588770f42205411c8a491cd239cca578e148e3b325c7bd871d190d111656b844497f73a0cc138e7c97e7395c5b38d5f306233f25f4caa3144a2d2cac14bd5855e1c62505ca691566292c52e972715611ea606380c911ba22bc48e8a0714161a3c84041eb977a1bb43b08bc903d62b5c3d44bc996262abc57e4bc78d6a1bbc3364bc59ab20e9c67a4bbd87420e645894417882e48c25b1cb630fe34fa43f891fa976f14441454b9ba89220ec7bd4b99a75e3dac3814b879ad62acc6848e450a0239d25bac2cb247e034406a86891eb52d8e5b1887696d30b2c91f91e501a22d9606a8f5a96c72b5c5a54b518dea19ba5a7c6ed0f1a1e849c58c33237e307243bc6ed23f61ecc43b8c33074e307256ecadd1cd125961708964969729a41d38a5c8fe31fc45254b498b863c8a251c4a30d0e19b25a3d66700965e4a278c4f10a4d2d161fd86730cde006c4d549d393a612b2593c6ed10ce1a8c36287610fd62c9a3b2c5290ec9105e20b88ec967f42cc854907d211a57f4785451787c6145a59dc04b0291225e0a3889711d928ae6a58a2b09591d7e35e886728ae1d7c3f586a30d8a2c9a59cc4850b69256625f89590061160631c808d097e16040184993826a051c01883e3132526ce4d988ec965b200c4304651897e00c4a59865095df08e4577469f848a1a7c7154ac1a8a62b02350c69f13ba265c256469f965a1a8434f86c5164a27a2596c6dd284a21444088b2c966f5234abb96ae80274b74009435386a65192598c6a113d10d4e4088353165b27749db8b2496535484af181c9254d2c9e2ab8b3d1c0a34d4b978e0e86a71af4408880d0d4e1ba437288c70bf634dc130835300e12c8e34f86e9151a3572590d17114c52c3e0088b0f2eb62c7e58b890509592c5e37386e916064b346a44b0f94423b2c4494ad9833e2b648df4b038dd21b9c4c68c27160e13a46a24af98dce1ba434f89971a5e5a6c6904af7874e33ba579d45728b21b146534ad39aa2588c5854a9b8dce1aa42ab8d2e8e1b0d242eb870c95272774611859918412a36695969b1a71254e58a8ad312a655bc3a341b99b1e06e2541ca9b151a262454947e995061fa454649e7a7da051c4f388ec95df08bc56d40978df2025a570cc33149614046384add955633f46af85011c7d2b6615681a52d992b5e117823916bd25065b88831128239ca56ad4510ab60ffc6ed4ad18a7a08dc47689ce959f571c55d957a958312fc4914a29873e28a255dc0d1059a3dfa557c3991437203437687ab0f42286a554c3ff2a5e5e2a4a5c6dd28ae21444a9894b1629000e0018c92888b21dc19a844490770e7c41d4aa7873234ea54ec3991ad12a565558e1d1c7e2d9c1d088ea950b38946338d3b1f9e33523f8c22f15c91c9e04990f882ff17ac33791710c81032e3f880cb02fe1c9a53cd3e91cf929b619a92be94d72aac70e8e571abe590c5b349f3a0be27cc656415582aa2aca418c3a116e100de7888f79006e3baa3d4c23515451c8641887a91de10fe639083f922f129361cf8a4c9327051c4c94a67a96600c2530cd5f055e323a524ca491a59297e1f4921f1305296e7ae88090b45296613680b114af02fc9404a559476294e71380671c8929461cc8a68949f0e7c8ee4a4d873230ca524ccc718b23f3c6fa4a47b04e39fa126ce25049a34ea1f7c6b70d6a0fba520d28104da529c0fb4a3b873235aa51bd72b2a2d28ce2f889599e0e25622f6c5ed1a290cbe76c832f1da928c666a964d195528ae62d8c231aee11ac6104a2987422b92508ce151c4e14446e2475983561d621fdd58105ed0fe61fd83f91c3925467128df512a2390a328c6730ca219b21fcc3f907fa37aa1fdc3fb07fa37123e8d1b70fa128164a98ad30b321d1a0aacd0902aa39124f9c599160127ae4f58b328c9b19348b349eb9a5a331c93a8dda93d31afcab149e7882622524f2c02d094e5b6a4f1c17125fe0e4a4ebd439276e39fa4eacab1144a2a3c54c8a69155629ec0a88a4a938f56ccbf349b78bfe4edc1ff8dee9367129c49748bd931a22f202bc0571c39267e37386e91a9d265e37386e91a8d263637386e91a9925e674189711cf925d64cf8c6492df2d0c7058d3b1b8a5efc70049659c4e) (ReplayFast.packedGroup 6 0x9f433687cf10520f942d186ef0de64f24b5082ad28020bfc218897b1a4208d49708feb21664274854820d000d34865fa8b83172a5c945d44aa9ac462ea437497dc932f179416e865521ae19b49cd939e929b2fb45fb8bff15962f8c35f8235129920fe5898afd107e2dc23facbed180e2b2c5f18b9d17661fd45e64759980e2f645ce8bb3055e1b0446a42dd920a0b7458f899f1a821c5c3ac81010832366402b8c8d1362099c66747598eb230247408c99163a56b473e4759920a14543ac86bf18d64e9411a98208eb329844818c8e8e2f267c48287590d7e1bb463587170f4208d45548acb16265bc457e487794421b74a2b88510dce1a9c3748997102234bcbc58d2085bb58bc482835504c20b741598d6f10ee259673089652c3e39d243bcc8d0672333c43b8ceb96862c4c57e86c1127d21de4cf890516d61b043fe884b10ee0784bf74ccf983a324c6198ae515f631f2646cbf717b22b2c5d9846f0d825c7a63dcc85191a47ba34bcceb18f61a5c72c466997c22fac8de8bf485bb09841a089051ade267c334891d15aa333c6b38d7113ee0b7436086ed18d61e84551848f149135c613e82770d02356c6b8841f2d8935c629287d1138d359e6038c0317162ecc2378f0e938f0ce489d46699ade24142f28d670cda122c16e89c716e50b764cf8905138e2d543348b5f169a0b742888ebc938f267c5b586c12b66271c4308c6b03ae493411a85971c9d35be51089050dba216c3d98b0328ad359e2f2866d0fb2356c99695fb297a3ea44d64d5b8c0e5b1263bc28701263df25b5ce0b19aa38845ec8d3b15f706ac6d04ae38d824772556cafb16d62b8c34b8ac89547541c739470faf2e1c3a53dcd5b190d297653d8ab3146a2ab452e8aa3182719e42ef8126926724cc7124b5398260a1c63b41e78fca2d4c3fb87e52a82079c7094b539c5e3824a3b8b5282a3321c71c8d591c9e39cc5af81511bc50a065f68be3173a2b2c1408bb29ab72fdc7378d5906663c3a6aac4bf135535064cf8e391c9e14dc67a8e6f1ab239a43668349202930a66768e5b024e376a1c3c3872e512b6e614970b15b534a637386e9174d348e6f08dd9237a373a68fd5511271346619c92e0987330e45eb4d159c2a0ffc6f14d0dafce36247124d0b87764aaa5e4c3a1168517b61f494b30bd929b64cf8bc88daf1b5c57f8451056125be73e8c8f12de357c5368cfc9a0b21bc6854cc999921dea67fc6850b011c665b38e7d191e25bc7348d5f19fa08d419a871887cf33d496d8ce286eb17ac34283752a560f9c2a74389995a0e22664ccf51c7235643678cc894f3323c5308a78987b30f453d48438d9e14bc2ec884299f314fc9cd945329c223b2678cd691562390c68385011ce533a659094da96bb2d745504af795ee3542672d3ed06aa5e34098815307620b2437b863899bf4fb41c8879f25560aec398904c84eb09d471c4cd19c4238942ef8cd099a71b0474a829b85362a22668ce211686389c71283a10cf23652666c84912f2204c4eb8d5f1cee323c6668e7a999f396c6a78c7d1cbe333619a8f0e99935fec2978349252527de69d8cd518ce389c1268a6c928f35ac64c82e128323a0a3cec9470f3a27da359c7170d6533164cf89c698c7318c54441658daa0592660d4b309a91ff65de899f10921ff443340579cae38fc02b85ad1cd132d69ce8d3a9363267c42586ed102a1e8465a49a19362019c4d04cbd8a2e183a56ccb6d1c82396ca718e6e94e33664482884b102a32f437687a115b229c49db8e8094e34edc5b68d03192639bc1d3833514e12b6667e8ad912f932f66b293b71abd1ff63f387fd197a3304661cb43276a2d32660ccbf201a4ed47184cbf9c02382ca718e14997b34ec9da8d4299772dcc6b582e11a125ef47304cb5955232d49db8b6680af298402b4cb595524edc6af8cfd029e395a533d7552c36299a654cd99120a267c53580032cc62122653c6e91d46603c5344c2f98161b04430881b00ce39046a197a11c850d8633c883a83d7267c1b081eb065655c25a5cb711ad2397c712964315611fc64828c6b0fe221845a58791185d32764828be918d62d8c5ae45098116022405d80c511ba090c2844c95a85216f40e34c8d9aae0e9c6794c3794522dcc6fb8c371931322e5a195a716a932261ff8cc6915f1a9c4574c839aa208d45854c419aca350c6968d5f2a5a34ea570ce411c425d946f84aa99aca2db472d982f1a0524c64988df68713267c6af8b6719fa395c530838910c129866af83a719f9281e6cc8c0b10c2212c40d881513ee31549db8fdc93ef39ec73e8e7712de58ca4e1c9051bd639ec6af8b671cae25bc0d5848f22c125f673d8d5f19fa50dc647496f94c239ea4a3ccfd1cf6357c7e78c8e926738842ef896e87f310b4080852507f11d666f58d5f16ce33f47348e57191e024c3ac466d8ce619b43449400925f24cca59892e910b091444244fb93aa24141228d4b15ae13ec35f886118822b8440d8e89012637dc6f88d2d2f4237d248eca0711ba251c48e897d1ec6270a46acbbd1f5e2182457c6e70dd21aa44cb8d21155234ba117c8dd115e251c4fb89c3045e23524d5c639135619ca441c24511062212612d56b15fd25b66fb8a3b1c4e25b47304bc99cae357c70e85311849291e5de8bc90d7e291a5e4cbbd17d2203456b95dc86c3)))) (q (q (ReplayFast.packedGroup 6 0x2b2c2eb887e83630d2472d8b5517da0a1c1d382352f71052e7278bf716be06ac3ac410b977a35945d98cab162635642eb8287046a042c09f835504c227a2085c381048a0d3c86c90788173395c5ff8d5f16ce39dc57d8cfc80d319f40348ae714421b7442880b90dce2c6205ccaf1305a3282034ca210e1a26c45108aa915921b9c51086dd109e1fbc42b88210eee214435e8a71117622e45828b0d0a6e16b43238989270649042eb8287108a15cc113823b045a042c0d8843f087a284c53b834b02961d543ab813f03361c2c05c806904d20c1c1524ac9960e5dec11a8d191a992aa651086dd10a2213c3cd879115522b240cf96f103562d62564d6f11c912aa66a28b0914e31b9c1d089248e1b1c3445bc9b1174e2e9445b8ab893631ba41cc89248e1b1af45f28ba917ba2fc493b86e70a6e1c3233ec00705120d8e5108cad0cfa26c44d983630692320c9c849b3936633ba1b1ccad14e21b74427879106c60a1c9ec8b6094e3398c05b8d509363288457b89b113672bd467388b719b526c636e884f0f2226c44d983a71a7d26ce42c880b0b5a0e9c56949b19ca25bc46a346cf8702455233ecbe7158a2eac5ef867d17dd0a2614489ee8d971b3c67186cb1a051b3e36686cf1c8122f660e8c930d9a29c23a6cbf7179a2ecc56585112d59182e305869fb06a183a231c52f1ba1110e4d98be284031af46a586dd10a2215c42987e5104e2084389945708c6110c5888adf1b0651449da820085bb30245c58c2f17b108062ef80ec80e31ba437280711a6d001e003869f120a0b744d8834e800f1a7c3a682dd000e046c45e8aa90402265a2d1c9f7107e1b042d142018bca08024d9cbb313662f62554c11b2e0a22f409c8c8d068224145548d7316e503a614b872901d122f65108905068222f24d9c6e900cd22f635494570dd23adc6b38b228d531b74a2b88510dd21aa43f2855717451a7e3a682dd0d3e001a3fec245145e0adc7f2469f827e0d043fe864f0d3e2e1c4f58cdd15911a7e09f834f04c21a7a3fec341027e1ff4008889798162e1c4f58c9d066a3ad23fed453136609dc86b974d083e19523a6c74d000e046c6b787fd0d8226fa441c4a912ed1d3616e874d0fe3193c8aa474d800e1d344dd94dd04ee225a3a6c00705ba1d3420f813f026a241408d97050fe21794b48974d0cda1abca5986c3117a220c4f548bd8682241420e8d71117926fe5b58b428e0b2f645e6846f17161c1456547f186820044605890515aa1fd419c8eb50fe10b7600382dd137d0a061408a3495b743dc86f9575053a4cbc89f428185022fda4dfc34d2da20e040c98195027e30dc6cc811b0682193c4df8ac915b61ff24dfc64f0682004458f84a12faa26fc12c86b90a3e1bdc3c74c3782365c1461b45c198661ba42e04d219cd208d45b34c379b3224141a0864f18b231046be8c370dd20ce42e08a7904ce434a62cca211dc2515a587c3ff1ba129c660e8c9318665ecc40e9432936f30746498c871826316216ec007069a0e0409f8905023626dc00882dd13ee302c36088670fd6168c66149b78702064c482811b2e9a435c32a872908365c144db8c8d1ae630da4dbd74d21ae195439483f10682288417f89051a411fd610387f493633664130864f136e2c3c4d88ecf14e126de3278d9921b20984ac58d7b18821ba442588151afa35cc71389b71cf935f65ec8bcd18062ffca968be29af72884767894a9af33ad42d14d758caa0d04237913e9ae70d0419c8aa919d535c6a2b8d6786723ada690c6dd28ae214437486a90fca15545d14c7b97ae4bdc5f047f58fea2e2a63bcd671811306e603982717fd17064828c1d18662b942e08c8695872ffc5f18bb3179a2f6429786e92b5d224e9a685a70b4a170cb6f483f95ca0cc441f475999ea39bc6d08d5885bb004458d87591715001e16e80071586193c1a0889315924e6c56dcd99178a29e46358a71163a099c19c8c3315ca5c7c64348938c9e0d045108adb11262f163748ec906722c8e1988c3095b72884327834111261ba47648bb1066a2dda561c90515862b249cd8d9918821ba4406884914f21e4c40987e715c25bc48718c1c95932fdc5ff8acb176611bcb864ac38c9e288436e885115861af41a089052736203459183391d912b0e51086dd10ae1c4c42886bd014a4e6c9b68abd97422eac5d18bad2a5a2e92003d62f05ba001c0088371132f27dc64686c1157a168e0088c0b18d62c7411a8bc52c6114365fb8acb08de2f04286828a800f0b742f2800704031284a44866d306d001eb1782dd120a08044cb8371000e32342d18abdb04233aa2d1c3410b464364554caa91c4e0b846b58e750d82311a554c339155208d414583d1142214443d586c126da34b22d1c3410b452aa66438cf51cde31dc6f14007ac5e265c1008341120a05ec51080070dba215c3bb8713014a168c1308aad15520ce43038ec928ad2aa651086dd10ae1c4c052877706822414556833918a6515c74682ab253e3aea2d1d0d70e520bfa052cabd15922b0c0528ab4800f288416e962f132e5a442f2800706aa098413b827d10521bbcb5082ad0dba216c3d989050b4608d468c92d30796306c1d38c308b471b7442d87b310a21e1c63d882f15b50bfeba6847b06e5001e51086bd08c25a442f2890502f61b7442c885310162aa42d5835504ee) (q (ReplayFast.packedGroup 6 0x40420c815114920ce448845b39816081c35f884b0eee20542e0833304ce51cc85f93a48ad70a0421d813f0682302c10382b315aa0ce44fc84638a4a1f4460a443b98161fd4159894c85030d04605820707022e1c4f5828106663ad45b143db86822e2c6038bb3159611bc5f682af0356410a1c6c6d10d0a0e342f58b2119d20d04324865708da11d49d68a4316ea09541aa813f07b5103e1038bff17ee2ecc5f18acb0d7e1ba4430924d29c6248c5f64401873a00421f9c44717bd0e7600386850da217ac590864919d20e341a0865708da11d49d68a4316ea09541aa813f073a0f6e1c08c5e873b04fc1c0841c871b25dc0ef96812431026e5e68bed17fe301c04d8bd886cf17642ef8bf8823f521c08f943286b73884713867912650cb65d88ba9175e2eb46d88ba0846314c44cd410b9a8635a46af8d3b11fa34b202bcd2d166637c457d8dda800f015c00886cb18162ef40858007035a0cb46cc811d101a20dc1188d031a0e342419c843a846300446058bbd046608c2196c011177a06b4605827b13de093c1828cd519ea2bf46848cc70d8208d49e043058022302c5de823114361b045a18e271c2a284419c92f4854b38946fa8e731d062a8c207424fa87a4e3c09d812d0f9a60d424642319a761b0411841ad8d96302c6038c03173a2ecc5f18bd90bbe0d2429786c123d1042e02b810b035a001a11ece7b1cfa39a473b8cfd182637aa0dacbff181228d435f874c835b0a2436581b5023a08f46818cab15fa341c6848679035908f608e86bf177a302c11882338d7e203442487930f56204c11e89d68463302c6b28d691ad62cb4a19411d823a357a0dacbbd05122fdc47d8c1b173a2ecc5f183f10a0213fc09f8a34835b0ce4182414d850e0d7cb188b6c823b39ec73e8e7719fa29840da410b80ae0042034c5d912b606b2030ccd51a060f54663405782161ba403086cb000e015c0348231023a33f466a8ce31a062bf429785d7073a0534a1d89e8823b1ba46cc8349023a5f541c28bbd055a06941c687a10dd908a65ff8da11ced04761a486e91b3235f4127811d04520e745a68b6d2a5a2cca114c84b109220543f38ae10bae4054bc58462823b1ba473489f116ce39dc71f89f51cfa37ac1ce852f0a22509c9e0946f00ce47a49d283f3080208a411985b3023a1784196929a849f0d243748d991c4238545a18e01142238742eb8287073a4db48dd91e90f2615ac1b3410b800e015c03480610462193c6cc8d65176632ac6a18d5f1a7631042eb82870a5e1284bea838511262ef412c93c51ff23acc1ad90ec80c3001c03480570462042c0308a210dba21443f2879b07b6093cbea838515ce0ab40d2838d0d6215542ab83f10236522c9358354849f1ba4510843d0549018608583491442001c03480570462366436e88510f36093c03097d5055a0e140d2838d136232b21c2c4a12da6169435c86f50a3d018636e884f0f222144b8583852b4a2cac0308b2e870b2b14b788b6080c3175c030424fae162afc05b8b3c82172884003806900ae08c41278157193e042c651424f800e01a402b8231049e288436e88510fca20441c2861b02171b7442c880b2faa042c04682c129fa0fc4a45966d0152202230dc64f13e631621c2cd531a7a35449da943b276d093e51086dd10ae20843278d33174634d414385d70c3619dc2f9829721ed08c6a1e827b0bca03a433e974d21ae0fc432a842329a611dc1fd83550582046cb688711105204b4361823119a6093c1c2855b0fd618745658b5f16da2bf45b99261166518761ce86e910cd0e167108cd51422497c5ec424f9aca2ecc6558d591ad6498469642318dba214442788590fca1e44405855b0462093c55f8aed166a2cf46158a16849f1b7442c880b10a21f942ad970b0463347469c8d3104625ca202bc069000e1c2c12780571b320d8c7aa86cb133e18745aa8acb16be2d345b68afd0b5a175c1a497b3105640543c987f9070a5fd230ec99f073a1c343c9881d0c3a338c676875719e918761ce86cb133e0d243aa861d0eb240547204759933e1b2c1ce83490eaa1d5e8f594e28c3b0d245fb8e6f1c720a1c2eb861d06ce15b49244755a02a396a386c6cb0fee2b642eb97b319c633b4a718cf486c7267c6cc8b131a9e350c6af8d591a7616b40ed8cc52cd6075c5e7424f800e1c2c12789b106c51c2e33e86468d671af45d18ba9174e2e9455c86e703b6111a135cd331aa2351c69f8b0b0a5e2ed447989cd03ae2622127c007049e19f40348a2106c61b7442886b30e16566c130826b0dce35145648ba684d71f94492826b124d1c2e6a48a7116191ace69786e720be249233ec27b306e5d32127c069000e093c323d43d04f61794ba690d7168a1954160871129a60e0409683548ae72f345998537874e58c221fc3d51a5910f637483db2d365c2457543db8dd25c24576434b97ae2f84a968c00854b2bd41ce82a4860f1ba45fc83db15890a96bf88cf6849f27cc43b422d8e2219520a5c14b1ab101a600380690a7e514c4f281b106e20e020d8c34f04e60b9a085ccad1aba2eac6418d1880d3001c144806901721afc4cf810b029606c46718ced15fa14dc2d681ab049d06c60a58bbd0d96267c1a481b1045a0a945a68b6d0a6e1accb7842a58d962ef40a581b104d306ac11dc2350f3108b635f8c0317c6) (ReplayFast.packedGroup 6 0x202c8df8ba915722e7c11a954e817311542f5942b2ac1015e0d98bbd0c3a06cc2b9805702962ef405c8c0b05be053c08e86bf053e212c2b889710cf2098450d8d02829f300c6038bff0cf21afc2b8884a8297093c4f740b9800e15cc02b81b3177a5d6c33e814b133e02e435f86ed05be1e840f5833904d65c7c675405783662ef42b98007029e0ce402b827b0c8e302c18d830519aa331c67a86c112210c6e035865512e5015e19c8bbd00ae32ac6638cfd0dd21afc9d2851119e9015e19c980d177a052c4cf80b900ae1444bfe414f83662ef42b9800718062e745d98acb074e0d240a7827b0c8e301c5fb85df0cf2197c11a82ad05f60bdc079832b10be0d144f0831b1d49053e5658bb30dd22ef45ff86bf10c24ae4c06814e836706cc00391c9066e5164bf88d00866f60344c6426b8cfa193c36997210a7a4c9c1c096a7066e507c795827306860b9a0d9c26b002215cc00386d3067206ccbad867d0c9e1acc21e84ad195a5dec82f8ae707320e8429891cb161a2144acd87e50fd910f637386e91d92328486e843c8d675c8429e932707020914b538337212e3cac6c397bb12c106ce00880070366191c4f984ad301a2be2323c573000e603432341b384d600442b980070da614f4c0696a70c8e193c3598ae7302a06cc65046b386721af436491cb2c76214c21e94592fba2c041cc8511161110f637386e91d660a1c6a4426b8bc21af4003980d04d61ba421e45e187320e8455c45738ae600442f08c991a1235ac6048b1d1d060cc45ea45e1800e15cc008821706820ce42d1883f2e420e046bc4573920a15cc2f0861d85c23a046848d6b18122c74c1545e18ae6085c00385e12eb6333c19986b30c3a33aa359c573042e001c2f0975b199e0ccc4cf972106e2291a2f0c573042e0ce400385e119d6603430ec14b137e267c11a86c118d517862b98007301a0dc438b814a842f0d045fb8b9d17662b2c23783a7046a278474d82171d7115ce003980d163d14e613586e90d7a10f6424885328b249dc5cb43718a7a0d8e2f2956084d72e9c0d9c6e715e5001e1358bbd000d03e65878e008043254473d400784d60d8c0d980070042366407c8c0b08560b7c37687b306e20b8458e83ca86e3302c6cc833919d65c7c1f340f99b321b442f586850cde147c156825907f22b0ca6d864908da03e437488d51a121ba419c88d5274a33d42888cc681f334ec6af82df01f234b2010c26b06c60084003970304f61a44b9b86b107e20dc47228e2705c22c749f0923286e30dc460589ef087a0ce467584eb87ce09ec11a938f29a6046c0c98a311d422aba21ecbe32c6e2f621f3cbf719ea3854360853686e3302c5898d591a7635ac68d82350d82543a1b1c26b177a09ac01080070c36302c0d983630d7e0dc45b98e7505c2560a140c28114690dc6003802104d606cc30d828918160b7c1b186bf053e13acc13436385120dc456e42df97662c4c6ac8d6b1abe08d4bfc41b384d62ef40d942699eaa397c705891b1bb506ce003802104d606cc1348f55133e259416f8d9910c215cc926833919d610f429b81ab07cd0b7e36885e304f627bc9c7812d197909a65898d431ab234ec1b18d4f0b5a09ec29c87e505bd06ce1358bbd036507ae5ce814f159506ce13580070042186c0d9828904d21afc4cf86ed0f4232ec14f8971304e09841f894c509fe046c09f81ea887b2fb429b8cec853f2dc460385371a0d09a67348b6719fa09a472b41b384d6001c010861b051235a46af81b312e1053e0a78bec84d7004400386d1004209ac34285eb0cde09642ca94db0c9211d438593450c3a147c15689f3053e2f6c2f08a8d249610f22f0cd5d249633ea14fc5e121ea5b1ca2b86e91d5e3b747428ee7053e3b422f0c5e1194a336c37484468bc31af436486dd10a6518c6a88d251092144476e426b8022001c36880210bd61a14337870b04b2536c9a285950c9211b4be791f70e1a11d4156861d0bc21c441358ae724961aca388cbfd116e2fd22f0c25906e649ac26b426b84d61784492470d85de135a135c9b30d92492c135470bae061a4400886b18d0a16cc39495308d23192cb81461d8042001c008861b8da217aca3e86852f9e19bc2f9825929b61654324846d08964eb4476841923ed170670e8b671c7e23ac555442b9b32302c6038b9d17662f8c5ec8bff0bb20d24215457397ee2f8c565857317d913a63638b9082a35a844bb864b04b25d0a010c151000e00842748996855f0abc87d45738b5a365a274c151000e008448286d10bd61a145908ce90c9216cc325844b08da3664238851f158613a46b58b7305c2311c73a44e99b320d042e0833309d21ba475d8d3b303a34b2274cd990b820ccc482884b14f24e9440a8a1128e60ffc6968573198d11c62f586d114862dd416296e90056153a010c341120a1b4400885eb0d0a2c84674864909d216cc23884ad0dd217840108c308bc33b0c76e86911dc516ce370865689d3241425684e90dd22ec2274c905095a4e1437487b316ee2ea42748ab88a03241425693850f662c0a200cc991ad62dcc7418e61055e06ac1989042873b176413389e882a30e74200815106e214022b5c5e3124514061a08381112d10ee56b908685032fdc5ce8bb30a022f8a0a8c39d0802302c1038281027e10ec2b587190d7e218495c8cbb0b66))) (q (ReplayFast.packedGroup 6 0xb847408c9923de498cbfa43c18bca29344cf83a90d8231ac4308b9b044e493495c867712ee19bc24582ad169e31b404885312cba165a1d4cd3b19aa319c50883a712050cee5ce8bb317b22e2c14bc3a704df1b049f440b7843a001a04cc007024204dc008809928520d5405b86d10bd61a1413594db0c9219bc12a826f042e195c9a28b7508da14ca137c5eb2a4606ae41186b0816f001c0908011013206ac327820b04de263405b84ad073227fc6b685031a9909be0038121013206ac3278137285205ec0ea829705aa02ac9de886d044e00ac00b802d0ed20d54907826104de0cec371833910ae1c4c34c8515182d0cee7a387a51f4909be13786e30672214442d88110f660f441e7839929e22bda14bc0070242004404c81ab026e0d54bcb826d014e1c3c33b9683078109be5f7959b17e102de5fa8e6d19e602dc6ab420b826e50a498e804f02020d54bcb856f04da1cd4053926b097e19cc26384c90a1d06ae0038121026e0264a148011049e17941aa82610cda208c2458a210dba214400886bd075206640d5898d13fe515a0d5ca210dba21443fb878706724b5c9f386770cde0ab44178b530dce46f45a09456833312f440686e70dd235120adcb7f237a2e0204cc0110132055e36885eb01d31a14135852b0c9102660908007013203a457c864f002212b454983990356055c36481091da60ce4b1d93e71dce19dc2f982970d925a6c19d8d2682130e641058d2481d3193c92d8a210022516c09b80e909fe06641f886dd10a220446b18109067258ec9f386770be609bc0ad8421195d09be6a994df1aa104265d5826f175903a636e88510d7a0d04084880d0dce1ba45e28ba68133001c090813700224e3c1a080e907820f3425686e70dd2263461383351a92026465043cd897a30843d189fe87833a4c29c43a99d2634a4a2b430597662fdc51a83992cf9068668396f11cfd04860d08d4b000e01bc1c083050da2163409083371b32545c1d483c1099e272a1e0ca0b149a25f41d5823918d50eae7398c87073a2fda1d4c06f2a2e0e046318cf115ba3d5414089cb2b6a0fc41c5d4b32ced0cde00383812a46507c39b833729a60a02090c007060a163436881a100de352c1c081211b32545c1fc838b0756272c53c83a912d90eae2288ae887533014505438b98c633c461e8add1eaa246a1c4cd3b127e3352090c007060a068403783812a2e1cdc19b8b8705021a443e88120866f1aac46b430585be001c0d0806f1a960e0425c94d313ee282c52686c1101a0d3c40e826118ee31ac11c8e751cde39cca198cf4834306843698381000e0c142f5868504d6085c324903108a61cda18fcc0317662f345ec839907a90c161c087f1000e068436983810bca5a4435594d30e6e0c1444f819c8343001c2c6838103421b442f5868504d6536c81886490b66112c4e5847083430e040d08281053f534c16f428185022e1c1c083411b6627aa0d0c1a1053d0c1633e8a330e6d0a7e1c08ecb053d068616f8007070204e42f2969129a61cdc1a0802f005a006c25191e102ea4c2c03d929d22aa104406080bf01f611d416585c903410a7e14f82df8c9e1b3a14fc38129a63a4c256423b9a5a353cb308d1a840f081c565839d15c907ae03a84808367343c41e8354835734ac6ae85991a71069e33c848f0a225aca08fce251bea325c05cc6c10a22590202bc48f023d0066bf88c00800f001c02b8019239206ac00c91c9000e069c003805701723afc2f180190da60044342826b2f9e5a84a6d8649060a1b8c18f83c110a202fc3f28345066e5004b74974d0a5a0fc4900855506e62f5a05cc0192392015c00380b90357085c0088c0b05c22dcc73e86bf2b0639d205cc0192392015c00380b90022069e6848d6b16e639d411d81a5035641ec73040b98bc61b4c342826b12ee02e43244019871212cc0d98019000e015c10b8c0b177a0b7c2618d99053e203437687ab106e1d843d081eb067233ac29b83e7126e33f466a8235073a0f34c138971274a1a541d483ab080a0fdc131850b0a32268c0d3936e83d72e740f5838b033d130e5de9721264e0e0412286571d9a425c56b8be8871300640d9800700ae085c6058bbd05be0e246cc8849053e204c261833919d614dc6638cfd295e3352261cbbd0dda1e84c0681ea8713001c02b81b30032085cc068bbd07121afc6908bf287132ef460582df09860ce429e880d10920a7c1c488371026176434c94970bf61f441f882612d8a3412261cb9d15962ffc5fb83a73045085e2f5868504d62a4200cc1b30032302c02b85e3177a001c10b83391d7e168c13d860f271e27bc1f8811b19d613ac65a443d981647cc36089f6842f06cc00c8c0b00ae178c5de843d042e09ec307938f2fc20fc408d939d17b110f600c81b31596302c02b85e3177a001c5e6821717ee1f4c5e0962709862f6200cc0570bc606cc00386d30d0a09ac53796a112ee192405c8305063e0f0405f8345066e006410b41b380ae001c36980110bd61a14135864915222824b508977017206cc182831f078202fc1a2833700330b2ca00801900f20dca19bc27b0c1e132464843058bd60c942bb9560836706cc008426b8d0a096454541b38bc21a1435e86d314de5a844bb82ad2e3202e4bad81b3172a2e4c55b8b8d046a1b9ca8741b38d921b7442888590f36) (q (ReplayFast.packedGroup 6 0x1be344868701ad018e020800700de006c11d806284172e745e68bff17c62f64603834907fe210a0bec0992c7a326a0bac27304f220a2031c20b000e0104037801b1b3605d403183810b1a00446cc8cf118162b7461e8b8718c617648048cc91236569429795790a22201c547817d0ba5082e03182de8037001c02095170702272c017802d0036071e0e386f50b01018e003806300df0104003820b00de16f42df823b064a4f0c531406f85020104003806f2d7e085a16cc4e90dd24efc05b42b197462eac2cc8ba0842f0e045498ecb095901be10b820b052601bc00342938da21a14be781512432077a131ca5d1561093e00396bf008108ee36996af0b7a3092114c32d175a573441c420b800e0e0425c820b042e193c76783f6842f001c1c08041146e1cdc14086d30b7a2bfc22482b08417001c1c08041146e004416f819d8bca1cdc253854b178e06720facb8b18120b64601412197b2319c712839b0739015e66a8e271c42015c712411f8736366409083ab073a047a0d3cc99136e325a0cfc82306a904f65088e271c4204f419982871d523ab4b0a940a817339846ed8e0b0172393a09eca112c82389a090ce691cfa37ac647851107365902074cbfd06962f2a05bcb8516f65a6c5be40999c2214446e04091975e2eb45d08ba9174e177c0d3404f9aca438c6194041800e048409b8099016e1b440748041012202ac9de804f10da07e4113802d022e06940e983550d7609842f5983d07e256ac98181f5052636644cf83390712577c1cc8a9d1a9e242c6af40918082001c09080b70da203a404c899f149a02446cc819f12fa203443087ab257204f40d5c1ab040735ac6848349128d06ae526833902ae037c1ce8c1d074e10f206fc0df1a0d055e619839d1ad104f65ce8bb317163f3c6034091826e50a4b90931d10d6195c1aa979704da029c98287c52bd901060038121016e03a404c8091027a055c0208a3b1cfa24c45fd4041867201041cc8a9d1a5a356469d8d5f0a2251e4a574041867236644cf817b03aa06ac6cc899f10ce1fac430924d0712080c0208d2c840736641c4889d14c20e9c644413d9b32267c6048bb3179a2f645fb8bff07320ffc5618835042e0762048c0910132001c09080b701d204dc92d945b0c3613fc1f880eb027a07d64cf8d6b1a12398451d8e7d1d0639141a486bf0bb22a5a09ec99f03ea06ac35f8e691cae37ac71f813d1cf507d61cc8a9d1a5a35646a7813d1a8506ae19c81ab14c247ca0d5d827274a37d42888e7281d730245e68bf717da2f8c09e8c0681230264074899f000e048405b8a4d012236644258825033e218495c8a4918b62a1443387eb249a20343d5817b03aa03ac0208349074e4b144a3419f81d202dc36885eb0d0a09aca6d82170c92195c225847081d729345ce8bb315862e2c7e78217180d0246003812124b6026452680b701d2267c09b80eb071a25bc35f884b10c231ac3c588252572089c52481fb03ea316c04881a52902067c61940eb87a23022074c0070242026405b821d01d2548c09b938f01d6267c4fb86c118d6089c44581fa81d7001c090813701d250a405b95230bc60d5413581ab29b503a604c8007016e178c10e899f01d61a4413d80e92662080c1058e831bee398473a8e272cc236ea105c5250fa20ce434c871304161b0476b8e0b1b8a123c712420b933e212c1c48399153a08ec6ac4203973a2ecc5ec86c1155d03a636880e881d702645268007043a267c0758c0905c2389c64c86c12b7903ae04c8007024208744cf813702f60cec19c80ea8083353c0208d6881d729344cf81d507520f04360843d173621849d28c6b04060c4c95c80eb09c2292428889df13b61d8a05bc099000e048405b824f041608a46cc8d6b1a1230247308e811c4e39f4b7886cd0a62175cbd987928453082c6cc8137133e098c05593bd03f2089c0d2835504c20a4c19c8229063e359449f8d02863f0ce42eb93b713d220641cc8779237232aa114cd5f045233f2149cb9d17660e643cc42639b32193c1a08a4d14f20cec14b8c6b10960ce42eb8293044e20543898fc1071247cc9d289e903f6438c34a867f0aa6080c07582630122246445e84e10efa2d3a105c64f026e267c027820b06aa29343ce82610d7e3332127c007024202dc04c899f0566093c09b8341079a0cec14b8339063e1b047638cd513ee1ca4927431f8672293463588611096089c3c8871303f61a5404886770cf22d3c15696a1034102de05b8099133e048400383e7063e0f54202cdf71c4e39f41ff842087ab366419c838907aa0e646968d651ab2357c1ff845287ab36641c491f314c201841d38d2d07aa359218fcd99063e2ffa1f3c3e70c9e267c09b925b28b613fc1f88405084328ec74082931cf910164cf8405067210fc21083991a5a35946ac8d5f08a71444a3c94de8843267c2108d40887f1afc7638cfd1cee43741438eb0884347cc9d28a610a2251146f8440598062ecc2768bfe87ef29346cc88610f220f3453c833b052e0ea403096f1087d0f9e1a0864f133e0f341e88339227d0f465ce8bb317fe176c5c5412797361b0434d8cd517b2385471081271b8902de0038121026e4e3c04c80b7133e29341e6833b052e0f041d486c110c22e6c3c88679034306846b442979aca340c710829719250f366b58d091812) (ReplayFast.packedGroup 6 0x1bcc37b86bb2d4225dc29682ad09160102052c0610bca1824003835504ee59e41a8800f27da1f64453841f2bf61aec3958525135a1b0c15680a5071e580cc14818f1fe632e2052c35521b209841a08393072a069405280db0a19029635e86dd10a2215c38980a50dba215c3bb88510f0e14941a0812b02730ce496b882f138e44cc15584670505036e06d8c991a123a04198828721cd036e5148339200a3b248738ec723ba053460e40cd86aa562c130838307260e440d2951f055a02e41a086dd10ae1ddc09586dd10ae1ddc42887f70f0e0ce496b805f105e40147e08f8f224e0aac5a980870cb2041c187835f01b616dc2c940b98dba31ec42887870fca20bc5bf923316f9018600383550c9e180c13b80b90d76018455d91cf2459018600393ed0c9e59e41aa82770c0602e435d86810a5a562c130834102720e941dd86f7239e5a844bb82ad09164abc1238041003628a40308c9916e62c741988f6c80c30ce41e487ab0f5e1e1c389882f2f69010651086dd00c2010451086dd10b61ecc42b877710a21f940ab8acd162a03344194157a3de0f241e596f70672155c0eb8aac8273001c9f6864f06aa59e413b860301721aec340826107260e440d29221055a1c0c33b81391452006c093c1271c4e32648ef8e60824f049c37386a71852393a09cc6bd14421b7442888570e2602943bb9683025720cc2738696814b1d6c05283a1101a1b9c5e18b8127b62f9208ed3c9251a0e4a05cc64f000e0d54130800f0d6e356c379839307220694156811d002228a4b06801b054a069c05c9161091e0cc45718dc4823b0ab40d286c3178e122c0308a291eaa006c08e8c9916e637dc7308b1d078d04767aa8a29067201dcb1f8ae5190e3dec14540778f0a1e3492688410b2e1a6472785111bb5018636e885110ae1e1c3fb87770082017c69186bd155a1a5c37385972b0e196202fd2d7105e2d4c32c8596808321443fb87870cd220bc0ad8b82807f44748a490952286452c8748f9320120c0c02f84e30f71003e003838106a25b3c283834f001e09ec16182ed0c9e004488f900b056e0ce40aa400f800e0e041a783510a0e09540288f19159e179400789a90fb21aea007c00707020d3c1a8850700a23c6412a8acf001e00fc3ea810f008100fe0038381069e0d44028803f113601063798392807f001c1c083510a0e0d3c0288f190c0e0954567800f08c217942fb80b302724fb42a888ed07a6128c1228341083a478484a914321d23e4c88e973b00ee00fc205805d01020c0c8a785c90f6e08148a9401b97da1b9c3824013802608c44e64013957e1d1cbc28a2c801f095402893ed0caa105c06c4007800e018409b8041003616f4608800f2d5e52c42a286d3023a20b412b80130f5a59c4053824109ae53dc294411d8082003c00d975b000e16f460896af093a4b742a286d3023a1abc0d540df8682332c63b4061801e0104003801b2d5e1274bad92dd0b7a0e042c6801113960d3c39b86d704c2037c63b401b800e003c02082170da2006c09b942900c208fc9de81ad13b101860308041042e1b44008811d04c250b409595bf02ad093ebcb967103f606743e293050142113c50a80d682af068406fcd9900222934605896f101a25c40ab87ab01bd0676bcb86d12ce207ec3e293050142236c324412b800e0104095801b842e001c0078041033a006ca8b83810022272c19b8c3f0cae1b3a119cc3f0da22d2412b95c30c561cc43da8480842f001c0078041042e02aca488a37046604dc93993bd13b209cc13c8a3f101200c424e96770b4210349044233842e0e0414f4217833a018408e8261042e00443ce86bf149a302c6664217800e0104095c1372852003c552812b091a26d40df88df26d61cda095c007001e010430192c102564f249b5412b84fa04dca1487cf025620a435786f1093a16820d5c257267d067603080110501018600780070082128451997d5070a2f1c51b81bf00c20e0409b835504aa1abc93580638f6a522a030ca372faa06741a78f1924d60d5ca45400f801e0104b57851d0082001c00785bd1822018c2a286d3026e047412b8c95134e4b040c682b4801f001c0318041001e093c0d5821700c21b4409b823f285204740d6c2790f8a05d208ec82d000d018600881ad0216302c6cc86cb023a0e641198060842f001c0208063001e085c11fc137285200b40df89cb26d604aa10bc00700c6003c0208137285220b4105c27304f2071a0d5c00700c60f14007c217049e003c0d542039b3247ea0d6cc0b04162eca0d5c0111b3225f45268c0b08561bb43d981aa801f085c008824f149a01040038063026e50a4552834105a2003c0d0823f035a32641708331087906b629287d1067244e20d0c341180e2e2c5d9846f055d003e0088a4d035a00440d38011149a302c4fb86c10406218442587910e26003c0d0423f8c1a136a007c00f052d085e003804100c6093c10b82d919d2195c13585eb026e08fca14823b02f25864037952b08ea1b441a0829306e61aec16f8313af4a595a16fc59f2f9d0a4e1498a4d15850b663278341026e0b6489f882d21b243dc8aa82a11e8e065c4dc42d99afa0a4e16c82b0842f093c003804104760a4c5528216847706fcbb042178bca001c0208063026e50a411f81792c3201bc7f189770b021abc1da84232e99))))) (q (q (q (ReplayFast.packedGroup 6 0x300c33c815e83af0d0432a81d683d73d5451483f10836509c6458c671c4e38546c58335302107667bf81d91df90776291847d2666066a0afc1dd1715055e00785e502ae182432a800706a2057c1c041dd98122b2c24a8bf682bf1794b3c835502be1aec0ee91cf24420eec7bf8703300a5d520eed3ed072e0e4c16383bb0e620774016823f12ee126c1f281eb0dbd077613b8a5f0d5e085c39e415f8bca0d549f686b703b20b1c0ee820d005a057c398823f12ee126c1f281eb01ad08fe22f821783d601ba106d51f0bca182435781cd093e084c1f78475033507762f281d9058e0d449f6839303ba0eec37e818f0e6221f44bb41dd8d6e0d549f6839302321bf439e86ae83b30e4437e866e82af003c003803f06820d541a883810836181c0ab81d79aea40bc89f40f9a1ee44fc18180f882af0d549f684150d5e041420d89bd0c0e0fc42f282772cf205ec5228a210dba43dc7eb9195227e214418187e501f21bcc1dd86bb239e14b48368555139207740eb8fa52b3e42ea07cc383072a459c815835f041a0ecc9a3403f800e0d541a88381001e4fb4159812b04aa3c644849788801f001c00786d102ae03e4097857502ba3444283825927da076401f82170bda1b6210bc6cf007f03e40ec805104c2001c00781570aea0574368812f0a0e096423c801127da00fc09686d90f8a0fa411f8648807f001c07c850702ae076417682f1069a014400784790da204bc2ba815d1a22096416a89a92d9e5e3c3108245007d0766003800f02ae1b4407c812f0aea05746888507057609649f6834f07020654096813b00621f141f486450cae1204857933905f905769f6908b026a24a2097c27b0bc60a246278cbc81f3001c007815708f200449c7835504f209cc522826106a20e04b0686d127da076409781e307f2081410b824b244e112c227803104d6190435c815f0b9209a44b8815d22ee469c68a85ad01f109ae31b81170dee0e4a125c01104c2190c11fc67700fd04be1aa827904e64fb4340856306aa09cc13c93ed0d024e3c368812f189108d61aa82d505e20bb41c78fb91dda00ec03292993042218c77f41d9800e003c0ab847900224e3c1aa826106a20e04b0681d91eaa081410b826912e250e42ec880f249a206c0ae95a90cc5085e6cc8deb1cfa2d9c24c8e6880ff5834102821704d225c403f815d891e057210bc2171cd108c61259438842f37ac73e8d21070d081641882a483c74fb498381b307c21c7a0ecd38f0cae0d5413c827327da1a040974157801e001c0ab8507035a00be28980070a0e096436893ed069e280c1c0812d02761f1435d9215005e0fa4a6a8ace835b1b4400385e301b21aec5018d9d0f925d345674157801e0d540038a4501b25e5c49c812b04aa3c6405b94db02ae195a05bc0b72b8d055e36885eb0d762ee42a740d9800e291436885e304ee1aec00d868529b60544358401bab8e2aec8e7400f801e036409f801b000e141c16180111eaa58342ba8b6f27da04b401882ad023603a404d8057047a24044c38c19126103a613d87cd183e104424b40699bea331c6f880691bd50366003835504c2006c9c7800f16de03640ab80112c1a03a46be8fdd00ae08f42eb83ff13d205761d08b3282af4e3c1aa82c3132210247bf83b9039a1bdc01686710952030c08ec34512bd026e603809b181219e460140eb88be19c206cc00700364e3c1aa827304c2003c5b793ed0d0203640f180e980225834075823d18aa487440788310742200c5b98afd28662db206cc35516de4e3c16189910812547c1dc80d910be40fc0cd40d985f23d243a4819a816f2aec4234041a3de0f2c5728235190d006e00780070682006c283813f055a010405c80b704c20d3406c40b7801e006c09f80070a0e0ab402080b904b20d041a780b7032a3c5206cca29205e3ad475b86ed23ba1de464991b9183902de00393ed001e006c096813b0c9e1e5409f8507055a010405c8f55145209641a080b700ae1b04b068507055a046ca8e80d880af382c02b8dc481b3219ca888cd0816f04ec09693ed059202dc01840b994522e2c5ec8acb17da2f3423786c10dce1c9a020c50704b20ab4b82813b025a04fc08d834127da00441648031008202dc1a6915504c20d040bd865508c2288435e86dd10a2215c42987870eee02e441986970dce203205cc6bd0672359c4178f8705565f7443140b7a7da04b409d84bf069e065478a864f0caa10443074041a7da0044164803114420ab408e804104c203641f880b880830d0486b895301d202dc0209456823b2884008864f0caa1044ba682610cc21e1c3f28061073e20bcc2682e880c32dfc9da8b7c80370d04003835504c24364ac58061023a09dc00d8abb245a0044a8f81cd2c1a00b42578157205e28a406d82ad02b70e441d28ec723e5055e1a081d917162b2c5e6846f1f110476030800706aa562c86c826106825e5c08e809302560ab406d93c904420e4a095c3971efe211a049c34117162b2c5e6846f01263e3a08ec261068228844a586e71d92367c2488c74819b3acc76482a11d0d02960ae84830201010619a8ec88037001c1aa8261014a0184020801b0bca182413b967921b20d049f680cd0d760f8c08e89ad055a036a066c341000e1bbc37996a107260ab4a8f80da8083179430483f106aa098451080cd074a) (q (ReplayFast.packedGroup 6 0x39a093c3b9058e4a3a073c5e52cf64fb432a848d136a1824864875327421bdc4bb406188361cc426692790936035a021c007001e20b413d8a45008601dc0a14043800e4fb4007967b008604c43ca8aa502a620b41a68145026e09ec52282610ffe050c25180612d421cec37794b280c317249918341055a4d8406b806100ba478480480fb2db20554b14827480c3046c1a08a2100c247848aa930b032201ec23e847b08ea450c84a90091f26454c8a791490ada12ec2e58dc8816f2e2c5ec826f1811010e003800f105a09ec522814300ee010c1c896a1135a1cec37e94b280ef1794368868502a21652021c007001e20b413d93ed154a59ec05b804300ba0ab40a18341148a09848178f5500be1184073839f05ca049c3c4878b0cee1dd43d780eb12ee0aac96986e71d22122c43280771cc103ae1cf902f149e1b0409e8cd481cf321c6388c7d1ef616b40f48c9880bf195489f405d979a2e2c5ec8c0917da2fdc0eb839f0d821b9ca374043801e001c416826104f60d441c093ed154a59ec05b82ad144203ac1a0800714421b7442d87b310ae1ddc42887e50f0e0ab413d81430bca05ecb3d826103aa4fb409780430c120fc42088753074a47bc4ba92d70672314c02e82ab01ce017a021d36104f6050c2f283512cf61ffc9f6860702660e3c09c8043032e07ca09cc139033607ccb6f822101625d1c01680c3110504e62f282410e9601bc25197ab12ed04ce3ff93ed07261d4c9e484a301071d2c4ce80d680bf288436e885b0f66215c3bb88510fee1f948f7805f0d2e31bc6428c5712ea4974b00405f94421b7442d87b323de21443fb878725ae5a0c19c8c5306222d4c33b83cf09c219644bb848b00be164404181ff0b961d8a097ca210a4a1cac32a8139227e46548d58209066257d462b40eb8dba21443c380eb28ae1b9c5c0882f17d503ae1cf8b7b171226545c140b79a3e04ca033c65322a900be5ec8acb17c60e84033401b97b2019c5f14013825a04ec018400f800e006c2838013016e00bc23c80112c1a003c130834d05da2534071c01102b64472007c013000e02dc017801b0aea05746cc800f08f20044b06850705761b4412c82ad02364fb41a7838103260654096813b0f8a00c435d851707d20d1c32486570cee1a2c24085050a464ce436f8393034a057c4a08f031a422c74a86963c805f02dc0098007003600bc28340b78026001c00d864f016e51c428382c30022193c12c82ad069e280c1c081951b323344aba814e816f004c32780070036141c12c800f068201b4008960d016e09541a78a0310ba06546cc8f15180e300c5c58361181101b61a0864f04b2001c9f682c92a520e041a6818b032606540bd812d02766114018873d093e437c85d913f1e8e1e3c87b91a301c601b438083030e3650248d840138036004c368812f0359004e007814b0026001c00d850701b20954567834d00a24fb407583412d9e1ff4817911c8027001c00d800f0296141c06c8255159e28844f3834d00a2046c9f6801301d71da420a889480c31b7442887870fca01844178bd728a22faa009c341048a318488e909500260ce45ae40d9a7da0d3c1c0812d027612343ca869e8037006c368800706aa09841a88381001e4fb406c8479050a004407583971efe473c35d8907072e06940af8d9907220e9423c81da83bb1a2c47b41dbac1a056c8f9883107422d9c5af8b4d130a2d52075c35504f209cc142817b04c24fb415682f105da1a0c7aa8d9908f25834368894d02b603ac0ed83a50df247cc5e48831074205345b38b5f169a2dcc5aa87730b5a07a41558f8d253e56d20edc3930e06087c1128dc30b9103ae33b86f72a2a03aa06cc6d1000e0d5452280d902565e5c49c8255016e17ac34286bb0b2a10642a741d980222f245a195831c2903ae07581d9046239a45b38e3f0c2a395a0eccb711cbe390c30a8e7281d738941188e1c807f301c1b38acb17fe0e844f4401b800e0d54007801b029600fc07581d9072e0e447bf81cd239e00b437981aa83b33664008864f04c20ab41768cd1029e44fc0adc33930420e844bc414f9b3258346048acb17da2f8c5fb81db029d053640888ab28722d9a075c01b000e0d5413c827327da1a0a01fc007001e006c0a5864f06aa09e41a8838102f64fb4161899108123dfc0ec81a52a3e0e941dc91cf0baa17c4075803f03d6057c0ad8d9904c212cc1f895ab03ba11843b987ab029a028c264806f0ce1053616a82f906560a9c15583c9079e1f7437583a1163a3d840a68afc83d7001c00d82c31efe26448e7856083bb20443fb85fd1cd238fc96d8e5683af2fb45f185ad17ed00fe07583a50c9e09842b0803f07e2056e0ab873108fd03ae1f280ea82af040422d8587016a03ec39a403f94421b7442887e5102217f44d9803f02b60ce40ab415b9c7a48cc70d415790b61ecc42b8777079246e41d08b60807f2f4c3a08be68037001c1aa801b0256193c49c8f1900aa011c9848586803700fc1a0800706aa0d441c0800f04ee055c00895c72c1a2aec51481a503d6075c00d860902be40bc0ad86b529420e3c8f28b6482bf2f645658bed17c618545fb401b94520d5413b95c72c1a07aca8f801b2cf20d0430181dd02be1aec10682cd07220e9437f902f23e61b047628e0b1c0216b470a420d818213ba0afcc071812) (ReplayFast.packedGroup 6 0x193c008805f1dc2056c01f4069800e01a41a8811b00660184008802f04c201b404b93ed003609e400782731012037443c81c92032038a06ec011012e08f4480943912e2205c1d087eb198503365b38d211cf60e840a74069870200bc1a6803300c20044036800727da006c13c800f04e620241fc80690da221e40f1802d039204643cf9829031e00441a6839705e20e9480c8461070205ec1308097148a056c06e80cd0a0a18ac24040dd8022025c6cc815b01ba1b940ec8139029a0e8441b869916e503765b88aa31ed901a6017834d070200cc030801104c201b404b801b000e193c0ad8069077244fc42f903f150e4062066c2f105da08d47c780dd211d01a61308011012e056c3278d99148a0e4c1c893c9055a0bb48028cd121ce449c034835f0a5e338a036c01b005e003c00393ed019a01b40d884132759033600d802f04e601840088033000e03341a8925702ba0914327909715ae098a066c00f005e01b61a6939a805f006c03080110066003c00393ed069e0d545018381023604ec096802f019a0ee409986f300da1f141b282bf027b0bdc17d80a3068904ce00380cd077200cc030801114060d5408d800f069e0e04017812d0276006c099806d853201b2099d3ed0da21f141b282bf07f5033600393ed069e0e041aa813b025a003c00d879f0a9621e41c8803300c2280c008811b005e0964036c64f15b500be60386e5005d006e0308011006601b400d8261019a0e94020cd99145204cc0208126819b001c0078061006601b4066801b1a165e5c0bc839126fe3c64218805101d5006e019806d1b3201840088a2906aa046c00d813d074a04cc0a582670081053e37291fa8297325c5728c990dca58c209ec007006601b4066834f06aa01840088a290236006c0ca8341072209641b940238682008a036c033000e003c0368a02827336648f941339cd228a45b388d11cf5010651494230f560102075c047033503361c08a72812f301c5e68bff17b22f8cb43976480db5d74adf8f1902650186019800f000e018416189910722072404b806d04f203aa036cb4706a90186019800f000e4fb4030809709420e141c897cf03920b2403681c706aa0154026948a80c3001c030800f00665e5c0758047027a29140a58a290102053c1568391074a03342f58138819b0d046cc864f019a40bc8f9414f801e001c0198061027a5e5c075805106a2052c0408a2906820e040238d0b02f22914130814f025e0b7c1c9819b074a089c03b8202829f0d0432780db1af9052e019800f000e0184bcb80eb00a20d441c08047027a24e40d98d0b02f229140a5812f05be0e4c0cd83a5044e2814a55414b9272039a075c00727da2a0425f80ea827b5d74adf86ef0e1d0186019806082731b44ac8932880c3001c9f68355069e0e0409d812d097e003c075834100c103ae1c886730c721bf4ac84061800e0d541a78193027604b40ca818b27da0964164880919fe160432797470f1d00ce007800727da00cc13d827d00c248b40e486af01d6127420a9754824f301c5ec8acb17ee1b9463240eb806609ec0308011001e001c91693c927da0724357812704fa09dc26d8a450f9e1e5435d80eb02671bcc1c840eb84c2004404d81a706820ab49bf80eb12f610c419086e515463032093c27b068209f40598a292aa2046c1a6813f110a09143fe902f0875026e60386e50e09020e30b8a1e81032f346048acb17ee11bc5db4061800e00cc00793ed0f9e179435d827d04ee018203bcec31d0a0a847574061838e1bc4ab94033800e003c9f6834f06aa0e04096813b00660a141fd82bf09b603a40184043992e31c461a8c668067001c9f68355069e0e0409d812d0f2a046c0ca8a03068200cc0088a2900360dcc12c8391074a40bc7618ec123e5006e60386e5003500ce86b974d0e524e2403b822c801f003c003882d00860184139977d148a1ffc9f68083015643240bc8a3f01024d8439886570d9e5af409b9209006502061c8948507724ce2019c17b06a24ef40cb80ab03f209ccbbe90c9147e1ffc9f6936105da0a341c7867b0e621d2c397865709b246c432690f71f4a44fc7a38211010200cc6c64083801e001c416804300c2049c00882610ffe020c08d8137028a4c8c1a690092db2271414d846b0551020e0078007105a010c0308127002209ccbbe8a4504c21ffc9f68351070204cc1fc809b0da204e41cb8391037a4f241dc80310f8a112c324868b010504e69b0926b02725dac0de874b031a1c9209cc6d100621f1422586490d16269204dc0111eaa026c02b823d02723f741ff89311bea19e47b84069847a098417681391fba0ffc4988df50cf201a209cd46b18a904ce139977d27da32ba093c273000e5df49f689910d4a10240de86fd006212fca59975e80c3010c003800f105a01840a0813280c3001c1a88381001e050c021882d148a4fb41a0812700c204ccb3880a700aa5aec3a54133828609fc38786f707610186003800f008620b4bcb814312722914030854f036604bc3278157027204cc0038391072e24e4bcb93ed04fe12fc12b893b0ce904e649c8f190267011c073412f8bd61a14a6d862b2a55039e327930902ad018649c979727da018478c8d5480c30154b154043800e003c416827b154a29143ff93ed0682010c0a185e500ee049c03086551332))) (q (ReplayFast.packedGroup 6 0xacbe982452fa2193c99b90bb21ee3f5c7d291b5232a0784041402b8daa00ac1b5982902d6193c38185c91fae3e942be80c309e6468c461803b253a3fcc18687e1235500ae1be80950231001e00086d5000e23a41db95e328ba0df43d880118bd630ec1924007800e003ea168354800f45c400086d5000e1ae41aa8255280248fc0688870800f45c436a96e50d76505c1be8b690cd64d342d34001800e4fb400786d30002004409b92c1105a00ac1cb8391037a0ee4017977d04e61d3c2a383e90b0a00cc9719735064500be003802b072200040a1802f0d721bdc337402f800e4fb40078001002204dc9608143012e0d0c015839107720e5c0de882d0da61aec12b95c3097e1ed4017804d007d00ae00780010022001c960882d026e1b4c9f6825500565df4178874f005a151c01f858480570004003800f00224b049b0882d04aa04dc36993ed0056050c35c85470a92025c3b687b524d6011c017803fa5c607ea017c19b04821d2c19191371c52006a015d2c1026e1b4c9f686bb26c2050c2f2926b03f609041918e988023003c00380010da64fb4b17814113c620b41c0801104e6272c3e385848023001c0008011105a58bc1c08131001e1b4c9f685590d721aac0a18a430fe100460308001000e4fb400786d32c5e050415f87c702a60fa40988a7e8003003c369800727da000400885450b7a00ac1cb81c9007e00bc21c857f07d222b2017cb6f06aa09cc017403fa7da0e040b8834f06a216241f487da8057001c00786d3002216f42a2800127da0afc0158b6f005e15fc1f48012805f1b4c9f681870c7a00c2015c6bb07020d444f192128023001c00786d3000200fc7bf8397239e1aec2ea850706aa09841a88381039a00b400b802b07220ee4a5c938f074a547c16a856927da0e0c017801118fe58343ef865702025c842198d99019a27a45e483fd21de440c80b8fcd04a20c2496c877f0e8a4c7c8528197048e019a017c007007e141c1a88381072e00047bf800f0da6473c35d83910772547c9f68479005e160c0cd832310be03c4c28403f8002003c369800727da0afc02f803f16de004c3e383e90afe0894abd86f9072500fe003805f13c6000415f82c3001e0e04008834f04c209ec176803f02ba061451e403f8c9e447c0ad803e80bf001c00082c32c5e0044b068001000e05ec1aa82ed04f24e3c15f8259001e4fb402f84cf0fe600c435c810502c64c0c08c8657071e03e2033d51b07b9017e0038001271e0b0c008835505da0bc413c826106a20afc12c800f0da64fb463f8031007e151cb4e85d500be063c2c2405f8a8e193c7dc8eed00be3484a6098290b09017e2fd89e9103207943bc8b6d15fa60848dc4001801e1b4c00393ed00ce00041cb806d0a8a072402f84390ab20d3a02fc007001e1b4c03685450d7600041cb81c900be00441c883a506aa4e6c130804127da59e43ca406d800e019c000839107723dfc1cb800f0da64fb4283812b2a3e473c1aa9679033e1d9c301860500da00be0e6802d2a3e1b4c01796dd00ea0c8a036c95712ce160a02fc00700020e441dc839700ce003c36993ed07060d0c02f854503925d6ca5c86bb025e12fc2f2813b06a20d54ae1958b0b7a151436983410c9e160c97183ac80bf4fb428380970255015e2bb952a8003003c369800700020e3c02b85450b7a16a435d866b2829015e003800107720e940338341001e1b4c02f825900da1c04039801124560b34514960d06aa280c12e857b024e064c0ca955b1e06008c58e80d906724f7402b4073800201b4380825900ce003c00393ed05920d0c009809700e617ac5484073800e003c1a182c927da00041dc806d0646019c3698355012e5e5c13f87b500e6006c3278489090a490c2be819a8037195400d40978bca067a036c001074a001c0338341001e1b4c02f825900da00449158a2906aa280c093819506e501b612c8067001e001c9f682c900da17ac3428801152204ecb3c406d800e003c1a182c90002019c36993ed00da1ae42a4876d027659e41aa864f0f6a011c00d8489090a11342bc86df01fe066a00dc10100364aea036c00727da003c03386d300be00041a1838f0d76160c2bf85e502c6062c971818f0c9e12fc1aa8055003601a62308cb880374cec3c04001801e1b4c00380010a8a16f4b0287028003001c1c98341001e1b4c12c82ad27da547c00d82250b8a4884abd81cd108e1aeca0b8355002e1d9c2f286030c0a54d413080112eaa000406d809a8037001c1c9951f00ce0d0400786d300be0964156870306424794b029721239e02fc069821300d200446de937f059a1a3c1aa8167032a1d94b29801b017101a600780072d3a1b4c9f682c90eda04ec075835480cf003c369800727da01841cb8381069e0d440288507021e226c29f855880c3003c36980070702017e9f6834f06a2014412a87c71e321aec2ac85e5131d00ce260857e805f473ca8f85828037459478a400f800e003c00d882d125a070491797a50df2296a00dc00f000e4fb400d802f04e609e4404803310f200b4ab986f90f3d00ce00d800f00d20184003802f006601b40338007001e00cc030801b005e01a4036864f0d9e09841a6805f10be40649018a8680db4fb413c82731012342c03683b90de61cc4c1f81aa80db1e7c2068cde807f301c372803e80bf) (q (ReplayFast.packedGroup 6 0x5d52059c05b0102008435c801d0c1609f413b8001000e1b54b50896b0ca2045437b837c810300041228341003a016c00386d50a7e150c2b3841903a21094024865320ee040405a8cd71fe5008601280290a9d0076000802106aa09849c7800700b6020453186b90daa02cc0788175128a036c00e40b380020914010805b01020d5413982790d721b5429f8543125207440448156804302cc003805b0102298c00086d502ba09141aa958b12725e5c41e815f00423eb49a68f6b039602fc06983bf0a4e1c0c1be862900121222010c905196e302c2e082070041057ebca812682bb001c02d808114c602cc482853f0a86074403640b38002091402d86b90daa0d54ac5827d01661f3c045815681670204059800106820d54ac5800700b6091435c86d502ba192c4a1854f022e02d20aec0070102298c6a580b306822414689805d121e40bc23140b380b6602c059853f0a8607442a08001048a1ae436a83550d5e055e05d80c5253a033c7d68eef11010206040938f06aa098404bc2450c9e025c85d8d870bae2582040c905010203aa0aad3090107011c04140b5a27e3f5c88a906d21763e94c2082db15dd020602d86b900021b540408923120a0d543e7801d2d2232da040c00700b602d41a08245120a344c0408a99205e2b5c84640b58e760fac4d6407d8ca6040405a807d08b902d62168653016a04020a8c3551272245207cc35b1c4903c66cc8d4b01b62ef45359565169503be35c88c12e660a52036c341048a140404089c313aa100435f844501f1019e256891c80cb4c1c28b405b800e0d54036806501b20b54000805b01e21b5435d85eb279e0914259806701de049c2448461090a148429197490c62055c0a893d302a903be033800706aa01b403280d905aa1584000805b01e24f3c12284b306b256ac2308cb902aa4d3417980ef2e9221320aacfa521763f5c7a381830fb9019e000805b00ca03c436a86bb0bd60d54003806d01b209e42b0824504c236642ea86230c4a18ac32b815509021414290852302ae585c0a885af27560be418c870306fa16ac4618067177a312c51240678dc62164405806682af09e49e786d50d7617ac25884d52c360bcc2d7815701ae056e1df816b06f9055e1de832882ab36641f88155177a302c90e8a9482ab1b8c4288853102217f465688c71091054636a85a10b4e1be4bf9414f9b32205442b86e3177a486a036c05b00ca03c4a70835504c21584bcb827f002a011c02a8001279e1b5435d812700da122424297490c6204dc1df8703029b088c1be406d8daa1aec2f585d50c461894315848100da04dc1df85c30e0504de36a81730e6204ce1de837c80db24146a5850100d904ae1228373145e033483a908305ae423208cc64f0682037686f9115227e43dc16b829d019901ce77780891f5a2202032c00100b603c41aa856104c24f3c36a86bb0bd61754095827901ba019400492292f2a4a7423080bf018603ecb3784ab269a4adc1be870100e60c344f691c901b625e2039c6130c560cbc06d807280cb000436a86bb0baa016c07885eb06aa09842b0812b01ba09e49e7883d024e000412293cf107a098436a86bb0bd659bc08c9617269a0714777877b0d5a017c0998485171e5d244bd885514020192099cd990c5612042828e8a8257016c00086d50d7603c42f583550ac24f3c13085d52f2e046406e41278202195c2494119acde5b6c0e580d3095504161f6810081f32b5c38e40f180b6000436a86bb0baa0d541308097848a193c77090bb012e27a46c340d9a616036203dc07b0eb903ae122864f068242ec770913f145e12b481740e3890a006a06ecd4b1b32036c5de956314d5036e4f984ac81b348a417c40cd96fa2ad45bf8a272fb62e2a05cc0bf2c41026e4bd9338812f2ef428d8cac812b0914517907f210a4bcc3b78ef480b7000436a86bb2c964e3c2f485e7048a016c14a80d513060d441aa836d0c0618140048eef26124aec3e1405b80021b5435d938f120a179cb2583550c06181413e8083261241dc95d805b00c1020ebca802ba53a030c07d802a80ef091403aca2f217501a62b1860506a901861a08f4721ee44fc25682a108dd00ae4c1847e800f000436a808d000e0d449c7835504aa09e401588e9076e578c0bb837d0012018491081172a661ed4314863b167101861db86d506fa23a435d88792bd25d2431181c3039254cc2e4922509e629f448640338a362a0a015c00700020d54176827904aa09849c7926b011a1b5401592c905a64d24b7987030182034406a958f06fa16ac94e85c9269a033c0b988090baa00b49228cf9118600cc03484fc8067195c315803300ee0184039cbbd00db27a42e040618dc6214442c881110160184240850500cf146c2e68b5680c30fc423b85fd1b0e2cfc85e4033958e2b2c1328ac48057001c000835504f20954130938f24d6023401586b900661a14be78245204e00c408b81151f5a017c777800900f6536c23a952a80bf360451296c7143900fea95934523ee08ac26b40338002001c1aa8255057a0a5413c802b0d720bb49c7926b05aa1b541ac864f048a42ec87b8fd71f4a44fc5179357054240ac7a380cf017e4a72017cabd13e61ba449283068057001c15e800106aa0bb413c8255271e49ac1a882d5011a1b5435d97c90cce19ac2f884bf052a) (ReplayFast.packedGroup 6 0xbe17b80f305f5008e003801d2f5e046c48283412e0a008c8b88cd901d63e0cb5080388047001cb8280010682241400e811b0daa008c088810d06fa5b94017805f9f0600e665b8042805f000436a800700460444086837d2dca313c1a0801d0bca193c06e4023800e5c1400e8149008a00e43278023005e024a01cc007003a0524029804506825ebc25a805f05a204aa00ec007000204d400e80670e1200e41a682732f9a0b9c14894408073007405680070002051c09a8067298a16bc2ae870919f21f14490828f3076555405197e905de4c2c1a7824500821b5405980cf23fa088c0fe9545099a6124230824506e628bc858909d20fa3c2c851908d2172021c272830f01ca00e2059c6d506b20df442683bf0dee195c37d844f0c9102b6000800700ce1c2400e8041026a02b4130834d04e65f34173800901760314a3e817304865bb46c088a112e222a2056c001000e019c384801d00820b540a38135069e53142d787c5124214fc2ae828f2fd223c4c1d82b91a9612bc056832b05de4cbc04d8345017e030c05c8173020a1184122858f016628bc6c3888f0d7e36043bd8aa11f46172c9d240b3a16240e47bb90a320ea1cb485c40ad8002001c0338147026a0074a6287c512420a3c02080b3074a02b498582fc81671b541be80cf017e02bc17e40ad86e628bc0da85e1295501ae35e91fa80cf001c00e8041028e04d400086d500d6019c35d855f0f2e08dc39f88bf0356097404bc6d5069e0bdc17d836f01e60d1406883bd294901ae003801d008204d400086d500ce01ac00086d5000e007402080670103051c1fd806d811a505c4c9406b869a5f3493e941100c303440704049a6164cbc17a4041828e04d400086d50636307c13d806b0f9a5f84217401d800e051c00086d500c2007402080490d7201b41a688f480db000436a8007003a1c240208cf900da0204024855d0d72051c09a97e914cd01b6000800700c2007402080490d72290c8b886d5026a1574384868502fe077cae884d7251605cc1be83a50cae11d40a3870f068224141b98a2f2956103a024c55f29c21e5c39f40418002001c00e870900c21b5402486b90a7e01b40408041051e5fa41a688c0808301044764081859e21d406883d880db1ae43428a6322e22dd4a9582c523ee4d62024c01d00c200040038147026a1b5435d94e110f217ac1688040803b018400082450682001c0a381350daa193c0339313003a157c3cb8049080644fc7a38fc9145d019e327814700021b542a0855d0056526c00d402b80564c22030c001048a001c09a86d500ce0184384964b0bc614fc2ae805f00da0d3435788c1018a00240b996ed1122221c454888111323d8c446406d800e04d4000806700c2592c2ae89fa80cf5bfc4dd94dd0ac901860038147026a000436a8061158224ba030c007026a000436a80610d761504033834d0d5e1d0c4604067800e000436a80610d7636743074061920a001c0a381350bca1e546a5806680bf5a44357974c80b70b8c78a88e08083514c045890500d90076b82890502361b5400e8cb3125e12b427d401d8daa1aec48284bf158224f4256822e800f000400395e10002010400e824506aa09cc13c8261000e03641a8938f00b61ae436a80611b32025c5218081015a3bbc6c0877b00be1ab465b8a692f862aca056c6b9019e04541b680c50c8a0fa40184081800e016c35c801d00824e3c1aa826104f209cc0308097148602046c08cb718162aac558814f287102060008041271e195c003805b0d7200741a8835501b2098413c827300c2025c52182450daa3bbc067811504460dac062870302ea1ed433b86271a9612040a78505015a1b8c0408859101602cca1c8a9f0ba62d6a059ccad196d02b65de8a6b12e22d2a040c6e310a2215ca2381e680c31064a0f86808083007402d800700021b541a08061010202f4b8d854d06aa02b402080b301164d347b581cb077e1c0c1be863b00125b24242815e8167091405a40ad80b602f42a680010daa018412280db00823eb49a68f6b03960efc381862906f901061aa826100021b54003805b003a018435c8a43010202cc482804d015a4c1405f80cf06fa0e9465b804081b7000436a800700b6007403086b914860204059890501b6302c2e0820716e1036e003805b0d72290c65b40bd80021b5402d801d00c202040a880b386821ae42a085670832109c02486572bda01dc89f8f47260a3f22040c05b003a0d540598061000e016c35c801d148600041aa827d2a465e5412289050daa352c0408117022a3bbc3bd80bd1f5a02b495a80c301725ec4aff97950c0e544c06d40bd944a111c50c4081800e016c35c801d00c2290c6a580bd00020d5413e82772a465e5412289050daa153c28b81d1075e409c04080ad256a02fca8980cf1dde036e2568a748103018402d86b9003a00041aa95232f2a091436a8fad09a21414c2480cf1dde288c5078a252d122832030c2450682241400e805b0d72001c04080610c9e3b8485d913f145e361c06d9091153e18b41aa40db920a12b419c890e80c3007402d86b90c160184059d71d0f9d018602d86b9003a182c13e8081120a001c0598d4b01b600b408b80f10e0e02b406080c3282212c4baa860700c103c630583412aaa091430380b481b71ae4305827d00021b542a785172966)))) (q (q (ReplayFast.packedGroup 6 0x4a1466c80c701a24d8c2de81cf0072023c01e834d096a1f2a01ec00f000650440638253000e00040058261250a33649b185bd0daa03440e78039011e09e43fd86b906a2606c1b68585006100e64ae873302da4b3cc0d40038016003c001885d1301000e00189050016003ca0e80070682193c1aa811b2f5e0a548e38cd901824d8caea85bd05c6007458b875e80070004005800f000e1b541aa84b52f5e01f414a91c719b203049b195d50b7a485c00184d32aaa106c904400b801e50740038001293e096c14a80c701820c5c01c800b15a2257a005c001000e527c12d800b260a051c4e7400b8002001ca4f85e711da002a01cc0010daa001ca4f825b052a031c4c98354801f003c00380010daa0d6401c82d5007a01441a6827304f60ddc1bd864f077a05b40d4949f00824b242fa957700520fa41f1806d293604047f993390dee332c19e809480db14f43df848508fe03ec1914041a88212fa01ec039001e001c00086d50126010425a97af007a25542fa948d1a2e003c00086d50082024c01e8955008a5ebc25a8039003625ec04d82d305ed00f600780412f5e024c01c8001298a001c36a980d11e201b4305808100ee0bec05480a30f2a05b401e4081af5e324417b80a9259225a43ca406daf5e01b44d78077a5920c543dd406daf5e324417b80af25922742020c00100720d3c00780070daa527c29e80410c9e01b403b9327046e157c17b949b02020becb6e80a3099647f46078ff321c24d8a03bc0010daa003c003853d010200e6007800700021b541a0803900a20d341bb837b077a05b40d4949f0a7a2334989855906e2180c30280bb01924a74293868f199611a42448bbb22b500e6003980d00ee00e400740778126003c05a80ad00ee184400140778682526c78a8076815b024c0038001016a003c47897af05a212d408d86d50caa1184001860b08361ae4b2280ad26165cec26840ad86820dcc05683da816b024c000800f000e1b54a4f980d0a7a04d40a389bb0bd2179cbc7806d0062487cb8280bb018e1a3c94e855f1f6a180429a95750cb5024e0078093007300e41a740039a96241408d97051a26243c5a58003110a19e456b82eb003902b66a589050d7a2c9c1004093800e000436a837100f9003e007800106aa09e49c780070daa193c04983e907c632c404bd7950b69024ec06835504e609e4043c05500cf00c403387fa803b31f46198c67003a292a007c06906aa09840078007301a023a007c3550002001c00782b525ba262a007c001000e0d540439691001d023e3508ca8801f0004122800f06aa0d040038087011e14043d4408792ba019c3994069939e001a033c6d5303605b40e783bf06f9015605d80c7068a5c8a012c05513f9002e003853d000201a4a4f400780021b54003800b27da23a438483b72bc651741be828f11da0de41a68087021e00c40298045024e008ca9992210d765d243118484804718a4b5b401dac862b92005c00700021b5400e84b50016008c028834d029226a40ac81a9004a178caf99595077e0ef4004862300ce024c2dc812681271cc42434067896a20f424281268047002c00e800700021b5401180670522024c9a4813d00021b54003801d0016008c043806701264d2408d8341120a32dc0d08c0b00861704529826706724342049c4b50bd65f1ca824067804600040058007003a5ebc36a809300ce025c17b82fb0152028c0a48345021a04ca04bc0010daa001c00e97af0016008c0498067068204ac9858ff129363e0c1be9523019a0e946cc8905196e052a049c4b52f8e485409740238002002c003801d02361b540118087069e36641b4805f00c232dc0da8c0b14a61bb44338339274a1ecc3f5949907ea330a02fc5eb2f9e167419240238002002c003801d2f5e046c36a802300be019c0438093074a018465b8ac31816294c19c813881271b541be80e101a202fc08e40878bc601d62e7860e80bf0004011800b000e007436a85eb0d0a04bca6d85cf13524d54b9b804b07ae0bf4192832b074a017c030c9f31779017e00e8245286a329c09c40238002002c003801d2f5e046c36a890506825c140118a6300bd008e165923f00c1002e00e800700021b540058051069a05240d4811124f9002e003801d2f5e000436a802300160d3c4c080390cfa182c03386b905ee025c17d810d014600f61be83bd068900e6122864f15b601d2005c0230002001c00e97af096a1b5401c9171052a33648e380c101a20354ac7870301c24ec44c185c906f25f1c98895d50016193c4aa805301c5002e305800b0d72169a005c60b0bee0d042598f83019a00f42628037012653b40c08869010e43040058270812724144e98a4a810f53b40c0886921820a8c3918f011e3e3c2c7968751265500f67c184d7007a180420d8fe9061a311201cc3410046001c00e97af00720b4409581192616526c308841b2e76135a01cc0230002001c00e97af096a1b54be38b75242a1aec2f281188047001c00e97af004600e414a981f018202ba01cc0010046001c00e97af0daa00e403389ae8037343c32784890035019e96482d300c301841be403980020d3c00384b50daa019c17e82fb062a4cbc99c83450186260c01c807d8bca173cba64067800e12d400086d5261642bc057804b018626a44c185e50073343c327848900f9) (q (ReplayFast.packedGroup 6 0x14c8f081a080a701c4029405792f220dc34a833908dd014600086d50006002c00e8013005e24141bf964b04ee09f4325852d0f9e153467f80bb128a5e8c03c81a3008b046c012402f8ad656fa009c01d0016000400186d5005e5254139827b04f204fc09687e3008a004c14880092f9e0b4c0288b39287e5b22028c91f075d004e0009495025a09e4139837f0daa0ddca6d83bd259250fc3e288d3002501160018001005e525409f801d04f6002c13987e3025a046c1bf81650daa195c022829100125f3ca6186230d76145c296802100a21cc42404053895a249c6568ffb1ac101466a58d9900c25f9c0288861168634ec9268cbe808b000c000802f292a04b409f801d04f209cc005837f0daa0ddcaca83bd06ea4b24029943f0089014e0018001005e525409f86d506fe0ddc096800b2b2a0dd40c483bd003a09ec32b826102ca19dc30f86250c4e145c01084810e6201fc028c0611a25011609687c500260fa4a95402f8002000c00e800b0daa01140288011027e04b409d802f2609014600e804500120004005829122e20a3c00186d52986188c31486bb0a5a18bca4a811b027648546ce93050fc6253c32597551a96241429297e72a26344c6c54045803a002c00180010daa004409f813b0096011490a404bac964c4a022c00b0002000c1bf86d506ee00741f489390dee54c2017c5e3000e1822012c9a12fce515c363897e80170004001837f23aa000400186d500160094327801d250a094c0049411250e031c06a81610f6a260c59c402580160004001837f02ca1b5400e928504ee504413e928719b2031c06a81610e061abc3ca85c90a961aea005c0030016193c000837f22a9002e00086d500060dfc1bd8011031204ecb05800b003a09dc52f915504ee000436a86030caa181c414848101760324b8e852680170004001837f29a60d0436a837b0022062409d813f02ca582c0e58377077a007413b9401000e297c0058ccb265a121495d83db16362de45df8bbb0d7a20ea005c003002204ec000837f0daa582c00e827714be04fc00394d306ee0ef4a00826106f606240b281cb0c06195435d8481000a0084398800a803b0004bc0800280230004a4a8002801f1e54414400b9a960d04482800b00ba03e4102840106721b0453d8b9b0cf24e942888df08017241468940078c0a145a002d6910ca1000e00180012bc24fb4af183b7000e1b54005810f000a004427a8b2902920d34025800f063a0db43d8801d039a52342de88f8803b02fc1a282fc801f002c00180012bc6043c00393ed000a13d40a4805300960114594834d0daa0edc1be951f043652342a285bd0bc654cc02b96050c62187c241844105f90016af095e3076e1b54a0e837d2a3e52342de95330642199c00285bb0d1d002e000800327da001caf195e1076e1b541aa825500160df4a0e831d099e004416682790eda5bec018400babc2578c1db86d52a3e044c2a285bd2a66581413c96af19c20012001c00b0002001c001828f001e007413c88cf269200941a686d5005e26a40a481592c2100be1478291099e50fc476401d801e000400380030016009402894c5069e0db400e806d051e0a44495802f06450076000834f06d2531414782910daa0b4cbe4868510020c9402f949d0c7e0c8c04e8656801f002c00180070002003ca468635218d003e00080070006002c0128051001e45c44788a630039003e0008341001645c40128003051e001c267949f11da003c31182450116022417188e1116a245c19c847280a31b542f18ebf1352173c13e860e804b0004001800b051e001c012835106aa0db413c805b125616f4028405b801600041aa8351048a00241b6808b00e50146147892b0ff620142e381ce804b0094034800b0006001c0008051291a16f4539836d11f1014603480250006002c8b88a6306aa5e5c02840258002002c00180072c964e3c2a28549120a45c40e886331a960d5439c80c50176090c0448fad095a2372005c00b0006000402d8025069a06a4aca40258016009413c8003000e0004033845100ea52342de92dd119101d6003800300020094005827304f2133c04340678002001c0018025001609cc13c827b007a091413084cf0cae42ecc068fd71b0e2a7c03382650a11016e00380030016009413984cf00d2015447640258016001c0018025007a50b4bcb800f301a00f4028c1d10039009600380030016003c00086d504fa178c3b389a90116022405d80c52d2225141218fad118a220445988cb274622d2007c0010daa3afc29e9313028e0092005c00100a20d3c1aa800f10ba002c0018007007a015c02d804905ee01d4003845100021b5454885cf0d1a4ce4240407588a258440a4806d80960bea02dc6d525920b4c1be80c101a203540b68b3b25dd015e122949b0cae42ecaba8a2e80a3001c0008051291a16f4909934d276501460038003001600f41aa88f1001e5ebc168801d9a963664482884b102a140453583db003a5c5c5a5404180ae527201ec5eb0d0a2a42007c0010006001ca4f85ef001e422c43794c51251003e00080070006527c2f7853d0ed6002c26786d511120d540a388ed01764b7419f929d0072195c993800e8073022402d400f8a022472005c0070002000c75f85e30daa01d41aa4003800e000436a800f0016000c13082532822) (ReplayFast.packedGroup 6 0x2be425681d30c9e098428d88a307322992029d30b09ee07ea028c00b0002000c91e86d50ff6019403d802b010623ba027c00b04e609e4001945b0d0500e67348deb0cba2aaa00dc0030002002c008864f247a1b5449c9797003650a4adf8313036606ec4e080e7291a0e8c25f8c81134e092400ec0ff0911006e00080030016004400cd79700270c4c136804d14b1004691e86d52cf609ec13b85e5000a25ac35d8131022a0df408b83bf2c25002e00086d500060d5400595e303da4fb40f895e1247a23a40088143057e23fc1f183e9028204c41a782fd01d24cbc3278b3880234fb4164834311fd002e00e800b0002000c36a8011002627641ae80590ba202ac18a81f72672167c63940138006004400c864f003a002c0008355271a0d3c36a8d11002659bc0f882fd265e026c59c83e90035004e00086d50d7652342a580508023006400e800b00060d5408d938d0072004c2ea805b1a9612b4371885110ae1f94410871300224ed42ad855728a21a8c027969b02121292027c8271ba637646ea8dd7291e03b201cc35d0ba20c541a293392a4e31ca009c0010daa006400e800306aa046c9c6805b1a9612b437188510fca115c008cd6d00260ce4008401d8006002c00c800106aa0504098938d0daa531432784bf0d7600740e3948d0a960b04bea8d1100a10076001800106aa04c40a0800b298a12fc00c864f00720d0c3fd82c10ba226aa00cc00b000600041aa814102624e3491e86d50c32307c3e6943d0d760fc41f1852d0062195430584770032007460580531476294455384570fca201c0274053a84e2a245088e151db6565a027c3991ab2197469640459422382c6e289491c4900760008003001618641aa81410262307ca1e86d50f9a0f8c0188019271a195423d84770c161aec29683f102361c5400e84ad1ada004c19582f7283a0dcc1cc8228803317cc16082fb2ea60bda009d0cf07323b9a008c3990121002e005800306aa4e341a080130c9e004400c8045206644fa022c5d50b16046c371885110ae20443f2882710421c4c03884ad18d235dc25e8c23164a27742fc8db9276a011200cc0110026193c000834100060d5408d938d0daa1aeca46852d0a96014489f8ee107e240cc38a8c232dee0cd419880188023002c0098003271a36641aa811b1a9600442ea8053149a29b4433884b13d21fac40a805f009e099c090945118f9017e0fa8c0680b729b407b893480a71b8c428885710421c4c41387e51022352c256819918d235dc6118b2513ba4ed4a288db90bf2011636280ec8023000c00980010daa1aec296800b1a964e346cc8355023600bc5268010802700041a0800b00060d540a0813102364e3491e86d5008a545c45287950a5a15140098a4d18160b740218a532fce0ce4544953f1c29004e37188510fca046c0388012808b00040018355028204c491e80452a2e1e52022c60b000600049c6800b0daa1aec2968d4b06aa046c91e802f149a5f9c5448e151c4e38846e28e25047219e41c3400b800600041aa814102624e3491e86d50016545c25f86bb291a20a42a580450c9e014421a8f050a3e0e14a0e86f711c901460008003247a0d540a086d5005601ea009c013095901160018001271a48f4005835502620504a8b84bf291a1b5435d852d0682046c1a7974d21ae182c1f8842f08ee11b40228a4d08860bfc1b6941d16a201443748ed51d2e3b7c2b68d4280a3294ca138339142244e2022d0d72e9a11dc1f88715184612b400ec6e91dba3b9c69c400b80020d040018355028248f4005864f003a000c000938d001636641aa81410262046c36a84bf0d7614b40288a4d133e004653680110089014600086d500060d540988141097e4e34017c6e310a21f9408d8457184612b43748a9a801700041a0802f0686000c1aa81410262046c9c686d50bca5a44ba683630c163554217852d283a002c526899f21ae0bfc022d7e717b1002e0008341005e0d0c00183550262179430581412d223554a0e938d06c614b436a974d085e48f486b974d07e217941a0811b0e2a0bfc3718a2d17a208e4005402f800600041aa814102624e3491e86d5005e193c01c84bf003b031400e40398002000c91e938d06aa0504098834f0daa1aec28b854f00f60fa4242847f01f64c42017c5e5197900965e68bff180e246c5ec401d811a02ec06380c929464a7401c401388ae308a005c85b0f6621443f284571871000e00086d500060dfc00593ed076e578c1a783512a4257841bb81c904a604ec46c941c80235f9c4258e21248e319a005c00100060dfc005801118f2133c00988b1069e5e8c00496ca8027000c0058011000231e40b4828f06fe004c00e977f04fd004e000800b0006004463c837f2c965e0400487392f465b2a008c00b0002000c00e8013002252541398279025a015446c4011803a002c000800300220a3c0128939260a00543eb4025803a00448b8800100160a3c36a8003002600bc482964b04fa136c319852d128a0114a4a401180a2000436a8003001600741a0826106fe0ddcaca94db2456009400881891996241458d81a10f4e2cc41f940258002000c1bf86d500160144a6d801d002600bc482964b0a5a1f3c4a292c30049014600086d50006002c00e8013005e09841bf80510022046c09d93051e32565453181890682))) (q (ReplayFast.packedGroup 6 0xae001800b00023384a4696af0b7a0504332936324260dac1a8401b8006000491e80052a2e08ec005800f003600ac0a0834d0bb900ae0008003247a1b5400280170036002c11d9517001e24e441e815f04c200ac189945d0376270402189a7044e092407f80c109121204a0094c314c600f41be8c0b074a080a021c001000648f400d80050626517400586d5002e08eca8b800f04c200ac78c930514c60df41d2803d181640cc09c403d895a5b1c463401b80021b540018005002e002c11d923d2a2e003c015834106aa046c0a087c111b20a3cbf488732b8a04a432b847506e6110c87a86a8801f1b54b3d964b0bc6003c3e7828f06aa5fa443995c50252192c370825e802f4e3410e95be800b0004001923d2a2e0012008d64b0bc6183ca0694f2800b001400880138002002c00186d5002e04c42a4804b06a90046000800b000a133c0018011002605043e0815310f20a3c2968043007a2a4433b91e72fd2098400d4043851e133c36a86af14123174307402b9526293200ec6250c6e029200dcd4b1b3200ac4068d1300ad001600086d50006004491e800b0036046c09881410f8221e428b852d0b62153c81383e9003a0d3413f97cd000a00246a5804530961494a898042808b352c314802325761494021c4dd2fce12b4022401d80021b54005902700060044098851702365f3c6a5802f0c1e293402e8a550086047c085401b8002002c00186d506aa004c00b804b022e5d82009c00300260d5200cc6250c6e1212008c145271a087400c400b8002000c91e86d50016004400d93ed076e578c3ff95e111d206f4a0e825512ba0ddc3da8143069a5df401883e90c9e014c59c401b80160004001923d0daa006c0278131003a09cca8b81530f6a0e2a00ec00b009e0d34001814102620074000923d0daa4c14989837724f60efc2a2928100a24c2c27b81f680a300740058003009e05041a6930500220514327826106a6037a027c003003600440058001247a013c13980ab277a07e41098249018203f41699484809f0004001801d0c9e0044005923d0daa24e41a09797285a06ac02780510a8a011c06880d3077e171c19340518daa153c89f9115010a0c0402880d101a60efc2e1832680a33f5c2a783592c2605cc2cd8783205646c48d1810709ca083c0298f4711460394954404faf2e1b54adf826d009a4c1402880d101a6013a028d5db2c250076001801b0016000491e971d00a204c400e40518036000c000800b04f60d0436a923d06a2014402f80532c26045c08981bf0d76180c302979d03de00041ac884d227e0da41e1405f81a250440134051800600041a8800b00365c7413b967b002248f436a848d12ba1abc3ca800f0caa52cc35d920b0a420144a08836919b203447ad40518a421b5409b80d1009f0efc347837d17320852015cd771842308c48d89dc804f1b540ad401b8002000c91e800b0036009c36a802b04e60d340089517009e054c2a58b3724fa2d24070404f8006009c0a2800b005609cc00d80010daa34441a681410c9e48f4a8b815300a20fa435c927d03a6013c628806100bd018e1cc82b080bf04c452081f701fe0644052404f9fe22ce2015c01b0006009c0a280010daa34440a0811b0c9e0044005826100be28ac01540359fae3d1c836902b114600d409140278016009c13982790002006c3278011000648f4a8b80631b364914027805080c7000c000923d2a2e002c013827304f2006c32786d500621ed41f494b300c65abc0418b3880c7000c000923d2a2e009c00582730daa1ed413c803107d2006c327826d00c34c2c59c4047a502584a015ca4d140d009e00580010daa006c008893903561ae4bcb8003247a0c4c009948d037656fc02981b301cd006e0058001000648f400d81312a2e00761a6827704f61b544ae85592f9a5dd400e401b80060004005827b04ee1b54b3d923d0626006c0db811702261aec0138047005602c2023c6d503f60924015c0c128220df437c9212804f002c00086d5000659ec13d827700360c4c08b86bb0c0a180c91e81b7138200b4089821d0056149440f88a30f85007607080ee8037004ca14800e8023002c0008003247a1b5400893ed076e578c3ff95e111d20b240de83430f6a25743a981530c9e49ac02381fb189a092400d809d08b1006e6268249003a3202008c0010006002c008923d0daa006c0988141069a009ca8b806104e602ac4e587b51981018636a93050e1e015637b8376804f000c00d8141028a04c4000800b0022193c36a8d11004e017c02a820a80bf002c00086d512724c4c2a2805e804f009c02a800b004e09cc001801b0282051409880010022193c25f8050804f0004001800b0022006c0a0813112723c6413f80271aa9006e00080030016004491e86d50036545c02c97d5070a095493581bf00c5016691e86d500b24ef4055826d03f206dc08b82490d76258c07e80ff10f631ca02cd5170daa5e5c13680a1009a4c1438786f700de0df410d821480370004001800b247a006c02a8059041606fc10a88de80bf002c0008003247a1b540aa807a80b30004001800b0022006c0278d9904e609e43278261247a545c02886b90baa17c425f81b3219a584c0298059133e101401c81d314a21c84626824903de03fc25480cb00b70e646964039901a27a4403803880b3) (q (ReplayFast.packedGroup 6 0x6400680090daa0edc91e830b2bc60d540f88024801b2ce432b8629090254cc27985c8800f578c0de88e3076e4fb40a183b12f9e0c9481384f92d821ef447f81b919c900160008003247a545c00180050016000436a800701560034098814110f200444ec835d0ba2003c0fb8315068a338452b4011826209cc0a987b5204e59da007c0ab13b20d742e881f7062a4ce42998c730b3e3672006c0050006001c0558001247a1b541aa938f277a07e41398213049203046c780fd2922045ca4280592e89001e001800100161b5400384cf002600340a087c102a621e4147800f12ba0d3402a8a90801f14b4000800b051e000c0028013028233840a2811b068248f436a94c710e60104548955b26c621d4a918455074a0efcba6935529361bec1f894bf098a0dcc0818227001e267c05b400f8dc61c5442d87b3187100360038013001600042678003000a48f436a835106aa25740068545291a5abc2de85bf19c25384ae187ad242659c41b582490e0603fc00e400d8daa09b4023804d077e05bc0084007800a002c0008003247a1b54003800d026205043e088d910f20a3c93d834d298e21cc28f887525220532006c001000648f41aa800d26164c3c0fd400d8002000c91e80050daa001c00b835500160f7c46f800f127200341a8801506d245c498296c900461c0c53197a5014e59c4c03821909a100560008003247a001436a8007002e0d5400583df11be003c49c800d08c20d041ac837d077e0ef4b098137003608cc2cd8783002a133200dd40103aa093c0ee801f1f4a3d1c7eb911521ee44fc01d82a10ee100561f882610682184c0ea822b065e067429d801f002a40cc89a91311f163c9425b9138802b1b8c42888110bfe2774256400dab56057a003c003000a00040058613247a1b541ac8007023604c40a281410f8221e428b852d0b6248544ac902707d23c1c6a58015069a09fcbe695230012133426a9849014205cc0199209001a28e4bf384ad0499003678f910122123ff4889846500190056000800b0006001c0a28131028221e490a90270daa1f0428b8005247a0d3c00a930b262203ec268401580060014003813102820514005800110f216c44ac86d50f8232f46cc8d4b242a0fa428b811b1672195c2408505005e293481993a514a9001e0008003247a1b541aa83df000e5e5c1368047009a0efc008d30506f9001e0018001247a00141ef83550016075436a8359043a592ca919795000e00b408b91d303f2313498c8471096213343038034800f548c10e923d008e1abc0039849204e1332002c001000648f4a8b8011000a000c00a81310056000436a80110016000c0028015028204c443c854b139648f43e088d904e60a3cc1d802100364c2c012d32f05f90086067945d0446034c25585a4803700040058003000a004400a81310282236414786d506fa0e9491e81450032344443c854b024e118413987c12fd20ae4156983b0a5a162c012801b0042027ca0380b28043051401b802080373134255801a804b3664085802506e60cac44e40218dc6214440887e5104e00841958373163606bc1584021823601c425684571ada433c04c8c9b292e101c9b3401b9b32089c9a191ff0b4a0dcc2d58b1b060a018c03540198d2210a200ac0010016000c36a835502ea09e43e285eb1b3500460008003247a545c00a800b000600643e08001000a00442678153051e2a4433b89cb069a60ec6a597e9055a050409888790a5a046c36a9269003629b46868a9d154e1764abc805a8037344c371885110ae1f94413871308ae35b40be869280330004001800b000a00549348011099e48f41aa827904e600c43f9854902da5844981862b2f2a0404292881e802359ec13d8010802b00140058001000648f436a8019002a00a405d80c928b650f401081b3253a149c35d8127171e18842404019800a002c0008003247a1b5400d826104f609cc01e8019023604c43e0834d1a22054cbe68045204e0fa400486572f9e12040138033017e1a72019c173086e5bb2013c8af09be009c6168a5112e1009e13287e880330004001923d007a001400d827904f6002c36a8351008600b4983815f003200cc013836900121c0c59c8b8f017213c2013c02703ba014c4898b8f01fe5cd2019c0010006002c002801b007a48f4021827b260e00b40af801906a209cc36a803305220da431180092e821c0c35d84810db6474a019c005003609ec01e8001000648f40219307005a057c0058019007e352c0138d9904e609e413086d52c26069408b945d11ca1aec1de92c90baa0124124929d1dde00cc52880391565012604f973523fe0be201fc27b0016000436a85eb14c649ac01f935480330d4413c827b247a1a2c3468049003202fc94e8912803309ec98380d72c265cd408b9301003101263128629022e009cb094043800600041a8800504e609e413d800b247a1b543e2887900621ed41f4804500862e64a95836918861c0a021c68b008501161f48943012d010e32b804704da02fc9858124807b001400d827304f2000c0a2868280370004002800b000648f436a834f271a0d5409881410f8221e428b85b10a9e1f3481383e900362e64a95829106d25f3c3dd870301720d1417b401b8d161a3434296f300922ce432b84812672149c07a82f4800b000c002823b0036) (ReplayFast.packedGroup 1 0x21b54001923d001600149f683b72bc61ffc47195e1037a001cbbe82bf0ea61f1443c89290fe60a341f483e311ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40760 : (runProg 6 (evenMask 217) (s40760,get4 s40760 0) p40760).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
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
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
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
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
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
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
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
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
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
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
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
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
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
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h44 h46 h52 h54 h64 h84 h89 h90 h94 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u96 := (R u32 Z1606 32)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have good : Claims4 f s40760 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3754,(R Z7238 u28 28),(R u1 Z5 1)⟩,⟨(R u7 Z710 7),(R Z4703 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1730,(R (R Z5184 u84 84) u120 120),Z1730,Z1730⟩,⟨Z2589,(R Z5759 u124 124),Z2589,Z2589⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3976,Z7423,(R u7 (R u1 Z195 1) 7)⟩,⟨Z917,(R Z4861 u112 112),Z917,Z917⟩,⟨(R Z1866 u108 108),(R Z5293 u112 112),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2850 u63 63),(R (R Z5866 u120 120) u124 124),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z370 71),Z4208,(R (R Z7663 u44 44) u108 108),(R u71 Z370 71)⟩,⟨(R u7 Z1132 7),Z4968,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),(R Z5500 u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 Z3257 127),(R (R Z6775 u44 44) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z551,Z4557,(R Z7817 u52 52),Z551⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R Z5065 u84 84),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R Z2237 u108 108),(R Z5665 u112 112),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3522,Z6976,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3789,(R (R Z7279 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R u71 Z748 71),Z4747,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1753,Z5224,Z1753,Z1753⟩,⟨Z2642,(R Z5781 u124 124),Z2642,Z2642⟩⟩,⟨⟨Z288,Z4028,Z7463,Z288⟩,⟨Z976,(R (R Z4886 u112 112) u120 120),Z976,Z976⟩,⟨Z1905,Z5423,Z1905,Z1905⟩,⟨(R u57 Z2939 57),(R (R Z6333 u44 44) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z458,Z4329,(R Z7696 u28 28),Z458⟩,⟨(R u71 Z1171 71),Z4997,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2057,Z5534,Z2057,Z2057⟩,⟨Z3357,(R Z6827 u52 52),Z3357,Z3357⟩⟩,⟨⟨(R Z597 u108 108),(R Z4584 u124 124),(R (R Z7837 u44 44) u108 108),(R Z597 u108 108)⟩,⟨(R u62 (R u32 Z1516 32) 62),(R Z5104 u84 84),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5684 u120 120),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3596,(R Z7029 u52 52),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3832,Z7325,(R u1 Z44 1)⟩,⟨Z795,Z4776,Z795,Z795⟩,⟨Z1787,Z5253,Z1787,Z1787⟩,⟨Z2661,(R Z5809 u124 124),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z321 71),Z4080,Z7494,(R u71 Z321 71)⟩,⟨Z1056,(R Z4913 u84 84),Z1056,Z1056⟩,⟨(R (R Z1949 u46 46) u54 54),Z5458,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6517 u44 44) u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u90 Z483 90),Z4403,(R (R Z7729 u44 44) u108 108),(R u90 Z483 90)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z5018 u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R u121 Z2117 121),Z5555,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3422,(R (R Z6874 u44 44) u108 108),Z3422,Z3422⟩⟩,⟨⟨Z635,(R Z4642 u124 124),Z635,Z635⟩,⟨(R Z1600 u96 96),(R (R Z5136 u84 84) u124 124),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u127 Z2441 127),Z5713,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3645,(R Z7126 u52 52),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3873,(R (R Z7379 u44 44) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨Z864,Z4816,Z864,Z864⟩,⟨Z1818,Z5271,Z1818,Z1818⟩,⟨(R Z2743 u54 54),(R (R Z5835 u120 120) u124 124),(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4124 u84 84),(R Z7578 u28 28),(R u7 Z338 7)⟩,⟨Z1087,Z4933,Z1087,Z1087⟩,⟨(R u7 Z1987 7),(R Z5478 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z6695 u44 44) u52 52) u108 108),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z522,Z4495,(R (R Z7778 u44 44) u108 108),Z522⟩,⟨Z1360,Z5042,Z1360,Z1360⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z5577,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3458,(R Z6915 u52 52),Z3458,Z3458⟩⟩,⟨⟨Z663,(R (R Z4668 u112 112) u124 124),Z663,Z663⟩,⟨(R u65 Z1694 65),(R (R Z5162 u84 84) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2522 57),(R (R Z5735 u112 112) u120 120),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3696,Z7187,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3760,(R (R (R Z7253 u28 28) u44 44) u108 108),(R u1 Z14 1)⟩,⟨(R u7 Z719 7),(R (R Z4722 u120 120) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1735,(R (R (R Z5190 u84 84) u120 120) u124 124),Z1735,Z1735⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z5765 u120 120),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3990,Z7437,(R u71 (R u65 Z221 65) 71)⟩,⟨Z938,(R Z4866 u124 124),Z938,Z938⟩,⟨(R Z1870 u108 108),Z5298,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u127 Z2866 127),Z6041,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4218,(R (R Z7669 u44 44) u108 108),(R u1 Z392 1)⟩,⟨(R u7 Z1141 7),(R Z4972 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2035,(R (R Z5506 u120 120) u124 124),Z2035,Z2035⟩,⟨Z3319,(R Z6783 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z574,(R Z4563 u112 112),(R Z7821 u52 52),Z574⟩,⟨Z1469,(R (R Z5070 u84 84) u120 120),Z1469,Z1469⟩,⟨Z2241,(R Z5669 u120 120),Z2241,Z2241⟩,⟨Z3530,Z6986,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3805,(R (R Z7287 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z762,(R Z4753 u84 84),Z762,Z762⟩,⟨Z1757,(R Z5228 u112 112),Z1757,Z1757⟩,⟨Z2646,(R Z5789 u112 112),Z2646,Z2646⟩⟩,⟨⟨Z292,Z4036,(R (R Z7470 u44 44) u108 108),Z292⟩,⟨(R (R Z994 u28 28) u52 52),(R Z4891 u120 120),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1919,Z5427,Z1919,Z1919⟩,⟨(R u57 Z2943 57),Z6405,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z466 u26 26),Z4338,(R (R Z7708 u44 44) u108 108),(R Z466 u26 26)⟩,⟨Z1177,Z5002,Z1177,Z1177⟩,⟨(R (R Z2081 u112 112) u120 120),Z5538,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z3376,(R (R (R Z6844 u28 28) u44 44) u108 108),Z3376,Z3376⟩⟩,⟨⟨Z605,Z4603,(R (R Z7843 u44 44) u108 108),Z605⟩,⟨(R u32 Z1555 32),(R (R Z5108 u84 84) u112 112),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2347 u125 125),(R (R Z5690 u112 112) u120 120),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3614,(R (R Z7049 u44 44) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3840,(R (R Z7339 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z4781 u120 120),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1793,Z5258,Z1793,Z1793⟩,⟨Z2665,(R Z5818 u112 112),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z326 71),Z4090,(R (R Z7508 u44 44) u108 108),(R u71 Z326 71)⟩,⟨Z1067,(R (R Z4918 u84 84) u120 120),Z1067,Z1067⟩,⟨Z1957,Z5464,Z1957,Z1957⟩,⟨(R u57 Z3022 57),(R Z6527 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z488,Z4470,(R (R (R Z7750 u28 28) u44 44) u108 108),Z488⟩,⟨(R u57 Z1248 57),Z5025,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2125 121),Z5561,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3428,(R (R Z6880 u44 44) u108 108),Z3428,Z3428⟩⟩,⟨⟨Z644,(R Z4651 u112 112),Z644,Z644⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z5144 u84 84),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨(R Z2449 u112 112),(R Z5718 u112 112),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3656,Z7147,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z141,Z3877,(R (R Z7388 u44 44) u108 108),Z141⟩,⟨Z880,(R Z4824 u124 124),Z880,Z880⟩,⟨Z1831,Z5277,Z1831,Z1831⟩,⟨Z2761,(R (R Z5841 u112 112) u124 124),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z342 7),(R Z4150 u84 84),(R (R (R Z7593 u28 28) u44 44) u108 108),(R u7 Z342 7)⟩,⟨(R Z1101 u54 54),Z4954,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u7 Z1995 7),Z5484,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6726,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z529,(R Z4503 u120 120),(R (R Z7793 u44 44) u108 108),Z529⟩,⟨Z1372,Z5047,Z1372,Z1372⟩,⟨Z2189,(R Z5582 u124 124),Z2189,Z2189⟩,⟨Z3489,Z6927,Z3489,Z3489⟩⟩,⟨⟨(R Z676 u46 46),Z4679,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u65 Z1701 65),(R Z5168 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2542 121),(R Z5740 u120 120),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3712,Z7195,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3776,(R Z7263 u52 52),(R u1 Z18 1)⟩,⟨(R u7 Z725 7),Z4736,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1741,Z5213,Z1741,Z1741⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z5770 u112 112),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨Z247,Z4008,Z7443,Z247⟩,⟨Z961,(R Z4876 u112 112),Z961,Z961⟩,⟨Z1885,Z5303,Z1885,Z1885⟩,⟨Z2888,Z6127,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z422 65),Z4237,(R Z7680 u52 52),(R u65 Z422 65)⟩,⟨(R u7 Z1148 7),(R Z4976 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2044,(R Z5525 u112 112),Z2044,Z2044⟩,⟨Z3333,Z6798,Z3333,Z3333⟩⟩,⟨⟨Z583,Z4571,(R Z7825 u52 52),Z583⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z5093 u84 84),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨(R Z2316 u46 46),Z5674,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3572,(R Z6996 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3821,Z7296,(R u65 Z34 65)⟩,⟨Z771,(R Z4762 u84 84),Z771,Z771⟩,⟨Z1761,(R Z5232 u120 120),Z1761,Z1761⟩,⟨Z2651,(R Z5794 u124 124),Z2651,Z2651⟩⟩,⟨⟨Z296,(R Z4050 u84 84),(R (R Z7475 u44 44) u108 108),Z296⟩,⟨Z1038,(R Z4899 u124 124),Z1038,Z1038⟩,⟨Z1923,Z5448,Z1923,Z1923⟩,⟨(R u57 Z2947 57),(R Z6441 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u90 Z472 90),Z4353,(R (R Z7714 u44 44) u108 108),(R u90 Z472 90)⟩,⟨(R u32 Z1193 32),Z5008,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u57 Z2089 57),(R Z5544 u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3384,Z6858,Z3384,Z3384⟩⟩,⟨⟨Z620,(R Z4616 u124 124),(R (R (R Z7849 u44 44) u52 52) u108 108),Z620⟩,⟨Z1564,(R (R Z5112 u84 84) u120 120),Z1564,Z1564⟩,⟨Z2405,(R Z5695 u120 120),Z2405,Z2405⟩,⟨Z3618,Z7075,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,(R (R Z7349 u44 44) u108 108),(R u65 Z69 65)⟩,⟨(R u1 Z823 1),Z4803,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1799,Z5262,Z1799,Z1799⟩,⟨(R (R Z2715 u84 84) u120 120),Z5823,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4102,(R (R Z7518 u44 44) u108 108),(R u71 Z330 71)⟩,⟨Z1074,Z4925,Z1074,Z1074⟩,⟨(R Z1973 u118 118),Z5469,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R Z6587 u44 44) u108 108),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z499,Z4478,(R Z7762 u28 28),Z499⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5032,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2136,(R Z5566 u112 112),Z2136,Z2136⟩,⟨Z3441,Z6896,Z3441,Z3441⟩⟩,⟨⟨Z650,(R Z4657 u112 112),Z650,Z650⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R Z5150 u84 84) u112 112),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5723 u124 124),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3672,Z7157,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z164,Z3895,Z7398,Z164⟩,⟨(R Z889 u26 26),Z4843,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1850,(R Z5283 u124 124),Z1850,Z1850⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z5847 u112 112) u120 120),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4170 u84 84),Z7613,(R u71 Z362 71)⟩,⟨Z1108,Z4958,Z1108,Z1108⟩,⟨(R u71 Z2010 71),(R Z5490 u112 112),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u128 (R u127 Z3243 127) 128),(R Z6746 u52 52),(R u128 (R u127 Z3243 127) 128),(R u128 (R u127 Z3243 127) 128)⟩⟩,⟨⟨Z540,(R Z4527 u112 112),(R Z7801 u52 52),Z540⟩,⟨Z1384,(R Z5052 u124 124),Z1384,Z1384⟩,⟨(R Z2210 u44 44),Z5655,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3505,Z6939,Z3505,Z3505⟩⟩,⟨⟨Z683,(R Z4685 u124 124),Z683,Z683⟩,⟨Z1712,(R (R Z5173 u84 84) u112 112),Z1712,Z1712⟩,⟨(R u121 Z2550 121),(R Z5745 u124 124),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3719,Z7201,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3783,Z7273,(R u65 Z22 65)⟩,⟨(R u71 Z740 71),Z4742,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1749,Z5218,Z1749,Z1749⟩,⟨(R Z2634 u52 52),Z5775,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z270,Z4020,Z7454,Z270⟩,⟨(R Z968 u84 84),(R Z4881 u124 124),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1899,(R (R Z5310 u120 120) u124 124),Z1899,Z1899⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6271,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z436 u89 89),(R Z4245 u124 124),(R Z7688 u28 28),(R Z436 u89 89)⟩,⟨(R u71 Z1163 71),Z4993,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2050,(R Z5529 u120 120),Z2050,Z2050⟩,⟨Z3341,Z6811,Z3341,Z3341⟩⟩,⟨⟨Z593,(R Z4578 u120 120),(R Z7832 u52 52),Z593⟩,⟨(R u62 (R u32 Z1504 32) 62),(R Z5098 u84 84),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨Z2332,(R Z5680 u112 112),Z2332,Z2332⟩,⟨Z3589,(R (R Z7018 u44 44) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3828,(R (R Z7303 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u32 Z777 32),Z4770,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1765,Z5249,Z1765,Z1765⟩,⟨Z2657,(R (R Z5800 u112 112) u124 124),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z317 7),Z4065,(R (R Z7483 u44 44) u108 108),(R u7 Z317 7)⟩,⟨Z1050,(R Z4907 u84 84),Z1050,Z1050⟩,⟨Z1931,(R Z5452 u124 124),Z1931,Z1931⟩,⟨(R u121 Z2961 121),Z6497,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z479,(R Z4362 u124 124),(R (R Z7723 u44 44) u108 108),Z479⟩,⟨(R u32 Z1200 32),(R Z5014 u112 112),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u57 Z2100 57),(R Z5548 u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3390,(R Z6867 u52 52),Z3390,Z3390⟩⟩,⟨⟨Z628,Z4626,Z628,Z628⟩,⟨(R u127 Z1594 127),(R Z5132 u84 84),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2427 u63 63),(R Z5703 u124 124),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3633,(R Z7105 u52 52),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3863,Z7370,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z849 65),Z4809,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1814,(R Z5266 u124 124),Z1814,Z1814⟩,⟨Z2731,(R Z5829 u120 120),Z2731,Z2731⟩⟩,⟨⟨Z334,(R Z4110 u120 120),Z7547,Z334⟩,⟨Z1078,Z4929,Z1078,Z1078⟩,⟨Z1977,(R Z5474 u112 112),Z1977,Z1977⟩,⟨(R u121 Z3059 121),(R (R Z6659 u44 44) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z515,Z4484,(R Z7767 u28 28),Z515⟩,⟨Z1341,(R Z5037 u112 112),Z1341,Z1341⟩,⟨(R Z2161 u46 46),(R (R Z5570 u112 112) u124 124),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3451,Z6909,Z3451,Z3451⟩⟩,⟨⟨Z654,(R (R Z4662 u112 112) u120 120),Z654,Z654⟩,⟨(R u1 Z1668 1),(R (R Z5155 u84 84) u124 124),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2512 57),(R Z5729 u120 120),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3679,Z7173,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3955,(R Z7413 u28 28),(R Z190 u84 84)⟩,⟨(R u90 Z907 90),Z4855,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1857,Z5288,Z1857,Z1857⟩,⟨Z2826,(R Z5857 u120 120),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4182 u84 84) u124 124),Z7636,(R u71 Z366 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z4962,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2018 71),Z5495,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u128 (R u127 Z3247 127) 128),Z6761,(R u128 (R u127 Z3247 127) 128),(R u128 (R u127 Z3247 127) 128)⟩⟩,⟨⟨Z545,Z4540,(R (R Z7808 u44 44) u108 108),Z545⟩,⟨(R Z1390 u89 89),(R Z5061 u84 84),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2230,Z5659,Z2230,Z2230⟩,⟨Z3515,(R (R Z6955 u44 44) u108 108),Z3515,Z3515⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4695,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1723,(R Z5178 u84 84),Z1723,Z1723⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z5754 u112 112),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3737,(R Z7225 u52 52),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R (R Z7244 u44 44) u108 108),(R u1 Z6 1)⟩,⟨(R u7 Z713 7),(R Z4710 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1731,(R (R Z5185 u84 84) u124 124),Z1731,Z1731⟩,⟨Z2590,Z5762,Z2590,Z2590⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3978 u84 84),(R (R Z7430 u44 44) u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨Z919,Z4862,Z919,Z919⟩,⟨Z1867,(R Z5294 u112 112),Z1867,Z1867⟩,⟨(R Z2851 u63 63),(R (R Z5869 u120 120) u124 124),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z386,Z4210,(R Z7665 u52 52),Z386⟩,⟨(R u7 Z1135 7),Z4969,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2024,(R Z5501 u124 124),Z2024,Z2024⟩,⟨(R u127 (R Z3263 u125 125) 127),Z6779,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z557,Z4559,Z7818,Z557⟩,⟨Z1447,(R (R Z5066 u84 84) u112 112),Z1447,Z1447⟩,⟨(R Z2238 u108 108),Z5666,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3524,(R (R Z6978 u44 44) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3792,(R Z7281 u52 52),(R u65 Z27 65)⟩,⟨(R u71 Z749 71),(R Z4748 u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1754,Z5225,Z1754,Z1754⟩,⟨Z2643,(R Z5783 u120 120),Z2643,Z2643⟩⟩,⟨⟨Z289,Z4030,(R (R Z7464 u44 44) u108 108),Z289⟩,⟨Z982,(R (R Z4887 u112 112) u124 124),Z982,Z982⟩,⟨Z1909,(R Z5424 u112 112),Z1909,Z1909⟩,⟨(R u57 Z2940 57),(R (R Z6335 u44 44) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z461 u26 26),Z4330,Z7698,(R Z461 u26 26)⟩,⟨(R u71 Z1172 71),Z4998,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2069,(R Z5535 u112 112),Z2069,Z2069⟩,⟨Z3372,(R Z6829 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z598 u108 108),(R Z4594 u112 112),(R (R (R Z7838 u44 44) u52 52) u108 108),(R Z598 u108 108)⟩,⟨(R u62 Z1520 62),(R Z5105 u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5685 u124 124),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3610,(R (R Z7031 u44 44) u108 108),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3833,Z7332,(R u65 Z62 65)⟩,⟨(R Z805 u96 96),(R Z4777 u112 112),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1788,Z5254,Z1788,Z1788⟩,⟨Z2662,(R Z5812 u124 124),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z322 71),Z4082,(R (R Z7497 u44 44) u108 108),(R u71 Z322 71)⟩,⟨Z1058,(R (R Z4914 u84 84) u112 112),Z1058,Z1058⟩,⟨(R (R Z1950 u46 46) u54 54),Z5460,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3018,(R (R Z6519 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z484,Z4405,(R (R (R Z7744 u28 28) u44 44) u108 108),Z484⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5019 u124 124),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2119 121),(R Z5557 u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3424,(R Z6876 u52 52),Z3424,Z3424⟩⟩,⟨⟨Z637,(R Z4644 u124 124),Z637,Z637⟩,⟨(R u32 Z1614 32),(R Z5140 u84 84),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u127 Z2443 127),(R Z5714 u120 120),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3647,(R Z7132 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3874,Z7382,(R u71 (R u65 Z125 65) 71)⟩,⟨Z868,(R Z4819 u112 112),Z868,Z868⟩,⟨Z1819,Z5273,Z1819,Z1819⟩,⟨(R Z2744 u54 54),(R Z5838 u112 112),(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4134 u84 84),Z7581,(R u7 Z339 7)⟩,⟨Z1088,(R Z4934 u120 120),Z1088,Z1088⟩,⟨(R u7 Z1990 7),(R Z5479 u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R Z6699 u44 44) u108 108),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z523,Z4498,(R Z7780 u52 52),Z523⟩,⟨(R Z1363 u28 28),Z5043,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z5578 u120 120),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3469,Z6920,Z3469,Z3469⟩⟩,⟨⟨Z664,Z4674,Z664,Z664⟩,⟨(R u65 Z1695 65),(R (R Z5163 u84 84) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),(R (R Z5736 u112 112) u124 124),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3707,Z7188,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3762,(R (R Z7255 u28 28) u52 52),(R u1 Z15 1)⟩,⟨(R u7 Z720 7),(R (R Z4724 u120 120) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1736,Z5208,Z1736,Z1736⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z5766 u124 124),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3994,Z7438,(R u71 (R u65 Z231 65) 71)⟩,⟨Z940,(R Z4869 u112 112),Z940,Z940⟩,⟨Z1871,Z5299,Z1871,Z1871⟩,⟨(R u127 Z2868 127),Z6043,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4222,(R Z7671 u52 52),(R u1 Z398 1)⟩,⟨(R u7 Z1143 7),Z4973,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2038,Z5521,Z2038,Z2038⟩,⟨Z3321,(R (R Z6789 u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨Z575,Z4566,Z7822,Z575⟩,⟨Z1470,(R (R Z5071 u84 84) u124 124),Z1470,Z1470⟩,⟨Z2295,(R Z5670 u124 124),Z2295,Z2295⟩,⟨Z3531,(R (R Z6988 u44 44) u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3806,(R (R (R Z7288 u44 44) u52 52) u108 108),(R u65 Z31 65)⟩,⟨(R u32 Z764 32),(R Z4754 u84 84),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1758,Z5229,Z1758,Z1758⟩,⟨Z2647,Z5790,Z2647,Z2647⟩⟩,⟨⟨Z293,(R Z4038 u120 120),Z7471,Z293⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4892 u124 124),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1920,(R Z5429 u124 124),Z1920,Z1920⟩,⟨(R u57 Z2944 57),Z6407,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z467,(R Z4342 u112 112),(R Z7710 u52 52),Z467⟩,⟨Z1182,Z5003,Z1182,Z1182⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5539 u120 120),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3378,(R (R Z6846 u28 28) u52 52),Z3378,Z3378⟩⟩,⟨⟨Z609,Z4606,(R (R (R Z7844 u44 44) u52 52) u108 108),Z609⟩,⟨(R u32 Z1556 32),(R Z5109 u84 84),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2401,(R (R Z5691 u112 112) u124 124),Z2401,Z2401⟩,⟨Z3615,(R Z7051 u52 52),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3841,Z7340,(R u65 Z66 65)⟩,⟨(R (R Z810 u96 96) u112 112),(R Z4782 u124 124),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1794,Z5259,Z1794,Z1794⟩,⟨Z2695,(R Z5819 u112 112),Z2695,Z2695⟩⟩,⟨⟨(R u71 Z327 71),(R Z4096 u112 112),(R Z7510 u52 52),(R u71 Z327 71)⟩,⟨Z1070,(R (R Z4919 u84 84) u124 124),Z1070,Z1070⟩,⟨Z1963,Z5465,Z1963,Z1963⟩,⟨(R u57 Z3032 57),(R (R (R Z6555 u28 28) u44 44) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z493,Z4472,(R (R (R Z7755 u28 28) u44 44) u108 108),Z493⟩,⟨(R u57 Z1250 57),(R Z5026 u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2126 121),Z5562,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3430,(R Z6883 u52 52),Z3430,Z3430⟩⟩,⟨⟨Z646,(R Z4652 u112 112),Z646,Z646⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R Z5145 u84 84) u120 120),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,⟨Z2463,Z5719,Z2463,Z2463⟩,⟨Z3663,(R (R Z7148 u44 44) u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z155,Z3878,(R (R Z7392 u44 44) u108 108),Z155⟩,⟨Z883,Z4839,Z883,Z883⟩,⟨(R (R Z1839 u44 44) u52 52),Z5279,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2764,(R Z5843 u112 112),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z343 7),(R Z4154 u84 84),(R (R Z7595 u28 28) u52 52),(R u7 Z343 7)⟩,⟨(R Z1102 u54 54),Z4955,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u7 Z1996 7),(R Z5485 u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z3183 62),(R (R Z6727 u44 44) u108 108),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z531,(R Z4506 u124 124),Z7798,Z531⟩,⟨Z1373,(R Z5048 u120 120),Z1373,Z1373⟩,⟨Z2202,(R (R Z5584 u120 120) u124 124),Z2202,Z2202⟩,⟨Z3495,(R (R Z6928 u44 44) u108 108),Z3495,Z3495⟩⟩,⟨⟨(R Z678 u46 46),Z4680,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u65 Z1703 65),(R (R Z5169 u84 84) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2544 121),(R Z5741 u124 124),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3713,(R (R Z7198 u44 44) u108 108),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3778,Z7266,(R u65 Z19 65)⟩,⟨(R u71 Z733 71),Z4737,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1743,Z5214,Z1743,Z1743⟩,⟨Z2613,(R (R Z5771 u112 112) u120 120),Z2613,Z2613⟩⟩,⟨⟨Z267,Z4010,(R Z7446 u28 28),Z267⟩,⟨(R Z964 u84 84),Z4877,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1893,(R Z5305 u124 124),Z1893,Z1893⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z6155 u44 44) u108 108),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4238,(R (R Z7682 u44 44) u108 108),(R u65 Z424 65)⟩,⟨(R u7 Z1149 7),(R Z4977 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2046,Z5526,Z2046,Z2046⟩,⟨Z3335,(R (R Z6802 u44 44) u108 108),Z3335,Z3335⟩⟩,⟨⟨Z584,Z4574,(R (R Z7827 u44 44) u108 108),Z584⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R Z5094 u84 84),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R Z2318 u46 46),Z5676,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3574,(R (R (R Z6997 u28 28) u44 44) u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,Z7298,(R u1 Z36 1)⟩,⟨Z773,(R Z4764 u84 84),Z773,Z773⟩,⟨Z1762,(R Z5233 u124 124),Z1762,Z1762⟩,⟨Z2652,(R Z5796 u112 112),Z2652,Z2652⟩⟩,⟨⟨Z298,(R Z4052 u84 84),(R (R Z7479 u44 44) u108 108),Z298⟩,⟨Z1041,(R (R Z4901 u120 120) u124 124),Z1041,Z1041⟩,⟨Z1924,Z5449,Z1924,Z1924⟩,⟨(R u57 Z2948 57),(R Z6443 u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z473,Z4354,(R Z7716 u52 52),Z473⟩,⟨Z1195,(R Z5010 u124 124),Z1195,Z1195⟩,⟨(R u57 Z2091 57),Z5545,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3385,(R (R Z6859 u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z621,(R Z4621 u112 112),(R (R Z7850 u44 44) u108 108),Z621⟩,⟨(R Z1579 u63 63),(R (R Z5113 u84 84) u124 124),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2406,(R Z5696 u124 124),Z2406,Z2406⟩,⟨Z3619,Z7077,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,(R Z7351 u52 52),(R u65 Z70 65)⟩,⟨(R u65 Z840 65),(R Z4806 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1805,Z5263,Z1805,Z1805⟩,⟨(R (R Z2716 u84 84) u124 124),Z5824,(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩⟩,⟨⟨(R u71 Z331 71),Z4103,(R Z7520 u52 52),(R u71 Z331 71)⟩,⟨Z1075,Z4926,Z1075,Z1075⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5470 u120 120),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R (R Z6615 u44 44) u108 108),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z500,Z4481,(R (R (R Z7763 u28 28) u44 44) u108 108),Z500⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R Z5033 u120 120),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨Z2145,(R Z5567 u112 112),Z2145,Z2145⟩,⟨Z3443,(R (R Z6897 u44 44) u108 108),Z3443,Z3443⟩⟩,⟨⟨Z651,(R Z4658 u112 112),Z651,Z651⟩,⟨Z1659,(R Z5151 u84 84),Z1659,Z1659⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5726,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3674,Z7158,Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z178,Z3927,Z7400,Z178⟩,⟨(R u90 Z895 90),(R Z4846 u120 120),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1851,(R Z5285 u112 112),Z1851,Z1851⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z5848 u112 112) u124 124),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4171 u84 84),(R (R Z7614 u44 44) u108 108),(R u71 Z363 71)⟩,⟨Z1114,(R Z4959 u112 112),Z1114,Z1114⟩,⟨(R u71 Z2012 71),(R (R Z5491 u112 112) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u128 (R u127 Z3244 127) 128),Z6748,(R u128 (R u127 Z3244 127) 128),(R u128 (R u127 Z3244 127) 128)⟩⟩,⟨⟨Z541,Z4530,Z7802,Z541⟩,⟨Z1385,(R (R Z5054 u120 120) u124 124),Z1385,Z1385⟩,⟨(R Z2212 u44 44),(R Z5656 u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3509,Z6940,Z3509,Z3509⟩⟩,⟨⟨(R Z699 u94 94),(R Z4686 u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1717,(R (R Z5174 u84 84) u112 112),Z1717,Z1717⟩,⟨(R u121 Z2551 121),(R Z5747 u120 120),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3722,Z7208,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3784,(R (R Z7274 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R u71 Z742 71),(R Z4744 u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1750,(R Z5219 u120 120),Z1750,Z1750⟩,⟨(R Z2635 u52 52),(R Z5776 u120 120),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z271,(R Z4022 u112 112),Z7456,Z271⟩,⟨Z969,(R Z4883 u112 112),Z969,Z969⟩,⟨Z1900,Z5419,Z1900,Z1900⟩,⟨(R u57 Z2935 57),Z6305,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z440,(R Z4246 u124 124),(R Z7692 u28 28),Z440⟩,⟨(R u71 Z1165 71),Z4994,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2052,(R Z5530 u124 124),Z2052,Z2052⟩,⟨Z3351,(R (R Z6814 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R Z594 u108 108),(R Z4581 u124 124),(R (R Z7833 u44 44) u108 108),(R Z594 u108 108)⟩,⟨(R u62 Z1509 62),(R (R Z5099 u84 84) u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2334,Z5681,Z2334,Z2334⟩,⟨Z3591,Z7021,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3829,Z7304,(R u1 Z40 1)⟩,⟨(R u32 Z778 32),Z4772,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1773,Z5250,Z1773,Z1773⟩,⟨Z2658,Z5803,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z318 71),Z4067,(R (R (R Z7484 u44 44) u52 52) u108 108),(R u71 Z318 71)⟩,⟨Z1051,(R Z4909 u84 84),Z1051,Z1051⟩,⟨Z1937,Z5454,Z1937,Z1937⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z6503,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u90 Z480 90),Z4376,(R Z7725 u52 52),(R u90 Z480 90)⟩,⟨(R u32 Z1202 32),Z5015,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u57 Z2102 57),(R Z5549 u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3412,Z6869,Z3412,Z3412⟩⟩,⟨⟨Z629,Z4631,Z629,Z629⟩,⟨(R u127 Z1595 127),(R Z5133 u84 84),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2438,(R (R Z5705 u120 120) u124 124),Z2438,Z2438⟩,⟨Z3635,Z7111,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3864,Z7372,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z853 65),(R Z4810 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1815,Z5268,Z1815,Z1815⟩,⟨Z2735,(R Z5830 u124 124),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z335 7),(R Z4114 u124 124),(R (R Z7548 u44 44) u108 108),(R u7 Z335 7)⟩,⟨Z1079,(R Z4930 u112 112),Z1079,Z1079⟩,⟨(R u7 Z1981 7),Z5475,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3060 121),(R (R Z6673 u44 44) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z518,(R Z4486 u112 112),(R (R Z7768 u28 28) u52 52),Z518⟩,⟨Z1353,(R Z5038 u112 112),Z1353,Z1353⟩,⟨(R (R Z2162 u44 44) u46 46),Z5573,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3452,Z6911,Z3452,Z3452⟩⟩,⟨⟨Z655,(R (R Z4665 u112 112) u124 124),Z655,Z655⟩,⟨(R u1 Z1672 1),(R Z5157 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2515 57),(R Z5730 u124 124),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3689,Z7179,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3958,Z7416,(R Z191 u84 84)⟩,⟨(R u90 Z908 90),(R Z4857 u124 124),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1860,(R Z5289 u120 120),Z1860,Z1860⟩,⟨Z2828,(R Z5858 u124 124),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4184 u84 84) u124 124),(R (R Z7639 u44 44) u108 108),(R u71 Z367 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z4963 u120 120),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u71 Z2019 71),(R Z5496 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 Z3254 127),(R Z6762 u52 52),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z546,(R Z4542 u120 120),(R Z7810 u52 52),Z546⟩,⟨(R Z1391 u89 89),(R Z5062 u84 84),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2232,(R Z5660 u120 120),Z2232,Z2232⟩,⟨Z3517,(R Z6957 u52 52),Z3517,Z3517⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4698 u120 120),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1724,(R Z5179 u84 84),Z1724,Z1724⟩,⟨(R (R Z2582 u52 52) u54 54),Z5755,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3738,(R Z7228 u28 28),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3758,(R Z7246 u52 52),(R u1 Z7 1)⟩,⟨(R u7 Z714 7),(R Z4714 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1732,(R (R Z5187 u84 84) u120 120),Z1732,Z1732⟩,⟨Z2596,Z5763,Z2596,Z2596⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3982,(R Z7432 u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨Z922,Z4864,Z922,Z922⟩,⟨(R Z1868 u108 108),(R (R Z5295 u112 112) u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u127 Z2862 127),(R (R Z6015 u44 44) u108 108),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z387,Z4213,Z7667,Z387⟩,⟨(R u7 Z1137 7),Z4970,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2030,(R Z5503 u120 120),Z2030,Z2030⟩,⟨Z3317,Z6780,Z3317,Z3317⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4561 u112 112),(R (R Z7819 u44 44) u108 108),(R (R Z569 u28 28) u44 44)⟩,⟨Z1450,(R Z5067 u84 84),Z1450,Z1450⟩,⟨(R Z2239 u108 108),Z5667,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3527,(R Z6980 u52 52),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3801,(R (R Z7283 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R u71 Z751 71),(R Z4749 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1755,Z5226,Z1755,Z1755⟩,⟨Z2644,(R Z5784 u124 124),Z2644,Z2644⟩⟩,⟨⟨Z290,Z4031,(R Z7466 u52 52),Z290⟩,⟨(R Z991 u28 28),Z4889,(R Z991 u28 28),(R Z991 u28 28)⟩,⟨Z1911,Z5425,Z1911,Z1911⟩,⟨(R u57 Z2941 57),Z6345,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z462,Z4331,(R (R Z7701 u44 44) u108 108),Z462⟩,⟨(R u71 Z1174 71),(R Z4999 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2077 u112 112) u120 120),Z5536,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨Z3373,(R (R Z6835 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨Z599,Z4598,(R (R Z7839 u44 44) u108 108),Z599⟩,⟨Z1553,(R Z5106 u84 84),Z1553,Z1553⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5687 u112 112),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3611,(R (R (R Z7032 u44 44) u52 52) u108 108),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3835,(R Z7333 u28 28),(R u65 Z63 65)⟩,⟨(R (R Z807 u96 96) u112 112),Z4778,(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1790,(R Z5255 u120 120),Z1790,Z1790⟩,⟨Z2663,(R (R Z5814 u120 120) u124 124),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z324 71),Z4084,(R Z7499 u52 52),(R u71 Z324 71)⟩,⟨Z1062,(R Z4915 u84 84),Z1062,Z1062⟩,⟨Z1951,(R Z5461 u120 120),Z1951,Z1951⟩,⟨(R u57 Z3020 57),Z6521,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u90 Z485 90),Z4408,(R (R Z7746 u28 28) u52 52),(R u90 Z485 90)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5022 u112 112),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R u121 Z2121 121),(R Z5559 u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3425,(R (R Z6878 u44 44) u108 108),Z3425,Z3425⟩⟩,⟨⟨Z638,(R Z4649 u112 112),Z638,Z638⟩,⟨(R u32 Z1620 32),(R (R Z5141 u84 84) u112 112),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u127 Z2444 127),(R Z5715 u124 124),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3649,Z7145,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3875,Z7383,(R u71 (R u65 Z126 65) 71)⟩,⟨Z871,Z4820,Z871,Z871⟩,⟨Z1822,(R Z5274 u120 120),Z1822,Z1822⟩,⟨Z2757,(R Z5839 u112 112),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z340 7),(R Z4142 u84 84),(R (R Z7584 u44 44) u108 108),(R u7 Z340 7)⟩,⟨(R Z1098 u54 54),(R Z4935 u124 124),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u7 Z1992 7),(R Z5481 u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6723,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z525,Z4500,(R (R Z7787 u44 44) u108 108),Z525⟩,⟨(R Z1364 u28 28),(R Z5044 u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5579 u124 124),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3470,Z6925,Z3470,Z3470⟩⟩,⟨⟨Z669,Z4675,Z669,Z669⟩,⟨(R u65 Z1698 65),(R (R Z5165 u84 84) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2538 121),Z5738,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3708,(R Z7192 u28 28),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R Z7256 u28 28),(R u1 Z16 1)⟩,⟨(R u7 Z722 7),(R Z4733 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1739,Z5210,Z1739,Z1739⟩,⟨(R Z2610 u122 122),(R Z5768 u112 112),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3996,(R (R Z7440 u44 44) u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨Z941,Z4870,Z941,Z941⟩,⟨Z1873,(R Z5300 u120 120),Z1873,Z1873⟩,⟨(R u127 Z2869 127),Z6059,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4226 u112 112),(R (R Z7674 u44 44) u108 108),(R u65 Z415 65)⟩,⟨(R u7 Z1145 7),Z4974,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2041,Z5522,Z2041,Z2041⟩,⟨Z3323,(R Z6791 u52 52),Z3323,Z3323⟩⟩,⟨⟨Z578,Z4568,(R (R Z7823 u44 44) u108 108),Z578⟩,⟨Z1472,(R Z5090 u84 84),Z1472,Z1472⟩,⟨Z2306,Z5672,Z2306,Z2306⟩,⟨Z3534,Z6989,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3809,(R (R Z7289 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u32 Z768 32),(R Z4758 u84 84),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1759,Z5230,Z1759,Z1759⟩,⟨Z2648,Z5792,Z2648,Z2648⟩⟩,⟨⟨Z294,(R Z4042 u124 124),Z7473,Z294⟩,⟨Z1023,(R Z4896 u124 124),Z1023,Z1023⟩,⟨Z1921,Z5444,Z1921,Z1921⟩,⟨(R u57 Z2945 57),Z6429,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u90 Z469 90),Z4350,Z7712,(R u90 Z469 90)⟩,⟨Z1189,Z5006,Z1189,Z1189⟩,⟨Z2083,(R Z5540 u124 124),Z2083,Z2083⟩,⟨Z3380,(R (R Z6852 u44 44) u108 108),Z3380,Z3380⟩⟩,⟨⟨Z615,(R Z4610 u120 120),(R (R Z7845 u44 44) u108 108),Z615⟩,⟨(R u32 Z1558 32),(R Z5110 u84 84),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2402,Z5693,Z2402,Z2402⟩,⟨Z3616,(R (R Z7064 u44 44) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,Z7346,(R u65 Z67 65)⟩,⟨(R u1 Z814 1),Z4801,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1796,Z5260,Z1796,Z1796⟩,⟨(R (R Z2713 u120 120) u124 124),(R (R Z5820 u112 112) u120 120),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u71 Z328 71),Z4097,(R Z7512 u28 28),(R u71 Z328 71)⟩,⟨Z1072,Z4922,Z1072,Z1072⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5466 u112 112),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u57 Z3033 57),(R (R Z6561 u28 28) u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z496,Z4473,(R (R Z7757 u28 28) u52 52),Z496⟩,⟨(R u90 Z1328 90),(R Z5027 u124 124),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u121 Z2128 121),(R Z5563 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3437,Z6893,Z3437,Z3437⟩⟩,⟨⟨Z647,(R Z4654 u112 112),Z647,Z647⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z5146 u84 84) u124 124),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5721,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3665,(R Z7150 u52 52),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z162,Z3879,(R (R (R Z7393 u44 44) u52 52) u108 108),Z162⟩,⟨Z887,Z4840,Z887,Z887⟩,⟨Z1847,Z5281,Z1847,Z1847⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z5844 u112 112) u120 120),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4162 u84 84) u112 112),(R Z7603 u52 52),(R u7 Z344 7)⟩,⟨Z1103,Z4956,Z1103,Z1103⟩,⟨(R u7 Z1997 7),(R Z5486 u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R Z6729 u52 52),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨Z535,Z4522,(R (R Z7799 u44 44) u108 108),Z535⟩,⟨Z1375,(R Z5049 u124 124),Z1375,Z1375⟩,⟨Z2207,Z5653,Z2207,Z2207⟩,⟨Z3498,Z6935,Z3498,Z3498⟩⟩,⟨⟨Z679,(R Z4682 u120 120),Z679,Z679⟩,⟨(R u65 Z1704 65),(R (R Z5170 u84 84) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),Z5743,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3715,Z7199,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3780,Z7267,(R u65 Z20 65)⟩,⟨(R u71 Z736 71),Z4739,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1744,(R Z5215 u112 112),Z1744,Z1744⟩,⟨Z2629,(R (R Z5772 u112 112) u124 124),Z2629,Z2629⟩⟩,⟨⟨Z268,Z4014,(R (R (R Z7449 u28 28) u44 44) u108 108),Z268⟩,⟨(R Z966 u84 84),Z4879,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1894,(R Z5307 u120 120),Z1894,Z1894⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z6217 u44 44) u108 108),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4242 u120 120),(R (R (R Z7683 u44 44) u52 52) u108 108),(R u65 Z428 65)⟩,⟨(R u71 Z1158 71),Z4991,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2047,Z5527,Z2047,Z2047⟩,⟨Z3337,(R Z6804 u52 52),Z3337,Z3337⟩⟩,⟨⟨Z586,Z4575,(R (R (R Z7828 u44 44) u52 52) u108 108),Z586⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5095 u84 84) u112 112),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2319 u46 46),(R Z5677 u120 120),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3575,(R (R Z6999 u28 28) u52 52),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3825,Z7300,(R u1 Z37 1)⟩,⟨(R u32 Z774 32),(R (R Z4766 u84 84) u124 124),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1763,Z5247,Z1763,Z1763⟩,⟨Z2655,(R Z5798 u112 112),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z305 7),Z4056,Z7480,(R u7 Z305 7)⟩,⟨Z1044,(R Z4904 u84 84),Z1044,Z1044⟩,⟨Z1925,Z5450,Z1925,Z1925⟩,⟨(R u121 Z2955 121),(R Z6493 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u90 Z476 90),Z4355,(R (R Z7719 u44 44) u108 108),(R u90 Z476 90)⟩,⟨(R u32 Z1197 32),Z5012,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u57 Z2093 57),Z5546,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3386,(R Z6861 u52 52),Z3386,Z3386⟩⟩,⟨⟨Z625,(R Z4622 u112 112),(R (R (R Z7851 u44 44) u52 52) u108 108),Z625⟩,⟨Z1591,(R Z5128 u84 84),Z1591,Z1591⟩,⟨Z2408,(R Z5700 u124 124),Z2408,Z2408⟩,⟨Z3620,(R (R Z7078 u44 44) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R Z7357 u28 28),(R u65 Z71 65)⟩,⟨(R u65 Z843 65),Z4807,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1808,Z5264,Z1808,Z1808⟩,⟨(R (R (R Z2717 u84 84) u120 120) u124 124),(R Z5825 u120 120),(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R (R Z2717 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u71 Z332 71),Z4107,(R (R Z7529 u28 28) u52 52),(R u71 Z332 71)⟩,⟨Z1076,Z4927,Z1076,Z1076⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5471 u124 124),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R (R Z6639 u44 44) u108 108),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z503,Z4482,(R (R (R (R Z7764 u28 28) u44 44) u52 52) u108 108),Z503⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R Z5034 u124 124),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5568 u112 112),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3445,Z6902,Z3445,Z3445⟩⟩,⟨⟨Z652,(R Z4659 u112 112),Z652,Z652⟩,⟨(R u1 Z1663 1),(R Z5153 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,Z5727,Z2507,Z2507⟩,⟨Z3675,(R (R Z7163 u44 44) u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z185,Z3939,(R (R Z7407 u44 44) u108 108),Z185⟩,⟨Z897,(R Z4847 u124 124),Z897,Z897⟩,⟨Z1854,Z5286,Z1854,Z1854⟩,⟨(R Z2771 u125 125),(R (R (R Z5850 u112 112) u120 120) u124 124),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4174 u84 84),(R (R Z7623 u44 44) u108 108),(R u71 Z364 71)⟩,⟨(R Z1123 u94 94),Z4960,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2013 71),(R (R Z5492 u112 112) u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u128 (R u127 Z3245 127) 128),Z6749,(R u128 (R u127 Z3245 127) 128),(R u128 (R u127 Z3245 127) 128)⟩⟩,⟨⟨Z543,Z4532,(R (R Z7804 u44 44) u108 108),Z543⟩,⟨Z1386,(R Z5058 u84 84),Z1386,Z1386⟩,⟨(R Z2213 u44 44),Z5657,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3510,Z6941,Z3510,Z3510⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4687 u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1718,(R (R (R Z5175 u84 84) u112 112) u120 120),Z1718,Z1718⟩,⟨Z2556,(R Z5748 u124 124),Z2556,Z2556⟩,⟨Z3733,(R (R Z7211 u44 44) u108 108),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3786,(R Z7276 u52 52),(R u65 Z24 65)⟩,⟨(R u71 Z745 71),Z4745,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1751,(R Z5220 u124 124),Z1751,Z1751⟩,⟨(R Z2637 u52 52),(R Z5777 u124 124),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z286,(R Z4024 u112 112),(R (R Z7457 u44 44) u108 108),Z286⟩,⟨Z971,(R Z4884 u112 112),Z971,Z971⟩,⟨Z1902,Z5420,Z1902,Z1902⟩,⟨(R u57 Z2936 57),Z6307,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z447,(R Z4248 u124 124),(R (R (R Z7693 u28 28) u44 44) u108 108),Z447⟩,⟨(R u71 Z1167 71),(R Z4995 u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2053,Z5532,Z2053,Z2053⟩,⟨Z3352,(R Z6816 u52 52),Z3352,Z3352⟩⟩,⟨⟨(R Z595 u108 108),(R Z4582 u124 124),Z7834,(R Z595 u108 108)⟩,⟨(R u62 Z1510 62),(R (R Z5100 u84 84) u124 124),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2336,Z5682,Z2336,Z2336⟩,⟨Z3594,(R (R Z7023 u44 44) u108 108),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,Z7306,(R u1 Z41 1)⟩,⟨Z780,Z4774,Z780,Z780⟩,⟨Z1779,(R Z5251 u112 112),Z1779,Z1779⟩,⟨Z2659,(R Z5804 u120 120),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z319 71),Z4076,(R (R Z7485 u44 44) u108 108),(R u71 Z319 71)⟩,⟨Z1053,(R Z4910 u84 84),Z1053,Z1053⟩,⟨(R (R Z1945 u46 46) u54 54),Z5455,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6509,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z481,Z4392,(R (R Z7727 u44 44) u108 108),Z481⟩,⟨Z1205,Z5016,Z1205,Z1205⟩,⟨(R u121 Z2112 121),(R Z5552 u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3413,(R (R Z6870 u44 44) u108 108),Z3413,Z3413⟩⟩,⟨⟨Z631,Z4634,Z631,Z631⟩,⟨(R u127 Z1597 127),(R Z5134 u84 84),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 Z2439 127),Z5709,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3642,Z7121,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3866,Z7377,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z856 65),(R Z4811 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1816,Z5269,Z1816,Z1816⟩,⟨(R Z2740 u54 54),(R Z5832 u120 120),(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4116 u124 124),(R (R Z7557 u44 44) u108 108),(R u7 Z336 7)⟩,⟨Z1081,Z4931,Z1081,Z1081⟩,⟨(R u7 Z1984 7),Z5476,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R Z6675 u44 44) u108 108),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z519,Z4490,Z7776,Z519⟩,⟨Z1355,(R (R Z5039 u112 112) u120 120),Z1355,Z1355⟩,⟨Z2171,(R Z5574 u120 120),Z2171,Z2171⟩,⟨Z3454,Z6912,Z3454,Z3454⟩⟩,⟨⟨Z657,(R (R Z4666 u112 112) u124 124),Z657,Z657⟩,⟨(R u65 Z1689 65),(R (R Z5158 u84 84) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2516 57),(R Z5732 u112 112),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3690,Z7181,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z3967 u124 124),(R (R Z7419 u44 44) u108 108),(R Z192 u84 84)⟩,⟨(R u90 Z910 90),Z4859,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1863,(R Z5290 u124 124),Z1863,Z1863⟩,⟨Z2829,(R (R Z5860 u120 120) u124 124),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z368 71),Z4197,(R Z7641 u52 52),(R u71 Z368 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z4964 u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u71 Z2021 71),(R Z5497 u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 Z3255 127),Z6764,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z547,(R Z4548 u124 124),(R (R (R Z7813 u44 44) u52 52) u108 108),Z547⟩,⟨(R Z1393 u89 89),(R Z5063 u84 84),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2233,(R Z5661 u124 124),Z2233,Z2233⟩,⟨Z3519,Z6960,Z3519,Z3519⟩⟩,⟨⟨Z705,(R Z4699 u120 120),Z705,Z705⟩,⟨Z1726,(R (R Z5180 u84 84) u120 120),Z1726,Z1726⟩,⟨(R Z2585 u54 54),Z5757,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3739,(R (R Z7234 u44 44) u108 108),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3759,Z7247,(R u1 Z12 1)⟩,⟨(R u7 Z716 7),(R Z4716 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1734,(R (R Z5188 u84 84) u124 124),Z1734,Z1734⟩,⟨Z2602,Z5764,Z2602,Z2602⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3984,(R Z7434 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z926,(R Z4865 u120 120),Z926,Z926⟩,⟨(R Z1869 u108 108),(R (R Z5296 u112 112) u124 124),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u127 Z2865 127),(R Z6023 u52 52),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4214,Z7668,(R u1 Z389 1)⟩,⟨(R u7 Z1139 7),Z4971,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2033,(R Z5504 u124 124),Z2033,Z2033⟩,⟨Z3318,Z6782,Z3318,Z3318⟩⟩,⟨⟨Z573,(R Z4562 u112 112),Z7820,Z573⟩,⟨Z1461,(R Z5069 u84 84),Z1461,Z1461⟩,⟨(R Z2240 u108 108),Z5668,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3528,(R Z6982 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3803,(R Z7285 u52 52),(R u65 Z29 65)⟩,⟨Z758,(R Z4751 u84 84),Z758,Z758⟩,⟨Z1756,Z5227,Z1756,Z1756⟩,⟨Z2645,(R (R Z5786 u120 120) u124 124),Z2645,Z2645⟩⟩,⟨⟨Z291,Z4033,Z7469,Z291⟩,⟨(R (R Z992 u28 28) u52 52),Z4890,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1914,Z5426,Z1914,Z1914⟩,⟨(R u57 Z2942 57),Z6347,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z464 u26 26),Z4334,(R Z7703 u52 52),(R Z464 u26 26)⟩,⟨(R u71 Z1175 71),(R Z5000 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2080 u112 112) u120 120),Z5537,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3375,(R Z6837 u52 52),Z3375,Z3375⟩⟩,⟨⟨Z602,Z4602,(R Z7840 u52 52),Z602⟩,⟨(R u32 Z1554 32),(R Z5107 u84 84),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5689 u112 112),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3613,(R (R Z7033 u44 44) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3837,Z7336,(R u65 Z64 65)⟩,⟨(R (R Z808 u96 96) u112 112),Z4780,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1791,(R Z5256 u124 124),Z1791,Z1791⟩,⟨Z2664,(R Z5817 u112 112),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z325 71),Z4086,Z7505,(R u71 Z325 71)⟩,⟨Z1064,(R Z4917 u84 84),Z1064,Z1064⟩,⟨Z1954,(R Z5462 u124 124),Z1954,Z1954⟩,⟨(R u57 Z3021 57),(R Z6525 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4416 u124 124),(R Z7749 u28 28),(R u90 Z486 90)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z5023,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R u121 Z2123 121),Z5560,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3427,(R (R (R Z6879 u44 44) u52 52) u108 108),Z3427,Z3427⟩⟩,⟨⟨Z641,(R Z4650 u112 112),Z641,Z641⟩,⟨(R u32 (R Z1627 u28 28) 32),(R Z5142 u84 84),(R u32 (R Z1627 u28 28) 32),(R u32 (R Z1627 u28 28) 32)⟩,⟨(R u127 Z2446 127),Z5717,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3651,Z7146,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3876,(R (R Z7384 u44 44) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨Z877,Z4822,Z877,Z877⟩,⟨Z1825,(R Z5275 u124 124),Z1825,Z1825⟩,⟨Z2758,(R (R Z5840 u112 112) u120 120),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z341 7),(R Z4146 u84 84),(R Z7586 u52 52),(R u7 Z341 7)⟩,⟨(R Z1100 u54 54),Z4952,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u7 Z1993 7),Z5482,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6725,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z526,(R Z4502 u120 120),(R (R (R Z7792 u44 44) u52 52) u108 108),Z526⟩,⟨(R Z1365 u28 28),(R Z5045 u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z5581 u120 120),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3472,Z6926,Z3472,Z3472⟩⟩,⟨⟨(R Z675 u46 46),Z4677,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u65 Z1700 65),(R Z5166 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2541 121),Z5739,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3710,Z7193,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3775,(R (R Z7261 u44 44) u108 108),(R u1 Z17 1)⟩,⟨(R u7 Z723 7),Z4734,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1740,Z5212,Z1740,Z1740⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z5769 u112 112),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4002,(R Z7442 u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨Z958,(R Z4874 u124 124),Z958,Z958⟩,⟨Z1879,(R Z5301 u124 124),Z1879,Z1879⟩,⟨(R Z2874 u120 120),(R Z6095 u52 52),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4235,(R (R Z7678 u44 44) u108 108),(R u65 Z418 65)⟩,⟨(R u7 Z1146 7),Z4975,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2042,Z5524,Z2042,Z2042⟩,⟨Z3326,(R Z6796 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z580,Z4570,Z7824,Z580⟩,⟨Z1487,(R Z5092 u84 84),Z1487,Z1487⟩,⟨Z2310,(R Z5673 u112 112),Z2310,Z2310⟩,⟨Z3550,(R Z6990 u52 52),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3818,(R Z7292 u52 52),(R u65 Z33 65)⟩,⟨(R u32 Z770 32),(R (R Z4761 u84 84) u112 112),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1760,Z5231,Z1760,Z1760⟩,⟨Z2649,(R Z5793 u120 120),Z2649,Z2649⟩⟩,⟨⟨Z295,(R Z4044 u124 124),Z7474,Z295⟩,⟨Z1032,(R Z4898 u120 120),Z1032,Z1032⟩,⟨Z1922,Z5445,Z1922,Z1922⟩,⟨(R u57 Z2946 57),(R (R Z6435 u44 44) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z470,Z4351,Z7713,Z470⟩,⟨(R u32 Z1191 32),Z5007,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u57 Z2086 57),Z5543,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3382,Z6857,Z3382,Z3382⟩⟩,⟨⟨Z618,(R Z4614 u124 124),(R Z7848 u52 52),Z618⟩,⟨(R u32 Z1559 32),(R Z5111 u84 84),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2403,Z5694,Z2403,Z2403⟩,⟨Z3617,Z7071,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,Z7348,(R u65 Z68 65)⟩,⟨(R u1 Z817 1),Z4802,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1797,(R Z5261 u112 112),Z1797,Z1797⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R Z5821 u112 112) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u71 Z329 71),Z4099,Z7515,(R u71 Z329 71)⟩,⟨Z1073,Z4923,Z1073,Z1073⟩,⟨(R Z1972 u110 110),Z5467,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z3034 57),(R (R Z6563 u28 28) u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z497,Z4475,(R (R (R Z7759 u28 28) u44 44) u108 108),Z497⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z5030,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨Z2131,(R Z5564 u124 124),Z2131,Z2131⟩,⟨Z3439,Z6895,Z3439,Z3439⟩⟩,⟨⟨Z649,(R Z4655 u112 112),Z649,Z649⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z5149 u84 84),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5722 u120 120),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3670,(R (R Z7154 u44 44) u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z163,Z3881,(R (R Z7394 u44 44) u108 108),Z163⟩,⟨(R Z888 u26 26),(R Z4842 u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1848,(R Z5282 u120 120),Z1848,Z1848⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z5845 u112 112) u124 124),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4166 u84 84),(R Z7610 u52 52),(R u71 Z361 71)⟩,⟨Z1105,Z4957,Z1105,Z1105⟩,⟨(R u71 Z2007 71),(R Z5488 u112 112),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u128 (R u127 Z3242 127) 128),(R (R Z6744 u44 44) u108 108),(R u128 (R u127 Z3242 127) 128),(R u128 (R u127 Z3242 127) 128)⟩⟩,⟨⟨Z538,(R Z4525 u112 112),Z7800,Z538⟩,⟨Z1376,(R Z5051 u120 120),Z1376,Z1376⟩,⟨Z2209,Z5654,Z2209,Z2209⟩,⟨Z3500,Z6938,Z3500,Z3500⟩⟩,⟨⟨Z680,(R Z4684 u120 120),Z680,Z680⟩,⟨Z1706,(R (R Z5172 u84 84) u112 112),Z1706,Z1706⟩,⟨(R u121 Z2548 121),(R Z5744 u120 120),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3716,(R Z7200 u52 52),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3782,(R Z7270 u52 52),(R u65 Z21 65)⟩,⟨(R u71 Z739 71),Z4741,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1746,Z5216,Z1746,Z1746⟩,⟨Z2632,Z5774,Z2632,Z2632⟩⟩,⟨⟨Z269,Z4018,(R (R Z7451 u28 28) u52 52),Z269⟩,⟨(R Z967 u84 84),(R Z4880 u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1897,(R Z5308 u124 124),Z1897,Z1897⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z6219 u44 44) u108 108),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4244 u120 120),(R (R Z7684 u44 44) u108 108),(R u65 Z431 65)⟩,⟨(R u71 Z1161 71),Z4992,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2048,Z5528,Z2048,Z2048⟩,⟨Z3339,(R Z6808 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z589,Z4576,(R (R Z7829 u44 44) u108 108),Z589⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z5097 u84 84),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨(R Z2320 u46 46),(R Z5678 u124 124),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3579,Z7017,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3827,Z7302,(R u1 Z38 1)⟩,⟨(R u32 Z775 32),Z4769,(R u32 Z775 32),(R u32 Z775 32)⟩,⟨Z1764,Z5248,Z1764,Z1764⟩,⟨Z2656,(R (R Z5799 u112 112) u120 120),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z316 7),Z4062,Z7482,(R u7 Z316 7)⟩,⟨Z1046,(R Z4906 u84 84),Z1046,Z1046⟩,⟨Z1928,(R Z5451 u120 120),Z1928,Z1928⟩,⟨(R u121 Z2956 121),(R Z6495 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u90 Z478 90),(R Z4361 u124 124),(R Z7721 u52 52),(R u90 Z478 90)⟩,⟨(R u32 Z1199 32),Z5013,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u57 Z2095 57),Z5547,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3388,(R (R Z6865 u44 44) u108 108),Z3388,Z3388⟩⟩,⟨⟨Z626,(R Z4623 u112 112),Z626,Z626⟩,⟨(R u127 Z1592 127),(R Z5130 u84 84),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2412,(R Z5702 u120 120),Z2412,Z2412⟩,⟨Z3632,(R Z7080 u52 52),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z88,Z3862,(R (R Z7360 u28 28) u52 52),Z88⟩,⟨(R u65 Z847 65),Z4808,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1813,(R Z5265 u120 120),Z1813,Z1813⟩,⟨(R (R (R Z2718 u84 84) u120 120) u124 124),(R Z5826 u124 124),(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R (R Z2718 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u71 Z333 71),Z4108,Z7532,(R u71 Z333 71)⟩,⟨Z1077,Z4928,Z1077,Z1077⟩,⟨(R (R Z1976 u110 110) u118 118),Z5473,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u121 Z3058 121),Z6653,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z514,Z4483,(R (R (R Z7765 u28 28) u44 44) u108 108),Z514⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5036 u112 112),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z5569 u112 112) u120 120),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3446,(R Z6907 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z653,(R Z4660 u112 112),Z653,Z653⟩,⟨(R u1 Z1666 1),(R (R Z5154 u84 84) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),Z5728,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3677,(R (R (R Z7168 u44 44) u52 52) u108 108),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z3947 u112 112),Z7412,(R Z188 u84 84)⟩,⟨(R u90 Z899 90),(R Z4852 u112 112),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1856,Z5287,Z1856,Z1856⟩,⟨Z2825,(R Z5855 u124 124),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4178 u84 84) u120 120),(R (R (R Z7628 u44 44) u52 52) u108 108),(R u71 Z365 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z4961,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u71 Z2016 71),Z5494,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u128 (R u127 Z3246 127) 128),(R (R Z6760 u44 44) u108 108),(R u128 (R u127 Z3246 127) 128),(R u128 (R u127 Z3246 127) 128)⟩⟩,⟨⟨Z544,Z4535,(R Z7806 u52 52),Z544⟩,⟨(R Z1389 u89 89),(R Z5059 u84 84),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2226,Z5658,Z2226,Z2226⟩,⟨Z3512,(R (R Z6942 u44 44) u108 108),Z3512,Z3512⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4688 u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1720,(R (R (R Z5176 u84 84) u112 112) u124 124),Z1720,Z1720⟩,⟨Z2560,(R (R Z5750 u120 120) u124 124),Z2560,Z2560⟩,⟨Z3735,(R (R Z7223 u44 44) u108 108),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3787,Z7278,(R u65 Z25 65)⟩,⟨(R u71 Z746 71),Z4746,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1752,Z5223,Z1752,Z1752⟩,⟨Z2640,Z5779,Z2640,Z2640⟩⟩,⟨⟨Z287,Z4026,Z7462,Z287⟩,⟨Z973,(R Z4885 u112 112),Z973,Z973⟩,⟨Z1903,Z5421,Z1903,Z1903⟩,⟨(R u57 Z2938 57),Z6331,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z453,Z4322,(R (R Z7695 u28 28) u52 52),Z453⟩,⟨(R u71 Z1169 71),Z4996,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2055,Z5533,Z2055,Z2055⟩,⟨Z3353,(R (R Z6825 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R Z596 u108 108),(R Z4583 u124 124),(R Z7835 u52 52),(R Z596 u108 108)⟩,⟨(R u62 (R u32 Z1515 32) 62),(R Z5103 u84 84),(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨Z2339,Z5683,Z2339,Z2339⟩,⟨Z3595,(R (R Z7027 u44 44) u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3831,Z7313,(R u1 Z42 1)⟩,⟨Z785,Z4775,Z785,Z785⟩,⟨Z1782,Z5252,Z1782,Z1782⟩,⟨Z2660,(R Z5805 u124 124),Z2660,Z2660⟩⟩,⟨⟨(R u71 Z320 71),Z4079,(R Z7491 u28 28),(R u71 Z320 71)⟩,⟨Z1054,(R Z4911 u84 84),Z1054,Z1054⟩,⟨(R (R Z1948 u46 46) u54 54),Z5456,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6513,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u90 Z482 90),(R Z4394 u112 112),(R (R (R Z7728 u44 44) u52 52) u108 108),(R u90 Z482 90)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5017,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u121 Z2115 121),Z5553,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3415,(R Z6872 u52 52),Z3415,Z3415⟩⟩,⟨⟨Z632,(R Z4638 u120 120),Z632,Z632⟩,⟨(R u127 Z1598 127),(R (R Z5135 u84 84) u120 120),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2440,Z5711,Z2440,Z2440⟩,⟨Z3644,(R (R Z7124 u44 44) u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3868,Z7378,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z859 u89 89),Z4814,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1817,(R Z5270 u112 112),Z1817,Z1817⟩,⟨(R Z2741 u54 54),(R Z5833 u124 124),(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4122 u84 84),(R (R (R Z7562 u44 44) u52 52) u108 108),(R u7 Z337 7)⟩,⟨Z1082,Z4932,Z1082,Z1082⟩,⟨(R u7 Z1986 7),Z5477,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z6691 u44 44) u108 108),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z520,Z4494,Z7777,Z520⟩,⟨Z1358,(R (R Z5040 u112 112) u124 124),Z1358,Z1358⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z5575 u124 124),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3456,(R (R Z6913 u44 44) u108 108),Z3456,Z3456⟩⟩,⟨⟨Z658,(R (R Z4667 u112 112) u124 124),Z658,Z658⟩,⟨(R u65 Z1692 65),(R Z5159 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2518 57),(R Z5734 u112 112),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3691,(R Z7186 u52 52),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z194,Z3974,(R Z7421 u52 52),Z194⟩,⟨(R Z913 u84 84),Z4860,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1865 u108 108),(R Z5292 u112 112),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2832,(R Z5864 u124 124),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z369 71),Z4206,(R (R (R Z7648 u28 28) u44 44) u108 108),(R u71 Z369 71)⟩,⟨Z1129,Z4967,Z1129,Z1129⟩,⟨(R u71 Z2022 71),Z5499,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 Z3256 127),Z6768,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z548,Z4556,(R (R Z7814 u44 44) u108 108),Z548⟩,⟨(R u90 Z1423 90),(R Z5064 u84 84),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R Z2236 u108 108),Z5664,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3521,(R Z6969 u52 52),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z707 7),(R Z4702 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,(R (R Z5181 u84 84) u124 124),Z1729,Z1729⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z5758 u120 120),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3741,(R Z7236 u52 52),Z3741,Z3741⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40760 ok40760)
