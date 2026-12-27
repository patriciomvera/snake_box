import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s32870 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424567) (lf 155653) (lf 155653)) (node (lf 8265006124671624773776) (lf 1117019160754192486) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8412634141899923931268) (lf 8486484168583169130568) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101304993) (lf 6272640659568023879692) (lf 15101304993) (lf 15101304993))) (node (node (lf 1155211) (lf 3482023) (lf 1155211) (lf 1155211)) (node (lf 26941055131685) (lf 8043645193033766928412) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114947140) (lf 8855464099248444571744) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 58830516477995) (lf 6493947550754970746902) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 11879587985) (lf 1008892087766876188) (lf 11879587985) (lf 11879587985)) (node (lf 1080969475564880016) (lf 8855401020266358947884) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 123709085556881) (lf 6272559592575707807752) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507191877809) (lf 828759098794573850) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6862900449933387776138) (lf 1116998270033264704) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356244527) (lf 9150548933142830039098) (lf 35738356244527) (lf 35738356244527)) (node (lf 50033349713947) (lf 7010555456314998652936) (lf 50033349713947) (lf 50033349713947)) (node (lf 3482023) (lf 8191246172719034187814) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597579) (lf 3440961) (lf 1597579) (lf 1597579)) (node (lf 6778363941) (lf 900822184887795736) (lf 6778363941) (lf 6778363941)) (node (lf 8486466157489704943750) (lf 8855491107652069310536) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772442787) (lf 7453376395475658784780) (lf 15772442787) (lf 15772442787))) (node (node (lf 95118293049477) (lf 3416479) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577765) (lf 8633995046589074866204) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886822541) (lf 747672312786239496) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 6272640665065582018582) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 981879286095626284) (lf 1220629) (lf 1220629)) (node (lf 12349489316) (lf 9150638997438796218412) (lf 12349489316) (lf 12349489316)) (node (lf 1728707) (lf 7305586267904576503816) (lf 1728707) (lf 1728707)) (node (lf 1007667) (lf 7674593220167616217120) (lf 1007667) (lf 1007667))) (node (node (lf 88521223397517) (lf 1117002667811340360) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819292319) (lf 7527172407557188288576) (lf 12819292319) (lf 12819292319)) (node (lf 6241869901) (lf 7305793433487435923464) (lf 6241869901) (lf 6241869901)) (node (lf 3211535) (lf 7453340386469849055280) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074084997) (lf 3359063) (lf 11074084997) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 981896874993221656) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512009) (lf 8855464088253328293964) (lf 13490512009) (lf 13490512009)) (node (lf 131407143526599) (lf 828747003763834900) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187975) (lf 105562176487448) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 9150620974244193681436) (lf 7449600047) (lf 7449600047)) (node (lf 7449862223) (lf 101165405478938) (lf 7449862223) (lf 7449862223)) (node (lf 16175177933) (lf 999900282413105174) (lf 16175177933) (lf 16175177933))) (node (node (lf 84022336846697872777953286) (lf 1008906381418037302) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 855785096552530070) (lf 9150503894947532996662) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 14832672917) (lf 6493974564656153624584) (lf 14832672917) (lf 14832672917)) (node (lf 7986667575) (lf 6494001601647080685604) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375596059) (lf 1053959969877868630) (lf 6375596059) (lf 6375596059)) (node (lf 106115221553312) (lf 8412697187890150195264) (lf 106115221553312) (lf 106115221553312)) (node (lf 53332690034775) (lf 7010429357724455305228) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522841) (lf 7453376422963449479230) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1368199) (lf 3539297) (lf 1368199) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 1117024657037197336) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314784459) (lf 9150639020528540401750) (lf 129207314784459) (lf 129207314784459)) (node (lf 8121016393) (lf 6494019607249497178132) (lf 8121016393) (lf 8121016393))) (node (node (lf 2214731789) (lf 136348502523928) (lf 2214731789) (lf 2214731789)) (node (lf 62126769446957) (lf 7896107278036934131756) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750395977) (lf 1071971068376105040) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192058031) (lf 6272631660065350516762) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1269787) (lf 1008908580441292858) (lf 1269787) (lf 1269787)) (node (lf 105015911276699) (lf 9150666024534118629430) (lf 105015911276699) (lf 105015911276699)) (node (lf 122609976533143) (lf 6272640657369000624136) (lf 122609976533143) (lf 122609976533143)) (node (lf 14020074998952721350716) (lf 828755801064947750) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 53328528777241) (lf 1053965467436007520) (lf 53328528777241) (lf 53328528777241)) (node (lf 55530505150531) (lf 8043699260418551283784) (lf 55530505150531) (lf 55530505150531)) (node (lf 14967038159) (lf 6493947545257412608012) (lf 14967038159) (lf 14967038159)) (lf 3277089)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 1117024658312331376) (lf 2886000675) (lf 2886000675)) (node (lf 98530627489893313900199942) (lf 8412724213885960978504) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859683) (lf 7305658327697637818380) (lf 1859683) (lf 1859683))) (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 59926403964941) (lf 8855301932278463594524) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510062301387) (lf 9150666047623862812768) (lf 121510062301387) (lf 121510062301387)) (node (lf 109412288167125515646877738) (lf 7674539171474529533974) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1543675923) (lf 1053928084040663068) (lf 1543675923) (lf 1543675923)) (node (lf 1532083) (lf 9150566939844758159404) (lf 1532083) (lf 1532083)) (node (lf 132505178546321) (lf 7305577260705321746440) (lf 132505178546321) (lf 132505178546321)) (node (lf 1085498367919390896) (lf 7453340374375221149722) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 8043618172539877081226) (lf 981894678989979720) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11732417495893667069982) (lf 8855446063959214129210) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 104576584816600607743361050) (lf 7674638242969750470664) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178761) (lf 828759099868315690) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611185285) (lf 1026926274868150296) (lf 11611185285) (lf 11611185285)) (node (lf 40136939708425) (lf 9150548943038434689100) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307497681061) (lf 5682272796012252938260) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 7526974222789667537028) (lf 3539325) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062946280693907620) (lf 8412697168098940895260) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898132620) (lf 720652914045222924) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315742765) (lf 7305658333195195957270) (lf 7315742765) (lf 7315742765))) (node (node (lf 1243008891726479364) (lf 1053936880133685292) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1499191) (lf 7379562420672666271798) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 8781325793804024987656) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395718072385586) (lf 828759099197227040) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 121506572181645) (lf 1008918476045942860) (lf 121506572181645) (lf 121506572181645)) (node (lf 1441187619047702576) (lf 8412616123096857378880) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6241755165) (lf 8781532959386884407304) (lf 6241755165) (lf 6241755165)) (node (lf 3326223) (lf 8191264192615101841456) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221601413) (lf 3440987) (lf 13221601413) (lf 13221601413)) (node (lf 3288653833) (lf 1117010363385823256) (lf 3288653833) (lf 3288653833)) (node (lf 14027399305) (lf 9150621000632472748108) (lf 14027399305) (lf 14027399305)) (node (lf 130857387704518) (lf 6272613642368306118676) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 1302667) (lf 117656804573208) (lf 1302667) (lf 1302667)) (node (lf 16040468655) (lf 8855256905078282829868) (lf 16040468655) (lf 16040468655)) (node (lf 16040730831) (lf 909818392046288934) (lf 16040730831) (lf 16040730831)) (node (lf 15906480301) (lf 7674755344256643710998) (lf 15906480301) (lf 15906480301))) (node (node (lf 819742003734659206) (lf 1053942377423388726) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953526455) (lf 8855419040162426601526) (lf 12953526455) (lf 12953526455)) (node (lf 52232641372183) (lf 7453205256490795139080) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007723) (lf 7674593222366639472676) (lf 1007723) (lf 1007723))) (node (node (lf 10805829787) (lf 1117010364661170262) (lf 10805829787) (lf 10805829787)) (node (lf 5033746499) (lf 8855446067257749012544) (lf 5033746499) (lf 5033746499)) (node (lf 12913148743045081579550) (lf 7674512144379207122956) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3277083) (lf 7674755370644922777670) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4899151881) (lf 3359083) (lf 4899151881) (lf 4899151881)) (node (lf 102816082665643) (lf 8412490002516081475612) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634004080183119200394) (lf 9150593986731289870426) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584129097) (lf 7453340371076686266388) (lf 7584129097) (lf 7584129097))) (node (node (lf 3288473609) (lf 819740903416971292) (lf 3288473609) (lf 3288473609)) (node (lf 91882494649641645491191824) (lf 8486403088396713525292) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53331750363153) (lf 5903588682303826657288) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040943823) (lf 7453223280784909303834) (lf 16040943823) (lf 16040943823))) (node (node (lf 85231410240267290920763402) (lf 1080966174479351866) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104466155454618) (lf 9150449853951027707962) (lf 104466155454618) (lf 104466155454618)) (node (lf 2040023) (lf 7231871349203642138632) (lf 2040023) (lf 2040023)) (node (lf 1949918) (lf 7010555472807673069606) (lf 1949918) (lf 1949918))) (node (node (lf 87045020344130017658339344) (lf 1035953267681312868) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13758931139) (lf 8633995070778330677320) (lf 13758931139) (lf 13758931139)) (node (lf 53332689952801) (lf 7305604284502109274124) (lf 53332689952801) (lf 53332689952801)) (lf 3195179)))) (node (node (node (node (lf 1335429) (lf 3162431) (lf 1335429) (lf 1335429)) (node (lf 15235063971) (lf 1053928081825431576) (lf 15235063971) (lf 15235063971)) (node (lf 127007486189767) (lf 9150593976835685220424) (lf 127007486189767) (lf 127007486189767)) (node (lf 15504023779) (lf 7231889365801174908940) (lf 15504023779) (lf 15504023779))) (node (node (lf 42334217805837) (lf 3449251) (lf 42334217805837) (lf 42334217805837)) (node (lf 90673421238057828838834188) (lf 8043681221830785957916) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130305886871749) (lf 8855491123045232099428) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407411962059) (lf 6493974572352735019030) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10134659219) (lf 1116978478823964700) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 8486529189186280128556) (lf 12282388643) (lf 12282388643)) (node (lf 8855378520966094717072) (lf 5682272789415183171592) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 958563) (lf 8781559990880253329434) (lf 958563) (lf 958563))) (node (node (lf 33537319477275) (lf 1026930675263766600) (lf 33537319477275) (lf 33537319477275)) (node (lf 106115691372703) (lf 8855464078357723643962) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610245001371) (lf 891813890416492552) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326217) (lf 7674638261661448142890) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3293511) (lf 4630585349) (lf 4630585349)) (node (lf 3691307043) (lf 963880277192015896) (lf 3691307043) (lf 3691307043)) (node (lf 5436416069) (lf 8855419052257054507084) (lf 5436416069) (lf 5436416069)) (node (lf 129757741858980) (lf 6493929535256949604372) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 139275) (lf 85770966892568) (lf 139275) (lf 139275)) (node (lf 3288719403) (lf 8486511165991677591580) (lf 3288719403) (lf 3288719403)) (node (lf 5436465227) (lf 738672810515529750) (lf 5436465227) (lf 5436465227)) (node (lf 7315693645) (lf 7010555464011580047382) (lf 7315693645) (lf 7315693645))) (node (node (lf 10537312389) (lf 864791193073483830) (lf 10537312389) (lf 10537312389)) (node (lf 11437512784544503578646) (lf 8043681236124437119030) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728709) (lf 6272586614173472079880) (lf 1728709) (lf 1728709)) (node (lf 15168323762) (lf 891813892027105312) (lf 15168323762) (lf 15168323762))) (node (node (lf 990878240020267148) (lf 1117004867103031372) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1441187618913386528) (lf 9150485886046581620800) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 14832853149) (lf 8781541966586139164680) (lf 14832853149) (lf 14832853149)) (node (lf 3162391) (lf 936856486981271620) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7231862348606289805445) (lf 3211615) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 401445) (lf 1026943867054456856) (lf 401445) (lf 401445)) (node (lf 58829040083011) (lf 8855419057754612645974) (lf 58829040083011) (lf 58829040083011)) (node (lf 1071983720075411622) (lf 7305631310497920057364) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1433735) (lf 125353386082328) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 8412553061706957799468) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 909820591069544490) (lf 14966972615) (lf 14966972615)) (node (lf 61030076833871) (lf 6493974574551758274586) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 7896026205551422750854) (lf 1116992772206690358) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 136352328261814) (lf 8634103147273783115830) (lf 136352328261814) (lf 136352328261814)) (node (lf 14430134471) (lf 6272631650169745866760) (lf 14430134471) (lf 14430134471)) (node (lf 1007709) (lf 7453250307880231714852) (lf 1007709) (lf 1007709))) (node (node (lf 10671579287) (lf 1053962168901124186) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 9150611986836148224064) (lf 15235326147) (lf 15235326147)) (node (lf 15101321431) (lf 828744804203675660) (lf 15101321431) (lf 15101321431)) (lf 3391773))) (node (node (node (lf 900799099506311300) (lf 3506539) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 129204361715875) (lf 8855256896282189807644) (lf 129204361715875) (lf 129204361715875)) (node (lf 1679437) (lf 9150612001129799385178) (lf 1679437) (lf 1679437)) (node (lf 827465) (lf 8191246162823429537812) (lf 827465) (lf 827465))) (node (node (lf 5436219409) (lf 900805696441352220) (lf 5436219409) (lf 5436219409)) (node (lf 106114751766673) (lf 8043699245025388494892) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085573325) (lf 828739306377019400) (lf 123709085573325) (lf 123709085573325)) (node (lf 8855513644349823500462) (lf 7305658335394219212826) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 87421711769747) (lf 1008911878707740736) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362575931) (lf 8265042167208377647162) (lf 4362575931) (lf 4362575931)) (node (lf 1843401) (lf 8191102041038283653128) (lf 1843401) (lf 1843401)) (node (lf 15973728446) (lf 891813892429758502) (lf 15973728446) (lf 15973728446))) (node (node (lf 123708011454623) (lf 1080989262411497483) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907840344261) (lf 8265105225299742343240) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401323032608) (lf 7010483400919983849484) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3326251)))) (node (node (node (node (lf 1335431) (lf 3309887) (lf 1335431) (lf 1335431)) (node (lf 12013887651) (lf 1080958476085461016) (lf 12013887651) (lf 12013887651)) (node (lf 7896134315035445444742) (lf 9150611991234194735176) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15772475619) (lf 7453277316283856453644) (lf 15772475619) (lf 15772475619))) (node (node (lf 81000834017453136398098442) (lf 3187075) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 95119232770189) (lf 8633977032190565351452) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323589) (lf 9150639029324633423974) (lf 130306155323589) (lf 130306155323589)) (node (lf 1071986469458690218) (lf 6125057705276382412822) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 14161207443) (lf 900814492802809900) (lf 14161207443) (lf 14161207443)) (node (lf 12416606373) (lf 8634112148975479734316) (lf 12416606373) (lf 12416606373)) (node (lf 1728595) (lf 6493929528659879837704) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 6494001599448057430048) (lf 974947) (lf 974947))) (node (node (lf 85837127663781805736280076) (lf 1053952273296474184) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819325111) (lf 9150620990736868098106) (lf 12819325111) (lf 12819325111)) (node (lf 990912328639266970) (lf 1071957875511640072) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260685) (lf 7453376411968333201450) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483200005) (lf 3490125) (lf 2483200005) (lf 2483200005)) (node (lf 819750800901554310) (lf 1035937872303685656) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13490512069) (lf 8855446073854818779212) (lf 13490512069) (lf 13490512069)) (node (lf 1892455) (lf 8191029990041315360788) (lf 1892455) (lf 1892455))) (node (node (lf 385055) (lf 100064618266648) (lf 385055) (lf 385055)) (node (lf 4228243499) (lf 8634103132980131954716) (lf 4228243499) (lf 4228243499)) (node (lf 5302214727) (lf 101165137092630) (lf 5302214727) (lf 5302214727)) (node (lf 15906726117) (lf 882806692101259286) (lf 15906726117) (lf 15906726117))) (node (node (lf 1237015) (lf 963870384875814966) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 8633977046484216512566) (lf 105015777091751) (lf 105015777091751)) (node (lf 14161584277) (lf 7453178234893030866952) (lf 14161584277) (lf 14161584277)) (node (lf 8121147479) (lf 7453376406470775062560) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214846487) (lf 1026938371845161046) (lf 2214846487) (lf 2214846487)) (node (lf 106115288670369) (lf 9150503900445091135552) (lf 106115288670369) (lf 106115288670369)) (node (lf 1810637) (lf 8191291192222633558024) (lf 1810637) (lf 1810637)) (node (lf 3293463) (lf 999907981276201030) (lf 3293463) (lf 3293463)))) (node (node (node (lf 319495) (lf 3408225) (lf 319495) (lf 319495)) (node (lf 32438747504683) (lf 1080989262411497496) (lf 32438747504683) (lf 32438747504683)) (node (lf 113813212455107) (lf 8634103164865969160278) (lf 113813212455107) (lf 113813212455107)) (node (lf 843877) (lf 6272640663966070390804) (lf 843877) (lf 843877))) (node (node (lf 1695919) (lf 128651921014808) (lf 1695919) (lf 1695919)) (node (lf 4362477615) (lf 8486367059599694495788) (lf 4362477615) (lf 4362477615)) (node (lf 44535523156041) (lf 1071953476592713776) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192090855) (lf 7305631313796454940698) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 18143619751945) (lf 900822189384204346) (lf 18143619751945) (lf 18143619751945)) (node (lf 94905178124558541550665770) (lf 8855473083357955145782) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14430036119) (lf 7305649318299359805448) (lf 14430036119) (lf 14430036119)) (node (lf 958525) (lf 909828290805055524) (lf 958525) (lf 958525))) (node (node (lf 14966579351) (lf 1026943869403299936) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 8855491103254022799424) (lf 14161633475) (lf 14161633475)) (node (lf 14967070935) (lf 5903651734897633214476) (lf 14967070935) (lf 14967070935)) (lf 3522845))) (node (node (node (lf 106507) (lf 3309935) (lf 106507) (lf 106507)) (node (lf 8633913991695816810634) (lf 8855274910680699322396) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 42336231399437) (lf 9150639022727563657306) (lf 42336231399437) (lf 42336231399437)) (node (lf 991305) (lf 5903651740395191353366) (lf 991305) (lf 991305))) (node (node (lf 14026940557) (lf 963856091493089308) (lf 14026940557) (lf 14026940557)) (node (lf 864788446912544912) (lf 8855355984270085161004) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 132506252353743) (lf 7453115184498247565320) (lf 132506252353743) (lf 132506252353743)) (node (lf 7583965233) (lf 828755800259641370) (lf 7583965233) (lf 7583965233))) (node (node (lf 120407060603027) (lf 1035933476740448320) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362575901) (lf 8855337977568157040698) (lf 4362575901) (lf 4362575901)) (node (lf 136354475983048) (lf 7010528434717234380808) (lf 136354475983048) (lf 136354475983048)) (node (lf 3227907) (lf 7305793449980110340134) (lf 3227907) (lf 3227907))) (node (node (lf 123708011454609) (lf 1053968765970890854) (lf 123708011454609) (lf 123708011454609)) (node (lf 15369609413) (lf 8855401035659521736776) (lf 15369609413) (lf 15369609413)) (node (lf 15101321425) (lf 6272631652368769122316) (lf 15101321425) (lf 15101321425)) (lf 3457325))))) (node (node (node (node (node (lf 286725) (lf 3522871) (lf 286725) (lf 286725)) (node (lf 1008911880453079184) (lf 1080992562758418538) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1630279) (lf 8634058121173113978952) (lf 1630279) (lf 1630279)) (node (lf 123709890896033) (lf 6494001588452941152268) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1269899) (lf 3359091) (lf 1269899) (lf 1269899)) (node (lf 26941055131661) (lf 8412580074508629049372) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114947084) (lf 9150612004428334268512) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 109412288176133265261609034) (lf 828747003898052630) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 14027071633) (lf 1026906486007955484) (lf 14027071633) (lf 14027071633)) (node (lf 1080969475564863632) (lf 9150548925446248644652) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 132505178579089) (lf 6493920521460625080328) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057660081) (lf 7010555466210603302938) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 8043492070650799079562) (lf 918844284206678088) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356244511) (lf 8634058113476532584506) (lf 35738356244511) (lf 35738356244511)) (node (lf 104576584825608357357961290) (lf 7231916385199915925512) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3514795) (lf 7674755353052736733222) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 3473729) (lf 1335443) (lf 1335443)) (node (lf 11611185315) (lf 1053944574500093976) (lf 11611185315) (lf 11611185315)) (node (lf 1646665) (lf 9150639012831959007304) (lf 1646665) (lf 1646665)) (node (lf 8634112179769926238370) (lf 7674755338759085572108) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 112710479093893) (lf 3441021) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304007577741) (lf 8855355975473992138780) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132676) (lf 891787500862357512) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584194667) (lf 6494001593950499291158) (lf 7584194667) (lf 7584194667))) (node (node (lf 15944596496403) (lf 1008900883859898412) (lf 15944596496403) (lf 15944596496403)) (node (lf 12349489300) (lf 9150666019036560490540) (lf 12349489300) (lf 12349489300)) (node (lf 1728659) (lf 7453160220494521352200) (lf 1728659) (lf 1728659)) (node (lf 811091) (lf 6494019613846566944800) (lf 811091) (lf 811091))) (node (node (lf 88521223348365) (lf 1117002666804314123) (lf 88521223348365) (lf 88521223348365)) (node (lf 7084410014100092207262) (lf 7896107289032050409536) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6241869853) (lf 7453367386077380771848) (lf 6241869853) (lf 6241869853)) (node (lf 3244303) (lf 7453367408067613327408) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221568645) (lf 3424599) (lf 13221568645) (lf 13221568645)) (node (lf 3288653861) (lf 1026932871938015256) (lf 3288653861) (lf 3288653861)) (node (lf 14027399365) (lf 9150611993433217990732) (lf 14027399365) (lf 14027399365)) (node (lf 131407143526567) (lf 7010456383720266088468) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302673) (lf 109960223064088) (lf 1302673) (lf 1302673)) (node (lf 11879702699) (lf 9150638988642703196188) (lf 11879702699) (lf 11879702699)) (node (lf 14027448523) (lf 909811794976522266) (lf 14027448523) (lf 14027448523)) (node (lf 16175177901) (lf 7453340372176197894166) (lf 16175177901) (lf 16175177901))) (node (node (lf 84023517438318590189256710) (lf 1026920779927552054) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 828762948696850582) (lf 8486466144289054965814) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 120960373522580) (lf 828750301493461000) (lf 120960373522580) (lf 120960373522580)) (node (lf 2039929) (lf 828753601907441700) (lf 2039929) (lf 2039929))) (node (node (lf 4228112407) (lf 1080981567373705302) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 8855419045659984740416) (lf 1597507) (lf 1597507)) (node (lf 53332690034767) (lf 7231790286609372577804) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162395) (lf 7674755366246876266558) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1630343) (lf 3375461) (lf 1630343) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 6862963500321660567580) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410416439491) (lf 9150666042126304673878) (lf 120410416439491) (lf 120410416439491)) (node (lf 991335) (lf 7453250299084138692628) (lf 991335) (lf 991335))) (node (node (lf 3288473613) (lf 136348770959384) (lf 3288473613) (lf 3288473613)) (node (lf 4362477585) (lf 8043681230626878980140) (lf 4362477585) (lf 4362477585)) (node (lf 62127843418185) (lf 5460866824533992112136) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194319) (lf 6493992588950267789338) (lf 16175194319) (lf 16175194319))) (node (node (lf 32437673631771) (lf 1026922978950807610) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911211163) (lf 7379562422871689527354) (lf 105015911211163) (lf 105015911211163)) (node (lf 999917328870719638) (lf 6494001586253917896712) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1941725) (lf 7010528451209908797478) (lf 1941725) (lf 1941725))) (node (node (lf 53330676293661) (lf 1080987064931844192) (lf 53330676293661) (lf 53330676293661)) (node (lf 55530505183301) (lf 8265060189303468556360) (lf 55530505183301) (lf 55530505183301)) (node (lf 14967038111) (lf 828747003226963980) (lf 14967038111) (lf 14967038111)) (lf 3227943)))) (node (node (node (node (lf 1106053) (lf 3473723) (lf 1106053) (lf 1106053)) (node (lf 11208532131) (lf 900805692213133336) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 8486511190180933402696) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6913040483) (lf 7453232280287582666764) (lf 6913040483) (lf 6913040483))) (node (node (lf 42334217707533) (lf 3375481) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941055082509) (lf 9150449837458353291292) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323595) (lf 8634112179761805312100) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407546245323) (lf 6051252714582900473878) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1812111379) (lf 1080949681536499740) (lf 1812111379) (lf 1812111379)) (node (lf 1466531) (lf 8412724198492798189612) (lf 1466531) (lf 1466531)) (node (lf 132506252353681) (lf 7453151213295266594824) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507124760752) (lf 7674701303260138422298) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1286173) (lf 981894679258415176) (lf 1286173) (lf 1286173)) (node (lf 11732412989545260630046) (lf 9150593969139103825978) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610379350171) (lf 8191147077034557440008) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211529) (lf 7010555475006696325162) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3211591) (lf 1089541) (lf 1089541)) (node (lf 15369347237) (lf 1053947873035026456) (lf 15369347237) (lf 15369347237)) (node (lf 5436416071) (lf 8412697194487219961932) (lf 5436416071) (lf 5436416071)) (node (lf 125909316706469) (lf 5903633724897170210836) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7527046280383705464964) (lf 3383707) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062946280693907596) (lf 8855419025868775440412) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854107422429315212) (lf 720652914447876108) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194661) (lf 7453232285785140805654) (lf 7584194661) (lf 7584194661))) (node (node (lf 10537312403) (lf 1080958477897957420) (lf 10537312403) (lf 10537312403)) (node (lf 30239992635415) (lf 9150449851752004452406) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698569923) (lf 5903651732698609958920) (lf 14698569923) (lf 14698569923)) (node (lf 1859795) (lf 7453277327278972731424) (lf 1859795) (lf 1859795))) (node (node (lf 720662262378037388) (lf 1026932874555457612) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1441187619047702560) (lf 8486403099391829803072) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15101305051) (lf 7453376393276635529224) (lf 15101305051) (lf 15101305051)) (node (lf 3178773) (lf 882809992917844030) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074183301) (lf 3473755) (lf 11074183301) (lf 11074183301)) (node (lf 401447) (lf 1026940568519524376) (lf 401447) (lf 401447)) (node (lf 936859236700815496) (lf 8855491109851092566092) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130857387704486) (lf 6493974571253223391252) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 1433739) (lf 119855827861528) (lf 1433739) (lf 1433739)) (node (lf 11745452199) (lf 9150404810258172526636) (lf 11745452199) (lf 11745452199)) (node (lf 13893198023) (lf 909818392448942118) (lf 13893198023) (lf 13893198023)) (node (lf 8855504637150434525356) (lf 6051252716781923729434) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 963857191810515078) (lf 1053942377691824182) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16711622839) (lf 9150566945342316298294) (lf 16711622839) (lf 16711622839)) (node (lf 12618104422856248672278) (lf 7674566185375712411656) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1007707) (lf 8191102056431446442020) (lf 1007707) (lf 1007707))) (node (node (lf 10805829783) (lf 1008926172627337306) (lf 10805829783) (lf 10805829783)) (node (lf 13356277955) (lf 9150593972437638709312) (lf 13356277955) (lf 13356277955)) (node (lf 123710025195735) (lf 5682272791614206427148) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293467) (lf 8191264204709729747014) (lf 3293467) (lf 3293467)))) (node (node (node (lf 79791760533807327459983364) (lf 3391851) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129204361732267) (lf 8855211860285916020764) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634058124478226456714) (lf 8486529214475047567450) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 925797) (lf 7453367392674450538516) (lf 925797) (lf 925797))) (node (node (lf 5435957257) (lf 837755301926486044) (lf 5435957257) (lf 5435957257)) (node (lf 106114751783085) (lf 8633977040986658373676) (lf 106114751783085) (lf 106114751783085)) (node (lf 101553310987325458780586000) (lf 6124949611188743929864) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040943791) (lf 6272640667264605274138) (lf 16040943791) (lf 16040943791))) (node (node (lf 85232590831888008332066826) (lf 1116994971498381370) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104466155389082) (lf 7527172404258653405242) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101255881) (lf 7305658325498614562824) (lf 15101255881) (lf 15101255881)) (node (lf 1949886) (lf 7453277330577507614758) (lf 1949886) (lf 1949886))) (node (node (lf 87046200935750735069642768) (lf 1035953267949748324) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125907840311491) (lf 8855355999663247949896) (lf 125907840311491) (lf 125907840311491)) (node (lf 1585320401457348688) (lf 7453178237092054122508) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3244331)))) (node (node (node (node (lf 1597573) (lf 3211583) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 1116978477548142616) (lf 11476983971) (lf 11476983971)) (node (lf 127008023060679) (lf 8486529204579442917448) (lf 127008023060679) (lf 127008023060679)) (node (lf 15772459235) (lf 7453250294686092181516) (lf 15772459235) (lf 15772459235))) (node (node (lf 80999653353768227677749252) (lf 3473785) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90673421238059478307602444) (lf 8265042150715703230492) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 112713566560397) (lf 9150639028225121796196) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411962027) (lf 828750302432985110) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10403094675) (lf 819749699509993516) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 8634103141776224976940) (lf 12282388627) (lf 12282388627)) (node (lf 8855446076609906966672) (lf 5903633718300100444168) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 958547) (lf 6125057710773940551712) (lf 958547) (lf 958547))) (node (node (lf 15944730714125) (lf 1026930675532202056) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575607) (lf 9150611983537613340730) (lf 12953575607) (lf 12953575607)) (node (lf 999920078253867210) (lf 909828288926007304) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178765) (lf 909828291207708714) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409392645) (lf 3195211) (lf 1409392645) (lf 1409392645)) (node (lf 6912663591) (lf 981894675969933336) (lf 6912663591) (lf 6912663591)) (node (lf 4899512329) (lf 9150566957436944203852) (lf 4899512329) (lf 4899512329)) (node (lf 125909249589412) (lf 828744804740546580) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 253969) (lf 85771235328024) (lf 253969) (lf 253969)) (node (lf 3288719399) (lf 8855446047466539712540) (lf 3288719399) (lf 3288719399)) (node (lf 5436465223) (lf 747680009770287126) (lf 5436465223) (lf 5436465223)) (node (lf 7315693613) (lf 7453277321781414592534) (lf 7315693613) (lf 7315693613))) (node (node (lf 10537312389) (lf 900819990092513334) (lf 10537312389) (lf 10537312389)) (node (lf 11437512780695877238806) (lf 8265042165009354391606) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1728661) (lf 828747002958528520) (lf 1728661) (lf 1728661)) (node (lf 991349) (lf 909828290536620064) (lf 991349) (lf 991349))) (node (node (lf 990879889489035404) (lf 981902375571374166) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 106115691389105) (lf 8043699256020504772672) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843421) (lf 7674755336560062316552) (lf 1843421) (lf 1843421)) (node (lf 3211543) (lf 999906881764573252) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1105927) (lf 3244383) (lf 1105927) (lf 1105927)) (node (lf 303113) (lf 1035951066443415576) (lf 303113) (lf 303113)) (node (lf 58829979623499) (lf 8412724221582542372950) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584145509) (lf 7453205263087864905748) (lf 7584145509) (lf 7584145509))) (node (node (lf 1695879) (lf 125353654517784) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 8855274919476792344620) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 101166881873968) (lf 16040714439) (lf 16040714439)) (node (lf 110620845065368920025317422) (lf 828750302701420570) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 18143619768341) (lf 1116992772475125814) (lf 18143619768341) (lf 18143619768341)) (node (lf 1531963) (lf 8855464076158700388406) (lf 1531963) (lf 1531963)) (node (lf 14430134423) (lf 6493992579054663139336) (lf 14430134423) (lf 14430134423)) (node (lf 1007677) (lf 828759099465662500) (lf 1007677) (lf 1007677))) (node (node (lf 12819095707) (lf 1080983766665396314) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 8634112159970596012096) (lf 13624729795) (lf 13624729795)) (node (lf 15101321423) (lf 7231799293808627335180) (lf 15101321423) (lf 15101321423)) (lf 3440925))) (node (node (node (lf 109960357789828) (lf 3539307) (lf 109960357789828) (lf 109960357789828)) (node (lf 129205167022243) (lf 9150404801462079504412) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388921925) (lf 8634112174264247173210) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121098313) (lf 7674755343157132083220) (lf 8121098313) (lf 8121098313))) (node (node (lf 9731940489) (lf 900805696709787676) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607917) (lf 8412634126500250615852) (lf 132504104607917) (lf 132504104607917)) (node (lf 132505178595533) (lf 7010393326728413020168) (lf 132505178595533) (lf 132505178595533)) (node (lf 1974385) (lf 7453232287984164061210) (lf 1974385) (lf 1974385))) (node (node (lf 102815008792731) (lf 1026926277217255488) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094124077) (lf 8412616119798322495546) (lf 4094124077) (lf 4094124077)) (node (lf 2040033) (lf 8781397851398063046664) (lf 2040033) (lf 2040033)) (node (lf 3187075) (lf 909828290939273254) (lf 3187075) (lf 3187075))) (node (node (lf 106113677893777) (lf 1080989264223535204) (lf 106113677893777) (lf 106113677893777)) (node (lf 15369576645) (lf 8412679177889687191624) (lf 15369576645) (lf 15369576645)) (node (lf 15101321437) (lf 7231844329804901122060) (lf 15101321437) (lf 15101321437)) (lf 3375405)))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 15235113123) (lf 1116987273641295896) (lf 15235113123) (lf 15235113123)) (node (lf 8486430125394151096454) (lf 8634112164368642523208) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15504007363) (lf 909828289194442764) (lf 15504007363) (lf 15504007363))) (node (node (lf 95118293082253) (lf 3219847) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739125925) (lf 8855337961075482624028) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724033677) (lf 9150666050922397696102) (lf 114912724033677) (lf 114912724033677)) (node (lf 1071986469458493610) (lf 6272631657866327261206) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 12013756563) (lf 918828891043889196) (lf 12013756563) (lf 12013756563)) (node (lf 12416606357) (lf 8855473077860397006892) (lf 12416606357) (lf 12416606357)) (node (lf 6107619411) (lf 828744803935240200) (lf 6107619411) (lf 6107619411)) (node (lf 974931) (lf 828753601639006240) (lf 974931) (lf 974931))) (node (node (lf 85837127663780156267462668) (lf 1080973870792310856) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819325103) (lf 8855491099955487916090) (lf 12819325103) (lf 12819325103)) (node (lf 999919527894007962) (lf 7305766411889671651336) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293453) (lf 7674755355251759988778) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630683653) (lf 3178833) (lf 4630683653) (lf 4630683653)) (node (lf 1035923583015338118) (lf 1053952271081603096) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 110514274869385) (lf 9150593979034708475980) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927751) (lf 5903651739295679725588) (lf 7449927751) (lf 7449927751))) (node (node (lf 647215) (lf 100064886702104) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 8855464061865049227292) (lf 7449468971) (lf 7449468971)) (node (lf 6375989323) (lf 936831193717538838) (lf 6375989323) (lf 6375989323)) (node (lf 15906726093) (lf 891813891356016662) (lf 15906726093) (lf 15906726093))) (node (node (lf 17044108140563) (lf 981884783385329718) (lf 17044108140563) (lf 17044108140563)) (node (lf 105015777091735) (lf 8855337975369133785142) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810629) (lf 6051252706886319079432) (lf 1810629) (lf 1810629)) (node (lf 8121147447) (lf 7674755349754201849888) (lf 8121147447) (lf 8121147447))) (node (node (lf 6375612447) (lf 1026938372113596502) (lf 6375612447) (lf 6375612447)) (node (lf 106115624272048) (lf 8412679173491640680512) (lf 106115624272048) (lf 106115624272048)) (node (lf 1810589) (lf 5534689831825006821388) (lf 1810589) (lf 1810589)) (node (lf 3408153) (lf 936859785516154954) (lf 3408153) (lf 3408153)))) (node (node (node (lf 581639) (lf 3440993) (lf 581639) (lf 581639)) (node (lf 58827831877675) (lf 1117018059967332376) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410416455883) (lf 8855464093750886432854) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121098343) (lf 6494001592850987663380) (lf 8121098343) (lf 8121098343))) (node (node (lf 7600842271574581133446) (lf 128652189450264) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4362477613) (lf 8855301941074556616748) (lf 4362477613) (lf 4362477613)) (node (lf 53331750412365) (lf 107764488560708) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194347) (lf 7453205266386399789082) (lf 16175194347) (lf 16175194347))) (node (node (lf 1261025489527685140) (lf 918836587893719098) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 94905178124558541550665754) (lf 9150620988537844842550) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122609976631495) (lf 7453223270889304653832) (lf 122609976631495) (lf 122609976631495)) (node (lf 893021) (lf 7453340379872779288612) (lf 893021) (lf 893021))) (node (node (lf 14966841503) (lf 1026943869671735392) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 9150639008433912496192) (lf 15235375299) (lf 15235375299)) (node (lf 122610245099679) (lf 6051225687487578062860) (lf 122610245099679) (lf 122610245099679)) (lf 3178785))) (node (node (node (lf 221195) (lf 3342703) (lf 221195) (lf 221195)) (node (lf 8633913990596238000266) (lf 9150422815860589019164) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928551710733) (lf 9150666044325327929434) (lf 59928551710733) (lf 59928551710733)) (node (lf 1925227) (lf 6051225692985136201750) (lf 1925227) (lf 1925227))) (node (node (lf 10805715081) (lf 981870489734168604) (lf 10805715081) (lf 10805715081)) (node (lf 1080969475564880044) (lf 9150503889449974857772) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 123709085556937) (lf 7674476113383164837896) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488510795824) (lf 7010528444612839030810) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 120409073885339) (lf 1080969472745799744) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094009373) (lf 9150485882748046737466) (lf 4094009373) (lf 4094009373)) (node (lf 1794139) (lf 7305676339897124077576) (lf 1794139) (lf 1794139)) (node (lf 3252619) (lf 7453367402570055188518) (lf 3252619) (lf 3252619))) (node (node (lf 864779649745649808) (lf 1080990363466727526) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13758931077) (lf 9150548940839411433544) (lf 13758931077) (lf 13758931077)) (node (lf 15101321377) (lf 6493992581253686394892) (lf 15101321377) (lf 15101321377)) (lf 3309873))))) (node (node (node (node (node (lf 286739) (lf 3359035) (lf 286739) (lf 286739)) (node (lf 1008911880453062800) (lf 1117021359777448042) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 56630687899719) (lf 8855419050058031251528) (lf 56630687899719) (lf 56630687899719)) (node (lf 15101206689) (lf 828753600296828940) (lf 15101206689) (lf 15101206689))) (node (node (lf 1400971) (lf 3424627) (lf 1400971) (lf 1400971)) (node (lf 24741897609229) (lf 8486367050803601473564) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939107644646129676) (lf 9150621011627589025888) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 109412288176133265261609002) (lf 7010456384819777716246) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 14027202705) (lf 1026906486276390940) (lf 14027202705) (lf 14027202705)) (node (lf 3959873587) (lf 8412697176895033917484) (lf 3959873587) (lf 3959873587)) (node (lf 132506252353737) (lf 828743704423596040) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507124990160) (lf 7453277323980437848090) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 8043618172539944263818) (lf 918844284475113544) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 96111964126363120197550110) (lf 9150566947541339553850) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 104576584825608357357961242) (lf 7305703361494888349704) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3547567) (lf 8191264187117543702566) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3506497) (lf 1597587) (lf 1597587)) (node (lf 125905692565667) (lf 1116994970222805016) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453701) (lf 9150666034429723279432) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876069) (lf 8191264172823892541452) (lf 1876069) (lf 1876069))) (node (node (lf 112711552966797) (lf 3473789) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739076749) (lf 9150503880653881835548) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 909801899371872264) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315742821) (lf 828753600967917590) (lf 7315742821) (lf 7315742821))) (node (node (lf 10182728842672787832836) (lf 1026915282369413164) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11946721428) (lf 7379535399074901999670) (lf 11946721428) (lf 11946721428)) (node (lf 14698602707) (lf 7674521149379438624776) (lf 14698602707) (lf 14698602707)) (node (lf 811059) (lf 828755800662294560) (lf 811059) (lf 811059))) (node (node (lf 121506840682645) (lf 1117002668079775816) (lf 121506840682645) (lf 121506840682645)) (node (lf 1581121) (lf 8043681241621995257920) (lf 1581121) (lf 1581121)) (node (lf 6510321741) (lf 7674728314962298044424) (lf 6510321741) (lf 6510321741)) (node (lf 3260687) (lf 7453376415266868084784) (lf 3260687) (lf 3260687)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 10000375941) (lf 10000375941)) (node (lf 2617548809) (lf 1053954470104891416) (lf 2617548809) (lf 2617548809)) (node (lf 114912455598217) (lf 8634112166567665778764) (lf 114912455598217) (lf 114912455598217)) (node (lf 127008828350631) (lf 7305604288900155785236) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433745) (lf 112159246352408) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 9150666010240467468316) (lf 11879702695) (lf 11879702695)) (node (lf 14027448519) (lf 101165808132128) (lf 14027448519) (lf 14027448519)) (node (lf 15906676941) (lf 7453367393773962166294) (lf 15906676941) (lf 15906676941))) (node (node (lf 84023517546408279781031942) (lf 1035927978913873974) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 855785096552431766) (lf 8855401025763917086774) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1761367) (lf 7231844327605877866504) (lf 1761367) (lf 1761367)) (node (lf 206716307161204) (lf 7305658340891777351716) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 6375596055) (lf 1080981567642140758) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 9150566950839874437184) (lf 4765294659) (lf 4765294659)) (node (lf 53332690034719) (lf 7305577262904345001996) (lf 53332690034719) (lf 53332690034719)) (node (lf 3195163) (lf 8781560010671462629438) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1122313) (lf 3457381) (lf 1122313) (lf 1122313)) (node (lf 90068884532267570048622602) (lf 7084324429206577840156) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129207314768067) (lf 8412724223781565628506) (lf 129207314768067) (lf 129207314768067)) (node (lf 843849) (lf 7453277320681902964756) (lf 843849) (lf 843849))) (node (node (lf 5435957261) (lf 774704907143184412) (lf 5435957261) (lf 5435957261)) (node (lf 7583834161) (lf 8265042159511796252716) (lf 7583834161) (lf 7583834161)) (node (lf 62128917192781) (lf 5534653800828964536328) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194287) (lf 828752501724708890) (lf 16175194287) (lf 16175194287))) (node (node (lf 32437539397651) (lf 1035930178205564986) (lf 32437539397651) (lf 32437539397651)) (node (lf 102816351084699) (lf 8486367067296275890234) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843415) (lf 828753600028393480) (lf 1843415) (lf 1843415)) (node (lf 1933532) (lf 7453250308979743342630) (lf 1933532) (lf 1933532))) (node (node (lf 35736342700049) (lf 1117015861950873696) (lf 35736342700049) (lf 35736342700049)) (node (lf 13490495683) (lf 8412634141893413404744) (lf 13490495683) (lf 13490495683)) (node (lf 8265145767599913156766) (lf 7010456379322219577356) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3260711)))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 1138821) (lf 1138821)) (node (lf 11476967587) (lf 1026906483658555416) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768159698950) (lf 8634085142770878251080) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181475939) (lf 6494019602851450667020) (lf 7181475939) (lf 7181475939))) (node (node (lf 42333143932933) (lf 3408249) (lf 42333143932933) (lf 42333143932933)) (node (lf 90673421238059478307651620) (lf 7527172387765978988572) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724082829) (lf 8855473108646722584676) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407546245291) (lf 6125039690877872898070) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1812127763) (lf 1080949681804935196) (lf 1812127763) (lf 1812127763)) (node (lf 1466515) (lf 8855446056262632734764) (lf 1466515) (lf 1466515)) (node (lf 8855446076609906966728) (lf 7674512142180183867400) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132506990543024) (lf 7674755346455666966554) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 18143888236565) (lf 1008916276754251848) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691405495) (lf 8486529196882861523002) (lf 106115691405495) (lf 106115691405495)) (node (lf 122610245066955) (lf 855785093397463048) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227913) (lf 7305703380186586021930) (lf 3227913) (lf 3227913)))) (node (node (node (lf 872488965) (lf 3227975) (lf 872488965) (lf 872488965)) (node (lf 15369281669) (lf 1116998268757737496) (lf 15369281669) (lf 15369281669)) (node (lf 44535120453641) (lf 8486484170782192386124) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307497435301) (lf 6124994653782087483412) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7527046286980976582794) (lf 85771235328007) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062944631225090188) (lf 9150566931048665137180) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898083468) (lf 720658411603361814) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194637) (lf 8191102048734865047574) (lf 7584194637) (lf 7584194637))) (node (node (lf 10537312403) (lf 1116987274916986924) (lf 10537312403) (lf 10537312403)) (node (lf 34638307581975) (lf 7527172402059630149686) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569875) (lf 6051225685288554807304) (lf 14698569875) (lf 14698569875)) (node (lf 1859763) (lf 855785095008075808) (lf 1859763) (lf 1859763))) (node (node (lf 990879889489084564) (lf 1053954472319729740) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11806208975238779502624) (lf 8633977051981774651456) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1810651) (lf 7674737322161552801800) (lf 1810651) (lf 1810651)) (node (lf 3195157) (lf 909831590682116158) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221666949) (lf 3490139) (lf 13221666949) (lf 13221666949)) (node (lf 319497) (lf 1080983764853276696) (lf 319497) (lf 319497)) (node (lf 1663051) (lf 9150639015030982262860) (lf 1663051) (lf 1663051)) (node (lf 127008761233574) (lf 828750302298767380) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 1695883) (lf 119856096296984) (lf 1695883) (lf 1695883)) (node (lf 12819226795) (lf 7084387488397454164012) (lf 12819226795) (lf 12819226795)) (node (lf 14966972619) (lf 936839989810561062) (lf 14966972619) (lf 14966972619)) (node (lf 1957999) (lf 6125039693076896153626) (lf 1957999) (lf 1957999))) (node (node (lf 963870385950048390) (lf 1080963975187660854) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136902151184567) (lf 8855446061760190873654) (lf 136902151184567) (lf 136902151184567)) (node (lf 103367511432038389123694614) (lf 8191075019440519381000) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1007675) (lf 6494019616045590200356) (lf 1007675) (lf 1007675))) (node (node (lf 12819112095) (lf 1026940571136852058) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 8486529200181396406336) (lf 13624713411) (lf 13624713411)) (node (lf 15101321435) (lf 5903633720499123699724) (lf 15101321435) (lf 15101321435)) (node (lf 3326235) (lf 8781560015069509140550) (lf 3326235) (lf 3326235)))) (node (node (node (lf 79174032212100) (lf 3441003) (lf 79174032212100) (lf 79174032212100)) (node (lf 102815948431523) (lf 9150359765465805717532) (lf 102815948431523) (lf 102815948431523)) (node (lf 8634058123378647646346) (lf 8634103167064992415834) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8121000009) (lf 7674728321559367811092) (lf 8121000009) (lf 8121000009))) (node (node (lf 3288604689) (lf 864776899422322716) (lf 3288604689) (lf 3288604689)) (node (lf 132503030849709) (lf 8855337969871575646252) (lf 132503030849709) (lf 132503030849709)) (node (lf 101553901283135817486237712) (lf 6272523563778688778248) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040911055) (lf 828753601236353050) (lf 16040911055) (lf 16040911055))) (node (node (lf 85232590957989897477251082) (lf 900825487650652224) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 102816283967642) (lf 7896107285733515526202) (lf 102816283967642) (lf 102816283967642)) (node (lf 16711950551) (lf 7453232278088559411208) (lf 16711950551) (lf 16711950551)) (node (lf 1818814) (lf 8191147093527231856678) (lf 1818814) (lf 1818814))) (node (node (lf 106113677910173) (lf 1053967666459263076) (lf 106113677910173) (lf 106113677910173)) (node (lf 15369543875) (lf 9150503904843137646664) (lf 15369543875) (lf 15369543875)) (node (lf 1585320401457348640) (lf 6272613637970259607564) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3260715)))) (node (node (node (node (lf 1138823) (lf 3244351) (lf 1138823) (lf 1138823)) (node (lf 12013854883) (lf 900814488306286616) (lf 12013854883) (lf 12013854883)) (node (lf 118211393151171) (lf 8634103157169387765832) (lf 118211393151171) (lf 118211393151171)) (node (lf 15369789635) (lf 828759097855049740) (lf 15369789635) (lf 15369789635))) (node (node (lf 81000833945388945089052676) (lf 3506553) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 8412616103305648078876) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871693) (lf 9150666049822886068324) (lf 130305886871693) (lf 130305886871693)) (node (lf 129207851638955) (lf 7453205264187376533526) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10403111059) (lf 837764098019508268) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 8855464070661142249516) (lf 12550824099) (lf 12550824099)) (node (lf 8855446076609906933904) (lf 6124994647185017716744) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 958515) (lf 6272631663363885400096) (lf 958515) (lf 958515))) (node (node (lf 18143888187405) (lf 1035937874518523976) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575599) (lf 8634112156672061128762) (lf 12953575599) (lf 12953575599)) (node (lf 999920078253867162) (lf 936849886690279432) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195149) (lf 7453340383171314171946) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483134469) (lf 3342667) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 1008916274136809496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436416009) (lf 8412724216084984234060) (lf 5436416009) (lf 5436416009)) (node (lf 1062975421309026468) (lf 7010438369321756573716) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 385041) (lf 94567060045848) (lf 385041) (lf 385041)) (node (lf 4228259887) (lf 9150593952646429409308) (lf 4228259887) (lf 4228259887)) (node (lf 6376005711) (lf 792716005641420822) (lf 6376005711) (lf 6376005711)) (node (lf 7315497005) (lf 8191147084731138834454) (lf 7315497005) (lf 7315497005))) (node (node (lf 1286293) (lf 918834388602028086) (lf 1286293) (lf 1286293)) (node (lf 101717107957927) (lf 8412616117599299239990) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832787653) (lf 7010456377123196321800) (lf 14832787653) (lf 14832787653)) (node (lf 958565) (lf 7453340377673756033056) (lf 958565) (lf 958565))) (node (node (lf 1302559) (lf 981902375839809622) (lf 1302559) (lf 1302559)) (node (lf 106115691389089) (lf 8412634137495366893632) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101305037) (lf 8191264170624869285896) (lf 15101305037) (lf 15101305037)) (node (lf 3227927) (lf 909835988728627270) (lf 3227927) (lf 3227927)))) (node (node (node (lf 73735) (lf 3318163) (lf 73735) (lf 73735)) (node (lf 401417) (lf 1117015860944044056) (lf 401417) (lf 401417)) (node (lf 99739700883462732043010058) (lf 9150593984532266614870) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121016421) (lf 8191075026037589147668) (lf 8121016421) (lf 8121016421))) (node (node (lf 1433759) (lf 126452897726488) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 9150422824656682041388) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 855780694075883568) (lf 16040845519) (lf 16040845519)) (node (lf 13503521126143666798638) (lf 7010483408616565243930) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 13745439023113) (lf 864793392365174842) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638576050203) (lf 9150611981338590085174) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967038151) (lf 828752500516749320) (lf 14967038151) (lf 14967038151)) (node (lf 958573) (lf 7010555471708161441828) (lf 958573) (lf 958573))) (node (node (lf 14966579355) (lf 1117012563415990362) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 8855473088855513284672) (lf 14161600707) (lf 14161600707)) (node (lf 15101321375) (lf 7453160222693544607756) (lf 15101321375) (lf 15101321375)) (lf 3473693))) (node (node (node (lf 109960827576454) (lf 3244399) (lf 109960827576454) (lf 109960827576454)) (node (lf 6862972516324592599178) (lf 7084387479601361141788) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 59928820162635) (lf 9150621008329054142554) (lf 59928820162635) (lf 59928820162635)) (node (lf 991345) (lf 8191264177221939052564) (lf 991345) (lf 991345))) (node (node (lf 10805715085) (lf 918820095219302428) (lf 10805715085) (lf 10805715085)) (node (lf 132503030833297) (lf 8486421102795223040044) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709085573321) (lf 7231754255613330292744) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584211025) (lf 7674593216869081333786) (lf 7584211025) (lf 7584211025))) (node (node (lf 120407194837147) (lf 1026926277485690944) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094124061) (lf 8486403096093294919738) (lf 4094124061) (lf 4094124061)) (node (lf 2040009) (lf 6494019600652427411464) (lf 2040009) (lf 2040009)) (node (lf 3195139) (lf 7305766428382346068006) (lf 3195139) (lf 3195139))) (node (node (lf 123705863938193) (lf 1117018060974129252) (lf 123705863938193) (lf 123705863938193)) (node (lf 13490495621) (lf 8486466154184659615816) (lf 13490495621) (lf 13490495621)) (node (lf 123710025212113) (lf 7305631306099873546252) (lf 123710025212113) (lf 123710025212113)) (lf 3391789)))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 1204363) (lf 1204363)) (node (lf 8338730055520019054755) (lf 900819985864507416) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466154191170060422) (lf 8855473093253559795784) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15504007331) (lf 7453340366678639755276) (lf 15504007331) (lf 15504007331))) (node (node (lf 112710479126669) (lf 3375485) (lf 112710479126669) (lf 112710479126669)) (node (lf 130303739125901) (lf 9150485866255372320796) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510062301325) (lf 9150666053121420951658) (lf 121510062301325) (lf 121510062301325)) (node (lf 1062978719843958954) (lf 6493992586751244533782) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 14161240211) (lf 918828891312324652) (lf 14161240211) (lf 14161240211)) (node (lf 12013838485) (lf 9150620983040286703660) (lf 12013838485) (lf 12013838485)) (node (lf 1761491) (lf 7010438362724686807048) (lf 1761491) (lf 1761491)) (node (lf 974899) (lf 7305658338692754096160) (lf 974899) (lf 974899))) (node (node (lf 85837127663781805736230924) (lf 1080973871060746312) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819325087) (lf 9150639005135377612858) (lf 12819325087) (lf 12819325087)) (node (lf 1810525) (lf 7453340364479616499720) (lf 1810525) (lf 1810525)) (node (lf 3326221) (lf 909828291610361904) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9463472261) (lf 3244369) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 1080973869248479256) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027399367) (lf 8486529206778466173004) (lf 14027399367) (lf 14027399367)) (node (lf 7449927719) (lf 6125012668180596998164) (lf 7449927719) (lf 7449927719))) (node (node (lf 81605370723245044590002182) (lf 102263641554968) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 9150611967044938924060) (lf 4228243495) (lf 4228243495)) (node (lf 6375989319) (lf 936831194120192022) (lf 6375989319) (lf 6375989319)) (node (lf 15906726061) (lf 909828289865531414) (lf 15906726061) (lf 15906726061))) (node (node (lf 47830836387863) (lf 981884783653765174) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015642841255) (lf 9150485880549023481910) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810581) (lf 6125039683181291503624) (lf 1810581) (lf 1810581)) (node (lf 7986798679) (lf 8191264183819008819232) (lf 7986798679) (lf 7986798679))) (node (node (lf 2080595991) (lf 1035945571099918422) (lf 2080595991) (lf 2080595991)) (node (lf 106115624272032) (lf 8634040102376557953088) (lf 106115624272032) (lf 106115624272032)) (node (lf 14832738461) (lf 6272559594774731063308) (lf 14832738461) (lf 14832738461)) (node (lf 3424537) (lf 999910180299456586) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122439) (lf 3490145) (lf 1122439) (lf 1122439)) (node (lf 58827831894059) (lf 1117019159478976536) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410282221763) (lf 9150611998930776129622) (lf 120410282221763) (lf 120410282221763)) (node (lf 7584145481) (lf 7305658332095684329492) (lf 7584145481) (lf 7584145481))) (node (node (lf 1187857) (lf 131950455947288) (lf 1187857) (lf 1187857)) (node (lf 3288702993) (lf 9150449846254446313516) (lf 3288702993) (lf 3288702993)) (node (lf 53331750412361) (lf 909831586185822270) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194343) (lf 8781370839695903424538) (lf 16175194343) (lf 16175194343))) (node (node (lf 1261025489527685128) (lf 963872583899070522) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 94905178115550791936065562) (lf 8855491097756464660534) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122609976631447) (lf 7674584199774221926408) (lf 122609976631447) (lf 122609976631447)) (node (lf 892989) (lf 8191246171619522560036) (lf 892989) (lf 892989))) (node (node (lf 1318945) (lf 1035951068658057312) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 9150666030031676768320) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14967070927) (lf 6125012663782550487052) (lf 14967070927) (lf 14967070927)) (lf 3211553))) (node (node (node (lf 352267) (lf 3408241) (lf 352267) (lf 352267)) (node (lf 8633913991695749628042) (lf 7379562406379015110684) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535388872717) (lf 8486529217773582450784) (lf 44535388872717) (lf 44535388872717)) (node (lf 59930564976683) (lf 6125012669280108625942) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 11879456905) (lf 981870490002604060) (lf 11879456905) (lf 11879456905)) (node (lf 1080961229026328720) (lf 8412679162496524402732) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 132505178579145) (lf 5534689829625983565832) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192107217) (lf 7453250302382673575962) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 120409073901723) (lf 1080969473014235200) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564735) (lf 8855355991966666555450) (lf 1564735) (lf 1564735)) (node (lf 51133398212635) (lf 7453250292487068925960) (lf 51133398212635) (lf 51133398212635)) (node (lf 3318163) (lf 7453376409769309945894) (lf 3318163) (lf 3318163))) (node (node (lf 1008894837821505680) (lf 1080990363735162982) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125907840311429) (lf 8265123239698251857992) (lf 125907840311429) (lf 125907840311429)) (node (lf 123710025113761) (lf 7010501415318493364236) (lf 123710025113761) (lf 123710025113761)) (lf 3359031))))) (node (node (node (node (node (lf 548883) (lf 3391803) (lf 548883) (lf 548883)) (node (lf 2885984291) (lf 1117024658043895920) (lf 2885984291) (lf 2885984291)) (node (lf 56630151012419) (lf 9150566955237920948296) (lf 56630151012419) (lf 56630151012419)) (node (lf 1013431976714698912) (lf 7010510422517748121612) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1663115) (lf 3539315) (lf 1663115) (lf 1663115)) (node (lf 33538124898317) (lf 8633941003393546321948) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912724082885) (lf 9150639026026098540640) (lf 114912724082885) (lf 114912724082885)) (node (lf 109412288176133265261412394) (lf 7453178242589612261398) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1204243) (lf 1035913685531148316) (lf 1204243) (lf 1204243)) (node (lf 1499315) (lf 8855419034664868462636) (lf 1499315) (lf 1499315)) (node (lf 123709085524113) (lf 7231790284410349322248) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507124990128) (lf 909828290133966874) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 8043618171440365453450) (lf 963880280480464968) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11732417495893935505438) (lf 8634085135074296856634) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 104576584825608357357895706) (lf 7453277314084833198088) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3383707) (lf 8781559997477323096102) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597603) (lf 3522881) (lf 1597603) (lf 1597603)) (node (lf 15369281699) (lf 900825483422728216) (lf 15369281699) (lf 15369281699)) (node (lf 4899528773) (lf 8412679180088710447180) (lf 4899528773) (lf 4899528773)) (node (lf 107598678076771388835266596) (lf 8781559983183671934988) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 6346382602072256233604) (lf 3506557) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 792728653582860428) (lf 9150548916650155622428) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707800064226900869260) (lf 909801899774525448) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315742797) (lf 7010510428015306260502) (lf 7315742797) (lf 7315742797))) (node (node (lf 10182728842672787832836) (lf 1035922481624170540) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12349374612) (lf 9150422830154240180278) (lf 12349374612) (lf 12349374612)) (node (lf 14430134467) (lf 8191029983444245594120) (lf 14430134467) (lf 14430134467)) (node (lf 679987) (lf 7453250305681208459296) (lf 679987) (lf 679987))) (node (node (lf 121506840682637) (lf 981896878281670732) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738356162593) (lf 8265042170506912530496) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510321693) (lf 8191237149027105013768) (lf 6510321693) (lf 6510321693)) (node (lf 3293455) (lf 7674755358550294872112) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074117765) (lf 3391835) (lf 11074117765) (lf 11074117765)) (node (lf 319525) (lf 1117004865827602456) (lf 319525) (lf 319525)) (node (lf 13490495625) (lf 8855473095452583051340) (lf 13490495625) (lf 13490495625)) (node (lf 131407143297191) (lf 7453178241490100633620) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695889) (lf 112159514787864) (lf 1695889) (lf 1695889)) (node (lf 12819243183) (lf 7379517379178834346028) (lf 12819243183) (lf 12819243183)) (node (lf 14966989007) (lf 101165808181280) (lf 14966989007) (lf 14966989007)) (node (lf 15906676909) (lf 7674728322658879438870) (lf 15906676909) (lf 15906676909))) (node (node (lf 118209782145171) (lf 1035927979182309430) (lf 118209782145171) (lf 118209782145171)) (node (lf 855784546461073558) (lf 9150548930943806783542) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 47834326425623) (lf 7305631303900850290696) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039992) (lf 7453232293481722200100) (lf 2039992) (lf 2039992))) (node (node (lf 6375858207) (lf 1117010364392734806) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 8412724209487914467392) (lf 5033730115) (lf 5033730115)) (node (lf 52232909938767) (lf 7453151215494289850380) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244315) (lf 7674737355146901635140) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1677860873) (lf 3506533) (lf 1677860873) (lf 1677860873)) (node (lf 90068884532267569981440010) (lf 7379472334386467536924) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8043708269824413548682) (lf 8486511200076538052698) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121098341) (lf 909828289731313684) (lf 8121098341) (lf 8121098341))) (node (node (lf 2214731785) (lf 819740903148535836) (lf 2214731785) (lf 2214731785)) (node (lf 7583703057) (lf 8412616112101741101100) (lf 7583703057) (lf 7583703057)) (node (lf 62128917192777) (lf 5682227753418909384712) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943847) (lf 7010501423015074758682) (lf 16040943847) (lf 16040943847))) (node (node (lf 50031738724379) (lf 1053944576715079738) (lf 50031738724379) (lf 50031738724379)) (node (lf 104466155454634) (lf 8855301948771138011194) (lf 104466155454634) (lf 104466155454634)) (node (lf 1761481) (lf 7010510420318724866056) (lf 1761481) (lf 1761481)) (node (lf 16040845503) (lf 828759099599880230) (lf 16040845503) (lf 16040845503))) (node (node (lf 53330676293657) (lf 1117015862219309152) (lf 53330676293657) (lf 53330676293657)) (node (lf 125907571876035) (lf 8486421118188385828936) (lf 125907571876035) (lf 125907571876035)) (node (lf 1843297) (lf 7231817308207136849932) (lf 1843297) (lf 1843297)) (lf 3162411)))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 1204357) (lf 1204357)) (node (lf 12013838499) (lf 1035913683047514136) (lf 12013838499) (lf 12013838499)) (node (lf 127007083520195) (lf 8855446071655795523656) (lf 127007083520195) (lf 127007083520195)) (node (lf 7181492323) (lf 828755799320117260) (lf 7181492323) (lf 7181492323))) (node (node (lf 42334217674757) (lf 3424633) (lf 42334217674757) (lf 42334217674757)) (node (lf 90673421238059478307651596) (lf 7896107269240841109532) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121509793849541) (lf 9150621013826612281444) (lf 121509793849541) (lf 121509793849541)) (node (lf 130307900137643) (lf 6272613643467817746454) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 5570256915) (lf 1116978478555529244) (lf 5570256915) (lf 5570256915)) (node (lf 12550856883) (lf 9150593961442522431532) (lf 12550856883) (lf 12550856883)) (node (lf 8265082710607389065360) (lf 8191020976244990836744) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974965) (lf 8191264180520473935898) (lf 974965) (lf 974965))) (node (node (lf 18143888236557) (lf 1008916277022687304) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575611) (lf 8634103149472806371386) (lf 12953575611) (lf 12953575611)) (node (lf 122610245066907) (lf 882806691161735176) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260681) (lf 7453277332776530870314) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409359877) (lf 3260743) (lf 1409359877) (lf 1409359877)) (node (lf 1026915284114751620) (lf 918844280247222296) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4899528713) (lf 8634058123372137234508) (lf 4899528713) (lf 4899528713)) (node (lf 129757741859012) (lf 6272568606372032331796) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 7527046286980775231620) (lf 136348770959367) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062946280693858444) (lf 8412724189696705167388) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695823) (lf 720658412006014998) (lf 1695823) (lf 1695823)) (node (lf 7584194605) (lf 7453250300183650320406) (lf 7584194605) (lf 7584194605))) (node (node (lf 1220755) (lf 837769595577647158) (lf 1220755) (lf 1220755)) (node (lf 11437512784544503578662) (lf 7896107283534492270646) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1810643) (lf 6125012661583527231496) (lf 1810643) (lf 1810643)) (node (lf 1728691) (lf 882806692772347936) (lf 1728691) (lf 1728691))) (node (node (lf 990879889489084556) (lf 1080976070084001868) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1441187619047604256) (lf 8855337980866691924032) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14832853197) (lf 8191246156226359771144) (lf 14832853197) (lf 14832853197)) (node (lf 3227925) (lf 891820490707484740) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221798021) (lf 3539291) (lf 13221798021) (lf 13221798021)) (node (lf 3288637449) (lf 1117012562409111576) (lf 3288637449) (lf 3288637449)) (node (lf 58829174317131) (lf 9150666036628746534988) (lf 58829174317131) (lf 58829174317131)) (node (lf 130857387475110) (lf 7010483405318030360596) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 1302663) (lf 123154362794008) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 7379535393577343860780) (lf 16040452267) (lf 16040452267)) (node (lf 16040714443) (lf 792727000757698602) (lf 16040714443) (lf 16040714443)) (node (lf 62129856929895) (lf 6272613645666841002010) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 963870386419851398) (lf 1080963975456096310) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16711688377) (lf 9150593966940080570422) (lf 16711688377) (lf 16711688377)) (node (lf 14967038163) (lf 6125057697579801018376) (lf 14967038163) (lf 14967038163)) (node (lf 1007725) (lf 7010528450110397169700) (lf 1007725) (lf 1007725))) (node (node (lf 14966595743) (lf 1035947770391609434) (lf 14966595743) (lf 14966595743)) (node (lf 14161584323) (lf 8855464081656258527296) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195679) (lf 6272568601973985820684) (lf 123710025195679) (lf 123710025195679)) (node (lf 3375389) (lf 8191291228506517274698) (lf 3375389) (lf 3375389)))) (node (node (node (lf 900799099506311300) (lf 3457387) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 129205167038635) (lf 7379517370382741323804) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634058124478159274122) (lf 8855464095949909688410) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 991333) (lf 7674737328758622568468) (lf 991333) (lf 991333))) (node (node (lf 5436088337) (lf 864776899690758172) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607919) (lf 9150485875051465343020) (lf 132504104607919) (lf 132504104607919)) (node (lf 101553901350691461298454544) (lf 6493884492663606050824) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16040911023) (lf 7010510430214329516058) (lf 16040911023) (lf 16040911023))) (node (node (lf 85232590957989897410068490) (lf 963875882433953856) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855786745484361882) (lf 8043681238323460374586) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16711868617) (lf 7674593206973476683784) (lf 16711868617) (lf 16711868617)) (node (lf 15973728446) (lf 882806693175001126) (lf 15973728446) (lf 15973728446))) (node (node (lf 123705863954589) (lf 1080989263955099748) (lf 123705863954589) (lf 123705863954589)) (node (lf 13758963909) (lf 8043744296414825070664) (lf 13758963909) (lf 13758963909)) (node (lf 1585320401457250336) (lf 828750301761896460) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3309867)))) (node (node (node (node (lf 1204359) (lf 3277119) (lf 1204359) (lf 1204359)) (node (lf 15235080355) (lf 981879282806915096) (lf 15235080355) (lf 15235080355)) (node (lf 127008023044291) (lf 8855464086054305038408) (lf 127008023044291) (lf 127008023044291)) (node (lf 15369789603) (lf 7010555458514021908492) (lf 15369789603) (lf 15369789603))) (node (node (lf 81000834017446539126980612) (lf 3539321) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 8486403079600620503068) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301381) (lf 8855491124144743727206) (lf 121510062301381) (lf 121510062301381)) (node (lf 1071986469458690250) (lf 8191075027137100775446) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 12013723795) (lf 900814492534374444) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 9150611975841031946284) (lf 12550824083) (lf 12550824083)) (node (lf 8855446076609772716176) (lf 6272568599774962565128) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1007735) (lf 7453223284083444187168) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663781805736280084) (lf 1035937874786959432) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953575583) (lf 8855473085556978401338) (lf 12953575583) (lf 12953575583)) (node (lf 999920078253801626) (lf 999900281473581064) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244301) (lf 7453367404769078444074) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3457357) (lf 4630618117) (lf 4630618117)) (node (lf 127005875298467) (lf 1026930672914726936) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912455614661) (lf 8486511192379956658252) (lf 114912455614661) (lf 114912455614661)) (node (lf 129757741613220) (lf 7453160227091591118868) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 647185) (lf 94567328481304) (lf 647185) (lf 647185)) (node (lf 3154468903) (lf 8486529180390187106332) (lf 3154468903) (lf 3154468903)) (node (lf 7449747535) (lf 101165137043478) (lf 7449747535) (lf 7449747535)) (node (lf 16175177963) (lf 855785094336987158) (lf 16175177963) (lf 16175177963))) (node (node (lf 1220741) (lf 918834388870463542) (lf 1220741) (lf 1220741)) (node (lf 101717107957911) (lf 8486403093894271664182) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832787605) (lf 7305604282303086018568) (lf 14832787605) (lf 14832787605)) (node (lf 8121147495) (lf 7453367399271520305184) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214846491) (lf 1008923973335646294) (lf 2214846491) (lf 2214846491)) (node (lf 106115691323553) (lf 8633995066380284166208) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101304989) (lf 8781559980984648679432) (lf 15101304989) (lf 15101304989)) (node (lf 3277079) (lf 936857586492899398) (lf 3277079) (lf 3277079)))) (node (node (node (lf 188423) (lf 3375457) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 1035953265466703896) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 8486529212276024311894) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 6913040457) (lf 7453223277486374420500) (lf 6913040457) (lf 6913040457))) (node (node (lf 1695903) (lf 126453166161944) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 7379562415175108132908) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 936845487368699952) (lf 1712209) (lf 1712209)) (node (lf 13503516619794991923246) (lf 7231844337501482516506) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 18143619768329) (lf 900822189115768890) (lf 18143619768329) (lf 18143619768329)) (node (lf 32439015923739) (lf 8634112154473037873206) (lf 32439015923739) (lf 32439015923739)) (node (lf 14967038103) (lf 7231862342004387381256) (lf 14967038103) (lf 14967038103)) (node (lf 958557) (lf 7453277329477995986980) (lf 958557) (lf 958557))) (node (node (lf 12819095703) (lf 1117012563684425818) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 9150620994035402981440) (lf 15235342531) (lf 15235342531)) (node (lf 122610245099727) (lf 7674521151578461880332) (lf 122610245099727) (lf 122610245099727)) (lf 3490077))) (node (node (node (lf 1138699) (lf 3285391) (lf 1138699) (lf 1138699)) (node (lf 8633859947400709554314) (lf 7379535384781250838556) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388921869) (lf 8855491117547673960538) (lf 44535388921869) (lf 44535388921869)) (node (lf 925769) (lf 8781559987581718446100) (lf 925769) (lf 925769))) (node (node (lf 11879456909) (lf 963856091224653852) (lf 11879456909) (lf 11879456909)) (node (lf 132504104607889) (lf 8633995055385167888428) (lf 132504104607889) (lf 132504104607889)) (node (lf 132505178595529) (lf 7305541231908302716936) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584194641) (lf 6494019610548032061466) (lf 7584194641) (lf 7584194641))) (node (node (lf 102814874558611) (lf 1035933476472012864) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362575917) (lf 8633977048683239768122) (lf 4362575917) (lf 4362575917)) (node (lf 16711950537) (lf 828755799051681800) (lf 16711950537) (lf 16711950537)) (node (lf 3219847) (lf 7453340380972290916390) (lf 3219847) (lf 3219847))) (node (node (lf 123708011454621) (lf 1117018061242564708) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907571875973) (lf 8634040106774604464200) (lf 125907571875973) (lf 125907571875973)) (node (lf 123710025212065) (lf 7453205258689818394636) (lf 123710025212065) (lf 123710025212065)) (lf 3440941)))) (node (node (node (node (lf 1335435) (lf 3408193) (lf 1335435) (lf 1335435)) (node (lf 1351717) (lf 1116992771199516696) (lf 1351717) (lf 1351717)) (node (lf 8486466157489772093574) (lf 9150620998433449492552) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15772442819) (lf 7305793435686459179020) (lf 15772442819) (lf 15772442819))) (node (node (lf 112711552868493) (lf 3391869) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390243469) (lf 8412634117704157593628) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 675614719150833672) (lf 130306155323533) (lf 130306155323533)) (node (lf 1071985919098699946) (lf 7453223278585886048278) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7748434236364146507923) (lf 963864887586111532) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416491669) (lf 8855491092258906521644) (lf 12416491669) (lf 12416491669)) (node (lf 1794259) (lf 7231799291609604079624) (lf 1794259) (lf 1794259)) (node (lf 1007715) (lf 7453232291282698944544) (lf 1007715) (lf 1007715))) (node (node (lf 88521223397525) (lf 1117002666804314119) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819292335) (lf 9150666026733141884986) (lf 12819292335) (lf 12819292335)) (node (lf 6510321755) (lf 7674701293364533772296) (lf 6510321755) (lf 6510321755)) (node (lf 3162383) (lf 7305766433879904206896) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10000343173) (lf 3342673) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981531652230) (lf 1117002666804314136) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912455614601) (lf 8634103159368411021388) (lf 114912455614601) (lf 114912455614601)) (node (lf 6912794663) (lf 6272586620770541846548) (lf 6912794663) (lf 6912794663))) (node (node (lf 1187979) (lf 102263909990424) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 8855473069064303984668) (lf 7449468967) (lf 7449468967)) (node (lf 7449731143) (lf 765696606900404250) (lf 7449731143) (lf 7449731143)) (node (lf 16175177957) (lf 936849887629803542) (lf 16175177957) (lf 16175177957))) (node (node (lf 47832447000599) (lf 1008906381149601846) (lf 47832447000599) (lf 47832447000599)) (node (lf 855785096552530086) (lf 8412634131997808754742) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1613973) (lf 6272613635771236352008) (lf 1613973) (lf 1613973)) (node (lf 7986798647) (lf 6272640672762163413028) (lf 7986798647) (lf 7986798647))) (node (node (lf 4228112411) (lf 1035945571368353878) (lf 4228112411) (lf 4228112411)) (node (lf 106115624206496) (lf 9150548936441364922432) (lf 106115624206496) (lf 106115624206496)) (node (lf 1826911) (lf 828743704692031500) (lf 1826911) (lf 1826911)) (node (lf 3490073) (lf 7453367415764194721854) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1237127) (lf 3514795) (lf 1237127) (lf 1237127)) (node (lf 58827831861283) (lf 1117021358502264856) (lf 58827831861283) (lf 58827831861283)) (node (lf 129206375243971) (lf 9150621006130030886998) (lf 129206375243971) (lf 129206375243971)) (node (lf 925799) (lf 7453232284685629177876) (lf 925799) (lf 925799))) (node (node (lf 1140957193) (lf 131950724382744) (lf 1140957193) (lf 1140957193)) (node (lf 7583703085) (lf 7527172396562072010796) (lf 7583703085) (lf 7583703085)) (node (lf 62128917192783) (lf 936857581996605510) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192058063) (lf 6125057707475405668378) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1261025489527668744) (lf 981886982677020730) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 105015911276715) (lf 9150639002936354357302) (lf 105015911276715) (lf 105015911276715)) (node (lf 118211661586583) (lf 8191093033839028895752) (lf 118211661586583) (lf 118211661586583)) (node (lf 761917) (lf 6494019617145101828134) (lf 761917) (lf 761917))) (node (node (lf 35736342732825) (lf 1035951068926492768) (lf 35736342732825) (lf 35736342732825)) (node (lf 1613893) (lf 7896125307828606435400) (lf 1613893) (lf 1613893)) (node (lf 14967070879) (lf 6272586616372495335436) (lf 14967070879) (lf 14967070879)) (lf 3244321))) (node (node (node (lf 614411) (lf 3457393) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 7527136358968959959068) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 8634103170363527299168) (lf 59928820162573) (lf 59928820162573)) (node (lf 61030076604459) (lf 6272586621870053474326) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14026940553) (lf 1008892087498440732) (lf 14026940553) (lf 14026940553)) (node (lf 8855301943827497320592) (lf 8634040091381441675308) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 132506252353741) (lf 6124985639985762959368) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192107185) (lf 7674611231267590848538) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 120409073868947) (lf 1116998269764829248) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356244535) (lf 9150503897146556252218) (lf 35738356244535) (lf 35738356244535)) (node (lf 52232909840411) (lf 828759097586614280) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 7674737338654227218470) (lf 3449251) (lf 3449251))) (node (node (lf 1008911880453079196) (lf 1117019160485757030) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15369543813) (lf 8412697192288196706376) (lf 15369543813) (lf 15369543813)) (node (lf 15101305041) (lf 7453223273088327909388) (lf 15101305041) (lf 15101305041)) (lf 3408183))))))
set_option maxRecDepth 524288 in
private def p32870 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9246ce51499de6451e69c82491e0945160b79143a1d6099a8a0c89b10260e2289fc6db0edd43ae87587c8a27b0cb475982491a45206642a8818a2773dcc1968ebc906b206c41a503d808240f289cc4fd094544de3c987c391321f0a89ac10902a60502899c1cb01b544c6105822ea187430c1334ff7810a3fda897c05d008201c22c0c5810afa3fea896c0f1096a02f2895c03d20351e963d280bca253010480d5127831605a2882c0592209449608284c501b5448e0829121898e036a855d0ab012d447e0a4800f20f544760c581fa9067226c419446b810e11aa88dc2f501b5446608081fc8efb02f43be814288df021c2375115837e01ec88a5117865a24ba88ac10d065a42f2889c267000a05a2888c02d012d20ee41d84ec8f531ea405e479f8f3e02f2884d1090179443e09a8542a21b0d541c2403180aa00c4219806aa2170e9418051098f4a205e43b8816a20f09fc17c5105821a06f403e8355065a05a487887fb0f8d425600480bd212a1dd2881c1110645440642a87eea1ff017c0ec8557029543f608890c8a15742ac05e50fb8f4202f284bc355017a425c0b450f985921c1287bd0dd076143d607b82f8a147082c85150f380aa037c049806b0f1a1e5a878c10d028143be2cf851b0b821612841c0612105098603e8260a1db0ddc16d83b0900f228440350eb90ee1fb2874c31f05591e7641f881b0f39439e13190e58126438e3f788550f35438607b829f05f1437e04080f7053e42ca86ec88f1041436e1628238a1b31d8444688a1113d435e06180cf2149420e16290828a2f145c2f648479142211a83ac7fb0fd5201640288ab20e9223e448888e8f4f1e9c05e50d58caa2e3a869c3a90f0f1e1c40250d183ee0efa867c3c1210f03d484350cd8046003c1178324a197132406d50a981e642a2864c05f03ae0cec0a450c7876a03ec0fd50c584c6430e05e90950fd11f9e44c87e6a18303cc03650bf91121f8a3c6c8890f1942f602b80bd0efa051285dc8ab100942e608190b78c0a080a85ac03f00dd1e5644d87949ff71ca43b08ffb110542ce02380a6a163226c3f450af83ee0f02856c1b7031e02f404a90ab8f3e22643c950a9810200f405347a38f4602f2853c0bd08161e8c416c88910590ba617480bca14b00fc03647fb91121ed23bec7b511121e8a174c7a705d21df43fd50878102068c84347b191321ec23bbc0570eed428e16890a180c20ce411c509f90ee1f2284ec3390641426e1d281e8a13306f40a0477b91361f123b9c4b300b6070405e879f0f461dcc3bd883b105a13ac2e08408a12f1f1484ac89b0f4142261d284af03d202f484487da830b020c0c2509381860be23bbc10d017a1e7c3d087a30ee61ddc3bd87db0f8a1ed40f5816b0b82050a848c1110291423e3d888990f111eb644d87aca11702148455027810e409a846c03d00d921ae450886aa1170b3413c508991321e7a843c045014d421603082d12107082c11c508180ba01ca83fc34f0e8d21fe1a587468f031e0443f507d8086111283dc0fb00d90626041818890071b743b547858f0a200a83cc215042e1cc2825c5bd209541de2d381e10bd941d640e83aaa0e70274256507182ce065a837c30706451e0e42e8783104a0eaa836d02b00511e1e3c3881ca0d70eac1989069903a1ff645587fc8e8b1ccc3a250678b5e1d92832c13f066122164428728a0c7140c3844845908a22ac3e7506182361cc282fc10307811efe3c187bea0bb213442f880ca0b722ac422477f8efe200419850598b0a1ca44248891110921064558840a0af0da41b5831504ed41568288730a0a70bdc17780daa0a3008c0128622a09f16f404e81f5035d413610d82cf04ed412e0f9809d035d41263a0813f0a95411e1668274a08b0b2c13b50438b721b141fc84a290b717ac28bc88f1122216a286c50d018e145a107c20f041a0db2820c36906da021410682cd04ed40ee268903aa07f0e3c1b4503d80ba03f4036500d87a6403281dc555203940e604384cb07a611ba81bd0372072194c3338c48a073313c32a8c46a06f310c620865b18792e5e3318b96a06b13440ec85610bc9204644c8810a067031c06b81fc80df017407d806ea06321dc3db502f86120c82816c0cd01a600a2815c20f04221cc2814c06309961062813c4cd08dd409602e8103089201ba811c0fb2043072c0fd501f8b6a12a280ec1cf0bc9406e07d901980ba01b280bc5b50959081606080cf040107fe10280c303fd40563648764a027131c28a501180ba03f4038500f82020ee4180500d810e132c233500b8c061d922fbc1cf03fa17dc3b24487810e0f342435009898a4022222c05d01fe11140374487890e130c2335009887e1452803c7610752227c450881ea00b08b41138028a0071b24800c5bd0ec93ffe2d0874b08a61a9c7fec5830ec221147fdc8ab11393fe63468ff7859e09e27fac21304e93fce3a586a708a61a1a7f8c28d0ff31d843fc888111493fbe3648fed8b6a1d927f5c74b0b42114c2c44fe98b3e16127f3c4f50a0e036a7f2c7330e721d127f1c11d03053f86395864d0c920b4c11c4fdf8e663f7639d87449fb73f6c1b8837914f13f6e544837516cd3f661bc837b15b529ae544837714d53f5e290852300513f563a6830506fe0dc41ac4fd38b3e1d2c2e0851b0b053f4627184e71875) (ReplayFast.packedGroup 6 0x29a056c0810159053602f814c8297017c0a5407180ba01c220fc0831fc5060e04181828303020c0c041878106061a20ec06308391066031841e856b018c20c40bd87a640a2039c041202101b603682b51eee3e847848f9500b20acc03d8209088a3cd40db80ed0f8a3874141818f04c61fa43f7889b10aa1e843cd80bd012600ac016803700e636723e2cfa11d86452a222cf9504123c2403d8fa10566424473484451c3a038c14180330326439a222d14d080f017c75942b580da11143e282b51e0a361c7b58f8f1c3201ec0df82bd06aa082406f82670fde21543e591131f3a447c795818f224e41ec7328285063e3d5a15ad10d228a101c8a9820904920ad46a490e519f1101e03d82b51eca35b478f8e0b06aa03a40c7802d0506101a886d10d04aa35f2886d10d228b4514779510da122072c15a805f037e0d548868149056a08240838fbf049244f6685819319f1443603e8e0b1cbe0a0c085819304ca43ac0b4509183963ea602f90908f8b111403687c51e0a361c7b58f8f00f606fc1aa8055057a082413387e90fde226c42a87a10f96443479580e7017a449c732811100be05240a681d91f5212f42ac8fa4a24f01ec085818d02d1443602f81cb0292003c083910c8f8b11143e28f3da2a63d9279cc61f00511f16222806d227a1f148a2820900b201f415a805f037e0d5413387e911361e844099151224e04440a4814d03b2456407480bd22b60e9c79e84bd0ab23ce28adc1bf22b545660df82b522b235228a8c2b50412042c7df818d04923522893c2b500fa08241aa82670fd2226c40981bf22b2394a3e2c07d056a017c6b68ef31e3e03a40df8355074e455c72f81110292030c8a8889b0f8a1fa413387c9000a449a8abc159031a453e3ee81e8a27b1114036913d0412072c15a805f0292003c083910d228b092469c5143893e402a8a0c7650d8a08ba886c0f501023efc0c5910ca27b1114896c2551ad9443605480a71fde07f2222c06d00be11147828f6b1f1e01ec0df8355057a082413387ef10aa1f2c7618e192226447c795818f1f7e042c8868e64a23f017c0e58148a22701ec083811102d2064c732444580da092c222510da1ae0522872c0e30506063c83d50c1a182063c0c68dc6a18337dc0c98e52a0f701f41aa82670fde21543cd8fbf0002024a7dfc07d037e0d548a18168888b0ad47b28ef300fa06fc1aa84451e3e03b47618e0b0506063c13287ef10aa1e6c3e591408fbb01f43f087dd10ee226c3f687c522253b0e01e805f2181111602f81cb223d101e872826480db101c0368f771f423c247ca8ec300b20acc03d81bd041241ec79a80ed102a3874141818f04c61fa43f7889b10aa1e843cd80bd012600ac01b80739f7e0174039844508763f0c2598fc0a0f7090c7ccd1291eb53ace01e907a80db01b47828f6b1f1e3acc03d81bf06aa0af4104832d22ad01b615a8815225a01648868efd1c26038c1218f51008244a4793807b00ba01b403980ff088e11047cd8f971f3211f401b84b32159443615a807d041244347438dd5037e0d54071828304ce1fbc42a879b0f9644f474a818f2283024c0008168a27b44a41218e9ea21b082403e82b503860cb489e910d1bd63b6c14183a704c645043f4510d865a070c104807d056a0d5408682670fd21fbc44d885510261f2c886816904860e9c78b8df71e66064c18f8e52a27b44f4121901b00823ba289ec32d0386082403e82b506aa455a896c2b500ba3d947798eab1c1601f40df8355021a0a0c13287ef10aa1f2c0b4818f03263c7c72f80fb214943c60df8059065a43c240ac03d01e64062203c407229d1f1e03d9144880f101c89e8f6b1eca35b47798eab056a01f41aa81bf021a1edc89d87c702d2205478f83a7031a397c896915f8fd2226c8a8c813070d44b603e82b504ce081c859c31f1e8d20560c5807d056a03d43e488150fc63e1240ac7e91136204c3d0912c8f9301f4040826704ca081c13f90b31e8d1ed63f587e91112226c3da87a122a2050a3e3c10d037e03a41aa807d056a1f1c3e287c91112226c43b87af0fba1fb413382650006081c13f8f47102a3c7c0ab83a703d206348a3c31f1cbd2056023808101ea421c0538e5f0316055409247b7821a06fc074805506aa01f415a914702de05a40c585c71f0a1edc0ab8f1f01ea1f8a3dbc1bf00aa0d5403e82b521e21edc3da887711121fb440a826505b644322e3c5c7028a1ee4884c8190715171e2e391090715451e02a807d0f8e1f2444488770f6a1fb4878826502ae055413f8f1f210e397a89ed13d228d45661d38386a28f451c15e807b037e45648a98f8ea2bb18043b247e3839e17ec0fe4407a29e101c89e8f6b1eca35b47798e0b056a01f41aa80e9037e00b414182650fd21fbc44d88550f42204c3cd80930316063c78f912d1f0a456c1d287e2a2b70ad41c3512d80aa0ad48968f83070e0e948a4c60503fd101e8a4914f00f606fc2038f6b1eca382c15a83550506455413247e38bf607fa203c1bf00f6016415e915b1b0e3e3c7598e1906aa082408680df005a099c3f587e91112226c3bc87b50fc61e840048145046a02f41e184070a8a18e42578fa50843018c210515b857a06fc03d915322b30d54104915784ce45563f4889b10260e2a8a9c2491af945462e380bca29f3ddc8a6cfa12297)) (q (ReplayFast.packedGroup 6 0x1cb41914fa7858e076c8914fa5853e0bf40558fa38d82400279ec6190d393cae0db914e81db0174444406d80da03b47ce4e658c261a7270cc7af0f2d1eae7dd843f1f6901b60368f3d01da3dac7c787ab22b638647b582b71e0a3cac0c780e1006a3d5c18f8e191ed60adc7828f2b031e038401a8f57008201ec02c8e650066406484080ff088e11047d38fa31f4a11f425988a0806b0a1401a47aba2ca456a092c7ab0249423601680df211945961da81cd01f63f8c10185b71fb206c2076c24b01d9458e23e8094a2c3111c84040ed9de603b47b24f3d902a3cf47b5915b849a361a8a2c3190e613cf640a91451e7945661da80f5039a455e4098202a28b092c8a25155854a1d928a9c0f9035212740545151807604928a6d0bb1139452e01384008f6340ac11747ab8f621eaa8a2c0ed1de520ee3cf883a878b12bc25a84b3096e36d46d58db703b6018c1e24e77836e1fac3f690b10ff6427c3f090fb02d607ac257857b0b86179c6da81db0ece17946db8545097e050c6d585611a4539d62578e73096a12dc73a8e7703b60f128a1c1a303f544d6184836ca1d705a487582669ef73dec0a4512d9b26449e18f8d5aa24b0e8c16a8768a23f179c10148138676204a36ac6d51b6d445605491430401444e24f80aaa223075c7d450e79bee43048738e52a21b209c3b051098a0a1c32879c1cd214943be0e681faa1cf00cc04950e589fa1c32823c4b5096e411a86dc6bb0ec9411e6da87671b6d3dee08b83228ee71b1480043c585aa036a076c06d208e3c7c076912c85631eac09240ed9ee603b40db82b1102a382c141818f006a3d1c02090db2102406406180ff1f060f1472f90fd1d56015c22384411ef63df401b847d096622921e2c423031e06dc085803302a6024c75587930676053c223855708821f0c7bd8f851efa05ac23e83c50ee5436e15880ed102a382c141818f006a3d1c02081b700fa436c87e908121ae406475580c501fe015c7c190e30126000c01b82631ef642c421d90fb09663df2871c10d036e1e5c3c987990ff61f0c3f0814102d207a41948353074a0e8a86dc0ed1c160a0c0c78e5f021600cc04990c78f2e1ebc09250ada0b6170c2c150ab81f2126c0554035806a081c846c09321c6098a823c2b100da411c705828301c642346b6824f1e8e3dcc18f83b51c1600b40e68e5f0326024c3cb87930ff61f9c132835321320e8c06281fb214b080c2db81b0a1330ca419d8eab02aa4042846cfd91cbe064c01980930f261f9c131820722523d1a83dc761209b209c1d55047a25644b21e7c3d1079e1cc2822c047054a3fa625080aa902743240a7811706da1f2e1d182d5070b17443b4406d80da0ca41c288130f953f6607d8fbf807e4062535c193074d22ae45188a990ba17aa409c24b07091f96081850e8f973e8478281bf1f1e0d5415c82090f691f263f2881707111ede13390b110251ed68aa8266874f042c44f438580da0ca47798f771eca3dac1aa82b9037e0e14705828322aa09921c2cef31eee06fc7b282b906aa3dac0368329102a35b407487b71e3e0e9c1c287b51026397c8588267040e3d1c18f8f728f6f3bcc3db8eab039606fc1aa87c90f96068c72f47cb9de60d540df87b71d56072c3e587c981ea0ae40fd87c9074a1fb440b83848f973bcc08581bf05720d540c5816922121f2a2e3c1c70b8d1ed60db9156838b07143da477783821dda3b9c07b0ee5229e15c907a914b01e485548a181c242b244fc2b91f7d226e15e9114913301e48794891837244d2444c0fd211922160319124910301e4888406b80aa01aa343c7490d0d1a263a486888d0b1d2434246838e921a0a2c3c74b0b0d160e3a585828c4f1cd4313416980f605a204bc079012d098e03e826282d701ec0b5416f80f605ba205c05b0815024e03c80928813016c204440d80b610320b6c07b02d908d602c8234828b015c0a2414380ae050a0a0c0570281115603f8454812b01e404a409980f20262133c07d04cd115e03f845686b31d341ac45898e9616222c2c74b0b0921ee3a58fe886bb1d341ae435b8e9a0d6a132c07d04c921e67ec8a6a90ef017c852485f91222212421c8911085200644888008f7b22443de48299142227a3fac8a10fe91f4645087d08013222400447af91121eba3cfc8990f3d209e4148826901f20a440747d990521f623e0c8290f81217642f885c909b217c426483990be20e23ebc85f0fad21be440886e906f220441b4865910221923bcc8ab0ef121a645588689037206c43d483f903620fa42ac85510f11f8643b87e08eeb226c3ba476191521d82451c8a70ec1227e44f8760913b22743b04887914a1d82441c8a30ec11ca644387288ef3220c39440098ef200223bac775001140ee1aa81bf05720e12814c2cd0db60e3c13e5011821a015c84c5009836e449a7fcc06121b53fd63a590ee9fc707348634ec3810a4132759c08520891fbe04290468fd317ec81d47c581fe4022233c08708cd02be04080ae81570204055423980c208e2234c08708d111b6043846c84830184120423d80c208f211dc061047508fe030823e84fb021413e4275810a09d213bc08504ed09e604282788f4302147fa427b810a09ea222c0851ff1106e031841a8293017c0a4414f80be053a0a8c05f02a101d602e80748153020405440a78102) (ReplayFast.packedGroup 6 0x40f474f44ef81120adc104818f2182352479a835504ce1fac3fd90f110ee3a5225bc2b7041210fc25b8d9d06aa06fc535910504ce342c69187ed2122205c275c329071512de15b80351f320824535903d1fb2395a21fc089056e08240c5819304b2367489e835504ce1fac3f687fb102e43c48b790211a45096612c8fd91cd1096615b820906aa099c3f587ed0ff6205c878825920460ee48b78e6684b33f6471b40b980060adc104807d00b201b405c843f09be09646ce8cf91a920d5488280810fba099c69181eb0fda42c402f85e7213e43ec0b684af0af6170c6da81d9206a036c6d582c9097e36da12cc0030412448c12c443f8172000c15b820900da10fc6ce8cf906aa227c88282670216348c3f68d0b0396205c0d19170887f02e400182092256096670e889f220a042c6ea88771b8d02ee7d68209113e042c73340b980da000c15b820900fa01640c580b90176137c12c8d9d19f235241aa80810562063413382a31a161fac85880450ff643ec05490f1095e348c02f80db03b236d425a8db3093a1d9212cc2b7041203b42758e1c817702e400182b7041201f402c80bb1b3a33e41aa81bf0102099c3f590b10ff643ec87884af1a46017c89940bb80060adc104807d00b201748958e1d06aa06fc13387eb21621fec87d90f1095e37540e580db06d622fa05cc18b000601b416480bb0172367467c835505620a8c1b5869b144502e626f82c9056e082403e80590172096470e8e2721820d5401f8267216243ec25f8e21087e01c212cc4df0592062c03e90df215210ec13f82a305da1f14131836b0d3641f4858863721f609641aa8fc5097e3f0212ccb9b0cd62e3a05cc2c9056e082402c82590172388a12cc4df0592062c15b820900fa0164854827f05460bb4131836b0d361fac85887fb21f613bc12c84b689bf06fc0db8f34896f12dc7e283551736137c5c344ef9f863cec878818d1d9221dc73944eba1820d5443b82671baa1fac26cc7fb21e10ac60c590a9014e3524022818d1a1502ee03680bb056110ee01e807109f602a2158c0d503f509662f382c9215200f413f82a300e202a4131842308e216d43f884a3107e10ec27584b709663f3205dc2eb0772386c8548d92817301f470e8e2706aa06fc25b90c2800701b46648ef319963d948ad8d6d0006382c01680df05620b1c26c80b91e3e06dc05d84ef0f2204147c1843500d622643c4878b0f1e0a1c14482590f861e543f0816902da02540f5810f0b4217a47fe479185763e1c0db80df005a332c6648fa50f121e2c3c787c30f2a1f84049809503d609fc143828904b2169417f816902da2274380810f20b63e0c2f4858289df01b4779915b1ada000c70582b101723c7c0db84d901be00b402a807b09de04147c1843500d61e243c5878f0f3e1e543f0809509b607aa277cf6500da3bcc8ad8d6d0006382c15884d901be02e478f80bb058e00b444080bb036e136416380df005a015403d8fa51f0e0be413f908d012600143c987990f861e7c3f0816b098212fc0f5857b1f0a3df42f381db206a438c75540bb87663dca05cc06d1de63d948ad8d6d0006382c15884d9058e037c0168101076e073405c80bb05763e1c7d2878b0f221e5441f809304fe0bfc37987011f0610d488f84ee817301b47b2915b0006382c15880b9076e04047798d6d09b20b1c06f803510223d1c0d28f2aa1331c0c3b24f2b85f20996150876481730edc0808ef31ada136416380df005a397c085826501720aec7c38f2b1f4b01ac1808701086a3e0a132cef31ada397c26c80df039a0edc08082c7005a0be413f80930f2e1e4c3fd87e704ca0d4c1d190991ee53cae3c4878b0f861e540b482590125204608081cd076e080426c82c701be00d44088f4691031e2c3ca91070125204608082f90542457226cc18b031e3c7c08090ee8563456c6b680031c16037c0168f651de601b47bb82b906aa06fc26c91650fba1e4c3c48093012a01ac13f8471084610d47c182b1020a3c7c79581eb074a179c17c80d90a1d0ac68ad8d6d1eca3ddc15c80031c16037c26c802d1de645943c4806b0f260254049827f0562397c21a8f83084611c40df805500f601b4080881101b212bc17c87a5102e45ba408c1010a1e1444381900a89b33bcc7bb81bf1eca0d5415c915b1ada000c70580df005a015403d806d031e3c7c080881100d6108c1298f471f4a45cc17c827f05420994858910121f61e6c257888108e213647c1900b0a1d45ce7798e0b00da063c78f83b91ee545c68b781fa9023063c78f81010326397c7bb835505721e243f3881104ca09fc7d282f922df0e941dc903b0652424489d4fa585921daa001d15b1ada01b407b8003058e094c7a390df008e3e92001d16f1eca3bcc7bb80031de63d947bb916f22b635b47b982b11cbe094c85942b182164594158516f80da456c6b6818b21be094c7a3516d83b60e8a8b5c5b90ec9000e0008003113d45961aa82b90f861f9c8b2800504cd45a63608764a2cb0d540df8168a1df0edc877515b9de601b4891915b1e3e45947b95167861e0db28b2ce0b01c2063c07e8f6522ce3ddc1d982c705f20c048b286c3043e0ab28b3c2b9006a459681e8f46a2b73dcc7ec8e5f1c1603f47b283b922523d1c1038a6b1eee0b1c8a7c2f906021b0c156512381da01b27dac2a10d3a))) (q (q (ReplayFast.packedGroup 6 0x1b4c71340bb9bee00cc09340b181ba03b468580bb1736364c06e80b5016602c405d8d4901de36cc085820921d60d4c1638059076607a48708d231ab6049401c83290746035c0ed8db504b21fec0048143078615142a48dab087a0ad212cc0b7016a03743f5887504c609fc17f86f30e021b5205dcd93039a0edc8ac87931a45001e000806d0176096400387db19f203846a44007856202ec0018001016e02d403680ed041236741aa82670fda205c3f590bf105a227c0038ca70222101c11a903b074a091c31e8d5b1b6e0b248704407865208cc0a68545081a15646d54259817601b40018001016a037412c8407087f3f646c94407816a03743ed83b91b3a33e4653835501ca072c6d9820306d6402c4488a2284b3048404481a304b10ac605d81210006000405a80dd00da101c27782b10fb633e2158c06d0006000406e80b50176048420380dd05620a8c02287db1a9203bc3c44407831610fc12cc259194a364a05dc0030412000405a80dd00da101c66580bb01da2e3e408810b113e38740708f349023394c0708dc68177000c036800101ba02d420388110175043e7d68209021d2046001820900da000406e80b5080e332c1dc881122562e3c0e590a4999736741d38d0a902302d4653912b225220441238f5a902308248828810971f037403a83b9041202d45c78ca503f607fc53580e501aa3f0c26cc5050601101e20390c101da2e6a203c18b087e329426c8e1b080e364a26cc20909b2329a652c2090fce329c8958e1d194a3752653c2091b3a348c652c35521e241d413344d99c3642a413f82630fd63eb426c8ebc9737342c0c68d48971f09646854b878dc61da2000c003049a0002453c3070641000603680011afa000c123903d1ea1224635e86b7060517f62fe8202910317443b647998f324302000c00110ef0934001479990ee0c7c3cc8e1a90ef37fc0c78f16821f043c70d47e783961f9a41fcdff14d6395a408cdd514d638da3f3c3b903f51f8635d869c821f29ac73340b98d764002000c00300da000405c8d3901fa043c74387771e0d1f763748768821f03f416387e101fa017416382b7041201f402c810f05f20c0413f86c304c61fac85887fb21f612bc3ee88111e1e076c3ed8edb1c8e1f9c19488909023130425a8f110e023c323f3ce471db6036c1d1808106da37ac0d5872d032a1a7448447dd81fa017416381cd0fb91f860dc8edb076e3c1c7f1901b038a028417c47dd81b6003480d47db81fa3efa087c3b31e0d02e615b82090172030c07e80f70202041467c8d491b66063c0db810f0f23348c6c990fd0f22342c1a9810b21d5043e0db82c7056e082403e8059021a43ac1a9810f07460ca48089031208e1e92087c3b31b2502e615b82090172043c3e2cd231b2607a60eb83b321fa1e44685835304ce1fb484f900922ae3522087cd93021a0b1c15b820900fa01641d981e919f21e7c6a4818f021d1e7e1d981cd0f27447414341e98766043416382b7041201f402c81e91a921e4c087ce77021d1e4e1d981e91a9202040de82b7041201f402c82b1031a09fc1518d0b04c6011485890fb078a1e266d984dba2a61d920f4c1bd058e0adc104807d00b20a1c0c581e902db05b487d410f821e0be20f4c1cd01020b1c25783c501b636cc005911481730b1c05c80890f26136c0eb87770f1221dc0d581e9036e3cca0f4c2b7006a0174104807d00b23d640208f330f3e1f6c0f483a505f209fc7da8263121242c406d84af21f51e7e03e87e70f3e098c257827f01b60bf400f8909045e1adc73247898f321dde864800f2031136e3c982b70412016426f84db0f3200d43c481db1d7a3d640398f33056e01f43bb47898f26016410482b709be136c3cc805d0f121f0e00690188f13137c16382b7041201f402c80db095e1e7c87d87db2162099c131835304fe1e2417c909b1d291eae309862e8f33063c79944db81120b1c03e83b31f7e0be4860827f04c61fb485891010fc243ec3cd90e7012602640f58033006e136c735907d1ce51e4e04481c5876e0b1c894914e81730adc10480b9038a03b46fb81b710ee43046e3810b21d60d4c70d879183ae0b1c1d9833b07451e3e35b878b8db61a6a0e2c2b70412016426f88151baa386c08682c700fa0ecc17c827f04c61fac3fd901106523efc86090eb038a0d4c8b68e248f130adc03e805901b612bc3d187fb20220ca43c48f328eef3ef43bb84b5097a1eaa3c4c0db21120e8a0e2c7ed213e04340e2816a89bf06dc0de8e94817302e42038e1b2036003c86440b98172062c14384b7a2563752143c1cd076e0b1c15b8209037a0434875835307460ca41439010817307341638fe31d7a0adc1048059037a02e470d42878f6605b617c90b1021f09fc13140b980ba01f404090a901b609fc25790c48003000c15b820900fa016403680b901fa03dc08081051a7236746a48cf909be36cc1aa818f0fba43ac133916503d60004858879321f6136c04a40b9800601b405c8d39048e043a092c059112200e40848124821f40f477440b980060adc104807d00b201b405c84b709be13bc3c48ca5194e36746a48355113e229c8b287dd04ce0004087828705121e4c0f587ed216202542d2909f21f62274856816c8f130adc01a8789207a3d6a3c4c2b7006a082453591050f1221dc81e8e568f13) (ReplayFast.packedGroup 6 0x147838005000e0374001806d0162181405b83b7039a080a05bcd93204a00f408740b1800e001425e8005102a364a002c0070166000c15b820900da02c400280b7212243f43ed832904ce3672058c0b11a7102de03683b9000e037400182b7041200140e587e70406062c2db80b7199644ac0d840b78eee07a2002c005000e0374001820900da02dc7ec831f017502de1dc8605040607fc0e6818b066e332a002c00700da00140ee80ef024e03b46d94005800e01b42598005000e000c036843f016603743ed83b91a4636cc0728cf9016e0e9a002c00700da12cc003800300da00146c988150979001600280e5016603741dc84b7038a03540e683a7207a44ac8a743a7856e08246ce8355065a1ed20e2c00501ca0ee406e83a703f6080c16385b70bf61da426c81c519f113661dc87650dfe0a8c17f44bd9f76039470d44b7896e348a259cd4901da049a1d3c0dd0412001407283b903f6062c665912b1b8e0e9c70e44af8c423ce21e2c3c5096a12f47e443c59f9e12cc7e5429f8c821cc2133c3550f6906de1aa915f04cd001e001824d000d06d6311873082db1bfc17f4035810206c2003c003056e0824000806d036a0a7c69c8d49080e364c69c82b7000e367412c8034800f05b415b81b7041201641aa80070876099c69187ed102e0f1401a443d8b761d921e2c2b702220f1402f84af020a020406d81d91b6a13046db870122160e1a1e2c0d509d605220b6cd931b6610f46ce82b702da03dc01a416d856e06dc0b6803599f2063c01a912682db0ecc16382b70412016403e8081078a05b221ec1b70412016400384b5096636d46d5843b1a4604440ec8561029510ee10482b706aa099c3f68817021a0cb444f81df2075101e6a481b71a162e6c0a9879119950a7e036829f01fa0cde2248074853f01b400080030fb60adc14f903d1db6391c77480ed1bd6065401a429fa07a0adc1048059053e205486084da853f40f407e805d00fa222480c90c1001a00ac19b8407058e0ecc3bb82f909be09fc13190b1220243ec3cd8e7521ce024c0a98dd4836b000c15b820900da040414f843b1fb234e436a8793056e082402c807d036a07340e581cf1b3a348c6da8355021a0cb42e387c688770404104843b1a7210f40c58ccb076e1e7a21ec7891b2510ee15b903d08763ba421e818b006a44ac6f5443d89b23c1a21dd03d056e082421d818b020244ac0e2843c8877040426c84ef03f607fc0e6843b021d13be1db8815021d136608083b903f607fc03a80d509b10a7e036810100060adc1048059053e3f6469c8db309de1b543c9c1fb0316068c67c803522591b561db8d9d06aa1edc8b744db9c3600d47ac429f80da000c14f8d9300da000c14f8f0700da000c14f810109b6205408783b721e5136e080881521de043a14fc2b709b634e481e912b053e3ba46f5818b0069136e1dc800502020adc104805900fa136c27781fb0406062c66582c703d2348c0de85fb1b6a12d40b644ef836a07340e78d9d09de36d226dc101207a44ac0e2829f031610f619b84079c3a00d47ad4337913e20fc08580351b8d0a7e080912b207a0ee40fd80d5229d00161048db31e1a39cc080912b038a388c5358fc2800700040368ef3000635b402a829f1e3e039c0ac81571ee6397c755811121fa43fc7bb8f85000a12bc25a84bd1f063df42ac843d029a0ad419b820787ae0f5439840059e3e06dc0038005040e02d47a3818b21be1e6214fc0031ada0004036829f01d6037c7c18e0b080e397c84380450546136a203c10102aa3dcc75583b9039642da14fcf7300da00040018d6d080e397c08080551de60ee414f8e0b0daa3e0c3c4818b0f263ddc3cfc1cd216d1e4e15c803521651e261dc91488dab000c6b6806d00023bcc02a84071cbe0a7c70583b902021b5416381cd040607ec2db818b0eca1e247a382a105f11e26163803505763e1c37f900e8dab0a7c70583b902023ddc85981bf0572081c01a8007031612d40fd81cf1f090a7e1dc8101210e068c05b82a3053e17dc0fd81ff1eee402c7a38f85036a3e0c10384ef896a001a203c10100aa3bcc08581551ee63aac1dc81cb0fce080c0c586050bf63e0c7c281c1096a02d44098f76816b01f415c9096800701b43ed8002800f01f415c83552185000e0368001207a3d1c10380fd1de6397c08580031e3e054c0c68f731d56227c3bb8f76800701b481e8f471cbe3bcc10380fd2256382c53581c51eed000603680030002037400384071afa039c07580df1e4e3e6c70982451ea2437c02380b5034d101e003800100da101c79380e101da384a203c00700060f0e89482471ea10ac689d8fac800f21dc00341a7834e1d92143c4c50835001e000800300da001c69c80ed1bd6038476d80b1a252091c774400780020374001806d000e02c414387db19f203846a48d9321fa1e7c691428781da364c12cc2c70766438405dc2471ab502de0e69142816b0a8c88940b1841202d406e80b1016e44f467c80e11a920a1c3e240b7816e02ec0924127824e03840778e22824f37dc0728f3a824b386c0708f32817702dc06e83b7039a02ec8529022817707341db80dd223a0a1c75e40b7858e082405b80b501ba0ecc3bb81c506020be486088110de609fc08582630fd61fc43d787fb103602ec07080ef1baa388c80887010466)) (q (ReplayFast.packedGroup 6 0x21c040800d010a007c0418d2d063e08bc0d58005076a281473dc25b1df53446043800d010a007c0418e8504fe344473d831f045e0014502825b1df60ed47e24e7b9a223a14065801f047234b605f8081001a021404188e320323b346ed8ee71cf63b84696828307660ed40ab8ed09d9b021c0428083044227dc0028a0504b63a0669882451dd534467428953019602fc043800d010a007c0418e8104723b7c11089f7000a40645028d1104b63baa742c92d1d9a3a1276fcedf065a39ea766c92d12a6032c05f8081001a021400f808311c63a0415383b9203208e46888ecd1a5e055c73e4d11865a34441228e7a9d03032c00f823906fa062c4a9808101060c7c74083b91fd338f41968e291cf206546e54e81817e003480c88e30192020c1df81fd1102272409f8e7d1a2209247404e85817e020400680850106238c7428fe385561b1c3618fca9dab19ac5044e8587660ee474290191daa055c69a4e3d8102020c7668e3d032a377265fc74d010a020c1ae8cbf22993f6636182aa9f9f1aa412d835d0d0a3f36437880a9f9728247e4c66b13ed3f1604080850106377c76781951c7d3f0e43786849f83155c3b64fbb8556032c7dd4fbd8e5a19327ddc0bf06013ed611582ac920f184439847b786fa16743b188e906fe23bc727876b11fa1edc4728fa51f591ede366837d0e661d34043808506e61edc48686730d5e23cc443886f120e0014653c6671209241e48686af0d9a242412d8ff30d0a23d4304860d194e24123dbc3730e9a200c3c589071212183c354825b0f6e1a127d6c67512193e963b18081010a0bcc1554f378e9a0dcc79b4f9f935a00144d54f5982ce2742727c08701063d623c5c087010a1e2a721c72d0649370604080831b82390a6f8c73b1f3d37066e08e4f032637c23ffc8070ffd390e7218ed49f3f0cc43a28785112d01ce03983c09f3714542544f99810e020c29285989f2f0dc439d830506fe41aa7c3c01d019205227c2c67512d13e0e06580bf05f9390e72181951bc937060c6818f1b813df633789629eb709347664f598a4a17642cd41418596084c11d40318062423c0a0453582023cec1058ff9058a08bc17e86bf0c2218bc18387650a6a1cc279dc2c51e3d3ce602480aa9e6f1aa412d889d21760d6210cc21904361cc279ac73104360db2795c84710b217b278fc20b04753c5e08285129e2304041dc82f89e1f073406d4f0d8b6a12443b24e9f8202073c06d4e8789a6106273bc2c3052a39d610682749cd30ee41da8f9e9ccf3f5c6f54e658cda199c60e4e638cb6198432a8c169cbf0ddc1d54e578c1a189a6e1c47708e6370a729c37705c2401a723c69f0d76119a320c4d30ed10f5e2aa83d70ed2190420d4e37858e0be2713c85d1145389616882389c47127c05586c30a25388608d81889c3b207c1d5477d80ae1df270dc04f005137ae30d87308f930ae4104832d0f9208d225fc4bf0c76102a6dbc1d1022a05426dac4d108312ae62658ab886070a8c07b80aa85f70c0c06282fa871b0e3418783669afb16f405281b29a9316cc3b24d398a4a1652665c1130301329e1f8862e994b0d2c1a04b9b869e0f025c7c6b70ec92ae61e9841a95431afc3864a6b81f202aa511c72d0c6922862cf85ec913f147c2a1489184560c92444c309064921de1fc85428d0f1aa444e88690d0d20fe443886f0d1120de43487f290270fe431a48118c261a5a3f6c5af08c2164a3edc5b10fb51fae3eb88a28fcf21642f547db82f616523e3c617005104ce09985428f8b185c30a80288f6f21a444e47b58a3e164a3d7c5ab0ec91e7e2da90da8f370bb488d47998dca1b8c06d81ef0a16181a3c9c6e501b507d686e83aa83df07d40f780da8f2304d4192478985aa1bc23bbc37d0ed91b5636687688baf1ae43b24561899e13be37882d50ed913ae350876489bf0bcc1df44dba1761f3a26cc26f0d3112f626b84b785e61c32259c7d30fb2223c224c7610e2e1d1221fc6db0e0910ee41b884a880f0c241b343e185e61c221e2c1e303310f0e7fa8849076f223c3a243a7898e142c06d43378c1a1a22133c08101ea036a12cc5bd2096036c04081ae83d316bc2cc41e5879610e415a41c588d611bc1e69016836f073c0819120824f186434b41258b6e06ca087c5ab0b6a060c00780a881db00f405440bb85921c0426486f0816f175c29285928167074408a818081631b24255406d8b1e107a033c1d10291016608981c9033e060201cc22f06160c8a002c6b91cc9000e0c08185023a164a000c06d0002000c0028f6480570bf406c8510800b00141268d7c800f01247f440059dfa0f0c7938f93207a3d4407e805d00f601643ed88891cc6406403a8e1302a600e400780431d5e432487f8f97089211047ca83c51f360af423e88a0800700040038067000e01b400280031a723b6c02e80e1111237aa001c005000e000c000806d016200ac0598d93000e03747df40b381660adc10487db1a9203840f28cf9016e348c87e81b71b3902de3ed843b04b23672015c2b704120164203802b08920374038803d024900ae83e903d00ba037403e8889218220440d5901900ea2e3c085802b058e0ecc17c830104fe1c0438184fd04c61a6c31b87eb15722a84543800907c2079479b40b1800a001c0368127096603b40778db2800b02c4002843e8163) (q (ReplayFast.packedGroup 6 0x3e7c1da8e2a811f00c43b18f87069e344477380cb003e08e413f80bf010e021412d808f07663c4417e8451000a1a6c36c89c18cc619bc4f548ad9b9637741968de488a316741b9874d0e66252c48483b7046204842dc89ad0d6a02443b087d9033508c604080831fd23702047c25b00621d8c1a78d111dce032c00f823904fe021c0068085011e08c46f08e85045e0c7c002894b121238f411989f90cea280c227c6dd0e0d08c6773808f077e096c3b1827f010e02140418231076e001434d869d0f161d9c395859b1bf616e473f43b78b3a0dcc3a6873312963d6439d85af135a1ad41abc3b7110508c6043800d010a007c11780050b5a3d62047c0c9017e022e2d981fc80633e1c1a78d1104fe003404583b9203600c4074825b1bc2023c74240e98196007c11c808501063bac77b82491a6100c6006901b07723b9c065801f04720214118803101d20a046b0824f1ebd0a0612282431ae903a6065801f047202147ca403184621d94006901b076a0ee4065801f047209fc0408085063e08bc8a0862d0d7e0a040df8fad02ca0a2c1ab8dbd19da38046e78e1101d20cb40aa803086af02040428083032602446dd8e59065a24da145c081010a38340c98e60850302147c58f63049235e2118c3b5077209fc040825b06aa08c40478dfc84630a141408e16811f1d94043800d010a007c11780050d7e19d4501408b9f0e0d3c6888ee706e609fc3998087001a021400f8ddb05160d5c045821f045e0c7c0028e4911d224247ee83050d5222343fa8807051a0d6416b837d077d022e145808b1f5a059c696867513a5022e77d828b13820d5c065801f0472021c0408077010a1d9436086bf1c7638fc1108f4d1f3e3d446fc8f3f1e2a3a6c15988e9115a23d422784510116023c0dc810d0462425277dc28b06ae032c00f823904fe02fc04283b305fa1d9435f8e3f04423a267158f9f11d138fe065801f0472250c4828e891c91270613f80cb017e38fa1abc27f019602fc12d835506ae270477d8e3f971e0bf471f4efb84b638ea71fce3f171e021c04280051bf6436c73fc8f502ce269a6fdd0211bf6273271fc087010a020c2cc85970e561a7c3b383be9c7734b47ac49c1810e0034042801f045e001446d894b1eb23e646f8813f13810a2e13f80bf010e0034042801f01060a2c12d8e3f1bc23a14117831f000a406446d890913c2078473c8e3b02aa34aa71fc27f019602fc040800d003e020c17e87650d821adc35f89ad121208bc80489ec8517032c00f823904fe02fc0438081010a020c6ef8e7f1dd63bf471f8ee105163bdc1d982fd21321d9477d86c11dfe0cb423b89369c7f02140418ecf063e392471f8153116537860408083050a0a046f04dfd9bfa0a0c7aa4ffd84b632fa7dfc087010213fc2544ddb9f0e0d3c6888ee704fe003400f87651bb63efc2bd8ffd1c92096c808867514061afc360822f13da403c4d6501182ce09fc06580bf010e0034042801f000a1adc35d822f05fa405c742822113553ff633a890d0d7e3f1633789049f7f3e1c1a78d111dce1d946ed8fbf1f4a23f44e8825b1c913efe1a78d111dce1d9413f80cb017e021c0068085003e001435b86bb045e0bf47d289cd1bf6269a7d2c087010617342cb4e49810a3f147d2818f032639227d2cfc5010202146de818d1bd93e7e04080851bf2063c78a4ddb9a5a02fc7df801f063e032c11c808101063e94474893d02ce3e7c49b80911ffa376a7cfc0cb003e08e413f80bf0d8a1aec360894305fa3e7a7d2cd2d017e3efc18f83051f4a3a248088f9f0d6e37ec47a89a702ce08847424dfb8102408447e89d301220b7c1108dfaa0433eb480bc081010a020c0b380911d0a37841408ddea02309fc05f80cb07660bf437f876aa01f020404189091eb2402604882211bb53a2613f831f017e3efc69683051f4a04840658087010a3a241d982fd0d7e1adc4d589cd1d5e27b2744c3051f4a021c040808501060efc1be8e89000a1adc4d58905139a27cc048816705be3782744c08101063a2412d8909135a3d640488e851ffb37741228ce69d130c141b98359101a1f5c74486bf0cea3ff2744c9051d1227327fec90d13a63a261b980850106168c0b3819b1d123a127d2c27f0e66032c05f86c50d761b0417e83bf06fa3e7c48289cd13da168c79b4f9f810a08847428f5904b63e567a68d5104923cfa7accf5912113d962db81f7035d3d3e86c8fdc9c6b021c04286a90d663e7a715cf4f1d360cb479f4e2988a6160a696c087010616b46964dbb9eca36ec1da8e349b7738a46dd818f1c553d9671783551c513c2e3a090649a233e1c4b58d111dce24440b389d70b5a25ac7c38d111dce24440b389d7010e020c6964ef5863e06aa757c25b08a63abc7ca4ee78b763b8a757ceaf065a3d92771c08101063b7e09a81b09d9b183412d84530d113a261458ef69d0b020404280831bb63b841418ee29a5b147c2cc4d119a2224444a980cd019602fc0408085003e020c11c8d2d125a3a1476687630b7a16dc7d282ab1362279c5048513076613947858ef5065a3a22766c08101060c7c0d84e858102021404182a7055a0ee43b181ae9a5b02fc0068d2d20323b32696ce8501063b7c6964e8584fe021c040800d010a007c041831f045e06c400285bd0b6228144d889d704b6114c77e4d2d84fe) (ReplayFast.packedGroup 6 0x872131c27d03830c3c1b4410b81ca07040c9857f22c644dc085403d807a098a40dc04322c11fc6816841a8da7134c20d458f8c321a7a085c10b032605aa22dc58f03110e2e83c8238858315fc0b741c7838e0b041c542e78a4e0b761ed8730816f16bc22d80b684c703cc038408f80fe19fc104808f04c61fc4858881b21f60b9c369408f85be0b7404786d29c8306bc0928113031138fe267869107b611a271ec1ef1bf138ee443886f0d0538d6437884a9c5f052c1a34e2b80be052c00e80da9c2f168c3a5830502ce4162708c585108b21140cc4dff8dba1da26fec51d0e6137ee01f90809bf316dc3034de587261db26f0c5250b262ae42b14ddb8ec6375e0d781ad008a02aa6e9c6110c5d373e186812f0649372e36480a5055537061f383f7005136fe02480ae9b7b021c0428f3c9b77197c5004cbf80621e9c0008747197e282433788f913e532fe33a80010e8e00c4493c66b08a323e44fb40318062249c4b58f850062249c4b580cb003e08e4331866f12ca258c36e86110c950a162cf8d2d12bd00c6228857308a20edc1428031000224b44888cbf0b6a36ec7d289d69b7724b44898a090d5e0dcc1db8911060a059c2d1879f1ffa281265fc081010626c404882811b76275a228c031124e00041428305197e34b44eb892d0102020c6de8451122136f64d88081010602446ddc1671bc532fe4f385b9197e436c5024cbf9a5a275c2cf892d0d52096c2dc8d2d13ae0dcc0408083197e059c76f89109a7f0df43b54d118c621cb419048378c5e18dc304821f0d0a20dc1464ca78d4e3b324dac6f10ed125064a08dd708e6374a4a0c47708f23b1a49ec3c9212924de00f8238924f00043a348ab89ca22aa474c2fd07810a1601880010e8e254a118c72f064501be71385ec8063000411880311dce01bc47482851281244e2da8926850b34b42d9893d02ce020404280831df2378c12d80911296436c49b406f9f0e000411880311dce34b4489806f050a0a266a489ca850b1ccc0658081010a007c04185a302ce0c141b9874d1df2378c74182890ec2203c1ad832d04723bb2037c23100623e1c0008ee712260c141b987330e9a020400680830d4201bc2d181670ec232fc6f18e83101e0a0c142835b1e023b941be832d077a14d4776406f9f0e00040188d2d060a0334010800d1396329c46685650ae218144da898b056a01bc09f8ebb1a3610b475f4ca780020ef41be8d2d0aca37c4466813f1369244e696890111fa16cc6a48001010e021465388f50cde241400289131211329e49386c5194e24323c5c6b70f15244e12d84531f2522ee35f8764806308c401888bb1a5a0dcc399874d010e021477388fd0b3e3f7444688290d521acc4848005120922ee77388e8806300044898d2d127a059c0c585e7019202fc04180311175247e4468fde922708c439985a706e61d3448986b31e9d244e39d85a706e61ccc3a68357010e020435086b50d5e1aa471a89130b720fe4255491393e61e2c4f648ad8c321b9c34f47b79c9a39040c78dbe88f70dd469f4231922600047c38d2d124211ec2dd85b311ca059c118447b9a5a248404188b71dc623940b38e83027e247c2b2823191ca22dc06480bf0106248c018c1fd03c23b4a000cf87069e344401887b70462244c065801f0472000477388e508f60dd43a68087001a007c04188ad124634b43b2892102ce19d449589270d6e1afc48e8929045e114c7798ee904863c1269fc73b0e9a33b63998356924f1b047df48ad8b4e13ac69f447b8ec619d449586630e0e1b7449340018196007c11c8231122603340648015010e021404183b31e2233b400088e504b2247435886a7124a001449440018d42021c040808501061d9469685b9124224740b386a7115a11ec0004ced846233b4489874d1dce239469689210b4634fe3998f4e99db0dd477388e4846333b433a82309a6316a42d189a691f3020404286c71f6908c6065801f04720ee41d987a7010202144a7823111f21b1c87448f98f4e23e2118c081010606ac4868e491b820d541184ced8f4e020404282ab0d8e24be33a88f98cde27ca3dbc031122a1e9c4b4834f0cea34423d3c081010a0bcc7ec40e98ec60aaa018c34f1a2200c44978ee701d111462dd8ede876f02040418f6481d30edc3998087010a23ac1bd80e912c2169c7ef888d10521d244b380051ef90ede04380850d521acc4b3800512c503a607488ea850316ac7d240e99a5a16cc4af876504fe021c040800d003e19d44b486b70d7e1b044b38963045e256c110809108a637fa047c8550f4d00c61a78d111f0e3b9c018808f08a2021c04280050196007c11c80c9017e0204140831f0f861edc1dc83b503fa03a42d585b5076e39fc47c8091051633b41248e0091f3021c04288e91d5e23f23dbc0851c9223a448488b31a621edc47c813f1c5e345c0ac8e8e9a630c142ce87331e6d0a0614080cb003e08e413f80851e7e34c41258f4c9a63020c0428ee10196007c11c83b31e223a22140c0cb003e08e413f80851a621f0c14082531ac10a060658081010a09141408d1719da0ecc7888d791a7e0cb40c788e88f8702fc3e14d31810a020c1238eea88a3023c0188f87069e344477380cb003e08e413f80bf001a0214041822f0cde24144a18451203216b44e681671d01114604280831dc2))))) (q (q (q (ReplayFast.packedGroup 6 0x344031805d00a6006425d87030d6e1b0c37e8f491b0a09dc6d88dab056635ec260863d011d12ee06980d10182018c02e80530032144423886c90d76122c13b8dab1af612ec15b88a505060bf46c24ed981a6030424f8ed90a21355e4768f5d00ba355c2138d069aaf403c7ae88ed00ba0c7c21382471aad109602f805d1a3e10946924f2f88563cba80bc05f00ba40462138d1ea01f3d74476806300c201746b584271ad13d762198f5ca01317fc3b24ffd8c0a3c027e3c4351f8d3d7603188ed085e01841268f789cdf1984339866d11aa23744688cfd8d7e374a476cd0f1cde3d74217805d084614fc06980c100be33f447685491a1a143c7dcc5650ae619e44e34f5d8a7e3d747378423085e01747dc8d0c9ebb10ac737c06300ba3d7429f8e6f086a34227eec25b1fa93d762118fdd0bfe3d727eec42301a603042878fb9892e3d727c0d099049635fa7aecee50ec9270e2a489c30ce6271a772c0d3018212647ac85109db3002c5358d3f8d861d92687cd3f1a1e018c02e8ed91dca17e46d784270a7e369a772cd0f1db23d747724cfb9b6611e467d41c182f607027aec05d0856109c29f8da49dcb3b64687806300ba36b4218853f1b413b662198d0f1a7e3b642fc853f00c610d42178fc69db3018c030842f1f723e0418f82451eb939c62138d8e9a7f3b641d789e50cc234fa687c06300ba343c6848e71086a39ba738cd0f1db2018c738842301a603042fc83af13ca145433085ef13b9343e21790091a1e15b41d74d0f80ba3b946874d3f8cda34fa772c05d1ffa01747ee8ee4a0130174687842320120ebc2bc500980ba3ff62fc8ee591da343276cc05d0bce01e476c83af1dca34347eec42301a6030428785150af2067c02e806119fe018c68485ef0c7e27a44ff4ee58bce3b6403c842300c601747ee8ee51b593f7676c80791fb93fa6366806300c218ec327867913fd3f76211805d0a7e14f47978f010ec936a62138da89fb323844b8c66111aa19b44b84fbf8c2218c24f4c6610cda27a2797c4271b493b6676c8079084610bc2198f2e9f6b125c3b24f2f80c614fc7e38ee59e023c4276cc42f00c601841268e5c9beb033c06082029bd33ae40ab8f2e80f3018c02e842b00f2226e21a8d9080f310d403c4877832a3b92274c4e91db2064c6fa44e9832a06346f4419f8a3a16e443b407980c610ac02e80611ad6017c69084dd09d2108c1d780cf018215e42a28fb51a8e07f410183b51b36070c19682bd113634dc0d0819f19ee342403c810921793ed61d780630856017402f8d2109c210c46d0853f1a12054c47088c51f4b19b41fc88d09eff1b2405284ac9eb3006c00586c10d7e10027a8c5bb221d3d26069801b1d5d33a62d6876499cf339c67481931a55339e0ca818d19cd3b9686380949d5f1b0435b84689a9b14ec3b243af8ad20eba4a2c06300ba10ac6c848ed80c601742158d08875f3d441d788ed128a04fc2ba8f7e928b0ebc4a248ed91da0ebc067907f0182080c6a6806100be093474648ed875e033c83f80c10406017c02e88ed1a2635362ba8eae91db0ebc7a888ed027e25162ba898691db033c83f80c1040601744768d4d00ba018c6a380611a7a18fc06880c100be2514326864f0bde1cb43b38301068e3d246a049459e9e2512476d07f1ea23d3c77243af819e41fc0608f5104060ebc031806100be3d6421a8fb511da3eb409f8ee51f4a1934327872d0ece0d1a7d6c06300be01742158d209f4b3eb406780c1040601a47da81e71f493ed6031805d0856351a7d6c66512ed3e9633289dc9ea30ebc7d28f510bde199446a4fa58aea230a7cfc66b11b93e6635f862e9f2b0bcc1e04f7f9e9e24ca726c05f00ba39327bec6ab00dd3d961a687469eb3018c02e842b086a36ba7aac6c70ec93d4646784e711b93d3e1a58e849e9324c4172894c9e7b24fc11989dc9e6f16e486d4e4d9c663934682805f00ba3c860a98d1a9c9b017c719805d1a8538ce726815702b238ca726ce4d02aa3a4a78cc6b908d13c560aa8ebe9e2314f43b24f0181a6030428a86c10a1d3bfe02f805d1a4e35340a98d0e9df70d3c1014ee5927e079c4984eaf931a230c0f3896c91db26dc0f3896e8bdf018c03086dd0c9d0ebe3a38575069e034c06083af0bde23b446781e311623abc4618ee51df3018c030842f049a3dfa772c06300c201746d68d6f0c7e19c446a89719d062342476c06300c201740f381df131a23fc03488ed1b5a3b946b748ed81a6030475745ef81a603044b68971118201a40f088ed0bde3abe28a8fa30a1d17be031806100ba36b477c8d6e875f033c060820301a6018c030805d1d5e14542f783af12da23040348d471a7a3be631f867112ee3a0c4b945ef9df2233a1d7ceaf0bde218441383ae9df3018c030805d131a01a46a38d3d1dcb18fc3388d3f93ba3a0c4ec43af80c2017469f8d3d04960ebc6a04d3f84aa3b941d7c3af0e0234fa774cee51a7a092c6a04ee5849a095478c4ee1871e0efa76fc5b10ec93b36681824d1cb53aee030805f07320c3c1a34eaf80c201746a5824d1e4135767a4824d1ab93a6e031805f00ba3aec6c881571e61101646a88c3080a2322747c249048a3d4a744c6c70456288c1904e8580c2017c18383429d07018c0308e818c2219321a2c06100be0e4c1a24e7fa0d20eaa730c72b0e5e) (ReplayFast.packedGroup 6 0x40420dcc5bd036503c602e803b00be00bc078842b1a4903c602e805f084603c480840ef805e10bc077803b005e40242118ee5202d03be02f805d007603bc0a2cfad1a4904f602f8425085210b476340958b72150a01dc0ef006e00bc04a803b02a6108c02e8f2f00fa06e201dc095005e00dc211813d0076048406780c100ba005c005851d0a8616ec2dc85ad03fa22c40c180a919cd00ee01d8578827b0254017805d027a23842b68f2f119217e42a484271b4d04f604a8e6e82131b147f64095827a108c04a802f006e048406980c100c20174104823502aa0a5c08481451a7a352c31f89ff13d20fe428785650bf226f42a48efe828b14ec211806100ba01f46b7863f13fe19cc4fd8f590ec904260aa8423052e042402e86391a9a3d6477281eb1a9636cc25c83c9028a15942fd89c31b710516030805d1ade15e46fa8545076a10346cf882f03860cb48188144852f108c2b98569075e152414b867113710a5e06980c100c201741fc8e830a1e26f431f8d6e846b00bc7ec8573046900ee01d83ae841300dc0a98fd90412179c01b8153005e08d61d785490ad22322104c03702a6233c2b9803702a6233c4708fa5005e108c00d800b08021594741840483d7034c00d800b09223c6420041c79c4e17c20ddc591030506e62138d44828717c4087c85d1049025601b8121012a393402e802f0846017c0878d1b085210b475c81431e29043e01b809502aa043c25d416da0fe15e2087c05d012a00dc0aa842302423934087814381a603047fe86051f6a143a09ec42b005d025602e80ef012a043e4a28d94812b00bc02e809501de39c204ac05d01de01846b2842301a6030409e8497012a3e0428a4095827a11c401b805d01de108c0788cf10066017c68d81090c0a350c08781b9012a15143cb87fb028504f621180d30182143c2b2810f80ba017c0778d1b005e23242a485f91b2d03c677280d30182126c6a4850e81df10bc017403b8a922322017c423007600bc03e84351df1039e2dd8ed8811f0b841bb83b080fb034c06780c11ffa18140fe90010a1d01e62198fc6805f00ec017806100c6093478e402f80f200bc77c803a80f310d401d405380f223fa017c03b00a6093406980c10846143c01d8063006e01840178e09093610cc7bc402f80be018c0308ea90212034c060850f08e20564073802f10ed014e02984230bfe023a029c03b006e056409081251162033c0c5801700c600dc01d805309d2060c2d5819508461d9477284331c3d014e0c580c1001602a42da8423011d00ee031805d006e108c02f8d911a420424078813d1a8e054c0dc81430ff61f7c01d80531b5a17fc03e80e1037501f62ff85e700ba018c02f8d210372054c0f581950375014e2f3805d00c6017c69081b90212054c0a187fb0fbe033c060800b01de07ac0c58195031a33dc69b80a9014e043c80a403b80ba018c02f8d21006e3644078813d1a8e06e4084815302861fec3ef87b3084600ec6d680ef00f207ac0c5819500a633da03cc5e900f1014e02e80630182002c053827f00a608d46bd405381de0174031805f1a4206e4084815302861fec3ef87b3216201846b580cf002e01f415b82090efa098426e835303d606040c68d36807701740318d4701a60304287816d00a600cc01d8cf709363682029c4710f2a0174031805f1a4204240308d6b00a6025467b849b1b42123411a8dab1af60f1c0e342358182002c053806100c601746b58235052e35641218d84812b065404a42358182002c14c80a682db11c43d6879500ba018c02f8d211a8e054c084818b02da33dc24d91511b41071e03e82090ee905b6019809581c2025209ec06300ba017c69081091f7237d41d2805d00c6017c69083b51b36070c0308d6b07723614159832d028a1ee440c838881e3017403189711b5a23b401b805f1a4204246c884230036002c271813f02a604f46a386010bf636bc3b280f10d921b1c200863c81e312d4030806300ba35ac06880c101e2071c15982bd057e3614734816d1b61071e68f806100c601746b580d100a600643d287a3213e205c85f82351af609d413b83530d1e1a346d58db10582071c69b83631b35347e068806300ba006403e807f1af636ac347827681e30344060806300ba002c07280f119ee361405586c107720bfa11ac209056e199411a44e391da16cc2b9805d00c625c46d684230eca347c46284e311ba3d647a48da108e636aa68fc8e10d8219cc46e410b8076042a4b8c8ed00ba018c02f8d21006e18146a3815312e215cc4704d0f8c5e3426395854291db017403180371b22151402e806300be348421180cf018215e41d788ed1b5a342477d8d469a13054c2f488ce91db034c060850f1e0245aa01bc42300c6017468788ed1eba00dc6ab8f011a3e3c446844d1f8846034c060851500c6018402f805d084e35a468f85490c7e092c6c187010c9e36a44de85691fd1406e2bc900f8b723b6628e85428977018c02e84ba9aaf23b47ae863d80c60174260cf2f0c7a368201bcf5d11da018c02e8037098236846a386050c7b10c46d644c180ba109c6a286051e5d00de7ae88ed00c6017401b84bb9ce2364201bd00f1eba23b4687806300ba16cc6ab8da100c6017421184311b5a00dc0ddccf7011f3b643b2403780ba018c2188dad0376108c07080370eca)) (q (ReplayFast.packedGroup 6 0x21c62dd88710ee6431a3bfc38f1ab21dac26a85e501921dfa3f3cff50b821f9a856c46b1df7133477d48718b760c2409a83230a86147c856887106a142b61c790ad1ab1431e18481350646150c01a8325069e1484291822d200a03046fa90c6a1bb017403180c101a6144c22550db9c220da486cc1cd0359431e05581b2a18b0da41b58085217d430e041808506d5430606385e4a17f0c5418b8028806b020c01a50bd840606ba85bc36b010a42da81cc0d9018e0bf26d3d03908d6369c2b14e2f871e0ef2708c1ad036203d41014449912e11226c8ce11095521c61878399208e0d9c0b98d9104ee185c10c8e3b10e238ba6c8c399061e0d9c7d680d9059e36442ab85e49b0b0b0c13b477f83aa3612044c77f011142b628e90aca16f0e3c82b836b21670b3c3b54fad861e0e647d68346a15b1cbc1b490a983aa42962f284d50ed5426e06c85e49c5f148c3978399208e0d9c0ea80f11c5d425e1b387b30e61423e44e905b1fd522ae2d288aaa11b0c5430b8730a11317043f38fd2963f2c7c35386a90d462be283ec4e115d9312e62586a90d462c8a83ad0750d4e1aa457d507596421ad4626507383e60efa838c6170c221fc2835c23720cb1934325905989a60ad26c2c0d503b6415a3fbc6c51b090a3e187836706d203c40b981771c5d02263fb882107520ec41be81dd06ce06cc12b8089051d412e1be876ea08f0c3c1cc8368a0770c3c1cc8366a06b20a4818c81f0761120e27280910905408e854844a989732743578b20963f408c62586b5163d409642488432091408e35686af15ed40864218848a02f405c33386731829405e648866d18412c4e80b86af0d562c4a80bcc910d662c7a808c1490ac5270e2d389c29ffb06fc0cb4fe98b4a167c6154fd9827e3732162c2c50e0d3f3e30e87309f8f03dc0534fb99f7231a42d18ab49f73167c2d38aac9f5b03c41b34fa586da0da4166827690e71b048b54871861e37f20cdc87310e21f6441c837b033521ae6ff8c0a890b21ac341419b812212140cd83df0242150a7c0cf81154a169455a4f818b52169c61d4a9f9f0216942d38a9e9f0330d42d48aae9eff16b428f804f0096150a7bcc2db200d3d7635f870487c31b0c1f04f598e0a01f43854f57861e0dba797c6b3105121562de9072906321544184e719ce211aa78ec2390c993c660b0825706d93c561bb88a29df7133c3b447c7873a1db21fec6370c620ff43e34ef9a1f21c32772c82721d93b6627e87049d8f011c05747758b621dd216ec3d905b93aa63528ea89ce303640638e709d87041417c4eb39d661acc3588af69d672c4c35a8c3e9d531aa43538af29ce30be47234e6f808e02a2734c1e320f539963ec882703c60de41b6836702c20df41e283ad01120b5c1554e638d4e1a946214e5783c6367a723c4c3099e1c22720c52d02fe165271dc3990ed9389e1e984cb08d1388e3a4860d0d4a38ea528c1e303be294270fc5c100dd37c609f8df09c2311bc26184ac945328a45414a1183c628426fcc6670cd2308a099c5b907f604ca6dcc1e31b670dfc0fa4dad805e26824b6c02f12d936a682e835c9b4f035c0a443578e720d5a6d0c2c304f9043e08783b08fcf211c3f34d9fa1ee1d1219bc6a5066d36461cc87708efb1df438887130d12361e71a85888efb227441f905b0ef936161f88dd29b07074408a81829ab7040c28a4d59871e1db20cec7eb0339355e08283009a9714a43984d47904e0ea26a2c529028e158a68fd019089521b642f886d0d1107d60fa8fde9a3713f41f8844a9a27203c1ae483f8e9220fa67bc1e3038d33c63518c949453078451449fb805e23c24f4c7351289270e0f18196937b084c165827c92e3078c5ee49458e921a94306883e91ff32743558c9291db168c70844b38b6e39020dfc733096502d60df80b48f930dcc7e741c383861f220f5c37503d5226607c8e2290ef195473248198d824392408c02d1131138e2d684e2866b085419a41bb83aa06ea3fdc5bd1efd1f7e3528e5680cf045403347b98d722042079c1d501e501b60ea806c8f671a4c76147a185961e823d6c46b08d2147c1e685428efb1c8c2c4477582f61654397836c8d1f135416780da848b09146ad82491ead091612182451b0d197627285ea8c7b07dc6fc44e382f608d226ec7470c961924168833909a215540f286330977082c11c44b587261daa24dc2c5047d0cd619a823c892f082c11e448d8c261ae4318445b9c8e1a62216c72f068510a61848368884b03e4056440d8bb234e2202c6670cb62e321e3c3c7080a1ab43558c3e880b0f1c64886b118950f1e35186a70d4a31021c4c6690cba19cc64742c18c22192215fc6750cbe307a15ec6770cea3062159c6530cd2199c60f42999832398c60940f3823a116a076c0f301d90a5e106822e846b147c2ca420983aa332a0f5c5a320e1051639883cf027b187401440f184263aca077c6bb0c3e117c34b407d85f21b0c180407b820207ec10182f90602014e2db8d3e807701ec08681bd212900de03a9081018e004c15a402f80be017401d802f084600dc2178d1300fa051201bc02f085e0774077803b005e00dc090842301a6030402f805d01e233940ca81eb0a1e04f469280530a7606ca0f5c0370076017c02e80f119ca06540ee80ef005e048421181b900a634947808765092e) (q (ReplayFast.packedGroup 6 0x1a0a147c0890b6e0c2409a8325051e07dc0d98047177608ba810c38f06cd3fee32b8c9a851f0c2409a8323011215cc1474fe986a20c827e1c5d11bfd3de62e687da9e6b448444e4f2b8b6e1d9278cc39d02e60da2759c39b1cbf1b943b54e358ba61dba6d3c65918911e662db87990ed1140684b876a89e3140427880da9a8f19d46404cb59c6a3faa1abc73306ad31fe09a894481130c240444c77a266369a636d053078131963418e350b0d31663a485a1211d314e398813d8c3604f2628c6c107de44e261fcfcf005130d60bd836898570fa42a14c278a3a150c2b38bd9809e1004013822e9787013c2a14bc1827e3a4a5dec7df08a6218c82d8586811304d41928bbd011110ee28d843a977b42cc5ddc38f041a0d9a044c089026a0c8c147c28f06a11fd63fa881e9693149c6f54b218d661a945904b3f9c6a0cda589c6dd1bfe1c1c7d38704961719ac63d443b8e8204fc21d494586a20c8a438c377221a397a21dc5c1087521ae1a8902e909f113419b477f8dca414c240d07301b510ee2a5858487c710ec240408987c61dfc0448871162630d45858c7f10d631942d08453178e0ddc3548749128a15a40b08c530efa146c12b8feb080e213c16d837d1a8d2c061a58b0096270224438877f0b7a45a464085750cee3022435c17b12892076209864e8eff15a440e877f0b76251440e8173160e0d843b2808910e204d4191832521462c4c36585750cb219c44358c0b0bca1d9c268864e962745a42ba866b0ce2303a583d0a50ed925162dd8309128920760bd91270b6205ec696813510392c162cf8f2b1fa52c0609a832295e313940e34a4d96261a8c35486a5162928663068ffa903b06b470880d5039a415a3acc60d0d090d8e18481439e6a3e92044c3e30eb215d404490010d821a842de828f10e20c2409a8569064a436c6db836302c20bec203837d15e2207459f81430b3e286439a8b1516a6316c52c82db1775050e6288b07149a30145a4813f03ce01a4876814302b928665e18b05160228648128ac8903b0a3c335881d0b3e19dc5ff481d8cee2ffc5738b35146e2fcc3a5881c977704fc65a4bb59dca28f259fc74b0e9231da582c3771ef12bfe3a5874918d92bf63678ae895e3022480086c110e215d45788bcf0ce22eba578c66b0cee2ea2525c0fb036529165ec86771759290e443860d1f851d6618480890b7a1d62520c76b142f13543b649b58bca26d242bc1350365152e810854a903b04fc16f8cb51dc91f9e26685e48dab38d4341408981120f8e1c78309069e101c859820d0641050e3de8820811315d4438830901120f8c36a87e717fe3fa45258b05185613840a146d586121f9c5e043e381120c242ba83e30fce19c460143e3811221c418485751d521d243068857103a1f9c2d287350daa0f8c2708135064a087c313886710ca21744438a170be1207639a830910e23aa440e859d0eb219c45f048578ce2215a4a2c13521b5215e18487e7174920761848a410fcf16b43acc1350e1f05ec86d46d595c63b94519408990e20c242ba859f01121b5461f8c150b7604d42b484e121b62bc462c46d58e6a21c42ba80890b3e1d2c2bd8ea9148a1b543ac86710e1d1d662cf830915d616ec09a856909c2436c5788afe8e1f3b9451d46d58b3e0c245d684e10b7604d42b490db15e22ef2044c59f061215d44388ea90112114c3878bbb0b7604d42b4832521b60d8c0b084070daa0df440e871515fa2b9c27087e68e2b0ddc872470f811221c42ba859f06123aa4306870f0e2a0ddc2dd81350ad20c9486d821f02c21b5443188570c4e0f8c50a914315c11c5639a84530e9622744a28f190da91c3e3068309051e16ec09a8569064a436c10f836302c2101c36a908510c6189c1ef83e30a861cac290865920ca2eaa044c8710aea0c24754828f0b7604d42b4832521b60d8c203837d1d6645245218bb5167e2bcc61387590e1e1c5416d813f01113ace39a86711d652eee2cf8ba909c215a48448bbaa29f013c8a6c3cf080145262cf874b14862ed47728af29d67167c3a58ba115be3b945174ea99d523aca8a1c1e70b8217b2812c51b0b8240947fa4c2f8e1a40f42254af7840e108236ad05b10d21b52522cc2f0e9629121b1c363041a2bda893c309069e449a8a0c13f05b608cc751513d85a60e2a78ac7490d523c521e1c739078544ee06b850ea1670e3c57b840689bb184426e4bb78a4e401250bc37703ce285a0a1c1e7028643b257bd0b304ed291657b8bb71dca291289bc257080d2bc60b087e694832bc45208ee517652f0e5838a4d17863b961bb81e71dca1d82899c4cd08d544b62938730a257130c2355127a0820c82891c34b20dd448682d8584a23f0ddc7ff511d8262446e1168324a0fb139483e51158b7e1dda889d0e9009206c2873c51b0b82412236ac4531fd6161c39185bf0daa1a0a7d6c4e50df50fde1fb8632851f0c3c1cc8fad207638ec3b5828f0f66439a887c20b0c9942de1c790b6a217133423451078c2243da882c6e309ee1c12880c2d3047143e63088632a1ef104c32450f38d7e3efa878c6bf0c6d43be209864ca1d716fc6ac485b90b61d12874c1ad036203d405550e78aba1cc2872c2db07513e6e0408087017e03347cd48c3805e230a871c50309514386081885490e321c42dd8309026a0c94863c62d0ec9) (ReplayFast.packedGroup 6 0x39126f1cdef031a378a902c1931da5480690092038cc619bc33a8c8ca403480464a865f191d480632c866b193547fe3388c94926f24dc06d51fd804210025dec5a1177947ee10c82749b2f15fc6cb4daf9b5e15fc6d551f984321fba035c02d00d547de35786ab15cd47d667691f38e761ce459751f18186035c28851ef8d861b04577809117d947b60078ab0a3d7009400786bb0d7210028f4c30506b5479e0ea8180a37b07640a7415982b246f46814ab1804a1002542cab1141e079c542519184260b2c11c41d1818a40620e5ce11039606b208ac11503a10f4e26583d3084144e689890fb860e0d2402583229d2f1ae474b50f38d860aa257cc46103d116562d585cd0b292bd6088814c95e70b4c11f41d783ae053a206c5ad081922862e088a0923b1b74324491b8b4e01ba227c91b123a2bd42278afb0cde19d457991dd15f1113e3a3844f15f219d433b91e6889f2bd48c88af521f6113c57986712271113e1a7861121e633f435f91e9089e4664841864d079615a415a51e98d7e33f48798611088610e438690830c992bd657a86630cca479e57d91398aea2b7a87dd0fb0cc62bd489c8af910fe464657d866f0cf22bcc56f83f319f944e633a90fb90fe2bea86ec13520dd42c639585950b320f6c8854f4f8ed2176479ec4cd08cd2c061838b009dff0d248374d7f86ea20a2453c349114d0f1618285a706ea0f141bf87cf21760d6a521c04f23211ea62ec8d7e8eef20a4037881f0b7e1ddc1d547958e6a290a0e3c74d03c20dd40e342618d62313204cc3c90972016c03f81bd0f5243ec41a90b10f2a11541308167013138c683c823c84f312e41e48408843709e413a821b0d2d05660ac81571c613a5e30986989d1b1b6c3834e558db61a6211ac5ad046938e630c84d893cb017c77f89e51caa055c71c49e582aa056474b470f8b621c3a32ec5a50cb9253606980d10d7a1b0c3784935929a139449a49dd81a6034434586f093b33d24031805d0896122c86e49b787e63e624c6c06300be14942ec8562927f077c74648cf93ba27947a789d913ba2794017898d0ade26dc1d785bf127e44e43a38df5119e04fc7168dff1e7938b6030805f00ba3454746825302b23a6418f8e2ca273277483f89e493bb277489c51e5860a0dfc19751b18d860bcc38349e38e6214cc19249dd8bde27664f189dd0cd627624eece8313c6197c4ee44d98d7a13621a2c3490689374e1f98dd2a34f191c8af49c386f2270a8a8c6b7234d4436052915097771a945dd508f8b62423a3acc6a50eb131462dc8c5090271b1440945cb8b56172a7bec5b122193cbe36391b09ccf009c73348378d5220da2c0c74b0b01171e02b85c68d0f1cd47be44a78e921a1a252c4a70ec612925aec7351e5d0bae17882eb01b525262b9894916bd220e2d08882929315c459c867312922d728e6c5ab2399478e327864b0c360ad28f0c6a11e55477e264876896af1bbc3b54b5185ca401a4a5c0bb0edd25264a589490cda19845a88b5723bb1afc8edcb13100547661868322a197040c86551d786ee0b841d647938dc61e4a8eac3bb1d3f0b2474f51d3872e0e5406d51d1872a1dac16490d0a39f07e41df51cd8b9a181a8e5c1e30b4e17b28e4d1c9193a1ab462651c98d461a9c6274043808642028e3c6990f42194285ec083010242f28e2c081010e12aa8e1c083010e16628e0d1611a9546fe30a83ed0c5d46f60ac81531a3146ee3968340a37307dc09251b78986143a8aec3ff22b946d62d28356a367147c2918188a363185c1128630a35f07240c451ad862606228d5c02902ee43128d2c2ad055e0bb413e5179845a45e2790c1b3035e04ac8d24e33860e37aa146c25b0519172e2e58d389a0b38cc6a18f211a0946a61f685210a85469e36c8698a34b020c01451a3810602141b650bd817e032485e5191810e46428d0c1db06d1467e35f8630a33b02fc06582f8a21b05e4886519b858609e28ccc0d9233144ee061913a83a307440a55149861a4522849c0d52125466606382f8a32f083413d519586120c8a7f8c25b1fe1464e0e98188a3230f34014518f85e60aba8c6c2cd04f9462e1ec8466a3130d0c19f81d702952ede8c18d4b176d461e168823a82e305c40d681cb023d4616183833ea3070c1c3985181850e1b4c38551438b6214b40bc914322ff442c2cc51438b62450c2ca846902f240b28bec1750b29391e723846aa2c71c348b18706a2f340148b79178a2f74584398517982560c8a747c3cb22dd090e1218d551d1e3d0a8bbc34322eb0464398489b8856226a8b9c6310e5a185430b832522e304ac014516f86160c34014515d87da45728b0c31122c142ae02490aaa2cb154c3984d7f8a4a450a121c2431afd458e264850ea2c30c4c0144f6d898e143a6c5cd8b1eda09546b84d8b849609346c5515f85a608ea8aec135049d454e8a98e10a2b70c9c192830706a1093e6e78325061600a2121c24f048635928acc37f06e207d28abc135064d35fe7b38e8f1afd43968728f67049a35fa8a9c1cf035945462de80b0a29306240d551438b62164a89cc66313b9449e4bf91218cc625da259c1ef01b6026c259510d8a5a1652872c24b04aa3592813c52b08d1071680f81c508b2409a86dcba3165204fc51350b3805e245a847c17b0b31422637e8768a0af0f2c20e4bbb8c1a)))) (q (q (ReplayFast.packedGroup 6 0x97412d825f01c612e41e481bd021a02643d2909508a6427c046816a83d336bc4b540e180b61f0c1a680cb003e07a4142824112f236bc4aa82830c7e03846b342858196007c20541e980b61f0c065801f03d20a14205c6111e390a163b685bf0ed648d406680cb003e090437886bf0e1a135c2fc840b084e115435f9235010202148618967050a17ac42e8f150556245222acca30c7e3282213d0c312c1102e6d789648813169c67b41e980b61f0c0f44283810a020c6bd8d9b1a6d07a691a80cd0196032400a80bf0ed624dc74086f10d7e07a439585310c5d07a63b6876b019a032c91a8015019202fc49b8e810de21afc38685f9069a021c04185fd05063db40f483878ad21792141c8f90eda1afc38685f90ed61b343a38371246a032404380810106346c2b78443160e18dc2cc831f0b620a0c67388e512120b6c12d88368507021c04080851a02342c6818ce30506341a0c7c2e1031d0d360408085218600c436382aa856f096c47c892c831f096c7c5416f8196032401883a280b71f0c02d4169819602fc7ac40b5810a020c8b3405b80b60d3405a887f2489038604280831ac20d5469740b590fe280202dc34d1a42032c00f8241010e021402d80b51ac235b44a18d7309720f2431d82bb0dae27ac4fc88750f1e20b44fe8669081502d60648087003a021431f89eb1402251c05a854502a219c446b813f1a2e348c69482b709720f2433f86d7106212fa05ac63f0ad226fa02dc05b0c7e27ac50080e1137e15bc05a40e18c7e251c0648087010200742a281510ce2235c09f8ce51a4612e41e4840b105a20f4335824b13fa34643c580bb1a4a039423b84ec80b7032c00f82410192007402d8a01128e15a44df81511a2a04fc46b40b58ce2265a02dc0cb003e090402d8f871a29016e065801f0482021c6b683c90972020467580831a5e02146b0805b019a032403b810d037a10246b887671ace0ae41aa80e10a8a02d42f2857b02de1f3484f88350f4a115c07180e50cf6358c05d8d6e816b17e42fd8d6f1a7a03940c780b481c302146b080831a5e359c1aa82b9037a04340438d6d09720204675805b019202fc03b8427084609e4415882f105a1dec40b87a302d20e1c070818b074a07ec69e4427810a35840418d2f1ace0d54213865713ee15a44dd4427810a101c4ac4409810634bc0de80871ada0f2425c8021001a15242bf85c910a62144416883308121154211842708e210046b449439ac219fc6b948df801a229c3d39130869b0d3440180cb017e020c7e58747069e0d2c214830111be27cc4ba894312c60b941bf8d8091bf032400e81490cd619c44be894f11be25a44ce837f0ade347409f89c4869b36ac1a68747140a021c0428d771b2634cc33f8d989a670d340438d93010634cc3a387671a5a365c4eb4daf810a020c89a434d9b5e36c41a6838f000136c66d8864d0e5a0d2c76a4a039256280c12d89689dab032c06491a3074536c6065801f214136be4fb8daf0dba3b526d7c0cb003e42843274dab8c32483a690c087010a020c6d58d7b1a6e48ec69091170ec636f49238a050cfe36c43b38daf2481445e91e91170ece491a6cdc3551b3548f60418d37010e48f2923c0831a6e02146bd8015004200346cd90c506aa25aa88bc0851af6021c6d58db10c9219fc30c8a0489f7021c040828113ae114c4d884fb203d34863a3834b0196021400f8083047219343968d2106da0002690c0cb003e08e46b580831a6e02146bd80c9003a0db40a483a31a42366c1aa9116a47748ec92286590e8e032c00f823b1ad608cc1a58942a48b19644fb524388a6490669689d6a47f0084006850512264794225523d8b2e36bc4eb523b940227ac064801d0ce2265c2b7814b137e235c690813f10fe251a1fec6c507f948e6362862e9a1316e41fc8d09102548de3a486a70b5220a28f3c0250a5607a48f38592a46b02140438004a4670ab407b80a8844b185c1128812a46317643b4522f86f6169c414522d8f4e00c2240c2eb090148ae2f08b86a4531ff444e52279d3e1c12865c5090e193fce37090ca9b0f1b84383472398ca114c7f987231b0d319635384530b423192912c25b06b9488e1378273045d488635b86db24421c127aec6bf1eba48868a88706a3ab0d3c8ea41cf839e35628eac38f14821db48ea876a86cb0d940369096a3ab4754717521f8dce1a6290ec1db0bc9486e3a68371200d4866168908504720854190521785a20e2a90ac3d90b1a11ba909c38f077508260f482090b250a361b9828ca4231764902433d8e62194483c833ca41f1b9c324514b8022452a19ec2d1067a08e2906c045015d420e7fc908324170c2c19052098d8e08ac7df52078d8e18c226ec76b09ba1da28e0d1c100513a7e26a8e9ea40b1b9c3b451a18bc61db25e9c1d523412d96373864a95b32b645e9825b16c9069e0d384a10d8e3ce28f2c571080145463b48fa70ed529ae0238a6a9c53146c71441bb8d7a09bc1b583670e5a046c0dd869c9ea718648a84de39ea648146f150d38d8a18da7b3c5bb0a851b6636c81269ea706546f1428388f20a0c2274a17942e1bc276bc2cf04f9394639f823323c9131626284189c8b3f541bf90d29be737cc12882471ecd37ce7a9824b1e85379e8e9876c831b379c0c9818d1be5379e6f381951dad37166e28e51031e) (ReplayFast.packedGroup 6 0xedc4b5891101be24b40b28a05096a0a046f283931102063c0b186cd0c8e275c69885bf139226c40b581671c52146c77e8f091de6319442481c30e32210c2a641658d7a36f206fc151016a04ec00480df06fa0edc4888085071a25ac06680870042020c25a82811bca220436686e713ae16fc15a89c9140a059c2d1851b04b63bf42c2872309f6212c4d886c510de1d644fb40df816a0edc488808502a20e344b5813b010612d414083930dce275c50281671cf502d609d815102ca28144c08a09019602fc0438085016a25ac06f81bd06e20a044eb813b0012063c4d885a102c6104c4e4851b03261da42df8fff0e6a11420c9c3710d9a23e44fb87351c45063e0048087010216d436480b1203e10dc0b140df8502275c0a880b512d6063c1be813b02ca28145048453136216d406f816b02c5037e4c083710e92282406f80cb002a02fc0408021001a021400f8083125a0bfc170825b199e3bdc0b3857d12221d8441391d703ba3c820c7c009027605440b28a0514120334010808501063d5c4b5828111021db44eb82b5139216fc28d818f0326114c4d887f71f91064e4c083711412037c06580bf010e02140c981bd925a0bfc170825b1f1d064e04380810106064c6618c59136216cc1f780b08327021c042835502ce33444888fff0b6e40544d8418f9102272414089d70a3626041b880870106063c0b58f0919ba059c7ff8911200626c20c7c9811412032c05f8085125a0bfc0c741658dce04320a8c06b0276002406680c9004200745028165056a27240a88193076e244414089d704ba0df4861803102d606f212ec3b71222168c28d89531b5e25ac018816706ea47a40b5905d0b1105ae27d845302d506f6043808312d600040b38f06832728144c089530e820054010800d01060a044eb851b03261dac32381bd06fe43144b541bd9412260406f80cb017e021c0428083037a24b417f82e106ee3ac47c58f031f423da466a832b0d0216020dec087218625ac0de85a30b4224444d883ef221906f61b883050e9223e44fb87351431064e06580c91b5e0e8a0b5c6c913610596504813b0012104c0b1c677134904ee00480cd00421084006801f003a15ac3f8410d810e02142c740e38e5a192206fc6ab0d4627dc91a8a04812f1abc72940799e5a055c75b4065885e01e2004c00910fe032406580651b5e0e8c3b68077819a03246968573070d01967b280e0805b093412a82531e81002606680cb0192005405f8085010601ac0048065076e00b44b58089016a0db43d389371f7a05aa02dc7a7124e2822016c05b049a01ac5028065005a002401dc1351dfd00b61a98055019a032c0648015017e021c0408085010624dc7c380011ee638147768f711ec23a9406f802d09720f2412f825d007501960358a0500b6093402a80cd0196032400a80bf010e020403b808501062604032893712a636bc4b58f8707460dfc7b18eef1c0e3ddc7538f7504be097406f802d037a043425c893c80cb2604004806b140a016c12a824d00aa032c05f8087010201dc042801f010601947ab896b012e0be4496825b1ebe3e3c7c68e0d1f1608ec21784b90792037c1c183810c72429a04bc06b0196032405f8081003e020c04b830100fa469486e807b1de90196004805b049a09540358a05019602d44b58065017e025c03e843c812f02040428fe280cb032c05f808505f224b412d8f5f06723e22004c1e9122201ac502805b04a6095412680cb001a021400f8375001208ec11c806505821b3404b80e3027624b4354825b051a1fcc85d88690d0a1c94453834906b23e241be828482771b1c3b285f31bc9038e47c80cb017e021404182f9125a096c7a68f891dee0c7c1454097922201ac50280cb019202fc04289e7012e260410081e311f20be4496825b1e45025e2d3837500d6281407180970d461aa450487a71259038e0418d2d0692275c0b38cc0812f1b343a6806b140a025c5048677134a221c3fb87811f5a26c204bc74d0f4e3fc449640658196007c11c806b140a016c12a806513ee1cd4338866b0d4a2694504923f13ce023446f8980811b169c1ba874d03c640d2035c085246a27dc32c866b14023d4c50440099222016c046806b012e0024040808501063bac7008f3f03260c7c72c4097810e02040418f471c163bcc0c9914680d702040418e091de23d140c9831f1cb9002602d8081010610bc0048ddd02ce4902004c3c90972097c12d825d00aa032403b801d0106037c01680e32486229404b8797105a1e34004827900d604ec2a2814b1cf9038e0b181652129023602a8087010201dc04280831ee638147768f711ec2037c016816302ca12e41e4825d04be425202dc0bf001a406402d808d01c621fc5009235016a25ac502801f019608ec04282b7050509064af825b13a1038e046805b019602fc1a680e300b602341a680cb017e1afc12082f906920c1c19187650a6e241a1a6c7c311f248d4042887f1b5e28144b5892d04b635d416d8981069235da142c5350779038e47c82fc811b023412080e2850735ec31f8d60848323e402d416b9b762822071c0cb017e0be4070cdaf197d02662748dc4811b02346d780cb019232fc1d1408d80b648d4043808100ee0214041834d0f8603844578953140a26048618f8712d60a0c1bf8d351af233cc6ce8d811a3a)) (q (ReplayFast.packedGroup 6 0x9461288253048e35c42f48d6e8cd304c433446d5871e2902349c6db0ed512de36184b68d0b390c31946818e5e446a1fdc3fb01290fde30883f68cfb43ec453467b83be0eac41385a90ec119ce2098e808a6b0c1c45383491dfe0eec1de833f009614d2334c2291111195e2e08b048c8b07543f34643861e46b2310c72f0681180e8af86988bfb035411d45f385e60eea0cecca9195606721f1c5a10d4e114c1f18e288a830fb41ff8541049d17b636386348bd7110c7b345c9801e04ac874458f80521884139858e8b6b04dc7bf88888b1f11843f04585845204dc192457d8b0a00a2051c0a30afa16167eb83e91ecd12a606090e10206290c2544581894612ac2bfc0f9014d0b5616a8f0e85ff03dc02380ab2002437a159c2c90e020bfa14cc29910ee0acc612457d8102028c8d545518a22154480a456b8c2618d22a8c5110b6a14522a6c61916c913ee322873089db190c39844bf8d261cc225cc2370c9511e623c844a89630dc472244a7843209f2247c5b30a85116e2c6845b242910862698420822f045c8ba447980ba03f406d4471879e386a22bc1d90295115604d81b288a31b046ed443781b61e4c5c384c70e110e363a4838c884f096c3ca440b9bc61eda204c5510e61100e2478764879316c48be438d8e961d345c143879b8639b21b3c3671ce611e46e4436788fa11cc6e340e581ca11dc258836701250e0e2e98b86870319bc62f43678f3a13b215cc2b910750d361bc840885830b0412682471aa90b067a182531ac90ade1b681d306cd0a3630187e485170a2c677824b19d50a2e12682551c050a260ea858b03090a1607c849d1ed909e6128825d9e26093469d425184a6091c69e40518e5a0c6c18c830b061a0f740288028827704ec766411b8236060209dc13b049633fa016c251005a0974128802d1aa509461288253048e358a12ec24b1a9d07a61bc837114ed070e3588ade821f079c08785ec83270ddc1bc8a6682cb1adc3c586db24421da438285bf0bf20eba06fc6bf0c221b7406f864882c716fc03740b584b63e22045c5a515e1016e395891c8013070c1a9819300b602d4004808b1a5a058c4e986730cb6262c4e783f321f1022e02d88f903860d4c91a80b50116059400441938326070e05a80091b5e3e120c9c08b03260d4c02d9235016a002447c81658cea05920d2c37304b60b847224193816a064c0d281351219069633a800882c7016c47c80b5063e058a0c9c35300b648d405a800911f201ac33a892b140609e44d7406b8d8a070a02dc05b016a01ac00441658102020c0d5890d1406392205acee71a5a022c12e819303d205946d78285016a0a240d288fd11d6241447a890904b60dcc22989e8816b00243d380b4834b36bc14481a500b627344b1824113d90a26004866f12490a160c981e902ca36bc00481a51f8a022c004866f010e020c4e6896311a627b40b381df08a63b6a120c25b04f105960428f5302c907a635f92350326022c12e80090e66021c0428daf11f209040f488b311d623d448488e504b6114c1b98f27050624040f384a711de1b3425a80e085071afc6a441e99b5e022c043808303d2113c49488b7122a114c0b38edb03c2352449141e99b5e022c043808105060a1404881e9117e259c2298df703c235244b041e981160204041816704b6376446d81e11a9207a2142c95b04b626b2141cdaf010a020c13c895b118e059c76781e11a9226a213cc0870102021404180911c26377c229816712cd09066d78081010a233447e89a7124202441208ded03c20a220c9c0870102064c36085b90951064e00484fd0326262c33682831399064e27e86c104f2070c0c942798012244c27e827909ae36bc045825d0e66021c04280830cc219b4141890513d6258c4698f53038e059c0f089ed1db619f476742838d82070a13cc0090cf2263a12ec01501020084006801f0b3a34b412e8f2111fa16842cf88f51226240212fc5a10b3e2614489898e84bb169c2d18d311226272a0f4c009010a278491a8f5313b619544ef41c38b720fe48e241bd8b3e33b20d2c0090cde26aa0c9c0090cde264a0b2c9c1001102d633789748117022c06480bf040607ec2db8ee281170384453801f016a003411780e11dfe022c05a83491b5e22ec0b1408b819202fc0d2808a82c748d405f800d2032032c17e8009010a19d45018d7704aa3e2205ac0090f4e23e4497406b8cea27ca02dc66f0013058c004924080770d241c983408013058c0048911016a36bc035805b007600c202dc16300b501ae2dd90bc8013058c035816311c602d44f381e1019202fc0c581fd032600240408085003e020c22989b102ca3b3c33f8edd1b5e25ac12d892d0d920aac156903d1a56469c7ad4193810e020c0b28eda80d701ac502418f88a61a9c36a858282d71b0476c406b82c601aa0b2c16703d1058e43f80cb1b5e032483f83a30aea03340108009056a15543b64151819603241d188028277093412a8e5a816b00240668021016a15b42bb82b4816b002409d80b502a224b40b28daf122626c40b180851ea628144b5825b0502275c2298dff01be0e142df86bf139238a459f89f682cb02d436e813a82c716849204151816a04ec00486c301bf033401086dd070a1c1428282b4816b04ec31c80090806021c04280831412054405a83a5071a) (q (ReplayFast.packedGroup 6 0x214347411b83a60d8408d49a98186035c28a49a78cb219bc560499d97ca16a454a41ab835606cc2d89192932f10bc7db497d820a1452421cde507260d2442148b784de3a5a3f5c9c30b4e1faa447c72d0c9521ee5908b170d52324a2b0c51b02ce1582402c5cd0ed91f6641786508f9f22dc1d5478d83c61c760b380ea8e37059c4b146f78e6a1aac3f945c39cfe39421adc9630ffe394215cc187030a360c08e802501ae106c2b141eb9c3a201c423835b0e4e21ea075c37f100a258a03fc3cb0c82106a02ac1e10e9a1ccc0b381eb0f1a1f4c3e787d9111e1ef482d90bb10c21d1402a815f20ee17c438d871d0dee10d407585c50b8616241ad835d00fe11d415c49798dce049a4bac0fb225d25c600691fc92d3198c54b4621839a1f32216c72d0e56051c08f42d18c420b4421649678b4e39a24b2c5a50b522aca4b1c37f23d1258608d90550301257e27f870c92b7176420689558eda074c3e6494fa3da150a4a3cc8912e22b122c9ce3f0b2502ce6f08557016634e24a1c5250bb248c420681a30166158c6f086e71c4d24f636d9230926f1cbc25346418bc21902497c72d0e5e08644de8ed70c9520d641a859887c713941f1467b8c3219ea3aac1030ea9239605c88e4925711748f3491d9b5e4752312c02312390a3e312828e922f245c40145f58d92419a142c5f505090ace08282b2925316e4615492785e643ca492cf4913b9248e35b8e548f6b1b0c8c741a38b5a1ed2022c1a300891eae35c87aa8db31adc36c49218042399a0cdc6b503351df63a5877c86270c4c8bb44498e661122241c5a7090524760079142922f17bc58949158c2a41c23e3c5df0f8d19161e583d50a8516462c886449227012c836449380920f342498400921b0b4411f49099bfe20b44014905920a07840f38a86920b284451549018caa306a47ec72706b523d62dc901491df1b0c21e48eb86fe1fe2472d0030111237e17b88db8d7e432a46bc6dd0969145e28b8fe491a717745c347f9860a3c2a3abc5a302ce3cd23aac4c905a902ee05d83be8e270de45a847118a3e3dfc3d8469f8b9a1da203cc0791b191a0e2ef87688d03036c2ee87dc8bb7176c1e4429386f602442d487f9052519ee37381270d3e1af43d046618c32187413e463f8d6a48ba2b5d2270e191376080820289b743fc3b641579e363a940ab8d64848b091483f8ad6848b3c443508a15026a299c122819303be15cc57285a709b61b0435b8adf15d61d2403791150cf5136e57683a5026a15cc0ff856914ce28540ef8dfb05f60b9426d834b1e51136e50a82e5158e2b8457a813f1d3a094c68c448582ce0dd40ef837f03d6136c8f444198a6e1d92122c91712321cd4573824506c6184c24687310e6a2b9c12286b9122e246418691bf20090d8e35c872f0a42148c802856b0a720c92122c91712321cd4573873315de198456f87550e261c4457584dd08322b8c229856102c212145338167159e0c248208fa506da0d8c8178325004e084c1a785371bf611b4664824511760bea242c41915c61c443898755122e246439a8ae70cc22b7c57584dd0ac205842dd8135090a1a0487445c9827e32b220cc5ad0e6a2b9c20c88bb15d91066575873515ce1ccc57785ad0a3e1bcc2e4841915d218443778747075a0d2c2b4838b21f20fb4832456188a61a0a20ccaeb0de6172431c84190ac21ed220ccaeb0de6172431c891712321cd4573866115be1d9c26a85d90b9a285c20c8ae50a1a0b4c83e8cdf0c7e33322e4c4dd122e246439a8ae70cc22b7c3ab87130e221da42df818f15c61734572850d20fa338226ec73515ce1ccc5778919122e1b347ae84dd15fa2bb2242c4850b922b8a242caeb122e246439a8ae70e662bbc33087550e22234c2cc8859089a12122e4caeb122e246439a8ae70cc22b7c3aa87130e22114c2e48683996a1a0a2e4c91712321cd4573866106c62b3c0b38a670b9204d48d48543200a4572469c51f046a16642df910b235204d42b98a67142a41dc57246618d8a19841fc8137025e1f1431748cd872614d2463c8430ed922fe1838bb6916f41a419747ed8d7215aa02bc5d90a4a1fb202ac05700aa0572457d053077d22962ab8114910f1bfc3b248778aae46f243ac72d06260c446e08f9890d3182c39e87288413147c23082090a85214e8e991a10f2521462e9884b8dda1da21f8c3f121a5210e1de83bb1d3e1daa41ec83d14ca0dc4531483d86ee0dcc53a483b86f60dd456a483780c63a3a41ac181030e07542c948339b4a11dc6d1483192823b12417c207056920b6168916c905704c4095813c902f03d405647f38e9a35fa3f3c4ad0b5e11bc25247cda24a1db23e1cb7103ce2d8a261c4c308cd1ede02580470361080605f80c904011e9635e87648f470c1c7198c3e8f3b1b0c67447978f8a1e5611585ec8f1b0dd43f581ea8f0f044c0c1404581ea0114054477b840e1072336c22b0a831d8c2a08a23064919862dc83f91a12150c113822d1fad0eb68a2874687130dfc7ea878707590a6614c83890ef619b43308c8c8ef70e243bd8c948b9f173c1e4477b8c4a0e247fd42cf804e09d413d82cf01dd1d66230878e88a31b0c22847258046003c11747238082420238cc74d06ea33b236bc7c50c6517a63608fec84bb1a943ca425184a2097436b85e91ab91b5e7a5824d1abd) (ReplayFast.packedGroup 6 0x643bccd3f045d1d5e06980d10182002c22187031132276417e80b10a2518e60608571019e07f400580a700c20174774828b02760654487867512151806069801b0d7a1b2423445ef86ea1d5a02ac37500a915de5c780888adf0a841174345868a00521d7c3092041055e2d58b8e80fb16b444f4015875e017406080d1002a0be40308157005a0c7c09d807d00be3ba40ac8153049638b21d7c3af002a018402e80c101a20be40168019001608bc3bc80cf00c642e430090c708950ebe1d7805d0182034400a82f900c200640ab802d063e002c117807d005e17bc067805f134242cc16d81591dd219d485c8aa113350ebe00c800b002a018402e80c101a20be4016822f0ef201f40ab802f0bde017c2b6834b1d0615dc4998995216645044c34015875e034431c80cf00f622f4461822b11820b5c01785ef002a264448189f50ace0de46cf8739137100562b786c3002a1964337891713fd0ebe2b788b9119e1b0c01783af0ad233a42ba89870b822622461c06100ba09e2460c8ef0add22f62f7807d03ce233c45cc56f116b1b0c6a446398ade1b0c03e802f0bde018402e877922121c348058ee903be3cac478456f8ade18e44f788b50cde281a45ac0d101820c043bc802f0aee266a441cee9032a0a2a3bcc07d0bde033c060806100ba233c10181e71dd118e6030805d01a2030418087788adf15bc2f782e500c2017406880c1060200b403e8157019e017c18f81591dd2080c79581fa8adf00bc363856f132227bc2ba867513e915be0ab806100ba03440608301005a0c7c01785ef0ade0b944cd866f0aea281a2b7c05d01a20304180806100fa00bc067805f02b23ba4101866b0cde266c2bb8a0680fb0344060806100ba002c00c863911a215bc03e802d045e1b0c7cf456f9106230c2b788c9116a233c1d785c119d2232a45ac8c30aee220e31c88d10cde238231cc1571186220c2b7835111c2018402f8307068e0df431c822b0d8e3efc33188d48c73055c46188830ade0d4475d88bd11c21ccc31c88cf131a232c2cf874b0bde034406088b505f20b6c90d80970d421aa446e8e8d11b1220e46188830aea2382441c8c90bde055c030805f00ba1d0c1a88fe5060e3aec44b88bd068e209c1b8837d0e2a0ea445a82d70ef308ac01646398ae2230a2a4c8f70b8223ea2a3c72f0a85138e337899088ef1d2c44142058c1615820d3c0a50d920aba0abc1a70ae2069c2b380cf0182080c0ab874711c217bc4648fe5111a3a1440388b9040a16ec09a81ad232a058445e837112c508163a3815711c2233c4648fe5112a217439c85ef1162078c8e58063040a3cc402f8e930a9217bc030805d040a23dc78d8d4306f209246cf432b861230d203cc37f00f1055e0d380cf0182055c2b8820282af069c3a385ef00be39342b38571026a233c0f38e9302ae271c09f8e8512a1055e02f88cf03ce3a4c02e8e9b00c2055c1958e8513e61d1444a885d1272239c2a49076865704fc19688f706f207d20d3c7470bde018402f805d005e36b40d383df06560ac44fd88c306f2077c0ab8e931d0a24cc19681f48657069c1ef80cf018207ec158c13504623d9a0d3ce850c72033c06082030bf642e40fd88c303ba00bc195899112661d1c6d685ef01a6018402f801b0aca261c09f8eb91f2e3afc29f83f9034e255c2a389831ba2138c23b8467056118e602f805d0c7214fc6c78de9118518e602f805d0ef10cae01789330e8e36b42f7805f00ba0cac29f863903ba1de668288c28c7300bc8ca915912ad151e06880cf232a0e8a195c02f019e030402f805d1b1e0cac4c385651186080c6f4432b8e8e36b401789330e7601847b7805f1d720cb47d5874511160cac0318faf19b61ccc2a485471f661de432a87670c1219444ca45ef8c7217bc06880c100c2017418090e48c7327f431c912112fe1d1c2f7c5ef1182233a2f7c97312f617bc4fb9126918325cc4bd85ef12ee25b44b785e71bea28044bf88c1069624c409f82331c5928064b9897b0bde44824fec5ef12ed25b64b9897b12da15bc2f7912692e725cc32f897692e73a0c335897293f30fbc04a49f78aee25b24f9c7390e7624e22c6c5c10b1927b61b9837514d927ae8e988c693d327a46478671183d27a633286591831038e396872f0c9a44f407149e7809e00e24f0c37306ea299a49bc2cd126d139e25b82bc89c313845b584e516f1138627084e716f9277e43b81d70ed9277636283f90b72343a4edc7050e0e3b0c06280d90a1e3be24e9c3a12341214e42991d30ed5274680b8c931bf2327215ec9d10cde0af433c8c1693a327448ff8c2493a319ac15e49cf8f56488a2c6c51b0ead0b4e2c684cd23150746020820b03a240640628f1f063a02fc02e8921025e00a20e8c20b05a601040e849cd85b60b9459149cb9fae150a169c041203202fc169820b0632428c02e8fd7139313b43b549c5a25a4702169c20b0082017419183070472032c16980e3081e45ba4e0c7310a5714b42958028937f2d845ee837f173d0f661ec8e32928319bc6204831928220c46ea847d1d9126f681e912907811b3e5e7866f17b907460e8823a8cbb1ab427286fb0d9a1da42df865c831f168430786cf031d26ee5d78a9b03c6303a4d7c5f90a1926b63b28835208a06ca4b2c9651546169c61c49ab82fe1a3e296811e86c3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcbc30c83318a3e1cc2197c0cf07322cec0c6837d0e421c5c60e8233065e20044108715068a2bb202ec127031a033c085839906fa1c8438b87530662287451782e507522084411882510021e0442e832f0cba08cc02e920514710cc609380cf02160c241cc837d0ea60b941d4882110020e6c1988b330b9a481432f8b3686630df409387210e2e0cbc1988f0b046604e41d38bf117ea173490243a78a4a176491885630e621ba41eb439b8ea60df417283a9104a21744118781104220040678399024e1c8438b865d03ce2cb43e78f0b04662f7c9088be6868b049c35e8ce8865b1b9c71c418d8e92308406783991672018c5d6837d031a049a060c6690181063606783090e921c8438b875314760b941d4882110020cbc785823317ee19ac60d8525120e3052093c74b0e92300c1968c050d6e06340938bfd00c62e943a887170e9e1d4c746870502ca0b5c26b8c070892216c41385bf20960ea2196c74b00c62e940c6834515c60b840938bfd0ea21d4c3b4876b0b7e0df419683a90dea22a441243458e961d2460180cf1c7222dc600865317fd0cb60c686f30e96018c5d2827f05c20bec66c418d8e961d2460186db031a3012093c74b0e92300c067812704930e6c0eec6eb0ed5049e3a581270ae6301a0c6c6e70cbe3002093c00b0e961d24601898b019e049c60286db0d6e1a4c3b4839d074e1c12093c74b0e92300c333865b17fe300435c92050dce36ac09385d10179034630f8f3c80c7033c3a4874b071e034403185cd180606340ee8c0680c71d2c031818d180e1d2460180cf071e07763b586930dce301432d8c00831b002c48e80ce80c7002c067838f00c6200c3a4876b0dce308433a891d1845018e06780630016247208bc65f0cd6304a031c00b01a2177c2ee80cf071e430c3a481171846018c829819080c7018c14c4117801603442ef85dd0bb216fc067838f2186045c82983bf03ba06340c8c6b71d1906363a88749181a145c5fb41178e920a640318c1b0cb63082031c0cf0d72018c3b240d19ab2033e3a680cf16c6034483f8b7a822337fc5ba410b8d76419a069c13f195d0346005874d0e922ddc0678b630e962dbc06886b712b21a4c469839720a63a32068c74d16f203443a6874b0b5a2dba068c74916ee1d9435c80d2819f1d343a48b770e962dbc0678b7b01a216c43b28b8f0d722de4069c66716e503463a68a7701a2077c51040d18ea61d443a680cf16f61d3c3a58b6f01a22dc422488270b9a1d245bb87171b3e0eac1be913f05ca2de2068c74d0bce033c3a48b770e962dbc2bc85ad00ae250a067c74d074a1d2c5b78a2101a21f0c06781ff198e0d2c592895b16da04fc65788771b6e08d2067c74b0e9a2dbc28f85ad144203445b883a50e922ddc09a8f67160215a46748b8f164a033c5b686bb23d61384286813f21fe32f2068c74d0e922ddc3a58b6f0b5603443d28ace81a31d343a58b6f0b9a1a7c2b68b6d0e922ddc36d8b790eda0df4390875305c20ea441088011e1621fc59240cf87921f32060c00b0eea1f6c136852a80c346bc0d9405f86f2168c79a405d8b9a28d202ac5cd174d00be005813122e1006e088814a8033045c0a54015906633d2005c01500160d3c3a3800a802f08ac3638d108017005c6d6802f002e0d14499873300aa233c7ef888d001642cc00c876519d245ac2dd8989130627ec3a5863e801700bc00b805500ba017c00d80150182002c21e916b015208ac3da405f802e00bc271405d802e005478086c709cd01562d98765003300bc00b8019003719d44cd4019805e1afc27140178ae2233c00c859d00aa017439c8fe5111a2254423885d002e16e42dd85ad118a22c4465874b0b820f0c7e988a110b6064423a91b4802f017402a8571119e0d147f2889510ba1efc00c80610b3a233c06980cf0182017c00d8017001616e42dd85ad0152119c0fe818311f624ec0f09077027e056c6e68e951cf217c429d810b031901867f2889510ba222c42085c10a3641dc82485bb11cd017602a8545068a00642b888cf002a034c067806100be01744708951027e16b44ea85e50b82349c7608ead049214f475a83b913c9015602a8567138d015602a85671191015600c859d0ae2233c00a80d3019e030402f805d002e002c06885b90b76159c05481fd030626cc2f288f71ab207844ae805502ce339c0aa8e7881a316b400c40638b1610a200cc06300c2017487282c1001600640688265045d034645d806307e63a2406880c100c2017417e90e484a3151c19240e5826a1e443978f6680c7159c00a857101a6033c031806100ba005c0058251005a0c7c07284430a861cac28f864d0bca35643b487650eda253437e8899076a06ac31c40e580ba15c41288061005a108c031800b0032112c1f983ef0a6208bc44f92010c9e09fc02e8061005a0c7c09d80150692233c06780c100be1d948aa829b0c020a2c01983af0a9207f41da818b0ade03941258d891a323604196893481cb018402e8d6f1ada358c37c80e48adf018402f8255049a20440aa8ea28a930174030828b027600b446780150182005c77483bf036626b40ca87670a92362a128c01500c60174005801907720ecc3b28757089614fc1f983ef0a620c0c0d9856f119e034c067806300c2017400b8251064a22242f28fbd0ed6249441a489f8016) (ReplayFast.packedGroup 6 0x641a347d98e561cbc3ec41ef8b761d9401a897f03de46cc0d64125923a07bc06d80f90249260e0e990d892ff16ec2a185fb024a06b4250804915620622003cee7026a16ec2e985cd0baa001c1cf81ef0966456c0d687252325001e2dd8765026a0e8c062897f000e25163978944800f16ec2a185fb000e04924bfc1350b760d448ad832322aa38840d8497b9dce04d42dd90030452088c8a6800a92ef035c37849738baa25448e7879292df17743b7495185ee25424b6c1830f0e1c944444853a456214a4aec7930ed5255e6048bf307862ffa4a8c8c90f2638d24a6c38f214a356218bc5d500da060c18b9096927703dc12482fc927317346ac4935923644544b340ad81ee02b2499c66f175110de75986db0f1609bc3498769073a17940639199086d1e0e6048bf3152a2ffc1bc81e30f062282005c00b13950d8600583609263002c4f5492580162702295c00b0a55248600589c49227002c489436380160d8a3aac00b0ea9231e00588c68ad7002c2b5466d801619b236bc00b0dad21d600588748f2f002c3cb491d801638f209ec00b0279243e0058c529057002c4154541801615023d1c00b0f4522be00588ae90a7002c42940a38016028a238c00b08e1242e0058a4285ab002c16a457d801615f221bc00b086d12060058480920b002c8bd47c580161f12028c00b00a1240e0058de691fb002c8ee48fb80163d7247bc00b1fe50bae00582ea91e3002c8e9479380161e4a473c00b22e523860059178917f002c45f479980161e6246ec00b22dd2366005915c89e3002c278424f8016093a46ac00b22c112ce00584b28eff002c3bf48d1801631b20a2c00b02890ff600583fc919f002c6e048cb801624823cdc00b0f35099e005826683df002c0f74259801609620dbc00b036d23260059052918b002c80240db8016036a461c00b1fcd00a600580289173002c7eb459180163f8226cc6db117109be36d84d904de1cb43c7836d0b221da2460c6c3122d22f632c8a38917309bc0688768916f0e6444048b1801617343e38798915316dc0298b8f051d227e1848399194922663358bae8f031e045d74893861220461ce8bd30ed91a361cc903b0d1a1daa3acc3512329145e2e085168d071ac43558bea8d031a943558c208327064c53e837b15ad165e32c8c0a8a5b074c0c0852d12c111862e68595204e165a10dc00b0d821b6c3c587591022086c341826b0f36418c340421b8d821b6c230875904362196166869290bf1b6c8d8484786e633b2421c5b1171d20ce00585b10b9a0a0431e87650e06142c27c91d321a1208e1b8837514f9204600580d9018e035c34041c38d66070a3eec6db0ed11f6e35886a517d11e96005876d07421e623c6c5a703c61dda3c0c66b17511dd6170808c8eaf1d1c15e47538676075a3a8c0030b2d1d3e00580d723e238f2390cbaf06e201747ef837f111a225c0fa880716ba209c4dd8fd515da0ea412b82d71b951c7e00588511bcd1c5e3609066822317340884151801605448ed470f98162cdc3c68a968dfb19645ba46f585ee1c3236cc72d06161a4c3f789228cbb195448b8a968ca7168c44e90bb02ce37fc40185bf06fa23f402f442780ba37fc3b48ae918361b34213427d84fa3b5c166876a8c7f37fc48044758b7e37fc23a46398d661a94575443f89fe1b0421f46018c32471a2ebc05d123616fc088c6550221163e83f82bc8b171aec90f456f813a062408991b88adb0c1402e860d04b61f241ae86cd10120e1442f874117451526598837f12cd151e36480a50559151659d866716790b9e1738bae831b0b3410d818d23f103463c780d112450cf640186dd0c320cf436c44e38caa2f9a270c3050e76217a25fc655180112be3318c12867b40340c6833c88eb19545d5442380161adc36d870503221e2c3b48fa70d250f260059150874f19ac5bc43458016210a173c6671761094e5b98b790cce2dea0c6d18b05a61f72093c37306e22b5a069c6e70ed5033e35686b1182d018e3b5868d06d501760938253024e017406782e7031a1d2460a87491476049c28f85ad00ba150c1ef8063019e1c5c3a7871f0612222410f862710ca224c3a28c230ae615a489187c70e1e0d145fb8b39029e07fc06942e7824e16b42eb80cf024e147c69685ad00ba150c173800b08022be40bf858e865f195457442538b6a033a0c6c00b0a3e16b42a18d2d13ba46a41ff908d217e00a4398817f2161017609380cf0b6a049c02e8573026a15a406787c71a5a147c1848731025e018c0ff80cf0e92052c1cd8a3b17ee0d14657813f16720e641a591ba80bb0484093851f00c6033c197818d1ef216540b0805d0ea21d243a7875304a5017609385ad0eca17345c7868b00ba1dba0c6c18d0af10cbe0c68127065e068a1cdc00b095d0d164828c0c865f17342bc42e786120f3a129cbad18462a6451d81df1ff9063609380cf0b6a05f6005840d02fa16b42ec8e41034634b428f830918a60b9c6f080291f52086481d405d819e0e741cc812700c60c240c6805d04a622248428723065e14941d3923100ce12fc1b6432fa1b6053c64f824d1965094e031805d065e049c0678309031a0e6487e831f1bf60e9c86d8c9f04a632c2197c05d00c6033c1cc8b29031a0c241ce812706463ea451383a7197204fc5d1405d831a033c184812700ba)) (q (ReplayFast.packedGroup 6 0x24e428f85950b9a068c2458f0d00b202520d0c8f3068a29ba0b9c16102ce0684603410b942e1daa077c51d121d033e2d185a917c1018e3c080ef019e0af4173857300c61cd402e817306f2042c4dd8935181d042e1bc805d03d2263c51a81bb0b3a09242d1901517fa147c18485b502161cc40a1817f027a165a0ddc1df0d560de439a805d105241ec40f837d011e1dac3b68ae50d9a06ec606913704b905ce03180cf0cd62a6a08bc5a11519033e0778063182e2a540b9811705d6033c47a91f685d715cc6048a3703be15a45f9837900ba24d466288930696053c2e48b3482e703bc1758c091832018c54a8c1700ba0a641a68173065a47da1a6c5a703c61ccc1bc8449069a209c37c83b085d730640318a9506f2305c02e85b30aca2fcc51b873903be367c1708ae7202a033c4ce8cec81df03bc3ab42e78d4245ac34141e983c6169c0f442c9946a2fc459981df178107a635587350d0e445483d40ef81de0d2c15e41a18a3e1652077c06301de15a42b9898d113206e41648735037201740d081e906d60dfc12989670cd6303a164c6ab16f22fe46078a3d13222cea129ca931416264454741e985d601745378a1d1666077c3bb41a1837201745108b7105921f0c3bb40ef80c606e40778253034230645d48a95181236e459a41a183721cd4390854505ce06841bf81e886d729bc2d38b32859329dc2d38b7081df0b242dc80630372159480a829904a62144077897f13a21514173830506fe0dac3338a3f153a2bbc0ef825b05c20e22077c6e701dd0dae6128bf91be228f21b0ca6f0b462cc2164c063019e0af42b48573131a092439a81b9074e226416482eb86fe0baa124c2490b52169c5f142eb80ba20a440f83ab200e0b944dd42c993122cea151c7ad10690a760ed909b0745092654985a5151906860dc805d1762304454e81a112cd07d62a182510a4614841148223005102ce2ec80b283d307d433389ba837307a44118b62835f181c8f887cc81df03bc15a8daa83432dec5d8837f167905ce34086a3182904ce0718322822f15cc0ff40e78dce1dc2067c0cf0d062f92051c4a7055502860d980490605018e08b80a1071e16ec3b280a30daa1dac3b685690ae623940738ee102660b2436582fd00c6030c0bd8b0682673b841c790c3026606bc0b982ea81cf07cc0f6901d06c205ec1b540a3822e02841c790c301ce23940fb80a281cf045c05085bb0eca068436580e710ae0e3c86181f703e607b42bc8d590492178406d40e781ce24ec77040e783ee07cc02285791e72039a0d0c9c1014104ce1c782a3053a3b840d0836a814304d405040f381e61d3a050c117014206e41a78231026506e609a81b8802b005467d847308fa33e20dcc0a1022e16ec0dc851f0a4627540d680f323261db24eac117014206e428f85310ae615a40f68b07076a0ac20dcc5bb0eca3d9c0dc81b300920c0c5cd41b99ece47b42b985bb006a15a40f981b9036227548d785dd069e24c24eac76912063bec37486ed0e9e414483041b983da07cc3b28493208a06842cc8b07076a0c9a050c117014204d40dc474f8e9e1db24e5c39302de23c2245c5cd239a122c0d149c58de21dba425d19303121a2e2ea876c837316ec3b286bb006a06e43458f670af2128424881b103661ea40f981ed235e388439890511096036c4788b5690971784425468b8b761d940dc851f0a460184250901a80c301840d841b98b7607dc8dc81ad0942127c2a180f30c7902862dd87650372028436581350af216ec3b2851d1ece47ac889897b0f521a2c918497ba32646840c4474f8346464a152c5bb054902862dd87650d7a06e4050868d826a16ec2bc82a58f5248c426787ac814304d42dd80a1036206cc0e491af1c4225ec6e740a19dce045c09a8eff0b761d9401e80a1054a0a8c19280e50e5e20dc071857d9c6200b20dcc117037215f22e9c1f723723d9c8558f390c7a473406280c3018e07ba2bec5bb0eca1b2c09a83b723a21a342e985cd0af91a363b4874f024b1ba4092457d8baa07ba0dcc117076e07dc2dd8765026a46e40d68455054a0a8c6e780e5077e124c47891930ba6068a08bc7810afa06e4472843d0d42017408b8c17181e2fac39a85a5138a2ed457641178afa10f40dc88e5138a1b2c124868d026a222425d854d022d271e5708a1515c62b948128ac6938b27042be4989931228724e0c309026a25ec44441b98ae60af2051c309026a101c3c881b9041a028a4dcc05d18322b9c5f98bff17ca0ddc39c85a119d926ce4d98ae4931301745998989165926ce5638ae113222852455c39f16ad15f615e85bb026a2c042b487650d4215cc4c68735132a16fc8a980f3026615f41d38371113115f602e857d175e2e844558ba68afb058402e89a10afa26b42d288ab00de079c51e41339dce04d4801813312521ec412749ad965a28bc0f380ea8afb04d40b08ee700ba2de45b68a21164a22ac8128b6b16de04cc49481790afa40ac12749a196e228d45998bf113370dfc4b187ff0ff126563b689830f9926365b98ba91812263459a8bf3146e26461bf81e71cfe1fe24bfcb7312fe30524c6cb7306e22ea24c4c1e70115261e3738ff692ff305c5d48b35034a2b9a258c25b09611c863ad86ab0d062de461287211675072e08a81ca824f049c5b18377159d251609a89448033) (ReplayFast.packedGroup 6 0xdaa1d3c05d151a2a64229860d04b621b21b0c1a1165e2cb459c834d82ce146c21343178e6601745338ae115be2bac56381670a363fac30684e110910446173800700a629dc03185b31a7e15945b688cd0bd22e3c5108b2516d62ddc2d48111027e1ce428d84530caa2dd46ff85bf0a96160a173c06305ce001a029cb73062e014c604875b0d421d740038063037633a48b58a3703de2ffc5f28fdf152a059c446889503c21f4442e85f108fe066218bcb73000e018c0dd873b062e30240f78a950b4e1c6218bcb7303760c1403185b30aca17a45c78d3f17e62f9460a8ae704b60dcc1738a95133a0bac5ff851f0b9a16546ff81a302c2304c226860f03361a22175c4530a36059c6d4858885cf16cc69f85e9106607dc09a85d3035a148c4254163900627a2003c163000e28fa0dcc8ef037109be350806322d633a413781c309b21f6a137c0630d4233a48b58be50d6a1a9c57384d9182906e62dd857682c719bc0038a36824f37fc2df85ee80df059c1e14055824e23bc0dc400780c6001c02a806f02c630645d88c110b4e077c39a805d061209bc28e87310c120b9c57786b310e20df428042e78b4e0de439a805d0d8633a48b58c0717da13643ed82e7184509be60885a703be1cd402e834d17f63044361826f19d245ac6118c0717da097e229865682c70154003818b00c6097c499806f00aa001c03181df06f20bac18b81630d861a943588ce922d613645f442eb800e0de40ef806f0e660154031805d18120bac16b836115ce064460a86a920f6445448d436186f20c24399806300ba1b0c674916b17fe2f9428b8bf30a3a1cc40c88609182a1a9c173c4530ec220fc12b8e6480df001c02a806f1822169c5d88c190e6a0174173834d95de1acc77242e7800e01bc60c873516f62ec40c581b900c6017469f85ad0b72301c5f686b10ca627a2037c00703160154031806f04bf21cc124406f8e66001c0c581b900aa018c02e825f05ce0d3456b8ba70d66078423a806e869b077c18bc1630c72070c2dc8b8e82c71ccc02e907b06fa1954401876d02c6302a173c25f0e66001c0c581b900aa018c02e8d3f0b720b9c5d38ba103c21ac423a891a85cf018c69f85b90b5a097c3998007031606e402a805d03be0b9c18b87db114641ec42e837d0caa200c3b68c0b0b7e41da18bd22b0db61e2c349876903b61e6c0c842e783be0b9c3588be317be145c5f0425f800e062c0dc805503fe2ea460481df074e2cd412f8ae705b60bae0318d9f021e1cdc2df8dff1825097e1838b731326062c0318d3f0b0a16b48408bff02ce255c91589d3030a1e6c69582551da10156003806300aa16a421d800700aa018c2d4818b0bd2267406785cd1bfe138a0abc84f0345015612f85650b66001c0c580631a7e064c0ab85e91a922e3c02a8bb123de077c17585cd1bfe196460f42eb98462fb45fd818b180e146c229831702c2411c175813f16790c5e422858885d70c242148fa503ae009c2368dd5102e3a5202ac5650b6634fc0c581930bd2070c1a68b8f0bce0b9c5d0809105d6147c02a85950b6a38ec08a80af21b60d446e842eb85d60e6471d9047062e1daa175cbad174a2e8422990db0caa2eac6ff91bd06a244cc75e42e78e6a01740ef882920f622341be8fe50caa200c5fa415784be0bac003818b00c60b9c0ab851f0b2a17346ff836085cf001c5bd81730aca2fec5778063180e146c1738c23084e10ee2f48bec85cf0b9c03143618a5a1db2175c565000e062c0c9825f05d60d840314427996a329a1b5cd130e510d8639a805d105222347f2865517462db45fa86530dba1a7c5f7434d869a2b82175c36100c5097e2b2800700ba2ea460c8bf306f21ce467680538b6613aa003c06300a6097c00382eb153a2a5412486c10cb90bae003828f83de018a12fcd2d04be262a003c05305d6018c2ce8d3f0aca1d7c09a8ee7171e17a4213828f000e251421d85432226058421f8aef16f60dac5fd443f8ebe3f7c4468807087e0c144b1835d15ae096c5d6443f96d61684088c11116dd001e7738135000d10ee2f48ee7128a2cb42d08b310b9e17343cc44278aca1d6c0318ba918322fcc7f289b9111622c42e687fd16e61e944758b34874f2ea460c8c0916e6079c6d9432d8b7e109a029c05300c607bc175ca9d0cde2a520f7c5bb026a2e3c69f876501121b0434685790a3a150c8f6897b2225014e0f783290aca16cc031805d1a7e014c54e8a950326299c8f9832c80a7018c2d98d3f065204d45c7894500a617a47b386392226058445485650652049c21d82eb074e014a21dc05d23ea2fea1d3c34d06d7266c39a83050bce2eb4306856d04b61f2428d835d0d9a2e94404805510021dbc1be87f886c3070c21f8638869b01741ab8aee85cf1b6c35b8157087e1a4c3b4818d831a0342029c06300a615948f082e683df018c2d98d3f0aca01740f78a9d152a2a3c0c98a670e720cb63598cec83df018c2d98d3f0aca04d47738b8f0bd23aa417388a9024e0cb4003c7a507061754003876b0b9a1b940f7432d80ba47d459e42eb80ba2dec1ab8b6c85cf01745d48c1917e62b9c39c837719d9097682487271e1507a60b3843a80c7163c03141bb93260d1459a4059834201642d3836b131e0d1202cc1a10b4601646f283450b9a262a02cc1a10b5216743b28361165a))) (q (q (ReplayFast.packedGroup 6 0x14cc44440598d6e10da02ac0070ad2014c449800700c6014c75986c300ee08fc69f85b909b242b413785b311de053c583837d00aa1cd402c80f5174a2eac5948bad21b62e8411984531d5503d60ff805d06f2259c046cc0b17e22ccc51a8233027e24fa02cc111152101563c18ba880a7001c43f815100a6018c02c851f11a6049c4ad8711029e05f4718805517562ca486d8ad70466088474c405580c60164469895b02fa014c0a88163024e1c440ab873500aa043c36090010436023407a417d8dba24248f1410f80c6058c02c812702fa014c0a881c312b61c440ab87cd0b7e053c46985ad0a3e1cd402a805d021e07fc07a89610b3242c43d6873106361e34164417d8f9a1b6c35b8693074603141638f6d0e11043e0ab85ad026a38440b089a1135a26cc2d282db021e22f20abc14f16c62dc45928acf14422db411082db03ce04fc74584dd1d3901660b1815100a6018c02a817d033201640c1818d02ae2e920ccc569000d063602a817d0e6a01640c180f5031a023631c8597011a0b6c4d9418d8db61a4c14e8768830716ec09a8995053a42a48a9417d8e6a01745b18b71159e2dbc35982db0b3e401c1be865910062dd20b9c6db0d6e063434941638ae6001a0a8c05300c601540038ba916e62b9c0a8887f1669054616d837f07523914410825704b6200460a8e511ea6304a02ccdff053a200a029c063000e014c3ce8058824f177c3b681d3046901de6ff8077122d03d653e825314dd016645a88ef0d8634fc2ce85b900b203d429e912281eb1cd402a805d02a203d409387db02ae2e942a48bfc82af19643878baa824f1b6c349876903b60e8c16680d081eb1cd402e8a7d152e29bc5468e510d6248a202cc959122e1bf2029c059182a2ea403188ef152a014c60481e30d86264c48b8b7310e634fc6748be517fe42b40b3845303fe195c76d8bf305120ae202cc0630d861b6c3b485bf0d260df45d488ef152a01540298c0903c62dcc6748bff02ce07aa029c8b500c5001e02c800700c60e3c029816280b3018c43980588147170428d8e1680b3014c0518aef01ea2a745f6809100b230442d38b7b06e630640038063119a28fc1968b3d03c2301c0b3902503322fec3ea833710de329c61140f580b20a3a051c05300b230445bd8c190e6a2694003806300ba1e7436182f311de06dc6038fb910e62a7459e8bed0d62049c26f869302ae2fec429851d018a03d4051415786ea1632093c05d0e6a2dec6038a9d17da1ac40938c1f06ea059c1be839723d20614405880d10de21340ab4127867a049a0abc9a5180e3fd45fd885301ba2fb435882f30d8609fc4cf89a3074a1bcc305885f1846391c2298bbb0d123c142c382bb0da21714174405980a62dec60c89a5000e018c2d9819b1a7e2cf4577830505ce2a740b983730aca2fec2d985e9171e2fb461185a904b60bac1ae8c0710161734437815680a70684031800700a621cc02c8183037209241c7880304de017446683af0376269c25f85b5052e22240be91f319da0dec19741bb800e018c02c88cd00a6060c0dc838f085205841d7919100ce0c244398249100609bc02e857b12da035c8d08bd323e6271c89f846b02220dec67641a180c6001c0298059030606e4137873300ba30245738a95245e22347ef81ba830721cc1c790c30b6624e45c790b703422544868841f03061e1c4a741a1871e17540e7876f110e0efa088ca8d152e29bc54c8a8f1416114c09f82331d550166031800700a61b0c6a4838f09be23bc69f887320660a3425b405380a60164350811122d6070a088c063000e014c02c82f310e606443ed4059800e018c0de805300b204440d081ef0316018c4398249050a11ec18b432d8b5a250c2bc431786ea062c439824900ba2ccc5988ac7143a16b45ae8b8f10b241dc32a832c850b1ccc5b88acf14420dec0f085d683df018c399879d1a7e2dbc598859d0fe6247a0d0c11100b2018c02e81a110e607bc39d824914ee2a443ce89e119d904460038063022206f646681b7896a1b941c98de50d861e9c26f81b70ad50686003806303de0682093cd3f05e61b0c093411180c60c5c02c805303de04444f08285062e01640de85a308f50cde36d851d0d261da48fc80d0837b1cec03181ef00ba06f454942858e6601745378b33143a078448d85bf0caa37fc59b41278dba37fc401812707c20e5428c8285014504460318007245a016418b8111066e1cec69f859d0e310cde03186c300b207bc32e80528223018c69f859d000e07bc3998a6f1666287408881c6862f001c4ac8345164a01645b8859f051e29dc39d800700c6017451081e11fbe33b444a837b10ba2b3c2f881118d8612f202cc05305ce0164088419b896a37941c9897280b3018c00385b31a7e27842b288cd0bd22e3c18b836100b20c141b5833717de2f7c5fb851f0b9a16542d4825b03350cde18285b31a7e0d841d3825b066e0c1451986551802200c1be8f0b0ffe0d621d3c5b3171e300c2e6863e86d72a64548825b066f147c2e6859503460584226835d1f9a0cda02cc5b3034201645968b391662096c28f85cd0b2a066e0d18161089a066c19b436195c617346ff832e862f34fc46691f313c20c5c1b0836b151e2f7c5fb81670b46329c21384530a32066a1b5c3050e66017428d83a702ce049c480860d04b6) (ReplayFast.packedGroup 6 0x417c2894337801e0ffc0ce82ea865f05f42a1432d8cc62f9a0ced1bf001218bc395819c86531d2441492370d52113a04cc099085e10ac6738d0c825b04b47b343178282180a162c23b22be0b12189ca8503be078c52943118a621cc2187ce6f05550b5e35f872d05ad0bae00486370c620ffc3e242e98e46010c31b42d78c2e0d1c8af8f3b0e0d0b264628615117d0a3e30b817c82f346c425b87550be505ae28184f301b5050e81d80f102f1048e1d0868a821f0ddc1bc8a6880df0a3c091806f0e6600240d0816b021e14141cc8e3b0d26220475983830b7e17542e682e701b6050c33782e305760a4c3318c8b18d62c4428d911e821f05ac09181a1051e01bc3998009073238ec3b586931d6616fc26a810f03de0b9c044866f0592094c17181e70cc6322c5888ab70e921aa416b42e780120b9a16bc379123505ae09181a10ae205ac147812300de1ccc36d866f0592094c3318bcd171a322c0f383710e9a0b5c14985a50d4e1dda16bc28f0246198c5e681e700de068440c82d71b3e1ce42b382ba85cf1b0c3cd870c82d7048c0d0857102460684147806f0e660b9c38582d702d61dac382837d0d4219bc12982930b4a198c5e6921b17190b9e09181a100de002411f876a85c7198c5e641bd907a06f41ba837b15990b660138013045d0a3e1c9828e85ab19bc15d8a9f06ad0b263318a56851f01bc1a4828e8577198c62b428f8be60a3a15cc51d0ac50a7611a84cd05090a4e3318c3c851b19bc54f42638e8619541c042538cc631f20f8c1ed0b6205d46eb41c38a4a176a0dfc4430a8506863378679095d048e03781bf03860a3428584f903e20d24453867d227208bc0d081228387070c037828d037e13cc360850304a60e44131828f860e0d244539139067d098e1c883490be5070e03781bf03860e44146913b069217cc131428d80de06fc25b81c3072214d2142c51f0b5a09ee41a81130b31070e03781bf04f60a140d0806f037e09ec0e18285801246c447b83491f2909ee03781bf096e09ec0d0c009060e0d24453867d0e4a44e409e83430c9619340d0829e84f701bc0df84b703870c1c1a488a70a6a44e40e1834284df22e4398426380120d24453867d0e4a44e4117813d21de048a129c0091192361c06d41f1801246c437080db072207c426f424983e606b20dfc06f037e002409b812f027a0c1c36e88cb097205f211fc3a1073e07ba0dfc30700de06fc12486dd047e192a124c30700de1d0c004872b0c3a245c3b186c322b6150c3928470848b1064398423f86720c8a10dc5330e61082645c890483a3074422541ef89ee142406d4003a326000c09590cc83d7004c46541c5822a10a20e1c3070676440c0a541c1a29611c20bec13702f906fe401806e837b0de441e40078e8619e400341438d82050c07b81c483771d8c2ff8704836f1d8c38341a18e56157c326419d9226150a0cdc6df0822193a091c02306220cfc091834280df19bc03741998226061a0cbc6b5052505f6097802882f30c3c1cc8e3b068e175408a814b06de008c131406f80de1d0c0afc5710579055e187815706d101be0378d4682af04541a3413987320702037c74324021d0c15e85670cea01bc0048c5b02fa3f945c88895112e1efc42e882702720d145e7413994b20c1c004837103ce22841d890ed18de095458a815f02ba048409c832502ae05e4347417da08e05840bd83c318dd058e26982d482af08a4111815682470e440a5406f9a8e01bc1878743001219d455d82bd240605f41a48bcf14b20e6481d904702c2048c0b18121111208340cb9223117227e41e341978b0a16d4526896d17a6039a0b1c1e306f2270c3e987d70f7a20940af82550761048e82381612076078c1bc85a713e20c3c1a98733065200240df8449032e209c3e0812102460ec41d590ed11120b641718255162a0834114815d02c622e409c8c910f4626ac3a48c6f0b8e246a0bed02f232a012c09785330f45055e29587a280df351c0ab92030e860af40be80090cea0c1c0cc8a4d078e159c2c285b907de01bc0fa851f025e1e8a0ccc743057a055c33a8b9106ea1d342d383570ace316a0c6c313231105f63a1817d0579060e46a892082fb1d0c0c68d470332058c3a18733060e060c0be90370336196c20286ad179a2adc3ba8b1083372e4455d8b15191a1ad439b87188333167454f85a70b3e0fbc1048aa8831b12d43739200830715346d586e70c3219ec3d0840f099613ec22d920482fb16e42b383ef041205f432d8bcd156e31ac62b81e30a2d05f655d806f9722316c0378c6e82c700241838585240615346d58237117213ea0abc6751575045e293890e819f033c08b8a9082a32a5c1bd8ae882871b044af4127871e1a4c6ac894d203a075426f90b68223096c175405380a641fc00340638a7a0c8a02ac21904f5014e003805300c60152087c30f03aa0da2046cd83068d018e71d8399113e2294214405580c6014c00380550ae606e42d68d3f032634b428f8eb3061216d4388838b10e609bc5c78731064a050c0ff80af1b9e15a4124812115ea09140b0813d021e1cd40468ba721b6289c53e822103c23a2a046c05d02221fac046411180ba2a4c7728a0a821f09245d48a9518122f9407ac1e300b302440ce4055800e15a402a805300c60c244498163037225b402c90410286)) (q (ReplayFast.packedGroup 6 0x1b0427e83ef10323be442a82f88007001c2b880630112002409a84c1000610f40f686c10b76031c27b86e30e160ee422881b323663ce47b34003887a07b42dd81350ace1b04096808900121eb446481270bca0a3483982491c42000a146c8f112b907b6061839703da13ec2284127887a16ec004851f051a16640d185eb0e1605d43b3877e821f098c129866f236a0a4a05dd22b10a6030c0f988d080c7001c2b8806f0e8602ec08786bf136e0fcc395872d21e20d44031847e821f02ec19482e3021e001c2568ea900de1d0c1a881ff0832331c19640bb800e15c400383290176049a131c263057502ee00486bf136e0fcc46f91050e5a43c42b388f112061dac57b87e3017630ba093c007065212b409384af071e42dc18484cb12da073c27dc1d5077e1bfc3b744cb871e132c371896e89971f1c28f838f0012132c1468509212e1c2a275ce2f2426073c88c44af9d5212e426984af000e0cb62b382d4851b1bfc17b88c911e2177c3b741278652001c256828d001244142758853065a33a409344f38e961d2457f865518e50cb603783290012001c2758853066e12b475484b909a633b438c832c89d7142437a44b98e9a1d2486a84b8895f0dd419643378e6e12ba096c6bf001216ec4db83f3066e1cac09687c489c71cb4185830d09c3233c7cc44d98ece1c2a269c66f0cc62e32256c6c109fa159c2dc83ef18a212b41e9902285c719bc171447f88fe150a265c1fd115d046e08d81d319960c8a129c66f04a5130609a82b1064612fe1fa83e511b9070e0e185251efa404223ec321064e04c446e4479805e2374191421586ee0dc410a4329801223f4194806f0e860d4423c410f8cde043a23cc00700de002436e88032432223c327864b06420c8c207861d0e4a012c01443a98dba192a194c06f0652001a1acc66f15510cb61b9866f14d10ca600486dd10060e5c0cdc39503de1c2c1d988c92432066a10ac66f15a10546887859080bb10442f24007800e0d64003815108f2054433c8007097e022402988bb0b3a0ca423982150cc61cec02e8ae9108e2dd2194c5bd1176014a0a8c6630cf211f41d48007042a25a419684bf02a216a439d83288917078c87643a989160ea225fc009034208ac25ecf2f240e1cb430a817d112112e63a68749172912be39c873b1685122e2dc86c107f22774878847f825e067223ec0070cc6306a23dc5a10b4a319a194c7330e8a0ca444644798b6e22ec0d042c58b560b1223ac30f05510ea600381a0842b01bc3318b36800f19e4003920900a501fe06c8238800f19e403787430012014c03f80070b7604d410a91a906a223821a9c2271171085600488d921f101fe00385bb0cf201bc3a180530c2204d48d4807f0af247448328239042a082c3c8407f826a1844037851d00fe3d9a003c679000e014c1d883530cea2fac2d48a9a86a719e4003847506a61cec1d4805d19d911d633a8aed06f62a6a03fc3ff00fe37f21a9c67900de001c1a9447388e62b7c3538aea88e71aa435a8be888cf119c55185a11555119e2d485a31861116e2e6811b0ed90ec630883b0889f0fb4185817c889b16e4871406580ca1302224c89b132e365221fc0f91cdd10ee21d837106ee2b4a21dcadb06e62d9a21bc6c520cd107e29488c487530ea461086a915d90ea635186af15d50d4e33a8b3a800f001c00488fc82230c14088420980122302085c1ed09bd01fe00480e3082e2372037c06f00fe042c35c84230f560fcc1a98358821701bc10483f302160d5e363822b0c6d042e037807f0412060c1f98009085e0d5c1b0810b06fa0e4c1cc83a707520c1c113822d117215c4398861502fa150c7b3859d0832107a085c42f03060fcc0048307044e08b445c85710e6218540be807d02161db406a909a86af01bc104842f00120d5a217c3f306dd060e1f980090d7e23f40b5887521e246fc2108c2f047e060a104c20900de0024217835906af0c1c113822d06ad0d4e3088009237e18bc832823706a510be104807f00de1d0c00486bf237e0c1c113822d02fa22e4398862b084f002c202c5b30af10826037807f04120d6435f8dcf05d50c46315831085af04543218346858b1cac2e685930d3d07661f59238800b3a5c00286e908cd055e1cc903b0282055a0c1c00911fa1afc0b586e315ee0e7c3b68183058a076471581ef08f2236a162c62b001221d4398839f11fa1db40c1811908ad060e78f834682d7002438283c90e0d01fe037842700fe159c1ac407f80de109c28e856500121afc21189d324560e7c8df807f2056060c7cc816b068a159c11582c90836276c0a38d450ece0b5a0c1c3ff0c56060a03fc6bf084e159400490f1233e0bac1f983f900fe1cb430b814705720b1429d83471a7e0d1420244278a3a18448c143618cc60d821d4c37706e219d4569436187520d8220fd04d089110663318312843b0ce410e44058ece276a1e1c289023d0e9e33a82ff8cc62f52173c663074e325c3538c4682d700240b582e70e1a0bfc3f3439f873e397a1a9c3ed06a50ec61fc923887531a8c3578b18874f1a8c3568c448723198c58d436f80120dae3198685051f18541474361992e1aa458d435d818a036428943598cf21d0c15f8663183907460e8863286af22e448342098c22002487c83ff07da41ac10443538c220ffc104433d9e2e) (q (ReplayFast.packedGroup 6 0x2fc06685148a0337ec391832689fb1b148b544fb81b2031c81988e8843736bc184919509ae086a275c72d07b9135e396861b0c3a133e0be832288df36d47438768865b04fc5aa415ba37a1db20a6c97d1ab60f02045c46f099e159c83f814d0ae2022c1968c9c811741fc1a48b5f140a022c1f9830f1ba643e43b1831f09f5022e52f8ac3190e0784630813f193a324c47f873509ae056c090808b173a0c241c783af10220304444894d053633a2045ca5f190e07842d38c610e9a0dd40f4808b18f20b9c62644d78b4e1eec3e086f710c22e748759076865b197c64c414da0fe28142b88345029a297c6308b5f027e32e465b8ac3190e078464e85a709d60cb45ce83750fe607a404587bb18f231340ad812105cd133e237907f184619dc64e447ba066356a219cd9508663ec2196c32d002e1a848b58b1e88df2f6c2ba8a44844b089468440f38a4603ca1fcc47b185a167c61b422580d60fe42dc86c523523644023800b044a029c06380f908de410a25ec4d71766168c53f4469824616ac25e85cd0d3e1d44267846908c200940c044bd873220121e6c51f097a0f342cc42e785ce01f227dc227001513ce0408fba89af16a42d08a8089ab0fdc295908f124a0f6c01444d3a35209441ff824e8997088c12743a787f201f21c8c3a711f208ac1c8889123520ffc46e4315862a09b4263c36d056e1e1a0ecc1d907fb23141fe44c183a20c8a25ec51f22fe08d212ec25d064512e61578480895f18446fe445183be11421b2ce89089e0c82157c2b11dce0fb41b242ad855a368415744a987da2372241d0852322101a240d157026a279c158447f8b7234fa235c8f90d8e18c4396911d11cd116e409806b051e3422228ca8903ce2aca1c8cdcf072217b43968584889b23e425e436186c229445148bc687af19041eb41d18e5e07421f8c28107e1110e360844c88770dc44c84429871e272a1adc37106b506860d089e887fb07641fe435986b20d4e773835288333b9c26040df81be23f2207c5af125500ee183803a87ef009431241d98c2a07621afc35f126d0f9e2908928813b027425440518e5e01420e3c5a7038d0e261b8838887ab1cd443443c78d6a120a1b1d23506c50e9e47c866c872323e43cb436591c211f21b0ca83141a079c557414d95ea47640a643599dce236210ac72f0636085214ec28508d2035c665829c867b1cbc22d8594865716148a6414587ea0f946e784bf049e14e40a243298dda24c2173c3ef0af10b8e09e826e84c70c7c005425d8e5e085649481d083db147c2e689550b290746185817d07f62372060c40708521db41b2876a80c718843b64007800e030403180a98d8e08ac1f9863680c702a4031800703a209741bd8373042a19d45cb8571011107460038571000e03040f68063061e1fdc308800907e6374c1b78763044e22e4005817d063e103c1ee81d108c60cf44de844a84bb19d41c841ed818201bc3a18351002e018c05481ed00de1d0c1a880c1000e002433a843b061221ac8ca9041223a2384095817b0f8a09741d38377072109760ec83e706c2103c0e883dc83db19d443c40c187ee018c060867503d9030603187432402018c33a832905ce19bc03182e31fbe222c420835921ce225442e87fd015200243a18c6f06562e4412e80c104c50cae004874306e20dcc1ba87f90d9e2c54131837d0eda2d5c3b584d50bbe1202173c567000d09761bc907721d61b3a060c089065603041be85bf04b90746308912b08d60744267864e83e3030c0f842d58ce6440488340a98cea018c003806f0ace02a420c82e70b76018c0038009026a0b541e38a4d07de07d216ac00700c60b9c1fb8419026a159c1ac82d505c61d2467691b50b3e25041f7807d07a9106600482e7000e0fcc1a9c13501ca3d9c116835287e3173442887690dde24721eac66f18dd0d8608e88c5066f009c1ea859085cf0cdc031800707e60dbc113822d001222e42b8841900de159c05482e706c233b43a483f0883316744b286c508fd0fc60318663192d0d8600383f306de08b40048227117201bc30882bb0e610b9e031800708320b9c1b0822b07e110663fb9209163d0cde0318263066e0fde2b8800686b319bc62d433780c607b416a87490e760b8c2d38ced065b1a848b583c6865319bc52c42bb80120aea187c22d07ed0b8e3378c8085ab018c3378c908577038c20788dc842b19d410a429380da1cc2131c66f1575094e4a583be842b198c55f41ed80de19bc5a9412d89ea141c478871f0baa2d5c4614127898e477a087c8810f120e12054c7390e762d12031c00700de1d0c004800300c616ec09a84c103ea110c25b835080c7000c0f686c3000e01bc3a18009220a21cc6a48ce900c612dc386812705c6159c10a84f305aa0dc4269810f10d5018e00188730d86001c88280090a12018c12982f3236204b447884df039e3b5c008822301521ed2129c06f03da001c00186c30ace0cdc26b87650b3a21cc6748d49024e0b8c10a825309e6098c16a837910b617041ac410f8612043a146c72f0716223a10ac66f05261a9c3318c8a83db0824001410b8012018c478810a824f01bc3a18126825b1b0c1878926824f0d4400b410f8f360a5415b40638d8600243cd87930e0d000e19480070ae2018c044812d0972000c1718215024e3aa42b3810e824f) (ReplayFast.packedGroup 6 0x3e68b1870d0e0e03e481482aa865314743928bd905b2309c3b183bf21920ca415884092056188a194c70723021d9c15c41c180fe0c6400081c100fe0c7c18c803d0a3a37f40008329035714340d580528653157c2a141c1a3da070208bcd4b022e00a214cc07f063200f428e82990c261cc2177c367070e39aa14cc07f007a0c6414c834f03410ac62868328853318646fe407f80fe0a362b2803c83f3140c42941ab87ae019203fc07f000206ac0f9c54109a506ae1a781a1069e0af403f8349064a0c2c146872d0751068e029876d0aaa019203fc34f026e373c01e851d0a7e0c6c000890f0506068201ec07f00461c8c6fd908100ea00f4444800f03e603f40d583be80ff41fc011807f0af207dc1db85b7215e04d415881b3009a3cac260830280ff008c0d18773004600040d182150f2215e409a85bb23720d2479584a1093e01fa0d1c023026a15e42dd800103460d4c269862d1e55068e01181350b7615e40fb81ad237200041a48f2b03f20124249830321a2260c0d1915517b1068e09a85790f22222471085cd034507e609a85bb01ca07d4535807f86de0ca201ccc2517da1394608402789a21da2011c039069e008c20284328047008c013853b117601fa0b6c753023d01fe013807f004605b425b81f882db009c29d8039069e15e403f802309fe34fc5ec407f804e00e4000834f069205b42d9853f064a134c18581a101c60f2c03f428d8aee14b411c4027804600e40008349004e0c7c0b685b3171e0dbc2a181510a4222ec02982ef0531009e01c8001004604cc029802300720d3c2bc8001051a2e3c12885330636009c0be829909f2142c30285f91f9e093a14cc06508f60ad41dc84d10c0d009e01c8023051a2e3c1a785790002009c14c82ef89f2142c30285f9049d009e6e78251004e04dc18d800105c50a3601c834f0809098e3b181b70e0a0bbc89d888484a721cc20041f990e62f62099c1330d7e185c31a41338d7e18d4396861503f1008e099826304a6008c01c8133004e0044146402384c604cc0118253844e014a011c0390046004400086d700a5093e4788252826700e41a78133057901fe39680e320ca01fc0f24133807204cc00083ff07da05f4127862d1a9904ce01c834f000204cc6e7828305790a6601c851700c90a0e34281370dad07e60be832482c70d3c15e4133807200041a7831f084e08b415e40398a0200e2038c51100c900e601c8071064e04cc29e8b8e826701c401c907f0b0d01c603880390d6e1622038c07102c6013c099823105321d5a099c7470265058e01c87ab0ead04ce11582bc80e3233401c86bd0b1100e601c83270a7e05b401c85b30266229c118807107820eec0fc8605050622ec029870b02c60192141c16d00720c8403883c10c0a04cc19390870e5a16cc141407182da16cc0998071086a22ec2c74435826605b401c88a7064201c439682310b66231c1ca82fd01ee0a0e319858c80e3152430284ce807304cc038816d0b660a0c45d8038850701c40b684350506014a23dc06520b21c2a21ac4310a9210d2038c13302da01c402785b30a7e3bfc191823111ba13043b283ed0d9508c66d7803080e315b40b685b3046214cc2b9813308f60c742c8843100e11646099816d0b66241c2c6c7650d96129405e832880e3001c038456d826605b430283c1099f0ef408282c705f911ee86f90ce857f3ee450d8b0915962b545878b0303d229b2153cd2d1b5e14d214cc22707da086a01cc04f0a7e00e2099c1330ada0a9c0b685b31eaa41fc14c42678776099c1e042a782660c9c190830b205e229c0b68fef125e0afc1e08045054d0afe39682f11ff2419401082be84cf01141af82a6826711ec45a847b026608ac2b9829882070bcc3618f950be60734296903303fa099c08182ab20521c2223dc7470af1086e46e84ce82f304bc18e82e2826704cc0bc8f94826716341148223045611ec10d86c912e247b420088b90f460f2c29f813284373524111821a88f71634115847b0ec60eec1e081cd0b220f04302858e846308c42a145918452088c0fe80bf09ae07d445c831d0e6111ee6a4858d08f608ac2c7c43100a5086e2bc8b9b077614b481981cd04ce0aac10d918c88f711ec5cd85788b1b0a842c4c7471a9215e2255c5b90955161e24682bc8b07143403241c58ea607122bdc6e71d2d15de7fc8e25077d15b649385f306be0c822b5d0591d0e0f2c67e455f8ec6245a2a5c4630b3505e63d381788a931c0c8044489891246da215cd6b085635ba2a2c04b20561cc44898615045d14d64cc898512b224644798241131514b606280d503f91456286851503b10ca60328052857f0ca44474071857e309201fc327007e42d403880fd0781149e0fe80d505f901ce4ba8072886b18141e0404d809a013c1934001869236bc00041518e560542146c53f049d00ae082802a84c741fc2bc85b3051a10d413145198d963f1c25245178b6636d47438607076a1dba1b7c31f0a861914395841d056a419406c84ba84c7002415e836f044e08b413144358b661d9429f82bd07da0ffc316824e886737ec391804304a10a362bc828d0c0a0f041de8105058e0bf400b82bc851b1404224828d086310cc21a84311b1d0a3682b83cb056a416406c853f064641bc14644c18a7e0fa4260424f8692093c44480008a2b))))) (q (q (q (ReplayFast.packedGroup 6 0xdcc1bb8b6883f32b541b88adc83e72ee45a08afb1fba31320ecc72f09d507361bc8a6c8383059c1e241bba4660aa201ccfd10071058e1bd83771515049e0f081df179503fe5b0813f18c503f65528b7f168230cc2428bb880570c2446e82cf00550386033911106d102ee52f8a131492293c5128a5b148e0d3450d40739262049c22c84a4809b231c498811b0bba152a01fc465050900f63a5874d170900ae39688dd08be1f82009c6af0d663252008cac518c629845b08b9f191207a463d4001805600f401f83490e4601d46fd9081018a030c07d80fd01fe0c94008800f002608e40a4872f0e5a00041df80c70752106c0dd4001807e00ac3918dfb000207cc0b1403f805601cc01f802b809a00ac01e80e101760abc0e040bb8f4e02ea0e0c02b0ead053623e8223045211e2070c0e1009a00ac15740e1809a00ac240409f8d7a099a026c28d013e23d4026406b8a3a04bc815854500d608ba04fc8cd013d02864f6883b14f5027e026802b007a16e48b480e10142070455c814d013e0c8c099900e813f00f40e08ab90b7245a409b812f03b2027c20d87f1044613ea04fc5b907d20b6420a81cd0162027c2a8414d8b72028401e83270642116c09b813303a210540a681cd8946129436486bb0a32433a0e0c417038102866d780a10061070626b81d11bf90386026802b01c2097402680e1025e0764015804d0b7245a40e08053063a04bc01e81cd13520524260851d0a8a1cc448982b90d920f6c809809f095507362608064838300f428e802b205e0c9c190845b1b9e32fc02981370e5a0c2c01484c100ca0f7422c814c81431b247cd404d807a013477f88a701420c1c103851d025e002448940a18142143402688a7007a3bfc081812f00a60b241159235054d013601587470099040e29f8064809b0284286802b009a0c9c8ca8323197e0c341478053020604cc2184103805601348ca8cbf064e0284191830d051e0734029404d8142040c015803d026e04bc02680171f061f140e0831d089e0a0a0e0c0171f060704190404d814200ac286804d06120c2c18e8cbf00a605f413183cb086101360508103026e04bc026802b064207e40fe8223040e1fc20fed03905b2106a0fcc0a10a7e0ac2026c02b020602840fc832706460c34071804d07223e0c147404d864614340298431009a25c441b41f98056040c01e80a10a1a04dc09781f9063a03bc25789710b1d07e60159083058107362868448820700ac08190330781040e050802b007a073419383230616040c11481f9043607f424b90e4820700ac191830d064e08c4143828f05b2106c081428f918a46fc3b191a8850f00ac191830d064e00f428680e3082e04cc462858e839b00ac0fc81cd063a0c2c09780a10a1a00ac0be826307960a0c2c74263825e14fc14182b083fb105c07141cd814214340158321039a08ac27341f9817e03240fe83c0839b00ac190812f007a1474118854482072f6415840a180561d1c05082f3119a040a099c04d106d040e05082f7007a0bcc1188852814300ac1dd83c1039a00f40fe80bf0a3a02844538eff0cfa0c1c6fe902b025e14f426b87c50736188c69f82d8814300ac01e80a10a7614fc45d8d3f184e0c9a050c03d00560eec1e081cd014214740fe80bf20661f940fc855507ae1da46ff87310da60c2c081813315420b62099c133034107e628e81bb89b2158a050d0911ef500ae050802b0ee60d3c050802b0b7a45a415e41a3845611aa050c1bb077200ac0d185bb0eca04d405041bb83f206ec000803d053206ec1ac802a83f300ac1a981bb869e0af401581a30b7647b401e8565026a00040dc8d3f171e06ec83988528377444c1529192834700ac01e81178a3a3d4203fcc77004a11b2015c02b00fe045c0d1904303f1068e2488402822f12647da407f805613f403f834f022e0bcc15e4117807a01fc1d981a3005601fc1d9803d10e640e4440897c8057045c0158001007a0a6408b853f005600040f9411780560d5c015807f000200f40dd8319045a089c08b82630812081c314828708361b4c194426380fe0ecc01587ab0376089c6c28407007a3f0401e8001063208b418f82630eca18a40e042638ec618bc39587c50786158a0ddc02b00020daa028c28f0c6500ae03f802b0a761d9402882a117b101461a782bd00fe00ac29f832522961cb41a483b90aee14ec1a788870c960682015c03d00fe0ecc0d1807f00a200ac17982a120121432015c07f020a000401e88530055014603f83b3007a014417988810a19014603f8105000200ac21290990e0206ec13184890a7a014419243298e0a40e214cc3190c5607020fcc07f00020d3c01e82bd05ee214a07cc13701dd01fe07c807f063e00f40cf834f01f200f415e80010d8207e438641c18e6244b420f40f9807a159407c4195910604ea08bc611022d03e614c80f9076a14b481987e5038206545508328832b070403f80f90a5a40cc3f283b5053200f40ca84b706531bc43b541c180fe03e481987e5076a00f418c84af03820cac0d141c1a0660ed425787e5032b2f640d140f9869201fc01e831901f208ac11680af095e125c14c831f069e001c09d828b1dd2065454e8665158103e614c807f063e0c6401e81c10652088c11480f908020f4489640f98a3a150c3b183bf01f20ac420482070c45) (ReplayFast.packedGroup 6 0x10cc12d80ad14f510ce70784331f2511267ce8e150867114c2194063a41a048421a857100c510d617d8007071241d40de80fd07820ecc1a782e51c2a334c21985a1012d10be35c8d488817035c2058403085e10d438b8449050908e66478c5d16aa296c11c8233027e3a82224c6b719d110d6439800286df0dbc6388b9302ce2af2219caad012230ca217d2010817035c18f8351085e0002088c0a10221100e1a883ff8ae20002047ccd3011d0fe632c8b98879b1f14270438195160dc653682db07010d6e5a78c8506b62e2a160c6bf19d1023e00383891896023c4a381e306e21c4a082c6db03221c148cc9093020a38dc16041c1837a0a9c003838d10f60f047dc81c106461cd414482db0ec20e04413848a870329ec53984b11585065e5ce8c7903023262056cb99164e2e145bf8b9d0466114c0488f6b015a382a009c03d00262f4456e8a8b17721cd4110819705be2f72009cfb9002600f40de81c10e6a1d840478785101e078c1fc8a7b1ca229ca191cacb163a2b545368181161107ee58683ff0e2906060b3835a81af035c191414f9cea39dc1ca818081af07ec0a780d70649060629683be81af0d4400085ad0a3e01f4674843307e60fbc392883524022e3c75783cd01ae06020fdc083001a020405f80c91f0e32fc0fd901906a2341420588b2869b321c1a68a5e80070a9c00143418cb23262179c423000d0afe32f8ac083af0bcc57d86ad1645053e191835100020c942b88435029e21cc0eb800285130a245874003851a000c0f4c0a1057e02ec1a082890cb20e045cc8ac116b607a463a434d973a31845af8ac303d231e2144cc55171631a46438ab5069a30ea0ebc227045a22e4201828e829f48041918351086a053c0008571064a002c1448448829f075c8de814e8893089c11688b9023e0a3a144c1850512035406b8397138910d679b82a7086a4802146cf81051a2a7a21dc3b5203a1db221ac32306a200041f987aa8017089c116800b07e615e2219d1a905b110c62298f3283a722042e581d30f950ac603082b12225109e55e8c95162e08e452d81df05c23c8a212cb9d1292297c561848518f10d9e1b38a8b06ea2da207ec0fd148d101e428840687872ee41e18a46883f34b403e81450af1106e3b5882d0c950b9e28f82e71a5a3f3c0be4415856e1532204c13d13c5101e2e685ab12aa1182202c1e314f10f5647f86a519e10ee63c283d486f329ec2d18b84854b0a9456e4327870e21940ac4097837a023c04b889d064e1ff41dc4287837a0de4047828708a1100e0ad81d5023d0ffe5c48bc906fe2d32088cb991582317c63a8b5b1892044458e41598db6056434943f997322b0463a871b16b50fb675481bd1886324c5c98abd18e208e40b384530ef908e611c8c928683310c6498b93157a2d546388b17022231720e0cc4317262af45aa8c8318e22c5c04881c085bb1a7434b86eb1ce90a1614e82dd050903d60ff80f480c716ac2e6806284830d0422b876c835f2814488896b125a26c412089d680c7018c0d742c5858a0a0449243e99c4e070a1bdc36707d21cd41bd43e986ce0de441481e7206107e628e8567129d023e0fc907b011e26fa1eec6270fbe182c64c418f94c2291c52e8a49149e295452f851b0b82063a1e8c1ff15ba2a2c59583d117710f6e0f38aa7156a387c55640f581ea28b21e8cbbf054202447ec42a595960a94587405981fa3e040ff83c503ce01621e2ca73154e29ec21d8ab4878730ec5bf8b41087630a21e0c16315ba2a2c5958bb9177e2da425e8bc502222f6a031c5fb00c50ee60ef83b8829f053c3b780d512ed03d67c08a1b148e284c07a8a5486af07fc7c0816306ad0cb61968c5c877329cc55388eb14f50ece64e8c4f16c2318c5918ac508ce31ec0888b9e86f72f441b0837a84bf2f6c5dc8bbf05422f2c12f8bc487131d343a48b9c870f3fdc845876a86f731c455e8b930e3a2d521bcca5514260c9c4b3437784b60e220d2ca2514c2286c50f8a2d034a297a130c26117a1043e08788810ba2035c892437197160dfc5a7436786f20dc453d435786ae2b72143c367012f025c143907a86df320c6388c5d14b640945aa4275973e29845ee8b6118c610ec64441dd84ea1fbc0ee436786ce023a1b5c7ef0f661daa194cac5173e29841948bdc86cf079c193408f8ec241ec413808f15aa0dfc565435795162ee41508058869f2b7456a8a1b159629b42428b0884c30984641432996c2121463d415b8ea6056a0eac18503a607543b64327944a0dfc50f4287850e286a179c6b50d5e313a0acd16d0ed105560ac8e4b1a82055474842cf84c637f2160c5e5227d00fe01f817c85730e6c01482dd0d2e1a743758274856f1b9c902882d0ed509ee28f85ad026a09ea158c049043502ce2d68567016505ce36d893d02e50a9e36d817382e61da20f3c1e703be2ad2152cad5143610ec581426194b62d545c9843b18b9049e09382a103ce2ad20e6ce6304c1058e0b181cd15b90a667d282990f0d07360b181cc854328b40938a8a8533035413b82b6851b19541fc428783be29b20fec4bf04a10056177801502aa20c207fc0ff14c1004e0098b230d562c5a0fcc1fd03f1099e74384c50e09098e1ff84a884bb019c43b823484732e4c12d8b1683e707cc5bf4231840e40b457b421b80c202ac061818883fb)) (q (ReplayFast.packedGroup 6 0xb3423a82ab093a1c22008c011019e027c01f8003004602d428f85ad07aa022c1b38001009a405412e811101ae0dd43358ac48117027c01f8023000602d41ea80110b5a147c067810d074a00040269015043e08a4045825d0222183406b866b16c22b146318c8901fe2984182874103c20aec142807d07be189c43188670ffa1efc199824d02b904465c98c83192a2af452d8c4309ca0cb40e38cbb196e0c7c0df410d813e00fc0118003016a0f541c480cf021a1cd40888ac519122f744df8966822300fc04f80cf0cd6043601182608023027c01f8023019e004206bcb9f0cd62e4a067c03f0046057a04fc03f000602d4003404d99d234b428f88f5083e0a1414e831b013e0bc402640b58c321af4373869923221532054c6e70c320602050c415000d025e5918b9f158a32745ee8c7b04b6059c16d8ef680bf2a2c5b48bdb00be2f1201fc003007e37fc40186dd02de076c04b819b0001025e01f8003100605bc47e8dff03b620b41d180d9058e025c2f2871106a237ca04bc03f000637fc2d9880303b60e8c16380d9018a20b40b788fd0dba0d442b887d900ea090c16c87252056244c5e18028807f035c01f8003012e02840008031022205e4008c36f1f7219ac00840a1812e00fc06b82fb06a207fc13a82a5034a0b7c0938f28812f0ffc0af80d7007e000c1c381ed05f60d444ef85710152025c33b8b3c812f02a40d28c4b0712028404b80b506fe0b9466990070cee0ec406740b595ba2f6c16f80b4815302841d983290242053a04bcb81173e2da41bc813f196e025a02fc25b02ce3bda01fc00301521054373805f021a186401f40d781ae001a0bcc71119d2107c13d86cb026e117446e82e682230c3c1f98dd321f21d8c005822702f1035e00180d70c321b9c086805f022200fe00087690ed60e5c01f85e503031044266867b0ca100fe01f83308223105400140d7800e02a630c86e7240a0ffc20d405f8d721ee43008dd30179000e06b8003004602a40888d3f0d8621cc6a485ad00be32fc015836f0d9a07341fc83410cb218345608c5f1892158463a405f8006044469f85ad0d863524054802300be01ce0398b928223000c0119200821308f424b920a8153035c003402b8d8600041f0802b0a12137c2fb876e804723e41c880a90456008c1a88364805700ac00040d78006108c900822b091901ce6388abd191e2d540c08bd080b301645c540639a7e480202fc735007a000c1fc805900c62d1c5a58b2b14e6146c2e0816700be1ac43558b4108fe2d82031c05906ce035c01e830500c601cc5458aa71582146c1dc8e5080e7035c1b3805900c61cd40b380eb17ae01cc5df40eb83c603aa051c1e3054101ce30580a280c70c1463a8aad178a08cc1bf81e30f9d01665e58c69156a059c1ad402b872a0e5c0f783e08007000c039803100c600ac79b805881af035c5a3873d16b5035e39f874118bd016643981d1042a0a1c20780c501860422015c00301ae01640158073006200043978e31061a1c442d68ce9097e094441a86cb06360a7423188c7009a0e5c17b88d101f6090a06bc0d700c601640158f8103d100fe18587110b5a00fc0fe410989f626d206bc059000d01ce0158073014f21cc90040738056000c03180591d5201cc05388d3000e0c3439785ad106a1eb418d82e0814f01cc031802b038101ce015920080c700ac2124059800600ac36c92008057000c186830b00b2000401884e3119e018c18c822d118a231c1ca839701ae042421b802b136a031c053807281af065c0ce80d700c6000c18e805900620c34000830b119e138c7c0807d02220d320cec3ff00b1065e00380d780060164018830d00020c2c46787aa80c7000c186805900020c2c01888cf0e5a18ca02cc00300b2018c18e822d01ae053e1d3822481af48d401540638d8a1cb431840598006016406b814f000e018c35f830d0e5a33a44db81af1ce2231413181d90ad636d43b4414f81ae000c186830b0e5a1ae416e890b0c5d035e02c8003091a001c39680630d7e18d41318d2d035d018e39780630b5a470c131807d06360672031c0071f0204440cb405980060c3419e8059063a10bc00381af118a16cc8d4405980060cf41868059000e06bc131828280b348d413187ec800709bc439840b00b20c84000803101ae012c137812f04e20b64031814f045e0844491829d0005044605083b30cbe0442160c6b9000d0a1e27d88f10776149c1de426fa4020164205832101ae04bc0258031044e1f141374271844e0f3202cc05900c6102c06b8287058209c413082a50d6621cc170c2a503fe2bd40de8121241a0f0c07a83d1078a079c0488dee84e3035c205806300b20a1c6968137025e001c36d86b70fba00fc1cd89230af2177c13881ef0e090a1e900819d85f634b4097819d000e0e246258275054a0a1c20783fc850f048490683571f020a1c1708cd2833b34b401f82270919065e0038b5f17b6065c5614059833a018c06b8873037a048490682a7000e0f041a7907500b203d20ced20101ae018c2bc83f3025e14f421986c5033a116a219c0d70816018c2bc83f3024248343d5843480c7018c212c5710341018e1ff806286470c8c56e40fd95b62b4c58d8e511591018e084840b01ae0484906842f00c61afc3d7800701fa0f041a78e71084a0b6c224849b2336) (q (ReplayFast.packedGroup 6 0x1ebc35f82fb0ae20d4428090e480bf00c435c8ce8806300c409a80a080ab0f4c02f40318006015401880a1062a028e1848daf0b0a04bc17140a18eb2000a013d059004d022e62e8c71190617046218c5d192a31c41f18c8280ff21ac001407981da10fc032405f88421a6a02bc51b03c61704476816106da0da412b837d05221fd41d5405580060c246d78351205e465408484c700aa015c115826905360a54386805f06d20e740f781a080bf000c1a891950f0e435c872405780060d448178309232a131c106804b052e0a6435f86db0f72273c243870480ab000c1a8902f006208ac900403180060d448178309232a131c106804b052e0a6430983630e61004680c90e480070154018805f016e015c2ec80031f46070c00880010ed2104c277405f806201542fa805f000600c47d18055086e4802031d02b036901363db90e880630154001803100f202840188079000601542d883f7009a018c0004073844608a418c892480c73b9c03f404d80c6000c02a803100f201cc2d88d3f009901fe09a81f507ea0f94265802880c700c403c805500060a0403183f1080e04b4000406380e6000c02a85b100c600c203cc00300aa1af476f4073800601542d88f5500630154001803100e6176490280a080e700c402fc05f00aa000c25c8403026a1c4420f405f802e000a018c00300aa16c403c80010eca00c40f886a100be01cc03f83f7014205242d8813500fa444c1ef84bf02c21e4410f8497232e08e41ee88632176022c32c8b9916b62c741828373244901fe039800300aa210c900407380f2000c018807f00e502863d485d907d101fe02a80030b9a01e4056800080f3000c1a884b880ab0044000800300f2400c018807f015201540fb80ad10a21754051407f800601e47d18773240101e6001801100f201fc0d180a1015502d63358c9c814323bc05040ab8006004403f81a30002480425b850909ee042a03fc0790022000c018807e81170d04649407f826a16ec039807f00c2022c06181890491022e0558f39011502b61db81f70c7a04b4283850509ea093c21490d10ede1bac17e40a980060044054900120061dcc2de8001026a159c1f383ef00fe150c030849f092a2054079844b035a1fa421087688153400480187730b7a000409a856708320fbc03f854300c2125407981ad076a10ec376876a814709642b780da8143015400081350ace3b9c2dd843d0832028436581f5028a12ec8aa81b3087210ec376864e81431b9c902876b01524872047d0e92226022e02380e480ff1c946e7407987fe004202fc05f05e6480202ec76921ee1dac32481db00b9017e02f8003002232fc039c001026a0d642dd85670015017e00182c11e55005e1ac82af06a60c64188401180060d4400888ef0971004600180170021013600382750cd6098200bc351097204d477385bb18fe053432280e2802348040018351055d000e00880030aca013400b85d91bfe02ca026c00d017e03240658f870f1648b41009019000e0d441d1898112d6254c03c88e2802f0044001851d0aca005c6ff88030dba178c90b801306a20e8c2b380c5058e013438488731ed901661b38b6914f6259c5c5404d8a3a1d8c26b8dfd0ca20c2c0998417065d005e0018013002221cc001856503fe0d4428e8e31002207540268007071a01fc1b3805900be005c0398735039a023c04f808b155a2b045398a8b154a39444008476813f086413e408f96d22dfc53d8b85173a078c218405f800e01641b3838d06a20754193907500be0e04045c1ff01463b4c7928cc502ce0d544b38bc480bf001c5b48ad514f60b6c056404d854e056434986db009a34fa02ac39516ad004600880030027159c00040118006004c0088fdb00aa1054003838907aa26fc562808b17b9015602f801300aa000a02fc0110026017c0508bdc80bf00447ed80130006017c20a800707120f544df8ac50117325439a89670aca322202fc0111fb6004c001805f000e2d845cf8ac501163224075816102ce103463d408b8022000c009805f000e0e140e9920903aa0bec7fb809680bf184437382b70f72022c32840118022000c01cc567057900460478013002200e43fb8677176100e602f808f0022260404f80130c22000c167879500720b7c56e405f811e004404f80130006074c90481d5070e0bec56e82df00bd00460098003002201563088813033e0c746fe4011811e027c009800300224824172803985f63e048e483890c220d9c28e8dfd00aa0c2c16a850d00723e4466b88290ec2228c43e880f107219dc37d81f318462a745778c110cfe0f1a04fc4150025023e05080128117105c3738f4e8027004c01fd201007b08ac22640138006004c0878007007a2c8c5b08b9f17ba251c64e82db06ed00f60098007013e000c009810f000e0bec172837101660d447dc808e802706f4008803f002626fc64d8b61173e2f744a385c2802700fc04f8011007e000c009805706460b7c01e8fb9011600ac1bd409f8cbe2f5a009c011007e000c059802b00260162045c1d70d5e015c191403f802219d417f81bd007e2d645648a71169a1cdc16d8e56807f1cec3a2888b112e1ff441380fd03f61c54876837f080900ae3099235059e1eaa008c5650007000c01f80111bfe200c36e8d3f03b601341d1922d0055013636180c505da) (ReplayFast.packedGroup 6 0x15942b38723065606aa005c0070a3a02cc00183071bfa002c4e98185085a008c1088041045e0b6403183fb02e50106915856500063bfc0cf8567059202fc8ce850f1541002e00385650a3a02cc00183071bfa008c108800b045e00361fd8041009e159c0d5400b800e159400183071bfa18a43158613033e159c174850d03aa0f5c21680650a6a0a3a003c003060e002c0038daf02ae0e6482381eb022a0d1c11b817c800f002c001800d000e0c7c025839f060e04bc43991890482016c78f820b07420a146ff81eb205a17942d980df0ef1001e0068873000600341838007100642740068007001604dc09783a9001204f2003c00b000600341cf8007047614cc83c40078006002c006830700b604bc02a805906fa01741428199114e01c40034059826e34fc36181bb0a6e08648c64007871a3aa40038f8101760fb402c828880ab01543b640598e6a06f40ff806d00b22b7454582a1178a08840b38eca80e304bc037c6bf05d501760058003060e00341c18d4915ee01742b88dfa80bb1afc29f857100a601942fc908880b704dc097878b0d6e0e6c1224013801205f2006c003001604dc09783070a66004c7e7800c8027004c9004021803e0084311401380060c1c00585330e6204dc09780090f89002e00180132076002a006c00905c5002e006852f0a62002c00481f480170034395800b00b615e428f805d0a46061c0018eff03fe004c17d80710fee162c03780970cd6109c5e8405d8dba0172038c00d00b6147c009800b00e202d40018eff0a46061c0564071a40a0b4c456405b8006016c1838891001a14bc2b88d3f0579016e0018071001a002c42883070ae220bc02d82bc80e3002c009857b029e004c005857b0006037c0068851004611a429085310a4615c414782b50e4602fc03885348017008c0068003060e03042bc85210a5e14c4291800b0452088c0fa8d3f046240b40408087017e02c42898d1e8017003406085230a6214bc28f85210af2008c0018eff060e002c05b808b095a4802045c38d037a061c2bc81ff1d8e11b47549201073e3c7c8c480ab06fa0e843a9828d001201bc0f780bb07da1cd41448da700da022c00a82ef15162f5c31d844109d1002e004800a818302d421240b7816a003439580131246480205ac00d0046089c1168009117102be3958307031a0b4411d40ad85f601bc7c083ed0cd6025a054c76b22be02aa045c7351f020e3402c806d177e2a2c5eb8bb917b608145e2406d92ce0f6a02ac457068d00360018307001a41e48378339015100c606190c0801b022c2bc801300063bfc1838023205602b403e8543012a1d8c837800d0b0a01546f580310dde0a7c36e80af055640f46ab844a80631da43b58031074240b42f24055800640ac2bc806d060e1cc40098eff00aa414431182310156008405782ab207a112c11f80b480ab187c02a80af055640f422584c30f1e02d61ae8d56815f205421f844a8157136c1a3400d800602b42a1876300fa008c815808b00da3bfc117800d008202bc48b82fb015502be00182d9060e018c0829200815b000c011902b011615e40368eff0a76206c1fa822f1a7e0994055c1ff00de3ba41b0866b128d022e0368003060e123c1e7808b004502a63b580a389da457a045d02b009e08bc47a91e480db000c18387310c2e241c036915f00ff461c3b5406d80060c1c036857907e60c9403e8183000641bc18387310c26053c448822d120e3bfc03f9019017e0314063828f0de200c203fc2fb03fe01bc0c780ad04be077c774406d80060c1c39880230c56123a009c0030026411c1cc807f00da1db203fc003060e004c1cc906f038a0d1c4e4815680cf01bc03380b5161619ac5de8c4e80cf022c649401380060c1c192820d04fa000c1838013064a083411480851172004c0018307064a1cc41358661052a22440c8920080bf386409440318ed607540b6401380060c1c00981570732411c08a834701e2006630c829301cd004e3d08003060e004c3958023041a39d43f780d50031008e0018eff22b5004e398821906d5000e00181350025000e0118003061200c429285d91ab2017c1b6817f061236bc1a88067205e46542b182071225017e0018023006217646ac852500fe09b41848daf06a246540708563040e05f2018c0030612017c1d7803080bf004c03f805f014314f469f405f8006004c03f826d01420d44817822b0145004e00191950046004c1a840458ab61942018c4c70eb1008e00183090062008c1c78c351e3225341ff80308047000c018802311ea017a011c003061200c4810838f00fe008c14d8295077e073c6a48ce91299008e03f800300620e3c444802309be01143da40238062000c03f888906124084136802301450286184903f10221e1a03fc0030062017e1c780c08063000c1848daf0062017c7f4817b0b620db410787b7124a14ac7bc908f0d2a239426a405f814200c42d68d3f00fe088c02f800306a24654051c0a324010286018805f0e2201fa02fc03100060c246d7807f045608b402f904102fe231405085af0d8a11741f585808143000c1848daf006201fc115805f208205fc462800720ea028405586bf015102b615f8ac4815733a401840a984560bec11680af02c616b48d48121063e03d41ab81ff139a079c79440a180fe08ac00180310906)))) (q (q (ReplayFast.packedGroup 6 0x5451a8a27146228bc5198a151416024402b4015802a2cb45f18be1204a2f7a009c2630a7e0c44192400783fe01a421582790cca091c0038ad91aa10046000857306a1003e2778768801b16b428f88d30545001e1d28312800b0b1c180400380060c1c0038005002200346d79047207605dc007866904da0b8a007c39901a60222006c0110006001c00985bd001a42f480a88cc801b001c0098fa3000a000c1838345001a003c0958131121e00640958307044600bc23883d9221900660d385470586355c29c87fa801f004c003800d014a1b2400183450b7a00448ad8d7d0362088c0e48203018a0274080811d1b9602e4253400d800e004c7d18003000a0c1c00c8b49001e0034098882b005e243c11b801b0592007a00dc003000a08dc73089870c95003600c800500060d1400380131f4600348ad40198006001c1838019000e04d40018345000e004c2de8011060e456c0e580330e4a018401a8047074244c41a340138022000c003801b002616c469f8023003a03247278029029600ea011c0130036001c09a8003068a0014003906f22b601cc114813d0c320fda009c01b000a0824011801b002200140018007004a00a41a4839300264612014c085217a1d8c27940258046000c0038307000a006c09a85bb002e16140fc80ee8047006c00880050006008c4018dff0742179406688c08047001c773801b0056088c114822b043e00440018345000a001c18390dd026a16ec0fa82e311720f7c1e784010e6205c430c8e1108720584011864f06721dc42df80668047006c015822b000a000c1838229044622e400381350b7607d41e78401088e0b8c0b88107068a09fc0c586ed0dde13b406d80dd0136115403d8024804300c418082a88037000c0038307003600663c880170e21003e00188cd000a001c183800f025614a400c915a803f43bc15e401b8006001c18381350b761e4400b8725001500460028003000e0c1c09188ab002236bc1cc9047027240ec45b876b05ae05dc3738213028619a4171401180060c1c0088fef005608a411182c50022001c0028851000622ac0918ee709650046019800510a2000c4558123000e004400d8725003e020c0c484f107e1007e2db87b7209e08bc00f80da8037000c0038f2b000a0c1c1908325025604c400d8281027a008a00dc003000e048c183832502560014019801110a222ac425904f0012036a008c039005100160018007060e00141cc9047207605dc0a080aa800b00440538004802300143b98006800b00140158003000e0c1c01f839f1e3e0104095831f067e0d0c8c483a12456004400d82231a7e09f40d480e90f3600848b2401b8082001c0018307002200ac01f839f1e3e0c7c0959189068604c42a987b08023000c183802b007e0e7c78f8041063e0cfc1c98007026204ac115801b017e46740084041800e00ac01f8033008223bc3924041800e16ec0198007005600fc69f8711001500fe0199200806b0624708401b863e089c1158307059215148c485fd003500ce00b80068037006c05740058056000c0038307000a36bc823903b02ae09cc0bb8471022d00160158007000a3e8c5c786db0b621da40c88e7701a1009609d828b0066017c0494005800e000c01580052401002e0268061008e086a002c035060e447411582270d72184c91a88cd0016249418b8731004a04ac08c8347023a07741d08e110b7a001201ac3071e561e7c35e86b90e4a00d4098831f22621ec41a18553231100d609185b7006a013442585cd0d3e1bac09240398e4a16dc09a871100c2212c047402b800e000c014c3070f21008e34f8805124a111410e4019920e1ec2005c6b9246a0ae2003c003060e001c0058399208e40ec00c88030eda05042ec808c8033002c0018daf208e001c1838019022603e481d904707320c1c0a08023068d0066001800b000e222481d8307208e0e6401483470282006410682cb007209da014d0470047360c2ec8e3a80270c1c25a8de500761574276400b8006008c014800b046e001c1838b49002500a60118003060e001c005906f06721dac3b6854f09d9008e0038003060e002c011803f1bfe00a418f8557068500a6011802b000e002c01f86dd103a37fc00185d911ae3f0c1148223060e2d2401480bf10e63db40b4403f800e008c0158039845600e2015c023000e000c005803f1bfe1b74015872b0c221ec4025804f0e56150c3b1816a807f008c003800b001b000c1838dfd095e14742b287b1026e0032015c0452305008e001800700160c1c6fe861d1692004c011400b8016001c00183071bfa147410b80a300fd002e0038003060e002c015803f063e0d0c0a3851d0142010201fc007007e159c0d0403f801604bc037802b807e00aa020c0090a8900ae005800700060c1c020804b063e0cfc1a1811b0aae154c0a38559046a1ec42a285650ace01ac0158054808348040058041000e000c1838dfd0166159409781370ace116c3e2891500ab37ec29a851502050106900802b000d00a601480551241002e0038003060e37f4059800b20de22441928055008234fc439922b1bfa08442b2851d0ace02a429d872300a60f5c19d80650ac6143c3b382f5036d01060018007060e37f419282110aca159c020900f0b721b247cd847080ab10b40a3818507420d1a020c3251122) (ReplayFast.packedGroup 4 0x15cc19a82b102ea00340248303005900360d984dd0059001e0008351000e37ec03a804311120314061807d074615cc583400780020d4400b800f0022001c00e8889004a21cc8f6913b02ca003400d4025803a222400380010022005c03e8873003d008e38083c8803f44ec00d401d800e005c29e8533213215f200dc01d0f99001e0008351002207fc00d8017001e008c444802500ca14ec2988d3f1c62007c36082150e1a1c1477c873121260be48fd90f508861a444b08006803f00940328889000207fc8f68dbf02ca00340ea809f000f0264003801e804b107413387630c89008e18d853f0ef6019200ec0311ed900566fd881500ea00544448325018603ec2d891488037003c0294017801e014c33b86650ce23232009c195003d003e009800e802b2054525807480272434579876a801f006c00a80130f56005c18f90d321e226bc8ef800e802f004c3d5801b002a056c00b85f90bfe1da445d84c9001d005e342822b045a000400b89dd03fe15fc28688fb056600740ca8a0b003f1994507401d83fe006200dcdfb0e46010c342401580020d44237801300ca15cc00a401982aa04ec77482550496054c68a4015802e005418f8050802b000401e81930f56056c4ee807d0d0a11cc856821f045a089c18c828f1d8e22e408f816103aa)) (q (ReplayFast.packedGroup 3 0x1d8c0098979000a0bec016864700190016007835f0009004e3b18076802300dc0718324801f2d5c3b5876d0dce3b5c0104005855a0aa407b8004801b1dac416876880171cc419b90648013002418f831b000e373c09b8408800f00240008351001e005c003831f001a3e8c47785bb17b21c9403e85730372002a006c007063e0c640008351002e003c00681c50ef621cc8a78053000215cc0ff88730e46125c032807900460064009400d800e0c7c18c8017001e00041a8800d009e0f3c129400d8ef61c8c000887300fa15cc029801f00c9001e0008351002e001c7d1801501ca04d447785bb0f22373c88987651112) (q (ReplayFast.packedGroup 2 0x41a88007000a002c30d83190012009c4174009801200041a88007000a002c39586110a861d8c04a85730e46014c03b858280170c641d6800b02a212ec06c882e800b00240028011000d001600083510012001c192872f0e5a038c00283cb03ca419406c838a800b038c05e830b0ae62224000807d04a2) (ReplayFast.packedGroup 1 0x10aea000a000c0030e8e0d2c2b4800106a2001c002800b0e56184430d8009009e100447a87b08013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32870 : (runProg 6 (evenMask 217) (s32870,get4 s32870 0) p32870).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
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
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 23] [57] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 27] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h20 h28 h52 h64 h76 h84 h90 h94 h106 h108 h123 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s32870 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z808,Z4704,Z808,Z808⟩,⟨Z1761,Z5682,Z1761,Z1761⟩,⟨(R u108 Z2493 108),Z6959,(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3830,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,Z4983,Z1077,Z1077⟩,⟨Z1945,Z5840,Z1945,Z1945⟩,⟨Z2738,Z7177,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z368 71),Z4096,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1233 u84 84),Z5282,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2071,Z6736,Z2071,Z2071⟩,⟨Z2914,(R Z7343 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z646,Z4464,Z646,Z646⟩,⟨Z1555,Z5557,Z1555,Z1555⟩,⟨Z2313,Z6830,Z2313,Z2313⟩,⟨Z3335,Z7615,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3616,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z877 20),(R Z4814 u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1817,Z5702,Z1817,Z1817⟩,⟨(R u121 Z2551 121),Z7016,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z290,Z3875,Z290,Z290⟩,⟨Z1115,Z5008,Z1115,Z1115⟩,⟨Z1969,Z5977,Z1969,Z1969⟩,⟨Z2772,Z7215,Z2772,Z2772⟩⟩,⟨⟨Z440,Z4224,Z440,Z440⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5308,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6757,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2944 57),Z7418,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z680,Z4506,Z680,Z680⟩,⟨(R u127 Z1598 127),Z5587,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u62 Z2356 62),Z6856,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3384,Z7699,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z969,(R Z4851 u76 76),Z969,Z969⟩,⟨(R u108 Z1853 108),Z5740,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2651,(R Z7058 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z319 71),(R Z3998 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),Z5049,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1997 7),(R Z6253 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2812 126),(R Z7254 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z514,Z4344,Z514,Z514⟩,⟨(R Z1390 u123 123),Z5462,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u106 Z2180 106),Z6782,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3034 57),Z7490,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4608,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5626,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2402,Z6892,Z2402,Z2402⟩,⟨Z3439,Z7776,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3764,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,(R Z4901 u76 76),Z1044,Z1044⟩,⟨Z1905,Z5812,Z1905,Z1905⟩,⟨(R u52 Z2674 52),Z7107,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4042 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1197,Z5249,Z1197,Z1197⟩,⟨Z2041,Z6685,Z2041,Z2041⟩,⟨Z2858,Z7308,Z2858,Z2858⟩⟩,⟨⟨Z599,Z4396,Z599,Z599⟩,⟨Z1485,Z5506,Z1485,Z1485⟩,⟨Z2233,Z6806,Z2233,Z2233⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7568 u28 28),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z771,Z4660,Z771,Z771⟩,⟨Z1718,Z5655,Z1718,Z1718⟩,⟨(R u127 Z2444 127),Z6921,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3593,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),Z4724,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1787,Z5687,Z1787,Z1787⟩,⟨Z2507,Z6964,Z2507,Z2507⟩⟩,⟨⟨Z247,Z3854,Z247,Z247⟩,⟨Z1086,Z4988,Z1086,Z1086⟩,⟨Z1952,Z5850,Z1952,Z1952⟩,⟨Z2744,Z7183,Z2744,Z2744⟩⟩,⟨⟨(R u1 Z389 1),Z4108,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5290,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2075,Z6741,Z2075,Z2075⟩,⟨(R Z2928 u128 128),Z7364,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z651,Z4482,Z651,Z651⟩,⟨(R Z1578 u63 63),Z5569,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2320,Z6834,Z2320,Z2320⟩,⟨Z3351,(R Z7633 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z907 90),(R Z4832 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1822,Z5723,Z1822,Z1822⟩,⟨Z2593,Z7037,Z2593,Z2593⟩⟩,⟨⟨Z295,Z3879,Z295,Z295⟩,⟨(R Z1124 u94 94),Z5030,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1974,Z6041,Z1974,Z1974⟩,⟨(R u62 Z2781 62),Z7220,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R (R Z465 u26 26) u42 42),Z4240,(R (R Z465 u26 26) u42 42),(R (R Z465 u26 26) u42 42)⟩,⟨Z1341,Z5431,Z1341,Z1341⟩,⟨(R u121 Z2125 121),Z6763,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2948 57),(R Z7434 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z696,Z4528,Z696,Z696⟩,⟨(R (R Z1628 u28 28) u64 64),Z5592,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u62 Z2368 62),Z6862,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3390,Z7720,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3737,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z976 20),(R Z4874 u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u108 Z1862 108),Z5745,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2660 u116 116) u123 123),Z7070,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4014 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),Z5219,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2013 71),Z6425,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z2818 126),Z7278,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z540 u76 76),Z4354,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u90 Z1421 90),Z5485,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2207,Z6787,Z2207,Z2207⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7496,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z733 71),Z4616,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),Z5635,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2427 u63 63),Z6896,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3446,Z7818,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3801,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1051,Z4931,Z1051,Z1051⟩,⟨Z1920,Z5821,Z1920,Z1920⟩,⟨(R u52 Z2678 52),Z7139,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u7 Z340 7),Z4064,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1206,Z5253,Z1206,Z1206⟩,⟨Z2048,Z6716,Z2048,Z2048⟩,⟨(R u127 Z2865 127),Z7314,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z620,Z4412,Z620,Z620⟩,⟨(R (R Z1496 u94 94) u125 125),Z5519,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6810,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z7579,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z779,Z4674,Z779,Z779⟩,⟨(R u106 Z1743 106),Z5659,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2463,Z6925,Z2463,Z2463⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3606,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z847 65),(R Z4747 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1797,Z5691,Z1797,Z1797⟩,⟨(R u121 Z2535 121),Z6974,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z267,Z3861,Z267,Z267⟩,⟨Z1101,Z4994,Z1101,Z1101⟩,⟨Z1956,Z5857,Z1956,Z1956⟩,⟨Z2757,Z7191,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z415 65),Z4116,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),Z5298,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2079,Z6748,Z2079,Z2079⟩,⟨(R u57 Z2935 57),Z7387,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z655,Z4490,Z655,Z655⟩,⟨Z1585,Z5574,Z1585,Z1585⟩,⟨Z2336,(R Z6841 u28 28),Z2336,Z2336⟩,⟨Z3359,Z7638,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z919 20),(R Z4840 u76 76),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u52 Z1830 52),Z5729,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R (R Z2608 u116 116) u122 122),Z7042,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z302 7),(R Z3974 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1132 7),Z5037,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1981 7),Z6179,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2789 62),Z7239,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u90 Z483 90),Z4318,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R Z1364 u28 28),Z5446,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6767,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z7446 u28 28),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R Z703 u94 94),Z4548,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5596,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 Z2384 126),Z6868,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3422,(R Z7743 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z87,Z3752,Z87,Z87⟩,⟨(R u52 (R u20 Z983 20) 52),(R Z4883 u76 76),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨Z1877,Z5793,Z1877,Z1877⟩,⟨(R Z2665 u123 123),Z7075,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4026 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),Z5229,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2021 71),Z6469,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2837,Z7296,Z2837,Z2837⟩⟩,⟨⟨Z545,Z4362,Z545,Z545⟩,⟨(R (R Z1445 u76 76) u84 84),Z5495,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u108 Z2217 108),Z6794,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u62 Z3182 62),Z7506,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z742 71),Z4636,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),Z5641,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u127 Z2433 127),(R Z6907 u28 28),(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3452⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3808,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1062,Z4963,Z1062,Z1062⟩,⟨Z1924,Z5826,Z1924,Z1924⟩,⟨(R u52 (R u20 Z2682 20) 52),Z7155,(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩⟩,⟨⟨(R u7 Z344 7),Z4074,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1222,Z5260,Z1222,Z1222⟩,⟨Z2058,(R Z6721 u28 28),Z2058,Z2058⟩,⟨Z2874,Z7325,Z2874,Z2874⟩⟩,⟨⟨Z626,Z4442,Z626,Z626⟩,⟨(R u62 Z1504 62),Z5525,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6815,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z7590 u28 28),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z794,Z4683,Z794,Z794⟩,⟨Z1750,Z5673,Z1750,Z1750⟩,⟨(R (R Z2480 u44 44) u64 64),Z6937,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3611,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z854 65),(R Z4781 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1813,Z5696,Z1813,Z1813⟩,⟨(R u121 Z2544 121),Z6986,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z271,Z3866,Z271,Z271⟩,⟨Z1108,Z4998,Z1108,Z1108⟩,⟨Z1962,Z5864,Z1962,Z1962⟩,⟨(R Z2767 u125 125),Z7202,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u65 Z428 65),Z4208,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u90 Z1316 90),Z5303,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2083,Z6753,Z2083,Z2083⟩,⟨(R u57 Z2939 57),Z7412,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z676,Z4500,Z676,Z676⟩,⟨(R u127 Z1592 127),Z5579,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2346 u125 125),(R Z6847 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3376,Z7667,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3677,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z964 u84 84),(R Z4844 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 Z1846 108),Z5735,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2613,Z7050,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z314 7),(R Z3990 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1143 7),Z5043,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1990 7),(R Z6195 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2803 126),(R Z7249 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z493,Z4334,Z493,Z493⟩,⟨Z1372,Z5450,Z1372,Z1372⟩,⟨(R u106 Z2171 106),Z6773,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z3021 57),Z7468,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4598,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1649,Z5606,Z1649,Z1649⟩,⟨(R u126 (R u106 Z2391 106) 126),Z6875,(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,⟨Z3428,(R Z7751 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3759,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1025,(R Z4891 u76 76),Z1025,Z1025⟩,⟨Z1898,Z5803,Z1898,Z1898⟩,⟨(R u52 (R u20 Z2670 20) 52),Z7095,(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4034 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u20 Z1187 20),Z5242,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2031,Z6531,Z2031,Z2031⟩,⟨Z2852,Z7300,Z2852,Z2852⟩⟩,⟨⟨Z557,Z4376,Z557,Z557⟩,⟨Z1469,Z5500,Z1469,Z1469⟩,⟨(R u108 Z2224 108),Z6799,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u62 Z3190 62),(R Z7525 u28 28),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u71 Z749 71),Z4650,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),Z5647,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u127 Z2439 127),Z6917,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3458⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3824,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1073,Z4976,Z1073,Z1073⟩,⟨Z1931,Z5833,Z1931,Z1931⟩,⟨(R u52 (R u20 Z2686 20) 52),Z7173,(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩⟩,⟨⟨(R u71 Z364 71),Z4088,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1229 u84 84),Z5265,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2064,Z6725,Z2064,Z2064⟩,⟨(R u52 Z2897 52),(R Z7333 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z632,Z4452,Z632,Z632⟩,⟨(R u62 Z1516 62),Z5529,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u108 (R Z2293 u76 76) 108),Z6820,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z3321,Z7605,Z3321,Z3321⟩⟩,⟨⟨Z804,Z4696,Z804,Z804⟩,⟨(R u106 Z1755 106),Z5677,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u108 Z2485 108),Z6947,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3579,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z809 u76 76),Z4712,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1765,Z5683,Z1765,Z1765⟩,⟨Z2495,Z6960,Z2495,Z2495⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3833,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,Z4985,Z1079,Z1079⟩,⟨Z1948,Z5841,Z1948,Z1948⟩,⟨Z2740,(R Z7178 u28 28),Z2740,Z2740⟩⟩,⟨⟨(R u71 Z369 71),Z4098,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1234 u84 84),Z5283,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2072,Z6737,Z2072,Z2072⟩,⟨Z2920,Z7344,Z2920,Z2920⟩⟩,⟨⟨Z647,Z4470,Z647,Z647⟩,⟨Z1556,Z5562,Z1556,Z1556⟩,⟨Z2316,Z6831,Z2316,Z2316⟩,⟨Z3337,Z7618,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3617,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 Z895 90),(R Z4822 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1818,Z5703,Z1818,Z1818⟩,⟨Z2556,Z7022,Z2556,Z2556⟩⟩,⟨⟨Z291,Z3876,Z291,Z291⟩,⟨Z1118,Z5009,Z1118,Z1118⟩,⟨Z1971,Z6001,Z1971,Z1971⟩,⟨(R u62 Z2774 62),Z7216,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z441,Z4228,Z441,Z441⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5310,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6758,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2945 57),Z7423,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z689,Z4507,Z689,Z689⟩,⟨Z1600,Z5589,Z1600,Z1600⟩,⟨(R u62 Z2358 62),Z6857,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3385,Z7706,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z971 20),(R Z4853 u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u108 Z1855 108),Z5741,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2652,Z7059,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z320 71),(R Z4002 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),Z5052,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2007 71),Z6269,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2813 126),Z7259,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z515,Z4348,Z515,Z515⟩,⟨(R Z1391 u123 123),Z5476,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z6783 u28 28),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨Z3071,(R Z7491 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z722 7),Z4610,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,Z5629,Z1659,Z1659⟩,⟨Z2403,Z6893,Z2403,Z2403⟩,⟨Z3441,Z7782,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3775,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,Z4923,Z1046,Z1046⟩,⟨Z1908,Z5814,Z1908,Z1908⟩,⟨(R u52 (R u20 Z2675 20) 52),Z7112,(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4044 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u20 Z1199 20),Z5250,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2042,Z6713,Z2042,Z2042⟩,⟨(R u127 Z2859 127),Z7309,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z602,Z4400,Z602,Z602⟩,⟨Z1487,Z5509,Z1487,Z1487⟩,⟨(R Z2241 u123 123),Z6807,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u126 Z3207 126),Z7569,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z774,Z4662,Z774,Z774⟩,⟨Z1724,Z5656,Z1724,Z1724⟩,⟨(R u127 Z2446 127),(R Z6922 u28 28),(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3594,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z840 65),(R Z4739 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,Z5688,Z1788,Z1788⟩,⟨(R u57 Z2509 57),Z6965,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z263,Z3858,Z263,Z263⟩,⟨Z1088,Z4989,Z1088,Z1088⟩,⟨Z1953,Z5853,Z1953,Z1953⟩,⟨Z2748,Z7188,Z2748,Z2748⟩⟩,⟨⟨(R u1 Z392 1),Z4110,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5292,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2076,Z6742,Z2076,Z2076⟩,⟨(R (R Z2929 u116 116) u128 128),Z7365,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z652,Z4484,Z652,Z652⟩,⟨(R Z1579 u63 63),Z5570,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2325,Z6836,Z2325,Z2325⟩,⟨Z3352,Z7634,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3644,Z35,Z35⟩,⟨(R u90 Z908 90),(R Z4834 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u52 Z1824 52),Z5726,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2596,Z7038,Z2596,Z2596⟩⟩,⟨⟨Z296,Z3881,Z296,Z296⟩,⟨(R Z1126 u94 94),Z5033,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1975,Z6043,Z1975,Z1975⟩,⟨(R u62 Z2783 62),Z7221,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u90 Z472 90),Z4244,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1355,Z5441,Z1355,Z1355⟩,⟨(R u121 Z2126 121),Z6764,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2961 121),Z7438,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z699 u94 94),Z4532,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5593,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u126 Z2377 126),Z6863,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3412,(R Z7733 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3738,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u52 (R u20 Z977 20) 52),(R Z4877 u76 76),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨(R Z1867 u116 116),Z5747,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z2661 u116 116) u123 123),Z7071,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4018 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),Z5220,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2016 71),Z6427,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2821,Z7293,Z2821,Z2821⟩⟩,⟨⟨(R Z541 u76 76),Z4356,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u90 Z1424 90),Z5486,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2212 u44 44),Z6788,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7498,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z736 71),Z4624,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1689 65),Z5636,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2428,Z6901,Z2428,Z2428⟩,⟨Z3447,Z7820,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z163,Z3803,Z163,Z163⟩,⟨Z1053,Z4934,Z1053,Z1053⟩,⟨Z1921,Z5823,Z1921,Z1921⟩,⟨(R u52 (R u20 Z2679 20) 52),Z7146,(R u52 (R u20 Z2679 20) 52),(R u52 (R u20 Z2679 20) 52)⟩⟩,⟨⟨(R u7 Z341 7),Z4068,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1210,Z5254,Z1210,Z1210⟩,⟨Z2052,Z6718,Z2052,Z2052⟩,⟨(R u127 Z2866 127),Z7320,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z621,Z4416,Z621,Z621⟩,⟨(R (R Z1497 u94 94) u125 125),Z5521,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u108 Z2273 108),Z6811,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z7582,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z780,Z4676,Z780,Z780⟩,⟨Z1744,Z5660,Z1744,Z1744⟩,⟨(R (R Z2475 u44 44) u64 64),Z6926,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3608,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),(R Z4749 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1799,Z5693,Z1799,Z1799⟩,⟨(R u121 Z2538 121),Z6976,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z268,Z3862,Z268,Z268⟩,⟨Z1102,Z4995,Z1102,Z1102⟩,⟨Z1957,Z5858,Z1957,Z1957⟩,⟨Z2758,(R Z7192 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u65 Z418 65),Z4196,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),Z5299,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2080,Z6749,Z2080,Z2080⟩,⟨(R u57 Z2936 57),Z7398,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z657,Z4492,Z657,Z657⟩,⟨(R u127 Z1586 127),Z5575,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2342 u125 125),(R Z6842 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3372,(R Z7646 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z926 20),(R Z4841 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u52 Z1834 52),Z5730,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7043 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z304 7),(R Z3976 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),Z5039,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1984 7),Z6183,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2790 62),Z7242,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u106 Z484 106),Z4322,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R Z1365 u28 28),Z5447,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6769 u28 28),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7447 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z704 u94 94),Z4590,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1637,Z5600,Z1637,Z1637⟩,⟨(R u126 (R u106 Z2386 106) 126),Z6869,(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,⟨Z3424,(R Z7745 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z88,Z3753,Z88,Z88⟩,⟨(R u52 (R u20 Z986 20) 52),(R Z4884 u76 76),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨Z1879,Z5796,Z1879,Z1879⟩,⟨(R u52 Z2667 52),Z7076,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4028 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),Z5232,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2022 71),(R Z6493 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2848,(R Z7297 u28 28),Z2848,Z2848⟩⟩,⟨⟨Z547,Z4364,Z547,Z547⟩,⟨Z1447,Z5496,Z1447,Z1447⟩,⟨(R u108 Z2219 108),Z6795,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u62 Z3183 62),(R Z7512 u28 28),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u71 Z745 71),Z4640,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),Z5643,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 Z2435 127),Z6909,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3454⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3809,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1067,Z4964,Z1067,Z1067⟩,⟨Z1925,Z5828,Z1925,Z1925⟩,⟨(R u52 Z2683 52),Z7158,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u71 Z361 71),Z4076,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1223,Z5262,Z1223,Z1223⟩,⟨Z2059,Z6722,Z2059,Z2059⟩,⟨Z2878,Z7326,Z2878,Z2878⟩⟩,⟨⟨Z628,Z4446,Z628,Z628⟩,⟨(R u62 Z1509 62),Z5526,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6817,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3318,(R Z7591 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z798,Z4684,Z798,Z798⟩,⟨(R u106 Z1752 106),Z5674,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u108 Z2481 108),Z6938,(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),(R Z4782 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1814,Z5698,Z1814,Z1814⟩,⟨(R u121 Z2547 121),(R Z6995 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z287,Z3868,Z287,Z287⟩,⟨Z1109,Z4999,Z1109,Z1109⟩,⟨Z1963,Z5866,Z1963,Z1963⟩,⟨(R Z2769 u125 125),Z7203,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u65 Z430 65),Z4210,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 Z1317 90),Z5304,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u57 Z2095 57),(R Z6754 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2940 57),(R Z7413 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z677,Z4502,Z677,Z677⟩,⟨(R u127 Z1594 127),Z5581,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2347 u125 125),Z6849,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3378,Z7673,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3689,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z966 u84 84),(R Z4845 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1848,Z5736,Z1848,Z1848⟩,⟨(R u52 Z2619 52),Z7053,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u7 Z316 7),(R Z3992 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),Z5044,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1992 7),Z6213,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2806 126),(R Z7250 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z494,Z4338,Z494,Z494⟩,⟨Z1373,Z5451,Z1373,Z1373⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6779,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u57 Z3022 57),Z7474,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z714 7),Z4600,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5619,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u126 (R u106 Z2393 106) 126),Z6884,(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩,⟨Z3433,(R Z7754 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3760,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,(R Z4892 u76 76),Z1032,Z1032⟩,⟨Z1899,Z5804,Z1899,Z1899⟩,⟨(R u52 Z2671 52),Z7096,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4036 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u20 Z1193 20),Z5244,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2032,(R Z6539 u28 28),Z2032,Z2032⟩,⟨(R u127 Z2853 127),Z7301,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4380,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1470,Z5501,Z1470,Z1470⟩,⟨Z2226,Z6800,Z2226,Z2226⟩,⟨(R u62 Z3191 62),Z7533,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z751 71),Z4652,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),Z5648,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2440,Z6918,Z2440,Z2440⟩,Z3469⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3825,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1074,Z4977,Z1074,Z1074⟩,⟨Z1934,Z5835,Z1934,Z1934⟩,⟨Z2719,Z7174,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z365 71),Z4090,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1230 u84 84),Z5266,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2067,Z6726,Z2067,Z2067⟩,⟨(R Z2902 u64 64),Z7334,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z635,Z4458,Z635,Z635⟩,⟨(R u62 Z1520 62),Z5530,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2295,Z6822,Z2295,Z2295⟩,⟨Z3322,Z7606,Z3322,Z3322⟩⟩,⟨⟨(R Z805 u76 76),Z4698,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u106 Z1756 106),Z5678,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u108 Z2487 108),Z6948,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3589,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z810 u76 76),Z4716,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1773,Z5684,Z1773,Z1773⟩,⟨(R u108 Z2498 108),(R Z6961 u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3837,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,Z4986,Z1082,Z1082⟩,⟨Z1949,Z5845,Z1949,Z1949⟩,⟨Z2741,Z7179,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z370 71),Z4100,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1248 57),Z5286,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2073,(R Z6738 u28 28),Z2073,Z2073⟩,⟨(R (R Z2925 u116 116) u128 128),Z7347,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z649,Z4472,Z649,Z649⟩,⟨Z1574,Z5564,Z1574,Z1574⟩,⟨Z2318,Z6832,Z2318,Z2318⟩,⟨Z3339,Z7620,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3618,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z897,(R Z4824 u76 76),Z897,Z897⟩,⟨Z1819,Z5705,Z1819,Z1819⟩,⟨Z2560,Z7024,Z2560,Z2560⟩⟩,⟨⟨Z293,Z3877,Z293,Z293⟩,⟨Z1121,Z5010,Z1121,Z1121⟩,⟨Z1972,Z6005,Z1972,Z1972⟩,⟨(R u62 Z2777 62),(R Z7217 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z461 u26 26),Z4232,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5419,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u121 Z2121 121),Z6759,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2946 57),(R Z7424 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z691,Z4508,Z691,Z691⟩,⟨Z1606,Z5590,Z1606,Z1606⟩,⟨(R u62 Z2362 62),Z6858,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3386,Z7712,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z973 20),(R Z4855 u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1857,Z5743,Z1857,Z1857⟩,⟨Z2655,Z7061,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z321 71),(R Z4006 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),Z5054,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2010 71),(R Z6309 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z2815 126),Z7266,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z519,Z4350,Z519,Z519⟩,⟨(R Z1392 u123 123),Z5478,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2189,Z6785,Z2189,Z2189⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7494,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4612,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),Z5630,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2405,Z6894,Z2405,Z2405⟩,⟨Z3443,Z7786,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z141,Z3780,Z141,Z141⟩,⟨Z1047,Z4924,Z1047,Z1047⟩,⟨Z1914,Z5817,Z1914,Z1914⟩,⟨(R u52 (R u20 Z2676 20) 52),Z7122,(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩⟩,⟨⟨(R u7 Z338 7),Z4056,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u20 Z1200 20),Z5251,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2044,Z6714,Z2044,Z2044⟩,⟨(R u127 Z2860 127),(R Z7310 u28 28),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z605,Z4404,Z605,Z605⟩,⟨Z1490,Z5516,Z1490,Z1490⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z6808 u28 28),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7572,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z775,Z4666,Z775,Z775⟩,⟨(R u106 Z1740 106),Z5657,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2449,Z6923,Z2449,Z2449⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z843 65),(R Z4745 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1791,Z5689,Z1791,Z1791⟩,⟨(R u57 Z2512 57),Z6971,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z265,Z3859,Z265,Z265⟩,⟨Z1098,Z4991,Z1098,Z1098⟩,⟨Z1954,Z5854,Z1954,Z1954⟩,⟨Z2749,Z7189,Z2749,Z2749⟩⟩,⟨⟨(R u1 Z398 1),Z4112,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5295,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2077,Z6743,Z2077,Z2077⟩,⟨(R (R Z2930 u116 116) u128 128),Z7383,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z653,Z4486,Z653,Z653⟩,⟨Z1580,Z5572,Z1580,Z1580⟩,⟨Z2332,(R Z6839 u28 28),Z2332,Z2332⟩,⟨Z3353,Z7636,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3645,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z910 90),(R Z4836 u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1825,Z5727,Z1825,Z1825⟩,⟨Z2605,Z7040,Z2605,Z2605⟩⟩,⟨⟨Z297,Z3898,Z297,Z297⟩,⟨(R Z1127 u94 94),Z5034,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1976,Z6173,Z1976,Z1976⟩,⟨(R u62 Z2786 62),Z7224,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u106 Z473 106),Z4248,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1358,Z5443,Z1358,Z1358⟩,⟨(R u121 Z2128 121),Z6765,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2962 121),(R Z7444 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z701 u94 94),Z4540,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1630 u64 64),Z5594,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u126 (R u106 Z2380 106) 126),Z6864,(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,⟨Z3413,(R Z7735 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3739,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u52 (R u20 Z980 20) 52),(R Z4880 u76 76),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨Z1871,Z5748,Z1871,Z1871⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z7072 u28 28),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4020 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),Z5222,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2018 71),Z6429,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2825,Z7294,Z2825,Z2825⟩⟩,⟨⟨(R Z543 u76 76),Z4358,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1427,Z5491,Z1427,Z1427⟩,⟨Z2215,Z6790,Z2215,Z2215⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7501,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z739 71),Z4628,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),Z5638,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 Z2430 127),Z6902,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3449,Z7822,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3805,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1054,Z4935,Z1054,Z1054⟩,⟨Z1922,Z5824,Z1922,Z1922⟩,⟨(R u52 Z2680 52),Z7147,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u7 Z342 7),Z4070,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1212,Z5255,Z1212,Z1212⟩,⟨Z2053,Z6719,Z2053,Z2053⟩,⟨(R u127 Z2868 127),(R Z7322 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z623,Z4422,Z623,Z623⟩,⟨(R (R Z1498 u94 94) u125 125),Z5523,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u108 Z2274 108),Z6812,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z7585,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z787,Z4680,Z787,Z787⟩,⟨(R u106 Z1746 106),Z5661,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R Z2477 u44 44) u64 64),Z6934,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3609,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z851 65),(R Z4772 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1802,Z5694,Z1802,Z1802⟩,⟨(R u121 Z2541 121),(R Z6982 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z269,Z3863,Z269,Z269⟩,⟨Z1103,Z4996,Z1103,Z1103⟩,⟨Z1960,Z5860,Z1960,Z1960⟩,⟨Z2764,Z7196,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z424 65),Z4200,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),Z5300,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2081,Z6751,Z2081,Z2081⟩,⟨(R u57 Z2937 57),Z7399,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z663,Z4494,Z663,Z663⟩,⟨(R u127 Z1588 127),Z5577,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2344 u125 125),(R Z6843 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3373,Z7654,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3670,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z943,(R Z4842 u76 76),Z943,Z943⟩,⟨(R u52 Z1837 52),Z5732,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z2611 u122 122),Z7044,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 Z305 7),(R Z3982 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1137 7),Z5040,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1986 7),Z6189,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2792 62),Z7245,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u106 (R u90 Z485 90) 106),Z4326,(R u106 (R u90 Z485 90) 106),(R u106 (R u90 Z485 90) 106)⟩,⟨Z1369,Z5448,Z1369,Z1369⟩,⟨(R u106 Z2167 106),Z6770,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7455,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z705,Z4592,Z705,Z705⟩,⟨Z1638,Z5602,Z1638,Z1638⟩,⟨(R u126 Z2388 126),Z6871,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3425,(R Z7748 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3756,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u52 (R u20 Z989 20) 52),(R Z4887 u76 76),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨Z1893,Z5800,Z1893,Z1893⟩,⟨(R u52 Z2668 52),Z7079,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4030 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),Z5233,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2023 71),Z6497,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2849 u63 63),Z7298,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z548,Z4372,Z548,Z548⟩,⟨Z1461,Z5497,Z1461,Z1461⟩,⟨(R u108 Z2220 108),(R Z6796 u28 28),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u62 Z3188 62),Z7513,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u71 Z746 71),Z4642,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),Z5644,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u127 Z2437 127),Z6911,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3455⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3821,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1070,Z4966,Z1070,Z1070⟩,⟨Z1927,Z5830,Z1927,Z1927⟩,⟨(R u52 (R u20 Z2684 20) 52),Z7160,(R u52 (R u20 Z2684 20) 52),(R u52 (R u20 Z2684 20) 52)⟩⟩,⟨⟨(R u71 Z362 71),Z4080,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1224,Z5263,Z1224,Z1224⟩,⟨Z2061,Z6723,Z2061,Z2061⟩,⟨(R u52 Z2884 52),Z7327,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨Z629,Z4448,Z629,Z629⟩,⟨(R u62 Z1510 62),Z5527,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6818,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3319,Z7598,Z3319,Z3319⟩⟩,⟨⟨Z799,Z4686,Z799,Z799⟩,⟨(R u106 Z1753 106),Z5675,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2482,Z6939,Z2482,Z2482⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z859,(R Z4801 u76 76),Z859,Z859⟩,⟨Z1815,Z5699,Z1815,Z1815⟩,⟨(R u121 Z2548 121),Z7003,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z288,Z3873,Z288,Z288⟩,⟨Z1112,Z5000,Z1112,Z1112⟩,⟨Z1965,Z5869,Z1965,Z1965⟩,⟨(R Z2770 u125 125),Z7204,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u65 Z431 65),Z4212,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 Z1322 90),Z5305,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6755,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2941 57),Z7416,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z678,Z4504,Z678,Z678⟩,⟨(R u127 Z1595 127),Z5582,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2348,Z6850,Z2348,Z2348⟩,⟨Z3380,(R Z7691 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3691,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z967 u84 84),(R Z4846 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 Z1849 108),Z5738,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u52 Z2620 52),Z7055,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u7 Z317 7),(R Z3994 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),Z5045,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1995 7),Z6215,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2807 126),(R Z7251 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z500,Z4340,Z500,Z500⟩,⟨Z1378,Z5452,Z1378,Z1378⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6780,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u57 Z3032 57),Z7476,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z716 7),Z4602,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5621,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u126 Z2394 126),Z6889,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3434,(R Z7756 u28 28),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3762,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1038,(R Z4896 u76 76),Z1038,Z1038⟩,⟨Z1902,Z5805,Z1902,Z1902⟩,⟨(R u52 Z2672 52),Z7100,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z334,(R Z4038 u76 76),Z334,Z334⟩,⟨(R u20 Z1194 20),Z5245,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2035,Z6577,Z2035,Z2035⟩,⟨(R u127 Z2856 127),Z7306,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4386,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1472,Z5503,Z1472,Z1472⟩,⟨Z2228,Z6801,Z2228,Z2228⟩,⟨(R u62 Z3192 62),Z7549,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z758,Z4654,Z758,Z758⟩,⟨Z1706,Z5650,Z1706,Z1706⟩,⟨(R u127 Z2441 127),Z6919,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3470⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3827,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1075,Z4979,Z1075,Z1075⟩,⟨Z1937,Z5838,Z1937,Z1937⟩,⟨Z2729,Z7175,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z366 71),Z4092,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1231 u84 84),Z5279,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2068,Z6731,Z2068,Z2068⟩,⟨Z2907,Z7337,Z2907,Z2907⟩⟩,⟨⟨Z641,Z4460,Z641,Z641⟩,⟨Z1553,Z5539,Z1553,Z1553⟩,⟨Z2304,Z6823,Z2304,Z2304⟩,⟨Z3326,Z7612,Z3326,Z3326⟩⟩,⟨⟨(R Z806 u76 76),Z4700,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1757,Z5680,Z1757,Z1757⟩,⟨Z2489,Z6950,Z2489,Z2489⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3591,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),Z4722,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1777,Z5685,Z1777,Z1777⟩,⟨(R Z2504 u128 128),Z6962,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3841,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1084,Z4987,Z1084,Z1084⟩,⟨Z1951,Z5848,Z1951,Z1951⟩,⟨Z2743,Z7182,Z2743,Z2743⟩⟩,⟨⟨Z387,Z4104,Z387,Z387⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5289,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2074,Z6740,Z2074,Z2074⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7356 u28 28),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z650,Z4478,Z650,Z650⟩,⟨(R Z1577 u63 63),Z5568,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2319,Z6833,Z2319,Z2319⟩,⟨Z3341,Z7622,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3619,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u90 Z899 90),(R Z4826 u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u52 Z1821 52),Z5719,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2585,Z7026,Z2585,Z2585⟩⟩,⟨⟨Z294,Z3878,Z294,Z294⟩,⟨(R Z1123 u94 94),Z5027,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1973,Z6007,Z1973,Z1973⟩,⟨(R u62 Z2780 62),Z7218,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R Z462 u42 42),Z4236,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5429,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u121 Z2123 121),Z6761,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2947 57),Z7428,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z693,Z4524,Z693,Z693⟩,⟨Z1614,Z5591,Z1614,Z1614⟩,⟨(R u62 Z2364 62),Z6860,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3388,Z7718,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u52 (R u20 Z974 20) 52),(R Z4857 u76 76),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨(R u108 Z1859 108),Z5744,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2658,Z7062,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z322 71),(R Z4008 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),Z5210,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2012 71),(R Z6311 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z2816 126),Z7267,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z535,Z4352,Z535,Z535⟩,⟨(R Z1393 u123 123),Z5479,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2204,Z6786,Z2204,Z2204⟩,⟨(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),Z7495,(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z725 7),Z4614,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),Z5632,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2412,Z6895,Z2412,Z2412⟩,⟨Z3445,Z7798,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3782,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1049,Z4925,Z1049,Z1049⟩,⟨Z1919,Z5818,Z1919,Z1919⟩,⟨(R u52 Z2677 52),(R Z7131 u28 28),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 Z339 7),Z4062,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u20 Z1201 20),Z5252,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2047,Z6715,Z2047,Z2047⟩,⟨(R u127 Z2862 127),Z7311,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z609,Z4408,Z609,Z609⟩,⟨(R (R Z1495 u94 94) u125 125),Z5518,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6809,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u127 Z3257 127),(R Z7578 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z777,Z4668,Z777,Z777⟩,⟨Z1741,Z5658,Z1741,Z1741⟩,⟨Z2454,Z6924,Z2454,Z2454⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z845 65),(R Z4746 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1794,Z5690,Z1794,Z1794⟩,⟨(R u57 Z2518 57),(R Z6972 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z266,Z3860,Z266,Z266⟩,⟨Z1100,Z4993,Z1100,Z1100⟩,⟨Z1955,Z5855,Z1955,Z1955⟩,⟨Z2755,Z7190,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z405 1),Z4114,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1274 121),Z5296,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2078,Z6745,Z2078,Z2078⟩,⟨(R u57 Z2933 57),Z7385,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z654,Z4488,Z654,Z654⟩,⟨(R u127 Z1583 127),Z5573,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2334,(R Z6840 u28 28),Z2334,Z2334⟩,⟨Z3355,Z7637,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3647,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z913 u84 84),(R Z4838 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u52 Z1828 52),Z5728,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R Z2607 u116 116) u122 122),Z7041,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨Z298,Z3966,Z298,Z298⟩,⟨(R Z1128 u94 94),Z5036,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1977,Z6175,Z1977,Z1977⟩,⟨(R u62 Z2787 62),Z7232,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),Z4316,(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨(R Z1363 u28 28),Z5445,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6766,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u121 Z2963 121),(R Z7445 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z702 u94 94),Z4544,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5595,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 Z2382 126),Z6866,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3415,(R Z7741 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3741,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z982 20),(R Z4881 u76 76),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1874,Z5750,Z1874,Z1874⟩,⟨(R (R Z2664 u116 116) u123 123),Z7073,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4022 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),Z5223,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2019 71),Z6449,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2826,Z7295,Z2826,Z2826⟩⟩,⟨⟨(R Z544 u76 76),Z4360,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u90 Z1433 90),Z5492,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u108 Z2216 108),Z6793,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u62 Z3181 62),Z7503,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z740 71),Z4632,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),Z5640,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2431,Z6905,Z2431,Z2431⟩,⟨Z3451,Z7834,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3806,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1058,Z4954,Z1058,Z1058⟩,⟨Z1923,Z5825,Z1923,Z1923⟩,⟨(R u52 (R u20 Z2681 20) 52),Z7153,(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩⟩,⟨⟨(R u7 Z343 7),Z4072,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1217,Z5256,Z1217,Z1217⟩,⟨Z2055,Z6720,Z2055,Z2055⟩,⟨(R u127 Z2869 127),Z7323,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z625,Z4434,Z625,Z625⟩,⟨(R Z1499 u125 125),Z5524,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u108 Z2276 108),Z6813,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7589 u28 28),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z788,Z4682,Z788,Z788⟩,⟨(R u106 Z1749 106),Z5672,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6936 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3610,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z853 65),(R Z4776 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1805,Z5695,Z1805,Z1805⟩,⟨(R u121 Z2542 121),Z6983,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z270,Z3864,Z270,Z270⟩,⟨Z1105,Z4997,Z1105,Z1105⟩,⟨Z1961,Z5863,Z1961,Z1961⟩,⟨(R Z2766 u125 125),Z7199,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u65 Z427 65),Z4206,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),Z5301,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2082,Z6752,Z2082,Z2082⟩,⟨(R u57 Z2938 57),Z7405,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z675,Z4496,Z675,Z675⟩,⟨(R u127 Z1589 127),Z5578,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2345 u125 125),(R Z6845 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3375,Z7661,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3675,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z958,(R Z4843 u76 76),Z958,Z958⟩,⟨Z1845,Z5733,Z1845,Z1845⟩,⟨(R (R Z2612 u116 116) u122 122),Z7047,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z306 7),(R Z3984 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),Z5042,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1987 7),(R Z6193 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2800 126),(R Z7248 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u106 (R u90 Z486 90) 106),Z4328,(R u106 (R u90 Z486 90) 106),(R u106 (R u90 Z486 90) 106)⟩,⟨Z1370,Z5449,Z1370,Z1370⟩,⟨(R u106 Z2169 106),Z6772,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z3020 57),Z7462,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4594,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1640,Z5604,Z1640,Z1640⟩,⟨(R u126 Z2390 126),Z6873,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3427,(R Z7749 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3758,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,(R Z4889 u76 76),Z1023,Z1023⟩,⟨Z1897,Z5802,Z1897,Z1897⟩,⟨(R u52 Z2669 52),Z7089,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4032 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,Z5235,Z1182,Z1182⟩,⟨Z2030,Z6513,Z2030,Z2030⟩,⟨(R Z2851 u63 63),Z7299,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z551,Z4374,Z551,Z551⟩,⟨Z1464,Z5499,Z1464,Z1464⟩,⟨(R u108 Z2222 108),Z6798,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u62 Z3189 62),Z7516,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u71 Z748 71),Z4644,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),Z5645,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2438,Z6912,Z2438,Z2438⟩,Z3456⟩⟩,⟨⟨⟨Z194,Z3823,Z194,Z194⟩,⟨Z1072,Z4967,Z1072,Z1072⟩,⟨Z1928,Z5832,Z1928,Z1928⟩,⟨(R u52 (R u20 Z2685 20) 52),Z7162,(R u52 (R u20 Z2685 20) 52),(R u52 (R u20 Z2685 20) 52)⟩⟩,⟨⟨(R u71 Z363 71),Z4086,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1228,Z5264,Z1228,Z1228⟩,⟨Z2062,Z6724,Z2062,Z2062⟩,⟨(R u52 Z2890 52),Z7332,(R u52 Z2890 52),(R u52 Z2890 52)⟩⟩,⟨⟨Z631,Z4450,Z631,Z631⟩,⟨(R u62 Z1515 62),Z5528,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u108 Z2285 108),(R Z6819 u28 28),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3320,Z7599,Z3320,Z3320⟩⟩,⟨⟨Z800,Z4688,Z800,Z800⟩,⟨Z1754,Z5676,Z1754,Z1754⟩,⟨Z2484,Z6940,Z2484,Z2484⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3615,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z864,(R Z4811 u76 76),Z864,Z864⟩,⟨Z1816,Z5700,Z1816,Z1816⟩,⟨(R u121 Z2550 121),Z7009,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z289,Z3874,Z289,Z289⟩,⟨Z1114,Z5006,Z1114,Z1114⟩,⟨Z1966,Z5963,Z1966,Z1966⟩,⟨(R Z2771 u125 125),Z7209,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z436,Z4220,Z436,Z436⟩,⟨(R u90 Z1328 90),Z5307,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6756,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2942 57),Z7417,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z679,Z4505,Z679,Z679⟩,⟨(R u127 Z1597 127),Z5584,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u62 Z2351 62),Z6851,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3382,Z7698,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3696,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z968 u84 84),(R Z4847 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1851,Z5739,Z1851,Z1851⟩,⟨(R u52 Z2623 52),Z7056,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u71 Z318 71),(R Z3996 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),Z5048,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1996 7),Z6245,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2809 126),(R Z7252 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z503,Z4342,Z503,Z503⟩,⟨(R Z1389 u123 123),Z5458,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6781,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u57 Z3033 57),Z7489,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4604,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5623,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2401,(R Z6891 u28 28),Z2401,Z2401⟩,⟨Z3437,Z7770,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3763,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1041,(R Z4899 u76 76),Z1041,Z1041⟩,⟨Z1903,Z5809,Z1903,Z1903⟩,⟨(R u52 (R u20 Z2673 20) 52),Z7101,(R u52 (R u20 Z2673 20) 52),(R u52 (R u20 Z2673 20) 52)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4040 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u20 Z1195 20),Z5247,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2038,Z6633,Z2038,Z2038⟩,⟨Z2857,Z7307,Z2857,Z2857⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4392,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1484,Z5504,Z1484,Z1484⟩,⟨Z2230,Z6803,Z2230,Z2230⟩,⟨(R u62 Z3193 62),Z7567,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z770,Z4656,Z770,Z770⟩,⟨Z1712,Z5654,Z1712,Z1712⟩,⟨(R u127 Z2443 127),Z6920,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3471⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3829,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,Z4980,Z1076,Z1076⟩,⟨Z1940,Z5839,Z1940,Z1940⟩,⟨Z2735,Z7176,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z367 71),Z4094,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1232,Z5281,Z1232,Z1232⟩,⟨Z2070,Z6735,Z2070,Z2070⟩,⟨Z2908,Z7338,Z2908,Z2908⟩⟩,⟨⟨Z644,Z4462,Z644,Z644⟩,⟨Z1554,Z5540,Z1554,Z1554⟩,⟨Z2310,(R Z6829 u28 28),Z2310,Z2310⟩,⟨Z3333,Z7613,Z3333,Z3333⟩⟩,⟨⟨(R Z807 u76 76),Z4702,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u106 Z1758 106),Z5681,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u108 Z2491 108),Z6953,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3574⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32870 ok32870)
