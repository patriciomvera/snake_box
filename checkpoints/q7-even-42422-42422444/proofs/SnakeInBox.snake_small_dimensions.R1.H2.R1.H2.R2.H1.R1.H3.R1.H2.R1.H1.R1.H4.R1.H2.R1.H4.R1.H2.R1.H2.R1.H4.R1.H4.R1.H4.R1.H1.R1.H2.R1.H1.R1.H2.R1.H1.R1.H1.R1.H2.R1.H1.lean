import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s31269 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125359358771296) (lf 155653) (lf 155653)) (node (lf 22542605918217) (lf 9150593984532266614870) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921925) (lf 8560262109091584475156) (lf 44535388921925) (lf 44535388921925)) (lf 1085497268139327664)) (node (node (lf 1216014783430770704) (lf 8264952085320225423400) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 1062946280693858444) (lf 1130493676490096662) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430134419) (lf 891820483057057854) (lf 14430134419) (lf 14430134419)) (lf 3211529)) (node (node (lf 118209782145171) (lf 7822239241346715402292) (lf 118209782145171) (lf 118209782145171)) (node (lf 1482805) (lf 1130517867088445482) (lf 1482805) (lf 1482805)) (lf 140202833862871) (lf 3514795)) (node (node (lf 1008894837821505680) (lf 8265105217603160948794) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15235326147) (lf 6051225685288554807304) (lf 15235326147) (lf 15235326147)) (lf 66527500738601) (lf 1409068))) (node (node (node (lf 1409359877) (lf 94568469331996) (lf 1409359877) (lf 1409359877)) (node (lf 7046766601) (lf 1130484879457419272) (lf 7046766601) (lf 7046766601)) (node (lf 1062962225558880396) (lf 999883785980330010) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1859763)) (node (node (lf 3288604689) (lf 8412580081105698816040) (lf 3288604689) (lf 3288604689)) (node (lf 16040452263) (lf 1130496975293464602) (lf 16040452263) (lf 16040452263)) (node (lf 119311441748167) (lf 8781695121958818873412) (lf 119311441748167) (lf 119311441748167)) (lf 3277079)) (node (node (lf 102265051635858) (lf 131953475846196) (lf 102265051635858) (lf 102265051635858)) (node (lf 135252212596886) (lf 138002265882686) (lf 135252212596886) (lf 135252212596886)) (lf 123710025113761) (lf 3482023)) (node (node (lf 15235113123) (lf 116561118134336) (lf 15235113123) (lf 15235113123)) (node (lf 125908377247941) (lf 7453232278088559411208) (lf 125908377247941) (lf 125908377247941)) (lf 1117024664621449384) (lf 112162400469046))) (node (node (node (lf 13221798021) (lf 102265050841116) (lf 13221798021) (lf 13221798021)) (node (lf 1044931881915941000) (lf 1130534357481406472) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 16040730831) (lf 8560262117887677497380) (lf 16040730831) (lf 16040730831)) (lf 16712130775)) (node (node (lf 1812127763) (lf 8855464068462118993960) (lf 1812127763) (lf 1812127763)) (node (lf 132503030849705) (lf 1130511269347491872) (lf 132503030849705) (lf 132503030849705)) (lf 66526426882133) (lf 3260715)) (node (node (lf 1302559) (lf 7822338321638029361206) (lf 1302559) (lf 1302559)) (node (lf 1405189058732654632) (lf 1130522267014070342) (lf 1405189058732654632) (lf 1405189058732654632)) (lf 1603336999258325028) (lf 3441023)) (node (node (lf 95119098552453) (lf 8265096220299510841420) (lf 95119098552453) (lf 95119098552453)) (node (lf 117661570228418) (lf 7674728314962298044424) (lf 117661570228418) (lf 117661570228418)) (lf 7584210991) (lf 117660629778496))) (node (node (node (lf 112710479126669) (lf 116558702215196) (lf 112710479126669) (lf 112710479126669)) (node (lf 24741897609229) (lf 1130534357749841932) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353743) (lf 8781695105466144456742) (lf 132506252353743) (lf 132506252353743)) (lf 2056379)) (node (node (lf 117110136283283) (lf 7527136367765052981292) (lf 117110136283283) (lf 117110136283283)) (node (lf 8855301943827497287824) (lf 1130534359360454692) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 136354476007638) (lf 3350935)) (node (node (lf 999887088878043286) (lf 136351656640566) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 96114251522628260181950494) (lf 1130531064717836382) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 15637995687) (lf 100066832859176)) (node (node (lf 30239724216359) (lf 8265105231896812109908) (lf 30239724216359) (lf 30239724216359)) (node (lf 7046995977) (lf 7231799293808627335180) (lf 7046995977) (lf 7046995977)) (lf 1657386792661942320) (lf 1736788)))) (node (node (node (node (lf 548883) (lf 131956697071716) (lf 548883) (lf 548883)) (node (lf 2751782921) (lf 136354475212896) (lf 2751782921) (lf 2751782921)) (node (lf 44535388872717) (lf 7453232285785140805654) (lf 44535388872717) (lf 44535388872717)) (lf 2056437)) (node (node (lf 1433759) (lf 7084369471799921393704) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 137998776123414) (lf 4228259887) (lf 4228259887)) (node (lf 119311307530389) (lf 1044946171204288574) (lf 119311307530389) (lf 119311307530389)) (lf 3178765)) (node (node (lf 117659959222418) (lf 102266661453876) (lf 117659959222418) (lf 117659959222418)) (node (lf 134152566751396) (lf 1130534359763107882) (lf 134152566751396) (lf 134152566751396)) (lf 1144037465621446862) (lf 3457381)) (node (node (lf 1335331) (lf 136351925076026) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 7231862342004387381256) (lf 14161633475) (lf 14161633475)) (lf 7584161833) (lf 105565196386356))) (node (node (node (lf 2483134469) (lf 98966515908636) (lf 2483134469) (lf 2483134469)) (node (lf 97318121824393) (lf 1130493675550572552) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436465223) (lf 7969885240535582031904) (lf 5436465223) (lf 5436465223)) (lf 2007269)) (node (node (lf 10805715085) (lf 7822338313941447966760) (lf 10805715085) (lf 10805715085)) (node (lf 62125695672361) (lf 1130512368456482842) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804250415303) (lf 7969930299621600002122) (lf 135804250415303) (lf 135804250415303)) (lf 3178785)) (node (node (lf 18143888236557) (lf 9150593965840568942644) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362526773) (lf 138004279394366) (lf 4362526773) (lf 4362526773)) (lf 123709957996704) (lf 3424627)) (node (node (lf 55528357437477) (lf 9371900858127027437632) (lf 55528357437477) (lf 55528357437477)) (node (lf 1026937276964839618) (lf 8781397851398063046664) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 199018987208746) (lf 123157516910646))) (node (node (node (lf 92368641532036) (lf 105563585773596) (lf 92368641532036) (lf 92368641532036)) (node (lf 3959808043) (lf 1130491476795719692) (lf 3959808043) (lf 3959808043)) (node (lf 14966972615) (lf 891803990382592038) (lf 14966972615) (lf 14966972615)) (lf 17114783927)) (node (node (lf 12013707411) (lf 98967589650476) (lf 12013707411) (lf 12013707411)) (node (lf 132503030833321) (lf 1130525562998865952) (lf 132503030833321) (lf 132503030833321)) (lf 6510288981) (lf 3178801)) (node (node (lf 2080595991) (lf 8855355989767643299894) (lf 2080595991) (lf 2080595991)) (node (lf 137451504287914) (lf 1130517869235929162) (lf 137451504287914) (lf 137451504287914)) (lf 130307766132901) (lf 100066027552796)) (node (node (lf 125905424130181) (lf 117661435084876) (lf 125905424130181) (lf 125905424130181)) (node (lf 4765294601) (lf 7674737322161552801800) (lf 4765294601) (lf 4765294601)) (lf 16175194319) (lf 131954281152576))) (node (node (node (lf 112711552966797) (lf 131951865233436) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292645) (lf 1130493676355878932) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353681) (lf 7969876238833885413418) (lf 132506252353681) (lf 132506252353681)) (lf 1720444884563640414)) (node (node (lf 117110136283269) (lf 9150449846254446313516) (lf 117110136283269) (lf 117110136283269)) (node (lf 3959857203) (lf 1130511269750145062) (lf 3959857203) (lf 3959857203)) (lf 794653) (lf 3260743)) (node (node (lf 10625756950164884652048) (lf 9371972910223507357750) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 35738356162593) (lf 6124949611188743929864) (lf 35738356162593) (lf 35738356162593)) (lf 16040648871) (lf 117659019165736)) (node (node (lf 1324087980348211239) (lf 136353669906516) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 7047159817) (lf 7231871351402665394188) (lf 7047159817) (lf 7047159817)) (lf 132507192107185) (lf 136353669906516)))) (node (node (node (node (lf 1335429) (lf 6715371533333206204444) (lf 1335429) (lf 1335429)) (node (lf 26940786647049) (lf 139654083887216) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713566560397) (lf 1071939182068744214) (lf 112713566560397) (lf 112713566560397)) (lf 2056439)) (node (node (lf 1187857) (lf 100066832859176) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 1130517865746268182) (lf 4228243495) (lf 4228243495)) (node (lf 1098997070630109332) (lf 7969885260326791331908) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3293453)) (node (node (lf 10404224882845128286226) (lf 9150449850652492824628) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1499191) (lf 1130514568956166192) (lf 1499191) (lf 1499191)) (lf 1144036915261587614) (lf 3457387)) (node (node (lf 11208532131) (lf 9371972912422530613306) (lf 11208532131) (lf 11208532131)) (node (lf 6778560579) (lf 8191093033839028895752) (lf 6778560579) (lf 6778560579)) (lf 15638241449) (lf 1474612))) (node (node (node (lf 10000343173) (lf 7822239228152575868956) (lf 10000343173) (lf 10000343173)) (node (lf 128104984289445) (lf 137997836599304) (lf 128104984289445) (lf 128104984289445)) (node (lf 6375989323) (lf 7453232293481722200100) (lf 6375989323) (lf 6375989323)) (lf 8523817079)) (node (node (lf 11879456905) (lf 8412670153098246389800) (lf 11879456905) (lf 11879456905)) (node (lf 91880723694654925561987088) (lf 1130525562596212762) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9076798002144061571270) (lf 8560262142076933308496) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178789)) (node (node (lf 88521223397525) (lf 8855274924974350483510) (lf 88521223397525) (lf 88521223397525)) (node (lf 8120705079) (lf 1130517868833275972) (lf 8120705079) (lf 8120705079)) (lf 1876195) (lf 3449251)) (node (node (lf 88255274414891845003001860) (lf 123158187999296) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670172895966150788) (lf 8560054936911655288840) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16175177901) (lf 139650191573046))) (node (node (node (lf 11275468937) (lf 9150449837458353291292) (lf 11275468937) (lf 11275468937)) (node (lf 837765199746654370) (lf 1130500272888872972) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1712209) (lf 7674728331454972461094) (lf 1712209) (lf 1712209)) (lf 2039929)) (node (node (lf 14161207443) (lf 7822239236948668891180) (lf 14161207443) (lf 14161207443)) (node (lf 106114751733905) (lf 1130496975964553252) (lf 106114751733905) (lf 106114751733905)) (lf 123709622509781) (lf 3391797)) (node (node (lf 6375596055) (lf 8265096208204882935862) (lf 6375596055) (lf 6375596055)) (node (lf 69823350956091) (lf 1130534361910591562) (lf 69823350956091) (lf 69823350956091)) (lf 9003074085041039229092) (lf 1277980)) (node (node (lf 125906229436549) (lf 136353133035596) (lf 125906229436549) (lf 125906229436549)) (node (lf 7047159879) (lf 8560199052099731406856) (lf 7047159879) (lf 7047159879)) (lf 1144046262788145326) (lf 117661435084876))) (node (node (node (lf 918828892453732493) (lf 9150593952646429409308) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 97318390243469) (lf 137998641905684) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080987069898670224) (lf 7969930282029413957674) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 140204511772894)) (node (node (lf 954862087049461892) (lf 116559775957036) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12148170915) (lf 1130525563401519142) (lf 12148170915) (lf 12148170915)) (lf 1567305452520833052) (lf 3195211)) (node (node (lf 106113677910173) (lf 8265006138411358617658) (lf 106113677910173) (lf 106113677910173)) (node (lf 1581216) (lf 7674476113383164837896) (lf 1581216) (lf 1581216)) (lf 1108013066850189478) (lf 131952670539816)) (node (node (lf 11745435815) (lf 9150593983432754987092) (lf 11745435815) (lf 11745435815)) (node (lf 5167996995) (lf 7969759128750899150860) (lf 5167996995) (lf 5167996995)) (lf 132507057856721) (lf 125358687682646)))) (node (node (node (node (lf 1597603) (lf 92369446043676) (lf 1597603) (lf 1597603)) (node (lf 57727112224777) (lf 9371972933313251541088) (lf 57727112224777) (lf 57727112224777)) (node (lf 130305886822541) (lf 8560172038198548529174) (lf 130305886822541) (lf 130305886822541)) (lf 2056419)) (node (node (lf 5435957261) (lf 7822257249148155150376) (lf 5435957261) (lf 5435957261)) (node (lf 11879702695) (lf 1130534358420930582) (lf 11879702695) (lf 11879702695)) (node (lf 1761367) (lf 8560226106682844512324) (lf 1761367) (lf 1761367)) (lf 3260687)) (node (node (lf 102815008792731) (lf 9150539922645040398388) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638307581975) (lf 1130531061630828592) (lf 34638307581975) (lf 34638307581975)) (lf 53332689952801) (lf 3375473)) (node (node (lf 11476983971) (lf 8412634137495366893632) (lf 11476983971) (lf 11476983971)) (node (lf 6778560517) (lf 6494001586253917896712) (lf 6778560517) (lf 6778560517)) (lf 136905372803301) (lf 136351522422836))) (node (node (node (lf 11074117765) (lf 8412535038512355262492) (lf 11074117765) (lf 11074117765)) (node (lf 1044931881915957412) (lf 1130517864806744072) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7449862223) (lf 7231916400593078714404) (lf 7449862223) (lf 7449862223)) (lf 8523800631)) (node (node (lf 14027202705) (lf 131952670539816) (lf 14027202705) (lf 14027202705)) (node (lf 97318524526761) (lf 1130494776672829472) (lf 97318524526761) (lf 97318524526761)) (lf 9076798002144061472918) (lf 3227943)) (node (node (lf 87971467575444) (lf 8412580088802280210486) (lf 87971467575444) (lf 87971467575444)) (node (lf 8120606761) (lf 1130531062973005892) (lf 8120606761) (lf 8120606761)) (lf 1859747) (lf 3416479)) (node (node (lf 99517413499043) (lf 9150593972437638709312) (lf 99517413499043) (lf 99517413499043)) (node (lf 118211393151171) (lf 936823494652968968) (lf 118211393151171) (lf 118211393151171)) (lf 1080994217999302828) (lf 123157785346106))) (node (node (node (lf 9887652997286160605188) (lf 8265060165114212745244) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 102266259726498) (lf 1130514566540247052) (lf 102266259726498) (lf 102266259726498)) (node (lf 7584096337) (lf 8560199068592405823526) (lf 7584096337) (lf 7584096337)) (lf 136905708437720)) (node (node (lf 1220629) (lf 9371765739143089799212) (lf 1220629) (lf 1220629)) (node (lf 7084346957107568115856) (lf 1130514568150859812) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1117015867454570708) (lf 3391803)) (node (node (lf 14966595743) (lf 117659958689846) (lf 14966595743) (lf 14966595743)) (node (lf 69823216705583) (lf 1130534362313244752) (lf 69823216705583) (lf 69823216705583)) (lf 15638225063) (lf 136349911810076)) (node (node (lf 8412526037914533249156) (lf 9150593979034708475980) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047094341) (lf 8191327221019652587528) (lf 7047094341) (lf 7047094341)) (lf 62129856716849) (lf 131955086458956))) (node (node (node (lf 647185) (lf 94569274638376) (lf 647185) (lf 647185)) (node (lf 792728653582860428) (lf 1130517865612050452) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430150867) (lf 7305793455477668479024) (lf 14430150867) (lf 14430150867)) (lf 3318163)) (node (node (lf 1252047977422446610) (lf 139649520484396) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 12282388627) (lf 138000118300714) (lf 12282388627) (lf 12282388627)) (lf 12913153249393488019486) (lf 3211615)) (node (node (lf 123705863938193) (lf 9371864826031473524794) (lf 123705863938193) (lf 123705863938193)) (node (lf 5033746499) (lf 7305586267904576503816) (lf 5033746499) (lf 5033746499)) (lf 66528037642341) (lf 105564659515436)) (node (node (lf 819750800968704162) (lf 9371972926716181774420) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 13826097355) (lf 7674737324360576057356) (lf 13826097355) (lf 13826097355)) (lf 1085498367919587536) (lf 1867876))))) (node (node (node (node (node (lf 286725) (lf 131956428636256) (lf 286725) (lf 286725)) (node (lf 57727112241189) (lf 9371954913417183887446) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436448843) (lf 693636810148102166) (lf 5436448843) (lf 5436448843)) (lf 974947)) (node (node (lf 1302673) (lf 8855247895680004816936) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 1130494776001740822) (lf 1433647) (lf 1433647)) (node (lf 963886882651390098) (lf 972885277557686334) (lf 963886882651390098) (lf 963886882651390098)) (lf 3227913)) (node (node (lf 118209782210711) (lf 100067638165556) (lf 118209782210711) (lf 118209782210711)) (node (lf 3557072917) (lf 1130522265135022122) (lf 3557072917) (lf 3557072917)) (lf 123710025162911) (lf 3375461)) (node (node (lf 1008911880453079196) (lf 9371909862027747311674) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13624729795) (lf 7674539163777948139528) (lf 13624729795) (lf 13624729795)) (lf 7047258153) (lf 123156845821996))) (node (node (node (lf 2483101701) (lf 6715425576528734748700) (lf 2483101701) (lf 2483101701)) (node (lf 97318121824421) (lf 1130485978969063432) (lf 97318121824421) (lf 97318121824421)) (node (lf 1062963875027648652) (lf 8560172040397571784730) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 1728691)) (node (node (lf 5436088337) (lf 8855301938875533361192) (lf 5436088337) (lf 5436088337)) (node (lf 1071953480082866342) (lf 1130500273828397082) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 119311441748119) (lf 7969930297422576746566) (lf 119311441748119) (lf 119311441748119)) (lf 3293463)) (node (node (lf 102265185853586) (lf 136351522422836) (lf 102265185853586) (lf 102265185853586)) (node (lf 1107986125593821334) (lf 138002668585022) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 123709622460577) (lf 3506545)) (node (node (lf 8338730055520019054755) (lf 8265096213702441074752) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289221) (lf 7674593206973476683784) (lf 117111747289221) (lf 117111747289221)) (lf 7449698347) (lf 116560447045686))) (node (node (node (lf 1122313) (lf 8264979100320919928860) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 1130484879725854732) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 765703200279183398) (lf 13893198023) (lf 13893198023)) (lf 16712130743)) (node (node (lf 5570256915) (lf 9150611973642008690728) (lf 5570256915) (lf 5570256915)) (node (lf 132504104607919) (lf 1130512368859136032) (lf 132504104607919) (lf 132504104607919)) (lf 6510288983) (lf 3391789)) (node (node (lf 2214846491) (lf 112162400469046) (lf 2214846491) (lf 2214846491)) (node (lf 34638576050203) (lf 1130525565549002822) (lf 34638576050203) (lf 34638576050203)) (lf 1603338648727093284) (lf 3473791)) (node (node (lf 125905692598437) (lf 8412670172889455689804) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436399685) (lf 7969876220142187741192) (lf 5436399685) (lf 5436399685)) (lf 8523735119) (lf 1572928))) (node (node (node (lf 112711552868493) (lf 8265096193911231774748) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055082509) (lf 1130485979774369812) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353741) (lf 7969786166841337839658) (lf 132506252353741) (lf 132506252353741)) (lf 2056429)) (node (node (lf 99516339626117) (lf 7822284272944942678060) (lf 99516339626117) (lf 99516339626117)) (node (lf 8855301943827363070096) (lf 1130496976098770982) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 136354476007636) (lf 3547567)) (node (node (lf 1318945) (lf 139650191573046) (lf 1318945) (lf 1318945)) (node (lf 1581121) (lf 1130534363252768862) (lf 1581121) (lf 1581121)) (lf 16040878279) (lf 105564391079976)) (node (node (lf 10846928735012546469922) (lf 123159530176596) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 7047159889) (lf 7453160222693544607756) (lf 7047159889) (lf 7047159889)) (lf 1657386792259289136) (lf 123159530176596)))) (node (node (node (node (lf 548899) (lf 136354743648356) (lf 548899) (lf 548899)) (node (lf 7046766631) (lf 139653010145376) (lf 7046766631) (lf 7046766631)) (node (lf 114912724082885) (lf 8781397859094644441110) (lf 114912724082885) (lf 114912724082885)) (lf 2007267)) (node (node (lf 1695903) (lf 7527091329569755938856) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 1130511268676403222) (lf 3154468903) (lf 3154468903)) (node (lf 117112149942421) (lf 1044953867785797694) (lf 117112149942421) (lf 117112149942421)) (lf 3195149)) (node (node (lf 117659959279767) (lf 7822284277342989189172) (lf 117659959279767) (lf 117659959279767)) (node (lf 134152566751380) (lf 138000520953904) (lf 134152566751380) (lf 134152566751380)) (lf 1008928926440472734) (lf 3506533)) (node (node (lf 2617548835) (lf 139650460008506) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 7305649318299359805448) (lf 15235375299) (lf 15235375299)) (lf 8121032745) (lf 112162266251316))) (node (node (node (lf 4630618117) (lf 6863008536317934354460) (lf 4630618117) (lf 4630618117)) (node (lf 128104984289447) (lf 1130494775062216712) (lf 128104984289447) (lf 128104984289447)) (node (lf 6376005711) (lf 8191327234213792120864) (lf 6376005711) (lf 6376005711)) (lf 2007253)) (node (node (lf 11879456909) (lf 112161460944936) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446957) (lf 1130514567479771162) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311441649815) (lf 8560226109981379395658) (lf 119311441649815) (lf 119311441649815)) (lf 3211553)) (node (node (lf 2214830107) (lf 7084387493895012302902) (lf 2214830107) (lf 2214830107)) (node (lf 3691421737) (lf 138004682096702) (lf 3691421737) (lf 3691421737)) (lf 123709555343520) (lf 3252619)) (node (node (lf 55528894308389) (lf 117660629778496) (lf 55528894308389) (lf 55528894308389)) (node (lf 954875284410613892) (lf 7231889363602151653384) (lf 954875284410613892) (lf 954875284410613892)) (lf 199018181902378) (lf 125356540198966))) (node (node (node (lf 9664798852) (lf 8265006121918684200988) (lf 9664798852) (lf 9664798852)) (node (lf 10994520702001000833058) (lf 1130493675819008012) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 16040714439) (lf 909818389160509478) (lf 16040714439) (lf 16040714439)) (lf 2023639)) (node (node (lf 14161191059) (lf 9371756731943835041836) (lf 14161191059) (lf 14161191059)) (node (lf 106114751766673) (lf 1130531060557086752) (lf 106114751766673) (lf 106114751766673)) (lf 66526963769429) (lf 3211569)) (node (node (lf 4228112411) (lf 9371864823832450269238) (lf 4228112411) (lf 4228112411)) (node (lf 137451504287898) (lf 1130522267282505802) (lf 137451504287898) (lf 137451504287898)) (lf 128108474179749) (lf 102265050841116)) (node (node (lf 99517413499013) (lf 123158993305676) (lf 99517413499013) (lf 99517413499013)) (node (lf 5973352519) (lf 7969885227341442498568) (lf 5973352519) (lf 5973352519)) (lf 16175194287) (lf 136352327729216))) (node (node (node (lf 774704907479523460) (lf 136349911810076) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 97318390292621) (lf 1130494775867523092) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080987069898670284) (lf 8560172049193664806954) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1720444884563640382)) (node (node (lf 810733704834072708) (lf 9371810775139363586092) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3959873587) (lf 1130512369261789222) (lf 3959873587) (lf 3959873587)) (lf 696397) (lf 3408201)) (node (node (lf 87046201075363972919820304) (lf 7527136375461634375738) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4362477601) (lf 630578718783406088) (lf 4362477601) (lf 4362477601)) (lf 1108016365787955398) (lf 1376296)) (node (node (lf 1324087980348203042) (lf 139652204838996) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 12101532535098593296452) (lf 7674593209172499939340) (lf 12101532535098593296452) (lf 12101532535098593296452)) (lf 132507192074449) (lf 139652204838996)))) (node (node (node (node (lf 1597573) (lf 7084306414808068325404) (lf 1597573) (lf 1597573)) (node (lf 57727649128485) (lf 139654620758136) (lf 57727649128485) (lf 57727649128485)) (node (lf 130306155323589) (lf 7305793441184017317910) (lf 130306155323589) (lf 130306155323589)) (lf 2023651)) (node (node (lf 1140957193) (lf 8855256902879259574312) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 1130522263792844822) (lf 7449468967) (lf 7449468967)) (node (lf 9002984002601856041108) (lf 8560181070686570725444) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3162383)) (node (node (lf 1270031589472165906) (lf 112162266251316) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 4228309031) (lf 1130517867491098672) (lf 4228309031) (lf 4228309031)) (lf 1843297) (lf 3539307)) (node (node (lf 11476967587) (lf 7822338327135587500096) (lf 11476967587) (lf 11476967587)) (node (lf 5704884293) (lf 8560027915313891016712) (lf 5704884293) (lf 5704884293)) (lf 16712081641) (lf 123157382692916))) (node (node (node (lf 11074084997) (lf 7896026204447548293148) (lf 11074084997) (lf 11074084997)) (node (lf 128104447385737) (lf 1130511267736879112) (lf 128104447385737) (lf 128104447385737)) (node (lf 7449731147) (lf 8560036937906308562980) (lf 7449731147) (lf 7449731147)) (lf 8121147479)) (node (node (lf 14026940553) (lf 8855392010868080934952) (lf 14026940553) (lf 14026940553)) (node (lf 91882494582086001678942224) (lf 1130531060154433562) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8191327264458147414166) (lf 8781623070961850581072) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195173)) (node (node (lf 88521223397517) (lf 9371783759039157452854) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120623145) (lf 1130522266879852612) (lf 8120623145) (lf 8120623145)) (lf 15369789635) (lf 3473785)) (node (node (lf 95119098552483) (lf 131954281152576) (lf 95119098552483) (lf 95119098552483)) (node (lf 1026937276964839556) (lf 8560081958509419560968) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 15906676941) (lf 116560715481146))) (node (node (node (lf 92368641532036) (lf 9371810766343270563868) (lf 92368641532036) (lf 92368641532036)) (node (lf 95669055742114) (lf 137998105034764) (lf 95669055742114) (lf 95669055742114)) (node (lf 7583965263) (lf 7969876236634862157862) (lf 7583965263) (lf 7583965263)) (lf 8121032793)) (node (node (lf 12013756563) (lf 100067101294636) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607913) (lf 1130500274499485732) (lf 132504104607913) (lf 132504104607913)) (lf 136903762043093) (lf 3424565)) (node (node (lf 6375858207) (lf 8412670160794827784246) (lf 6375858207) (lf 6375858207)) (node (lf 35738356211759) (lf 1130522267685158992) (lf 35738356211759) (lf 35738356211759)) (lf 9003056068993060733092) (lf 123155772080156)) (node (node (lf 6641602578041397330052) (lf 139651667968076) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973270537) (lf 7969930263337716285448) (lf 5973270537) (lf 5973270537)) (lf 1974385) (lf 1671244))) (node (node (node (lf 918828892453707908) (lf 9371954881531346681884) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 130304007577765) (lf 1130511268542185492) (lf 130304007577765) (lf 130304007577765)) (node (lf 1080987069898653840) (lf 8560226092389193351210) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 140204511707358)) (node (node (lf 954862087519248516) (lf 9371900847131911159852) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12148170899) (lf 1130531060959739942) (lf 12148170899) (lf 12148170899)) (lf 1826911) (lf 3342667)) (node (node (lf 123705863954589) (lf 8412580091001303466042) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953452704) (lf 6051207670890045292552) (lf 12953452704) (lf 12953452704)) (lf 1108016365787725990) (lf 136350717116456)) (node (node (lf 12282306727) (lf 9371954912317672259668) (lf 12282306727) (lf 12282306727)) (node (lf 1486230763086635074) (lf 7969786150348663422988) (lf 1486230763086635074) (lf 1486230763086635074)) (lf 132507057856689) (lf 136353804124246)))) (node (node (node (node (lf 106663500726404) (lf 8264898035527627112476) (lf 106663500726404) (lf 106663500726404)) (node (lf 3288670217) (lf 9150666047623862812768) (lf 3288670217) (lf 3288670217)) (node (lf 1062963875027697860) (lf 7674755344256643710998) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 2056403)) (node (node (lf 2214731785) (lf 102265856147496) (lf 2214731785) (lf 2214731785)) (node (lf 16040468655) (lf 1130491477735243802) (lf 16040468655) (lf 16040468655)) (node (lf 52232775720983) (lf 8191327254005001420868) (lf 52232775720983) (lf 52232775720983)) (lf 3293455)) (node (node (lf 102814874558611) (lf 117659824472116) (lf 102814874558611) (lf 102814874558611)) (node (lf 100617327796375) (lf 1130534360165761072) (lf 100617327796375) (lf 100617327796375)) (lf 53332287299617) (lf 3408241)) (node (node (lf 12013854883) (lf 8855355995265201438784) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289283) (lf 747672309095251976) (lf 117111747289283) (lf 117111747289283)) (lf 132506789388457) (lf 139650057355316))) (node (node (node (lf 13221601413) (lf 9150404801462079504412) (lf 13221601413) (lf 13221601413)) (node (lf 8560081976655523119240) (lf 1130522262853320712) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14027448523) (lf 7969786163542802956324) (lf 14027448523) (lf 14027448523)) (lf 7986667575)) (node (node (lf 1204243) (lf 136350717116456) (lf 1204243) (lf 1204243)) (node (lf 106114751783085) (lf 1130496975696117792) (lf 106114751783085) (lf 106114751783085)) (lf 9076798001593970114710) (lf 3260711)) (node (node (lf 87971467575436) (lf 8855301946572114755638) (lf 87971467575436) (lf 87971467575436)) (node (lf 8120705065) (lf 1130534361507938372) (lf 8120705065) (lf 8120705065)) (lf 1876069) (lf 3359103)) (node (node (lf 125905692565667) (lf 9371972915721065496640) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893165251) (lf 972852292208803848) (lf 13893165251) (lf 13893165251)) (lf 1957999) (lf 139650460008506))) (node (node (node (lf 9887797112474236461060) (lf 8412634117704157593628) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1417261) (lf 1130517865075179532) (lf 1417261) (lf 1417261)) (node (lf 6510223377) (lf 7969930279830390702118) (lf 6510223377) (lf 6510223377)) (lf 1121531563521933528)) (node (node (lf 46732801187861) (lf 7084387488397454164012) (lf 46732801187861) (lf 46732801187861)) (node (lf 8855301943827497320616) (lf 1130517866685792292) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 123159866687700) (lf 3473723)) (node (node (lf 10671579287) (lf 9371909859828724056118) (lf 10671579287) (lf 10671579287)) (node (lf 96111964126363120197550110) (lf 1103509466550960216) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 16040927431) (lf 139648446742556)) (node (node (lf 8412526040113757855876) (lf 9371954907919625748556) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436383241) (lf 8560262102494514708488) (lf 5436383241) (lf 5436383241)) (lf 62129454063665) (lf 136353133035596))) (node (node (node (lf 385055) (lf 9150359772062875484200) (lf 385055) (lf 385055)) (node (lf 1062946280693907620) (lf 1130534358286712852) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14295916739) (lf 7969876242132420296752) (lf 14295916739) (lf 14295916739)) (lf 3326211)) (node (node (lf 1252047979033059346) (lf 9371954890327439704108) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 12550824099) (lf 1130511270018580522) (lf 12550824099) (lf 12550824099)) (lf 12913288357932668928030) (lf 3244383)) (node (node (lf 123708011454621) (lf 116560715481146) (lf 123708011454621) (lf 123708011454621)) (node (lf 13356277955) (lf 7453160220494521352200) (lf 13356277955) (lf 13356277955)) (lf 7584161893) (lf 112161729380396)) (node (node (lf 1384489) (lf 9150666041026793046100) (lf 1384489) (lf 1384489)) (node (lf 13691871426) (lf 8560262104693537964044) (lf 13691871426) (lf 13691871426)) (lf 1085498367919587504) (lf 1966192))))) (node (node (node (node (node (lf 548869) (lf 136354475212896) (lf 548869) (lf 548869)) (node (lf 3288670247) (lf 125359358771296) (lf 3288670247) (lf 3288670247)) (node (lf 44535388921869) (lf 8191048005539336503318) (lf 44535388921869) (lf 44535388921869)) (lf 811059)) (node (node (lf 1433745) (lf 9150395800859894513704) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 1130496975025029142) (lf 3288719403) (lf 3288719403)) (node (lf 5704818709) (lf 1044942872669356094) (lf 5704818709) (lf 5704818709)) (lf 3260681)) (node (node (lf 100066162565266) (lf 8855256909476329340980) (lf 100066162565266) (lf 100066162565266)) (node (lf 1387137825643986964) (lf 1130525563669954602) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 140202833862863) (lf 3391845)) (node (node (lf 1008911880453079184) (lf 123157785346106) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14161600707) (lf 6125057697579801018376) (lf 14161600707) (lf 14161600707)) (lf 8121098345) (lf 136350985551916))) (node (node (node (lf 4630585349) (lf 7084360458003596869660) (lf 4630585349) (lf 4630585349)) (node (lf 92919941079177) (lf 1130488177992351752) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695823) (lf 7969786161343779700768) (lf 1695823) (lf 1695823)) (lf 9224480056518695862450)) (node (node (lf 5436219409) (lf 9150449844055423057960) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 137999044558874) (lf 1450033) (lf 1450033)) (node (lf 122610110881991) (lf 8560226107782356140102) (lf 122610110881991) (lf 122610110881991)) (lf 3195163)) (node (node (lf 1286173) (lf 139650057355316) (lf 1286173) (lf 1286173)) (node (lf 135252212498582) (lf 138003205521470) (lf 135252212498582) (lf 135252212498582)) (lf 123709958062288) (lf 3359091)) (node (node (lf 1351717) (lf 8855392024062220468288) (lf 1351717) (lf 1351717)) (node (lf 125907840311429) (lf 7969741112153366380552) (lf 125907840311429) (lf 125907840311429)) (lf 199018987405386) (lf 117659958689846))) (node (node (node (lf 2751602697) (lf 7527136358968959959068) (lf 2751602697) (lf 2751602697)) (node (lf 3154485291) (lf 1130485979237498892) (lf 3154485291) (lf 3154485291)) (node (lf 14966972619) (lf 8560054953404329705510) (lf 14966972619) (lf 14966972619)) (lf 2089207)) (node (node (lf 10134659219) (lf 9150666016837537234984) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766697) (lf 1130514567882424352) (lf 106114751766697) (lf 106114751766697)) (lf 66526963769431) (lf 3440941)) (node (node (lf 2214846487) (lf 8265060179407863906358) (lf 2214846487) (lf 2214846487)) (node (lf 1414164371814629418) (lf 1130531063107223622) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 125909316706469) (lf 92369446043676)) (node (node (lf 99517145063557) (lf 8855392030659290234956) (lf 99517145063557) (lf 99517145063557)) (node (lf 5973270597) (lf 8560172030501967134728) (lf 5973270597) (lf 5973270597)) (lf 13503584177088541343790) (lf 123158187999296))) (node (node (node (lf 95118293049477) (lf 123155772080156) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351106279510458404) (lf 1130488178797658132) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 123709085556881) (lf 1044928579018145834) (lf 123709085556881) (lf 123709085556881)) (lf 16779215084)) (node (node (lf 117108525670533) (lf 105564659515436) (lf 117108525670533) (lf 117108525670533)) (node (lf 1466419) (lf 1130500274633703462) (lf 1466419) (lf 1466419)) (lf 794709) (lf 3162439)) (node (node (lf 53330676293661) (lf 8412724203990356328502) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592305) (lf 1130534363923857512) (lf 4362592305) (lf 4362592305)) (lf 15235342503) (lf 112161460944936)) (node (node (lf 1324083581899038754) (lf 125358553464916) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 5973352457) (lf 7674521151578461880332) (lf 5973352457) (lf 5973352457)) (lf 132507192107241) (lf 125358553464916)))) (node (node (node (node (lf 1161964990027153412) (lf 139653278580836) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 57727112241161) (lf 139653278580836) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306155323595) (lf 909809593067487254) (lf 130306155323595) (lf 130306155323595)) (lf 2007251)) (node (node (lf 1695919) (lf 7822239234749645635624) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 1130512368188047382) (lf 4228243499) (lf 4228243499)) (node (lf 119311307415701) (lf 1071984262045827134) (lf 119311307415701) (lf 119311307415701)) (lf 3244301)) (node (node (lf 963870386419851410) (lf 105565196386356) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1098977826827436180) (lf 1130511270421233712) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1144037465621446814) (lf 3391851)) (node (node (lf 2885984291) (lf 8412724206189379584058) (lf 2885984291) (lf 2885984291)) (node (lf 8338874188302428700867) (lf 7453223270889304653832) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16175145189) (lf 116560312827956))) (node (node (node (lf 4630814725) (lf 7084369465202851627036) (lf 4630814725) (lf 4630814725)) (node (lf 128104447402121) (lf 1130496974085505032) (lf 128104447402121) (lf 128104447402121)) (node (lf 7449747535) (lf 8560262115688654241824) (lf 7449747535) (lf 7449747535)) (lf 2007221)) (node (node (lf 14026940557) (lf 8412634124301227360296) (lf 14026940557) (lf 14026940557)) (node (lf 62125695672337) (lf 1130517866014703642) (lf 62125695672337) (lf 62125695672337)) (node (lf 118211661586583) (lf 8560262138778398425162) (lf 118211661586583) (lf 118211661586583)) (lf 3244321)) (node (node (lf 15944730714125) (lf 102266795671606) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120623157) (lf 1130512371275055172) (lf 8120623157) (lf 8120623157)) (lf 1859683) (lf 3375481)) (node (node (lf 55528894341157) (lf 8265105220901695832128) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026932878448541828) (lf 7674611221371986198536) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16175177957) (lf 131953610063926))) (node (node (node (lf 92368641532036) (lf 8412580074508629049372) (lf 92368641532036) (lf 92368641532036)) (node (lf 102815948431523) (lf 1130494775330652172) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040845519) (lf 1071947978161766438) (lf 16040845519) (lf 16040845519)) (lf 2023607)) (node (node (lf 10403111059) (lf 6863008545114027376684) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607917) (lf 1130534359092019232) (lf 132504104607917) (lf 132504104607917)) (lf 8120901717) (lf 3244337)) (node (node (lf 6375596059) (lf 7896161326730020814902) (lf 6375596059) (lf 6375596059)) (node (lf 137451504222362) (lf 1130525565817438282) (lf 137451504222362) (lf 137451504222362)) (lf 130307497435301) (lf 105563585773596)) (node (node (lf 125906229502117) (lf 125358016593996) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047094343) (lf 8560181037701221892104) (lf 7047094343) (lf 7047094343)) (lf 17114718415) (lf 139650862661696))) (node (node (node (lf 918820095555379332) (lf 139648446742556) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 130304007577771) (lf 1130496974890811412) (lf 130304007577771) (lf 130304007577771)) (node (lf 1008921229322190992) (lf 7674737340853250474026) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1148555360443678942)) (node (node (lf 954848892909928580) (lf 112161729380396) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12282405043) (lf 1130514568285077542) (lf 12282405043) (lf 12282405043)) (lf 696349) (lf 3490121)) (node (node (lf 10625756967207516225552) (lf 7822284280641524072506) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12953452704) (lf 7231754255613330292744) (lf 12953452704) (lf 12953452704)) (lf 1108016365787955366) (lf 123156577386536)) (node (node (lf 100616656707747) (lf 8412724220483030745172) (lf 100616656707747) (lf 100616656707747)) (node (lf 1663051) (lf 7231889365801174908940) (lf 1663051) (lf 1663051)) (lf 132507192074417) (lf 1753174)))) (node (node (node (node (lf 1335443) (lf 7527028272577902870556) (lf 1335443) (lf 1335443)) (node (lf 2751766537) (lf 8855464099248444571744) (lf 2751766537) (lf 2751766537)) (node (lf 114912724033677) (lf 7453367393773962166294) (lf 114912724033677) (lf 114912724033677)) (lf 2023635)) (node (node (lf 2214731789) (lf 9150404808059149271080) (lf 2214731789) (lf 2214731789)) (node (lf 7449600047) (lf 1130525562327777302) (lf 7449600047) (lf 7449600047)) (node (lf 1098995421161226388) (lf 8560199085085080240196) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3211535)) (node (node (lf 1270046982769180699) (lf 116560312827956) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4228309015) (lf 1130522265537675312) (lf 4228309015) (lf 4228309015)) (lf 6510338081) (lf 3285391)) (node (node (lf 12013838499) (lf 112163071557696) (lf 12013838499) (lf 12013838499)) (node (lf 6778626117) (lf 8781388844198808289288) (lf 6778626117) (lf 6778626117)) (lf 16175145129) (lf 125356405981236))) (node (node (node (lf 13221568645) (lf 100066027552796) (lf 13221568645) (lf 13221568645)) (node (lf 128104984289417) (lf 1130512367248523272) (lf 128104984289417) (lf 128104984289417)) (node (lf 6375989319) (lf 8781397866791225835556) (lf 6375989319) (lf 6375989319)) (lf 8121147447)) (node (node (lf 11879587985) (lf 117659019165736) (lf 11879587985) (lf 11879587985)) (node (lf 91882494649641645491191824) (lf 1130534358689366042) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9076798002144061571222) (lf 8560289168072744091736) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162407)) (node (node (lf 86322065875085) (lf 7822284278442500816950) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362510377) (lf 1130525565414785092) (lf 4362510377) (lf 4362510377)) (lf 15369789603) (lf 3187075)) (node (node (lf 99517145063587) (lf 136352327729216) (lf 99517145063587) (lf 99517145063587)) (node (lf 1630279) (lf 882780298319216648) (lf 1630279) (lf 1630279)) (lf 15906676909) (lf 117660227125306))) (node (node (node (lf 1155085) (lf 7822338307344378200092) (lf 1155085) (lf 1155085)) (node (lf 102266259734699) (lf 1130511268005314572) (lf 102266259734699) (lf 102266259734699)) (node (lf 6510223437) (lf 8560172046994641551398) (lf 6510223437) (lf 6510223437)) (lf 1693419988264484952)) (node (node (lf 14161240211) (lf 8264961094718503436332) (lf 14161240211) (lf 14161240211)) (node (lf 132503030800529) (lf 137999715647524) (lf 132503030800529) (lf 132503030800529)) (lf 136904298930391) (lf 3473717)) (node (node (lf 10805829787) (lf 9150539923744552026166) (lf 10805829787) (lf 10805829787)) (node (lf 69823350956087) (lf 1130525566220091472) (lf 69823350956087) (lf 69823350956087)) (lf 9003074083391570215076) (lf 125354795368476)) (node (node (lf 8412526040113757855906) (lf 8412724216084984234060) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7047012361) (lf 8560226073697495678984) (lf 7047012361) (lf 7047012361)) (lf 62129856913489) (lf 123158993305676))) (node (node (node (lf 253969) (lf 7084324435803647606824) (lf 253969) (lf 253969)) (node (lf 130304007577741) (lf 1130512368053829652) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 8560262121186212380714) (lf 1728595) (lf 1728595)) (lf 3187075)) (node (node (lf 1237015) (lf 123156845821996) (lf 1237015) (lf 1237015)) (node (lf 12550856883) (lf 1130534359494672422) (lf 12550856883) (lf 12550856883)) (lf 69825498701911) (lf 3490133)) (node (node (lf 123708011454623) (lf 9371810782835944980538) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953452704) (lf 6272568599774962565128) (lf 12953452704) (lf 12953452704)) (lf 1108016365385072806) (lf 139649252048936)) (node (node (lf 12282290339) (lf 8855464092651374805076) (lf 12282290339) (lf 12282290339)) (node (lf 113813212455107) (lf 7674728317161321299980) (lf 113813212455107) (lf 113813212455107)) (lf 132507057660081) (lf 139652339056726)))) (node (node (node (node (lf 1089541) (lf 9150341751067296202780) (lf 1089541) (lf 1089541)) (node (lf 7046832169) (lf 9150666049822886068324) (lf 7046832169) (lf 7046832169)) (node (lf 936861435992506508) (lf 8560226081394077073430) (lf 936861435992506508) (lf 936861435992506508)) (lf 2056371)) (node (node (lf 3288473609) (lf 7822284270745919422504) (lf 3288473609) (lf 3288473609)) (node (lf 11745452199) (lf 1130493676758532122) (lf 11745452199) (lf 11745452199)) (node (lf 48934106488855) (lf 8560262135479863541828) (lf 48934106488855) (lf 48934106488855)) (lf 3162391)) (node (node (lf 86871888846994) (lf 9371909858729212428340) (lf 86871888846994) (lf 86871888846994)) (node (lf 100617260679318) (lf 138001863180350) (lf 100617260679318) (lf 100617260679318)) (lf 123710025179345) (lf 3441009)) (node (node (lf 15235080355) (lf 9371864829330008408128) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311491) (lf 7231871349203642138632) (lf 125907840311491) (lf 125907840311491)) (lf 136904835899561) (lf 102266795671606))) (node (node (node (lf 11074183301) (lf 9371765730346996776988) (lf 11074183301) (lf 11074183301)) (node (lf 1044928033423917192) (lf 1130525561388253192) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14027448519) (lf 8560172045895129923620) (lf 14027448519) (lf 14027448519)) (lf 17114800375)) (node (node (lf 1543675923) (lf 139649252048936) (lf 1543675923) (lf 1543675923)) (node (lf 132503030849709) (lf 1130500274231050272) (lf 132503030849709) (lf 132503030849709)) (lf 1777753) (lf 3309863)) (node (node (lf 86321998758028) (lf 9150449851752004452406) (lf 86321998758028) (lf 86321998758028)) (node (lf 1405158271735988264) (lf 1130514570432561222) (lf 1405158271735988264) (lf 1405158271735988264)) (lf 1603338648727339076) (lf 3383707)) (node (node (lf 125906229436579) (lf 9150666030031676768320) (lf 125906229436579) (lf 125906229436579)) (node (lf 14430036163) (lf 7305793433487435923464) (lf 14430036163) (lf 14430036163)) (lf 8523751535) (lf 112163071557696))) (node (node (node (lf 9887797121270329483268) (lf 9150503880653881835548) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 26941055131685) (lf 1130525561656688652) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085573325) (lf 8560226090190170095654) (lf 123709085573325) (lf 123709085573325)) (lf 136905574121688)) (node (node (lf 99516339626131) (lf 102266124582956) (lf 99516339626131) (lf 99516339626131)) (node (lf 8855234388183685070992) (lf 1130525563267301412) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1117015867454570708) (lf 3244351)) (node (node (lf 14966579355) (lf 123157516910646) (lf 14966579355) (lf 14966579355)) (node (lf 96114251527134608856825886) (lf 1130531064315183192) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 16040927399) (lf 94569274638376)) (node (node (lf 1368103) (lf 9150666036628746534988) (lf 1368103) (lf 1368103)) (node (lf 7047159877) (lf 8781623031379431981064) (lf 7047159877) (lf 7047159877)) (lf 1657386792662138960) (lf 139651667968076))) (node (node (node (lf 647199) (lf 6715425583125804515368) (lf 647199) (lf 647199)) (node (lf 1062946280693907596) (lf 1130488178931875862) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916691) (lf 7969885249331675054128) (lf 14295916691) (lf 14295916691)) (lf 3482023)) (node (node (lf 1252047979033116695) (lf 9150666019036560490540) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12550824083) (lf 1130512369530224682) (lf 12550824083) (lf 12550824083)) (lf 12913288357382309134366) (lf 3277151)) (node (node (lf 123708011454609) (lf 9371900854828492554298) (lf 123708011454609) (lf 123708011454609)) (node (lf 13624713411) (lf 8559964864919107715080) (lf 13624713411) (lf 13624713411)) (lf 62129454227497) (lf 116559775957036)) (node (node (lf 26940786663461) (lf 136353804124246) (lf 26940786663461) (lf 26940786663461)) (node (lf 13826089154) (lf 7969930269934786052116) (lf 13826089154) (lf 13826089154)) (lf 1085498367919390896) (lf 2031736))))) (node (node (node (node (node (lf 286739) (lf 139653010145376) (lf 286739) (lf 286739)) (node (lf 26940786663433) (lf 131956428636256) (lf 26940786663433) (lf 26940786663433)) (node (lf 42336231399437) (lf 6272640665065582018582) (lf 42336231399437) (lf 42336231399437)) (lf 1666396739890462770)) (node (node (lf 1695889) (lf 6863008542915004121128) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 1130500273559961622) (lf 3288719399) (lf 3288719399)) (node (lf 12544182333624451366932) (lf 972886377069330494) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3293449)) (node (node (lf 117658348609682) (lf 9150404814656219037748) (lf 117658348609682) (lf 117658348609682)) (node (lf 99517816152213) (lf 1130531061228175402) (lf 99517816152213) (lf 99517816152213)) (lf 140202833862815) (lf 3424613)) (node (node (lf 1008911880453062800) (lf 131953878499386) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15235342531) (lf 6272631650169745866760) (lf 15235342531) (lf 15235342531)) (lf 66528037642281) (lf 100067638165556))) (node (node (node (lf 1409392645) (lf 7527082315773431414812) (lf 1409392645) (lf 1409392645)) (node (lf 128104447402149) (lf 1130491476527284232) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436465227) (lf 972865486348337184) (lf 5436465227) (lf 5436465227)) (lf 2040053)) (node (node (lf 9731940489) (lf 9371810772940340330536) (lf 9731940489) (lf 9731940489)) (node (lf 35737416605737) (lf 1130511268944838682) (lf 35737416605737) (lf 35737416605737)) (node (lf 122610110881943) (lf 8560262136579375169606) (lf 122610110881943) (lf 122610110881943)) (lf 3244315)) (node (node (lf 18143888236565) (lf 8412724202890844700724) (lf 18143888236565) (lf 18143888236565)) (node (lf 1107986125593821334) (lf 138003608223806) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 123709958062240) (lf 3391859)) (node (node (lf 55528357404707) (lf 9150539929242110165056) (lf 55528357404707) (lf 55528357404707)) (node (lf 125908377182341) (lf 8560036922513145774088) (lf 125908377182341) (lf 125908377182341)) (lf 199018987405354) (lf 1490998))) (node (node (node (lf 1188972292932182020) (lf 7822284264148849655836) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 3959791659) (lf 1130488178260787212) (lf 3959791659) (lf 3959791659)) (node (lf 16040714443) (lf 8560081975002093977638) (lf 16040714443) (lf 16040714443)) (lf 17114783959)) (node (node (lf 10403094675) (lf 6715425585324827770924) (lf 10403094675) (lf 10403094675)) (node (lf 97318390276241) (lf 1130517866417356832) (lf 97318390276241) (lf 97318390276241)) (lf 8120901719) (lf 3522861)) (node (node (lf 4228128799) (lf 8412634131997808754742) (lf 4228128799) (lf 4228128799)) (node (lf 1414162721943142426) (lf 1130534361642156102) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 130307766132933) (lf 98966515908636)) (node (node (lf 125906229469349) (lf 9371900864724097204300) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047012421) (lf 8781532959386884407304) (lf 7047012421) (lf 7047012421)) (lf 17114734831) (lf 125357211287616))) (node (node (node (lf 112711552835717) (lf 125354795368476) (lf 112711552835717) (lf 112711552835717)) (node (lf 1351106279510409228) (lf 1130491477332590612) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 132505178579089) (lf 7674728333653995716650) (lf 132505178579089) (lf 132505178579089)) (lf 69826438225983)) (node (node (lf 117110136348821) (lf 8412580083304722071596) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691421747) (lf 137999849865254) (lf 3691421747) (lf 3691421747)) (lf 794701) (lf 3227975)) (node (node (lf 10625612834976808796176) (lf 9371954895824997842998) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4362592289) (lf 6051162634893771505672) (lf 4362592289) (lf 4362592289)) (lf 16577847495) (lf 116559507521576)) (node (node (lf 1324087979945549858) (lf 131955623329876) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 7047094281) (lf 7969732107153134878732) (lf 7047094281) (lf 7047094281)) (lf 132507192107217) (lf 131955623329876)))) (node (node (node (node (lf 1204357) (lf 139654620758136) (lf 1204357) (lf 1204357)) (node (lf 3288670245) (lf 136355548954736) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082829) (lf 999881586957074454) (lf 114912724082829) (lf 114912724082829)) (lf 2007219)) (node (node (lf 113261375897744) (lf 7896026211044618059816) (lf 113261375897744) (lf 113261375897744)) (node (lf 7449468971) (lf 1130514567211335702) (lf 7449468971) (lf 7449468971)) (node (lf 1098997070630109380) (lf 7674737355146901635140) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3260685)) (node (node (lf 1269787) (lf 8855301945472603127860) (lf 1269787) (lf 1269787)) (node (lf 134152566636692) (lf 1130512369932877872) (lf 134152566636692) (lf 134152566636692)) (lf 1144037465621381278) (lf 3441003)) (node (node (lf 2886000675) (lf 9371954898024021098554) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 7674584199774221926408) (lf 1613893) (lf 1613893)) (lf 16712016101) (lf 117659824472116))) (node (node (node (lf 9463472261) (lf 7527091322972686172188) (lf 9463472261) (lf 9463472261)) (node (lf 97318121808009) (lf 1130500272620437512) (lf 97318121808009) (lf 97318121808009)) (node (lf 5302214727) (lf 6272640672762163413028) (lf 5302214727) (lf 5302214727)) (lf 2023543)) (node (node (lf 10805715081) (lf 116559507521576) (lf 10805715081) (lf 10805715081)) (node (lf 62126769446953) (lf 1130522264061280282) (lf 62126769446953) (lf 62126769446953)) (node (lf 122609976533143) (lf 8191327260602071187536) (lf 122609976533143) (lf 122609976533143)) (lf 3277089)) (node (node (lf 18143888187405) (lf 8412553067204515938358) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362526761) (lf 1130514570298343492) (lf 4362526761) (lf 4362526761)) (lf 827491) (lf 3408249)) (node (node (lf 88253503491431971867082756) (lf 9371909865326282195008) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026937276495052932) (lf 7969759126551875895304) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16175177933) (lf 136351656640566))) (node (node (node (lf 11275411588) (lf 8855301932278463594524) (lf 11275411588) (lf 11275411588)) (node (lf 102816082649251) (lf 1130496974353940492) (lf 102816082649251) (lf 102816082649251)) (node (lf 8781650092566125297862) (lf 7305793449980110340134) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16577650871)) (node (node (lf 12013723795) (lf 7084369473998944649260) (lf 12013723795) (lf 12013723795)) (node (lf 132503030833297) (lf 1130494776941264932) (lf 132503030833297) (lf 132503030833297)) (lf 8120967257) (lf 3309873)) (node (node (lf 4228112407) (lf 116560447045686) (lf 4228112407) (lf 4228112407)) (node (lf 35738356244535) (lf 1130531063375659082) (lf 35738356244535) (lf 35738356244535)) (lf 9003074085041039229124) (lf 117658213859356)) (node (node (lf 125905692565637) (lf 131955086458956) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436399625) (lf 7674755336560062316552) (lf 5436399625) (lf 5436399625)) (lf 17114718383) (lf 116561923440716))) (node (node (node (lf 918828891648401540) (lf 8412724189696705167388) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 95119232770189) (lf 1130500273425743892) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080978823360118928) (lf 7969885246033140170794) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 140204511772910)) (node (node (lf 954862087519248530) (lf 9371864818334892130348) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12550840499) (lf 1130517866820010022) (lf 12550840499) (lf 12550840499)) (lf 630813) (lf 3162443)) (node (node (lf 10625756967207516209168) (lf 105565599039546) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1581232) (lf 7453115184498247565320) (lf 1581232) (lf 1581232)) (lf 1071984269831225510) (lf 125355600674856)) (node (node (lf 11342766243) (lf 8855446078252865290324) (lf 11342766243) (lf 11342766243)) (node (lf 5302231115) (lf 7674611223571009454092) (lf 5302231115) (lf 5302231115)) (lf 132507191877809) (lf 123159664394326)))) (node (node (node (node (lf 1597587) (lf 7822176177757792567324) (lf 1597587) (lf 1597587)) (node (lf 7046766629) (lf 9150612004428334268512) (lf 7046766629) (lf 7046766629)) (node (lf 130306155323533) (lf 7674728322658879438870) (lf 130306155323533) (lf 130306155323533)) (lf 2023603)) (node (node (lf 3288473613) (lf 9371765736944066543656) (lf 3288473613) (lf 3288473613)) (node (lf 11879702699) (lf 1130531059885998102) (lf 11879702699) (lf 11879702699)) (node (lf 1098997070629994644) (lf 7969930296323065118788) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3244303)) (node (node (lf 1270046982769172498) (lf 8265096207105371308084) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 3691307031) (lf 1130525564072607792) (lf 3691307031) (lf 3691307031)) (lf 53332690018385) (lf 3309935)) (node (node (lf 15235063971) (lf 8265060184905422045248) (lf 15235063971) (lf 15235063971)) (node (lf 6778691653) (lf 6272640657369000624136) (lf 6778691653) (lf 6778691653)) (lf 16712016041) (lf 131953475846196))) (node (node (node (lf 10000375941) (lf 8264961085922410414108) (lf 10000375941) (lf 10000375941)) (node (lf 792726454291169416) (lf 1130514566271811592) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7449731143) (lf 7969759141945038684196) (lf 7449731143) (lf 7449731143)) (lf 8523800663)) (node (node (lf 14027071633) (lf 123156577386536) (lf 14027071633) (lf 14027071633)) (node (lf 91882494649641645491159056) (lf 1130493677161185312) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9076770979996205891734) (lf 8781695132953935151192) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211559)) (node (node (lf 88521223348365) (lf 105565330604086) (lf 88521223348365) (lf 88521223348365)) (node (lf 8120705077) (lf 1103509465208782916) (lf 8120705077) (lf 8120705077)) (lf 1859779) (lf 3219847)) (node (node (lf 125905424130211) (lf 139650862661696) (lf 125905424130211) (lf 125905424130211)) (node (lf 1468220762757849154) (lf 891787497708175368) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 15906480301) (lf 1523770))) (node (node (node (lf 42334217805837) (lf 112160655638556) (lf 42334217805837) (lf 42334217805837)) (node (lf 102266125508770) (lf 1130512367516958732) (lf 102266125508770) (lf 102266125508770)) (node (lf 7583965261) (lf 7674737338654227218470) (lf 7583965261) (lf 7583965261)) (lf 136905708437736)) (node (node (lf 7748434236364146507923) (lf 8412535047308448284716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607889) (lf 1130512369127571492) (lf 132504104607889) (lf 132504104607889)) (lf 136904298930389) (lf 3277113)) (node (node (lf 10805829783) (lf 9371900852629469298742) (lf 10805829783) (lf 10805829783)) (node (lf 69823216705591) (lf 1130531063778312272) (lf 69823216705591) (lf 69823216705591)) (lf 9003074085041038983332) (lf 131951865233436)) (node (node (lf 8412490009117514285188) (lf 8855446073854818779212) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973352517) (lf 8781587002582412951560) (lf 5973352517) (lf 5973352517)) (lf 62129856913457) (lf 125358016593996))) (node (node (node (lf 385041) (lf 7822194198753371848744) (lf 385041) (lf 385041)) (node (lf 130303739076749) (lf 1130514567077117972) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 972874282441359408) (lf 5839167571) (lf 5839167571)) (lf 3195139)) (node (node (lf 1252030385236402194) (lf 136350985551916) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 12282388643) (lf 1130500274902138922) (lf 12282388643) (lf 12282388643)) (lf 69825364418639) (lf 3178845)) (node (node (lf 106113677893777) (lf 112162668904506) (lf 106113677893777) (lf 106113677893777)) (node (lf 1597507) (lf 7231799291609604079624) (lf 1597507) (lf 1597507)) (lf 1908841) (lf 98967589650476)) (node (node (lf 12282355879) (lf 9150611997831264501844) (lf 12282355879) (lf 12282355879)) (node (lf 113263389532354) (lf 8560172032700990390284) (lf 113263389532354) (lf 113263389532354)) (lf 132506789224625) (lf 1835104)))) (node (node (node (node (lf 872488965) (lf 6715389547731715719196) (lf 872488965) (lf 872488965)) (node (lf 57727649128457) (lf 1130480481410842632) (lf 57727649128457) (lf 57727649128457)) (node (lf 1062963875027697804) (lf 8560262110191096102934) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1859795)) (node (node (lf 5435957257) (lf 8265006128515753967656) (lf 5435957257) (lf 5435957257)) (node (lf 16040452267) (lf 1130494776270176282) (lf 16040452267) (lf 16040452267)) (node (lf 52232641372183) (lf 8781623064364780814404) (lf 52232641372183) (lf 52232641372183)) (lf 3227927)) (node (node (lf 102265185861787) (lf 123157382692916) (lf 102265185861787) (lf 102265185861787)) (node (lf 135252212596902) (lf 138001997414462) (lf 135252212596902) (lf 135252212596902)) (lf 123710025179297) (lf 3457393)) (node (node (lf 12013887651) (lf 7896161332227578953792) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182403) (lf 7305658325498614562824) (lf 125908377182403) (lf 125908377182403)) (lf 136905372803241) (lf 105565330604086))) (node (node (node (lf 13221666949) (lf 7527109337371195686940) (lf 13221666949) (lf 13221666949)) (node (lf 1044931881915957384) (lf 1130531058946473992) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14966989007) (lf 7969930278730879074340) (lf 14966989007) (lf 14966989007)) (lf 2040055)) (node (node (lf 1812111379) (lf 8855446054063609479208) (lf 1812111379) (lf 1812111379)) (node (lf 106114751783081) (lf 137999447212064) (lf 106114751783081) (lf 106114751783081)) (lf 5973401685) (lf 3195179)) (node (node (lf 87971467526284) (lf 9371810780636921724982) (lf 87971467526284) (lf 87971467526284)) (node (lf 11511308769138041061416) (lf 1130517868967493702) (lf 11511308769138041061416) (lf 11511308769138041061416)) (lf 1603338648727339044) (lf 3408255)) (node (node (lf 99517413531813) (lf 116561923440716) (lf 99517413531813) (lf 99517413531813)) (node (lf 14430101703) (lf 7453367386077380771848) (lf 14430101703) (lf 14430101703)) (lf 7584211023) (lf 116561118134336))) (node (node (node (lf 95118293082253) (lf 9371864809538799108124) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131661) (lf 1130531059214909452) (lf 26941055131661) (lf 26941055131661)) (node (lf 132505178595533) (lf 8560262118987189125158) (lf 132505178595533) (lf 132505178595533)) (lf 2089211)) (node (node (lf 117108525670547) (lf 9371783753541599313964) (lf 117108525670547) (lf 117108525670547)) (node (lf 8855301943827497320592) (lf 1130531060825522212) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 136354006221012) (lf 3277119)) (node (node (lf 14966579351) (lf 131953610063926) (lf 14966579351) (lf 14966579351)) (node (lf 96114251527134608588390430) (lf 1130534362850115672) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 16577798343) (lf 98967321215016)) (node (node (lf 30239321546787) (lf 117661971955796) (lf 30239321546787) (lf 30239321546787)) (node (lf 5973254153) (lf 8781695088973470040072) (lf 5973254153) (lf 5973254153)) (lf 1657386792662138928) (lf 117661971955796))) (node (node (node (lf 647215) (lf 7084360464600666636328) (lf 647215) (lf 647215)) (node (lf 1062944631225090188) (lf 1130491477466808342) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134467) (lf 8560262124484747264048) (lf 14430134467) (lf 14430134467)) (lf 3178761)) (node (node (lf 10256777044239291965458) (lf 7084369478396991160372) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 6863008549520194945170) (lf 1130514568553513002) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 123710025162959) (lf 3318163)) (node (node (lf 864779649745649808) (lf 117660227125306) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14161584323) (lf 8781325793804024987656) (lf 14161584323) (lf 14161584323)) (lf 8121032805) (lf 117659287601196)) (node (node (lf 2751782949) (lf 139652339056726) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 8560226080294565445652) (lf 1679437) (lf 1679437)) (lf 1085498367650955440) (lf 2080894))))))
set_option maxRecDepth 524288 in
private def p31269 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b6639c86d89b23026c0a2816701ee36443564e5d8c3a184418f4e5b8dfe1a4272cca9d1caf02ac13882d89b9702ac1388dca9cab066414e82589ca7355c32f808b02ba1744728ca950cce2a62727c29903f13936007802f027e0482725c0af06e538f6304861b1c7939262f785d08e3f0a6438f4e478112020c0aa82d904e204fa722c69b0101390e5528d57151139062b48b1e9c7f096457c4e3d89a2124271dc6611aaa078c6db8aa09c7315b42b8844b0ba138de33184630bf938d65908433165538ce330825704aa00540448d2e9c63062412b4e2f82aa38b606381229c5707cc18f4e2986262a7a713c1551afd38966c283749c47097454e4e2184c2097c56a822f1615355e0ad8d56826b198409a4e1f8cc2007c0108a5314e204d60638135024136160548d849c3b10540374e1b9542168c5554e198066013a70bc65f0cc6148422686010ba13856019804a9c271864308865f0ba216542b84e1183f607a45714e0d889a143a702ce0d050a353c7028b43147a383e1ea8b609c1b28b4705cb0707aa2bf2702c435086228d47028b3c9c1300c40274e07886a10c46f44df584222b3a6a2c0831a89290e6fa8e071486049c5234e07825e04a45324df594ce2a6c0968a489baf37d46eb8a4e9a0b00cc6824e059bba380e00f80469c032bfc2218afc9bff0fe46ee83ff1bfb007c02d4dfb831e07aa6fcc0f7150937de04e8097143d37d6131825f15a137ce3568df18e561a0a6f7ca37088628d26eac2071ba937b62d18aec9bd710cc21b8de995da110c5754de78102363407f4de58cbe126424f851115e1378e05280809bc31864308856c9bbf0df42114d87813a025c6c38d5f143d377622183f914ae103c59f4ddb814202745134dd9824a044a6ebc25d1495375601080469ba71cdc3454d4f9a9e0aca670cdbd19c1374639d87029b9f2cfc6d68b549acb181c6b287029b9b02b46e5c03900d537266b08a4e9b8f00bc69e4d8b9b161ae26e2c17b06e936b62248dac9b87050c094808100b6370634987350d1136fe017806a9b7b012c6ddc02f006204f26afc43b1abd36e621984371679194e5838653160536de0c482589b6b063c0f24db386f20eda6d8c3791b5f127c1db4dad8cbe369a6d5c01504b136a66bf8abc9b4f12bc2884da5886610dc6d1cb1108862c3a6d0c03119bd367e2218b429b3b1a7c07b4d9b9552110c5554d99815e36526cbc047000203da25cc03309710ad615a80809b2b00cc02646cb8e6e1b2a6c9cd8d01011b3e36780809b231cac34f4d8f81420dac6a848a78cbe229c2de88a29b1b1a7c6c5c72b0d2d1b3e34c8cf101ed19e610d821d147d0ad634d82b50cf21b3a6c4c149029a2a526c3c0a5013a28e26c2c1371a8929a6092812700d600dc5344d4b808e02046a5867e9b070d8c0b34d49858a01320edc65f1a9235445ac8d4303b536060a480f69aff04cc6b84d7d8e6a1ad26bdc19304b135e605483749aef1cdc34a4d759a961aa26b9c02f009935c6330811e8ceb19d433f80469adf03140824d6d8d421c5435d4d6b81ee011c6b4c69d0e6a19fa6b3c3ff07e5359639e87249ac7028c5ac4d61805e012a6afc40f07f13576351818f03c6356e33c86bc9ab305ec294470d8e721c326abc6611aa5076e2908b6283ab075400881da9aab063c0f14d53819a048a6a8c2b11a9f02046a6c6c91a971cd43494d49814a0ac436486750d26020421384291a81351e0928127025229ec5308d45806e01aa6a1c435086235065a3844316a11c7e0c881f88cfb19f438f4d3f806a013269ec0a7009534ee318866b197f32fc32a4d39802600640e94d37806a334a69ac0a7009934ce05780489a63071c6804d2f8cc2048a696c4490a4919662e3866e833b18ac26986588337066c0ce86249a5718ac3324d2988b2178a368c7390da1349e31682ed061534963218d1e9a4733b400d4d218c4e11e426980e70921347e31386588e531ca43034d1d8cbe18f43374d1b861600f40eb4d198c4e164c31f86569a2f05ec2954d158cc20d2c1a682fb04a51b4e39886d29a270dcc688c2d70586023a687c06102f204ea686c1a1053e094a305c6190c161992685c29d04a511ce2d983a1083511ae235808708e53426314848e9a0f003c00b83aa9a0b08cc0274d03860e032407543f787060fda221c44307060ff2680c62d061133fe06280ea99fb33f45e983cd179533f66798bd507a22f2267dc0eb002a076267cc6b50e6a1b2267bc65f0cc933d6043808b030133ce1f183cb179933c638a86a099df0bbc1844ced832a065c3124ceb88860f02674c44507f9339e05b804a99cb02bc0ab817e99c7032c2414ce1815e055c0c04cdf815e012a0c3c0c501d9060e0c3808303051976313865c99bb10fc2384cdb8b4218fc32c4cd9816208bc02644b9846601321fbc44307ed12ce25c86150965335e21f84710106143a667c64b096914361be8cce8a131434045850899ab10f42384cd381660132290c1590a4210fc2874cd18166012a667c40b08760fda666c43d0781183623f84810c4618341848ccb83a206f400d4cc9853e0952663c19904a1331639787058e721c12661c5b70cc9330606580d5027132fe396873b8e7a1cea65ec47b08fa006a2e0c5bf0b82020265dc2eb069e0d124d6c4c7099e26b2132c2ab04c932e622b845913b1) (ReplayFast.packedGroup 6 0x3aa437286e70dd21cd439587150d1219fc34b86a10ca6008c7578abf15f237fc04d828f008e2cac10c855d16513ad614a8b089d5f0c544954e058b46392456646539256194c18a8ad48ca724ac72f8eab1d521ba438a86a10dce1cac34b86e50e6a19fc344831102aa05740a0808b0112010c32f8663032207e40fd8223044e194c75785a31ca617442b485d30c02114418a8abf1bfe2c2c04d82451c093ace72f86630ba617ec2b48afd161e2b0c58f828d013a3ac61b482b68ca724ac0ae8d570116022430c86110cbe198c330861b08860fe41fe84bb0ad60ffc00b85d10242180432981251abe127c52b80931bf93abe18a8b208ca7198c30086090c22195c045866107f2357c231827d09c21fcc3da877f048e194a754c92b1d520c546d7c08b1642110c1fe8b1f06ee36ba756c49f13053aa672f892b1d52168c755c31515f13aa64958db11ca615a418a8b1e9ca70c54595492b83ba355c5418e5f150a36dc54785a3125536de045844307fa2a341be83c9151524ae54c855d0ad22a5c1ea8a8c83bf0d8c17041dd82aa05746ab814103be077453f8a89152a026c1488e9b1256020434b872b0d72360c1008a811cee37ec5424d83811219846aa81e31b6e2a12495cd5703ba2a24148815514fe026c1b98d83150d07760aa80431256077449fc09b1bb62af20eec92b03be355c30e861103ba0c9c0aa8089127e081c1008b0b157a35ec74a87150d421abc74b81e0927f077c0a0893f052235aa6b6c0890cc235540f18db7157535ae6cb86ff0d7a078c00380031ad524ae0ef815d02820224330892b127e0a446b68e531b2e1bfc35e8d5503c63a9e6db8b049b2f1a1c3518d969adb24ac49f829103be05540a080890136024c524813504d6299c55d80bd1aaa35b407b4e53925624fc14881df1ca61c5435d81e89d1710e46a14d8b9b1607a2729c6af0d4224ac49f81df1aae187430881dd064e055404580890cbe258c4488e970cce24dc0f082d30ba22b3249fc1df1aae187430881dd064e05540ae81410cbe198470f8abf164e026c023867f0d061cd4395869d0d5a03dc07e8963017613d449f492b83f608041068e8b12562b547298b28925724ac0ef8d570c3a18440ee83271d2d3a6656585ed15993a5e32f866112c63a261a8892c9aeb0204744869692cf2b142218ac2927f048409281689257022404181fb1d160b840aa8201041a3a640ef8d570c3a18440ee832702ba197c330892b127e35d41ac8e971d42259c56e8adf0cce17b45704e8b82aa07ec100820d1d32077c6ab861d0c220774193815d0282022c044865f0cc20d8c6ba82911d2e3a844b38ad115ba38cc12c82cd031217447458ae10cce0d7a4b3c15502ba197c73b8b05160e3a9c2f685f716122c0429486670a32259a753ce770282022c044865f0ba22c24752c4390cce02041af8ea38d321c5436f4ea1957639dc55b4e998106022404d8093013e2adc5658a49158e09c42fb82dc9d2f0a440ef815502ba050404580890cbe3a5438a86a10d5e1b7c1af81e115922b2c3338e81159907860a0866103c135d60ef81550282198455f8ad5013639dc57c8e950e2a1a8435781e181ee059c05d8e9683bf05540ae81410116022432f81df06323a6455f8b2703f6081c100820d03c2026c5858ad5165239dc57c8e5306c635d42e88b2b0872168c0408b210d2e110c1fe872b163e0ddc3738dae9aeb17b42fb8b2b164610e428c80811aea05b2729ce7715f2022c04180890cc60b8472b85ed0bee2cac2d18b211bbf0fe46ef83fc83bf05546ab8a7f1512026c14881df06e6391c6c1c2071aae055453f8a8906d2057454a8e9b0282022432f866101023544349825b0e6a38cc3648a85056e091c2e98e5312e90fc65488e491531077e6ab8d83148a007c0ae8a951d362a24148815514fe026c0a0808901021a5439b86770d261cd4354867f0d12020c330804703f6077c1f88121024a059c02c83631d3f096c16c43f19aae055453f808b002e02ec06383fd001a298c54783f1025e016a6c1cd5702ba2a5474d8a890522055453f809b0282020434987350d5219fc09a8a630042011c0fd82011502360c6e54e9d84d6291274dc431086a2a3c2218a8c9d33055404486610632387c55f809b008e19fc34087350e6e1a4c34e868b1bfe0a1c1458b0b15f238cc135825904b6294c00a80591d2f04940904dff82aa2afc04d815d164e05046ff8a71017a03e424f8b1f08862c8421880809bff055455f809b02ba2c9c0a0808b0cc2031c0908125010210c421584351bfe2c82723cb0b06322a1a6c1c12502aa355c0a08a8114fe360c7234e958516063c7464e93831e3a4607b8e8f8d421c54746c6bb03d535de00680811aee19da6bdc66115a635ec57b4e8b8dba3a2639586b903d53a167428ab49cef064c73b4e87895615d2742c34316113a0e14b8ae284d7198413582549d0317b42e84e7f9b82020273ec6950101389e04d80931572389c5264e7b817e02f454f8d57150539e657b8343161539de330826904ad37ce6f981669c731864308865f1c7139d61a181109ce7020c16c4e719be21a32737c0c101ed39b61a1824a9ccf172430c86110cc6399a735c66105320b6404180ab023e39a669780c7027d399e2b5843d0bf1399633186611cc70a0413f8e61852e096272fc6611ca9)) (q (ReplayFast.packedGroup 6 0x197c18a8962848b08040f0c023008d07760f0800106c2077455280c11b22049424e41dd82820d84347824503c2026c0b180890cc20a446b581fb0402083449582551aea03047378d910d3e0494094872b03ba1b741b9835b0686293c6e58ad09aeb0004044866104aa05040418aa315662a8416e818f0bee17b45568ab5085a35d2495c68f02820d8404d82911ad6080412280f50c3a184419381e10002022c04486190cbe24ac5518a9d1cee077416685d1156a386c535c4430ae924ae0a0809b052235ac10081630116022432f8e6f0d421a7c38a872b03ba1a6436e8373059a02041ad85d106860d4c2df895e8d1f0d840b180f5000205840f0809b0282022454f8ae7018239bc3478d910d3e293409281270e5629ac36e8d4512562b8c1468d9386860d6a1b0c31706c12ba604580890cbe164c2e8492b84b609ac1378ae5159e0a2410880230562011c6f886cc8d1f000454f81e10136050404486610252059c28d86af06861c54571868f04aa096c00f80588a37030449f811083c3078449583190a361272533c0890cc206240c78e3e893b058c07a800102c2197c5338b23093a2c741e483df163e2c94252851d0a11299e1e783e514ce2c7c2528b24893b000455280c102c603d40b0809b0282022c041849d01f21a7439a86890d522ba40b4851308da0ffc20a8dfd14a52ba60418127025229c4529803714071054036449d8116197c24c85090a3a2c9424e8981163d146e000865f06322a94060816301ea058404d81410116049428d81690d5a1cac34f80f9093214245338b230a3a2c9424e83df1405299e04583cf07b6280e58f8b1d13030dec1e0451b82c6000409d865f063203d40b0808b0106144c284851b164a129458f83c9079e2c74591841508d9146e289808b0106146c59183df08da105458e493f8cbe1a9c352872b0e6e1a7c35580f902d212642898508925707841b0c31515cd07861b180f503ba07820f3c01f1255078630e8611064e3a5c57341dd813600040a0808b0106022433181dd048a078455181e7153a39dc550828b1ad607ec10682e1156617dc2f68ab51bbe386a0f3c09b028208040c58d970dfe1af40f341e1828209140ee809b1cde1a7435087350e2a19fc35d81e114a20d8400f8201008d091604d8207050e35aa0f0c1411cde1a8438a86bb0d3a1cd433f868903ba026c12281e10136020c04481fb0402083416c82e104b624fc746829306a617b45838e7715bd24fe04486610312000c12c8a4f125704a402c4353961239dc5704245828239bc35087151d2907760a0808903ba39bc34e86a10e6a1c5433f86bb048a07ec103820106c209ac72b835315a10d860448d7b06a7063c14581ea848b026c0f0c0470006079a0eec09b0002050404481dd1ad60a1c1458aa304d62a820eec001011207ec10382011cb22a8a000c1410112187430886611aae05740aa81dd12560d4c000832715ce2bc455c8ae915c638cc12c825b002a04840928e971d52389c0b38d910d5e39ec38a8a6b0d1e04d402c8a4c8003022c75d8dff1d76397c1a9892b02aa05746ab8141048a2be455d809b06c2020434b81e10e5600046ce43619cbe2aec04580890c22197c330861b052a0a245848af70ba217bc2b48529160212ec57e8519093e280c1ac898083c324ac0aa8e5f1576026c57c8ebb06a6050404180890cc21a4c34b87350e561a2433f86a90d3e011c07b81e103f602ec1b1836902422bdc09282d914ce096c02c424586c20d4c4958141048a000470f80f7051a364a122c3611d760d4c4958141011619841228121002e02ec1fe80f70d421c5434c86e901020a341478b21165615a46d88b1e86c30554021809b1bb6024c7028abc848b05540218245127e091476081251d760d4c49581550282020434986970d32299c39a872b0e2a3afc354869f0dbe097c12380fd157a2c2c0b484f506c13b061468285161509160928ebb125605540ae8d570282022c04486110cbe198430d82451c0a299c040828d051e092455f8b2b0ba217bc2b48529164612ec58f8519093e2602533c353125605546ab81410c3a184432f86930d2e1cd439586a90d3e03dc07e80bd14ce05a427a832112c5299e524813514cd38160aa808b0112197c04d809f158e29246af8e051589091609281550282024c75f825b048a020434987350cfe011c0fd83711cd53afe0498ebb06a624ac0a080590d1a1a2c39587370d3e1a5407e8081093e3af6146828f163e15a45954ebb9cbe0d4c495815502ba05045938ac9160a026c1468ebb01021a4c34b87350e561aa434f836703c13aee0ae808b1d6e3ae65a6844307fa2d0c1be83c916690d4e495815d06a60c545934eb7885e10cc5a1856916c53abe5b186538b462d321a9c1dd02aa050404486610ca6389c5738ab91c0e3aa45748ae31c66096412d801503260484567812506a61cdc3458059149a09ac5728369051208446a843538d2a1aac040835302cd2ba60ee8ea91c0e24ac5738e270282022c044865f051a020434986970e6a1cac33f86e715d22bb42d18af50ba236c4575855b15e6011c10f83e715ca17bc5774ea9803e0084526813514d52ba60ee808b08860ff4575837d07922ba2329c08b0ca637fe2188439085610d46a185690aba2cf45a28b3f07f2102c372c3e11659194e72f892b02aa) (ReplayFast.packedGroup 6 0x294c2948b23041a206a10cc08b0cbe02240f385d103ba055c0ed80010cc22a7c55c8ae715e20a341448ae315ca0954348826b1cee17bc1648af302762934567852915de086440dc1290a32206a0f3c1e714d729ac149829515cd29ae57a82911655079e6ae81dd02ae076c0a080890cc2079c57a8acd16562d8c6a180810d261cd433f8a6b161209640c9824515c1396e169837294d7000455a81411a86020434a87370d7e1a940418343031e092c12d8d470229079e6ae81db03ce29ac5784d9f9b3e2d32535ca6b160a022c2d18eb894d7050404580890cc2096400c818903260ff456e8b4d040210cc75d41e79aba07740ab865f03ce0dcc5358e5b15722b9c57286671d39396e0448ea51cb6081c1008d7a9d4b055c1b980890cbe19840c4818b14ce09646bd86671d432aec74ec369136d396e21c81411d7529ae0f38439000205045358a9f1546063c1038ebe83cf10e46ae80010116079c54f8e5b1c36110c1fe8aa91d370df473dc3c9154d396e00081410112198412c8e7703122a746b6c2011d75079e21c8d5d03ba055c0a080890cc2020434b86990e561c5435c86fd14d6079c55c8abf15763a843338259040213f400a8d6d09320c4408441e7887235740a0808114d61a6438a86fd0d261cd433f868903ba055c00080891cb6079c3338e7a83cf02243308af904aa09ac12d81e714a539ee6ae81dd02ae050404580830c32184427d85130a3239ec740cb0108e217dc2b64e7b8002022432f826b1cee04ec4368129048a292a72dc65f15ce2b8c333826b02762934094886c9c77186430883b50ae91456333851509f5381657d83c91c0129ae30c861114d61a3c6c1c5a316411a3e32f86610cce1a3a6aec1dd02ae022404d809d0126027c5668abd14922b1c1358d5f1576168c56241dd83b603d40a080890cc22a0c54a81dd1d363574542825903262a041008d8315320a4c75d809d01263a745434d8381ea076c54a808b0cc202246ae8a8504b22a0c0c98a8104023a6c0ee81410cbe17446db8ebb05222a226aec0f503b62a5474d8a8303ba050404580890cbe0a2c6ae8a990ba2360c0f286bd0dfe1a6c0408db7813a027c54385ef1521360e103820d150e1a4454b4d5d81ea36dc360c5a3151d0fc610481e483b703d40af8a8303b6081c543820d152e1a441008a811cee0fc454246918116022432f8e8087e318643088a990aea168c2218a8e83b703d40af8a8902b229fc1b381da86c3109c04041db81ea057c54181dd15120a440ed81e483bb02243308189031e096454241db81ea057c544800114fa2a0c0ac8a7f0136076c14881410116022432f86bd0d6a1bfc39a869b0d92077472382b70ba617042e88a9883bb057c07a815914fe026c0008a7d15062a2414881410d7a1bfc34d80810d721cac36e86910116022430c86110cbe0774542834306ba170c54c85d10bda17bc2b88a910886109c54741dd8002057c53e815914fe026c044866104aa09ac12d81e71489076e14881410116022432f86611b061af435a86b90dfe1cd4395869b0d921b74040835b06862a1412c82550032096c1fe82b1151e2a1c219842707e103d60a080890c3a184407a81dd06c2381472d829106320c9c1048e3b03b639ec0498d5d02b21b046b68a490d7209ac3958abb0dba364a6aec319052203d40008141011205847528b1714ba09ac7378d5d16093a960608319052207a40a086bd0d721bfc39586a30dba03fc1af84f51bfa05d44ae4e7b8632082414881411ad533e6219843712cd076e0ee83611c0a396c18c80f50c3a184419382091c760a44152809d19f2076c3608e7b16c51b0618c82091c7605641b986c09cf70a443308e7b160a0d0c4964e7b8282022c044866104b2095400c825b07fa35442198b4c83b70a4418c8209013a33e471d80010282022473d8dff1d4a076a751cea30101076e33081db1d0a096c12a4cf98116022432f85d10ba633e40f44e3b852200040a0808b0112197c7138e3b0d6a1ae439a872b0d921b741af8667156a17442e98ec31546027415b4ec38116197c04485d1000217bc2f68aad07ce2aca72dc36104120004552836101ea396a75fc293013a3aee04086970e561ae40f24e97850e022c044865f0ba2174c0f28cf999f20ada746c259157538160008e051d1a2a9274ac159157d3a361b0820901ea38141b08e5b8c3a184419383171cb51c9e39c87270c0d396e53381411d1a396c0f14e8d8116022432f86630cc20a1c145829316162be4595825904aa09ac2e8801914a617bc16483fd1646107c5908405111539ee0a08d6d1cb71af437f8e5a9c0b0d8407a861d0c220c9c7024e5b8d4639ba44bc0591cb61af2443c65f0cc2225c1a888868d830c641488141010602240ac8e6f0d421c5435d86c11ada07ec1038201157a3a8416c8e59831e0d0c72bc25b049538fe34f8e6e9c4f2ac40ac8a9a9c0b0c6474b4dff8cc21e721b0c0f50c3a18441938ae706c235d632f86611d2e0d3c1aa898a86c3077455c815915e2381c04480f515ce187430883270282022c32f866106c22bd42e885d31aea2b8c12a825b1bfa0b34572809d05120ad26fec65f0cc224dc4db8df186ae25ba6bac001153e03d457383430c3a1844193892b8cc20c543ce468f86861eea1b0c1dd1572056457880f515ce199c30e8611064e))) (q (q (ReplayFast.packedGroup 6 0x12ec58b80f5893e199c4c140438006050404580890cbe03d42e8855d0ad2076c144804302ae05641af80810d2e1cac37386e507aa2d8454b8db1093e2d3c1db837707f91b9600080031cbe0a240a080810d2a1cdc3528aa915fa2a3421cc3430182045a1afc6630c020d7c5a18b4508621b9459e435f886a383a021c0f5000615742b4804315960f5456141db9a9a03d602180031cbe079c07a81db0006397c0f380430002197c3308a4b08720d7c54d8abb06e60d0c4ba85a3114d10e6219843886bf05640ab80430006397c0f381db149600040a080810d321c5436f835f0cce389c5828a9506860c541ad435f8002000c72f81e70282020434c87150dbe055c0ed835d06be2a141a18a7c86bf000c72f81e70282020434c87150dbe076c18a835e949700040018e5f02822b34742815702b22a645b18d4301021a6438a86df1ca60d6a0edc0030086397c0f3836503b5229e04586670b820564562844307fa2b0c1be881b87922b022e0c08b1d7110e667c84390b811b3633380c1022613a427d45c1886e05646cf421188862d320edce5f01eb3a5455f8b2b15f22c9c0ab8a890b46050410c80810d2e1cac3738dae80870dac02180030116197c04485d102c60dcc07a81db1cbe079c00086610b820844742896e8d071cac6ce4211828208422e0c141165608462df821b1aa1076e045865f011217440018e5f05560aa40ed8b2b15f2175c453825d1652089c56a41db855619844b782a90556022c32f80890ba200040018e5f02823a1412385c10bae229c3498b07044e1cd4568867f03c103d60b1804306e60dac4d9404382c600040018e5f0282022433185d301ea010c2fe85fb06e6079c0ed825b04f609f40c882271abe07e42b083110cf2020415a869706d21cac5528e3f042119e66dc8b47085e2d42108cb2702be2a220edc5d302c600040018e5f028208440ed867902be015409d868304be1b3424e8a888d9b197c330836912e20ad447585c315691a0e0b1800100aa04ec0af80031cbe050432f8aa115f22a1409483690182146c6c8835710a508460118211008e1a0c39586cd05663ac412e8af88cf3000c72f80010282020c0ed815f0cf22a0456a8a9d149629a456883430a3519e600180890c3a18440c88227064207e20edcadd044e206a021c0030aba010c33c8d9b1d4e097c12d86630006157430085690ba6050475f8e1d168a076c52f842f1abe2d3a75fcd9b1d4e097c14286630006157430085d302c6050433f86830e6a1cac34986cd01023acc758842f14a6357c5904e1d81060f8402383d5165a007470e8a569d4f000c705c5690aba397c7054d9b8cc6000c2ae86010ad2174c72f81411b3609f46af8ea7160e2bf457f821f085e079c6a74ea78cc6000c2ae86011cbe366c13e8d5f0ad2174c0008141050a3534753836915522aac21782b49d4f058c33083731a9a3a961b48e8d868625ba6cdc0030aba197c0b18e5f000219841b98d4d06d2236c4758357119e07cc43a821f156625c45834d4d8006346e2b4855d16520f5458f497186d20d0c46d40f58006198c07a8439086210d46a1855d0ad2180459e8b450dcb143437240f58ba6000c72f814103ce086c07a481b8c1218740c8858d1a3607520f3cec105122be20eec0811a9e1a4c39a86c91d622be412e8ad483b7397c583828501eb020434987350d920dac15b40038002050404580890cbe19840ed81dd02ae079c2e885d301ea000c54f8ab915ce2bc4703809b01021a4c39a86c910360dcc57283691d620ad410f825b15e609542f58ae30a522bbc1a1851912e1206e001808b0cbe02240f385d10d2217bc57983e715dd000e07a808903ce07740ab81db0cc2206c0018ac901363a346cd8ea5162e0da474b8189031e3532752c08b0cbe02242e886190c221a442f7857116aa110c2138b4c9d1b000c0f381db040e083458b869116c1366e0a080810d2e1cac35c80890cc23aec6da8ea69a9b0964582400381ea02240ee8157000205043308ec300062a6c04d86b512ce09640c48eba92cf2a840c78eba8d6b10c421a8d9a80073b0c07a808b0112197c0f385d103ba055c0a080030d6a352c75d8431086a259a6a5c09d013e2af42f78ac68d6b02243308189031e3a32001cec3103603d404580890cbe079c2e881410c321844330809b1a9a15dc2b883b508861ad40c48003031e096470084311a951ad62e98ebb03ca10ac21886b516921cd42f786c91d622c426a6c09b1d86206c07a808b0112197c0f385d1028235340c58ebb08563b2434885ef16ad353604d8ec3103603d4045865f0112079c2e885d303ba055c0ed81411d4a3b2475f808106d2353415b4ec98112198421884351d8e0da474b8189031e09647004ec79632156c5874ec39036081c100820d1d7f00040f38ec503ba055c2dd808b0cbe02242e88ebf1d853b16551869115653b0e74c8abc9d7f022c32f808903ce17440ee815703b63a9458c855b0bd62c3c1e78b129d4b022c32f80890ba2198434885ef15be14a45ab8e770a322c1c6aec3431309206e07a81e703ba055c0ed8141157e299c593809b04323aec103820d16161a445944219886210d45908443163d03d6045865f0112079c2e881dd02ae076c07a80010cc2086414882870516390c55f8b2715f22c2c12a869104d617bc1648b290276) (ReplayFast.packedGroup 6 0x2b140018e5f1576049c2d18acc824f010c04d808b0112197c6a585d08087000c00081df00862aa422185691b39010e0ef80430006397c0a0812702ae056470e8b5301021a5434c87370e2a1a9437e849d0ad21274221851b08721b0406081170686360a21cca9908722caa28dcaf9150a2c143668b08893b2a3457e8439163d049e0ef80030282197c3308e3f02be38745608127127e110c24e8d430d4a1cdc34a80811a8a38d41a1898b0a36170c5664d438226045406083431511127600181df1c3a397c0a08a551a860202093cac11c7e057c0ef81410116197c3308e0f024e12742218d451c6a03041a1898b022e170c353872b0d3e394c737449d968e2b0c33c842d02523772093c1251c1e2b0400181df1c7e38740af80430282020c04086950e6e1a9435f8d47024e110c36080c1022e0d0c24e8abe824f2c7c1a181269c1f2b0400181df1c7e38740af8e5f14aa383a71fc1df0006387456080030086077c5a98e5f0282020434a87370d7e1a940a0808b010638fc08a8113001239d41a18e7b963e39ec5954e758d321c5437e86950e6e1bc457c8e0115762c1458483f30cce0ffc27d85130a3211b45804e3f8282020c71f8d471cea2c7c73dc4431b0539d632f86610686049c4c584431caf199c3294d47959a2cac6a3834304b6394608b8007049538fe32f8af9160a2c24713c6670ffd351654c8433151d24fe0af81df0006397c0a08ac3151a3514060893e9c3b3af472f8af915fa15a440d4d438d2e1cac34f86930e6a1aa40018e5f15f2350c55d4d45951a2bf458f80c11ce9295670084331611145640d8514824f04945618127025229d452b8dcb1a8a295456b4e0f8006397c0a080810d2e1cac34f8a851d5639ba6a6c5d30b892d4e045808915963a2c5a18eb704212b2e32f85d10ad217bc5a1842b167d2b060ef80430006022c0448a818cbe17442ae85690bde2d141f38b3e8a2b2be41478b2a83bf077c54080031cbe2be45958d8303be022c1fe83c906fa2c720efcacb150200040018e5f0282206c04086950d321cdc38a86a50dfa14540ef815702b2197c3308ac11316045c0608e5095833a141a18ac095bb022c041866300d601c4009803b07fa106a28aca810002022c6ce81e19d360ff20efc1df0006397c56581411502206c04086990e2a1bf434b872b0d3e1a4c39a86a90a2a07845848b011576350c58286670a3213ea0f0c51503be000c72f8acb02822a0440d80810d2a1cdc35f86a50d261cd433f8043010602241a183c90222001c060824b04b60f541e983cf03c22d5c5a98a9116620b740af85930a522b7405f8a7895bb12342714a7387fe0fe228ac0010006397c56581411502206c04086950e6e1afc3528083024a145452186e506860f2408b8007017e092c539825b140700ec03546e59576049c5364515824a077c0018e5f15960504540881b01021a6438a86df0d2a1cdc35f86a50086020c56e83430a2a045c50180070dca092c12d806b079e296a56ec1df0006397c55bc3cf160129560c68e56940704a455d8ab7031a098412546e5807e00dc1e48a548b830df41fe45158006397c40d83b50282020c044861d0c3218440c8822303f215ac188835b06c60b842c9832102be040c29484e107a60f3c5a941df8006397c56581411502206c04086990e2a1bf434b872b0d3e1a4c39a86a90b8236740ef8b0915ba2aec6a685150006397c092812714da00dc50186e483bf2a042e08d9d0006397c56581411036020434a87370d7e0d0c0ef824b04b6383a0efca810b8236741a180031cbe2b2c0a0881b01021a6438a86df0d261cd433f83b50086020c044818903be0f540f041df9cbe206c30c861103f215ac18885f703be0d6a707ca810006397c56581411036020434987350cfe0ed402180830112186430883d503c20b746e1c5f70ad507860fd82230456078456f4db9893e25fa6d7c65f0cc2262a6cec0031cbe00046cdce1b1569364652c85a314c1280e0418a028a2b350c28a8b049a8700040018e5f154205046a14d4d8006397c55d800115420504527813b02522c645828d4382be2a14737851b069e059a58cc65f0cce21b256ec14102ae0564560ca85160a127c545c66709f9206e1468eb48b83000c72f808b07da0fe42058d5f07fe1704372c3c915f517065658a8100020a342e083c916762a9c52a86670686007c3728dc302ae2b02372c4f3076a184432f86610c3612ec7568a8a8b831b940ac85c08dcb206c1468acb00021b940af8ab1166a2b7452e46e5851a2b2c00086e51516291453e8add804a370a372c0011596050414680810d2e1cac34f86e51cf52b2e54083b50006397c0008141086e10d42148679156a2c245b18b591abe2cac0ac815f14c20d0c5668a990252146a54bc3d516ad2a06021808b0cbe02242e885ef000629a62ae83d5079e2d5a525c49903b7030407c404380862c2c001804303b6369458d855d0ad22c641ea8b0e83b7000c72f804315ee076c5878443162215a44c1c5a31635229e1a18009022d076e0018e5f00862bdc14681410102076c1afc3d51631076e34c87150dbe1a5c395869f0002010c55180031cbe2bdc1a181410aba2c6c0ed8abd06be2c5c0af8a870dcb030418a80f686bf397c57b828d0686199c1b3835c83b70ed4308865f0cc2186c0ab8159150e)) (q (ReplayFast.packedGroup 6 0x13ec22a83f313a63804135841e9e1f2d3458283f304d6101452e43f1879e3964212814b14d6020400086950e6e1a9434c87150dfa3c3c34b872b0d72002c1f84f0d8d2a1cdc352814b06a6229c7864f0f829610945788af51516126436686e515053c3634a87370de21a940a58425010e35041a983f306860ffc2008405022a2cec53081251e1700ec0364e59829610940468661088e112c59e8aeb0522020434986950e6a1cdc34486a50d7e1bc472c83f3000a229c57e826b04aa295c12d805c9cb30a4404383ff080210145968a5704d600ec57e8e5900dd357622885290cc22d8c56683530a323572777ceef14a51b9630e861102170c7c085410d8c3a1844372831f02191b960a5808d0cc2005405d80c504b2045c08983430dc93c260a5800906f2045c1a180789e0f1aa40b64f05963e36b454480c102923c0e0408d8d01f13c060008eb29dff1864308865f050617442b885eb15de0a1c5894efd876a3bca77dc143157d3be655f8ef78cbe14845914ef58cbe00042878ef506ee0de41fe8ed49deb10dc32f80011d913bce30c85749de311342248db89ddf09ac57c4eed887e112459f4eeb8532023a774c65f157a14845894ee78cbe3b942908abb04d62922772ca5b04d62c02771cb0904d62982768c6190c22197c7684ee18cbe198c228842d1a823b4e1508ed29dbf110c6dc4ed39da617424b8c44507fa0df432f80010a1e25c4767c51d16670f4c1e48b329cdf0ff41be83f90cc60a647298e6f011d3ace30c86110cbe0a6c2e88ec31d9d385e32f8001084a143c2178ed4968b197c15085690ba22a04587855d1c2e2d1410f8eb29db3197c0008ed70a2212640ed8ed895030a645404edd9b9e2a4276dcebb040e08347634ed9968e36b454c4b3582962cd26a3c65f0ba217bc2f68d4716ad3b5e224844d168d3b561e983cf169614745a44ed38aba1802768c29b0ba23b3e2f685709d9b0f4c5af4ecb8002197c7028ec98a2212641db4e05887e11345ac4b03888a0ff41be83ed1c092ade72f8ab70002197c28783d3079e2c0a55bce5f087e2ada525c0010cbe2bac6d684491506292c28840fd9c8e03f45434ec38cbe1124288850f011e129405c80b50a553afe14a814b01021a5c39586e70002197c57f8ae31d862bf46d684491d7e2a12761c0010cbe0de41db83cf09322c0421f85109d7f144406083190932379a753c43f0a3a143a1a9c6970e561ae45848e5f15ea29ac000866106a60a5c100818b04b2078c00a83110632041454c4e9b9c160004226814b1d363abc7538eb71b5a3ab45718af7150a3af61038eb9863235aa75bceb5167a2bf42138043167d3ad61da842f08522bfc0218b489d5f0a241488ae49d4f000474d814b01021a5c39586e70d723a9c755865f089a144424c814b1b5a3ab45718b3515093ab632f8663053e17442ad81270c013aae3308aeb15fa2c3c14f8259040e06240f24ea78cbe00042268511093236cc03c4b03960214745814079876a2bfc02180789d37197c22685110a1e1864308829b0ba217bc2f68571094a14ac74ac0b5011d2cd606083191bcd29ce2218b4307920f3c59a850d16a909ae14b826a86bb097c539835c893710ec24d4e7586fa39be05584229ca710ec71fc0b9011d0d7600f805c851f1a6c37f87170d321c5436f8b51051e3a2c0a683430cce0d741b18e3f06ca2c4271fc43d1b72021c5a88d4d0c3218441708e0f845615aa6dcc6190c2215d26dbcb490cbe19842948ac50a32263a6d7c31315d93676223865f1a97126c2e84d47841a3aea6a1c09d01262942598c18f040e3aea560c3cf12e30f2459846a78002110432f85d10bde049c0478b1115fe198c33080b7015a2b141b9851b94b209f412f8970824f198c330825504b2023c0c9812689370fe4233808e824f02b414040f58cc20a7c12c8019088e0ff203cc3cf1691010e22086190c22197c72f829f0ba217ac2b84003853e0962000c65f0112022c0008043013a024c04f80031546291c5568d5f1c923672001c043013e024c04e800301160224093815901ea37740ef80791d5e01e40218093013e022c07a8ddd0cbe198428d898b0936199c6c1449b8cbe198428d898b0112022c0018043013a027c07a81df024e055c54c8b590d4e25fc24d84f516be148c4c246a78282000c093815700f202240458043013a027c07a81df08721a9c395869f14962a6237dc49901f1146e03c80890116000c021809d013e03d40ef80931bba0d0c24ecd83165501e6045800301ea397c57e807907820dec2b08afb07c22c1a03cc0890116000c021809d013e03d40ef8e5f1612049c57c8159160a199c0ab8a85018201e40a0849909fa1bec395869f01f1077e32f85d10ad22c3c2f78b3e81eb049c0ac81570086027c04980031cbe184432f86610c360ed425d81df0a362b041a1897f13162d4c2d18667093a03d454a4b5396c6127c54c4ac196562c8c529893f9abe360a28dc61b0c220ed425d865f15f22a145828b09093e199c4ff40f58a3603d452e8d5f16a903d632f866101e9146e5308d5f16b112765a88b4d0cce36ba0efc61b024e05643088157076a12ec021809f013a000c72f808b0112197c33085d11b6e077c24e85ef1cf236e458b449d8cc22c8c5aa83431b71077e57b85ef1601049e021809b0126292404f8ac71abe) (ReplayFast.packedGroup 6 0x10f458f4ab786a62d6421e8b46952f2c0421e8afc86a711042258b3e851f2d1400282991cbe000432f828f152e145404086970e561b9c6ae835314e6143c7378ab71daa0de42d18eca86a7001472f8299168a0a3c54b85150102000432f866106a60d0c4c586671a8f023c05c8b58952f197c2e88ad70bda2a5a147c28f168a35140028e5f1a8e29cc21f84451c0a168c5a44d45889a11045aa428f968a001414c8e5f0002351428a828f1abb2be45918b2b1ca6360a147c0810d2a1cdc37886a5168a001414c865f0cc20d4c1a1898b0792045c08a8667167600245ac850d1cae0a3a1a9c6990e2a1bf434a87370de22d1400282991cbe00041a98b010cce394c27d8aff06f2139c1f94d45888e11045a48b2316020de4146834301021a5439b86a50de23c025a2c005053200046a28b4502963a5477d4b459a8a00141e78e1d01021a4c34b87350e561b2434f8d5d168a2d0e14c8e5f0002197c32985111db239bc0ed85a31d862cf20edc49915fa12bc0ed8a848ca72d0c5828b630886194a5a2c569168a2d0a6aec005079e38740408e5f1bd635746ec4deb9a8a2a040024a7396c62c1453986529abb3514002829900023a5434c87150dfa13cc0028e5f0cbe19846ae8667131613ec1a185191575362e32f86611316261427a897e9a8b0f3c6a2814b0492112458f4d45879e001472f8d451b16376673d8af89b17001472f8d450a2a020434c87150dfa1a5439b86a5079e021c22880010cbe198c3308f0d0d9a2a2c1a1898b0b4616f44c385f90ac22d0c2228b3c95172c142248afc8d9b397c32f86610cce2a2c4c584fb09320d0c28985190d9a2aec5428107030202ec6ec4d479cbe2adc5824d45800a397c2268447089609241e78b1f15fa2cf41a1828d01021a5439b86a50de23c12124c14b029a2c9a0b1c45102c61464294824896832afc1468aba8493197c3308985141609241ac8af887e3362c040421185163552002c00504222c8c05c800107e22b5c5958e3b163e110c590808f052e3c5256bc65f053639221f8c00504222c8c30c8611087a11042ba4211800a000430e86110cbe052c1f884250422143c759851315ae2c642218dad064e35146ba8b411bd60c642e189629683197c5ac8ed90a421a7456687351e0d2c66212865f0002143c33c8b3f0a1a147459683df16812b5e212865f0002143c1da84370cf22d642f7c50d1d9d08462f78e8b16c610cc1088db88bdf109432f8ed10536174422185ef16aa10c45a443f18296001400083f11de23acc53580810d2e1cac373869f16323bd452583f1000a3bc40a580011d6629ac04086970e561b9c34f8b191dea1a4c39a86a90cfe197c28785130a221264279861d0c222cd476e852115ae36b41938a7f1aea05b256bcac302d20914092812915ae372c52b4b198cbe00042878b591db2147476643f182960014000865f0cc20fc46a38b1915e22bbc57a86670172262c04783431d052c660a5800507e2351c53580810d321c5437e865f0cc236e41da84431e263c440008b191d032d5458280b91cb12c660a58d4700021864308866709f6144c58c808f052e3a0258cc10f017202ac05a8ee5158e04ec0948b189e27052c04086950e6e1bc435f86a516b20d4c6a080b90686063c45383f3022a092c1ff8057024a096c0388a609a8f000432f829b0ba217bc1678aef16020a440c78d4687e3052c002865f0cc20fc453580810d261cd433f8db9087a2d545778b590cce262c1a18b011cee091456d4f0f86863c164538f01822a395e27783f287e3052c00280010c3a1844223844108962d245aa8aef167e0de414880810d2e1cac3738db1076e2a44085c4990215001600283f1084a10a421684271e0235021f8c3f1000a000432f8e570a223c0424c8a6b1c763c1272bc449164b0f3c58f43f1800a00041f88425085210b42138eb31a810fc60a5800508a2000432f83f10a22143c24c8eb314d6020434b872b0d3e0f3c5928ed91496110c6d684a5166a1b042958e571d7d396614b808e964b197c000851109320f3c5758b35151a129c1f28b4087e33bc4002c3cf000a10e41f88b27163e05342218b211e1e29ac59580810d2a1a5c39b872b0de21a7c72c837700120f941e08b25093212ac07c8a889e1f197c14d85d10bda0f9c59444398856109c6cf43f1829600141e780010cbe19841f88a6b01021a6438a86fd1b7210e45788af50cce262c27d83430a322b8c55c8e57852e3a5221cc4430296020432f866107ca3c4c78783431316395c0a586950e6e1a941a181170176000421c8b5f0956041a787c6990e2a1bf434a87370de2052c78783529e27052c04086970e561ae4005831303d50fc632f8ed10536174422185ed07e23c4c0a580010522020434a87370de20f9c5a783f3080a297c055808e87e30fc4789c3e715e50b3e3308255059e023a56fc0b503010fc6005814b0522020475d8695041a080439b8adf0d4a229c73b8b06800b0f3c046842507e22c9c58f814d0886112c5908a6b1656020434986950e6a1cdc34486f11cb200147898f158b462be2789c66104d60954529825b080a017272cc5a307e62be4202826b14a50fc621283cf0cbe19840a58e5914d6020434a86990e6e1c5437886fd1b72110c78683f11e1e3c461a185a31316199c5a64f0f88a2197c3318f0f0cce)))) (q (q (q (ReplayFast.packedGroup 6 0xd0c08b80070496097c6ee88a71bda2bd2005c35303b62d0c03c8a6b01fa001400082a316462c7c6ae8ae715f2110c09382071642021404086950e6e1bc43308ebb0312002c12b83f304b60ffc6a785d308dd0a8e1a981db168601e453580810d361bfc38b86990e2a1bf434b872b0d3e001400082a315ea2bac5718a4b15de10f457881270cce261c27d42a383b62d0c03c8a6b01fa081c58a8b0d06a601e407e81db000a000432f82a3161238046c183ed1d7e194c333808f016e0dcc7504b1596022c3604086930e6a1b2433083f11d760c440c48d7504ae096c1584acf914e2b9a1afc0ad00d50d4e3088efd00f3076c5a1800500f20d4c760835f159e38fc5734acf81021a5439b86bf0d4a03f40028343022e045400381250496096c12f825d1db62b3a1afc1db168600141a98ec100f238fc577435383b62d0c03c8353000a00041af8b1f0a1b3ab457c435f86be076c5a1807906a603f4002861d0c220a2404086930d2e1cd439586c90d723a0c7008ae3040e14342e982b7063e35d2286c0810d2a1cdc37881db06a6001432f85d1010a3b6c237800b1acd01e603c850d000a3b0407e80810d2a1cdc35286bf161a2b9c1a18117022a001c092824b04b6097c12e8acf949a37345674b0d8d2e1cac35c88a7840e36d2286c00503b61874308866116460d0c18f836f1aea25ba03cc3b503b6001432f835f0882010c77f8af90296020434a83d507921cdc5838afb0d4a1bc42f5850d1e12174403c808507e60ffc237435f81fa076c3308aef16022c8c148829f04b209540a5818904b6395a07ec1db000a2c4c585814b06be2c6c14a80810d2e1a6434d872b0e2a1bfc34f86fd0e2e229c5878da301fa397c2d18af681fb10f45858b1b052a052c0008ae501fa2c5c147866715ee13ec09389878a2602146a68cd4914f00141af81db1626000432f8e3b1cbe2bdc14783d314e63a9c58a435f800a076c589865f0882229c15081df0ba217ac1af48a783b6001458984411616052c0008eaf01021a5439b86a50de2229c5878da31d5a2bdc73c8f04914f0014585814b03b62c4c1da80431cf2045c08a83d3079202ec05f8125162a2c34537803f091a03b20edc00500021874308866103b61094214842d084e10e46a08ee1130e110c6d68b2115da229c74d49878852109c2128b3d07fa0df41ed8b2c914f0c9c54786cd86860c6449641db88a200143318de90bfa0f3c000865f0cc235b43668b3b1cbe14546ec814b01021a5c395869f114e17646f589870ca60d0c0ed8510914f37a459d8e5f0a2a0f3c22880050cc617f46ec814b01021a5439b86f10d4a043c33088a696771b346f480010cbe36e459d814b0292369c1244b3b9bd229ac6b683cf0cc22cec5958ae71bb217641038d4f1d76096c7184b3b9bd229ac04086970e561a7c34987350d9235b422880050cc617f41e7865f0cc22cec2ec8deb1422261c1a882b7040e292c5784b3b9bd229ac6dc86cd15ea0f941ed8b5f16760dec1e0849909562cd454c46cd9ada37a41e78e491cbe14546ec814b01021a6438a86fd0d2a1cdc37886a51cbe021c22880050cc637a42fe83cf021e00043308e850892194c36688a69d0b19845a38afd0bb20d0c4c34e499bd236e422482491bd235b46dc844314d602343308e4916562b9c59085d9040e353c2d1825b04aa2be2724cde908a2001433185fd1b72112404686611c92096412a818904b6395c57a8deb15e1395e04086970e561ae41038d5103c60c446ba4e4981021a5439b86f10d4a114400286631bd217f41e7810f0cc2194c6f588a79a822c2474288a7130e115c1f94deb8cbe17643338a109adb114400286631bd217f41e78b0b161e2c6c6f5814b052a397c0408ae50d2e1cac34f8d6d01fa392458b40fd8002197c28884af093203f2724c14b052a35ee040869b0dfe1c5c34c87150dfa199c27d84590b8935b60028e5f15ca090c14a814b0cc2023412c8d7b031235b26f4c3cf08a200147248de91cbe38740f3844d088e112c1248b3d163e2bf404086950e6e1a9437888a70807100c1f94de9879e3924000865f1cae37a40a5814904922c7c6d3cda7151137a61e78e491cae00140008de9163e2b9c75682871c7e2be26f4c451079e392400286630512020434a87370d4a37a43008e950686045c003855b1db62baa74ac00508a2198c6f48601079e392414480810d2e1cac35c8e571d06156c57e4e8380023ab47554de9879e392414480810d2a1cdc37886a5000a19847418343022e261c004800708ae3b6c1f98de89d07197c1e78e491cae174414f80810d2e1cac35c80051d56156c737c3e7160d395e002844d089609245758b1f0522081c04086970e561ae45758db51d553926002800116162c3c0a5844b1d5a15a457b8ae51d5e38fe0c78eda9c3b197c3318ed29bd7197c3308e791636262c5a2c5bd130d0a3e585868f1635001600082a5000a397c14c828f084a2d146f581df1d1600043298ec3163137ae5a2842505320ed42178d471ca62b5c33c4d479cde2d225a2c425085210b42138d410ad239bc59e428f968a0a3c5a1c14b1df63bdc124428f851e2d1400282991cbe0a940008d8303be387404086970e561a7c71f8b431a8e37aa71fce3f1645351e3478d469bd738fc5804d839dda0d4c54b8ab71aba1a3c3294d5d9646) (ReplayFast.packedGroup 6 0x113c2b08e6f01021a6c37f8717125a168c6cf8b4f0cce17542e2492d87ce2d92367c005043201fc02281db14d61b3a03fc08d00023b5c761844500fe168c59e46cf813e109404680010cc2008c6ab8123002a02ec12c86c108862bac54683190d9d1b0621286c101021a5c395869f114e168c57683ef151d229e54c83ef15e91b062128ae3150a0c640408d8d1bf1008e04f8425011a00143308aa9156a110c70d8aab1cee09ac12a8a9d148e096c0408023080a370402e42198c3a18440ed82191aae38ec33080010246005430c86a7876a15ac11585ef8642393a27dc14f15322a3c233c5a315090fbe18c80f686b32b346bf8a608433027c2128005156a0a5471d8e5f1c3611140228d7b1561076e00280010cc20a6c05f8219154a2c8c6b88123018e076c2258b24843302fc14d80050002198410c83ef04320a6c00083cf15023b441ac8ec308710d6632f829b043217442f680bf051e0014000861d0c223b4476182cf1a22011415183271aae2a7c5598291041a259a10cc0bf051e001400086110cbe198430d8425089a112c0228219079e2ab46a28d5702462a4425d80bb093e27fc4bf835908cd0866002844d008a112c21280bf051e0a6c000866100fe2aa41468d570246020454680bb0d261a5c39a872b0cfe1a7c07b821906322baa233c3571bcd10d61488ae287df2ab41a9cd710246031c0edc1db011d0a3e00280010136024c04f8ac714b635fc5564219800a00043308aa91aae048c54680150176031c53a8021008e03dc0fd83111c9d077e24f80f883b702ac05a813e817f110456b407d800a00043308aa500fa2be203fc005000219845548afd00fb36ac0914045829e054c54a8d571561002e57f8e7715b10016002809f013a026c02280bf00163ba41478b16801702fc0008005013a024c04f804500fa01fc14c8e53093a02fc1a18001000a0274049809f008a01f4048807f0cc23bac21e86190c22002c707889a80ff02fc0008005013a024c04f804500fa01fc529893f165501fe00080050122198405f8343013e011404e809300fa01fc047861d0c22002c093889a817f001404e809f008a026c32f80bf1dd22c2c58d8e27162d02fe0028093013e011404d865f1dc63b9c77780bf1cbe389c58240bf800a024c04d809f1dce0114771800101221874308865f017e3a04333808f001622f4093c2bf063e0a8a05fc001000a0274049809f008a01f403fc6190c2210f42ba407d8c3218445898b2316b23b943478b550b462d2422184451a8e15d2022c04508822b5c002809d16160d74000804508820014048808f05423972022c005013e024c04e866116262c8c77283430f6d002e022800480132c442188b16800b0024002865f0cc2002c03e8e8b00f202fc03f83431316170c5b1852106e62b341b4896e80ff002403e8e8b03b638d45958b27088610dc58c407d8016002400081df00fa15a41508d9d00fe2c7c2178b2080ff197c21285d10002367433083430d4e0fbc047846712ed01f6093800b001201f403f84250002197c1a9843504322b9c5938b1f040e144425784991512030407c86a10e2a1aec6da4435800a0d7e72e835d86de0a8a1a9c1df024e002c00484250002197c217843506a62c9c59085ef0a1d0d4e0048435085e076c002834306a625c470b43538486198c3308b4d1abe09f452e825f11b9077e0058009084a076c00280010c3a18443308b231c3a0d0c57781df167e110c5a484311dba373c18c83271259077e00481db085e10d45a4897116a9049e004842503b600140008b13024e0a840ef8d9d085e2c42093c0051616076c589800900021874308865f024e2c3c6d18431162e14846d68373064e0a8e6ba8dfc824f00240ed8005085e10d45888971162d002e00481db000a000430e86110cbe002c7458079017e03f421b843314aa397c6cf852116320dcc67c84431b5a0c9c590811586d237f207ec61d0c22197c5958b0916c6397c2908373159a0da418f8dfc817f002474581db16b22d5421b84331632110c5a440799b4a2c6a005c009000a00040058af900f238041f684311d362c1203cc4351d6a2c0c582400b884a03d47568eb6801303f40ed800500022d0c0058e5f03ce020434a87370d4a1afc03c8127001239ec6c181e716860d0c08b81150546001c05f80c1024a092c12d825f04ba37741af86c10d1e168c3298dad16790026093807903b62d0c07e80050016397c0f380810d261cd4344800916462cac2d18b211abe10ec1ae8a528013049c03c81db168603f4002800b1cbe079c04086970e561b9c34a87370d7e1a94000865f0686045c08a8009000e02fc092824b04b6097c12e82a306a60d7c3478ec914e50d7e53d8a6115c200f41af43538cc20d0c32f898b010e10fc21d8a731b22199c0358a7b007a2b82151c65f0cc2262c33185fd168a2d62093c07903b62d0c07e80050016397c0f380810d261cd43648b0915f2079c32f836f06ca086c4db85bd056d01e60ed8b4301fa00140058e5f03ce020434a87370d7e1a947058d1b0542076c00280010686045c08a8007017e0494125825b04be097403c8441011e15740568a5f0ad20f5452b407994f2296c56d8e1d007a021c035400b83b62d0c07e807914d6020434a86970e6e1cac35286bf0d720d4c0058acf03b6090c6c18a6b1686)) (q (ReplayFast.packedGroup 6 0x1e40a78147008a2a1c54c8a8f14fe14846bf85fd1522107c52285d9080a1f6203cc023001201f4535809106a6355c03c85c51b4501e60048a6b004601f40488d570c3a1844193809d0486083403c84310866109c07e8b58841b38cc12d86610002048c05d8d71024a0d4c6ab80810d261a5c39a872b0d1219fc34f820d04323aa402c8a4d008e09bc6fa421984b6081c6ba8d50841b2a1c1f78ae4813b198400081230176355c34186a6812300140008ab5089e2a8c5558aa9153e10cc048814f008a36b453e4091840e027400280810d261cd433f809114fa0c641f84091840e02740028091018a37545324091800a09140238a9d003a00940c9801b06f62a9a03ec009004601f472f844f1aae0d4c27d844f0002206c1da86790cbe024410683cf1daa0864287420d8cc2000409180bb1aae206c32f80fb01021a5c395869f041a1bec288420d879e0862048c44f0cc2000409180bb1aae0ed433c809101021a5c395869f01f608342d18b5301f108360ef8b0481f7119c54c4091951e2d3424f8f0280ff2c444c18af680fb38ec004c023000a0004330807d0122002470e82a10ad22aa46b88123011e031c1474009812201f401180050002197c07d8d570012053c0a98147008a147453f8511094a148454983e51db90026011807d012203ec6ab800106a6198409180c701763abc32f80090a2212641068a8315da03e434e86a10e6a1c5433f869900fe0202106c07d0cbe000400485110932008c04880fb1aae35c41a986610246031c2ea829f01763abc1068207095e36d40c786bd1db61bfc34386a300fe2a3c18c80fe80ff187430883270046197c213807f054614841b9420d8046391c5438ec7041a35aa004c02300fa024407d83531d5e00245728aeb1d522bc4703855b01022bcc349821f0ce90026011807d012203ec6ab80011ae20d4c3308123018e175414f8eaf0012081c25786771d722a3a33bc18f1db636d421886bd152a1bfc18c8d968013008c00445d59d5e000432f86630ba2023c14786010aee156c7638aeb0a3a3af454644af9d722a12004caf7001238fa07dceaf000a000432f8aa315522a7c04e820701f614442578a7d029e3ae207dc00500022aa47568aa1031e2a8c04e804515621ad476d409180fa008c000866101f635c409180c701223874150808f051f02dc056813e812301f41da80fb1aae147401183530c3a1844757832701220a7c1478b110b8b2bb475e8a8e8a3b001400086110cbe186c0a78147008a29fc288850f06b3147c25b43538002026c04e8da91a850a3e1bc842f1d5e198400081230176355c04086930d2a1a5c39a87370e5619fc33b869f0d720a3c1a98a831bca03e21a9c6610002048c06380bb1aae063c006802114de298c10383191aa90a3e33080010246031c57b8a6d1baa2b8a048c6610002048c0638017001e00546ab83b50c32184432f85d11c26023c12c85710b1a02442f5828f0a22143c71e83af15810a3e75783b5000a184430d804509760a3c5888aed151e2d34103849f0632223a147c42f079e2c045778b31162503ee03e8005155603ec2ae83d5156503ee01180051546000432f828f0a1e0f4c557851d01f50a3e0028a9f040e0a3c14f8aa1031e10bc144809d008a3aea147c3b5000a1864308865f0ba215c42f580fb879e2ab203ec023000a0004330808d084a1104226844b051e011403e8d570246005405d80c704b2076c07d8b0f151a29d401080810d261a5c39a872b0cfe1a7c6ea804701ee2bac0f3c1fb062207e207dc44114d203ea0edcec103ce2bda07dc6610002008c03e8123018e0014226804508820a3c2128eaf01021a4c39a867f079e01fe1478aef14f23754589407d800a11042258aad079e2aa2011c005000219840ed8023154a2cac091801700fa168c590844307fa2c7c21d83cf164501f6011807d052e2be2011c1db0002198c011807f1cbe0a641a985c5089e11441fc83fd1cea3baa03fc023000a0004330807f01f6110c1fe8aa9002e048a07dc07f03b629ac01180010cbe19842ea8d5702460d4c05d829706b2144424c86a70d82168c5768a8f031e0c6474780fa8d83355c57f8a85029e1a0a353ca9916122bd40a78319031e3a3c4534359852e198400081230176355c002804506b21a0c7008aed151e063c18c8e908d07198400081230176355c21985a315c62a1418c80f70d421c5434c80810136024c55d8d7f149d0d6600280450cc2000409180bb1aae2d8c4538e8b0d421c5434c835901011756002800115522ad454f8aab089e10cc73b826b052e3b0c54e8a47008a062c10080931d750d6604d809306b10d4e3308352889f00146cd402380020234011844f1cbe1a0c55b8a970b46175459e843d16911a0e04681db1cbe17146ab86610002048c00a861d0c32184435345c5800a00045568ab51ca6386a227c00500460864022808d03b600043308a6b00fe2adc2278d570246005405d8259152e168c2e285d58886394c59f45c58d820a3c21e8b3c889f2ab421e8aa88433023400280010cc210fc7028445155a2d2409185a3002a0964580407f8c22076c77e4023884a076c00280010c321844330809f043201fc02286cf1cbe206c0118d570246005405d844f08862a342b5822b0102393c34b83110d05113e72f881b000a011404f8451084a) (ReplayFast.packedGroup 6 0x293c017804d19b207ec568818b03c50a3e0008a2d016218643088b010132293c0178219809a08d42b641df8cbe2c1408bc66712c501f630e861100120c9c000829b022e2a9451280b103be2a7c53e83190c22186c0028aa9097601f455841178012045c10c844b05360a3c1db42198c3a1844193861b000a12ec10c8ae7163e2c9c544849f062e25621dbc61d0c220c9c00086611456288c3668a30822f0a6c30e8611064e00045168af915c62a140588319022e077e225808e822f2a14308861b000a2bf425d8b0500fb127c4ac400980fa00246cd810b03be02c41db807d0012366c0ef8db90216045c24e43ef8252294a08bcdad076a366c08b85a30d1e367a08bc34301621984566808f1b7a045c420812914c10ede0f080b10c3a184418f8105001e023c15f8d3283bf021c004807d0216077c3728db9089210f4255852519c10d4e1898af483bf1844004861900fa079c6dc83b5087a077c5908b4d16a20d0c3338db683bf14a43298d8303be09162d18b2a83bf19841a1868f130a1464566410b800228dc07dc5a31481002614d8009016a023c00480010c3a1864308844b0216289418f8105001e03ec699410b889a002403e80230c3a184433081df02162c9c5788343063e0c4c3ce41df816a000430e8611146e2c8457681e103be0c7c6d786dd020a1cac00786b91a6607ec6aa41e19b7a33920efc3631b5e364a085c425001202d403e802303be1cdc34a86f90102042c372849903c213e2085c425017e000430e86111472116c08584f883bf112c21280bf0de209140ef8b23163e0de41f9840514a609be0178cde83bf10940ef42458de21a940008f0f1461002605f829b004600041228a25155a2a6c05880a30012023a122c0bf00fa008c1228ed11b5a156c1378af1169a2b245aa8b61031e109c10580a31d7509be05f8dad0a520a6c000826f068628c4147c0b1011d09be05f829b000219844c28d8b011e12ac0588a3b0a2e28e2122c0bf00fa008c00482190419087e5a480a3158908661a186610f6d083659180a3157d077e37886a51e1d049e0008a27014628e203ecaa100fa077c0008a2d01622be404780510c3a184409341e18a2633820efcaff161210cc01181df03c202020f3cdad0ae907860008a2d016236e41da8d83013237220efc001145a2c2421980b115f21a5c34c872b0e2a1b9c37e81df15160de41db84990096003c08341df8866199c27e84990dc9045e01780b11b7a013415c8dbe821b12646d940fd806a014e11a805280fb000451680b10536023c57f80bf1602109c57c8001145a008c30c8611089601f40408099149e00bc69a80fb846a15c203ecaff15fa0de42138001145a02c434a86970e6e1cac37886b907e60ffc200840515f6293c01a806f1a6a0b1405d8e108047008c146828b15cd008e21a8af88013113421280bf010200241b8802300fa38a4552407d884a020434b872b0d7201f40fd80bb1b6a2b9a05dc311054501f6212844b01021a5439b86bf0d4a021c05f829b05c20b642f6825b1ca20d0c03ccb23163e0f345944023884a020434b872b0d72008c6fd8a9e8047109404086970e561ae434a87370d7e1a9430e8611063e008c0fd8d5505462b9a011c08705360b6412d8e51068637ec5734007800e045a004c6990e2a1bf434a87370d4a109457c8aa116022c1455d851909f212640864005889a3b42000c005000219840118009154a390c6ab812306a6005400b80bb00f22c8422183fd163e023421284470876111412c8515164e054407e4079800a00247218aa50cc2000409180bb002a008c1a98e1f0cbe01e45738e5f15f2076c2d18b2b0542024403e8151028a2c9c55f844d0a42387203ec07d010102462178e4080fb1a4c34b87350e5619fc34f804703ce03da03cc0050012390c55286610002048c0638a711ae2049401183531c3e2c2c6ea86810e6e1a2c03c8151028a2c9c55f8ef91afe294c202805a80f3008c0048b0b000a390c55286610002048c0638a7106a6375433f87350d3a1a4c14380bb0cbe020407c8425086212642888b268013008c00280010cbe002422180791cbe076c03e8091008a111428883fd0a3a0df46ab84a716662aa2048c44307da001400086630cc202446a08da31552048c00b83fd0876111459f85fd1bd6367a048c0010cc203ec048812306a6005c05d83fd084a10ec22280fd81021a5c395869f079e2a440ef8b548123001404840fb800a355c048c1e1000a2ad455186630876111455685fd1bd62ac203ec65f088e0a846a58e1c80f3002476f8443000a000422383fd002e0df46978aa707922aa2004c00900f2397c2278d5709f6002403c8e5f089e19840008123018e02ec00b801500460d4c6ab807f103601f432f80911a822cf45478a77004203ec04084251dc23a2c2e18b49169a14841b98e9d19f103ee34986970e6a1cac33f869f008e03e407b81fb09320c4407e4091801201e472f844f0cc2000409180c70176005c00a802306a6355c03f881b00fa197c0488081086210cc2138b6316b214841b98acd06d21f0a048ce5f01f61a4c34b87350e5619fc34f80910b462bf45368df900420c4402380f903f6126407ec1f9013b02341e040918d261cd433f8a7b168e0084023821f0ac22d9203cc07d0012008c00280010cbe198c53580911aae))) (q (q (ReplayFast.packedGroup 6 0xa1c1b5820505662c9c226800b021a02042178b1f02d2063c533850c82d300045188b230166113405082871d2e07942e98168821b113405082870cbe1a4c39a86c9056e174c0b585d1053e2be2005cb0b157e028400586930d2e1cd439586c90dce043415b42b38cc210c46a8896f04b6091c6648af882d302840a180011462197c28785111b5a144c24c8a89018203e434e87350d521b240b482b3024a04a412d8dbf14a5079622681430cbe174404485111b5a079424c8a890d7a030437f86a301f107f60008a3103f607f4026803315a905ae34b872b0d721a4c39a86a9089a02840a180011462197c2e9845b0ba2022428785131b8e0fbc0b5410d884e113432f85d30bb6174459480890ab614440868b1e88b70a1c1578db4889f02bc6de817e886b19845808a5b0686097c1b288da885719844b742198cbe10aa101c203005e029c10c442b8cce26da1f8c12910910ede2ed8b6486a708e402642cf8b2a0132135c0a50856020210cc001009628da101caff1622198c330851a83cf00bc67341df8cc609f409d81df0686079c330896f11ba0da412f8a4883cf198455e8a51025221020efcaf7149e2aec0948369109105860008661145a28bc7528a26822300141af4053884e378a005c427010202940518abc800b000433080050112020c045814100162a945558a25153e0a440298d9b156a39dc135825504b210cc54e8a4704b60044014811100ba026404a8aad19ce2a6a088c001144a0ffc2028aad19a60b242374053953e0a44555814101120a9433080bf1d8a2ab421380531cee09ac12c8a9d148e062410181de80a72aac05f8aad084e0a947628a9f000228940a0808300a602646b08a4680a70a4410589668017001404480010c321844330800b146204440b0805315f1077e04c8eba82c3002c24e81118016000451880050116020c044865f0cc21744088825504b20b2408bc01100990446011800b000a1a4459480bf16462b9c59080011462020c0888d6114a504462138a67028202641058eba81ff34fc58e400b800a0224000861d0c321844330800b14d603fc51b8aed02220c9c5478319022e2bfc029c05304b1045e5768b5102821864308865f0cc20d0c0c789330cce170c2de8b4d126207ac0ac856d0d7a17dc37f821f1c89044600580ff16a200140ab815f1cba2b145a6866702220d0c57f826b14b204ec0948daf06e2079a088c65f0cc236bc49940ff80160014044861d0c32184433080ff064e04440ac816104d6096409d8053000228ac5118a27022e287a0b0c0050222056407f800b010600246b0861d0c220c9c09d81610686168c3308af5159a298454c8319025220aa0b0cae3149e2a1455d8117863204a441a41118c3a184407f8327001608641da800501121864330811104b2014c000865f1456288c5208a3d0632045a029c0530ad90446088834306a637fa088cb0915c62a1418c81de8017086400281410116022430e86110cbe02fc34885d102222bb45a7829102c20c9c54780c106323a4c3308aff0016095410182cd0592221c44441619692022c1ec83e3165e2d2c1bd84ab07810446002808b0cbe02242e8861d0c22198407f83270222095416682a28223187430880ff064e0014044808b0cbe174405f814101060004011816102b20b3c1db834307e22a0c5158aef1572030401784270146020434a87370d4a04440928add059201321f8c3131bfd0ede0ac8141010600045168b0115762b8c542802f084e028c18c843507e10b3e3318661083e04ec1db83431bfe113c18c8aef15720b3c526444f8cc229fc54882cf14890ede5808abb15c6293c542840502520c6441741618c3a184407f8327017e00140b083b70546022c32f80890ba202fc0b882cd15b90ede331844f083e0edc1a1892a876f2c045718a4f080a0c644a142cf8252101441f428f8a5200043308a3d1472289c28c898484331844002808b1da23bca07fc611000a18740ab831f06e20a8a004c001051e28b2002c0010cc2002414b82590022001407f8219144903fe002866100120a5c12c8011000203fc10c8a3081ff00143308009052e0964008825504b609ac73b814b059e0edc10c80fe80a702c40088052843302c430c8611043103fe00080ff146d0ede05c843d011d03fe0008a41086603fa167c0051b71079e32f8661107a20ac1a8882c800b0024167844b089a198c13580bf083e198414b82590486184430d800516422c8c7778b27163e079c2028a890976127c4e442cf852e197c16785d0800b001405f8009052e198412a825b04b209ac73b82431d6e0edc0f386110c3a0c9c76880870cc20a5c12c801104aa3524151444f8cc6107c32f866115222914202897713a60d5c4a143b7800203fc51b41e7802a1874308831f020903fe0008a2b147228a450f82910052101403ec09900bb39fc02e40098c32184400480051b36052c0a4824903ce2a22002c07d154a053c022800514f901f60a5814904922a24002cdad00090026004807d1b3603fc1db849c886b07ec02643b78c3a1844193843506260eda1a9c6530d1e0d4a21ac3431bfd0ede18a8a82851f000407d40ff80fa366c30e861100120c9c01180010cbe28b457c8aff15c62a1458480b101820c642198db903be11242888499166a03fc35087150d760a3c2908abb012a) (ReplayFast.packedGroup 6 0x10a059c00700fe02cc07f810b99ca36ec69940ff8c3a184419082a2816700241b7407f805e0d0c00480010cc228bc1b7836512dd00be0028e5f0012001c0008663145a2bdc017822506de09ec1b2826f1bae2392017c0070002001472f8a2d015e35cc0028e5f00122bdc003836506de2bfc32f8663149e00bc5848219160a14842fe8b01083e1764202899a805f00240028e5f000e0dbc0008a2d0c3a1844150802f002236ec0fc8ce5064100be0008e5f1a6628b2004c005000e00bc004810b00f308a405a80508013001c05a80051cbe000451682291ae6001472f8a4f000228b457f80070c121874331807915a20c2400480311b7600d45368afb084204b41818407104d00be0028007001601fc017800880ff08a42ae80b50532397c30e86110cc601e413f82dd0012004472783211cce055c047407984523662021c66112de262419b8908801715a40008a35017e28e42ae8042801308a405a804c800f001472f800700122c8457c824516162afc0508143000228c472f81db0cbe0a842b48091163e002c22085d10ba617ac59483c7163a00d466981fb044a0772005c091157e050c58580a11cbe076c2b48b1f01021a5439b86f106f2100c5914009800e0dcc0028e5f0002002451b820315890026002800706e600240058079022201fa051c19103ad01fe059814b06e6397c0ed8af716122aec21980a106d201fc017804d03f608b41128b070bae077203fcabb02760fc452740798016001400383730012397c03c8343014603fc69e807e81ff109c2198b5880ff198c0028e5f000e0dcc0048113044a09ec11681fb001601e40a581db01fe01fc2d183b70869044e002800706e6002472f800b00f20d0c051804e80f3198c2fe8af716122aec58083690bb226ca005c005000e0dcc004814b1cbe076c32f82a10ad2002c22080b30ba2174c2f5807902230d0c0518cd081ff03fc0888abd012e2922088c0a1012a294207fc0810d261cd434480ff157a2b4c52881290052098402c40ff9bae353a051c661006200bc6dd8a43108101e657b8abb1d6e2c1c05080810d261cd43648eb103f6084c6ca8ad08017001400383730012397c70e808703be00bc02681f30545002672f8160800f002459080051cbe2be400382448013001c00580050532000430c8611001228dc11481130012000451b80b1000a001c5a88e5f15fe052c28a866300f22d2410f85f9085a020405180b104520a6434a86990e6e1c5435f86df1cda03fc74f40a39cbe2bfc0008a37031a2b6401982ce8013001c00580050532186430880090452028c08881630227044c6e1807882c7168c6b18acc822302c41148e5f157602546b98a4e814700140058007001208a414c80a3022604442fb8078822710fc0588663009a004c01780351d863334210850308d9044630c86110ad5028e0028e5f000e00240a585150cc6028c03c85f90222158433c8080822302c411482990d2a1a6439b87150d7e1b7c07f82d904b639b40c682cf0066168c57040ff816208a40a583631b260c4416780111c9d028e72f86631602028c57e80790ac217e2051c0b10452397c1e1811280f302c4114829906e20b82004ce5f0011001e00580050532197c05f844d0ad217442f68079000a0a6432f800b089a17442f68569017e001c5a48b3d079a2d3a003c0050532197c005844d0ba217b42b480bf0b7603fc11480b106e20b640b1800701462b1c56183cd1d31028e05f80b1045235cc051400786860a3412d81110296020434a87370d4a1afc00341639cbe05a458041139a7e2bea051c0a3012a296a088c42f084e2cfa07fc001147228d4021c3cd147d002e0028e5f0492002c5908af9048a2c9c2188001146202c41148abf1cbe02fc2b48b23041a2c7c0b1837901021a5439b86f107e6100407f400b800a397c32f866100162b145a68aff0686010c5a8866706e20d9c4ba4043800228dc0588229169a2b1433080bf0a522d2428c8049006200bc6dd8a431085002e0028e5f00160dc40218ac9160a0d0c1b3842a8087010c1a1868f08560d9c56640438cbe2c2455d866706ce26da005c249000a0a6472f86090c22198405f800b016215a4021811104520dc416c82e104b617b432b816b0226028c55d8343131225bc19d889a82d719845638b0106860d9c4b7411381021a5439b86bf0d4a044c0b4cafd079a2c1a089c343000f001c7364111851a2d0458281631601010e14c8425085e2b2a005c001145a0d0c1474005801600141af8aa4801700140888b210016010c0008a31015e182430e8de10972368456a830914e20c0c3c8404380860dbc0ac8001089e28c2021c001146202bc5858ae70cc20924593836f022605a457c829f008609642ad801103260d4a0b4cae7000228c40b4809703ce294a0b4c18f040a10c41438eba822708145938249000228c40578287164609ac34a86970e6e1cac35286b902d22a2406083170226078c0928a6702fd05a605781e0821b00d4668400b82222b9c0028b0b050e2c8432f8abf028602840058b2b1c6a020434987350d521b24086836b040a0adc2e985d91646335c289816c821b2afc0a18b0b01422b9c1438e35000228c408680b31bc212e40fe8ad503163aea086cb2716562afc58586630bfa2c8c29485190bb2281a005cb0b157e02840a1837315ce)) (q (ReplayFast.packedGroup 6 0xd9c03c443985da340221ac6470a02080a219c15f020910c614d85ed05b910be2fa8664885b03b407980c91a0110ae058804a885316bc332441980820eaa1b4cdd30d5508461b48210882f0a3435d44038812016a1f8c43d08d90136054804c87df17c433243b786f60eaa1c1c01907590e0667681d686f3189c33243698d760a3419e436186f60eba1afc38106fe189213bc03904ee1064037426b808e35a4135435d8c8e1404106435b9ab61a1c0234353816e11b2026c04d08dd0c96083864f063d0c7618e861706490d36018804a869710c46d843498aee33f21a1c03d19f50c661f28cf2861f1cc4394430d8e621c1a185c7390d850c2639a86ee859f1b8c36342b78e021bd2159c7010dd90a8e3908710851f1c8438442878e7a0a1a146c7150dad0a2639b86b2850f1c94303409b8dee13c2006c67b001901e604d807884df0d0c0a5828d06b509ae0608d80814f029c6b9419d8c820672124c65f0cb1091601e8d02845f18a42a8421f8c5a0c3210cc65f0ce5084e32f866e841f19841a5420d8cbe19b2101c65f0ce107f6315849083d718a42a741e78c52155a0f2c6290aa50786314855483bf18ac24b41dd8c56124a0edc62b091d0626315849482ff18b4185416d8c5a0c3a0b5c6270cad05a6313865a82cf19841a641638cc20d220b0c3ed000905162148438808b052c0224001800237ba0a1c62d19dd04d61c18cea825b00045204129800228f2093c0011475045e0008a38822b000451b4113800228d2088c0011465042e0008a2e81ff000451640fb800228aa05fc001145102ee0008a268167000451140af80022882050c001143d025e0008a24812300045184081800228fa03fc5b30cc901e66f9804680a7055c6b7404d882e1992024c5b704f5008e189802280871b2c35f40338066337a017c1590a3e0602011c2910296364c6aa86b90e561b72005c313062a3022003c6e10de50016005800706de187430880051aae0c841518b208017001408780070002002c0aa8d7f1ae20494098802f1c8628c45858a5314e202bc04b80270046397c57c85a304be2cac02c82a10ad20244346808f163e1cac22686e71b622c9a011c005001605546bf802f14a635c40988a71004e043c72180071616000451886610246005409286110c322b9c18b82050046010c57c8e3304b2399414f82330ad9010e14380971aaa097c44b4023805e001c5858205000a043c72183170c3a18446ab83211121002e002810f0c3a18446ab8321000e0dbc005802303f600bc7218abf161605140218ae71cbe08940ed8af915aa168c12e8b2b0122363a021c36b021e390c18b8936805f0014003861d0c22355c190835c80470014003800b000a00bc01180830099008e002802f0cc235c409180c71a6a04fa005cd57000218743088a31145e008c1448373144e002c72f83270229008e0aa8d71026204946bf8d570002197c5178a231bee287c5108289029e009c01180590d161cdc34a8053010228e421885211479008e000825b04be38cc516400b9aae00045178ddb1446289c0a783690016288405e802302ba28f421880810d2e1cac34f80bb01ed008e0008d571446197c6b8812502ce1ab4357872b0e2a1a7c34c80f90102126421284310a2228f2005c001145a28bc3318135143e09f412f88e4800f001c01182290015008e00380051aae187430886610046055409180150bdd008e0038e5f000a355c30e86110cc60dc41908e6b0e3e393c13f800b002202ac026400b800e397c0008a37145a002c07d4007800a355c08780010c1218743088661064e001c0aa8d7f1ae2048c09880150092010c0118e4314622b9c5298a7115f208bc710830b15aa399418b80788047355c0aa86610246008c00780b5009501e618188c68093198473040438cc2001400381550246003c05a8d570c3a184419380010086012451840438cc20554091800f016a355c0268023800228ac51183190f4d001e002810f0002001c7218a3116422b9c55f8145008607ec11a8317004638cc14b82c91c71008e573802315f235542d186bd16561bfc05f869b164608341b040438002010c5184007800a355c30e8611064e001c058802f0095010e01780b1009100be01886611c9900260198cd8800f355c000865f0cc228ac51b8a2714460a440a38319000e29042d18a2d052e096400a8d2f02ba258c3338a3c800f0004330829b017e28e4093842701021a5c39586b903d606240c782591459001600086090c3a184433180051cbe001c5558a251542366c1508569155210bc0048aa3005e010c11682250cae0dbc03c8a9c80872a8c0008a25154a1874308836f02160d9453e8321062a07e44448191041e2a72017caa3154a397c550828d0002289454d814701420da401781fb044a388c6a8402f954a2a6c551836906e600045128e191546397c5508663153a09ec12e8875042615745594009800e001472f8d9b0ad22aa405f855d155a0f345594007800a397c00086090c3a18443318007001228c457c802f1616010c11682250cae0dbc56a807984f60c2412e88c911ee0cdc472404380120014003802f1cbe2be4590800114621874308836f02160c841228001146202bc150811703f100be00080791461002600286090c22002401780b300fe08b4112865706de187430483090686) (ReplayFast.packedGroup 6 0x3da1c5c38b06fa07840f5859b03a5215642c891910aa139c431491989d213bc4e0485989d6139427688589203240448c8955134d24064c48900947b02b403649af8c6626ba43fc33310fd28ee298858d045d17f621d85fc9473192c2b54a378cc20bd433649558652255251ac32912c1241e442832f120d28ce05c83729463197c3238624945f10ec2384a2d8c7e15d2515c64b0ae928a63158cf6944f18ac3644a2587fa10ec2114a23802e0ff2286c3a30a191c3e387830d0d7d28860458104943f005400b8259011a0ff24bac089011625d233ac675024604f24e4c3370f7d262619b832d1269261e1968936930711fc00d490b8c720d54335490192160cc4480497f88e202dc09d4977853e08624bac25900320ff24b8c5850ca925be29885910ad5259e190893f82b6033408e4933816e11c2482c331120924c62bc85de925b111c2e8492b8e36177248ec4590bb902f629780bc921313d44ef48dd81b61d6a1a4c4810c490c661a48318919301041d745fd888e17f2463ce5906dd230e1cb8c8491631ae432a86331239229e1e08574913716f469d489785461d0c335488f8af61b02443c2cd06dd21d631e820290871e64392c7890e430cc43c3458988a21622380c3d50e011b1e3908724880718ac363405b8132100a013c02700b520fe0ab8106823f19840908017023e20ae04586a387fa0012347c29d198d0d6e6368c6707922eb20f4c58f02d503de17a831e817b06ac347407b854a0dba03bc5970d3501d6310857080430c5c10480bd004201dc07b807b00ea0d6c0f44077804208243518cf11ab61a140f48077008d209e177820e8e3f088c38f47d989da13ac42b479d8fc21c5e27587d28e0f15ec1484589879e1cda1a4c58906910c662c48bd506322f6a2c4c7170e0d0a462c485851185016600f805883c71aa42ef418b83160a440f147478c4a0d7c39ec53900351ade3188cbf0cd10a261bd8ccc828f06646854059812601640234079828e01e20d8c18b03c606c414486b68e73120c31247378e6e0f6c1f08ca48e6f323c1f38c9280b704bc04a805a8e6b187c0c4473189c21cae23c81888e030f34380400d801a1772394c24719750f461e883dd17791c963928c9107d2324a392c3df07c2329a390c3c907aa0f4c64e471787a60f3c1ea8cb08e2b0a2c6da4713979a0f145e2471187fa04560b081148e132f3c2038b708e0f1c1c1f283e7194d1c1e65183e919491c061e38bc08dff187c30984b68ae7168429881e08adf15cc309856e8b8b11e42e246fd8b6e01a421146fb835a150a37cc63d02d51bde2d681ea8deb19040b546f38c8605aa2f5c5b5039a17ac68046f18b661542377c0ed02d91bb629885708dcf0bd410746e583b603c2371c035009d1b863ac874d066e1d1a36fc08b010e061236ec6490425066e0cd81f88db7032400882f101d51b5e3168cc28dab04ec716813e8d9f07d418f46cd820e0c9a365c72f0e0a14f20b4c63d1a3a17940b446c98cc219922e3c5c704311b1e23c86c38c9e1892360c3970d7f14bc29e46bd8c92080a35dc3950afe14f235cc6310ca917b611781eb008217b235ac64f0961181e2de852f0c0e1692359c2f301c2087a357c5b700d209f2356c71b06de0a942ef46ab8b6a1992354c30d0e391a9e0df82788d4b30441898c0a8d4318fc68f42498c8a092234fc5f306dd1a7634e8be508022f8234ec405080e305a34dc63f02d51a6616e837489ab13542ed4497892e086234bc6211a011a5614786d48d2713442aa46918a5e14fa347c57d0a7d1a3612383470b4e1a2e15186da8d1300241ba4687816a088c0c8829903ae0b74341c5ad0cc91a0601d806e834322c41ca88a8833f067c0d086248cff02d40ac808e84d30a5c134819304a119ee00b866d197a03b2102c205176608246234205843a081410d8ba6829f11e40a746798a5e150233bc5df001b19f43994007800e003233ac03d01e1016673880588ce7034c091467196fe168c5bd466f8082006a336c53705631934312424b80c609f2021c2850562010c125465b8b4e1966121816284eb09d4171c0ab00dd0b6e171808505b5195e17a816281e701a409f40ef81e6003c07746538b7a19aa304c6151a3d181e29e830d0e1d17c60d28d00876716b430043a98752004c1d942cf8e260b3c13245ef815a01ba2f6c37d075517ae31081e08bb7190468f45d9839a087a2ebc2ef043d1756177817e8b8b0e840c445c38c9e0c822d5c47903b916a60e3816c8acf08bc31485638c3219922abc61f045e07ac020837f0755155623c81fc8aa70e840f045518c5a19922a7c4bd0a4914762de85a88a3705ec1b845198a6a006a28bc1bf087101fe314807e8a2b0e3c29e450d81ca062227ec5350a66006a0bcc52902e705e40b9808e89f7039c10f44f9859a0dca278c2ef02c512e60c98252893b039c0b64153858a0dba005c49d00160c5c62541518a5e16aa0a7c0e703f905360a781490299053e0a78c0302a230820a7c14f0296054c602414d829a052c60744af895e31f41ef8c78895f0f241e98c7a893b002c60644998b6e108224bc50b092b191c10940fd816203f2249c1d503ae0bc40bf449185ba0234237448f8ac6159c31244679b0a04dc01b827504e234ac2164387870e0e14312434d81620d3222dc35f0755113e23c81da80f3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x99e52d89f280ab14bc39f87430e0a0c2c386867d0cf2099c2d280550bc10c3e18787f6850f0a1c38186908c73179437c44f58b7a225a187c30f033a11d627287e0861f2a3c3fc89ab164618e43f68661061e29dc555430f89ea18dc52a830f11a6257c0d68ae500ee2242187c30f035a1e02187c4f50a5e0c3c3a08aa50ff50c3e173830f08ea150231cc9ab1646139452a866111fe253c478890914ee18e40d68b1d15ca01dc4574879835621e2187c2e70c760c3a4d5cab50cc22c3c4d58ac3151a29dc55d4a8d92422a942de87430cfa24724d5ca8d13552c3e55a8925156a2c3a546c2ef104e2a340bf4ae58b7a15f43348dd10d212a965728aa493572aac4d584e50c82189c3f0847909a62a7c2aa80df01ca0e6c54a491d8af624724d5c9ab16272a3c3fc4aa5964a2caa02ac055071e0fb458949ab8f022c8c3308a7713561fec1558b19164e2a9431c8b2b94aa2562593cb19055618dc552c5bd0cd21d0c33e84590bc126ae3308a77154a26cc27289a113561cfc3828ac7121a06b42bd8690935726ac592c6370b7a19a2591cab50ffd2c3e17784e5158a27aa132caff161e0992590c4e5129d2c7e27288f0963313d43f64897912e2c4629785a68bdf17bc09d4ab58c4e2a3c58886c90b5e059c08c8d1d156a125c2dd819d162a2c6458ec4e513cd2c6658c8b1b89ca279258cc4590af6177438d84e511e21c140d68690835306a43af4b178d52178a58ac4e512292c4e228841c96232a3c3308ab511fe189c269866502d216e2587c1a502852c361af83ac95db2bb448a4b0b8b721992584c4b5096e11242874b078542066a582c1eb0082074a558c66115612c0e23f8cca892f13c424b82530326050a24bc08d053e125a580c3330f3d2bfe12184f0946311fc5184afd888a0fe257dc1c703c92be623f862495ef10ec1fc47ef87da0e3c20d44bf897e1fba3efc4c30fbd2bd607181d1043d22d64ac832b11692bce4a7832b115d2bc64f382ab11e12bbe56e803b02792bb654b89a0921716f44854aeb89ca27aa573c2ab0bbd276e19a88ae93af27cc27589da8e3313ac4eb465b8e361c64386873b0cd2180c32d451d8e361c3432c851c95cb16f431c8668929b0cb44a64905920a243a571c53103c92b862d68a3a94bb16b40f348ff94ba23fa56ec139027a02a403749e3802200641d549bf806a08ea47fc9e309ce26fa158c6290a620ac243fc59b0392079a43ec87d066221fa43ec87d067623fa56dc44309612b660298cce95af133c4d142fb841e0bec17e4ad5899a254244ac89506520cac4524889866e0ce4196888895a70cdc19c8762927b201426487e8908724f44214ad18b0a1dc2500ca010992133c3f44a0195a213345004ad193c2131c4f84acf878215ba500c4bf140124464888422959b1b9c08c8acb820e0c7255ac63d040634742268ab4959315c42b581f10ba12b1e1778ac581ce05fa561c92509ea246a006c457001924461fa8470920f241c4884ac18f2613143c74abf9576247a441c5850b16220a55ec4e103b52aee27389129573139c22c89ce85fb0bf400d8ab78236083a51ac6e7023628d2541c4c70fdd28d63738a830232041a17ec2fb05fa006a0b3c20f0c2e059a49eca351279288622183f9144212ea51ac36314fe28d249eca7f0f95061609c813d0152061244ac895066a24f2512ca2508412ad6285815d1531059e68a816715670a7c1094a8385ea192454183269563058c68686248d0718a43414aaf89ce1e82556c131041d2a3e3fb8a8f1557139c3e94aa982ee0dca553c64d03e614c42c8856c954b13d44d54aa38b5a0de2550c44108e12a7e23c84d303b52a762b8856d1537112c1e04a998112345254bc329129d1b16362865904c903de32b864f01ed2a2e17a864915152a3e3148a8e952b198400d82fb0e8d2a4e3268a4295230df41fd4a8f8b661b22302c60506092a36098837092c325844da835514252a2e07b81629513193429c8624950f02ac0354a85946a26d2504ca0909d221aa541c14702c52a0648f84e91051274e50584e713a529fe19b898694fb15fc267853f14f7331432a4879835a21e2437c62b0da716bc36445418da60c34182886f0a81276629a81b7045d265e2d685310b1a07aa438c64b0c4921be1c780d903112176437885d09ce21c2437c4ef09d2276242dc86f09ce13a442d4845908a265c277884a908b139c274884490df2754277886e90e719343a3485f90be276c277887290bf139c274885e871716b41c54a79922a0cb44a7486193c613a44304a778b5e0de253ac5b10d9129ce22383f890cb13b443249cd89d62732432c4e510c9296621d8a5894e313ac4e94a6f86fa2322536c33713292576196895c94d70cb4469485983e62162534c4eb1225299e2728a0894cb26d419a88ba94c70cdc4d84a6189d6274252fc4e5123d297627584e51395296e2728a0a94b3118c1fc4a57815201aa52ac2f50cae190c0a3831e94a7190c18f4a51987a17cc61c4a4f89ca20da526c337107514660f3822f074a1462525c32d12a12926169836e948f166c3004a458c9a0c8a521c0f70cad29062318528947f190c48c49c188c614924c4c4630bf10b5616a82c1011d218e326886281ef051c07b46c18afe1b024aac61702d524662cf816a87170064009838a90c7164c0b548598c9a) (ReplayFast.packedGroup 6 0xca408c851108ba14ac09882fd8c1207f214fc06101ee135c3fe416987fe01842d2829f0cc218ac33281691516234a17dcd1f11a50a7e2d2866101ee018431586650b72093c31181fd03b614341cd841305f604c4295424f81ee15040b18167049e0a7c109861505fa076a194c3290262149a2f0c6171a3d059e0b385c78a4a14ac28281728b4b03dc030843507fe135c51a88d28a5314bc2d2451d888e023a27bc23f1c2a08e21ffcac700c1015602a8a128653077c2098524861f06b4143c6310df10186173828705ea0bbc4788060850f0ca4030830f050e1f841ff894f0e050ca64728061061e0a1c3f083ff121a0ca44db43ff8c5a1b4c38b43298c6206b44f84287861e018454588f1050e0ca41ff862d0ba613ac198889687ff0a1c2f04329850e1cfc31686d309d62652187c061061e0ca427b83ff0a030cdc49044f78652018418783ff09ee0cdc2bc88cb11360d9418444f7866e15e4155830912490ca61878061065213dc19b8a8b120913de487832d151624ea194c30f00c20ca419b864514861c82194c0610af20c3c48688e5035a0cb437c89370c5e290a187c0610cc218b4585830f07fe0ca43fd4495926a3402194c579092a23e42de8328892b15e415583090ffd0ffe4db89b30b7a15e4194c6b90e5e12540b1430f850e03dc194830f0662257a187c54107fe18bc4ac85010a52059c18743ff8af2249a194c9b3135624da184c5bd0cee1ae2143c0f7086a28d204dc5010b8d0186030809b05ce0bd417788d2813703dc26a828701ee19841bc85b905ea0bbc194830902f6396c04d4309850e0bbc1844329850e19841bc85b90c723472143c0f709aa03dc28d860f0da60bd417782e5050e0ffc3d383290f850ffe297891b1242240c23b863b1aca223a143c2f505de2bb2030c061050e1ff2186c70512550a1e26a80f680c301843ce409b861a026c45a891a8137026c31b847709d629a447688ab1286160c143430d95e62452184c66106f216e4184830d147e07541d4839709d629a44768995115621e4153858314a10c362758a6912860ca44ca43099342245454b8a3f13b5026e53889ea80c3018404d87fc859f046454c4055936a23dc50785bd00aa248c0d6816304860b3c588405593fa18dc47b89b5156e01544b0820f02c604640a38aca80ab16f4155866b0be2015204dc09b05cf146c07b409b85ce03dc04d83090cc229dc3fd43098b7a0e5c2bd86590e1d026e3308a7707fe144c092809b13be26844f3830915e216f42bd85df0e36196c28e870509ee1afc1c883f285cf198453b89ff11f227ac4db8a1108ee0e5c447870b061a0adc24380d90d8a06b40bf8924850f14bc0d682e7050d0186030879c826729844f4406181ee04cc28d864501ee2adc5218a85124618b4030413381ee2adc313863d00c3083c03081328a830464107452992ee058a187c20d0a5217340b941339562084a030c1190cc21854241835f07120184559816280c3059c20e813300c214a4282808e82cf119422e808e81ef2c4c0b3830f0a8203dc17a895c85fb14341cd82fc861f0c3c402854181ee0bd430b860f05ca188c4c381670e82133c437852f042616ec53581ad0a820cb4273871d123a225a3a0c167130e03dc17a874088eb2bf4510416781ee0bbc3c840f7942e03dc4f9847512ba059a50bc9f302ce11d44ae89f78cae051c55b8acc93e711d4187880493c3192c484c6250e7b14dc39e46cd956e058c107814702321b32323c53903de15c20b3c47502ce1e4a24bca890035059e562816708ea247a0b3c64708ea2adc3308167092e278468089f312121db24f9c3330f51242631689091269278626684c713c1059e32381670c6234040d289f18afe1be24d5c5790c6a249a0b3c47502ce2b143c94929873606220b3c47502ce099a323c475061e191c494494d80820eb433cc01903ad191e5628678892b090c3868b1088eb261c267894d01ee11d44a686470c5611e424a898710df26ac47c89630c6a21ba23ac4750f211aee35d8912929f15fc35c872f0e0a1b024a6c98708ea191c3c8894d129e2a4c4d5c63114d621be0d6832d0df215e44af886f155d25364c3894f08ea261c3c8894d065a2a4c4b1494d88ea261c3c88a8b12b229ac0d6832d0df215e4124895e8c8f261c23a894d162a2a4c53586310a5e06b453e44958c8e2ac424a4987861e1ff223acac508e92566319863512b1253e26287ec926b06d40e2801a8e7f1cfc49a488d913a0cc4446494d82ce2baa493c5f10df11c0e19b89248cf319e438149178b5e108a24bc2ef156e125a484c47f0a6e21c2448c47f0cd9125e32b81471486193c5664167951e125c448890902ce249c1968a8b12c9242654784971635224624b830f151e285c27289f6892f125c4488909122e059c07b895d14bd245e48484971122059c48b80f714952426448830f14ce27c2448c4e5112123c647883370e4123c64c3890c91a72a14491489792be1b4c4a14891892e1c0c0b380f7162a1d061968b208e1f1c3c588473f86621efa24bca8b092e1cfc33c895d092e059c3c9473f892e2a2c18789f112a2059c1968916892f139454581670e062c544a68633098a23c40d686f90af209244f3416782ce046424b4703861e27a237cc655198a1a4233cc30f14cd1786198894e83c715f415781e30d21)) (q (ReplayFast.packedGroup 6 0x14cc1cf81ea86d705ec72d436786ce31dc1b58c2686930d2436947038b5a0e9c43f44c98c42184c190441182f604fa1dbc59b0b5a28ec29881f300b607241db405b8c9a15c2022c4110b5a011426481cd02863404178805a8d9f14d40dd822e8c13172c12c415582aa048a2fec03f01e117c617c81228a3b11fc1c642bd8c9e2be2100cc4117b6080462f405b84fe0a0415e8258808b01142d6805b132e28ec1cf83a70f760ffa264c04507ff182410ec78915a617c202dc0450822265c1ff805b099214741ce85fd043914762d68a3b132e0104298858d0c52341c1d5855706f614740bf84e31c12087449e812710e51326264833b082201141ff805b0cd9147630e86ce8993104402283ff00b6265c264839d0bfa1472264c04508220ffc02d84c90b5a28ec4cb80410b1a18a468385570a3a0bb443984e3009e049a367c61710fa172c2b543ff8b5a28ec4cb80410b1a0ffc0ca81d30c9a1b3a33ac1d10f7519b63b684e50ecd016e2d686290cca187457a817f1a0203740de800514b2016c48a84228bfb222421c451d96022272287c2ed0cd9016e1fc805b11290e2e1cf847b03110d261c583fa84c7192c1a442618e06275a12fc25f18c62fcc1308c3a84bf097c12e826317e1097e5f3825f186d126e1aa835111990b6664d8667193d0ad614b825484fb0a7c56742698cca39a409d405b811a016a07ac15b020d02fe0448e7280b7021c16c40458a360d8c20885ad0ba618a405f86c90cca016c12d82cd121a09f40e781bb000a096407a804f07da25d42fe8283025a042c04880010a1e10dc6fb80450569016e31485ad0cca186c364812506e205dc0b88051014219d402d8005112a17f41d083fd0312039c1c5405b8b5a0b0c134800501221474047849b1036109422281170bf2011404c854b1cfa04446e9802b00b519d630c8553121e001205fc4110b5a18a405f86c90cca1d1c0e682cd04fa00144ba8a1f0ce91d1e1b8817109c6246c6cc8127021602843a3825f01fe24760c982569237184430d800905ae0b0c00281270886023c5008445096106563108195160920ae0ad80cd020902fe20885ad0c52243436486650c320784415817709c6014409380a1017e1d1c1318261021603fc1618254905704ec09f882b018e00fc002891586fa006a483c9070f35243e1fd853306fa0782486c2cd0501241e19c87749057006400a882b024524160738903831223de311817e91cb18a436186290e7e2c0a208c411132d22264448d268f132b4c3c4489f89c6049a44ec89d09ca227a361c2ed0d85234e093855091970cec3ba4325864a0c7245ac3fb00090f1e1e38bca912f16b4314888e912b17f41fc488f8c3a1992444c0dd199521f630b82ed0efa066c1bd85708f77332c3be87ba90f3193418f486f8c9a1d04312480f86f61df23efc4cf1505099e57582668f970c8c068c0d10c491eee06e817e8e7f193c1a446978d2e08ba390c0dd0035104639f872106fa1044340808707f91df617882f300351d0617b87408947128c3124747861e24f23a0c2f900351cfe0348a910e411c9609386648e4316b431486d28e3b045433247178d66087c178801a8e07139427389c68ac7158c11746d3800a199217dc2fb0f951b36327848105f21892365ccbd0036037c0fe46c580d2107a35dc623063d19ae3e68703101d132633589a7099226e2335c4cd15ad0d9e1b283671849196e1a787ba8cb32c643fb463989921f7a31bc03f075603c4176835e8c1329943cc45f186761d7a10ec7cb0f5e0cbc3b94205840a088410e820b1731169632185408193032406586248a830be418f450d866a1f3222ec45508b9017e0b9808f00be1b52219c503020612ea1ffc3ff086511761c984c9192d10ce44a890687ff222443e42fb85f613043e04329883e377c1fa8ce8861f13343be42fd899a1f8217dc4c7133d0b9e26684c713bd0b3e1cd801a853f192c2b64169897213c2098cc1716ee0f3c609405585ce0152030c4b7086612c202ac06105ea01541ff8a7f05ea1c92030c29f026201840b4805505f60ca416742fb85f604c2167c9f714fd04c6030862b02d21b4c02a83ff05fa0c3c3928329059e15fc458872f0e0a083c09881df071e1afa194c62b01ee1b4c330869308f2193c0728b0d03b50c3e07b84d10afe22c439787050a5e1aea17eca8b0e49093e35c8655066e26ba0b4c06105fa015414f824f02d20cdc3bc830f0f990bf62bf805482d30a7c02a83ff00c205a4127857f0a5e0bf42aa81df11620e3c36542fd956e18ac33080e505fa11e4327874703b50bf62bf88b10e5e1c1435f838f08ba076a127c62b0cc2093c58542fb94fe015214fc0f700c213444fb816980aa19441ff884280ab0ffc14f80550c2e0bd417d405580c218ac07b80550da60a7c33081690d2611e407281db05fa193c58642fd87fe1984030862b00aa03dc36981690d26039414f847903b6234c3208b0c82d31ff40b4829f00aa018417e8aad059f03dc293852b059e11842884055853e018431580f70cc20ca417a8ab700aa1a4c23c864f01ca076c1af8a9480ab015403085b9144d046630a81da80ab05a419482f50232015222ec6150d990ca61ff88d302330a7c2f080f70cc20de42dc829f00c2083c08c8693153e04c4209852a823303dc030866106f20a7c2dc8169041e) (ReplayFast.packedGroup 6 0xeb21dbc3b7132d294e315842891cb11ec5458928915b294c65146958b1e1bca174c53f0d2a0ba23f1c64b096d18e6324831e861b16f418686be897f18e425f87e28a4f2b642934305896e031403040f1807e123468380f085d30ba418244a38cc20bd425186e68bc3178468046d189ae1972302c2ed11c9165e2cb82028bd306b438286d10c0a14fa10bc2171569129e25380cc8b03160419987aa8b8317a433245058c8a14142e6820c8b2f0dc41b788430425111622285c0880b2f042028bbe83431a7460a40298b2e0684456401f803e00a40158b8895a70e1c1e04acf8022005407641a187260682566c0e301ba1cf22cbc397034102a62cb86f280e302a403849838b7a2c42345c03d007204f22d3c0cb13050d162d3868b0689125e176850f092d2b1627e81cd14fd1c5e0e68716947b00dc51e4ac381522aee01b806c956f18b43be86a30c49085e1058216956b085c10481ff172529ee533857f14f52ace00c82569563005400781d68baf038c2eb4aaf88f211ec3a34aad8b620b343004aa583ca188410f4a9f874606224d7c9af08712a661768d010b86072c080801a952f14dc1de856a952716dc14046878c5a0bb421c8d2706de0dc418f803d0d0d175e0e585d6951f051c5224a8d8a0e080a545c017002603aa2f8c2f50be12a1619c87968d5718a4355466797b22f743338bba94a724f41ed8bca8947189c32186f31a4a294c19085590946033250ec47914392a0e17980dd0bb129fe2da81e093cf091c4f34a7d89c207f2533c57f0a8527a60e580e9043d257653389e88d8b16dc362479f8c42184c18f465b8b6a070c4ae43558f3e196c1aa8df094e306443374a3f998611ba508c649064126460cf82588117022c041847081a3004c54d40cf819e0342337c35f0cdd057e0af810686b30d6425d493d927a2f0c1e78c96927b0f0c1e48bd2925f24f4475c4cd099e1f8a46fc4cf1421236e6808d2711b300f407648cf8b620b2451f44a992d226ec1a7899086a30d4449c835712e50d461aa8351125d128625484a10c49126e24d88cf11b60d5c475449b893623641a788de8cb71e7c32d87cc8f3f1e7c3d84a6d866225a23b1c7630fd529ae081864f096923763ed8a6d0f15085e10b8c3304422e1210bc215042e2e9a3cfce890f3d1d8e46e879a82cb1db43b181650e8929a64ab897d069e26a2532c3cf07862f12530c47910e1297e1698240814b029402147378d461992374c0050aa119c630b86210ad5127e0f9823e87ab15dc1ea873680eb185c03a434b8ce22dd20a4cb970b462ea207cc1490182127c1a586e919e203e228cc5b30a31296e2d981ea94b316c41bc473587421cd42a949a38afe18cc5054847934613a44234a0b94f61afa4d8c57f13ed21064c284e9108121b643684e91415181e211841f071e0fb43034849909213a44d84a5584fe2946055806c949714d40dd8552947f06fc13d4a3b8af60cfa440c4e5110128e62bf876e946b0ce43b6443b86721dba207c40f015a10ec2374a2782f6149a29ecd650a79105620a8f0a9443172c2fd46598cb21ffa14fc5a1053d285e163828084870a941214a119422133450b438380220e0a50fc5b51a7128761d081da942f076c3f1473f8e7e006a509c6bd0dba0dc41b78843889a210a508c4cd0fbe11e43f14a0f962e150a4ffc6a313fb0df400249f78d82133453d49f38d2613444f8c03f03b5279e1ab82eb0689277e2de85a693b716cc0f349d788c6106a4e3c74d0eb20cc43a449b98c2a1aea1b4c64b0c8e267c00d416f83e608e2097c3950a7902562c18a1c804f0254097802706d205ba128c19f04a126de08f80969367003c4d94043831a097402149b3802e0eb217fc019002e0bfc1af49379886168c626429d862e24da0ccc199053a07e209cc0b105320b8207ac18502ae04e2066c0cd01e907560ea80a3135f0bb401e817e8b3716b42cd495d8a6225724d5c5b104f5269e0628108918f231c27849a1838e25564aa8d00933f14dc1de85708d53039c693450f8c5a143a20bc5bd061a1a4219fc457072a1774354853c83170c4c0c58417067d26364c6835712c9265630b8d00930f08c41b7497785da0c7a2bcc579072e13342a18cc512e125d60f9831c92c332f40ed407b80f60c222cdc2d30b3617ea4aec591045d0a8e0e38438848714bc14782a3048614fa4a7cce915b524ee0208914926f0c54624492b87923262121cb11034a090c13d49278b620b342fd49258b6a1cd40f0492387f216bc52c8dde8ac716542b1449980d21262432c65f0d05218643288608aa716cc2a946cf8b6a1b3a48dc0c5107d243622180048cf7006433d418b8626062a466c2cb0576023a44ec1bf1a01225632285cf0425222601f83aa90ff0bcc0bf487d837e050a439c21304060dc41b78843853619fa40dc28104fe0aec12c47bb8f1a0ce43b3440b810a021c2e843498112022c2e840458b5a01142cd8349038e1a5a1a4c349132d0f1e3638bc3078e2f6a1a4c53106910e960258240869316b4022859b13b20d241d2840b073a006c42187410e8e19343c4c1f302020c8a39fc7410e7d182e1df85c91471158e16085cb0bfd0e962d683a510fd102e2cd85ad0c520b4c30586650c0207ac2058004869316b4022859b0c520d240e18562869318a42d683488e8f19340f98a9c8da7))) (q (q (ReplayFast.packedGroup 6 0x40e328849f0b5a15dc326899715c214c4020810309c21f7c0b286d3153a07d4112812716c505960818651093e16b44cb8ae102ca1f7c2708195008218a42bb83b70aae341c0278127092e0ffa0b2c1030ca2127c0ca89970a6201142bb83a1073a136450087470a12060c32c8c2b0b160592081c6510206127a0cac99715c20104298864d0b5a15dc08181950da62a740fa8b630963399c4ff41958962265c57080410c9a16b43148577076e0eac2ab8d0709b228041bd86ed044a049c1588497110e0652258c99715c214c4326857707420e7426c8a01153a089409386828207265c57080410a6219342d686290aee2dbc51981030da611e44ff886e820719341d5855709c6267c11483bd020612c2519c5770c9a14c45b7899713fe265c5708041073a1d0431485310aee193415886cd14e212b4191493f8c922a32450c0190026075a066c0cd063911b623683531465127e24f86dd0c9a2284443893f16eb0bb421c81d5063d2dc60b8837096df17241df856a96db32f43124a8f8aee3444510808e8f2b0bd43ca493f8afe10ea3cac6e70cae24fc547443b88761e525b2c03103112d8e3158cbd10dd2d86311831b097519ee009867a96a703a45a94aed8c3e2bb40fe4b2785ea2c9a4c2c4e51309228624f88a1067628e25afc61f0aca12ea4c4c5af13112d66070873c8fc727cc5ac41038ad21f8c0818e0c93e327c40fe48a18b1622825adc57f0f8d2d661d6844e821b17fc086823a895b187c256805a937f24f40c444a9808226fa24fc6dd093e12a45aac1f312ef19344bb449f8aee0b4c0b7849f159f00cc72d44a98afe12a2404c0a3063d1b762bf8808889b1af422686dc8dff236c56781010dfd20262c2880896a7038400d486789da219a36ac2710da9173e2e785cd011d270e27384e51385194e32989ba94df118c49586c514de1bf25a8c92d0a392d3e2ea82ef1a0206d40e2862d0cc2169c43889e1159a03845a348718b4e21c25a6c47f13c12d2e0be8b4985a20dd257fc72f0e1a2bfc4c14b4785de34040e2820f0baa2d1606380ec814b02942ee4a47948e07f2579c5af15e5149e23c85269687134422745278d261344293482781ce209a5a0c2471305209e59681fc8c7b0c2412e8982848716f412144a78d7a349431e84a7104d2cfe0208cbc967b11e44f049098c8a2422384c0cf0639102615c82c7011d0a8604282a1009608ea202c1fd08fa0552200c4050e1210042048b6e96772a34091415582aa04f2339c50700bd05760ae8672966b0e1403a442b847a10ac11c4b33847a08e401a842a965f2cbc25d84e081eb033407a4b318082124a597c82b01e92cb607388f6955f187c5574b2b959e087a31ec2ef0c7a0c82593c6e7019a0c82592c06704fd2c8e09a8574964316dc67b4b198006084a58bc65f16012c4e3138cc2961f16dc034827e848719f412185de961706fc162816d048236841ba415582aa04fa4b8c39b03b51c860718720820f02d414b82e0801b25c42c2800c819f033c0834405880a2db2583c18106e12c161e48c50960709d409f4a5d81ce297427d48a581ce229427d4b018b5e1542549c0ed043d29ae073818894bb188c0c4495b81ce077a495c069152523f62d88550879b0f345ea892b194923166228209176123061398d2a8ae3188430b861d0c4615c45838670914b188c0fe4589872a29ea1e6c589079a2f322dfc0d515b9114e2df84530bb921466468c890b463192245c62b0192122c49e483b8a6a064411747079caa09ea148c62b14022d6a04ac0950afe0a442c588c0812b1c1c04a88c4903b0ebc1d588138b66159a112c2251c311bfe32784b70dfe186c31182bc854f0a9c15788fc8c6718cc4ad473f997a062215ec2bd0e7d1a7617683208a1f143c34e882d0666214234ec32f067620ea287c811103a0cc440943898712143a0d0c69d03422f8c2048c1a8a23084c288487b918a21ec15588a482b314ac0ac85248f5f122c671459d8b3a1bca3cbc4e70ea713bc3a945018a021f223abc1bf02d91a3e347831e8983328463585a31929036e3ab80db0f2d11c63d187af09821e9205fc15706e202fa20fc0b908e110562318601083e02ac20a4a478c4611ec23e893509f5280e30b86210ad9105620f8a030835070e0e182c914ba291c20a8280949b140c53540d78202035a450c57f1141208e526882295f306cc0e0801a9097024c70145218a4211e466747998fd21d6406d8798908f211c27684e510952bce2318600952f08ac72a827889532a5c3ca435186a212a254bc3370f8d299630b860f0c3a188c4c8419f8c42185c30e8623033e3954001856c81a7034c090495b8c6a18c44ad4a478b5a291a1e6c3cd14c929863158a6080ab14ec02a42298c962a5a09cc2290271275e2d789d693570b344d5499f8c96267a561c137158527ce23c89f282b7056c6a949a18b3a2682578c6110c3224342b84415815a105231bcd070c6d1f2e17c87ca914f18fc45346c38c5a1b0a219c64f08650b9e17387fc95130bdc544438586f60e140c4493d807a348a456c2990cfd0f2e456893d07a60f2c1e28bc0915b22b457883df07ae2f22578cc8f07ca2ef2456c8ad19212bb607280df0e792bae29886ed0ad60a8456c4ae583ea068a4b3c6e705ea259a56dc5b71a552b6622685d095af14c42a94ab59516) (ReplayFast.packedGroup 6 0xe7c1788b5285131614081828887ab18ac59e43b39b8e08ea117c3d50e022ef41ec8bc88207033c08183b30aee16b43698997006a2b84245822f0b92172a36ec4ef12851b0e3b0832d0ebd122e2d689970aee1b4c57085310c961a4c5b789ff09150ece08180cf132e0e9c2bb85ad0da62b8436183b3006a23c2236c4cf0ea61f521d9c3b30206033c4cb83a70aee16b43698ae108da1b0e0de859b8efa143e5a9817e88db194412480450a1d0ece08180cf0aee162c01a83b282c712e40b143b38a621c243b082d30766166c220846c8bf713bc4a2450f865a2a02234c8e713ce25ca067c469019e16143f344698a1e033c2c080350b16161423485fb08d215dc2c080cf0b0a00d42b385b309d62524198899a8bf7071c4518331112511a6361851b0b0a162c28780cf0b0215dc38b85fb08d11b0e067858509da21a22fdc1c71025143e0678585051300d4490832d12bd033e2c08ae1019e0a2401a86511202071c2c5888c851316045708289038e033c3288249008a00d4276850e85ff023413e4289819e19442c08249008a00d42768289065a0cc44124289904620b2117c5fb0e3e06562fc82890add033e44385810b5a18a43648581132e15dc01a8ae10b16033c0ca81c714f1065648e819510ee226412380ff0d05033e44380ce82d302240b440cf8b02194412480450aee033c169881115e61f620e9c4ed149d033e2c580cf0b022b844cb85ad006a15dc0e981bd045e1a8c3088550845f1c7c51081f883a700d42c085ad04921944022899715c21b0c06780410a6218a42bb8d3903a61b741178191082a262457981350b923b4433240cf910e16042d686290d92160457086510492011401a80cf038e0b4c43085770a62192c5b78ae1132e01043148af3075627fc17f40cf8aee1604298864b16de2b844cb80410ca209240228629006a204440e80cf102e27fc22d48178b5a0e7440b481d8b5a34e4117881787fa1052408c5810492194402288608dbb0cb444046c389da20422c0c1030db915fe53689ba89530cc43e341038afe12a4524810289ef371c12044a9806a1eac1988b5a893f02140f884f688c327d42728a148393254c2768838836f13343f24103806a160451c40cf8c5a15dc2b883bd0ef900d624f85310206192432f8629006a12a432884610d8606dc0e48cbd08323424270893f019e25d240acb1f11e91f2e1ce8a5a8953127c29881030c9212a449f865f0c5200d4067897508c112a6081849f049211842bb864903e61bb436185310cbe18a43e584a906f6296c2c287168d87040c230849f0aee19240f980350d462b8a2c3c0c901d9118608184611426161c19d8ad08d4714c4376837b1539161e2c286a288c3040c432849e806b127c081865f0c9200d423c86290aee14c454486cd0d86118201ac49f0b0e040c32f86290aee14c40f986cd0069161e2c381030cbe127c314853104921b3444187470871161e18081030c92197c24f86290aee14c4366858708f22a24230c41915c6118440a81f3133d10661cf8418902b14c42bb8ae303d6287c23047098742296a2c3c49f0c52040c32f85310d9a15dc2c381f3006b267c2548ae3103a00d411e46a38b16228a300c6290b6633da2c3c10304920cdc19c8a130d450e960e3860085430b7c1d241038542161c081849f0c5215dc326853103e62a9c57883490e111cde1628dc48543127c08182a10b0d1c6658e88028e2f1c5c4f784e713891c5e27287188543193c31485770a6207cc55386ed133e2bc41df86cd09520a842e844a9839206dc00d42a185362b8c25482a08b0f040c38b858715a11c5e2c587708e0722a427788168def13ac40a46a38b0a228a300c57703ca2a942f6c5330a6a2d4a24bc08901060b72234c8bf09ca22ca230c6290aee07ac33189be883314c41d38b62876f102c55041c393921e32081c49f0b5a19442bb81c30da611a41db86cf0832040c556860105920ffa20ccb530e2d040e24f8103038616b431485770da6118439b43b78386127c20c83b70aee16b42fc85ad08d215dc4ec8cbd0da6172424b43b78aee127c2d681c30da62a34081849f0832070c32883ff0aee16b42fc860105ae0eda234c00f074e11a453843b78b5a15dc369864d132e2b8429885c9151e01041db81d310762a7220cc49f0206070c23084190b5a15dc369870313b232f424b45cb8d4634aa24bc6290a621a8c43744198206127c20c81c288d315dc369862903d6187c30c8613137d106623084690b5a15dc369864d132e2b8429880410832023c1db8a9d03ea32f455b81d2876f11e42688a4c8387194424f80450b5a15dc24b81c3093e040c3288045092e15dc32689970a6207cc1db839d0b962a7224bc49f020615dc24b86f7093e16b42bb85310bda127c00286aa8def262431489970b920e743518428892f194424f8045020618a44cb8ae100821bdc00b837f06fa34e400284968def2b8429885ad0aee08bc4c48af3082a17246e589228b972b842bb85ad0b9618046e5864f0a622dbc1178ddf0829172e2bb85310832193c5b785ad08c611a42ab822f011e0ef4219456d86761d1220cc64d0b9607dc2b6422f8b5a1bdc20c822e951b10e469380e119951c96497872494e315dc0f3822f074e13f2519ce190dc6079a3a3cccb0a6618120cacd3700120eca0b2c6290e49)) (q (ReplayFast.packedGroup 6 0x1954397870d0b2a069c0e985af131210542dd83ed039234ec294835083a720e436e8833105e0e544d141a7819e18cc47186550e5e1c3436c81a70b5e262420a85bb07da0cc40e4852908d10726294857e834f033c31988e30caa1cbc36c83310b0a05740b183951415058e38088e082bb214c277899c82a318b432584790d2613441828443077a001421487e28187030c0a880f70e11054606180070b2a033c32881d302a2280426e824906aa322a0a8c595019e19440a884e302ba0ef4411415d8c96191c12b88a318e905463a9884e821f058c160849e8187043c32880c30e91043e08786610ba9043e06780070b2a0924328815102ba11e4325874901ce06241c7849d104605fc0d28385125208a41728b2f15de16ec279810f0d6e180c2bf41698a72143a0aec4790c962d742aa81db13e20384346830482a311e432584bd0aaa076c4f8835501c20c14594868c800f001c3fd411d8e7a2db2061c0e7165a29f202ac5371461001e5aa800680870ef42ba400782ba23c40e4800705de010c02a811d0a3634040bf8b47041e05a4061411d819e18cc32a811d0e6619f42de8aff12722b9c46b411d8c66033c32a872d0e762bfc44640558086047402a851b168d04761778d0102fe083c0b480e70187038408e404385de033c32884bd05ce131c3fa87f10a5e16f419f87d108fa34040bf81db13e206d407082ce800f033c13281fb000e01ec02140078c66099406786550e6619f4397870d0db2114c4068a0b0df214bc1ca83990722069468082e50e4e262c47c81a7048e05441a383f30186001a132c4c70fea1ed43d2877f0fe20bac1ab82470b7a14bc1a241c982ba194447887df09c2072407b8b4711e219440ae87df09c2072407b82ef019e18cc32a872f0e0a11f4680817f03b606940da838f16a6299c1cd885a8393033c31986550e5e1c3438281fb0392099402183630556236418489830d821be412e88d08557033c052889b0fca13944c64265819e099431986550e5e1c1427a426593f2139450c41c983f60724021836308fa07f407387b68087033c02141c988fa076c4f881fd01ce038442f839b10ed010e35c872f0e1a18c444d85bd06120d4424d8b11055a1be41558247008505760ae88f10e1e2d3c0e4405584ca255c4b484ed00aa20f2132c0cf0c6a19543978705061612a43608265135107260fd80cf061e11c43d186b90a361cbc382870d0f6222640e4863d0d211ec6067851b06c6029443347a392c6033c31a86550e5e1c1450684f58d8227aa238c0cf0f621ae4397870508e21eac36087a288e3033c3d886b90e5e13d406786b90e5a1cec318833108e11ec62bf87b1019e18d432a872f09eb1b6438286c110c90c3e266830f036e1e8c3d987eb048e18d41ab84f48e1f192c26884790d2627cc0ed80e1060a0efc4ff868d8c5a203c4f0415d8c9619440ae84e3102e21840aecb4f08f2192c38780e7120a208c0bf8929077a2bbc415815d0975180e41b883114f6180c346470f91e21c3c0fd874906c61ede06788410eaa21b435c80a50e5e207c3868b40888b110c22284ba8e1f11e4325862d019e12f426788df0aaa27c43c18801100e0e3c07083050b7a1c3c1de8247152a1eda2eac2ef14c214dc29c85d491e323c417686451c5523c647388ef8c8a165a473c7a706621f0a471c4c70f4a0cc43e048d992a613944b248d581ce291a45fcb53126a05b240bc823002e0ef440b481f903e13a446a48b385e22d4c54f877c8e931d2442448a998ea084462f486586622192451c8151146091c4c248a3848e25ea052c6350caa1ccc33e872f0e1a1be4297889b0b7a0c244ef835701491ab62de86ac84cb0994479489991a213b440f46538bba32ac2d18c7288e30d4432942fb85f60cc423841c58c8a197c23e862d1a0205fc31281c516b111f6311847d08f612523a4c3310e9213a43d4489388f62d4a2dfc6630c4a03242df48838b6e220a3aac80109d21d52446c7c712162032433c8670fc91ca64be89a90e5223ca3d6c88d0f590b8e13882e2911b0ccc3b848838c5a06fc162887d113a067c13d4881887e110410c48778efa1252432c7031351213e56a84cb0f4520e64a384ef10711f5e3aa84ef0fad213622085d08e0f188c30b819b140508ee383823a8ae3183c2b8484786de0dc40b88d10908b27344f245cb8b9621122eacb530ba920ee00c80170026075c549440583be1a04202483791de139c47d4831931e139c4bc482d929613ac4ab434f94d213ac4a5899d069e25e2412c7b106621f3240ec81d128a13ac4a84823902207140da875e903b139c2728940902f11fc030421f9026087c07185a70609204e31182f300c12046680816d01c61df23ecc083010e05dc689475f8efa1c840bf4753866217ee3e284e50f7d172e19885cb09d217ea384c70906621e8c27687488e1319444e384ed0f7d074e423833103a6254427488308e07238c4f3896c8e03279c4b5416385de058c0a146f79a0205fc55888d88da70bc459545cb905e139c41b458b8e0613b437b4585933213bc42645818c5216b467b8044874b039c1c588a503fa11f4665425584aa1eb217fcb3315c5095619887c883df21a427789ce834707bc0d18cc905fe0952144c5310e11040e198899b09de213a067c1030b02033c2c5828915a20e942d48d310917) (ReplayFast.packedGroup 6 0x1c1438686bf0fde14a2163c46306522702140c5b105010b064958b0f052e2642140c2c903e616541d98280855b361403584650a550aae49281cf0e7d03f658d8a04814f029c07e8280839307340e485d907160e9c3be42a382a2332c0c642a18b6615cc4ed427f836e05fa132c4c70fd909763a884ef0fa509563c684cb0f2508ee2988a6083cf15cc0f3422d89c60182083c92b020e2c3a10fc905073e04220ccc19909e1086637e89150d89036e06d87e683e31b7441a41d38aa617b439a41c98d662b1453f862113d106de31188b2835f184c5af41a38c2e2d820cfc60f033d06360a885188317118c48b416386fe1eba0abc2ed1421054629987ca82730bb446d412f83fe062a084c6751021040e01f842c80db269c43f810880931d5c074887d058a0124081806d1caa04ba086c4cd0f7d02962c88ae2800f001c0df81430149018e2db8063142d029600381bf0ca204340528757058a054402481bf0eae0b140a8865b00da0ea42168dc509c604e20a8c03700622a5c11b406d858a1d5c0df849d01d2040c54b8d7900d9029600380a502a2055a021c64b0c42010c3be41578b6e06fc3ab889d05e2058c21680670502055c13f4163961e24ac0abc2b904b101260df80491caa040a0a8c007014a16dc44e861d1a5502960a880070cb602941d4889d0a2e0bcc31086170c461c2441183bd08ea0e320a8c157014a194408684df000e196c1d4889d0c2e145c0a887090273227431086230eae06fc41180e30272040a0a8c2b902a1055e0528651021a137c17380070cb60ea444e86210c461d5c2ca8517037e033c384882301c604e408182a504aa0c2441241398b2a2a5c2b0822d071a103c1e540a5800e22743ab8517037e127407480a502ae0bcc30b861d0c46076c3468812814b001c3ab80e9113a185c08685950a2e029409c8103054a084c2dd88e3019e256412a86770ca904e62ae8212814b001c28b875701d206fc24e865b021a16540528103054a238c09c4103913a06fc11b8dc700961a9c0428a64814b001c28b8757037e127432d810d0b2a07ec54b8ac3147a029425e852b0fbd029606781d302060cc425480a50f99057631086170c460e344968574821b001c0df862d021a1d5c68082c51106067c3538ac306e905460a887531039054610185050ce61c22087c35f007e0ec2086c10d000e06fc316810f0eae22740cf8151161e004c21641518b6e18b40cf8b250ef9043e00381bf0a2e196c328810d04b618b418081fb019e0ea444e8617033e06340a8810f10260fdc0b18435125d054606780070cb6145c08681bf02a21d5c0c6889d05e218841d4815d0e421c220c6c3a90ca20b9c26f8c9d108a05e61cb83950f9d058e64e8c4118ea32b4016818d035e1ac46be85a30e2a32dc2b48c5e821f1944087415d933e0ef411481f116a104360038b0b000e06fc0a8862d021a16dc447889c82a316c4164823b1b8e0a02086c007037e043452e81510a2e196c316889d0c46067c09782a503b612f409c815789a2172a09cc0cf03a60cc40ae83090f91043600381bf0cb60e0c09c88cf05923954304810c8273001c32d838302a206fc359862d0eae227459988bf091a185c310819f06f604bc56486710272110418c4151800e19440df862d019e191412481510eae22740748623033e10ac09782c70272076c0ab846b09c20f342b484a50419055e282846f079a15a410c85071dd50476322865f02390546003865b0c8a197c31680c3033e196c32f864501860e0c12481bf0d661d5c59988bf091a0dec33885cd025e0b1c09c846f063104be0df84f70d4d030e31689e9161900362e68872800f001c0e38143001a001c2c881c70ace16cc3318ae10a622bec316812f0b5234c44ca80c9007e030c4078b33073e25bc57581f1085a21346ac88fe825f00340038591038e159c2d98ae10a622bec4ca816d007e2ccc09781f111120dec4b7840b054104be0038591038e14c457d86b3073e0e9c061c77d0346006a006c8ef0c8a001c2c881c70ace0a8c2d98ae10a622bec31680cf0ca234c40a1816d05e20bcc0cf803f018603b4444837b12de16ec09782e709be31d4620895904aa195400687330cfa177c12e877a825f087c087c43509c5030e359839f074e006a003cb55000e292400380c30b2a043a061c12f000e030c2ca80cf02a209240b184631312158c0ab85bb0b9206dc35b84f302f21c220dbc0cf02ae15fc31986550e5e1c340e4838f13ae0fb429441638c66033c32884df05ce0ea432a8c9d1916058c39783510e0a06dc1cb894082af194417d41518b2a192c04d815108c616bc4c48af30ac6172416a8503148205e40ab841507fa110c23f84ba82a3033c1d4815102c620b431887ab0d721cbc38281b713ee25020dbc0cf072a1afa0b1c0cf0c6a195439786d9036e0cc438184eb02c506de067857f069e230c3944151836e13341aa87cf072a3212097c0070186054433082ef160209240d38265158e074c06786330cc22c0413286550e5e1c1425483310a5e04bc3de4265897a209c263874f09de1f42123c4c70f81069e31684790d2627cc07089e082a3030c00380cf02a2092431988e3034e039c5968189071e091c50587aa848f0e3c06786330caa1cbc36c81c90662282c23441c9819e18cc505857e834f033c124863311c6)))) (q (q (q (ReplayFast.packedGroup 6 0xf0401383cf080e16b437b82f103ae004c1d58318880f0f3c1a883b70782009c2fc840706322a6c1bd8996880f1bdc17881d700262a6c18c43cf804e0f3c2fa836e879f0d441db83c10cba11c21e0c02709be05ac308861714922a8c37b43b7910e009a1d5c3c11a5a33d21a8c36f004e0b4c16685f3068a11c42cc8d1f0c2e1bda1a2c4df0b3211cc37b433d88c617d43328af702290c56316842e860b0c145d2430f822a1542182cc5307b6316a108c20904220cf4146868510962fb41ed8bee852724dc18a86a50b46301a103c5f30aa1056630e8a5882070f3c14940b78cf20eba02ec71f06dd009e316805d0ca2033c26f82e7004e02dc28181031a0205b430e86170c4200c42c3410383f60d8c1808225046606d40df8b4704ae143a05bc399004f0174003802680e70eac235837b0631009e1038159004e040c5714027840e017432882e709be049c28c8207039a074402e865105ce033c26f8159024e0d8c18285130de201cc5fd8c9d17b60f1c1ed8135196232b4666843d080e005c23780ed016e30040138c2c860b0174103865105ce033c26f8159193a2f6c1e383db196211ac0a88ccc840f23bc182815900ba194426f82e7024e081c1d482a18aa2104c224420782b2017432882e709be033c1038bdb193a0f1c1ed8cb1199a005c00986ee840f017432884df05ce049c103804107520ebc36b8678840f017432882e7019e137c0ac8bdb024e18b464e82a105de0c3c0cc83c707b6317c6588ccd087a20ec36b8a3f005202e41038c7e861f349c4d78b450dcd0c1602e865105ce033c26f8159060a0d14081865105ce137c5ed8c9d078e0f6c658830f087a107c1b943458c5a0d1402083a9075e006459081d6868b2f6c64e83db06a232c2182c05d0ca20b9c06784df02b20c14081834486ff005c00980ec868b2f6c64e83c707b632c404583450cb232d2182c15900ba194426f82a105de0c1402083af002e0dec0768d2703320edc18c430580ba194426f80cf05ce056464e8bdb02fe00f40768017078e0bae1ed8ccd19610a860d2805d019e0bac150805c85d7194417386330df21eac3f282eb0fe10a8632882e709be140c09384c906fd056602e800700ba144432884df060a1244680816d085a0a8430b8013007e13d40ac852b02fa1494257836e89eb12a427a8374895312a41b84529810a14a2248c05d0a22152432884908a5302240c042a3854611aa28cc54d0aa1144632880070b41143e60f8c5f062e22a203ac617140601d400683bb0ba109f6046829b04f9141e01986888a0701b4176833e876f0edc2b744f78a6e15bc496838c8817075c16e8019032e021c54e827d0c8a102a02ec05d06a913d667a830f07820f2a1aac3550fd112be42182dd011a1442254c0b50302022416e42a182da10b4182803f054211541b744a5870e006a10dc21b095d124626f847185ce234a1bfc62d06fd109626f82e7024d017603b839900ba1a6a110c22108d2082c0a44221844208244628c610b4631620a6c52306e904c65c68b950b462e1a07ccb8b171e0f0c5c4405d895217841b18d0105e205b40a1843900ee0c042c784db00da10b400e803f006e01742ae855b00060dc41b7802f0a46147c717829b125a10740a6840101f20a4c0ff813111150a4e2528ba2829b1254023405d86c605b42168037007e0074009843900da178426d8d0105e2188430b814300ee0c041b8836f016a148c28f8e2f1c9e05342ba88a7026a02342128a6505ba096c27a841d029211c4200829d09220264014805d03fe0a4c5ca44f582da10b401f8037083a10e468082f106de393c278858a81f32dcc5c08b8b171a03e45c844f1842a082461a8c2f0b4630c2254c36f0c7e347c03b84a905360dc401780b5125a10c408a84c384e61542254cdcb0c7e347c26d858f06e202d429184a90aa209cc16e86f70b720a64310830716622c8c20e44a98c7e186430e8005067e04d434e871f145912965ce83c3173d127e6ef8004893718441bc449584120f3e24a83db079e313a24acb0518ad0f365f583db17d105260a48ba0852b2ea414a8b9a80472e8c5c18023175908be11783cc86b7148c1b8429d97562f1c2d18bbe82630d6c09883c3053a2de2098c131062a2ed204fc5b90aa1011e1a0828d0d0a011c425809f17f20f245fa449196ce2da40978b6a86b70d6c5c18ba30047008c5dc447d807e01040b644738c3a0de2238cbd7179e168c5d6446997a22ec42d18bde88cb1b1c38944498a4a0c64224898088ab02e424844538b722a1c20e4441822e04441e181128853385402580e902d910566c28b4900d50fce246827f873609fa1d9c80509861fca1d8c47d03b607f41cd80e1036e12521ccce091c3205b21c8c08d07210d262058349160d0e460438cf50d310e1638f8e4f1a021b6c0b6402f86e221d41b780b5005d05a6310853702d10dfe69381390c9a0322175c4770c760bac433435789da1d42175c52f072e14f427682eb0e950d56276886a86a322041a3434f88aa27721a3c41f12660dd21a2c4490a150cfe680817f007a061a198c56506450ca6024830b0b410c3e67a8932861717ac24681c8860b17ac0e68103820605b217dc4fd0e82100a056c735074216cc1c58a2500721cfc525806b010e02b41fe847285cb20a4277891285ab23b42778820859f) (ReplayFast.packedGroup 6 0x188c1ad81da800300ac52480008017002c18b87590fb61e1402b83cc801706844e84001803e00ac01380230002010400581410082253424982ad0131002e2468049112e05fa000c02300e2017401580270c5a00040ed86150c36187c23d8d2b153a17941f78575075614aa000c02b0046007c013890300e201b4316804706de00bc00588a10d06044408b816107860002005c18b07f60b0c25c805d09ae045469585c10be608843b0800b11760a4c067831310a101c601580270046007c69380e1008e01c42468099011229244a640998b5e0b1a038c02b132e00ac524801f00e100be19e814c8057009c01580410282007c0138023005601040178099036a0ec42cd85b906fa1ba204cc041005e18b44a68cdb0da2025404082a081130e7c665402f891a05fc30e877d07e615441cf85b88057009c00f802b03b611ec30a861f1a3e186c2a8802f0112017454e40898a9216841d885b8805f076c30a861b0d0d00ae0138089036a240c074859b038e00bc0158489060e007c0e28099047e0afc27b813508a60c3a04cc22306dd02260178027013200ac01189030912135c25e801f008e0c1c02e809f037a007c044862d003e027c29881eb0cc61894317822f026a123c05080cf04421dca044c25304ae0214044808d118d02861108773098211a432a87ad07b61ccc33e8652813f025404085510b72097c20e40998056009c4818489003e0c1c03e85310562198c0f5407d96aa01c60ea8976805f0d6c011402b804e008c26b801f1206011c07080e90c5a0d6c017806d00e206f42a4805d0d92154448e812106e2025c0888117014202cc07d80ff0b36147c6c4802b01320514060828b031e0ddc6bb407189ae261c2d0402f805e15242a889770222045c1e185610225011e6e58e24805f168411389768047009c31680711a0205b430e82f101d2166c0118a53005e12341bd85510d3e0c64217807c805f01c468080270046188c0ed8d010c3a13844aa869f06f1008e01380711a020bc40b680e9003e166c30e802309160e6c04f402380e23404311802703b6009c0388d0105e205b4074801f0872050c2cd82570c421874311806d06c618b418084e10ca225543328119005e07ec4d0841506de08ac2dc841d01a604d4081804701f204bc0118bb707862ed2017c0711a02007c270862d0c3a19944aa802f0b1e16e2017c0711a02188c310802705e205b4074801f0b3618b430e86650232074c0178135083a114c712402f80e2138468082f1087218840ca802f069104662358347081a10f41c6407180e22924038802702ba1384108812714a6007c08c8683129904660c08071004e0574270801f03ba03a44cb80a303ae22840cb8119153906060ae807109c208441db415d9a3201c203ec37519ea0d4a023c103092a011a03ac25f08a501c603a8027000e01c435083b110b901d61b780710d42007c013816900ea010403e8141837a02761cf859a80fb16840eb80a3003209f42054075804e007c6e580710d420774074807508aa01f40de8cbd1a1101f62d081d7014608bc00c809d081501d60ed86150c3e11ec51285b30b42028c54e407186de007c270807709510126020848d0925007e013807102da03a468082f10c3a221c0a184390092007c36b86ab00fa135c194819f00ea0dd4561827880eb188430b82bb1c9e01d454e401f804e01c40b680e9110e3404024828d0b6a01f400f836e80fb188c21c85e103b616844078570803f01c468082f10872009c0248e4f057605b407486210c2e221c270848d003e04d42cd8a2d001b00340ae401f80e2221c01384e102da1234146826d01d216dc5288d0105e210e40248e4f059611ac12d8371005e06041a4876b02820c540ff821517462da414a8ba10802109c00f807c862b13c4098428d9a020bc430b861d0c46050c316881b051a09ec4c8852906d90a3668082f102da03a42cd86210c3a221c21c80490576393c52880750aa62c4c2d0425f826a08ba038c02700e2097c44381cb0372166c316837d197a076c26b81cd00920ca404a80810cca09cc1b7425f80e2009c0dc81cb0b360df41b782cd1b9606e40e58cbd03120b2c15d82730372072c0b48135039a012431680e1060e2d4c08e892d122211ac12f8cdb0ad615bc326871e84bf0fb42708379000204441e1811680e30dbc0e6802700920b3413980710d360254040855084231f7c1d941dd91ee0772038c027059a09cc0e680490b4204541bc404786820a343428211008e212c03841f9997227744fd845d143506565168e4f06dd01c6012831717c101ae3a284ed0ecd009e013835100d601c472d80d19b4205b2038c39900d7009c524835102860dbc013835108721b4c1a2895501a20654038806b0b5a1a5a038c25705ce137c72781f90a522bcc038825f05a906564d58003124d03461a88143004e0d441a2895505ce137c1b9406b86a20d144aa802705ae0b9c26f8201062a0c6403583a906f616bc54d819480d70c6409a83c1005216bc20e85f901a201aa1e0cc9d192e0f9c5e14315824e0c52100c2010b06033c40543738da613e412b843906e625541b183010a06085c28780cf0ee50d161a883450bc20b9c01383b786de049c1034345876e009c34f834486e7393c1b9403f807e161a1a8c02706a22b3c70c4351804e29241a88371076e)) (q (ReplayFast.packedGroup 6 0x100a006c00d0002067442a4033862e1d82011c641020a05aa010cd6f09750036010836f004611ac000800d077a018407d8119038e0ea4019411982da222401940fb80020ef403082bf169e192c162846b0c5a08c42c8855b1a020ea4311825109c624bc00383f703f232cc63885a3195101860b48a6105e60bc445f400d80420dbc011846b001a03ec08c81c70002192c0304119875208ba07dc0010c9608c4030cd010c460bcc116400d80420dbc000816914c20bcc17888bf0026003438f823106d10036010800102d2298417982f1117e004c325881306de0afc011846b02da1234117822b001a0302010c02110a90126271892f0091009e680821705e2393a010c36f070a008c000806102da05fc17981190ae203ec0bf846b012a02fc2d584ab004e007c5ff8c5d00422f5208cc17f02da00042d081c903a2010c082c431016a0dc2030c36f0002008c07480e100c20c1c1ea40618002340417880610b42040c5a940619a020bc40008061077a2d4a030cd010c420384000864b070a11e4030857506160a6c01d85970ba1040e1de857081f70e2c66540f985da034619f832080470004316836f05a60b3401184391a4e26bc176864f01a21bdc298858681a70bb431684e30dfd034632782ed0c5a11e4676823b03ad008e01188548183192c39e8574804700ac1b782d3000211e416b82cd0586023c011817f0c2e02cc0c480bf88fa203a059c0bf06e219fc25d402386de0b4c1c2800108f203a407085510be6008a050c05310fe041204fc095010102660a7892f024d021e043803389c600ca044c43f08dd01262d08048810f11e4535407d8886018400b894e80e711d400b83fa80e30a640cd403b811a021c16e4033806600ec1f483dd07c62f0202bc3c70d8e0f442324027804e2df2025c1bd0a620102024c46b075200ea020c263169a006a019c03b00660f7c1eb8bd480672f141f28c988047192c4cf873d156d002e01980d080030004005850702d90006005800101c636847048b490095002e000800b004601c41f989048047000428d80010016136c0738905093a087c563817f136618742a8802302ee09dc0aa402381ce05fc30e8551120a11f4581837480171a840008023001601041ce81088083008c03980410002002c03a83af06f6146c10881270092015a03ac0e704fd01ce000800b009205b406e818d004611f400088a500920b9c093800b075e0dec02bc31908261542005c0230002015c1d280490016146c23e807280af0ea41c180e7114a2cfc0fe40498046000402b80490a960e7440840498016000402b85a10762146c02440578016000401180570a8e146c10888d280af168446a83a88047015c011800112b60b9c005851b0212005c151803a804700044ad80751a2e280409380570de2015c000810900ea0f2c4ad8d171402002c2af83bb10e6345c01140758002146c000895b1402049c005846b0de2015a036c08b08d6005c20783f5024625fa02bc0010a3600044ad82e700ae00ec005800112b60b9c02b83c7087a0d1a02bc00112b6002c024c51112b900ee1e0803b07b20f6c5ed403b97a60f84658400b8092015c01d800b0b5a166424d816a801701240008057007601c4073800b093a0fcc0bf859f02b2253201dc00109be13841f9817b0b020dac01d84f9129900ee0738411007605ec27d861d09f234ac036868080af012400080570cba347c2cc86110c2e29dc0bf80e70751015e02480010b0201d407388a500ae07f203ac0010b02012417383a9024e2c02024c04900022414038c51b09b501b613a8aa880930004036865d0b02221c03a807d011201d4000806d0cba241417381270aa216bc443851b0b0201c452483c100ba2284014830504160122038c5af00e1022603680010cba241417383c680eb0004036865d120a0b9c09385510b5e18b428d85810872340417883c701120f0452f82e70052085c03a8e4f0bfd022621782410b5e0fc42f380850e0d01d62b4820080e31f641f8406d8002241428d84bf076d015e30d847b0082294c1d64049993a0f1c1758bda805f148c1174027983a0f6c60c4001804e0004214839905a2392a016c47d06fa166a015ccf506e1008e284801f0cb232ba00fcab91006115c3ea400b82d6197430b848d02fd0006013801f000234040b6861d05e203a42a8859b00160e6c24585b91492000421c816d004e007c680800b091618742a880e905e2166c1cd85b906f6188430b802f0ae217942ba400b8002340430e85510c2e0124005823d046e17cc15f80230056111c439892c805700046808049004604d431086170ae9008e015800b0092000411b80271a0218742a8823d0be6007c0b680e90b22114a005c36f0002340430e8551087218b400582c30b8217cc383400b8002340430b8597003e008c00080271a02188c0ed835b09ae188430e816d06e2119c00581e5013d002e0118001004e340431181db09ae16840e981ef003e008c000843902860dc40be82dd011a009c680862303b605b426b85a103a60fe429d857705360a0c30e846700920d6c15284bd05e2095c0368301001604c414e834b029200b40ff83170361002e278876100160c243ba4049804e0004680861d0aa205b407486210872007c015802f06de0b4c11581e500e900be1c2836e8057009c01180011a02) (ReplayFast.packedGroup 6 0x1bc014c0830245008e14d82de8043295413d401d91ce1ff200cc75909de1f6a009c4e9139500363d084e70f51002e5dd83c9190d00261ab87e080030034000800900160dd2006c00102da36841ba8001069a05b2000c00d0a360004009800d0d5210e400e80190de60dbc1188021059a01f2010c0130872000400686a9003a00643798d2706de03744d7858f046200840dc801b077a27f408986190cc2044428e83c300da045a010c03b11421c4200ec01305da0004006862d003a2244015401d8026000432786868027003428d800d0002004c30e817f1a02039c00c86f5004216640e6801c8043000400680130c3a05fc07380190dea3404011802b00ba1864308865f0c360ef45158ae91c1a0082011c001001a004c30e817f01ce00640718d010c22198c30d801d123202dc4508371026e00145128072803b000400680130c3a05fc07380190dea340430886630c360dc40b880a1026e00141b7844500e608c406984228033138c04c4013801a000400e88fd0026087c0e68a830b6a17ac3068d0110220dec30b83790459004e00680010046348400e862d19860ea401581530032005c009873d077a065428e844706e205c4013c8cd06dd008e00e825b001a0494000802b002e004c01382ef158e21f4011892f09c6012404a819917b6317c034820900b22fea013c00d003a00ac0a9802700520dd2015c8110372072c3af4029801a05dc00e80010c5a006400b801300521abc10c8a3f011a0962014c5a10092039c081817e804f00740a9800d0c5a330c02488c10939007600e800d0de2087c47f40238c5a00a42d0401d86de00340008023004e0074169802f02fe038c05b802b0dea18b42178086805f003400e88470c420004305802b840e007601180270e3e0034000862d003a05fc06e80e30056075c05b80d3032e00bc2ed86f509420304218817706e100be2d08086805700340bf80e301ba00043168029969a208a00ec0230066009c00e80d3060e2cc417881d70072107438f86170c4200a41da81a5054a000402485db02d612f42bb802b005e1bac15987050e46150c4008d2908c100ce011871f0c420c1c013801d01a62cc417881d70072110c014402f803e0faa015c179138627b41c989d48053003411785a1145a10c40bb813e803b0bcc30b800d0002208c118816b0039009e00680e7120a2b1c0bf847d00ea0bcc17181548047003468086170c4605b407180dd10221274000862d003a009c03880230085009e0068d0100021274408816d01ba01dc00ec6170c460ef4116400d8002003426a801d0c3a3404013802b0a2e00a2015c027003a1874680817f007a003400084d501660dbc01781bd00562434308861b06e2061c1ac402f80c2027a014c1cd110e027a013c01d0c3a05fc308861b001a0004002844306e2014c1ac401d86de000400e864f05da10e4006837102ea009c3438b430dae073406140278c9e0bb44d78d27087218b42c3833f0646088c29881af01f613fc466401d86de003400e800105a60b341b881751a2213fc293868301421bdc3118617077e0d6200ec00d0002135400e80270dae06fc0e6805d0b4202540178375040a05d4050803f075200a462a8033183100fe26884350a4202fc18c402f803a130c013c02706dd00ae04e8b42804f009c015817f0c42007400680010e3e13541b880b505ba0a6c14f81d1008500ae000800d02fe2d2c15f801d05e624d430b862306e205d404780a107720d62013c027003a00f4183800d0002012c0d386f6804f007411882bf001a2d2c0e3803d00020dc40298175011e13fc29380ed002e0ebc1df802f096500761b780470d560034680861706e2188c000816d00a60d640a18e2f008e1b5c1658abb0c5a00ac038862109aa168404a8027017e161c01f8029003a2fdc6118c19178a321462a8313012609aa05fc4d116860dec3f1404786de05b4680862d0056185c31180710c42003400084d506e2014c05a835905ba02fc14d8b43053e1bc43ce402b86de0afc0b68d01001a2d2c30b862300020dc4029817506b20efc047400d8002003430e802b008e0674068c33f0b85011e015800d0002011c44380b3949201f630e8d010c22170c18f8b75000a04040c8893b132d011e006861d1a0205fc03e809f039a011c1c883470cc6127a03ec02b001a1874680836f00c3186411181150462110c02d402b801a18740bf8d01007a000408a8061033a00ac51180ec80c3003430e8d0106de372c0bf800100c2292430886630c360014039807d0886138c246842308be02cc1b74061801a18746808061037e073404fc5a1013d0186006861d02fe340401e86110c36000403081b5000a01cc03e844309c612342cd8105088100360068001033a2182030c4a906dd003600680010c9e0bb4068800d00c2000207dc2ed0ded012e316804a81670b0c16680b31a210036006886081a700ec20f400d801a000406983bd02d206dc53040d3801a034c07d410587ea0d1a07dcb01000203ec08285a10ae205a453041058b8a0c1c11d40fb9a02074c2d0857081a7001c504400d800218b40068d27135e0bb432780d3033a1bcc2c3833f0ab20c8a069c001001a10e469389af01a603ec32782ed0c5a161c19f833081f70bb4327862d070e11e4070893c81a7000400689af1a4e034c030c2ed02d2))) (q (q (ReplayFast.packedGroup 6 0x24aa062c0c70bf903060c98b18808f011c3d3832d0f2102e645b84e9103102c650384e910d101662288416805700ac731405580aa0162055c7bd06761d9202cc0130ca2016446e40958ada1d3202cc05900ab10e402a40598026194427786e0802701643cb801280b3016421c80b102a6016404a80a5886a02aa04ac0a5012a1d6a052c00d0fae02e43ce805908720b5405280bf8c9a07cc01a86b90e5e1c1437d85e9071e036435d8188814b12f400680a50c2a188c71540b980b210e417240b38e0a1452058c2e506721d9427787448157192435e81f312ea15040af40598156000402c40ab81560cb40f840ab800e0b92052c1fd13e22ad40ed409b800e0e6200ec4a70039012e23d8970804718ac08e40178c4e0a42006c04b002e003432d821c801b003400b804b0ca20ffc5708591013607cc553823d0162008a051c4e70131027e327810109022c2204ec6510dc213bc46e409994c61e4a044c4c7048e0cdc3c74037935a0cdc560402b806e00aa009c01310ad01be5608339010d01b672a8a6504b200541924017801a194400b84bd00de197c0368089125e1f7c021855501be0282044cdc50b020222036c00d00de005c25e8651013a2b84497836f013e14c405c844d0a621af4324865f092e1e5403680990a161064227409d802e01bc21a826480df19441b7806f008a027400b84bd06de01bc32880450112003407b82b511d61f7c0218555074e0e7c06f86cb09fa0262044cd170112289a037c36f00de1944166809c80df005c037846c81430e9c1cf82fa80df02841b7800d01460b4c03740a3802e12f4006804b15c2115401d85250a5622b418e89b903fa27c467f40a185fa005e0068a1301460dbc3288045002e027616285b503ce0b2c05940178ca2028c02280a5017e0dbc006801700df1934050400f801e03940aa401781ee011401d83f9002e02ac340806f00220394398809c802f011424b80f70182056c2f88123002a003c00b83210d96193c27040c1808a125c01d80f7056a04ec09e8177000a039406f82dd1dd613f414d89b9063a030455e81db095628aa060c0990831029628d80a2814316440f980a501421a8a05fc651014601141b782a5019e146c38b830904c102e61658a7f016734fc2da8629121e1c72051c00d142600341b78ae10096033c04f82a5120e0c240f7408981720222050c64d0b2207cc55382bf0dda0efc2e8409f8b2207cc17f40538cc20bd452180530c26100a04ec40501ca258204dc59102dd026617b8ae4812b13bc3ee405385ea195c0a38052811b395418f40718f76132c51a8254805f2a143b8400d80e20034038804b005d022e267879280e3015428d88e680b31b0c19983390f0d015602581f1065a0b92017c32d157d00ae0108abb010a0962014c651003a001c46587cc803b18b432f801d05da023403880290dce195c08d80f70bae093439e80410c922c9a014c08d00562c5c00e86490cbe001c509802f00d2027c06e804d020e24ac587813b052e00a4170404d81ba0bb431681b90e4219bc1c48498805f02340158b17003a1924176865f000e18b40178055012a027c0718721013a07d4059874706461684256402f80e2023400e864905da197c316802f01ba039c0718acd09ba280404e805919c60e1c55980b30c7208944518baf18d20f24637402f803a284c04680710c920bb4003816d01ea00bc55881550072028c193402f811a0074038802b1426001c0b68b170c920bb432f862d043e0ac42d984dd1c3200bc00b80d5198204f436f804d07fa2b4c20d854b063100be2d9821f05da18b404c8ccb017e022c1c4841a80570074046802f013618b417680550055026e124802f00e20074046864905da197c003862d016607340dc809b09ba027c08787210b42028205ac76f06761f1a050c62d0cbe0e1c00380b481370074354808c812b0074046864905da197c00780dd090203040b6402f803a0bb4046802f00e223fa017c00701ce13ec10f8ab1005d01c600e808d05da02543738435023601c204ac095011a141400e8895127e017a04ac0c50a0a007444a893f011a001c04a80b31562048c687808e812b18b467b86490cbe001c21c88a1156202542dc809b09062cec34580a0818b02343168cf7003a1924176865f15ea087c29885b50c0216fc05981bd005e21c42da8505112a192426f8b3b02e617bc2e3409982460612017c09902aa00e401740c381c6202204ac0071562039c0aa8b3b0129024e049887a81830ac405040bf8a8a016205bc37f153102d670c8056811b0074176808d067e055a046c62d0cbe0074176809f0cf602d4074808d016502d604f80e9003a19241768007016a202405940b5803a027c07082ed0cbe18b433d8ccb016710e400e40a1800e18b41c0409f9a4e007204ec65f1211024e15389bd054e024a04cc68b15b9025656e8aef00722972049c2a911d102360dc859a810f1db4262876881071e9c19787c2800f01dc00387fc803b000400e407d818a0c8203ac225063d01ce17680d080e31924190815f040501b6664821280c3006c2d380c5096901761cf8b5280b30d7c39c4053819a083a025c439008d01262ee8451059d011e00088e6808712f42278210807f03a44b0400b808600fc005404399022ed41e98c82807f0f7c1e28bb6806728bc210402f82aa) (ReplayFast.packedGroup 6 0xe038804300a6000c28d803104c9000e001803500ca0184039804d050e241a042c3390f2101ce0d681a880cb01cc00180650f0101ce02980a50ffd014e02180010086284c02988eb00a6031c0298003006a205413386b90e5e1c142f486fb090a1f82029c0431426014a037c4e90ea1014e03780530006133c3c1405380de022c00181ad097a00d426787df0aaa0364029852f05d21ee2037c06f00e31e4419c876a80df000c3c087ff00cb02fc0218a49006a010c03d892080c31ddc19c875c80ab02e419c8a80809b284c021c017000e1f0c19d876a8063193c4f9869301d60be43c440178f860cdc3c84003802e010c21c8d27000600d404d80810c9a013401880088087005c0008031002e10e40dc81a51a4e00f417680070c5a000c01a8029015618c404d808100860af4296853f051e1ccc35c810d067613ac3b340438ca20b9c2c44031802e18b4001803501360204661801700021aa40038094802f005c021851b00610146266807a8063002400180170062010c01a805100aa0dba028c62b0cca02041b8817d00a1010e00b8065058a010c0388887005e0a9401a8a130612241a021c061002e221c03282c5005e010c331862b006a284c483807b0d5a12f4037870515da155423c86bf0d9a03941c786e48087005c03282c51452241c443802f054a00d4328852f0b7a0c24498804301661c6a030c06500aa018443040558b6e09cc02a40618c56000c00b888700ca0b1401782cb0c9a00d429d8a13120e18c40398479010a01540288081151201ec12185bd097a1d0c3348555009627c42798060810b0a9401a83430aaa12f41844073802e221c03282c5005e0a9401a806f061101961b78016806f120406b403182a6005e00180350ca20ffc00b803103e601944f981c103860a0459983970a022cdc59c8cc3010900c600b865107fe000c04c81f300ca070411e803109ca070c5578a9f006d01960f9899f08561d040518af8806f19441ff8003155e18ac04c803503e6133c00b864f010e140422c853b11ba11ac1ca8b571962326454489b3166603c403940178ca20ffc00180350a7607cc04480170386137c1cb8c9d1666070446483610a6e016a00bc0350006022432883ff03e62abc04781a5002e00dc46e4017800619441ff801703e62abc0478065034a022407385890c6219aa047cb33047a2d942154065806a0224328809d034a00de03282870cd5005e32883ff000600d404c803703e6021c28084e1002e2d7422c8cb1198611aa043c65107fe0b2412482390cd6069414340738c562be459a866e80cb18ac590400f80ca003a001c09f0002021c04f8003011e10e40dc81cb005218c40d28d27006a032c03980dd0ebe2b341de80cd08c60862066c53b0752147437c8af715fa153a065c5b1087206e45a18d2b005a0012001c09f0ca218b404785b10136000c3548049884a1992001c09f0ca210e4693800309be0b9c0244003813e193404780870b6210e40dc81cb05da000c2cd8d2b063e157404a839b1c6e09c40c54095812a13bc05540bb8c9a03e2043c09f0002021c04f82ed1a0206943288003006a00a431880bb125e1be205bc2ed1a0206e405b8d2681770bb43548095013602ec20185590f3d02ee0c189b7025602ea043c651013e021c26e8a0105da3404693864d0092026c093804d11fd030606e8218810f027c000809f05da3404693803d0372166c354862d00061944043867b09c2026c0934087810e0cec4d6409f811e000c328888707fd023e00186510a761682031c171013d0126176862d0c9a0cfc09c8a450196156411281270c49000e2ca81530ca207cc0018049000e1404042808f00c603043358631019a26c40e140cd8c9e13444f9804b0e820c7a060c35d127e173a047c0070ca2012400181f3034a06cc0e08231011e19ac31885790386134434980cd048a03ac051c1011489023e2db864f06ba24fc42c85cf1632092a042c0070ca200d446e8457072a10d4074400382a6001c00180ed0131000e2ca80070ca2028c2db8099099e00d428080030cd61ae412187328007001c02480a30132194442c8003010a18ac23c865f0c9e0b02001c8590cbe07cc02480a3000e026423c862b0c9e0704047800307361e7c43740038e56037c001408f8ca2021627486e08093023c0428737010a038c047853b00920354328804909be001c044808501c6023c01a850101820a9415c80cf061219aa067c93f02cd030632680070386194449581a50af218c43358859018101262ca80070ca2022401a80e30b6e28a433586b90e6619f439780490a01021606787df011e038c042865109c2049c003809915b603b627281c281c7023c071873701c6001c32888dd0b2a001c3288395011e00d4280845701ce03a6186866a81cf24fc42c8505112a017a071c0a3019f0b1406740a38ca2001c05188dc81ab0b245374085846a08cc49540038366070411882190d5e000c12c820d010a3372067c1f30c9a0db44ba8541107d023e0a98007006a1944044864d0b2a033c280809d0b6e038c047866b01aa1cbc399867d009316f4024408f8b6e193442c8505127e225458c84090496023a071c00701a5035612788b081a7212419b8a8081a313944d240cf85ee07b418f40c580d203cc062813a819b012c36540c7962a247a060c6af0182)) (q (ReplayFast.packedGroup 6 0x8a40fb801315b21ad2009c0ef0006135400c85b50c52199400f80af006a1e62008c00f002e003426a83ff0a36000c00b800d001e135400c858d0aee0ffc0048a130c5216d42988023002a03bc0088013007215cc0e78e19006e11fc1de8433003e1ad427f8026803f03bc26a83ff000600642da8629097a199405780db0f3201ec3b1401181de0ffc2da86290022199402780af01b61e643b180510f7500562da805316861a4c4f9854b01d60054015400f8006005c00786f3003200242da8a330c52012400ec5b50a6207ac314866505120162007c00d002e012c1ff851b002e012c1ff8009000600642da801d001e0b9c26f805f0026000c00c858d0ae638640b2401387fe152c0098132801f000c00c86290b6a00742c6864d0cca00ec30d800f003600842a58189151622d200dc61d0119003e30e864d015a01f4075400d8012013400686cf002e016c1ff88871426003c32785b50c5200bc519853103d6006c235801f022e1b34050863700a9006e2da853103d60a240a880c509c6018c021400d8012005c02d83ff1426003c02685b50c5200bc0228531001a00e42b981cf1c3200c4235801f0066045c27186cd00360ef41e54033801200bc02685b5001e005c02d83ff142601140068573039e00c470c80390a6218a415580df00360ef428e80330082193c0308a730ae9018657e81a2806711ac00f8116806301a437e803305962aa2006c04d00b6005c017800907fe284c0228531001e18a42a586e300c200342358031022e1b3405085fd13c60152030c5b50c522b5c271872480b7003c327816b0097163c026400f801e013400b805a801f0134007804b002e002447f801d1402136402fc011009e049c03f404b809a00bc00780091426011410884e10cb21424025846b003e32ba025ca4b0095003e0048a13009a16d401780171a4a007426d800f009e19640478d2a80ab138c497864f001216d431480170dc6341c02a8127039e152c22d801b0aae0ef44cf831b096d00de3a0801b057a047c01b405588d616d42b3800d014e00c45fe8c3f17a60c0c10a888480871b3c00d81cf031900462da8011039e019c40d403b8b6a073c1d381e6807316d429a81bb03c100be00b802f00aa2822017c6950075006621d880a802f002432d804c8013002400b8018801300bc28d825d005e146c02680390011006600c804d0086016e34a83fe803300bc28d801880b32a44002401980b20d54026803900b2006201cc5b315ae0e8447280391b96289201cc36d0072289201bc2f9006d016634a804c80a7134450e4043809a16743fe402f80b2005c5098059005e017c02d8043008a015402c402f80b2014c017805f809a017c021804500c2034c02c40619492017e02987fa807300e452b405380a6021402c405b800610ea029c76b00a6005c02cc0430ff9014e509804d0ba616442988aa703e6016c225836f057e1742021c043015201ba026c0030ff1010e34a800301fa349403b8d1909a6018403b80868077000c3aa40238c9a259a00ec64d164d000e001864302d6164c0218643004605ac2bb8d1f09ae12f426a804d0a76014c17680090872349c03881a51a0a036418f81f70aba007401d86910e160adc02c8397090d016623b87ec80a7008c3218d1f09ae0134032806e8087190c0b58593009a008c3218d1f09ae01ac0b5853b0a3601bc176843900e2341418f81f70aba007445784eb117222f445585bd025a1b5a01dc0010085007649f801d0075010e29787e70fd616f451d81e3025a1b5c4c9403b8a0a017a011c6430c4e00ec02182ed1a4e10e401e81b90046014c3798a751a3e136c04680b711fe03042fb86ae80a7008c021803b087206e40d28d27007a0134000886111fe17ec06084510cda1fec2be82af0bc61c6c382869080470134021803b1a4e10e401e81b9012a0384176800110c61aa40d280b11092078c2de80230ffd010e021803b009a01cc5098887009a1bcc2bb805310c222dc40188ff018e099c2db8069035601643034053809a01cc37988b71006022469284d30de615dc251804d0a76003c0298abf0356007c20b89d280a72dc425186430c4e16dc034806d04d2014c0ec40898aee2a0443686ad0e0a02f2021c04300760134443806f81161daa021c4e70076189c026804300de026c32f8cc30eca1e2c19a87bc80df284c3ff404381121fec01d806f09462aac03681a50085026e3ba850d0f35023e284812880db2dc44958b0f057601b2038c2ed00e100ee431803a80e310e40618d26807701c401d808f01361fdc04e87190afa0abc22c8a0f072e1f8204ec0d108b215f43bc87bf05520e5c507409b811e0134336408f811e02663fb86a900dd025635480b8811f00ec044c08901171f0c19a8790811301343b540738eda1f1419a879280e3069421c804d00e100ce019846a807734641b8808916e201343798d250c86022c1b7817700763bac3cf80728117349426d804d01120674030c37116e205dc0304089809a021e1b7837115be346424b4053802a0bdc029406186de018401d8eea80e705dc18e84311d0d01c6039875d03561dda021c57b0085019628d800880c316945654053907e0c82026c0a90005012e02586cb074603940ef400380061ff2021c459082d00c665c834f1435000e021800100060024021851b00a5) (q (ReplayFast.packedGroup 4 0xd404080bb01ba04241de84331a5e025c2a5851d1b0e044c34780ff050a0c442ae812d012210dc1b2814b1d4609ba006c05d09a200fa005c0090006001432782ed087201340f48075001624bc44f400b81320022002c0030012013429886050871000e0028003132e1634258800300120bb400289970562058c0bf4003800a00240018007001a218c0074005801200440068007009a004c16d8e090d2a00140058081021600d4049400b8c9a0134298800905da18b4008887903ea001421c803d002a001c70482b1019212940b18056800b0054004804d05da004443c81f50d2a001c704800b0c36049c00282e7005a076a005c00905da004443c85610aba005402681f50d2a14c4006864d0c5a0ac40648893002e02ec09282e7000e382400982db05da0c8448d815f06ce002c4da802905b2199c012821b00f20f2461440178a9610e200ac00d00120134176801110f207d434a80071c12004c16d864d0c5a137c3548b53091219ec51b801b136e03fc085809106ca3a32009c1cd087100466938008801f02d4405400d8002002600680170012000c00784d500320ffc31485b50022159c0098dc502f62dc436486d48027000c00b800d001e135400c80090b6a00442b381cf07fe221c51986cf0c52284c298801d01de00dc23f83bd133e) (ReplayFast.packedGroup 2 0xa01dc3b5800306560004003400380061e9a003c003010500060008790800b1ff402380038006001430c804d000e265c2c6860b13fd001e00480030c9e0bb418f8009000e0bb4001864f000a10e430d861902fe198403a804d037a002c006800103d2004c16d810b0126)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31269 : (runProg 6 (evenMask 217) (s31269,get4 s31269 0) p31269).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h45 h46 h64 h69 h76 h94 h95 h100 h109 h115 h117 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u3 := (R (R (R (R Z4017 u12 12) u45 45) u76 76) u109 109)
  have u67 := (R (R (R (R Z4018 u12 12) u45 45) u76 76) u109 109)
  have u5 := (R (R (R (R Z4019 u12 12) u45 45) u76 76) u109 109)
  have u36 := (R (R (R (R (R Z4841 u12 12) u45 45) u76 76) u100 100) u109 109)
  have u53 := (R (R (R (R (R Z4879 u12 12) u45 45) u76 76) u109 109) u117 117)
  have good : Claims4 f s31269 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4883 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z973,Z5800,Z973,Z973⟩,⟨Z1925,Z7168,Z1925,Z1925⟩,(R Z2930 u128 128)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5081,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R Z1128 u94 94),Z6180,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2125 121),(R Z7769 u95 95),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3352⟩,⟨⟨Z535,Z5317,Z535,Z535⟩,⟨Z1288,Z6476,Z1288,Z1288⟩,Z2433,Z3763⟩,⟨⟨(R Z806 u76 76),Z5552,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1695 65),Z6765,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2681,(R (R (R (R Z4776 u12 12) u45 45) u76 76) u109 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4929 u45 45) u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z990 28),Z5960,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z1975 u110 110),(R Z7367 u95 95),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z342 7),Z5121,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1174 71),Z6248,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2217,Z7817,Z2217,Z2217⟩,Z3427⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R (R Z5394 u45 45) u109 109),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z6580 u95 95),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,Z2489,Z3830⟩,⟨⟨(R u65 Z856 65),(R (R Z5609 u45 45) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1755,Z6812,Z1755,Z1755⟩,(R Z2718 u100 100),(R (R Z4802 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4971 u45 45) u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1022 u92 92),Z6028,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u71 Z2013 71),Z7562,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u1 Z398 1),Z5180,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1215,Z6320,Z1215,Z1215⟩,Z2245,Z3522⟩,⟨⟨Z705,Z5454,Z705,Z705⟩,⟨(R u28 (R Z1420 u12 12) 28),Z6640,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,(R (R Z2585 u54 54) u58 58),Z3883⟩,⟨⟨Z902,Z5710,Z902,Z902⟩,⟨(R (R Z1813 u67 67) u100 100),Z6858,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,(R u53 Z2829 53),(R (R Z4829 u12 12) u76 76)⟩⟩,⟨⟨⟨Z288,(R (R Z5013 u45 45) u109 109),Z288,Z288⟩,⟨Z1082,Z6100,Z1082,Z1082⟩,⟨Z2064,Z7632,Z2064,Z2064⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z476,Z5236,Z476,Z476⟩,⟨Z1233,Z6400,Z1233,Z1233⟩,(R (R Z2293 u76 76) u100 100),Z3613⟩,⟨⟨(R Z754 u95 95),(R (R Z5486 u45 45) u109 109),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1579,Z6704,Z1579,Z1579⟩,(R u115 Z2649 115),(R (R Z4753 u12 12) u76 76)⟩,⟨⟨Z922,Z5754,Z922,Z922⟩,⟨(R u36 Z1834 36),Z6909,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R (R Z2902 u54 54) u64 64),(R (R (R (R Z4860 u12 12) u45 45) u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4891 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u28 Z978 28),(R (R Z5821 u45 45) u109 109),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1937,Z7221,Z1937,Z1937⟩,(R u121 Z2950 121)⟩,⟨⟨(R u71 Z330 71),Z5089,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1137 7),(R Z6200 u95 95),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2166,(R Z7785 u95 95),Z2166,Z2166⟩,Z3372⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z5332 u45 45) u109 109),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R (R Z1336 u92 92) u94 94),Z6492,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R Z2448 u109 109),Z3780⟩,⟨⟨Z811,(R (R Z5564 u45 45) u109 109),Z811,Z811⟩,⟨(R u65 Z1703 65),Z6798,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u36 Z2685 36),(R (R Z4786 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4944 u45 45) u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1002,Z5976,Z1002,Z1002⟩,⟨(R u7 Z1984 7),Z7470,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z362 71),Z5138,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1195,Z6268,Z1195,Z1195⟩,⟨Z2223,Z7833,Z2223,Z2223⟩,Z3469⟩,⟨⟨Z654,Z5401,Z654,Z654⟩,⟨(R u28 Z1395 28),(R Z6596 u95 95),(R u28 Z1395 28),(R u28 Z1395 28)⟩,(R (R Z2504 u110 110) u128 128),Z3837⟩,⟨⟨Z877,Z5616,Z877,Z877⟩,⟨(R Z1759 u100 100),Z6817,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R (R (R u53 Z2743 53) u54 54) u61 61),(R (R Z4806 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),(R (R Z4983 u45 45) u109 109),(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,⟨(R u53 Z1038 53),Z6044,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u71 Z2021 71),(R Z7598 u95 95),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u65 Z421 65),(R (R Z5200 u45 45) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1221,Z6340,Z1221,Z1221⟩,(R u36 Z2253 36),Z3545⟩,⟨⟨(R u7 Z716 7),Z5461,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1495 u94 94) u95 95),Z6656,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,Z2599,(R (R Z4736 u12 12) u76 76)⟩,⟨⟨Z906,(R (R Z5717 u45 45) u109 109),Z906,Z906⟩,⟨(R u36 Z1822 36),Z6864,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u115 Z2857 115),(R (R Z4835 u12 12) u76 76)⟩⟩,⟨⟨⟨Z293,(R (R Z5033 u45 45) u109 109),Z293,Z293⟩,⟨Z1103,Z6116,Z1103,Z1103⟩,⟨Z2076,Z7663,Z2076,Z2076⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z486,Z5245,Z486,Z486⟩,⟨(R u57 Z1242 57),Z6420,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u62 (R u46 Z2364 46) 62),Z3647⟩,⟨⟨(R Z780 u12 12),Z5498,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1614,Z6718,Z1614,Z1614⟩,(R u115 Z2658 115),(R (R Z4759 u12 12) u76 76)⟩,⟨⟨(R (R Z942 u3 3) u51 51),(R (R Z5766 u45 45) u109 109),(R (R Z942 u3 3) u51 51),(R (R Z942 u3 3) u51 51)⟩,⟨(R u36 Z1838 36),Z6963,(R u36 Z1838 36),(R u36 Z1838 36)⟩,Z2908,(R (R Z4866 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4906,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z982,(R (R Z5836 u45 45) u109 109),Z982,Z982⟩,⟨Z1957,(R Z7264 u95 95),Z1957,Z1957⟩,(R u121 Z2954 121)⟩,⟨⟨Z334,(R (R Z5094 u45 45) u109 109),Z334,Z334⟩,⟨(R u7 Z1146 7),Z6216,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2185 u110 110),Z7799,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3378⟩,⟨⟨(R Z620 u5 5),Z5350,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1341,Z6512,Z1341,Z1341⟩,(R Z2453 u109 109),Z3806⟩,⟨⟨(R u65 Z840 65),Z5576,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1715 36),Z6803,(R u36 Z1715 36),(R u36 Z1715 36)⟩,(R u115 Z2696 115),(R (R (R (R Z4791 u12 12) u45 45) u76 76) u109 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4956,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1009,(R Z5996 u95 95),Z1009,Z1009⟩,⟨(R u7 Z1992 7),Z7495,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z366 71),Z5151,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1203,Z6284,Z1203,Z1203⟩,⟨Z2236,Z7844,Z2236,Z2236⟩,Z3488⟩,⟨⟨Z679,Z5428,Z679,Z679⟩,⟨(R u28 Z1401 28),Z6612,(R u28 Z1401 28),(R u28 Z1401 28)⟩,(R u121 (R u115 Z2535 115) 121),Z3861⟩,⟨⟨Z888,(R (R Z5625 u45 45) u109 109),Z888,Z888⟩,⟨Z1763,Z6827,Z1763,Z1763⟩,(R u126 Z2813 126),(R (R Z4812 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u100 100),Z4989,(R (R (R Z192 u67 67) u76 76) u100 100),(R (R (R Z192 u67 67) u76 76) u100 100)⟩,⟨(R Z1070 u69 69),Z6060,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2030,Z7607,Z2030,Z2030⟩,Z3071⟩,⟨⟨(R u65 Z428 65),Z5212,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1225,Z6356,Z1225,Z1225⟩,Z2269,Z3564⟩,⟨⟨(R u7 Z723 7),Z5466,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1557,Z6672,Z1557,Z1557⟩,Z2608,(R (R (R (R Z4743 u12 12) u45 45) u76 76) u109 109)⟩,⟨⟨Z910,(R (R Z5730 u45 45) u109 109),Z910,Z910⟩,⟨(R u36 Z1826 36),Z6872,(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R Z2875 u117 117),(R (R Z4850 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5040,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1114,(R Z6136 u95 95),Z1114,Z1114⟩,⟨(R Z2081 u100 100),Z7678,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R (R Z3260 u95 95) u128 128)⟩,⟨⟨(R Z490 u76 76),(R (R Z5269 u45 45) u109 109),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u121 Z1270 121),Z6440,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u46 (R Z2370 u45 45) 46),Z3663⟩,⟨⟨Z787,Z5514,Z787,Z787⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z6726,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,(R u115 Z2663 115),(R (R Z4765 u12 12) u76 76)⟩,⟨⟨(R u115 Z950 115),Z5772,(R u115 Z950 115),(R u115 Z950 115)⟩,⟨(R u53 Z1877 53),Z6978,(R u53 Z1877 53),(R u53 Z1877 53)⟩,Z2916,(R (R Z4870 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4913 u45 45) u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z986,Z5842,Z986,Z986⟩,⟨Z1969,Z7270,Z1969,Z1969⟩,(R u121 Z2958 121)⟩,⟨⟨(R u7 Z338 7),Z5105,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),Z6232,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2189,Z7810,Z2189,Z2189⟩,Z3386⟩,⟨⟨Z628,Z5380,Z628,Z628⟩,⟨Z1358,Z6528,Z1358,Z1358⟩,Z2463,Z3826⟩,⟨⟨(R u65 Z849 65),Z5602,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1728 36),Z6807,(R u36 Z1728 36),(R u36 Z1728 36)⟩,Z2703,(R (R Z4797 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4960,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1018 u92 92),Z6012,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u7 Z1997 7),Z7514,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z370 71),(R (R Z5169 u45 45) u109 109),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1209,Z6300,Z1209,Z1209⟩,Z2240,Z3501⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5437,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u28 Z1409 28),Z6624,(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R u121 (R u115 Z2548 115) 121),Z3875⟩,⟨⟨Z895,Z5636,Z895,Z895⟩,⟨Z1802,(R Z6851 u95 95),Z1802,Z1802⟩,(R Z2821 u117 117),(R (R Z4819 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5005,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R (R Z1075 u69 69) u117 117),Z6080,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u36 Z2047 36),Z7621,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨Z440,Z5221,Z440,Z440⟩,⟨Z1229,Z6380,Z1229,Z1229⟩,(R Z2289 u100 100),Z3591⟩,⟨⟨(R u71 Z740 71),(R (R Z5473 u45 45) u109 109),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1568,Z6688,Z1568,Z1568⟩,(R u115 Z2643 115),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨Z914,Z5736,Z914,Z914⟩,⟨(R u36 Z1830 36),Z6878,(R u36 Z1830 36),(R u36 Z1830 36)⟩,Z2888,(R (R Z4856 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5065 u45 45) u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1123 u94 94),Z6152,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2112 121),Z7705,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3326⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R Z5291 u45 45) u109 109),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R u121 Z1277 121),(R Z6460 u95 95),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2423 u45 45),Z3752⟩,⟨⟨Z799,Z5541,Z799,Z799⟩,⟨(R u1 Z1672 1),Z6757,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2677,(R (R Z4771 u12 12) u76 76)⟩,⟨⟨(R Z964 u67 67),Z5778,(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),Z7017,(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,(R Z2925 u128 128),(R (R (R (R Z4877 u12 12) u45 45) u76 76) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4886 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z974,Z5801,Z974,Z974⟩,⟨(R u46 Z1926 46),(R Z7179 u95 95),(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z320 71),Z5085,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1129,Z6184,Z1129,Z1129⟩,⟨(R Z2131 u109 109),(R Z7772 u95 95),(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3353⟩,⟨⟨Z538,(R (R Z5319 u45 45) u109 109),Z538,Z538⟩,⟨(R u28 Z1302 28),Z6480,(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2434,Z3775⟩,⟨⟨(R Z807 u76 76),Z5558,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u65 Z1698 65),Z6774,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u36 Z2682 36),(R (R Z4777 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4937,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z997,Z5964,Z997,Z997⟩,⟨(R Z1976 u110 110),Z7375,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z343 7),Z5124,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1177 u95 95),Z6252,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2219,Z7823,Z2219,Z2219⟩,Z3428⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R (R Z5395 u45 45) u109 109),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R Z1391 u92 92),(R Z6584 u95 95),(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2498,Z3831⟩,⟨⟨Z859,Z5610,Z859,Z859⟩,⟨Z1756,Z6813,Z1756,Z1756⟩,(R u53 Z2735 53),(R (R Z4803 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,Z4972,Z141,Z141⟩,⟨Z1023,Z6032,Z1023,Z1023⟩,⟨(R u71 Z2016 71),(R Z7569 u95 95),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u1 Z405 1),Z5181,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1217,Z6324,Z1217,Z1217⟩,(R u36 Z2247 36),Z3528⟩,⟨⟨(R u7 Z707 7),(R (R Z5456 u45 45) u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1461,Z6644,Z1461,Z1461⟩,(R (R Z2586 u54 54) u58 58),Z3884⟩,⟨⟨Z903,Z5711,Z903,Z903⟩,⟨(R u36 Z1819 36),Z6859,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u53 Z2839 53),(R (R (R (R Z4830 u12 12) u45 45) u76 76) u109 109)⟩⟩,⟨⟨⟨Z289,Z5014,Z289,Z289⟩,⟨Z1088,Z6104,Z1088,Z1088⟩,⟨Z2070,Z7639,Z2070,Z2070⟩,(R u126 Z3197 126)⟩,⟨⟨Z483,Z5237,Z483,Z483⟩,⟨Z1234,Z6404,Z1234,Z1234⟩,(R (R Z2294 u76 76) u100 100),Z3620⟩,⟨⟨Z758,(R (R Z5487 u45 45) u109 109),Z758,Z758⟩,⟨Z1606,Z6708,Z1606,Z1606⟩,(R u115 Z2651 115),(R (R Z4755 u12 12) u76 76)⟩,⟨⟨(R Z938 u3 3),(R (R Z5761 u45 45) u109 109),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u36 Z1835 36),Z6911,(R u36 Z1835 36),(R u36 Z1835 36)⟩,(R (R Z2904 u54 54) u64 64),(R (R Z4861 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4892 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z979 28),(R (R Z5822 u45 45) u109 109),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1951,Z7226,Z1951,Z1951⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z331 71),Z5091,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),Z6204,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2171,(R Z7792 u95 95),Z2171,Z2171⟩,Z3373⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z5342,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z6500 u95 95),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R Z2449 u109 109),Z3782⟩,⟨⟨(R u1 Z814 1),(R (R Z5565 u45 45) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),Z6799,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u36 Z2686 36),(R (R Z4788 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4952,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1003,Z5980,Z1003,Z1003⟩,⟨(R u7 Z1986 7),Z7483,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z363 71),(R (R Z5140 u45 45) u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1197,Z6272,Z1197,Z1197⟩,⟨Z2224,Z7835,Z2224,Z2224⟩,Z3470⟩,⟨⟨(R u46 Z656 46),Z5418,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u28 Z1396 28),(R Z6600 u95 95),(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R (R Z2506 u110 110) u128 128),Z3854⟩,⟨⟨Z879,(R (R Z5617 u45 45) u109 109),Z879,Z879⟩,⟨(R Z1760 u100 100),Z6821,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R (R u53 Z2744 53) u54 54) u61 61),(R (R Z4807 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u76 76) u100 100),Z4984,(R (R (R Z189 u67 67) u76 76) u100 100),(R (R (R Z189 u67 67) u76 76) u100 100)⟩,⟨(R Z1044 u5 5),Z6048,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u71 Z2022 71),(R Z7599 u95 95),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 (R u115 Z3058 115) 121)⟩,⟨⟨(R u65 Z422 65),Z5207,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1222,Z6344,Z1222,Z1222⟩,Z2254,Z3546⟩,⟨⟨(R u7 Z719 7),Z5463,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1496 u94 94) u95 95),Z6660,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,Z2602,(R (R Z4737 u12 12) u76 76)⟩,⟨⟨Z907,(R (R Z5725 u45 45) u109 109),Z907,Z907⟩,⟨(R u36 Z1823 36),Z6865,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u115 Z2858 115),(R (R Z4836 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5034 u45 45) u109 109),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1105,Z6120,Z1105,Z1105⟩,⟨(R Z2077 u100 100),Z7665,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R Z487 u76 76),Z5246,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u57 Z1248 57),Z6424,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u62 (R u46 Z2365 46) 62),Z3653⟩,⟨⟨Z782,Z5510,Z782,Z782⟩,⟨(R u28 Z1623 28),(R Z6722 u95 95),(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R u115 Z2660 115),(R (R (R (R Z4760 u12 12) u45 45) u76 76) u109 109)⟩,⟨⟨(R (R Z943 u3 3) u51 51),(R (R Z5767 u45 45) u109 109),(R (R Z943 u3 3) u51 51),(R (R Z943 u3 3) u51 51)⟩,⟨(R u36 Z1839 36),Z6966,(R u36 Z1839 36),(R u36 Z1839 36)⟩,Z2910,(R (R Z4867 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4908,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z983,(R (R Z5837 u45 45) u109 109),Z983,Z983⟩,⟨Z1962,Z7265,Z1962,Z1962⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z335 7),Z5099,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),Z6220,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2186,Z7801,Z2186,Z2186⟩,Z3382⟩,⟨⟨(R (R Z621 u5 5) u45 45),(R (R Z5365 u45 45) u109 109),(R (R Z621 u5 5) u45 45),(R (R Z621 u5 5) u45 45)⟩,⟨(R u28 Z1346 28),Z6516,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2454,Z3809⟩,⟨⟨(R u65 Z843 65),Z5598,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1723 36),Z6804,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u115 Z2697 115),(R (R Z4792 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4957,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1012,Z6000,Z1012,Z1012⟩,⟨(R u7 Z1993 7),Z7499,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z367 71),Z5154,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1205,Z6288,Z1205,Z1205⟩,⟨Z2237,Z7845,Z2237,Z2237⟩,Z3489⟩,⟨⟨Z680,Z5430,Z680,Z680⟩,⟨(R u28 Z1403 28),Z6616,(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R u121 Z2541 121),Z3862⟩,⟨⟨Z891,(R (R Z5629 u45 45) u109 109),Z891,Z891⟩,⟨(R Z1764 u100 100),Z6837,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u126 Z2815 126),(R (R Z4816 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4990,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z6068 u95 95),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u36 Z2036 36),Z7608,(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u28 Z3091 28)⟩,⟨⟨(R u65 Z430 65),(R (R Z5214 u45 45) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1226,Z6360,Z1226,Z1226⟩,Z2271,Z3566⟩,⟨⟨(R u7 Z725 7),Z5467,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1558,Z6676,Z1558,Z1558⟩,Z2610,(R (R Z4744 u12 12) u76 76)⟩,⟨⟨Z911,(R (R Z5731 u45 45) u109 109),Z911,Z911⟩,⟨(R u36 Z1827 36),Z6874,(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2878,(R (R (R (R Z4851 u12 12) u45 45) u76 76) u109 109)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5041,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1115,Z6140,Z1115,Z1115⟩,⟨(R Z2082 u100 100),Z7680,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨(R Z492 u76 76),Z5276,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u121 Z1271 121),Z6444,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2401,Z3670⟩,⟨⟨Z788,Z5515,Z788,Z788⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z6750,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,(R u115 Z2664 115),(R (R Z4766 u12 12) u76 76)⟩,⟨⟨(R u115 Z952 115),Z5773,(R u115 Z952 115),(R u115 Z952 115)⟩,⟨(R (R Z1893 u5 5) u45 45),Z6988,(R (R Z1893 u5 5) u45 45),(R (R Z1893 u5 5) u45 45)⟩,Z2917,(R (R Z4874 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4914,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u28 Z987 28),Z5850,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z1971 u110 110),Z7278,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u121 Z2959 121)⟩,⟨⟨(R u7 Z339 7),(R (R Z5107 u45 45) u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),Z6236,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2196,Z7812,Z2196,Z2196⟩,Z3388⟩,⟨⟨Z631,(R (R Z5382 u45 45) u109 109),Z631,Z631⟩,⟨Z1381,Z6532,Z1381,Z1381⟩,Z2472,Z3827⟩,⟨⟨(R u65 Z851 65),Z5605,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1743,(R Z6809 u95 95),Z1743,Z1743⟩,Z2705,(R (R Z4798 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4964,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1019,Z6016,Z1019,Z1019⟩,⟨(R u71 Z2007 71),Z7518,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3034 57)⟩,⟨⟨Z387,(R (R Z5170 u45 45) u109 109),Z387,Z387⟩,⟨Z1210,Z6304,Z1210,Z1210⟩,Z2241,Z3503⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5440,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u28 Z1412 28),Z6628,(R u28 Z1412 28),(R u28 Z1412 28)⟩,Z2560,Z3880⟩,⟨⟨Z897,Z5642,Z897,Z897⟩,⟨(R u115 Z1803 115),(R Z6852 u95 95),(R u115 Z1803 115),(R u115 Z1803 115)⟩,Z2825,(R (R Z4825 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5006,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1076,Z6084,Z1076,Z1076⟩,⟨(R u36 Z2048 36),Z7623,(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R Z3121 u92 92)⟩,⟨⟨Z459,Z5222,Z459,Z459⟩,⟨Z1230,Z6384,Z1230,Z1230⟩,(R (R Z2290 u76 76) u100 100),Z3594⟩,⟨⟨(R u71 Z742 71),Z5480,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1574,Z6694,Z1574,Z1574⟩,(R u115 Z2645 115),(R (R Z4750 u12 12) u76 76)⟩,⟨⟨Z916,Z5737,Z916,Z916⟩,⟨(R u36 Z1831 36),Z6879,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2897,(R (R Z4857 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5071,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1124 u94 94),Z6168,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2117 121),Z7708,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3327⟩,⟨⟨(R (R Z517 u3 3) u12 12),Z5297,(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R u121 Z1279 121),Z6464,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2425 u45 45),Z3753⟩,⟨⟨Z800,(R (R Z5543 u45 45) u109 109),Z800,Z800⟩,⟨(R u65 Z1689 65),Z6758,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u36 Z2678 36),(R (R Z4773 u12 12) u76 76)⟩,⟨⟨Z970,Z5786,Z970,Z970⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z7032,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,(R Z2926 u128 128),(R (R (R (R Z4880 u12 12) u45 45) u76 76) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4887 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u28 Z975 28),(R (R Z5817 u45 45) u109 109),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1928,Z7185,Z1928,Z1928⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z321 71),Z5086,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),Z6188,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u46 Z2154 46),(R Z7774 u95 95),(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3355⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z5324,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6484,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2435,Z3776⟩,⟨⟨(R Z809 u76 76),(R (R Z5559 u45 45) u109 109),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1700 65),Z6793,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u36 Z2683 36),(R (R Z4782 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4939,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z999,Z5968,Z999,Z999⟩,⟨Z1977,Z7440,Z1977,Z1977⟩,(R u121 Z2964 121)⟩,⟨⟨(R u7 Z344 7),Z5125,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1182,(R Z6260 u95 95),Z1182,Z1182⟩,⟨Z2220,Z7825,Z2220,Z2220⟩,Z3443⟩,⟨⟨Z652,(R (R Z5396 u45 45) u109 109),Z652,Z652⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z6588 u95 95),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,(R (R Z2501 u110 110) u128 128),Z3833⟩,⟨⟨Z864,Z5614,Z864,Z864⟩,⟨Z1757,Z6814,Z1757,Z1757⟩,(R (R (R u53 Z2740 53) u54 54) u61 61),(R (R Z4804 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4980,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u53 Z1027 53),Z6036,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u71 Z2018 71),Z7576,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 (R u115 Z3055 115) 121)⟩,⟨⟨(R u65 Z415 65),Z5190,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1219,Z6328,Z1219,Z1219⟩,Z2248,Z3530⟩,⟨⟨(R u7 Z710 7),Z5457,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6648,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2596,(R (R Z4733 u12 12) u76 76)⟩,⟨⟨Z904,Z5714,Z904,Z904⟩,⟨(R u36 Z1820 36),Z6861,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R Z2850 u51 51),(R (R Z4831 u12 12) u76 76)⟩⟩,⟨⟨⟨Z290,(R (R Z5029 u45 45) u109 109),Z290,Z290⟩,⟨(R (R Z1098 u30 30) u54 54),Z6108,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2071,(R Z7658 u95 95),Z2071,Z2071⟩,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩,⟨⟨Z484,(R (R Z5239 u45 45) u109 109),Z484,Z484⟩,⟨Z1235,Z6408,Z1235,Z1235⟩,(R u62 (R u46 Z2360 46) 62),Z3642⟩,⟨⟨Z774,Z5488,Z774,Z774⟩,⟨(R u28 Z1611 28),Z6712,(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R u115 Z2655 115),(R (R Z4757 u12 12) u76 76)⟩,⟨⟨(R (R Z940 u3 3) u51 51),(R (R Z5762 u45 45) u109 109),(R (R Z940 u3 3) u51 51),(R (R Z940 u3 3) u51 51)⟩,⟨(R u36 Z1836 36),Z6912,(R u36 Z1836 36),(R u36 Z1836 36)⟩,Z2905,(R (R Z4862 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4893 u12 12) u76 76),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z980,(R (R Z5827 u45 45) u109 109),Z980,Z980⟩,⟨Z1953,(R Z7259 u95 95),Z1953,Z1953⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z332 71),Z5092,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),Z6208,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2177,(R Z7796 u95 95),Z2177,Z2177⟩,Z3375⟩,⟨⟨(R Z545 u67 67),(R (R Z5344 u45 45) u109 109),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R Z1339 u94 94),Z6504,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R Z2450 u109 109),Z3803⟩,⟨⟨(R u1 Z817 1),Z5566,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1706,Z6800,Z1706,Z1706⟩,(R u115 Z2693 115),(R (R Z4789 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4953,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1006,Z5984,Z1006,Z1006⟩,⟨(R u7 Z1987 7),Z7484,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z364 71),Z5142,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1198,Z6276,Z1198,Z1198⟩,⟨Z2230,Z7838,Z2230,Z2230⟩,Z3471⟩,⟨⟨Z657,(R (R Z5423 u45 45) u109 109),Z657,Z657⟩,⟨(R u28 Z1398 28),Z6604,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2507,Z3858⟩,⟨⟨Z882,Z5618,Z882,Z882⟩,⟨(R Z1761 u100 100),Z6824,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u126 Z2809 126),(R (R Z4810 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z4985,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨Z1054,Z6052,Z1054,Z1054⟩,⟨(R u71 Z2023 71),(R Z7604 u95 95),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 (R u115 Z3059 115) 121)⟩,⟨⟨(R u65 Z424 65),Z5208,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1223,Z6348,Z1223,Z1223⟩,(R u36 Z2256 36),Z3547⟩,⟨⟨(R u7 Z720 7),Z5464,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1497 u94 94) u95 95),Z6664,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,Z2605,(R (R Z4738 u12 12) u76 76)⟩,⟨⟨Z908,(R (R Z5726 u45 45) u109 109),Z908,Z908⟩,⟨(R u36 Z1824 36),Z6867,(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u115 Z2868 115),(R (R Z4837 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5035 u45 45) u109 109),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1106,Z6124,Z1106,Z1106⟩,⟨(R Z2078 u100 100),Z7668,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z488 u76 76),(R (R Z5260 u45 45) u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 Z1265 121),Z6428,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u62 (R u46 Z2367 46) 62),Z3658⟩,⟨⟨(R Z783 u12 12),Z5511,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R (R Z1653 u92 92) u94 94) u95 95),Z6723,(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R (R Z1653 u92 92) u94 94) u95 95)⟩,(R u115 Z2661 115),(R (R Z4761 u12 12) u76 76)⟩,⟨⟨Z945,Z5768,Z945,Z945⟩,⟨Z1871,Z6974,Z1871,Z1871⟩,Z2911,(R (R (R (R Z4868 u12 12) u45 45) u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4910,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z984 28),Z5840,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1963,Z7266,Z1963,Z1963⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z336 7),Z5100,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),Z6224,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2187 u110 110),Z7806,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3384⟩,⟨⟨(R (R Z623 u5 5) u45 45),(R (R Z5374 u45 45) u109 109),(R (R Z623 u5 5) u45 45),(R (R Z623 u5 5) u45 45)⟩,⟨(R u28 Z1347 28),Z6520,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u46 Z2458 46),Z3823⟩,⟨⟨(R u65 Z845 65),(R (R Z5600 u45 45) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1724 36),Z6805,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R u115 Z2699 115),(R (R Z4793 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4958 u45 45) u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1015,Z6004,Z1015,Z1015⟩,⟨(R u7 Z1995 7),Z7500,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z368 71),(R (R Z5157 u45 45) u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1206,Z6292,Z1206,Z1206⟩,⟨Z2238,Z7849,Z2238,Z2238⟩,Z3498⟩,⟨⟨Z683,Z5433,Z683,Z683⟩,⟨(R u28 Z1405 28),Z6620,(R u28 Z1405 28),(R u28 Z1405 28)⟩,(R u121 Z2542 121),Z3866⟩,⟨⟨Z892,(R (R Z5630 u45 45) u109 109),Z892,Z892⟩,⟨Z1765,(R Z6848 u95 95),Z1765,Z1765⟩,(R u126 Z2816 126),(R (R Z4817 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,Z5002,Z247,Z247⟩,⟨(R (R Z1073 u69 69) u117 117),Z6072,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u36 Z2041 36),Z7610,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u65 Z431 65),Z5215,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1227,(R Z6368 u95 95),Z1227,Z1227⟩,Z2274,Z3568⟩,⟨⟨(R u71 Z733 71),Z5471,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1560,Z6680,Z1560,Z1560⟩,Z2611,(R (R Z4745 u12 12) u76 76)⟩,⟨⟨Z912,Z5732,Z912,Z912⟩,⟨(R u36 Z1828 36),Z6876,(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2884,(R (R Z4852 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5060,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1118,Z6144,Z1118,Z1118⟩,⟨Z2083,Z7683,Z2083,Z2083⟩,Z3318⟩,⟨⟨Z493,(R (R Z5285 u45 45) u109 109),Z493,Z493⟩,⟨(R u121 Z1274 121),Z6448,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2407,Z3713⟩,⟨⟨Z794,Z5520,Z794,Z794⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6752,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,(R u115 Z2665 115),(R (R Z4767 u12 12) u76 76)⟩,⟨⟨(R u115 Z958 115),Z5776,(R u115 Z958 115),(R u115 Z958 115)⟩,⟨Z1898,Z7011,Z1898,Z1898⟩,Z2920,(R (R Z4875 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4919,Z35,Z35⟩,⟨(R u28 Z988 28),Z5860,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R Z1972 u110 110),Z7285,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u121 Z2960 121)⟩,⟨⟨(R u7 Z340 7),Z5117,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),Z6240,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2198,Z7813,Z2198,Z2198⟩,Z3422⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z5389,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z6572 u95 95),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,Z2485,Z3828⟩,⟨⟨(R u65 Z853 65),Z5607,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1744,Z6810,Z1744,Z1744⟩,Z2707,(R (R Z4799 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4965,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1020 u92 92),Z6020,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u71 Z2010 71),Z7544,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z5171 u45 45) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1212,Z6308,Z1212,Z1212⟩,Z2242,Z3505⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5441,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z6632,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,(R (R Z2581 u54 54) u58 58),Z3881⟩,⟨⟨Z899,Z5650,Z899,Z899⟩,⟨(R u115 Z1805 115),Z6856,(R u115 Z1805 115),(R u115 Z1805 115)⟩,(R u53 Z2827 53),(R (R Z4827 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5010,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1077,Z6092,Z1077,Z1077⟩,⟨Z2058,Z7625,Z2058,Z2058⟩,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨Z472,(R (R Z5227 u45 45) u109 109),Z472,Z472⟩,⟨Z1231,Z6392,Z1231,Z1231⟩,(R Z2291 u76 76),Z3609⟩,⟨⟨(R u71 Z746 71),(R (R Z5481 u45 45) u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1577,Z6696,Z1577,Z1577⟩,(R u115 Z2646 115),(R (R Z4751 u12 12) u76 76)⟩,⟨⟨Z917,Z5750,Z917,Z917⟩,⟨(R u36 Z1832 36),Z6880,(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R (R Z2899 u54 54) u64 64),(R (R Z4858 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5073,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1126 u94 94),Z6172,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2119 121),Z7714,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3335⟩,⟨⟨(R (R Z518 u3 3) u12 12),Z5310,(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R u121 Z1280 121),Z6468,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2427 u45 45),Z3754⟩,⟨⟨Z804,Z5550,Z804,Z804⟩,⟨(R u65 Z1692 65),Z6762,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2679,(R (R Z4774 u12 12) u76 76)⟩,⟨⟨Z971,(R (R Z5794 u45 45) u109 109),Z971,Z971⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z7163,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,(R Z2928 u128 128),(R (R (R (R Z4881 u12 12) u45 45) u76 76) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4888 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z976,(R (R Z5820 u45 45) u109 109),Z976,Z976⟩,⟨Z1931,Z7215,Z1931,Z1931⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z322 71),Z5088,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),Z6192,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2160 u58 58),(R Z7778 u95 95),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3357⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z5325,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1322,Z6488,Z1322,Z1322⟩,Z2437,Z3778⟩,⟨⟨(R Z810 u76 76),(R (R Z5563 u45 45) u109 109),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1701 65),Z6794,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2684,(R (R Z4784 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4941,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1000,Z5972,Z1000,Z1000⟩,⟨(R u7 Z1981 7),(R Z7457 u95 95),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z361 71),Z5126,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1193,Z6264,Z1193,Z1193⟩,⟨Z2222,Z7828,Z2222,Z2222⟩,Z3445⟩,⟨⟨Z653,Z5397,Z653,Z653⟩,⟨(R Z1393 u95 95),(R Z6592 u95 95),(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R (R Z2503 u110 110) u128 128),Z3835⟩,⟨⟨Z871,Z5615,Z871,Z871⟩,⟨Z1758,Z6816,Z1758,Z1758⟩,(R (R (R u53 Z2741 53) u54 54) u61 61),(R (R (R (R Z4805 u12 12) u45 45) u76 76) u109 109)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),Z4981,(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,⟨(R u53 Z1032 53),Z6040,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u71 Z2019 71),Z7586,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3056 121)⟩,⟨⟨(R u65 Z418 65),Z5193,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1220,Z6332,Z1220,Z1220⟩,(R u36 Z2250 36),Z3534⟩,⟨⟨(R u7 Z713 7),Z5458,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6652,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2598,(R (R Z4735 u12 12) u76 76)⟩,⟨⟨Z905,Z5716,Z905,Z905⟩,⟨(R u36 Z1821 36),Z6862,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u115 Z2856 115),(R (R Z4832 u12 12) u76 76)⟩⟩,⟨⟨⟨Z292,(R (R Z5030 u45 45) u109 109),Z292,Z292⟩,⟨(R (R Z1102 u30 30) u54 54),Z6112,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2072,Z7662,Z2072,Z2072⟩,Z3231⟩,⟨⟨Z485,Z5241,Z485,Z485⟩,⟨(R u57 Z1239 57),(R Z6416 u95 95),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u62 (R u46 Z2362 46) 62),Z3645⟩,⟨⟨(R Z779 u12 12),Z5493,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u28 Z1612 28),Z6717,(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R u115 Z2656 115),(R (R Z4758 u12 12) u76 76)⟩,⟨⟨(R (R Z941 u3 3) u51 51),(R (R Z5765 u45 45) u109 109),(R (R Z941 u3 3) u51 51),(R (R Z941 u3 3) u51 51)⟩,⟨(R u36 Z1837 36),Z6955,(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z2907,(R (R Z4865 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4903 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z981 28),(R (R Z5835 u45 45) u109 109),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1954,(R Z7262 u95 95),Z1954,Z1954⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5093,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u7 Z1145 7),Z6212,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2183 u110 110),Z7798,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3376⟩,⟨⟨Z599,Z5349,Z599,Z599⟩,⟨(R (R Z1340 u92 92) u94 94),Z6508,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R Z2451 u109 109),Z3805⟩,⟨⟨(R u1 Z823 1),Z5571,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,Z6801,Z1712,Z1712⟩,(R u115 Z2694 115),(R (R Z4790 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4955,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1008,Z5988,Z1008,Z1008⟩,⟨(R u7 Z1990 7),Z7489,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3018⟩,⟨⟨(R u71 Z365 71),(R (R Z5149 u45 45) u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1200,Z6280,Z1200,Z1200⟩,⟨Z2233,Z7843,Z2233,Z2233⟩,Z3472⟩,⟨⟨Z663,Z5425,Z663,Z663⟩,⟨(R u28 Z1399 28),Z6608,(R u28 Z1399 28),(R u28 Z1399 28)⟩,(R u57 (R u53 Z2512 53) 57),Z3859⟩,⟨⟨Z885,Z5624,Z885,Z885⟩,⟨(R Z1762 u100 100),Z6825,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u126 Z2812 126),(R (R Z4811 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u100 100),Z4988,(R (R (R Z191 u67 67) u76 76) u100 100),(R (R (R Z191 u67 67) u76 76) u100 100)⟩,⟨Z1060,Z6056,Z1060,Z1060⟩,⟨Z2024,Z7605,Z2024,Z2024⟩,(R u121 Z3060 121)⟩,⟨⟨(R u65 Z427 65),Z5209,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1224,Z6352,Z1224,Z1224⟩,(R u36 Z2259 36),Z3550⟩,⟨⟨(R u7 Z722 7),(R (R Z5465 u45 45) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1554,Z6668,Z1554,Z1554⟩,Z2607,(R (R Z4742 u12 12) u76 76)⟩,⟨⟨Z909,(R (R Z5729 u45 45) u109 109),Z909,Z909⟩,⟨(R u36 Z1825 36),Z6869,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u115 Z2869 115),(R (R Z4849 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5036,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1108,Z6128,Z1108,Z1108⟩,⟨(R Z2079 u100 100),Z7669,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R (R Z3259 u95 95) u128 128)⟩,⟨⟨(R Z489 u76 76),Z5267,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u121 Z1268 121),Z6432,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u62 (R u46 Z2368 46) 62),Z3661⟩,⟨⟨(R Z784 u12 12),(R (R Z5513 u45 45) u109 109),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z6725,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,(R u115 Z2662 115),(R (R Z4762 u12 12) u76 76)⟩,⟨⟨(R u115 Z947 115),Z5771,(R u115 Z947 115),(R u115 Z947 115)⟩,⟨(R u53 Z1874 53),Z6977,(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z2914,(R (R Z4869 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4911,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z985 28),Z5841,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1966,Z7267,Z1966,Z1966⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z337 7),Z5101,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),Z6228,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2188 u110 110),Z7808,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3385⟩,⟨⟨(R (R Z625 u5 5) u45 45),Z5375,(R (R Z625 u5 5) u45 45),(R (R Z625 u5 5) u45 45)⟩,⟨(R u28 Z1349 28),Z6524,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2459,Z3824⟩,⟨⟨(R u65 Z847 65),Z5601,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1726 36),Z6806,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u115 Z2701 115),(R (R Z4796 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4959,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1017 u92 92),Z6008,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1996 7),Z7508,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z369 71),(R (R Z5165 u45 45) u109 109),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1207,Z6296,Z1207,Z1207⟩,⟨Z2239,Z7851,Z2239,Z2239⟩,Z3500⟩,⟨⟨Z689,(R (R Z5435 u45 45) u109 109),Z689,Z689⟩,⟨(R u28 Z1407 28),Z6622,(R u28 Z1407 28),(R u28 Z1407 28)⟩,(R u121 (R u115 Z2547 115) 121),Z3868⟩,⟨⟨Z894,(R (R Z5631 u45 45) u109 109),Z894,Z894⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z6849 u95 95),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,(R u126 Z2818 126),(R (R (R (R Z4818 u12 12) u45 45) u76 76) u109 109)⟩⟩,⟨⟨⟨Z267,(R (R Z5004 u45 45) u109 109),Z267,Z267⟩,⟨(R (R Z1074 u69 69) u117 117),Z6076,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u36 Z2042 36),Z7613,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R (R Z3119 u92 92) u128 128)⟩,⟨⟨Z436,Z5216,Z436,Z436⟩,⟨Z1228,Z6376,Z1228,Z1228⟩,Z2280,Z3585⟩,⟨⟨(R u71 Z736 71),Z5472,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1566,Z6684,Z1566,Z1566⟩,Z2612,(R (R Z4748 u12 12) u76 76)⟩,⟨⟨Z913,Z5735,Z913,Z913⟩,⟨(R u36 Z1829 36),Z6877,(R u36 Z1829 36),(R u36 Z1829 36)⟩,Z2885,(R (R Z4853 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5063,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1121,Z6148,Z1121,Z1121⟩,⟨(R u57 Z2086 57),(R Z7701 u95 95),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3319⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z5290 u45 45) u109 109),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R u121 Z1276 121),Z6452,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2418,Z3742⟩,⟨⟨Z798,(R (R Z5534 u45 45) u109 109),Z798,Z798⟩,⟨Z1659,Z6756,Z1659,Z1659⟩,Z2666,(R (R Z4768 u12 12) u76 76)⟩,⟨⟨(R u115 Z961 115),Z5777,(R u115 Z961 115),(R u115 Z961 115)⟩,⟨(R (R Z1919 u69 69) u109 109),Z7014,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,Z2923,(R (R (R (R Z4876 u12 12) u45 45) u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4922,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z989,Z5956,Z989,Z989⟩,⟨(R Z1974 u110 110),Z7288,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z341 7),Z5120,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),Z6244,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2207,Z7814,Z2207,Z2207⟩,Z3425⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R (R Z5390 u45 45) u109 109),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z6576 u95 95),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,Z2487,Z3829⟩,⟨⟨(R u65 Z854 65),Z5608,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1746,Z6811,Z1746,Z1746⟩,Z2710,(R (R Z4800 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4968,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1021 u92 92),Z6024,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u71 Z2012 71),Z7557,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 (R u115 Z3046 115) 121)⟩,⟨⟨(R u1 Z392 1),Z5175,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1213,(R Z6316 u95 95),Z1213,Z1213⟩,(R u36 Z2244 36),Z3519⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5442,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u28 Z1416 28),Z6636,(R u28 Z1416 28),(R u28 Z1416 28)⟩,(R (R Z2582 u54 54) u58 58),Z3882⟩,⟨⟨Z901,(R (R Z5709 u45 45) u109 109),Z901,Z901⟩,⟨(R u115 Z1808 115),Z6857,(R u115 Z1808 115),(R u115 Z1808 115)⟩,(R u53 Z2828 53),(R (R Z4828 u12 12) u76 76)⟩⟩,⟨⟨⟨Z287,Z5011,Z287,Z287⟩,⟨Z1079,Z6096,Z1079,Z1079⟩,⟨Z2059,Z7628,Z2059,Z2059⟩,(R u126 (R u121 Z3151 121) 126)⟩,⟨⟨Z473,Z5234,Z473,Z473⟩,⟨Z1232,Z6396,Z1232,Z1232⟩,(R (R Z2292 u76 76) u100 100),Z3610⟩,⟨⟨(R u71 Z749 71),(R (R Z5485 u45 45) u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1578,Z6700,Z1578,Z1578⟩,(R u115 Z2647 115),(R (R Z4752 u12 12) u76 76)⟩,⟨⟨Z919,(R (R Z5753 u45 45) u109 109),Z919,Z919⟩,⟨(R u36 Z1833 36),Z6883,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R (R Z2900 u54 54) u64 64),(R (R Z4859 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5075,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1127 u94 94),Z6176,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2123 121),Z7728,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3351⟩,⟨⟨(R Z519 u3 3),Z5314,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1282,Z6472,Z1282,Z1282⟩,Z2432,Z3756⟩,⟨⟨(R Z805 u76 76),(R (R Z5551 u45 45) u109 109),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1694 65),Z6763,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u36 Z2680 36),(R (R Z4775 u12 12) u76 76)⟩,⟨⟨(R u28 Z972 28),(R (R Z5795 u45 45) u109 109),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1924,Z7165,Z1924,Z1924⟩,(R Z2929 u128 128),(R (R (R (R Z4882 u12 12) u45 45) u76 76) u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31269 ok31269)
