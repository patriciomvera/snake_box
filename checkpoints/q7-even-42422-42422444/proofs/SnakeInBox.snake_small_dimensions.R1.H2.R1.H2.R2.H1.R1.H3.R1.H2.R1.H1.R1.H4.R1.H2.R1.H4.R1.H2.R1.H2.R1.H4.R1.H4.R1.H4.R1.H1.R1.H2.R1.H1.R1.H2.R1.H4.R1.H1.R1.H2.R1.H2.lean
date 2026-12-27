import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s33735 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473779) (lf 90117) (lf 90117)) (node (lf 15235063971) (lf 1080949680529866780) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 963872580610719802) (lf 15235375299) (lf 15235375299)) (node (lf 16577781959) (lf 7674566185375712411656) (lf 16577781959) (lf 16577781959))) (node (node (lf 1155211) (lf 98965375320116) (lf 1155211) (lf 1155211)) (node (lf 97318121824393) (lf 1053934678895788072) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535388872717) (lf 112158239785036) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114685615) (lf 8560081960708442816524) (lf 17114685615) (lf 17114685615))) (node (node (lf 14027071633) (lf 9060679764) (lf 14027071633) (lf 14027071633)) (node (lf 1433771) (lf 7896026217641687826484) (lf 1433771) (lf 1433771)) (node (lf 5973385237) (lf 1080990362460094566) (lf 5973385237) (lf 5973385237)) (node (lf 2007277) (lf 8560262118987189125158) (lf 2007277) (lf 2007277))) (node (node (lf 12550627475) (lf 9371756723147742019612) (lf 12550627475) (lf 12550627475)) (node (lf 3691307031) (lf 837769591886659638) (lf 3691307031) (lf 3691307031)) (node (lf 15101321423) (lf 1103490771363348516) (lf 15101321423) (lf 15101321423)) (lf 3375413))) (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (node (lf 95119098552453) (lf 8633886966795087544360) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217821735768159698950) (lf 1080966173204283450) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642341) (lf 7674611221371986198536) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112711552835717) (lf 864791188308672523) (lf 112711552835717) (lf 112711552835717)) (node (lf 90067113590792198824411146) (lf 810742498980167724) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465227) (lf 117655797940308) (lf 5436465227) (lf 5436465227)) (node (lf 16175177961) (lf 8560036930209727168534) (lf 16175177961) (lf 16175177961))) (node (node (lf 46732801187861) (lf 1144037459715145824) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030849709) (lf 7896071253637961613364) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610110881943) (lf 1103490769484300296) (lf 122610110881943) (lf 122610110881943)) (node (lf 3383707) (lf 1044931877553029168) (lf 3383707) (lf 3383707))) (node (node (lf 86321998758028) (lf 8633913981795782049820) (lf 86321998758028) (lf 86321998758028)) (node (lf 4362510377) (lf 918834385179476022) (lf 4362510377) (lf 4362510377)) (node (lf 1843297) (lf 1103500667370799146) (lf 1843297) (lf 1843297)) (lf 3350935))) (node (node (node (lf 2483134469) (lf 1053928083772227612) (lf 2483134469) (lf 2483134469)) (node (lf 127005338443943) (lf 837761895305265192) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436399625) (lf 1144019866924777536) (lf 5436399625) (lf 5436399625)) (node (lf 1925227) (lf 7969885227341442498568) (lf 1925227) (lf 1925227))) (node (node (lf 1187975) (lf 105562445086784) (lf 1187975) (lf 1187975)) (node (lf 26941055131685) (lf 7896071249239915102252) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 1144040757645852756) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 8560036935707285307424) (lf 2023669) (lf 2023669))) (node (node (lf 12282159251) (lf 7084306414808068325404) (lf 12282159251) (lf 12282159251)) (node (lf 8855234388183685070992) (lf 98962758074420) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 53332287348821) (lf 1103500665357533196) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227927) (lf 7674737355146901635140) (lf 3227927) (lf 3227927))) (node (node (lf 14966579355) (lf 918820092602056732) (lf 14966579355) (lf 14966579355)) (node (lf 102816283967642) (lf 8634040096878999814198) (lf 102816283967642) (lf 102816283967642)) (node (lf 6913040483) (lf 1103490773510832196) (lf 6913040483) (lf 6913040483)) (lf 3490133))) (node (node (node (lf 319495) (lf 92368305684520) (lf 319495) (lf 319495)) (node (lf 2751782921) (lf 918826689671823400) (lf 2751782921) (lf 2751782921)) (node (lf 1663051) (lf 1080969471202197568) (lf 1663051) (lf 1663051)) (node (lf 16175177901) (lf 7453151215494289850380) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731789) (lf 105561169854475) (lf 2214731789) (lf 2214731789)) (node (lf 792728653582860428) (lf 1144008871808499756) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080987069898670284) (lf 1053965465221365856) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 8121147447) (lf 8560081973902582349860) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563942537) (lf 774704904525938716) (lf 14563942537) (lf 14563942537)) (node (lf 6863008549520194945170) (lf 8855446060660679245876) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14899888330) (lf 1103500666028621846) (lf 14899888330) (lf 14899888330)) (lf 3227943)) (node (node (lf 15100813469) (lf 1008892085149630492) (lf 15100813469) (lf 15100813469)) (node (lf 1441187619047604256) (lf 9371981917422762115126) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1603338648727093284) (lf 1103509466014089296) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3424615)))) (node (node (node (node (lf 286731) (lf 3424633) (lf 286731) (lf 286731)) (node (lf 12013887651) (lf 8264916056523206393896) (lf 12013887651) (lf 12013887651)) (node (lf 6778626117) (lf 1080966172667183162) (lf 6778626117) (lf 6778626117)) (node (lf 9076843046387410583718) (lf 7231862342004387381256) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1155085) (lf 1008905281906409524) (lf 1155085) (lf 1155085)) (node (lf 128104984289445) (lf 8855473075661373751336) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912724082829) (lf 8855446073854818779212) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144046262452797614) (lf 7969876222341210996748) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 1543675923) (lf 1035945568885194763) (lf 1543675923) (lf 1543675923)) (node (lf 35737416605737) (lf 8633895980591412068404) (lf 35737416605737) (lf 35737416605737)) (node (lf 1761367) (lf 1144042956669255786) (lf 1761367) (lf 1761367)) (node (lf 210015244697662) (lf 882798990016888874) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 18143888236557) (lf 819740899725983772) (lf 18143888236557) (lf 18143888236557)) (node (lf 100617260679318) (lf 837769594302578742) (lf 100617260679318) (lf 100617260679318)) (node (lf 140202833862871) (lf 1103503965503078436) (lf 140202833862871) (lf 140202833862871)) (lf 3227961))) (node (node (node (lf 1335435) (lf 864776899690758172) (lf 1335435) (lf 1335435)) (node (lf 774711505958748292) (lf 6863008542915004121128) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 127008023109831) (lf 918839883811356736) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500738601) (lf 7674638242969750470664) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7527046280383705464964) (lf 1053942377423388726) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 129204361732267) (lf 8264961094718503436332) (lf 129204361732267) (lf 129204361732267)) (node (lf 6375989323) (lf 1053965465221333076) (lf 6375989323) (lf 6375989323)) (node (lf 16175145137) (lf 891795194289569814) (lf 16175145137) (lf 16175145137))) (node (node (lf 99516339626131) (lf 1053968763756265483) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751766697) (lf 8633941016587685855284) (lf 106114751766697) (lf 106114751766697)) (node (lf 118211661586583) (lf 1103503963624030216) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293449) (lf 7674737344151785357360) (lf 3293449) (lf 3293449))) (node (node (lf 2214846487) (lf 7527136358968959959068) (lf 2214846487) (lf 2214846487)) (node (lf 1405158271735988264) (lf 918834387595395126) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 6510223393) (lf 1103490772168654896) (lf 6510223393) (lf 6510223393)) (lf 3227975))) (node (node (node (lf 10000343173) (lf 85771236081692) (lf 10000343173) (lf 10000343173)) (node (lf 8486285992611741450374) (lf 7527136365566029725736) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973352517) (lf 8634040102376557953088) (lf 5973352517) (lf 5973352517)) (node (lf 1630361895557480490) (lf 8560262102494514708488) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1302667) (lf 1008911878707740736) (lf 1302667) (lf 1302667)) (node (lf 1351106279510458404) (lf 864785694508711980) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6510223437) (lf 131949449314388) (lf 6510223437) (lf 6510223437)) (node (lf 2023651) (lf 7305793446681575456800) (lf 2023651) (lf 2023651))) (node (node (lf 100615985488019) (lf 8264898035527627112476) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466419) (lf 98964100251700) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 1103478675661520916) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244315) (lf 7969930296323065118788) (lf 3244315) (lf 3244315))) (node (node (lf 10625756950164884652048) (lf 918820093944234012) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 69823350956087) (lf 1008906378800791606) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181492323) (lf 1103503967650562116) (lf 7181492323) (lf 7181492323)) (lf 3162463))) (node (node (node (lf 1368199) (lf 864785695515344940) (lf 1368199) (lf 1368199)) (node (lf 26940786647049) (lf 92365688307752) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893214411) (lf 1035933475465379904) (lf 13893214411) (lf 13893214411)) (node (lf 17114734827) (lf 8559955859918876213260) (lf 17114734827) (lf 17114734827))) (node (node (lf 5435957257) (lf 1035940071326973963) (lf 5435957257) (lf 5435957257)) (node (lf 1062946280693858444) (lf 1008900882584829996) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1080987069898653840) (lf 1035951067651424352) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 7986798679) (lf 8560172045895129923620) (lf 7986798679) (lf 7986798679))) (node (node (lf 118757323341960) (lf 9371720694350722990108) (lf 118757323341960) (lf 118757323341960)) (node (lf 3557072917) (lf 1080962874132430900) (lf 3557072917) (lf 3557072917)) (node (lf 122059885199514) (lf 1103478676466827296) (lf 122059885199514) (lf 122059885199514)) (lf 3195179)) (node (node (lf 12953329809) (lf 1008892086491807772) (lf 12953329809) (lf 12953329809)) (node (lf 12953452704) (lf 1080963974181027894) (lf 12953452704) (lf 12953452704)) (node (lf 13208400238713586335782) (lf 5460866824533992112136) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3441003)))) (node (node (node (node (lf 548899) (lf 3219847) (lf 548899) (lf 548899)) (node (lf 55528357437477) (lf 6862999535715749363752) (lf 55528357437477) (lf 55528357437477)) (node (lf 112163408068740) (lf 9371909862027747311674) (lf 112163408068740) (lf 112163408068740)) (node (lf 7047274597) (lf 6494001586253917896712) (lf 7047274597) (lf 7047274597))) (node (node (lf 81000834017446539126980612) (lf 1053941277911760948) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1044931881915957412) (lf 1144006672785539112) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 130306155323533) (lf 1035940072535146572) (lf 130306155323533) (lf 130306155323533)) (node (lf 1144042963649282222) (lf 693635710636474388) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 14161191059) (lf 123154631262304) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446953) (lf 7084387492795500675124) (lf 62126769446953) (lf 62126769446953)) (node (lf 48934106488855) (lf 1103464381204840456) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114775774) (lf 7674737340853250474026) (lf 17114775774) (lf 17114775774))) (node (node (lf 1946329101) (lf 8633895967397272535068) (lf 1946329101) (lf 1946329101)) (node (lf 135252212498582) (lf 7896071254737473241142) (lf 135252212498582) (lf 135252212498582)) (node (lf 14967038159) (lf 1103489671985922086) (lf 14967038159) (lf 14967038159)) (lf 3391803))) (node (node (node (lf 1597603) (lf 963856091224653852) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 7896026211044618059816) (lf 1368103) (lf 1368103)) (node (lf 1035945575865442438) (lf 9371864829330008408128) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7584161833) (lf 909801896486092808) (lf 7584161833) (lf 7584161833))) (node (node (lf 647185) (lf 100064887242806) (lf 647185) (lf 647185)) (node (lf 129205167055019) (lf 9371765739143089799212) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966989007) (lf 126450683117652) (lf 14966989007) (lf 14966989007)) (node (lf 132507057660081) (lf 7305793441184017317910) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 99516339626117) (lf 1144040757645852683) (lf 99516339626117) (lf 99516339626117)) (node (lf 132504104607917) (lf 918833285667848244) (lf 132504104607917) (lf 132504104607917)) (node (lf 135804116066455) (lf 1103469879031496716) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162383) (lf 909834881834975294) (lf 3162383) (lf 3162383))) (node (node (lf 4228112411) (lf 864776897073512476) (lf 4228112411) (lf 4228112411)) (node (lf 1414164371814629418) (lf 100062269702198) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025113761) (lf 1103503966308384816) (lf 123710025113761) (lf 123710025113761)) (lf 3490121))) (node (node (node (lf 11074117765) (lf 864783496492089384) (lf 11074117765) (lf 11074117765)) (node (lf 1384489) (lf 864783494143279144) (lf 1384489) (lf 1384489)) (node (lf 5973254153) (lf 1008911876358930496) (lf 5973254153) (lf 5973254153)) (node (lf 130307900137643) (lf 5903624713299868942348) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1433735) (lf 105562445217856) (lf 1433735) (lf 1433735)) (node (lf 97318390292621) (lf 8265060173910305767468) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901350691461298487312) (lf 117655798054998) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1859763) (lf 8560262115688654241824) (lf 1859763) (lf 1859763))) (node (node (lf 10134659209) (lf 756690507358601244) (lf 10134659209) (lf 10134659209)) (node (lf 12550840499) (lf 8486466143189543338036) (lf 12550840499) (lf 12550840499)) (node (lf 8120901717) (lf 1103500665894404116) (lf 8120901717) (lf 8120901717)) (node (lf 3211553) (lf 7969930297422576746566) (lf 3211553) (lf 3211553))) (node (node (lf 10805829789) (lf 85768618541084) (lf 10805829789) (lf 10805829789)) (node (lf 96114251527134608856891438) (lf 1008906380142968886) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 15772442819) (lf 1103500669249847366) (lf 15772442819) (lf 15772442819)) (lf 3375461))) (node (node (node (lf 11342520453) (lf 819754091852234759) (lf 11342520453) (lf 11342520453)) (node (lf 57727112224777) (lf 8265105207707556298792) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772262603) (lf 9371999937318829768768) (lf 15772262603) (lf 15772262603)) (node (lf 16175128783) (lf 7969732107153134878732) (lf 16175128783) (lf 16175128783))) (node (node (lf 9731940489) (lf 123154631229524) (lf 9731940489) (lf 9731940489)) (node (lf 4228259887) (lf 1035922480349102124) (lf 4228259887) (lf 4228259887)) (node (lf 14430134467) (lf 1144037459111116896) (lf 14430134467) (lf 14430134467)) (node (lf 17114783959) (lf 8560081975002093977638) (lf 17114783959) (lf 17114783959))) (node (node (lf 10404224882845061103626) (lf 7527082315773431414812) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 134152566751380) (lf 8855473082258443518004) (lf 134152566751380) (lf 134152566751380)) (node (lf 696397) (lf 1103496268653133856) (lf 696397) (lf 696397)) (lf 3440941)) (node (node (lf 8265006124671624773776) (lf 85769960849436) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13356277955) (lf 864793388674187322) (lf 13356277955) (lf 13356277955)) (node (lf 16577798375) (lf 7305586267904576503816) (lf 16577798375) (lf 16577798375)) (lf 3375473)))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 7896017203845363302440) (lf 95119098552483) (lf 95119098552483)) (node (lf 13691822212) (lf 1144016568390025274) (lf 13691822212) (lf 13691822212)) (node (lf 62129454243881) (lf 7674593206973476683784) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 112710479126669) (lf 98964099989515) (lf 112710479126669) (lf 112710479126669)) (node (lf 1400875) (lf 7896017206044386557996) (lf 1400875) (lf 1400875)) (node (lf 1062963875027697804) (lf 1008923970718318676) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 202317723664432) (lf 6125057705276382412822) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 12013756563) (lf 1053965467167572064) (lf 12013756563) (lf 12013756563)) (node (lf 91882494649641645491191824) (lf 8486340042399976734772) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 103367511405016791359471638) (lf 1103475376321282056) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260675) (lf 891809487940730928) (lf 3260675) (lf 3260675))) (node (node (lf 88521223348365) (lf 7084387479601361141788) (lf 88521223348365) (lf 88521223348365)) (node (lf 8120623157) (lf 8633941017687197483062) (lf 8120623157) (lf 8120623157)) (node (lf 17114587295) (lf 1103509463195516966) (lf 17114587295) (lf 17114587295)) (lf 3162431))) (node (node (node (lf 1409359877) (lf 1008892087766876188) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952419553286) (lf 8855256902879259574312) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047012421) (lf 1035933474257272896) (lf 7047012421) (lf 7047012421)) (node (lf 131957033582760) (lf 7674728314962298044424) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 647199) (lf 102263642062906) (lf 647199) (lf 647199)) (node (lf 8633913991695816810634) (lf 837764096744439852) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1695947) (lf 139646433263700) (lf 1695947) (lf 1695947)) (node (lf 974899) (lf 8560262110191096102934) (lf 974899) (lf 974899))) (node (node (lf 10256777031044682629126) (lf 6346436651858344083484) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 132503030800529) (lf 8633995059783214399540) (lf 132503030800529) (lf 132503030800529)) (node (lf 9076770979996205891734) (lf 1103489670241091596) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293455) (lf 936857579513495614) (lf 3293455) (lf 3293455))) (node (node (lf 10805829787) (lf 864776898415689756) (lf 10805829787) (lf 10805829787)) (node (lf 102816351084699) (lf 100063611879478) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709957996704) (lf 134703730999358) (lf 123709957996704) (lf 123709957996704)) (lf 3342667))) (node (node (node (lf 13221798021) (lf 92368305553448) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241189) (lf 864783495485456424) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047094281) (lf 1008911877701107776) (lf 7047094281) (lf 7047094281)) (node (lf 16175177963) (lf 6493920523659648335884) (lf 16175177963) (lf 16175177963))) (node (node (lf 1695919) (lf 1053947875249963072) (lf 1695919) (lf 1695919)) (node (lf 97318390243469) (lf 1008900880974118956) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353741) (lf 1053959968602800214) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023543) (lf 7969759141945038684196) (lf 2023543) (lf 2023543))) (node (node (lf 14563860617) (lf 7084324429206577840156) (lf 14563860617) (lf 14563860617)) (node (lf 12282388643) (lf 9371909858729212428340) (lf 12282388643) (lf 12282388643)) (node (lf 14967005387) (lf 134700241240086) (lf 14967005387) (lf 14967005387)) (node (lf 3195173) (lf 8560262142076933308496) (lf 3195173) (lf 3195173))) (node (node (lf 15100813471) (lf 85769960718364) (lf 15100813471) (lf 15100813471)) (node (lf 4362592305) (lf 100063612010550) (lf 4362592305) (lf 4362592305)) (node (lf 1603338648727339076) (lf 1103500669518282826) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3506533))) (node (node (node (lf 106507) (lf 864790088797028363) (lf 106507) (lf 106507)) (node (lf 7046766601) (lf 8634085125178692206632) (lf 7046766601) (lf 7046766601)) (node (lf 1679437) (lf 112156897607756) (lf 1679437) (lf 1679437)) (node (lf 17114685671) (lf 7969759128750899150860) (lf 17114685671) (lf 17114685671))) (node (node (lf 10805715081) (lf 126453166162004) (lf 10805715081) (lf 10805715081)) (node (lf 11879702699) (lf 6863008549512073887796) (lf 11879702699) (lf 11879702699)) (node (lf 48933972369477) (lf 128650914381924) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577650871) (lf 1044926379994890278) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361555) (lf 8486313007608072929308) (lf 10537361555) (lf 10537361555)) (node (lf 4228309043) (lf 1053941276905127988) (lf 4228309043) (lf 4228309043)) (node (lf 69825498701911) (lf 1103473179177041956) (lf 69825498701911) (lf 69825498701911)) (lf 3211569)) (node (node (lf 2886000675) (lf 9371981903129110954012) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 8633941019886220738618) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 693629113566707720) (lf 128108608413863) (lf 128108608413863)) (lf 3482023))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 1144000075715772444) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 1008908577555513402) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16577781927) (lf 6125057697579801018376) (lf 16577781927) (lf 16577781927))) (node (node (lf 1269899) (lf 963869285364187188) (lf 1269899) (lf 1269899)) (node (lf 128104984289447) (lf 1080956277062664232) (lf 128104984289447) (lf 128104984289447)) (node (lf 5167947789) (lf 1144026463994544204) (lf 5167947789) (lf 5167947789)) (node (lf 17114652879) (lf 882782497342472204) (lf 17114652879) (lf 17114652879))) (node (node (lf 14027202705) (lf 8053751819) (lf 14027202705) (lf 14027202705)) (node (lf 1433767) (lf 8264961099116549947444) (lf 1433767) (lf 1433767)) (node (lf 48933972254741) (lf 1144040757646000230) (lf 48933972254741) (lf 48933972254741)) (node (lf 1999084) (lf 792726997066711082) (lf 1999084) (lf 1999084))) (node (node (lf 6862900449933387776138) (lf 6863008536317934354460) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638307581975) (lf 7896044233139708969014) (lf 34638307581975) (lf 34638307581975)) (node (lf 17114603743) (lf 1103492970386636836) (lf 17114603743) (lf 17114603743)) (lf 3391797))) (node (node (node (lf 1335431) (lf 126452897726475) (lf 1335431) (lf 1335431)) (node (lf 99517145063557) (lf 8855247895680004816936) (lf 99517145063557) (lf 99517145063557)) (node (lf 118211393151171) (lf 1144016568390189114) (lf 118211393151171) (lf 118211393151171)) (node (lf 7584161893) (lf 792708305369038856) (lf 7584161893) (lf 7584161893))) (node (node (lf 112711552966797) (lf 100064618512438) (lf 112711552966797) (lf 112711552966797)) (node (lf 90068884478223274941366282) (lf 6863008545114027376684) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465223) (lf 1144031961552699476) (lf 5436465223) (lf 5436465223)) (node (lf 16175177937) (lf 792716001950433302) (lf 16175177937) (lf 16175177937))) (node (node (lf 46732801122309) (lf 126450683117579) (lf 46732801122309) (lf 46732801122309)) (node (lf 106114751783081) (lf 8265006135112823734324) (lf 106114751783081) (lf 106114751783081)) (node (lf 135804250415303) (lf 1103492968507588616) (lf 135804250415303) (lf 135804250415303)) (node (lf 3178761) (lf 7305793455477668479024) (lf 3178761) (lf 3178761))) (node (node (lf 87971467526284) (lf 8855274910680699322396) (lf 87971467526284) (lf 87971467526284)) (node (lf 8120705077) (lf 8265060179407863906358) (lf 8120705077) (lf 8120705077)) (node (lf 53332690018385) (lf 1103509463463952426) (lf 53332690018385) (lf 53332690018385)) (lf 3522881))) (node (node (node (lf 2483200005) (lf 1053928084040663068) (lf 2483200005) (lf 2483200005)) (node (lf 127005875314855) (lf 8264979106917989695528) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047159879) (lf 8265105220901695832128) (lf 7047159879) (lf 7047159879)) (node (lf 199018786078794) (lf 8560181037701221892104) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 1302673) (lf 963875882433953856) (lf 1302673) (lf 1302673)) (node (lf 26941055131661) (lf 8265006130714777223212) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510223439) (lf 1080992560946430036) (lf 6510223439) (lf 6510223439)) (node (lf 2007267) (lf 7969786161343779700768) (lf 2007267) (lf 2007267))) (node (node (lf 12282224791) (lf 7527028272577902870556) (lf 12282224791) (lf 12282224791)) (node (lf 8855301943827497320592) (lf 1035926877187506228) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5973401685) (lf 1103503963892465676) (lf 5973401685) (lf 5973401685)) (node (lf 3277079) (lf 7969885260326791331908) (lf 3277079) (lf 3277079))) (node (node (lf 14966579351) (lf 8486421093999130017820) (lf 14966579351) (lf 14966579351)) (node (lf 102816283967642) (lf 8855401025763917086774) (lf 102816283967642) (lf 102816283967642)) (node (lf 7181475939) (lf 1103492972534120516) (lf 7181475939) (lf 7181475939)) (lf 3359063))) (node (node (node (lf 581639) (lf 92367030124555) (lf 581639) (lf 581639)) (node (lf 7046766631) (lf 918826691014000680) (lf 7046766631) (lf 7046766631)) (node (lf 12175202411205714526218) (lf 105561170149440) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15906480301) (lf 7674512144379207122956) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288473613) (lf 105562445381696) (lf 3288473613) (lf 3288473613)) (node (lf 1062946280693907620) (lf 963864884968865836) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1008921229322190992) (lf 1080987063388242016) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523800679) (lf 1044925280483262500) (lf 8523800679) (lf 8523800679))) (node (node (lf 87970997764232) (lf 8486276978811053899804) (lf 87970997764232) (lf 87970997764232)) (node (lf 1482805) (lf 1008905280631341108) (lf 1482805) (lf 1482805)) (node (lf 14899888282) (lf 1103509462121775126) (lf 14899888282) (lf 14899888282)) (lf 3260711)) (node (node (lf 106113677893777) (lf 8486511165991677591580) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953452704) (lf 8855491097756464660534) (lf 12953452704) (lf 12953452704)) (node (lf 1892455) (lf 1103503968992739416) (lf 1892455) (lf 1892455)) (lf 3457383)))) (node (node (node (node (lf 548875) (lf 3449251) (lf 548875) (lf 548875)) (node (lf 15235113123) (lf 774711501595705384) (lf 15235113123) (lf 15235113123)) (node (lf 6778691653) (lf 102262635135034) (lf 6778691653) (lf 6778691653)) (node (lf 1908841) (lf 7305649318299359805448) (lf 1908841) (lf 1908841))) (node (node (lf 42334217805837) (lf 98965107015732) (lf 42334217805837) (lf 42334217805837)) (node (lf 128104447385737) (lf 1035920281325846568) (lf 128104447385737) (lf 128104447385737)) (node (lf 112713566560397) (lf 1008918474770874444) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080992568866095278) (lf 8560172032700990390284) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 1812127763) (lf 117656804851798) (lf 1812127763) (lf 1812127763)) (node (lf 62125695672361) (lf 8855256909476329340980) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232775721043) (lf 1144046255204139120) (lf 52232775721043) (lf 52232775721043)) (node (lf 1720444884563509310) (lf 936842186350641194) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 15944730714125) (lf 7896026204447548293148) (lf 15944730714125) (lf 15944730714125)) (node (lf 135252212596902) (lf 9371783759039157452854) (lf 135252212596902) (lf 135252212596902)) (node (lf 123710025162911) (lf 1103509463061299236) (lf 123710025162911) (lf 123710025162911)) (lf 3277113))) (node (node (node (lf 1597579) (lf 918820095219302428) (lf 1597579) (lf 1597579)) (node (lf 810740302977712260) (lf 7084369471799921393704) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 963883583311200390) (lf 8486421113790339317824) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7047258153) (lf 8560081958509419560968) (lf 7047258153) (lf 7047258153))) (node (node (lf 7527046286980976582794) (lf 1053942377691824182) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 102815948431523) (lf 819749696892747820) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989319) (lf 1080987063388209236) (lf 6375989319) (lf 6375989319)) (node (lf 16174948529) (lf 936831191234363414) (lf 16174948529) (lf 16174948529))) (node (node (lf 10537312389) (lf 1080990361923141643) (lf 10537312389) (lf 10537312389)) (node (lf 97318390276241) (lf 8855301945472603127860) (lf 97318390276241) (lf 97318390276241)) (node (lf 135804653068487) (lf 1103509461182251016) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178765) (lf 8560181059691454447664) (lf 3178765) (lf 3178765))) (node (node (lf 4228128799) (lf 864776895999770652) (lf 4228128799) (lf 4228128799)) (node (lf 1405189058732671016) (lf 9371864823832450269238) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 53332287299617) (lf 1103492971191943216) (lf 53332287299617) (lf 53332287299617)) (lf 3260743))) (node (node (node (lf 11074084997) (lf 774711504212951080) (lf 11074084997) (lf 11074084997)) (node (lf 8486322021408760414342) (lf 864783493069537320) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047094341) (lf 8855401031261475225664) (lf 7047094341) (lf 7047094341)) (node (lf 15906726091) (lf 8560289124092278980616) (lf 15906726091) (lf 15906726091))) (node (node (lf 1433739) (lf 1008911876090232843) (lf 1433739) (lf 1433739)) (node (lf 1351104630041640972) (lf 9371810775139363586092) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7583965261) (lf 1144046255204073556) (lf 7583965261) (lf 7583965261)) (node (lf 2023635) (lf 7674728328156437577760) (lf 2023635) (lf 2023635))) (node (node (lf 118209782210711) (lf 756690506016423964) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959857203) (lf 1144013269855010868) (lf 3959857203) (lf 3959857203)) (node (lf 8120901719) (lf 1103489670777962516) (lf 8120901719) (lf 8120901719)) (node (lf 3277083) (lf 8560226106682844512324) (lf 3277083) (lf 3277083))) (node (node (lf 10625756967207516225564) (lf 9371864809538799108124) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 69823216705591) (lf 8486511180285328752694) (lf 69823216705591) (lf 69823216705591)) (node (lf 15772475619) (lf 1103509465208782916) (lf 15772475619) (lf 15772475619)) (lf 3277151))) (node (node (node (lf 1630343) (lf 864785695783780396) (lf 1630343) (lf 1630343)) (node (lf 57727649128485) (lf 1053934678895657000) (lf 57727649128485) (lf 57727649128485)) (node (lf 129206509478091) (lf 9371981922920320254016) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175161551) (lf 693631312589963276) (lf 16175161551) (lf 16175161551))) (node (node (lf 3288604689) (lf 112159515148364) (lf 3288604689) (lf 3288604689)) (node (lf 1433647) (lf 9371954890327439704108) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1053965466160939104) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 7674737337554715590692) (lf 7986798647) (lf 7986798647))) (node (node (lf 118757994446984) (lf 6715425576528734748700) (lf 118757994446984) (lf 118757994446984)) (node (lf 1387137825643986964) (lf 98964100382772) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 794709) (lf 134700912328736) (lf 794709) (lf 794709)) (lf 3309867)) (node (node (lf 15100813457) (lf 9371954881531346681884) (lf 15100813457) (lf 15100813457)) (node (lf 12953452704) (lf 9372026953419035902006) (lf 12953452704) (lf 12953452704)) (node (lf 13208400238713586106406) (lf 630578718783406088) (lf 13208400238713586106406) (lf 13208400238713586106406)) (lf 3457387)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894308389) (lf 7084360464600666636328) (lf 55528894308389) (lf 55528894308389)) (node (lf 112163408068740) (lf 1008908577824047162) (lf 112163408068740) (lf 112163408068740)) (node (lf 57731273498665) (lf 747672309095251976) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 81000834017453136398098442) (lf 1053941278180196404) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1044928033423917192) (lf 6715425585324827770924) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130305886822541) (lf 1053954471044661324) (lf 130305886822541) (lf 130305886822541)) (node (lf 1974385) (lf 720657308400746516) (lf 1974385) (lf 1974385))) (node (node (lf 10403111059) (lf 1035951068658057312) (lf 10403111059) (lf 10403111059)) (node (lf 91880723694654925561987088) (lf 837768492375031860) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232641372183) (lf 1103469878763061256) (lf 52232641372183) (lf 52232641372183)) (node (lf 3187075) (lf 7969885246033140170794) (lf 3187075) (lf 3187075))) (node (node (lf 88521223397525) (lf 8855256896282189807644) (lf 88521223397525) (lf 88521223397525)) (node (lf 1107986125593821334) (lf 8265006136212335362102) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 17114587351) (lf 1103490771497566246) (lf 17114587351) (lf 17114587351)) (lf 3440955))) (node (node (node (lf 7158066364012550996100) (lf 1008892084880637959) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 8264961092519480180776) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486466157489704943750) (lf 963875879145603136) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121032745) (lf 936823494652968968) (lf 8121032745) (lf 8121032745))) (node (node (lf 253963) (lf 864793392096739386) (lf 253963) (lf 253963)) (node (lf 129205167022243) (lf 7084387488397454164012) (lf 129205167022243) (lf 129205167022243)) (node (lf 1712335) (lf 128649974808660) (lf 1712335) (lf 1712335)) (node (lf 132506789224625) (lf 7674728322658879438870) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 810733704834072708) (lf 128652189565034) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 132503030833297) (lf 8265060178308352278580) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798002144061571270) (lf 1103472078054785036) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211535) (lf 936856480001851454) (lf 3211535) (lf 3211535))) (node (node (lf 4228112407) (lf 8486367050803601473564) (lf 4228112407) (lf 4228112407)) (node (lf 1414164371814629402) (lf 1035927976699134006) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123709622460577) (lf 1103509463866605616) (lf 123709622460577) (lf 123709622460577)) (lf 3162443))) (node (node (node (lf 13221601413) (lf 864783491727163403) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663461) (lf 8486367057400671240232) (lf 26940786663461) (lf 26940786663461)) (node (lf 7046995977) (lf 8486511185782886891584) (lf 7046995977) (lf 7046995977)) (node (lf 15772442827) (lf 6051198665889813790732) (lf 15772442827) (lf 15772442827))) (node (node (lf 1695879) (lf 1035933476472012864) (lf 1695879) (lf 1695879)) (node (lf 95119232770189) (lf 918828888695078956) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085573325) (lf 8634112172065223917654) (lf 123709085573325) (lf 123709085573325)) (node (lf 1728691) (lf 747687702258040868) (lf 1728691) (lf 1728691))) (node (node (lf 14563860629) (lf 6641602571436743295004) (lf 14563860629) (lf 14563860629)) (node (lf 12148170915) (lf 8634040095779488186420) (lf 12148170915) (lf 12148170915)) (node (lf 8120967257) (lf 1103509461987557396) (lf 8120967257) (lf 8120967257)) (node (lf 3244321) (lf 8560226107782356140102) (lf 3244321) (lf 3244321))) (node (node (lf 106113677910173) (lf 1035913683047972892) (lf 106113677910173) (lf 106113677910173)) (node (lf 96114251527134608856891422) (lf 1035927976699265078) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 15772442787) (lf 1103503967784779846) (lf 15772442787) (lf 15772442787)) (lf 3391845))) (node (node (node (lf 11342585993) (lf 819754097288069172) (lf 11342585993) (lf 11342585993)) (node (lf 3288670217) (lf 963862687287787560) (lf 3288670217) (lf 3288670217)) (node (lf 13893198019) (lf 1080969471739166784) (lf 13893198019) (lf 13893198019)) (node (lf 16175128751) (lf 8560027917512914272268) (lf 16175128751) (lf 16175128751))) (node (node (lf 10805715085) (lf 9060515924) (lf 10805715085) (lf 10805715085)) (node (lf 3154468903) (lf 1053936878858616876) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 1080990361923141732) (lf 14430134419) (lf 14430134419)) (node (lf 17114783927) (lf 882796790993633318) (lf 17114783927) (lf 17114783927))) (node (node (lf 102815008792731) (lf 810733700471226396) (lf 102815008792731) (lf 102815008792731)) (node (lf 1098977826827436180) (lf 1035926878395613236) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 696349) (lf 1103500666699710496) (lf 696349) (lf 696349)) (lf 3457325)) (node (node (lf 1335331) (lf 1144000075715608604) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 7896071256936496496698) (lf 13624713411) (lf 13624713411)) (node (lf 15638257863) (lf 7674521149379438624776) (lf 15638257863) (lf 15638257863)) (lf 3408241)))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 8264952085320225423400) (lf 99517145063587) (lf 99517145063587)) (node (lf 1630279) (lf 1035930176930496570) (lf 1630279) (lf 1630279)) (node (lf 8121032807) (lf 8560036922513145774088) (lf 8121032807) (lf 8121032807))) (node (node (lf 112711552868493) (lf 98965375615028) (lf 112711552868493) (lf 112711552868493)) (node (lf 32438747504683) (lf 8264952087519248678956) (lf 32438747504683) (lf 32438747504683)) (node (lf 1062962225558880396) (lf 117654455763028) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 202317723467824) (lf 738672806421889046) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 14161240211) (lf 1080987064931844192) (lf 14161240211) (lf 14161240211)) (node (lf 91882494649641645491159056) (lf 837768494790950964) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 119311441748167) (lf 1103478674856214536) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293443) (lf 909823886718648368) (lf 3293443) (lf 3293443))) (node (node (lf 720662262378037388) (lf 837755298235498524) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4362526761) (lf 8855301946572114755638) (lf 4362526761) (lf 4362526761)) (node (lf 140202699579599) (lf 1103489672254357546) (lf 140202699579599) (lf 140202699579599)) (lf 3244351))) (node (node (node (lf 2483101701) (lf 85770967482396) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 819747499211669544) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4765294601) (lf 1053947873035190336) (lf 4765294601) (lf 4765294601)) (node (lf 15638249640) (lf 7969876220142187741192) (lf 15638249640) (lf 15638249640))) (node (node (lf 647215) (lf 102263910498362) (lf 647215) (lf 647215)) (node (lf 8633913990596238000266) (lf 9371783753541599313964) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14966972615) (lf 1053968763756265556) (lf 14966972615) (lf 14966972615)) (node (lf 811091) (lf 720660606935629850) (lf 811091) (lf 811091))) (node (node (lf 10256777044238822162438) (lf 6641584557038233780252) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 132504104607889) (lf 918833288083767348) (lf 132504104607889) (lf 132504104607889)) (node (lf 9076798002144061472918) (lf 1103490769752735756) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326223) (lf 1044946171204288574) (lf 3326223) (lf 3326223))) (node (node (lf 10805829783) (lf 9371810766343270563868) (lf 10805829783) (lf 10805829783)) (node (lf 12550815914) (lf 1144014369366638646) (lf 12550815914) (lf 12550815914)) (node (lf 1013431976446263456) (lf 134704133701694) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3211601))) (node (node (node (lf 7231862348606289805445) (lf 1008898684568207400) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288670247) (lf 9371810772940340330536) (lf 3288670247) (lf 3288670247)) (node (lf 7047159817) (lf 9371954901322555981888) (lf 7047159817) (lf 7047159817)) (node (lf 15906726093) (lf 666609714825691148) (lf 15906726093) (lf 15906726093))) (node (node (lf 7600842271574581133446) (lf 1080969472745799744) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 130304007577765) (lf 94564711563308) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085556881) (lf 1080981566367072342) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523817079) (lf 8560054952304818077732) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805747849) (lf 7527046286976412385308) (lf 10805747849) (lf 10805747849)) (node (lf 12282388627) (lf 1008905279289163828) (lf 12282388627) (lf 12282388627)) (node (lf 14967005339) (lf 1103489670912180246) (lf 14967005339) (lf 14967005339)) (lf 3309861)) (node (node (lf 123708011454623) (lf 1144000075715477532) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362592289) (lf 1144014369366769718) (lf 4362592289) (lf 4362592289)) (node (lf 1603338648727339044) (lf 1103509465611436106) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3539301))) (node (node (node (lf 221195) (lf 864790093830291508) (lf 221195) (lf 221195)) (node (lf 97318121824421) (lf 1008898683561574440) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535388921925) (lf 1035940071327039564) (lf 44535388921925) (lf 44535388921925)) (node (lf 15772475599) (lf 8560054939110678544396) (lf 15772475599) (lf 15772475599))) (node (node (lf 11879456905) (lf 128651921014868) (lf 11879456905) (lf 11879456905)) (node (lf 11879702695) (lf 7084369478396991160372) (lf 11879702695) (lf 11879702695)) (node (lf 5704933445) (lf 131949449314404) (lf 5704933445) (lf 5704933445)) (node (lf 1144050110474928310) (lf 7305793449980110340134) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 12550643867) (lf 8633886960198017777692) (lf 12550643867) (lf 12550643867)) (node (lf 3691405335) (lf 9371999930721760002100) (lf 3691405335) (lf 3691405335)) (node (lf 69825364418591) (lf 1103478676735262756) (lf 69825364418591) (lf 69825364418591)) (lf 3244337)) (node (node (lf 11208532131) (lf 8855491083462813499420) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 864793391090106426) (lf 14161600707) (lf 14161600707)) (node (lf 15504007367) (lf 7305604282303086018568) (lf 15504007367) (lf 15504007367)) (lf 3359091))))) (node (node (node (node (node (lf 286725) (lf 3375481) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 7084324435803647606824) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 102261292957754) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 6272631650169745866760) (lf 15503777959) (lf 15503777959))) (node (node (lf 1400971) (lf 963869285632622644) (lf 1400971) (lf 1400971)) (node (lf 128104447402121) (lf 92367030616104) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912724082885) (lf 963882478497087564) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114652847) (lf 936825693676224524) (lf 17114652847) (lf 17114652847))) (node (node (lf 7674638256168252833928) (lf 9329115220) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1450033) (lf 819754094939258932) (lf 1450033) (lf 1450033)) (node (lf 5704818709) (lf 1080992561483350122) (lf 5704818709) (lf 5704818709)) (node (lf 2089087) (lf 7969786166841337839658) (lf 2089087) (lf 2089087))) (node (node (lf 1286173) (lf 7084369465202851627036) (lf 1286173) (lf 1286173)) (node (lf 100617327796375) (lf 837769592960401462) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101321375) (lf 1103496268921569316) (lf 15101321375) (lf 15101321375)) (lf 3473717))) (node (node (node (lf 1597575) (lf 819740903148535836) (lf 1597575) (lf 1597575)) (node (lf 99517413499013) (lf 810740299956912168) (lf 99517413499013) (lf 99517413499013)) (node (lf 127007486173379) (lf 918839882737614912) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454227497) (lf 7231916385199915925512) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 6346382602072256233604) (lf 1008906381149601846) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 96218878664867) (lf 7084369473998944649260) (lf 96218878664867) (lf 96218878664867)) (node (lf 6376005711) (lf 123152013983828) (lf 6376005711) (lf 6376005711)) (node (lf 16175177905) (lf 8560081966206000955414) (lf 16175177905) (lf 16175177905))) (node (node (lf 10537312403) (lf 131950724382820) (lf 10537312403) (lf 10537312403)) (node (lf 132503030849705) (lf 864790091213045812) (lf 132503030849705) (lf 132503030849705)) (node (lf 119311441649815) (lf 1103496267042521096) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227913) (lf 7674728336952530599984) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 837755300651417628) (lf 1302559) (lf 1302559)) (node (lf 8120606761) (lf 918834386253217846) (lf 8120606761) (lf 8120606761)) (node (lf 53332690018337) (lf 134701986070576) (lf 53332690018337) (lf 53332690018337)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 85770967646236) (lf 4630814725) (lf 4630814725)) (node (lf 127005875298467) (lf 837761896379007016) (lf 127005875298467) (lf 127005875298467)) (node (lf 5973270537) (lf 963875880085143616) (lf 5973270537) (lf 5973270537)) (node (lf 199018786078762) (lf 7969930263337716285448) (lf 199018786078762) (lf 199018786078762))) (node (node (lf 1433745) (lf 963875882702389312) (lf 1433745) (lf 1433745)) (node (lf 24741897609229) (lf 864785693166534700) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583965263) (lf 128650914381908) (lf 7583965263) (lf 7583965263)) (node (lf 2007251) (lf 972865486348337184) (lf 2007251) (lf 2007251))) (node (node (lf 14429708439) (lf 756690504942682140) (lf 14429708439) (lf 14429708439)) (node (lf 8855301943827497287824) (lf 1053941275965423668) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 66526426882133) (lf 1103509461450686476) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293463) (lf 8560181070686570725444) (lf 3293463) (lf 3293463))) (node (node (lf 1318945) (lf 8633995046589074866204) (lf 1318945) (lf 1318945)) (node (lf 35738356244535) (lf 963870383869182006) (lf 35738356244535) (lf 35738356244535)) (node (lf 6778806339) (lf 1103496271069052996) (lf 6778806339) (lf 6778806339)) (lf 3424599))) (node (node (node (lf 1122439) (lf 92368305848360) (lf 1122439) (lf 1122439)) (node (lf 57727112241161) (lf 963862685006069800) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291179273090748661770) (lf 1144019866924908608) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080994218401956012) (lf 7969660049559096819724) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 2214731785) (lf 1144019867529101376) (lf 2214731785) (lf 2214731785)) (node (lf 1062946280693907596) (lf 963864886311043116) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1080978823360118928) (lf 123153356193888) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8523800663) (lf 7305793448880598712356) (lf 8523800663) (lf 8523800663))) (node (node (lf 972865490509791368) (lf 8855211860285916020764) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 3557187621) (lf 9371954894725486215220) (lf 3557187621) (lf 3557187621)) (node (lf 14899822746) (lf 1103509462390210586) (lf 14899822746) (lf 14899822746)) (lf 3309863)) (node (node (lf 123705863938193) (lf 8634085118581622439964) (lf 123705863938193) (lf 123705863938193)) (node (lf 1581232) (lf 1053942376416755766) (lf 1581232) (lf 1581232)) (node (lf 57731273252903) (lf 1103509466550960216) (lf 57731273252903) (lf 57731273252903)) (lf 3359083)))) (node (node (node (node (lf 286739) (lf 3473785) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 774711502937882664) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 1144016568389894202) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243941) (lf 7674584199774221926408) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 80999653353768227677749252) (lf 98962757812235) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 128104984289417) (lf 1053934679835361320) (lf 128104984289417) (lf 128104984289417)) (node (lf 130306155323589) (lf 1035940071327170636) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144046262452601006) (lf 7969903243938975268876) (lf 1144046262452601006) (lf 1144046262452601006))) (node (node (lf 10134659219) (lf 117657073287254) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446957) (lf 819754096281436212) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232775721031) (lf 1103458883646619656) (lf 52232775721031) (lf 52232775721031)) (node (lf 210015244501054) (lf 1044928579018145834) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 1946378261) (lf 8264961085922410414108) (lf 1946378261) (lf 1946378261)) (node (lf 135252212596886) (lf 7527136373262611120182) (lf 135252212596886) (lf 135252212596886)) (node (lf 140202833862863) (lf 1103478676869480486) (lf 140202833862863) (lf 140202833862863)) (lf 3309881))) (node (node (node (lf 1335443) (lf 85770967351324) (lf 1335443) (lf 1335443)) (node (lf 810742502000967812) (lf 7527091329569755938856) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1035941177349128326) (lf 8633995066380284166208) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121098345) (lf 882780298319216648) (lf 8121098345) (lf 8121098345))) (node (node (lf 253969) (lf 100064618807350) (lf 253969) (lf 253969)) (node (lf 129204227498147) (lf 8633895976193365557292) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027448523) (lf 123153356161108) (lf 14027448523) (lf 14027448523)) (node (lf 132507057856721) (lf 972859988790198294) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12147990677) (lf 126451891093515) (lf 12147990677) (lf 12147990677)) (node (lf 132503030833321) (lf 864790092555223092) (lf 132503030833321) (lf 132503030833321)) (node (lf 122609976533143) (lf 1103463281961631756) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195149) (lf 8560262124484747264048) (lf 3195149) (lf 3195149))) (node (node (lf 6375612447) (lf 7896071240443822080028) (lf 6375612447) (lf 6375612447)) (node (lf 1531963) (lf 963870381587464246) (lf 1531963) (lf 1531963)) (node (lf 123710025179345) (lf 1103496269726875696) (lf 123710025179345) (lf 123710025179345)) (lf 3293511))) (node (node (node (lf 13221568645) (lf 810740301231980584) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707362447494) (lf 7896071247040891846696) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 5436383241) (lf 963875881427320896) (lf 5436383241) (lf 5436383241)) (node (lf 15906726059) (lf 5534689831825006821388) (lf 15906726059) (lf 15906726059))) (node (node (lf 1695883) (lf 1008911878976176192) (lf 1695883) (lf 1695883)) (node (lf 1351106279510409228) (lf 918828887621337132) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7584096337) (lf 139646433427540) (lf 7584096337) (lf 7584096337)) (node (lf 2023603) (lf 8560172043696106668064) (lf 2023603) (lf 2023603))) (node (node (lf 7896026205551422750854) (lf 8486258964412544385052) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959873587) (lf 8265105214304626065460) (lf 3959873587) (lf 3959873587)) (node (lf 6510288981) (lf 1103490770289606676) (lf 6510288981) (lf 6510288981)) (node (lf 3293467) (lf 8560262135479863541828) (lf 3293467) (lf 3293467))) (node (node (lf 10625756967207516225552) (lf 963856087936303132) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 69823216705583) (lf 8634085132875273601078) (lf 69823216705583) (lf 69823216705583)) (node (lf 15504007363) (lf 1103492972668338246) (lf 15504007363) (lf 15504007363)) (lf 3318163))) (node (node (node (lf 1122313) (lf 94567060373548) (lf 1122313) (lf 1122313)) (node (lf 2751766537) (lf 92367030485032) (lf 2751766537) (lf 2751766537)) (node (lf 13758980291) (lf 8855491103254022799424) (lf 13758980291) (lf 13758980291)) (node (lf 16175161519) (lf 720652910354235404) (lf 16175161519) (lf 16175161519))) (node (node (lf 5436088337) (lf 117656804573268) (lf 5436088337) (lf 5436088337)) (node (lf 3288719403) (lf 1035922479141126188) (lf 3288719403) (lf 3288719403)) (node (lf 5839167571) (lf 9371999954911015813216) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 8560226089090658467876) (lf 7986667575) (lf 7986667575))) (node (node (lf 118757994430600) (lf 6862999529118679597084) (lf 118757994430600) (lf 118757994430600)) (node (lf 99517816152213) (lf 1144013269855141940) (lf 99517816152213) (lf 99517816152213)) (node (lf 794701) (lf 1103489671583268896) (lf 794701) (lf 794701)) (lf 3375405)) (node (node (lf 15101075617) (lf 1035913683048103964) (lf 15101075617) (lf 15101075617)) (node (lf 1597507) (lf 1144014369366933558) (lf 1597507) (lf 1597507)) (node (lf 15638257891) (lf 675614715057192968) (lf 15638257891) (lf 15638257891)) (lf 3539307)))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 7527082322370501181480) (lf 55528894341157) (lf 55528894341157)) (node (lf 13222035588) (lf 1008908579166224442) (lf 13222035588) (lf 13222035588)) (node (lf 66528037642343) (lf 7231871349203642138632) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112709673787525) (lf 1080962875944468532) (lf 112709673787525) (lf 112709673787525)) (node (lf 1044931881915957384) (lf 7084360466799689891884) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1062963875027697860) (lf 1080976068808933452) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 62129454063665) (lf 8560036929110215540756) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013723795) (lf 1035951066443415563) (lf 12013723795) (lf 12013723795)) (node (lf 91882494649641645491191848) (lf 8264979113515059462196) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 103367511432038939215151174) (lf 1103472077786349576) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195139) (lf 8560262121186212380714) (lf 3195139) (lf 3195139))) (node (node (lf 88521223397517) (lf 819740902141902876) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362526773) (lf 864791190724673590) (lf 4362526773) (lf 4362526773)) (node (lf 14967038111) (lf 1103496269055787046) (lf 14967038111) (lf 14967038111)) (lf 3473723))) (node (node (node (lf 1089541) (lf 1008892087498440732) (lf 1089541) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 819747497869492264) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436399685) (lf 1008911876090396736) (lf 5436399685) (lf 5436399685)) (node (lf 132506789404841) (lf 1044909887320473608) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 385035) (lf 102263910203450) (lf 385035) (lf 385035)) (node (lf 6862972516324592599178) (lf 837764094328520748) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198023) (lf 131948912345172) (lf 13893198023) (lf 13893198023)) (node (lf 1085497268139327664) (lf 8560172038198548529174) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1237015) (lf 131950724448368) (lf 1237015) (lf 1237015)) (node (lf 106114751733905) (lf 918833286741590068) (lf 106114751733905) (lf 106114751733905)) (node (lf 8191327264458147414166) (lf 1103473177566429196) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3244303) (lf 972885277557686334) (lf 3244303) (lf 3244303))) (node (node (lf 6375596055) (lf 8633941003393546321948) (lf 6375596055) (lf 6375596055)) (node (lf 1414164371814563866) (lf 1053942375477051446) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123709958062288) (lf 134703328297022) (lf 123709958062288) (lf 123709958062288)) (lf 3195211))) (node (node (node (lf 11074183301) (lf 864783496760524840) (lf 11074183301) (lf 11074183301)) (node (lf 2751782949) (lf 8633941009990616088616) (lf 2751782949) (lf 2751782949)) (node (lf 7047159889) (lf 8634085138372831739968) (lf 7047159889) (lf 7047159889)) (node (lf 15772246187) (lf 6124985642184786214924) (lf 15772246187) (lf 15772246187))) (node (node (lf 1433759) (lf 1035933474257109003) (lf 1433759) (lf 1433759)) (node (lf 130303739125925) (lf 8633995055385167888428) (lf 130303739125925) (lf 130303739125925)) (node (lf 132505178595533) (lf 1035945570093285462) (lf 132505178595533) (lf 132505178595533)) (node (lf 1108019663920054450) (lf 8560036937906308562980) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10805764233) (lf 6715389547731715719196) (lf 10805764233) (lf 10805764233)) (node (lf 12148170899) (lf 8855401024664405458996) (lf 12148170899) (lf 12148170899)) (node (lf 15101272279) (lf 1103472078725873686) (lf 15101272279) (lf 15101272279)) (node (lf 3277089) (lf 8560262136579375169606) (lf 3277089) (lf 3277089))) (node (node (lf 123705863954589) (lf 1053928081825890332) (lf 123705863954589) (lf 123705863954589)) (node (lf 96114251527134608588390430) (lf 1053942375477182518) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 55531981545509) (lf 1103509465343000646) (lf 55531981545509) (lf 55531981545509)) (lf 3424613))) (node (node (node (lf 756683911430455428) (lf 819754091852234763) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7046832169) (lf 9371909852132142661672) (lf 7046832169) (lf 7046832169)) (node (lf 15772246211) (lf 1144019866925072448) (lf 15772246211) (lf 15772246211)) (node (lf 17114734799) (lf 8560036924712169029644) (lf 17114734799) (lf 17114734799))) (node (node (lf 11879456909) (lf 9328951380) (lf 11879456909) (lf 11879456909)) (node (lf 4228243499) (lf 1080958476622889004) (lf 4228243499) (lf 4228243499)) (node (lf 1728707) (lf 126451891093604) (lf 1728707) (lf 1728707)) (node (lf 16577781975) (lf 891803990382592038) (lf 16577781975) (lf 16577781975))) (node (node (lf 10671595675) (lf 8264952078723155656732) (lf 10671595675) (lf 10671595675)) (node (lf 134152566636692) (lf 9371981916323250487348) (lf 134152566636692) (lf 134152566636692)) (node (lf 630813) (lf 1103503965234642976) (lf 630813) (lf 630813)) (lf 3522861)) (node (node (lf 2617548835) (lf 8855473069064303984668) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 8265006138411358617658) (lf 14161584323) (lf 14161584323)) (node (lf 15638257831) (lf 8559964864919107715080) (lf 15638257831) (lf 15638257831)) (lf 3441009)))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 1597573) (lf 1597573)) (node (lf 99517413499043) (lf 810740298614734888) (lf 99517413499043) (lf 99517413499043)) (node (lf 6912860231) (lf 8855491099955487916090) (lf 6912860231) (lf 6912860231)) (node (lf 66527500754985) (lf 765686707604766728) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 95118293049477) (lf 1144013270459334708) (lf 95118293049477) (lf 95118293049477)) (node (lf 32438613270563) (lf 810742497637990444) (lf 32438613270563) (lf 32438613270563)) (node (lf 1062963875027648652) (lf 1053959967663112276) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1657386792259289136) (lf 6272640665065582018582) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1220629) (lf 123154362990688) (lf 1220629) (lf 1220629)) (node (lf 97318524526761) (lf 7527136372163099492404) (lf 97318524526761) (lf 97318524526761)) (node (lf 122610110881991) (lf 134699301715976) (lf 122610110881991) (lf 122610110881991)) (node (lf 3318163) (lf 936845484885524528) (lf 3318163) (lf 3318163))) (node (node (lf 87971467575444) (lf 8264979100320919928860) (lf 87971467575444) (lf 87971467575444)) (node (lf 8120705079) (lf 864791192066850870) (lf 8120705079) (lf 8120705079)) (node (lf 140202699579551) (lf 1103490771766001706) (lf 140202699579551) (lf 140202699579551)) (lf 3277119))) (node (node (node (lf 4630585349) (lf 85771235917852) (lf 4630585349) (lf 4630585349)) (node (lf 100616656707747) (lf 9371765736944066543656) (lf 100616656707747) (lf 100616656707747)) (node (lf 5973352519) (lf 1080969471202066496) (lf 5973352519) (lf 5973352519)) (node (lf 131957033582760) (lf 8560172030501967134728) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 81605370723245044590002182) (lf 918839886160166976) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8633913991695749628042) (lf 7527136367765052981292) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1695943) (lf 1080990361923141716) (lf 1695943) (lf 1695943)) (node (lf 811059) (lf 792718200973688858) (lf 811059) (lf 811059))) (node (node (lf 10256777044239291965446) (lf 6715371533333206204444) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 7084346957107568115856) (lf 963869282075836468) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 9076798001593970114710) (lf 1103492968776024076) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162391) (lf 1044949469739221054) (lf 3162391) (lf 3162391))) (node (node (lf 14966595743) (lf 918820091528314908) (lf 14966595743) (lf 14966595743)) (node (lf 12550815898) (lf 963870382527004726) (lf 12550815898) (lf 12550815898)) (node (lf 123709555343520) (lf 134704670638142) (lf 123709555343520) (lf 123709555343520)) (lf 3391829))) (node (node (node (lf 73735) (lf 92365687947271) (lf 73735) (lf 73735)) (node (lf 26940786663433) (lf 918826688598081576) (lf 26940786663433) (lf 26940786663433)) (node (lf 12101532535098593296452) (lf 1035933474257403968) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 15906726061) (lf 7231790286609372577804) (lf 15906726061) (lf 15906726061))) (node (node (lf 1187857) (lf 105561169854471) (lf 1187857) (lf 1187857)) (node (lf 130304007577741) (lf 1035922479140995116) (lf 130304007577741) (lf 130304007577741)) (node (lf 132505178579089) (lf 1144031961552978006) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121147495) (lf 792723698531827748) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563942549) (lf 774704903452196892) (lf 14563942549) (lf 14563942549)) (node (lf 12550824099) (lf 8486511179185817124916) (lf 12550824099) (lf 12550824099)) (node (lf 14966939803) (lf 1103490770423824406) (lf 14966939803) (lf 14966939803)) (lf 3162407)) (node (node (lf 10805813393) (lf 8265105201110486532124) (lf 10805813393) (lf 10805813393)) (node (lf 35738356162593) (lf 8634112154473037873206) (lf 35738356162593) (lf 35738356162593)) (node (lf 13134550210374361710628) (lf 1103500669920936016) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3359079))) (node (node (node (lf 352267) (lf 918833289358835764) (lf 352267) (lf 352267)) (node (lf 92919941079177) (lf 9371954888128416448552) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388921869) (lf 1053954470104957004) (lf 44535388921869) (lf 44535388921869)) (node (lf 15772475567) (lf 792710504392294412) (lf 15772475567) (lf 15772475567))) (node (node (lf 14026940553) (lf 128652189450324) (lf 14026940553) (lf 14026940553)) (node (lf 1450159) (lf 7527091336166825705524) (lf 1450159) (lf 1450159)) (node (lf 5704933397) (lf 139646433427556) (lf 5704933397) (lf 5704933397)) (node (lf 8121032793) (lf 7674728331454972461094) (lf 8121032793) (lf 8121032793))) (node (node (lf 10671579283) (lf 8855247889082935050268) (lf 10671579283) (lf 10671579283)) (node (lf 4228309031) (lf 1080962874669400116) (lf 4228309031) (lf 4228309031)) (node (lf 12913153249393488019486) (lf 134701180764196) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3260721)) (node (node (lf 11476967587) (lf 1053928082765594652) (lf 11476967587) (lf 11476967587)) (node (lf 15235342531) (lf 918836586618650682) (lf 15235342531) (lf 15235342531)) (node (lf 15504007335) (lf 7231844327605877866504) (lf 15504007335) (lf 15504007335)) (lf 3391859))))) (node (node (node (node (node (lf 155659) (lf 3408249) (lf 155659) (lf 155659)) (node (lf 15235080355) (lf 7895981175048344272936) (lf 15235080355) (lf 15235080355)) (node (lf 5704884293) (lf 1053944574500307002) (lf 5704884293) (lf 5704884293)) (node (lf 135805189808295) (lf 738665109840494600) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1663115) (lf 1008905281637974068) (lf 1663115) (lf 1663115)) (node (lf 97318121808009) (lf 1144006672785375272) (lf 97318121808009) (lf 97318121808009)) (node (lf 130306155323595) (lf 1008918473428697164) (lf 130306155323595) (lf 130306155323595)) (node (lf 1144046262452797646) (lf 1044912086343729164) (lf 1144046262452797646) (lf 1144046262452797646))) (node (node (lf 1204243) (lf 1008923973335646294) (lf 1204243) (lf 1204243)) (node (lf 62126769446959) (lf 8486322028001467220020) (lf 62126769446959) (lf 62126769446959)) (node (lf 12544182333624451366932) (lf 9372026982006338224234) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 210015244697694) (lf 8560081977201117233194) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 18143888236565) (lf 7527091322972686172188) (lf 18143888236565) (lf 18143888236565)) (node (lf 135801968320663) (lf 8633913996089433210934) (lf 135801968320663) (lf 135801968320663)) (node (lf 123710025162959) (lf 1103500666968145956) (lf 123710025162959) (lf 123710025162959)) (lf 3178809))) (node (node (node (lf 1204363) (lf 864776899422322716) (lf 1204363) (lf 1204363)) (node (lf 810742502202319010) (lf 9371756729744811786280) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 127008023044291) (lf 8265060184905422045248) (lf 127008023044291) (lf 127008023044291)) (node (lf 8121032805) (lf 7305703361494888349704) (lf 8121032805) (lf 8121032805))) (node (node (lf 7526974222789667537028) (lf 100062269456395) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 102816082665643) (lf 819749695819005996) (lf 102816082665643) (lf 102816082665643)) (node (lf 5302214727) (lf 1035951066443415636) (lf 5302214727) (lf 5302214727)) (node (lf 16175145169) (lf 882787994900611094) (lf 16175145169) (lf 16175145169))) (node (node (lf 12147925139) (lf 9329115236) (lf 12147925139) (lf 12147925139)) (node (lf 132504104607919) (lf 8486367063997741006900) (lf 132504104607919) (lf 132504104607919)) (node (lf 122609976631495) (lf 1103500665089097736) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260681) (lf 8560172052492199690288) (lf 3260681) (lf 3260681))) (node (node (lf 2214846491) (lf 9371783744745506291740) (lf 2214846491) (lf 2214846491)) (node (lf 8120705065) (lf 8633995060882726027318) (lf 8120705065) (lf 8120705065)) (node (lf 53332689952801) (lf 1103489672657010736) (lf 53332689952801) (lf 53332689952801)) (lf 3162439))) (node (node (node (lf 9463472261) (lf 85769960259595) (lf 9463472261) (lf 9463472261)) (node (lf 6715398561535624495238) (lf 837761897721184296) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7047012361) (lf 8486466149786613104704) (lf 7047012361) (lf 7047012361)) (node (lf 199018785882154) (lf 8560226073697495678984) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 1695889) (lf 1008911876090232839) (lf 1695889) (lf 1695889)) (node (lf 26941055082509) (lf 8486367059599694495788) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192783) (lf 1144042956669141076) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007219) (lf 1044923081460006944) (lf 2007219) (lf 2007219))) (node (node (lf 14429905047) (lf 7895963154052764991516) (lf 14429905047) (lf 14429905047)) (node (lf 8855301943827363070096) (lf 1080962874132299828) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 6510288983) (lf 1103469879568367636) (lf 6510288983) (lf 6510288983)) (node (lf 3195163) (lf 7969903274725300846660) (lf 3195163) (lf 3195163))) (node (node (lf 10625612834976808796176) (lf 8855355975473992138780) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 69823350956091) (lf 9371909859828724056118) (lf 69823350956091) (lf 69823350956091)) (node (lf 6778806307) (lf 1103500669115629636) (lf 6778806307) (lf 6778806307)) (lf 3490135))) (node (node (node (lf 1237127) (lf 810742500255236140) (lf 1237127) (lf 1237127)) (node (lf 3288670245) (lf 1008898681950863400) (lf 3288670245) (lf 3288670245)) (node (lf 12175328511995280900106) (lf 8634112159970596012096) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16175161575) (lf 8191020978444014092300) (lf 16175161575) (lf 16175161575))) (node (node (lf 3288473609) (lf 112159514853452) (lf 3288473609) (lf 3288473609)) (node (lf 1062944631225090188) (lf 1008900881242652716) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1080987069898670224) (lf 1144037459110953056) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8523800631) (lf 7674728330355460833316) (lf 8523800631) (lf 8523800631))) (node (node (lf 118757994446996) (lf 774704905868115996) (lf 118757994446996) (lf 118757994446996)) (node (lf 3557187605) (lf 1035926877187637300) (lf 3557187605) (lf 3557187605)) (node (lf 14094516378) (lf 1103472079396962336) (lf 14094516378) (lf 14094516378)) (lf 3162411)) (node (node (lf 123708011454621) (lf 8855446047466539712540) (lf 123708011454621) (lf 123708011454621)) (node (lf 1581216) (lf 9371999931821271629878) (lf 1581216) (lf 1581216)) (node (lf 13208400238713586335814) (lf 1103509466953613406) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3391851)))) (node (node (node (node (lf 548883) (lf 3187075) (lf 548883) (lf 548883)) (node (lf 29140078370853) (lf 6715425583125804515368) (lf 29140078370853) (lf 29140078370853)) (node (lf 13691822274) (lf 963872582892437562) (lf 13691822274) (lf 13691822274)) (node (lf 66527500755045) (lf 8560027915313891016712) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81000833945388945089052676) (lf 98965375451188) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 792726454291169416) (lf 1080956277599633448) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 114912724033677) (lf 112158239916108) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144046262184165550) (lf 8560262104693537964044) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 10403094675) (lf 123154362826848) (lf 10403094675) (lf 10403094675)) (node (lf 62125695672337) (lf 9371765743541136310324) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232775720983) (lf 1103463281693196296) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114783967) (lf 7674728333653995716650) (lf 17114783967) (lf 17114783967))) (node (node (lf 18143888187405) (lf 819740900799725596) (lf 18143888187405) (lf 18143888187405)) (node (lf 1107986125593821334) (lf 864791189650931766) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 140202833862815) (lf 134701314981926) (lf 140202833862815) (lf 140202833862815)) (lf 3359035))) (node (node (node (lf 1597587) (lf 85771235786780) (lf 1597587) (lf 1597587)) (node (lf 810742502202318980) (lf 819747496795750440) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1035945575395639430) (lf 918839885153534016) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642281) (lf 891787497708175368) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 385041) (lf 100063611633675) (lf 385041) (lf 385041)) (node (lf 129205167038635) (lf 819749698234925100) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448519) (lf 1144037459110920276) (lf 14027448519) (lf 14027448519)) (node (lf 132507057856689) (lf 1044917583901868054) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12147925125) (lf 126453166309478) (lf 12147925125) (lf 12147925125)) (node (lf 106114751766673) (lf 9371810779537410097204) (lf 106114751766673) (lf 106114751766673)) (node (lf 135804653068439) (lf 1103464381473275916) (lf 135804653068439) (lf 135804653068439)) (node (lf 3244301) (lf 891820483057057854) (lf 3244301) (lf 3244301))) (node (node (lf 2080595991) (lf 8265006121918684200988) (lf 2080595991) (lf 2080595991)) (node (lf 34638576050203) (lf 1008906378532257846) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025179297) (lf 1103500667773452336) (lf 123710025179297) (lf 123710025179297)) (lf 3457353))) (node (node (node (lf 10000375941) (lf 819747494782369803) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 8265006128515753967656) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047159877) (lf 9371909865326282195008) (lf 7047159877) (lf 7047159877)) (node (lf 130307900334283) (lf 5682263784414951669772) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 1302663) (lf 105562176782400) (lf 1302663) (lf 1302663)) (node (lf 97318390292645) (lf 7896125292435443646508) (lf 97318390292645) (lf 97318390292645)) (node (lf 7583965201) (lf 1008923972329013334) (lf 7583965201) (lf 7583965201)) (node (lf 1859795) (lf 7674737335355692335136) (lf 1859795) (lf 1859795))) (node (node (lf 10805764245) (lf 8633832917002489233436) (lf 10805764245) (lf 10805764245)) (node (lf 12282405043) (lf 963869283015376948) (lf 12282405043) (lf 12282405043)) (node (lf 66526963769429) (lf 1103496267847827476) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178785) (lf 8560289157077627813956) (lf 3178785) (lf 3178785))) (node (node (lf 10625756967207516209168) (lf 1008892084881096732) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 96111964126363120197550110) (lf 8855446061760190873654) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007331) (lf 1103496271203270726) (lf 15504007331) (lf 15504007331)) (lf 3514795))) (node (node (node (lf 9740061023700435124228) (lf 94567329103916) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7046766629) (lf 1144006672785244200) (lf 7046766629) (lf 7046766629)) (node (lf 129206375243971) (lf 1053947873974894656) (lf 129206375243971) (lf 129206375243971)) (node (lf 17114734823) (lf 738667308863750156) (lf 17114734823) (lf 17114734823))) (node (node (lf 5436219409) (lf 123154362794068) (lf 5436219409) (lf 5436219409)) (node (lf 3288719399) (lf 94566053871660) (lf 3288719399) (lf 3288719399)) (node (lf 1761491) (lf 1080987063925211232) (lf 1761491) (lf 1761491)) (node (lf 17114783975) (lf 8560262117887677497380) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269787) (lf 7084360458003596869660) (lf 1269787) (lf 1269787)) (node (lf 134152566751396) (lf 8634112153373526245428) (lf 134152566751396) (lf 134152566751396)) (node (lf 794653) (lf 1103490771094913056) (lf 794653) (lf 794653)) (lf 3391789)) (node (node (lf 123708011454609) (lf 1080949679992897564) (lf 123708011454609) (lf 123708011454609)) (node (lf 5033746499) (lf 7527136375461634375738) (lf 5033746499) (lf 5033746499)) (node (lf 128108608643239) (lf 7231799291609604079624) (lf 128108608643239) (lf 128108608643239)) (lf 3285391)))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 1138821) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 810740297540993064) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 112163408068740) (lf 102262635266106) (lf 112163408068740) (lf 112163408068740)) (node (lf 7584161895) (lf 7305658325498614562824) (lf 7584161895) (lf 7584161895))) (node (node (lf 95118293082253) (lf 98965107179572) (lf 95118293082253) (lf 95118293082253)) (node (lf 1044931881915941000) (lf 810742496564248620) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 936861435992506508) (lf 1144026463994839116) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 202317723664464) (lf 8560262109091584475156) (lf 202317723664464) (lf 202317723664464))) (node (node (lf 14161207443) (lf 1035951068926492768) (lf 14161207443) (lf 14161207443)) (node (lf 91882494582086001678942224) (lf 837768493448773684) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 103367511432038939215151126) (lf 1103473177297993736) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3252619) (lf 882802288551772208) (lf 3252619) (lf 3252619))) (node (node (lf 86322065875085) (lf 9371765730346996776988) (lf 86322065875085) (lf 86322065875085)) (node (lf 3691421737) (lf 8486367065097252634678) (lf 3691421737) (lf 3691421737)) (node (lf 17114587343) (lf 1103500667102363686) (lf 17114587343) (lf 17114587343)) (lf 3522875))) (node (node (node (lf 872488965) (lf 1008892084880637963) (lf 872488965) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 8633895973994342301736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973270597) (lf 105559827841088) (lf 5973270597) (lf 5973270597)) (node (lf 16108036326) (lf 7305793433487435923464) (lf 16108036326) (lf 16108036326))) (node (node (lf 385055) (lf 1035930175722176523) (lf 385055) (lf 385055)) (node (lf 8633859947400709554314) (lf 8264979109117012951084) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972619) (lf 8053882964) (lf 14966972619) (lf 14966972619)) (node (lf 974947) (lf 7674737329858134196246) (lf 974947) (lf 974947))) (node (node (lf 10256632915856606773254) (lf 139647305891960) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 132504104607913) (lf 8486421107193269551156) (lf 132504104607913) (lf 132504104607913)) (node (lf 9076798002144061571222) (lf 1103478675124649996) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260687) (lf 1044942872669356094) (lf 3260687) (lf 3260687))) (node (node (lf 6375858207) (lf 8855301932278463594524) (lf 6375858207) (lf 6375858207)) (node (lf 1414162721943142426) (lf 1080963973643927606) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123709958062240) (lf 134703462531134) (lf 123709958062240) (lf 123709958062240)) (lf 3244363))) (node (node (node (lf 13221666949) (lf 918826692289069096) (lf 13221666949) (lf 13221666949)) (node (lf 22542605918217) (lf 8855301938875533361192) (lf 22542605918217) (lf 22542605918217)) (node (lf 5973352457) (lf 8855446067257749012544) (lf 5973352457) (lf 5973352457)) (node (lf 1062978719843958954) (lf 6272559594774731063308) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1695903) (lf 1053947874981527616) (lf 1695903) (lf 1695903)) (node (lf 130303739125901) (lf 918828890037256236) (lf 130303739125901) (lf 130303739125901)) (node (lf 132506252353743) (lf 9371981935014948159574) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007221) (lf 765702100767555620) (lf 2007221) (lf 2007221))) (node (node (lf 14563942551) (lf 6862963500321660567580) (lf 14563942551) (lf 14563942551)) (node (lf 12550856883) (lf 963869284357554228) (lf 12550856883) (lf 12550856883)) (node (lf 15034163414) (lf 1103473178237517846) (lf 15034163414) (lf 15034163414)) (node (lf 3293473) (lf 8560289158177139441734) (lf 3293473) (lf 3293473))) (node (node (lf 12953329823) (lf 1080949679992766492) (lf 12953329823) (lf 12953329823)) (node (lf 1581121) (lf 1080963973644058678) (lf 1581121) (lf 1581121)) (node (lf 57731139018789) (lf 1103496271471706186) (lf 57731139018789) (lf 57731139018789)) (lf 3457381))) (node (node (node (lf 1138699) (lf 864790093561856052) (lf 1138699) (lf 1138699)) (node (lf 57727649128457) (lf 1008898682219397160) (lf 57727649128457) (lf 57727649128457)) (node (lf 8634004080183119200394) (lf 1008918473160163404) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 17114734767) (lf 765688906628022284) (lf 17114734767) (lf 17114734767))) (node (node (lf 14026940557) (lf 126450682986507) (lf 14026940557) (lf 14026940557)) (node (lf 4228243495) (lf 1144008871808794668) (lf 4228243495) (lf 4228243495)) (node (lf 1728659) (lf 1080992560946430052) (lf 1728659) (lf 1728659)) (node (lf 16577781943) (lf 972868784883220518) (lf 16577781943) (lf 16577781943))) (node (node (lf 102814874558611) (lf 810733701544968220) (lf 102814874558611) (lf 102814874558611)) (node (lf 1499191) (lf 8855491096656953032756) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 1103509462792863776) (lf 1826911) (lf 1826911)) (lf 3178801)) (node (node (lf 2885984291) (lf 1035913684256079900) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 864793389747929146) (lf 15235326147) (lf 15235326147)) (node (lf 135805324288167) (lf 6051225685288554807304) (lf 135805324288167) (lf 135805324288167)) (lf 3457393)))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 1138823) (lf 1138823)) (node (lf 99517413531813) (lf 8486313014205142695976) (lf 99517413531813) (lf 99517413531813)) (node (lf 6912925767) (lf 1053944575440011322) (lf 6912925767) (lf 6912925767)) (node (lf 7047274537) (lf 7305676339897124077576) (lf 7047274537) (lf 7047274537))) (node (node (lf 112710479093893) (lf 864791193073483830) (lf 112710479093893) (lf 112710479093893)) (node (lf 58827831877675) (lf 8486313016404165951532) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695823) (lf 1080981565829988436) (lf 1695823) (lf 1695823)) (node (lf 1657386792259289136) (lf 7969741119849947774998) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 46732801122323) (lf 123154631426144) (lf 46732801122323) (lf 46732801122323)) (node (lf 106114751783085) (lf 864790090139303988) (lf 106114751783085) (lf 106114751783085)) (node (lf 135804653084887) (lf 1103489669972656136) (lf 135804653084887) (lf 135804653084887)) (node (lf 3482023) (lf 972874282441359408) (lf 3482023) (lf 3482023))) (node (node (lf 87971467575436) (lf 837755299309240348) (lf 87971467575436) (lf 87971467575436)) (node (lf 8120623145) (lf 9371810780636921724982) (lf 8120623145) (lf 8120623145)) (node (lf 9371954918370892693662) (lf 1103496269324222506) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3309887))) (node (node (node (lf 1409392645) (lf 1035913683047514123) (lf 1409392645) (lf 1409392645)) (node (lf 100617059377319) (lf 7084387486198430908456) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047094343) (lf 105561170018368) (lf 7047094343) (lf 7047094343)) (node (lf 16108036264) (lf 7674737322161552801800) (lf 16108036264) (lf 16108036264))) (node (node (lf 1187979) (lf 105562176651328) (lf 1187979) (lf 1187979)) (node (lf 1417261) (lf 864785692092792876) (lf 1417261) (lf 1417261)) (node (lf 1827023) (lf 126451891093588) (lf 1827023) (lf 1827023)) (node (lf 1666396739890462770) (lf 8560262112390119358490) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 84023517546408279781031942) (lf 6862945485923151052828) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8855301943827497320616) (lf 1008905279020630068) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1777753) (lf 1103496267310956556) (lf 1777753) (lf 1777753)) (node (lf 3211543) (lf 1044953867785797694) (lf 3211543) (lf 3211543))) (node (node (lf 10671579287) (lf 8265060165114212745244) (lf 10671579287) (lf 10671579287)) (node (lf 12550750362) (lf 8486466144289054965814) (lf 12550750362) (lf 12550750362)) (node (lf 1859683) (lf 134705744511038) (lf 1859683) (lf 1859683)) (lf 3424597))) (node (node (node (lf 188423) (lf 92365687947275) (lf 188423) (lf 188423)) (node (lf 57727649128487) (lf 8265060171711282511912) (lf 57727649128487) (lf 57727649128487)) (node (lf 12101532535098593280008) (lf 1053947873035321408) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 16175177933) (lf 7305577262904345001996) (lf 16175177933) (lf 16175177933))) (node (node (lf 1140957193) (lf 105562176946240) (lf 1140957193) (lf 1140957193)) (node (lf 130303739076749) (lf 94566053740588) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353681) (lf 1035951066443448416) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121147479) (lf 7969786163542802956324) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563844233) (lf 8264916049926136627228) (lf 14563844233) (lf 14563844233)) (node (lf 12550824083) (lf 8634085131775761973300) (lf 12550824083) (lf 12550824083)) (node (lf 14161633435) (lf 1103496267982045206) (lf 14161633435) (lf 14161633435)) (lf 3211559)) (node (node (lf 12953329821) (lf 963856090218020892) (lf 12953329821) (lf 12953329821)) (node (lf 4362477601) (lf 1035927977907241014) (lf 4362477601) (lf 4362477601)) (node (lf 1603336999258325028) (lf 1103503968455868496) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3408231))) (node (node (node (lf 614411) (lf 98965106884660) (lf 614411) (lf 614411)) (node (lf 128104447402149) (lf 1035920280117870632) (lf 128104447402149) (lf 128104447402149)) (node (lf 42336231399437) (lf 1080976068271833164) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114685647) (lf 7969786150348663422988) (lf 17114685647) (lf 17114685647))) (node (node (lf 11879587985) (lf 8053751815) (lf 11879587985) (lf 11879587985)) (node (lf 11745452199) (lf 819754093865517108) (lf 11745452199) (lf 11745452199)) (node (lf 5973385285) (lf 1053968764695822438) (lf 5973385285) (lf 5973385285)) (node (lf 1693419988264484952) (lf 7674737338654227218470) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12550660251) (lf 810733702887145500) (lf 12550660251) (lf 12550660251)) (node (lf 4228309015) (lf 1144013269855305780) (lf 4228309015) (lf 4228309015)) (node (lf 15101321431) (lf 1103489671851704356) (lf 15101321431) (lf 15101321431)) (lf 3309873)) (node (node (lf 12013838499) (lf 9371999917527620468764) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 9371864826031473524794) (lf 14161633475) (lf 14161633475)) (node (lf 127008828350631) (lf 7305631303900850290696) (lf 127008828350631) (lf 127008828350631)) (lf 3424627))))))
set_option maxRecDepth 524288 in
private def p33735 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29a052c081014902ae04080aa86e31b5c1b843758dae0dd20c1c083030510be035842e886301ac218442b80d610aa7d0c6d71f413e7e1fc8f9e9ecb03f480e476780d23d92151c76705454186830806ea147196c38147738ff21dca801c0e7200542862488702a13f0bc407583dd0625405e1be87608ed3405c3b4509d8cc6125282dc1b100c20e0c82d509b8b66139a219c06b086541c612e9070a0db404c3cd4fe58b3e1ee627785668f3f1f343cf476185ee01840d8906d0ec23f923b2c3810ec91d863b088030f351e863d087b8826f042409b5099805e006420a500d8212403284bc0fb00eb019403a4f9380963e4a84ac1bb01b5424e25f907ca12307ec114508f8d6603ec14082fb07ce0d127bdc0851ef51cde1808690817b1cdc05e508d8206422e25780daa113040c813c4b101b53fc681380909307260c1e489988e830a3403a473582b214ca398c05d017a01743988735101e200c39187411fe201ba827c069209d414e82981cca10f0174130806f000a08d2807d00f017942161798fe4a107169c0e647b590221ed2840c08505f2036a808c0bd202204e283fc5550b7941f603482fb01b541e60d8807b20f141ee1c18764a0f3042c1c19032a0ef00dc048473b8e7602f283ac2c1062541ce39880bc845f08bc11b47fd90261ff435f507181ce1d92514c3c7145141be02e8257007601ba836c3af079d41ae392877aa0d3039412e82ef0ec93fd61ee831a8ecb017480f87cd0eca08d400680051fe9407e02e87290e8a407a807d00f04711e763f7879c9ffb1acc1a04715802602f47fe87148ed71f343b5506785fa1a32832c1fd05c9409e81380bc8e671ccc05e506381ea0cf2830d035038d417e061833ca0bb1c94397505b821604da150c3af05413f6e0348fdaa0b301f4150505790321e464098790a0ab017407281a9038e04dc829d0130ea54146032804901f601d2827c5f9086140ae04080f505b240aa826c1ed0b79412e17d8246a09314f40ab8532a08f053c1f34fdb85f63f6a404c80b10111ce639c80bca08b1f1c3e7881e8f7b204c3de4fa786960eca3b3c7671f4e0c4a821c23f07154106121838a979b2ed42b58bcca07f1b942bc870a9fbb0d341e583b29f9f03cc7ee4815902e20547e7503d8966036a4bcc0f112f140ee15180bd1ffa1da281cc80f0ecd40de4018760a06b1d4c392c8030e49400e030825d200540ce02f80bd202204fa3c7c8170f1d40c61f9849c8e5b20443964fe19fc20c5a390c7d10e422054385502f9ed61f42816c5db1fdf1afc7f787d0a0570144052500fa01e1d82814c1e707d51dfe030877ea04f1cc4407872aa04b05541f5502381c60b1c18b49798102011c052496392c625e410a89eca0431cd405e47a990061ea23bfc1f9046d1c5e02f877e8e27017c0738273017a1cc439a87130e2e1c8c3a0901f80de000c09b501d80963e4280dc08d06264066396901790221de280ad01101791dfe3bf80bca027200c3a050118e82403e40187348eff1cdc7d181368e3b1c743bf4fdd810206647ee500d80be0da41d481370f0e1cf6407873ca017017c01d80e51fbf01bc05e8fdf0e451d2e3f7874aa013077c1f550078fe21a627f8c251048e0ddc09b475d9fe21d72802c1af026d400e01c806ea0030f7c1894fff901e1d723a3c8110e8d1e9e40787a69ffb20443994ffb80fa0bb41ef80eb1fed3fe6030825b07be08d40e3875d101e1d3a7fbc1c7017a3f7c3a747438e861fbc3b14ff5826e01bc7f9c73d1fe3203c3914fef902e1fea7f6c05f026d3fae38e87649fd3079c2dc4fe790321f9e40987e6845f1d9405e871d0e71089e113801b045d3f960fc82349fc70c4c7f0c0bd0eee3f7e40787309fbb013c0524fdb83f6091a7d7cfaf0e111fde40e86990e3f1c7c3fb4fd98db61c247b6cf6d0dfd3e0e0268f829faf07b41f54fc19f821e3a7dfc205040e1b52573cfbf15cd3f56039816a9fa7051c1c74fd18dba186c37f4fcf8db61c2a7e6c1dd03451e0e40987829f9704b47e3c6d71f8d3f26374841f0a293f1e1a783709f8b0e8c54e41ff83fe00ca7e1c05104513f0640b87809f7f15ac56d47ff8ffe1afa3dfc80b0f7d3ef607f833c8f87205c3e14fbb877a0efc1ae82b69f730cec19380da9f6f1a843814fb585fe0ada7d9c65b08e212527d8c7071f5f1a5c274c815102e1fc2270c4e1018e13a27d6c019005e10421b7c6d706dd3eae7d58e45087e39027d5cfa51c8e110c71f4fa9862e1d747d3c80f0eed1e6640787989f4b115421e8e429f471fbc3a14fa186a20dba45ac085078222d20ffc1ff04021b5229ac6f50a6a01ac25a842c9f3f01ac25a842a9f3b1ad417e84bf01b5134625084d08f93203c3e44f9b8182033c0f84f998b623e5e25884e69f2b03540f84f9380ca03ec14380749f23019414580749f1f03fc1a14f8d824e08740194f8b85fa1a3a29dc53b0d9614d27c4c4af1f0f01ac1f8842c9f0b12bc2734f8380ca03f403a4f8180ca12bc2164f7f895e10aa7bec6c50e0519363268f7b86020ae27bcc20305693dde40387d390261f4a7bac6c51ee7198c3814f718da61b2c121838e9edf18147b24f6d900a3dae40b88149ed30c3434f4f67869a0f141d84f6584060bfc1274f638a96154c6214f61873a0e9c51c4f5f861a0b227aec4cb099a322a7adc41f08b9) (ReplayFast.packedGroup 6 0x40428bdc059006541662e686f70da91da617683130ed241628bcc0d9018e45de1249175803601d28b9c52522e306fc089814ca2df14748b6c4bb0861245625a8914a02b06a480a813ca2d70bec1408340868f03d4054433f868e031419f516986ae0eea8b3c0a30345458e8b19165144a18945b551658c5e188450e516396fa4556511862916d1453625f8f8a9d3f0dfc74f51398b82176a894c5e922471f343e8502d8b8240b288dc12d06e124c62778562925b043c0c143b5876a24b2491c6590e0524561fc842c91ef1764474c7cf0fd11066106836e881f103c00e8418916f03dc054448b80a6122c1f984109047102c2ec43b591ee154449183b5100e208c49886db22a920fe23890f6876b22dc89189150fce446c49183b5227220fa1dac7030d8a0ed4474492b86a20f0245bc8e9125623dc49187e72252102c491862100f61e443e9807d0bb215cc35e883f076e453445b516186a20dca8afc35106e145760a386f90a79456e1a79152a24b0d3c1b949298fba1db21dac7910fce0ed489288b7125245660bd915788e2159a8aac6270dfd454e37c81470719454636b8702a29f15dc2b1514d82f6452e1de88d58d8e1c0a1dac823126201ec03e83b5078e23548a4c1e707cd451e2388560a28b11b42b0514382f6158a8a0c6d7222d44fe19b83eaa27b087c86e41d583aa16e2411d123122a160c41189098d961c42411d139107e242489189150b06208c03b856302ea44ee33b867501b6075426f85b8a27315cc47b46a38cee036a0f2c6a30e0507560f281d501b5242689189150b06242489a88e991d215c447b513588e244d42b051278d961582484c9290e2224ac36c86f1121224b447b8545226e201c3f39126a26f18b437f51358d8a428a899c2af077544c61a883baa25f0d2c1db512d860244ae0fe82b6a253196c49491279246449603f807d2231448e2b588f6a24320243f4511f86520f9288ec4b109be036a88dc07f00fa196449189292233170c32451178cba1c0a3d6c0610f5a1ea47f59021001208da88ac08101e6036a866c1012199409e0de8101204d444601f805f01c2444409b91138e7a1caa888c18f0119443e17883dd079d443636b822aa2170bc41ee87390f3e0f3a884c2fd0d5612cc34551078b2244162778560a20706fc0898182a203198c24d50ff8b961a327fec2891ff943f61bf8feca17b0cf41a186a90525072604690bd039143ee08c83510305438e07d804d21c543e61ee81ab20c143de277857f0ac143d60a6852102d9064e08781b90326060a879c22704520d4c1b850f18306046c2b050ef8d821c0a876c50f027d18062fd86010da943ae1fe83fb0da943a61c1905b0e8608d2873c383021242143a18feca1cb12bc21650e3851a01d2870c1f520de1d7411a50df897a10b286ec34f06dd436e37885890e21436632d8656a1af0e047f650d5802e01d2869c37d210942560339094a1a317042ef46b18d621c0a867c2db0e0543362d881f0a1971a3c34690c98b96195a863c66b01b5431632f8702a18704340a650c1807201ba85fc1c9011e42f63968750a177012c03a50b9a0161052854c4bb215142de1f8842aa16312ec85850b58e8608e2859c6590cad42c62968430a1530fc485450afa06a0722856c4bb085541de83b9084a1570d2c1d850a98a5a10aa853c03104551c667d18718a11b12bc27146ad8d5a1c0a843c031082541e6289813ea0ef1d8c3c583a8a0e742143a19004a0d303c403a501b81ee123c054500f87e21052151c07d058207dc151500b87ee0fd436a42df80a20b7c24980a89ff30b7c3814fa585de3e927c6c0e300820b1c7c64ff59fd61ca40374ff18202138a1c8c15507130e2436683909f571bf41d5473180d21cc27d2c0eb1ff10a8e17682a29f1b01e480d48b580f23fc2117c061045d205e030900e9027039484348118352402a29ac5350a6d203e0978f8c854301f4150480b85e23fd2401c2f720f120063058faa8fff020c45a4137835204da3a0c06b0e811fee035908c8ff306a483447ef80f241da3f5c4571f4901be02e806e846b018411a409180f202420b8c07b02e1023603c808c88cb01fc232442180c6108211dc061047508de03082368473018411c413f80be04fa09cc05f027104ee02f813a827b017c09e446380fe118a233c07f08cd023e03c808e812701e404947e190161ffa3eac80b0fc11f1640587c48f9f202c3ea476f90261dba3c4c8030f111ece40790728f4b203c3d947a38f4a1e8a3cbc7a50f2d1dd63d287748f8f1f3c3e347c18f9e1f023d8c7cf0f611f963fc87ea8fc71fe43f147af8ff21eba3ebc7f90fad1c6e40b871a8fbb205c3f247cd902e1f723c6c7cd0f191d6e3e6875a8f971fbc3e5478b8fde1e2a3aac7ef0ea91d6640887588d7f200435f471b8ff61afa009c71b00251c6638c8012a0c3039402e9060a14b0ebc0d882f5079d42160309084a00b042c02f9004a09f12bc827504b80d2412a7dac0851f693e4602c8f909eff01ac7bf4f8581fa3e127ccc1011f3102a604080a886e71b5c1b94f6f80d23dba123c069048d11de0438476849f01a4127424b80d2092a124c06904910936034824c857b021415e42b5810a0ad215bc085056d0ae604282b89ef302147bc42bb810a0aea326c0850c9910b6035842c829b019c0a640a78102)) (q (ReplayFast.packedGroup 6 0x43360de90cc826f017c09b474181f61d023f7c0df0fdd17be2f79274a0d3011c8344f7985fe3de2959d2b3257602a295fc05104594af631a842ca28711dc01883ff22860aea95dc01b003a0adc06c8476a57305ec2b252b782f6158c36983c0a56b01ec03e912ea567031406382b7006211da958c4bf255f0c0406d52ad8d9a0eea955c21505954aa636683bca54f0d5c1c551b7842646da309c613042244e2952c2fb04993fd601680190455092e0fd824a9e231b443044e21802a009471040af870209840848039015e3fb405b80ad1e1f3fd411c40af807209843a28fa31fd61c9c11c80af00dd38860358f1100ca388421d84151e1d4a8e369838ea5430d441de4fdb84f63f6a94fd0c302d94a76160909ea53712e418086550d154a660fa825504694a5e2c98930a52b015409952939136249c42488eb024210346a552918dd21b7c3728d02a51f188c946524f8c46185c3168cf4a48711049334801a48620023f5d2431c8e1fac7245243a49e490a946c6310c5a2a12945ce8b1c7a460601b9180a5131784943d1dd0d314a163a1813ca50707d417b8234a5030a24167927f83fa08a293ec1c1125949ee2e780329edb1b6c7b68706a4f30fc47bf52778be6437a7dac2031f69460606f918100dd2586072806e927324e493b89530426258293bc20f042225da49cc9391296085449d468983f6093a343c68701b21a22894c5c1225244e293ac6c90d861b3c1418fbf05f60922939c05301491c5603d810b035e1c52938c01d085549be36286c10a7937fe01f8dfea48f07d4923526d835203ac808526b87122292934c4850821499e933844d08a63d4a933cf4108b23d12932c1b3247542fe2298dc09c03063c070808e9bff063c85f4dfd9bfa380421a8dfe80f301e417780e30e75498e03580690dea18226f9c4351be5490621f9240a4c3461c34b525f80420054099525d87061fe2857d0af00dd02461638090a4b707d411a5259853e3d9a001c0e704ba0bbc3d990110e46000c03752578886113c71b5255a4aa3d0c22d8f44a4ab11442298f54a4a710ec22384451e9949466e7844d1b81493e2228441088e3d62926c1f9045d1dfe179877ea1c3095c87047798eb21de2925ce43086e38f2924c6610e05491e12992229d9705ec910420b8416179a764cec908823b2a922d0af20dd490e921845708b23d52921cf5108b63d4a3d5c7ab0f523e8c81080070271490621c8e38a47f1b3c3648538a47b17042ec523b85ee41ea91cc00b084148de36d8706a46b198c051849ca45f034c012922ea4670fbc2315231842a1782917c65f0cb211da916c025002a105287fd0ff0c1148ae11d8743027d48a60bd819ca44f01a40338388a44b006c123510f8356443a911c2ef045d48861ab83bca43f17e48cf4ff783560f6c7fb521d9f7e091a90dc3d904ea0c6a90cc1af021604fa90bc1b3021243f2200c4f108021b5290ac0c1017e0fcc02b8032a42711a488352118dae3dca901c1ef2405483e25c8653080211da906c4ef0d6d482e36c92098b061c4235bc6b90d6e158c2b0816f08c20ecc7498642a40f05bc2308564a40b0e8c5aa520389b616e2900c069049200a406d51ff8dba1bfa8fec6f90da947ee20591f98b8617628fbc1470df247ca8fac6f30e2147ce2778561122a14f28f8c4090c4e17628f7c6431fce1c1a8f6c6db0dfd47ae238849a91ef170c47b8642a3d3170c8f3c7d10fba190a8f2c5c90c85478e33180a305c9478610883090599432604380852191477e1828698a3bb1f3c3fa51db810e020c2758566a3b30dd48ebc15b07d53b4e1bf8ed2a3ab07b41f351d3842a0b2248fc91f0ad624128e8c89b024221228e7c2110bc1473604380830ac9472e18282cca38f1e3400948fd866e3f5a421d1c72356210c47e857311e246ec8e58575237e239a8e5c641019a032c34648fda38e46ac42191cb11fa470c2ba88e6a397471c8d58573108547267b58708a387021c040802b002e470a421c087010200ac00b8839105e15c441591c91086470e32d91c2a39315c441591bf019a032c32091bb0d19471e2b791ab0ad620ba8d5c081010646aa8e2c6570cb21a3a8dfc65f237d470e20a849a8f0b1f5c3c251c1810202141988ebaa373020404191b89dbb0b141608e7c9cdf39bc1618edca37f021c04084d9093146f62e185daa377021c04185830ac946e60f3819ea36f18942ed51b5806e01ba2f6c5ed0da946ce0408017010a00a438182e505ce0ca48864ebb8cc20b92749c7e50f290626043808309de164c2b44187830e0622736c0c9004e1ee40a64187830e3a4c0c58e6c8313062475d51b19f260faa8d7c5890b6d46b601380170dae04ca3dcc08701061ee28d5c1df033d46a60ef83e69d2302040418e6b83c2067a0c4ce91031e39aa0c3c1870312396a8d3c2ff040609228d2c27b2121468e17d81fb04f609228d0ca6908122972105c6b70d761452104c20904161b528cfc1fb04fe09228cec07f09521eca8cdc2f7036e40828ccc12f06e9465e3718708a32b03fc8c9c1bd01b5464625e8430a31f0be41678ef183fa0ad2715d18f1c560984778518f84ea096c1398e1a902b2054402518d89de450a8c5c5c30bbd462634c91878e3e20328c2c10101e6398a8c1c605049d460682e808ca2ff03a4837517d8212042c727501180be) (ReplayFast.packedGroup 6 0x16e29d7c3a315494eb618083baa75713642da53a986720c9406d53a79f6a4a9a9cfc62723f54e5e8b487031f6a1b04953538b8aea31e297ec57516614bbe2b889c0a5a315c44d452cb873a2c92155c2ab256e4bbc965897322d24b42977c2ab259615d45988c8122d24aca965d2b70ae215cc4b892b70ae615c44e485730ae245a49c252b387322e828e9d1e51385450e0f685b691170e8c4d847ed82de158a155c0a708c20a6415591d3111626f43f689d4937b021c8a147ed92ba26f44e8821522321fa43f687cf0eea462c24182caa3a706142ba93a1159a2cc463c8c810b86446410a87e90f9e189c2ed42ab8ae215cc8e982ab25e227128e9d2f113910aae2308299014e4acc2b8856b0ae60aac88c87ed0eea4b2c97792f107ca256c18291d2a5df4acc2b8856b0ae64b2c04392ef2287450c0bd80d91f754bbe2b9857127150aae4e082ab190d4b2e4b882ab1665222e14c846116622d145a085c322321fa45a487cf23e121ce1cc8954872712e406d437b8dee4a9a155c17b1cd5029e9b780a708d211b49c3808705564bf4445839306f615bc416939686f70e4c0538087270e11b4155888b08d24b2c9cf887306f54b2e48092cb22950dee1c980a7010e4e1c23682ab111611a49cf8f750ac64b2c977837aa73f11a404388ef272f4b2c9bd4393814e021c9c3846d0556222c23492fd0ad615cc1c993970e061b142b192cb10e620d21c9d2fd13d221141c9914aa72f15cc2b580a7010e4e1c23682ab111611a497e93971eea158c965837b0746209a053d305014d31de9bb8c77137a15b44e74c778ade15d463b53778ae215ac2b989be814f4bc49cf80a726ed4e7e978808705564ddc198870309721b1423b8563004a007496583e9020203cc35a82e90e6e18d48865377a6ee4e8c9cf93a593b215d464053a3984a15d44d553a198fa15d44ea539fa73e0e8c4b9539f8aea4e361d18b30a6ef15c42b9938d12e14d3699e8b4926ee30fa99ed34d26794e761ca8bd0a737183c8ff5375874a293a9b5c3a326e9029e19884b905c60b9423b80510062029c06280f70d6a4dac348539987464c229cbc9af074625d29cac6df189d4e4e1ca8ba8a7230e7c50952dd87464b729c7c3a114c54e364d483a313914e2e1d189a898570e8c6155389874a292250ac3a714294e1e27b81810ac54e161cc8986a70712b423b5381874630a29bfc35720b14cae9958b7aa6fb0fe425a8476a6f7158c9bcc6d307794bc60bd92f0a6ef0e545dc5375874229ea9b9ca2507362c32956d2ad0e214dc61d08950a6df1c0c9b6c6c707754dae31a822aa6d3006c20a53678a961bfa9b2c6f10da94d8e319861b14fd4d861d2893ca6bf0e641d28a38a6bb4b64976530ba61631ba9adc39917ad4c063f487cf23f14b0e961930126b3237c1cc889ea6af051429d535598e60e845475353874e285a9a8c3a3074a296a9a7c01d04554d361d18399171d4b661d192d8a69731841ce8bd6a6930ca4174534789e200ca9a2c3a318c94d0e08e9166a6830e74593533f8dce0f24384533d963e0e7457f52e5a5ca2c92991d32316454cee0e880daa673130434b53378aa21bfa99ac6f50a654cce37b838aa6631554299532f8c2a47fa996c6151fb14cae1e48b08a6530e8c61c5327872a2fa2992c10109cd4c8e1ce8b02a643188434c531f89721a3298ec3a318c14c6e3f393198fe61a5a98bc6e30e0d4c560818344a6270a541678292a623075c1f348e989e61b52400c5c311d247ea3f5c8010fd54c3e1cf8b02a61b016420a530b87420e8c5465309874e24ea52ac39f14a94c1e2058dc6a60b43bc3885303878e1c2294fd29f02d52846508839f15f14c061d1839511594bfe2058f3691d323a432452fd82f64bee7ba8562a5f3107c2f352f7878e305a97ad1ed0dfe1b7c5ac52f38a9a2d32978cf7d0ac54bbe1d188bea5db318c1ca8bd8a58f0e8c96352eb98de0e545f252e98746311244bc89718c94b9e3f2881d0e114b961ce8b04913b0e8c67d4897874633f21c9c2ab03020e4a445c0c101364b9c019487389b21f860f685b8877306e406d437b8abe11a42368299010e11840c083b905561c0c360871106f60e4e965803309b6026c2dc849d01fe4b921bdc6c100ce01a4035888b1122225c43f889d072614f42e186db10e6220c32484ed0fd21f841bd83791ab14b9e26e8333093a4b9602c82e8a5c70e8c6284cdf8c36337a80ac05f20294b862f28f6ca5bf0e8c6625121a24247fa96ec3a514a94b6e31191faa5b30e645ca52d786620f9294dc7110dde4a6a96ac39d16114b4e5958b0b073a2df2968c9d907322622967cd771bce169c6f052cd92020e6445152cb854e05fc06d52c9874626aa940d0570e1135d694085a30b5635d2963c39917314b16180868ca58721dc44b839d10e54b061ce8b0ea50335cc2d38de2a15f0394857441380b2104a0e4c0e1039143d60e190f4a25318348944dff81c237fa90dc6e30bcd1d9613087649dbb0bc490d4e6f9dba39ba8cdc061233540060759000a1cf06cc87350e985ee43a2838c2ef20e1495636883bca487130492140918082024203cc06100f149062239240a4a7494c92a50ed836a43b27fec1031ff943f60d990fc85430bd4150480b81d6202a700c059250100fe01f8e00a2d703ec8b552758c1a44e28c1c3032305))) (q (q (ReplayFast.packedGroup 6 0x88c019545d94960e74517545b944e0e6451e52c1a5820e641d18b9ea8b30e8c5a55305a60a1f42a2bcb7f18ea0e545f65393a72630baa1bc15d286d515637c8fd2a8a7197c24e52e3a5c62d6aa28c3a31681513e672856b196d51367f79138a86b50d47af539da73a2d8a8f2cac923ca2a82993d32716f94e4e9c98b3a8e571e94395544b873a30ea980d3012871512632f849aa88f18a4a22c6ff1eee46f29edd3db01b547268e487f0a50f1894188928723791e062e184ed0e361f443c0918b0a0a0daaa21c09f034551062b58cc6a87f15ac5a5543da05e46f2a1dc62325114b9e97394398b861912a1ad435237950de0a78538a86b1dd43ed543382f60ef2119c5c90dd608cc2f44fbb82f63eeaa18c215285f184489c4f47a1d610ca744c4071e923d1c23e8e88a43b0c0c90e542d91920e74452542b81ae138aa14c41f1ea9509e1ce8bce945b0e9c5165425853244c29b2c4f126c9461e18591ed230e1a7aa11c3512235508627886d4a83f11842028494a83b0c3434c541b85fa0f92644c5711911506659d8571169150562b5856d16612cce59f85711665322ea0a8c8aa82f1b9c38354158ad615b46404c8b995a15c4645541389de4f4aa08c7e30bd1503e1ca8c4ca81b077c89f540b833a068407980a8a10f006c8435391a8160e749c8540b941e0e9c57d54098dc21b745d94caf8aa632baa03c54d17a150165dc839714d9500e1d28399145d50061cc8a32a7ff154c61a53fda7fa2d8c2a68b48a7fb154c2a88b3ea7f715445d753f9a7ee4f769ee8395072e29629fbc3a3074a0e6451553ef87460e9452553eba7de15342a993eaa7e70d741dd53efa7e615449f753f583be06748b88166a7e732642a58caca7e3019c0328168a7df150c66753ed873222929f5c54719412f8636d86e10dba2f829f4c5c90c894f9e30482410d1949862659260a6e74dcc596516585f203d41a05155a2ca45529f2c62d16ed256e4ad8b2ea7c70ef41df808506b90d7e0418085077d0d761ae835f00654f86041808103413eee1df80851f754aa69548710a7bf13347b453dd94760e845ce4fbb9f760c041df53db83c60fa29ecc6f720814f5e30a8696a7ab4e741cc83a317254f4e30493d1897a10aa9e7c1c507c14f369e68ca88f7f1efc3fa53cba79615ac9e6c56f13a94f2e654857313c94f2691891dd1ed14f1620f921aa55b170493a87d10fae3dac3e6880d262e486c286932e99ef18b43138cf6a5374a6c95653c3809e02929dcc5c919e91af635e836aa76f1bdc2e786d4a73b4e7462c53a1809e03d40525387874e2862960d2c1165d4e161cc83a514694dee7bb86fea593115422784431e814aee36883baa3cb0e5455749a99352309c2ba89ae935315b42b789a89fcf47947f39196a5671b34304522f86ae0f0a890d1e50c1e44828e9c215042628128b4c3f326190dee121837a937b28741cf8b0492b70e9c513492981e602922afc3a314a1029e4ad80a70cbe19844de93a123a6029c330865f137a256c2af89d925920f5c49447e98a26399a2afc55f014e256c2ba865f1901157e8e9895b014e197c91786610e024aec2ba938727160854959846122d2157c14c8c7b2232183c3f487cf22714aee330865f0aea2b328e9c0a70cc2197c4de895b166215d44b949c58ae227224adc0a70cbe19844de895b0ae627062b889c492b715c44ad92bb014e198432f89bd0ae6197c9c389c908c21c04330922f0cbe4dec32f89c1042a170c4e191d30fd21f3c2ed860f13914dee2af9384a60b13b438d495b814e198432f89bd0ae2197c330857312b54aee05386610cbe26f495d52f18036412a95dc5710cbe15cc4b8455f8dee021c91091690abe4aec104937f00654ade2bc8706937b26f495b52df82fe24242b140a7a60a029a901c56b1319479e1d1899491f720343f185e691e708cc76a483b96d618445b940a79076029c47988fb25e224a64ec89ab074a4f1c4a248fb9076029c47983a3072a27647658bb891e725cc436c17b26f50aae2e492f8814f20ec1558469014e4f1426c85b50a7e16e404384611252479c43688f3042a4ee447d9203187523ce26c85b911e6480c61b486d89b216e44369203157d479e26c85b910fe480c58f492992524b7c9e183a3196e08548f34929a7922a5c5a28b4116920e7457f93b70c1647b440387d30fce24a48f28211168618d450b53c996960e8c66653c5814e20ec9e2856f195a1c0c36093a707322eba9e3c33707c94f1641d93c0a7870e8c56f53c18ade2cfa9dfc56f195d4eee17e86b4a72f0d5c420c6f7071d20ee2b982ab014e20ec9cb92f1108225fc4b3821513fa4ee626c846123cf170c8f35397907615cc97888738ad627a2420d2f113e120ee2b982ab08d2021c9dc883b10e613642dc92f110820e8c90189b490e74bc42b589e490774ee42b982ab08d2029c04393bb277e4bc441d85c309b211849cb8873042a479e8f38928907713642dc89b11076480a9dfd3b90ae6029c97893970ad60e644c653bb87464ee62b993b925e225ea9dcc573277211849dd53bd8ad625d29ddd1e9273d4ee69788976a74f4e9c8b453b787ae1ad417e869101fe1bdc19e8243254d24a62e1918b0bb61014305849d0d6a0224182864312520b329dac4ef27671be40a38536a4071c0c90186c703b64eb406d53b189b2) (ReplayFast.packedGroup 6 0x23bcaa8812d1069554648e8021002a221c09983a303be2322aa7c91d074a0e7c44388a51f96551aaa6d439041a0a64171554b860a0f92aa4d11b2a8f23bc41ac5731069532e30294caaa8b3f1c11551298dc644a2838c38120e1440605191008123038c04851eb8cb647aa885c1ab221542f617e90bca48b039492247ab80be1eaaaa0c37d25053b7617887390e3a3b72a9fc1a929f550a63b18727258f01bc002823688ef13643338476865f0cbc18f80da9eb715c45da48ab843e0dba454c555235d1b667ad954128521b6445588a9258d50a636c910907c54b1e377871107c61a142c790889eb72e645f2954109824b1c1d38b09146e50a429f8555176a2f0436f95452a7e2f8c406866f09b21ebc5ee8ba70c36101c7ad542997ca550436c91af09822f042a5954517c619bc3538bdd2322186ca1455458dbe18b42a586ff101a1c7c7b48aad043e53044c8441180ae1042aa1c14d06aa0dc2aa0c6d92a6554fe37f8fd10c5a2f743378be2aa7b040481e46d9a41222ac45486d917c654be0ec81eb0d451b6636c86f117ca54f45cc86ef17ba1854a9788070fa61b341d18b0906de083493a8bd4aa5f54bc37f553d83ce26464c8857317691a8e33a86a2aa77087c7d0553988d21582878d0f10ac954de38883e707ca465617e9194aa6b07bc1f455338b0616e2a98c32307c554be5da8545178132a62a885531951205640a91ecaa5b014c02b819aaa570314063868caa53035406b868caa4f0204043849aaa4b020c0438566a9e7494c71d94f31c9123a6a6688e8aa47020c04380c91fca4732a90c141071d547e47183951161547613e838eaa370c941818294aa3303c4054550982c2068a78fc1e7227d3b16a848c3e9d873b0c78f83df1d89545e9ea9322aa2b0e741d18b0ea9271b6ca4946038c061b52a89c1e7034554460af8294a20f15842b391070382036aa87c6f70c11501e0a2816aa7f74feca03550d8cce19cc15e54f5a9ea31d20bbc03302ee4f8aa85c4f10805508637c942099af4a4466b55098a8631329c7d38f16754e269c48b1ca9cb53949b554ff869e41627e6c29f05913ace2a88eb29dbf15fc498445f8982117a73bc17b033d016e095805a9cdf39bc7818e77058e3b5a76cc08729fd39fe0968fcc9cf315ac5374e719ce23c1473f82c51dbd39c673882c1058e39e2738ce7105863b62551c3c9078e2a8aa83cabf0ad62b0aa82c4b10b3d504e3659412a94305e4a5042b985f20ae28fec4ef23f9540e17c82b4a857030ca15505f81aa417aa80c1fd057553fe1f98032a9fb154c2a88c02a9f7042409c54f9897a14f29fdc55327f5524e9489492a9ef12ec21654d9a9b22bdaa7acc23078a2fb2794ca2f0ad628ca792c46d092928f61d3839d147938a67148f2508763ca2a79c4391c8105d60ba8562a9e31bdca6686d4a94b52b4a5254eba9d630faa77c7dd0c8953b61f894d4945328fc5148a2aa9d715ac62c54e9a1ea058aa73ca7307423132a72c56b26a5538e9c38b2129c30e945265353a7de4d4c58f54df987e0f1c60554dd878e31baa6dcb1b053e2de2a6ccd09053e308a474c6f911d1535e32b866d056904a60948032a9ab0d4c1aa8032a99b0d64a66501b80a6406aa69cae90a9a2b7aa68c1c302d5533e06280c70d2153361ad80329e5712c42714df59bea144c7214ea59d4a144c7954a3f87920f2c51f54cb86060922001c06100054e1e1d19386a94b2fec1e58b9ca6d74daca52535182ea07440ce495b92b64d4454883a118e952e69fe83a3297532bea5c8551195d53260a393b30a7613c421654c7a95e30faa62c0a30931530e0a38388a98304b41ba54bf8da60e2a5c1c3c707922e0aa5ed3fd29760e8c1ca9407a80e2ee2a5dd3ff187e153462c53ff8aa24ffaa5ccccd0a9a33c2a5bc1e10b7552ae99f94ab0e1152d65f086fe9d870f641ed8ec2a9670f1c1d854b197e20f2c5c754af94da0e845a454ad879252ae1e38b88a95305d42b34e2b878e0ec482b870c9c2338ac13c827504c63842a3bc6db28ed4cee0ee933aa94f29b42b88a62a6eb30bc2b88c3e92b7256c5bf4a27961e0e7c513536ba6d64dd462c54a596c6286c1d38b22a7bb0f1c8cb44c989924f72a51c097033d528627b856299af1b7466b4b1195f60f2c5885373a7224dca9eec4070a9a3d229b9d3dd26e551665968b7d062228929fbd45918814e469fb9390a91f1364a475485a90a30f2a4fc4610931527640c87d323f132762a8854b19393ace2a58c329d63121c3814def9d6637bc2208eb0a93747b437f83a327292fae36d86e117d552668b8819ca92f183c3108b70a92b05ec2b354938dc63352985d30b16f1524610a82131419523e0f085bca91b0fc4217548b8b86190aa44c6111a01521ea43839d07462c22a43d2c7165152161d18b46a907517c1b75481a31247b2a3fcc3d073a2edaa3ec571168946362bf918ca8f72bd410a8b7ca6331f4c98c543b881650eaa3cc4591a29145e37285170e0d51de37286e7178951d67f79274a8e705cc1de547189b6134c06d546f87322d6a659c56b19653f0e0fe8fc2a8db3ed489852e58ad630da96cd2d925c951ae2b58b44a8d31c7c9ef54678c4633baa32c6f50daa49ee2e6927aa76f40bc91b5045a76e00ca28bd0450a2d511e1089446a8c704d41c4546185e203bc7f1545f8436)) (q (ReplayFast.packedGroup 6 0x185c97c477981ce0bb40fb803b058209a41898779042d3e361ee82f11f1941aeab2826920d5546637c81470a71011e0239518ab13014445b5587a73e15449bd558587960d341d85583828e05a2ac0c10f0222158a7d8c60d0dc63ec2abfc4d9092955f61be957aaa7b0214180953caaf70bdc11c54bf8d9652faabcc655056d55de343868b097e1c42abac301057955ce2578430aa63090c1484a898b6a04042db4a7f81fa3dfc015801d01b654c403a461d8c3a55c2317ca85144a0854506420f841e08445b5461d8c3a18bc541861514fd18be30786211511187630e86290c5e33caab8d56f150a188c547556f8c6218ac67d556d924e21bc10a889aaacb00ecab2556b84ba50a2ab4c2090569559e2fa8248a0d741ac1895035a06a01baab2c26900dd558e381848d0d62558608184e4aabf030c06b84e4aabb0d341d9555b8382060a3b4c1f705821da2151ce591ca60a8c72b555781f60faa829c1a920a63fb2aaac07d05da0b047f14e9986fa3a62452c3811149553e10182ff048d552625a83f9086553fe113909128370d3c02a83708023002c008822ea6ef160c2b1532f8606093257ed321171a0e8c57e5321873a0e6458e52ad828e05aa8efc3030d1125d64ba8ad6a3bb5354019812706e127962e684270c1126fe379834f1f8e411c1c649758c4e2b4a4afc20d21b9243e36986cd0a6d20de36b94fe90674c648de48098d2e47742ec4483929226bc9e38949135e120c41988370cb626fc4f489e713c2188436d84cb1012552c34f48098c421fd4404890e906f27a44f389e10c42279441b866312be25d43f9954b264125d63e987e7237a50e410a829f12ea3e844ce4837a23e1992419c9e913c2189caaa86db13c208348f69445100e27943e9865b0bc210244df4483935e25242418833106e25d28ecc621081615442f08f77226d44a693a9025a3ba4c824e7c243071120de4f0821f04460834aa7883713c627a436d93c713ce506c81280c301ae139c05289cf060a555a4e7c9cf251140964f4954f2aaa409489b83e323be2032812c839106a54f4aaa9137288a201c4f287d30cf6178488a89cf880a102424e89be906f273c371954f0b8244e43e887cd0bce1f4c3f987d7101a1a5c21e932f13d120ce24189af129220cc41b89cfa78e279a4c6c80d2735243eaaa86fe906f25244f48399131a278410689cf0c421b6c41b890f0e0d273e11882432252278a487c5770712530c88189dd09f2278c37b890f071520de40c881b103a1f4c404871f0bc21bfc2248696906727a44d7820d073226341ab93c713ce0dec4f1915313ba278427cc6152559120e4d7894913d227849e389e70c4213e41828329066a20dc4c690dd12ea257c4f38833042a1f4c3b79231237a0b3420289e50112120c4df849d09ce11ac24d483793d220e441a839912ea0dbc1ba8fa106a60d54369812f133a00cc4e788330f223f749bb816f08da159a419c7f30d3113e64d789e1129227a49e389e709f220cc147955b23b22632419c9e90c421b6c4d78837129220cc11890250486278c2e091290bd21f8c3ea881d0fea4c5c8cb93d70d3206dc1789549042a43744ba502593d226341cc897506de0dd47d083530da61b344ce824f07960f8c0ad814f02ba0a5c2fc853927d63f6227cc9e9278e279c31086db204a08c411f8241131a278c1cc85c112ea17a41b787df0fc60d243e987fd101a273c2ec84f9265d4096147955d204a2632aaec9e923b30e648ec8974aab70a3c812d0250711518625281b728c1556602b90b8aaaf075c1f155558aa2273aaa8c4750ac1553e31389e8aa9b465c8179274aa9303bc2528fe2aa8f170c3eb87e52a9a176a98dd31b0c8550b602c8ed8a7db164c882537980ce4f8c0898032a58b0e549fe526b97be31a41ca8b72a4c7409c889c4af0a6541e63d084629e5707ec1234ef5810a0bfc06d4137836a41e201fc03f222604da490c0fd0b5a3caa48ec6552589246e1c788ac92330cb411648ef91de242a489c56b1069243e3698562920f05ec9bc48ef8746230a464c389113d20b62b5856f105914562768514914b0dfc77a488788763d2a42dc021002a229241ac91d106a241c464888710b61be49f6485b923a216c46488870da601a4033838f27d922960b5816903be04ca42dc91d10b6246c4778913106a241c03580670a7214f429f8577114a4cba464c85b1236247447789130dba20d4483806b00ce2324aa486d30a7214f429f85772aa222964028f6b262e229449048c98d9a5522452c6f100d6019c27788c890b7216c45248c98b2614f242dc91d2a9e216c1ce88c9227e077caa348ef906a241c48e954f10b601a403288ef123618d493182952aaa0cdca1648ef80ca1a4c06980c12a9e216caab84e7002a009420a806b00ce243c477840b1bde49ac034955b2ab2083414783050c1624749908fd90fe624843e98679273e2462aadc91d0aa223baaacd557121e182c48e95590cf224848f688070fa6178420588eeaab3555c487860b123a2464a2286e1114b489c4525557923a20d4483954f10b601ac034806700ca498c14985cb247e5554487820d123214fc45286210dc251128efc71f23bd49ae034806706fe49aaaaac06900ce1b44364838eaaa70d2c38d4835906a14242ab5551923a1bfc310890e906b019c032816b02d2) (q (ReplayFast.packedGroup 6 0x34446af917f1aa935666c78d59015e34720b2c1651b1e0e046ac540380a612620f8c0ff0d821b1435486370be614f48ca81bd27c207c2987c6d70d8e56da441c6a90c7d140e198822682cb0dfc1be8d56828b05140b295b50a06220a979c6d725e650145a452f3a8061b5c50bcaff073e285a2a6c3a5261d140e97995bf0dae4ff42a68502ab7f1b1c8a952f38d8e1b5c0ef95b6910756d40b281450dae56bc979888303be4dac2a794e691070514ad795b511054bce36b92f31679220e441854f121556f607480e71b5956ee2a98a66ab73042409d55b582ca07b40a286c70dae56d4adbd15326e556d60b281e103da051436b890b270e56620b2c53f023a05940b650a780b2429c20a55b385b2089a976c6d7167a051c57f4165823a059497655af8dae299465083a51679560e1d28a2ea5db14fc0b383e725d9140e9fd8397073229b20b2c14502ca14fc08e850320d2068c2a685bd1f0635b46e585030a7e047438086d720d24f6c31f81a30a9a16f47c186b31afe560c69c55ab831e24e22a6c6d727fa04842a6855113d1560e0c782e912714f6e36b804b045607f4113870120d23e4c17253278d6618fa7f7c32f27b520c67f785d88a030e645a041458a0205140b286c70dae20c4993807323aa4ff49f595830c6e17e480e828d28aa0fac9fd815506d235e41c08d54ab074c9c8ea8071201e372c7c284491bc14c9e29f811d0dae05a40b681bb03da07a49fe93eb2b0639b49938d2b06d2362c228959f9b96563602c900ea64f4fac03586370852036c19183e4a58b0a341f548318a0220c496283e69063140429f811d0d821b14ad2816902da20c40f693eb2b0614cc736958ca58b14fc36086c503da055429c93ea8a03567c0389327201e4b14280853f0d821b14976853919414b1629f86c10d8a4b142a892ed0a714c9eacf807300ca05140b2853f023a1b0436387010dae4c9c6e58503086e1124976934d1baa37840b3838f1f0a12bc27281d9047e549ca385327ab3e01cc36b901d050a0a34ad5932706d22c7c2a88b2cab571b0436386d71afe140c976838f26994c9ead58369264d56ae36386d728aa56ac281934cab571b5c6c88da706d24d341ef85511ada2c340aa83811ab5568e22884571b89567e29f811d02d21404976551b8e4601ba993c6d7258a2d5a976c6d7269a051c9628ca0a4c7123c207511d82422cea889c6d716d604844f85043836653ea4eec6d7264d243636b92ed16d5242e36b92629063568c41847ff8056567a0a2c14511fa05140b2890d0a7e1b04362890b2b461ffc4ee8d6501b6410c29b85b70b6a0554353951a9acb07642c585b693bb161c26b85b48fff14fc3638083010a005c01589dd082a372c6b28da31b7e140c1d787fea08705142bf890b828a14fc08e86d720864b148e88b571216444c0f0819d0b6e16f40e0911ca58b3acc36b83a30aa22cf2821c6d720864b1499ec55126794b162808ca0a0871b043639042910b0e8c44252bd8afe45c2931cb572227328409089de828b0594486853f023a1b0436293eb2b4605144ee91130a6e14e425d81672b4e036c9e386c10d8e1b5c181838b2979444e88993c72975444e9f5814727f61b5c9624c9993d2048465649dd8d821b1401580cd257a14e40a38e6c828b4fac486853f023a1b144ee913f1aee52eca928c99028a568cacd911301b532661928db307ba36fa4eec2512b4e1ee4acd89dd2a36055418083031ac6368c6cc90e71b7d2776ad395a30d821b1493180da921b14fc48684df13b9243648680730a7e047436b93eb2b0652f2486c1e9227d059664c890d0dfa0592889d5a30d821b14ad69112ab371c049dd95a30d821b147ce80db097a14ca0a2c1452b4e059a0b2d5ab0c16110c22a845b089e56c429f959b2b5e0592ad8cdc51a4a373c026900e82cb474429f811d02ca56cc89f95b102cd56ce36b86c10d8e05541c693c7297956c636b814729790596ad181651a3e34842578f890ce6036aad7c0731a3e349426e840eab37566c03984df1a49566e8e895a30e0256bcacd85b4ab5f1b0436284d9081e347cad781550b6214daad7c57f0b6d56b606b870109623e72ad5d5ab0a0256a2ad5c5010c4e18b465a55a9996e188c66455a78d821b140de81bb0a6d56960ef816c82cb1b0436281450a6e06f40b251d1823a1b5c9f091d11209568e36086c500ce01ac29c559f8e02005c0438499082d243608e86d70dfa2d5c6508121121a277aacec325047e0a52486c90b19a2243429f93eb03c2184431185b70b7a067466a8cdb038219cc88e4c99ab3a140c64c559d99321544ace853f19321b5c512812112a204742a68a7b03c2567aacec62b2b39568638093bb0ce24ceaacfc1a320d205b2acec53f1932047436b85510a9a116c9478b6b19ca33ec09089f103c2068c2de906909b2103c68f559b8b163e7264ccc990c5618cc65b4c9994d2189c53649dd83d616f2476c6c52a49220e36b89dd169a048464c48318dae23b441881211105566636b8c33164204844d643b786960a7c1db543da87a1c22acbc2af056608a2954c1bd03724aa2acac32b05d1551e1829546a86b0a7ca1a5593848e08141b755918a3a3e7a93ec56724fa1582474c8e9006547d68fa958f87ce56361f29195897e465295cc47125711676378859d0e21562e0e083bca5f3) (ReplayFast.packedGroup 6 0x355c0f887010d6a17740a28b2b06d245546f28161292d455638086b516560da436086c52b5245540b081551bba36bc29c8d870d2a012c67d900f260d45561b487010d6a455422c8d8522ff114c22c84471b8a56346e75155ab52349468d8d150d2a33ec205843f1a3e56346904b2b8dae45fa3ffcb2b0aaa133459145dd8bba1b5ca7387ff16421b1c8a986d7164a189c58f8b1d95f61b8458e4e898aee3db24c6cb1f0ad62c8a3ffc5dd29ce07c40a286d7073a263434987ff0c162d549a68b0116b215542b58b0296b31b5c6ee8daf099a0f647ec932321b654525aac63f0c6e56e40ab8ddd1b5e03bc74447ff931a1a4c1ce83a70bba07c40a286c10d8e1b5c5ac938716021ffc6f2815716aa0e3a5acc1450dae2d648aa862d1bca3784970c555099a2c0a8aac6c10d8e2d547e94b598d261b5c8aa8de51bc213342aa8a1a96ab0514121940516a926361d385dd03e2051438086d7131a1ad45b48a230c4e2d566f28161292e083414b498d873a17740a286d70c1626349c38b01167a2d3c5aa863516a21b742e0958725c22d4c3348b58931b0e742ee86c10d8e1b5c4c68b0b23e356bc7e9498da9ce56dc305839d0bba051436b86c50c6a56fc9a68b05160e1b742e091ff2b0e201c4068b090fa61f8c33491f10bce17a4a8a898d15f9567e68a95bd1a2a567c6aa55b78d821b1c36b93730c7617d47e945ddab6e0e8ca7381f10e02177430586b52b83189c63045dd87460e64a7386c72b82570cadb83a306d2539c0f88145023a1c0409088290bba56fc6ac88ef2b32312c0ee81d10d6a18d43518c47189e170497045dd87460e6438086d726e62e6c20586b50c6a17745cb4829a7c220a2ae2c4411b01570e1d1839929ce1b1cae155b787460e64a7386c72b6e570e6229153172956de1d1839929ce1b1cadb95c19866454c5c755b7828a0da431086930ad61414ae08ddd1bca361c6e3863f00b2403c14595b6ab830e8c1cc836929ce1b5c0ab8161292e56e45c885552a2d56e636086c72b5e0e3aadbcdd10882349aadac6692b0e2ca2970c6dd0d821b1c8f6880d0fc60e2c11885e8963b561c594856b164615c487b8471163926369708577228d17762e085dd0fae2632ad7c63f2b43090c31b54e783e20f92a70c4cd16a93a262f182510d821b1c1bb82431b2e0e3c177823902aa3ffc69387232181251e0f685568fff1b5c5a7862116a9140e7bb927483e305140f885030ffe0da44a3815706ee05947ed8d5506fe35f24a3ce89028a07c44a385030ffe0da436086c702ae0584a4b95a129c20e3c45694e6a9c31b1ca7055a19a2a36146aa827901d2567e86081091fe604eaa73d1d117b22ee4308862302422f7c5f495a1132953868a98fdaa92f37846c58d2b22c71104226959f1ba9410e2208dd49d1305140f885030ffe058428183a5073205140f887ff1d12378469580e921821c8c39e95b902ae358a744c503074a0e8c1cc814503e2251c3ff83691d12410c13d8d151b0a03a486087230e7a56e40ab8d54a0871b0436386270c5a3f4c5eb833717293a26363862722a628d23ffc3691bca37746c38f9308b2349a281c94703e205148b185030ffd21f6a4b8b670c2a2da23ffd5a71bca03fc36b87ff0c4e566c3168b688fff1c0436b8081010e1ffca9388811d1221f2281c6c52a4a458c0a281f1128e140c07f86c10d8e1c0436b9043280a189c3168b6927760cdc3388b25212a0e741c68b04a80b1b5c90fc6270c362d9a821c1f11bc205144a3850304a2055c0b09042a2c705140f889470dae458c8bfcb7d22fe487c6f084cd0aaa2d8a90fc6d70c462daa8bfc6d716d6188c6f25163a3a2251c0f880ff22c6569cacd51638dae251c5a48d8f8aaa283e2b58b628a0703fc36b850323a228945b58a0f02c218ac6f08d2b04da09842208d8b1b3237540fd94ca941f1b5c6f295a72b36458a281c0ff0dae140c6f295a7261e458c421959a8a071b1c36b95b702c215540ab86c70dae454c9798503073e059450e82fb048e189c205801b006210546e545038dae283c5818b050c52378469584cd04da2c2c2818d8a928f07c40a286c10d8e1b5c4a38b4f16ae363c50c8629073e379458081570719363e128894703e2363c0ab816122fe3784821cd631a5600e4074806f0e461cf48218dbea2ff1b5c5ab8627169d363e36b8b57169e05143138de4928f251c6abcca1121607842b58cce928f251c1b481451b1e355a7fac56b1885363e36086c7071a0e2c0ab827b1b0d251ead78d590242363c1d281df128d363e0ef890a9ab3539c1d194e083e307c40a286c10d8e1b5c6ac815702aa06ec6ee8d271b1e0da46c382891fea05341c582fb243e40362208dd09b1f36f436086c70dae363c580838b05060bec50c826d1b0e487c0fd822b1ba2016421d8dc69b1f1b5c5ab839f06fa28641418d969ab31b0436386d7071a35645ab8b01073e05941418a189ab31b1c360838d1aae2f140b28397050629ca6abc39907462eb45c8812103be262a0f8c88305060a241468251028a07c46ee8d971a4e361c074906f0e463ffcaa08dbc83e3220c1418289051a09440ab816503e20f5c19b86370bc635648bf8d8f1af240346ab4d8f85ee363a8bfc0b70366363c6ab41f191060a0c0ab86c728aa155408e86d7258607c26c7c2390ec63ffc7d18723242e))))) (q (q (q (ReplayFast.packedGroup 6 0x21c605783e6867b1b6c940403f823a41fc19e8871007e24f458e8a3290e341fc18287ff227e15ac5e4943b179d0cf683f811d10e21ffc19e48718dae00fc9b94719808604241d283a3015e04741f5871927de293409088710346250238cc0af023a0fac0218109074605141b483990e3256640d18c330242047c0918c45074a189c205890d13ba372c6b68da701d6371c14585571a3e168481a81ce93bb068c02886d7081e10548b38031257d24366bd8d671b0e36146bf80ef0aae014c80785a11b02414c2208d5502b2345238cc3eb0e0241fc486871913ba1ad46c58d7b1b0a1a54ae0490d8dae4d3419ec56b172504260578109067a0fac626907f29d521c636b887126e50cf6084804306d202bc19e8ca1187e243448dc03f25e5243683f8cad227e3324ad4890b899a37841448d84867b042402180af0242283c19e891b023a0a1c0b1816d051209ec36186c10d8e1b5c83f8fd30a4a1484304890b03460b6402892bf0062105464c89e9121a44fc9278cfa93d3102c8bf92411c6d242e88989e913ee1844967433d80860da40a28d87141e09440908123021202bc08e8afb033a242c19e8b2295f736146b380ed04a22bec1bb83ab0f121d4c2b581ce95f72c8c5e2917115f52c8e6b3825120fe18a457d81590a4234546c481ad20c12bee0b18d5505020e046bc4a0f808604841b480af028a04745078afb20fe2c8c1cb8995163a2f42591d07f12a229ec58ec1a3163a359c6c38d850b4e36248348b54963b1b5cad94afb94e60e5c5e24a0f8212010c1b480af007e246e1f38c4c807f0ddc08e814702c603ec9ed807520d2359c6c28d55009a34cc6bf8481007d21c60a3906902c50426057804302120da46b383db1af9042608480af023a010c1d088710d821b1c4ee8a7304f60e2a19ec11d12161ffc4a8410990e2010c1d08369015e042448d8145067a04744ee8ca119a2242c53981a30816014450781dd08822bec1ef8d6d201e35ba57dcda7201e36a2507c6c10d8e0564a8e49dd8d821b1c7e9814702c609f49ed491b9af60f7c6b3487180860e541eb80af0dae2f149a6907f0c5315ac5e840438dae010c5ab80af0dae41fc31447ff8d821b1c7e981470502058a314cb630dae17762b58b48867b36bc1ef8d72808702bc021833d0dae0fac59085dd0c520f7c6b546298dae0fac59085dd1b490cf6057804307d6047438086d7067a2c941d3839d0212287458281470e32059c35a855516d213345ad433d815e010c0a2862707d6047438086d7067a4dcc0a3816327b641a4adb8d8b03460ba46a295ab1aed0cf61f587010dae0cf435a8db31aee37846f283df0ffd0cf61f586d70e324d343148b1d067a0422314c3eb0dae4d3431a862915f62c9c37085c110e256d459748718dc247b47ec880d06fa5042314c3eb0bba3f6431447198d821b1c7e98147050a058a314c39d0dae4d3458395150dba19a4ac38b08867b0e7436b833d16160e7436b92e116b10cf636086c723e104266b883df1b59010e057811d0dae18a41eb839d008605b40b192ed021215540a3856b26450426314839d0dae2c045a780af023a010c0b683d7074e0cf436086c70aae189c2dc838b04860a0c8b78c9880870f5c1d3839d067a051436086c70dae01c41408287051a010c7e9838f141e2d3a021c39d07ae051436b934d160a21d44388627081637946cc8d771b16372c0ac81f5008610546b183ed02121c64a9f433d823a1b0436386d714324dcc9a98a1d1fa6051c17d816301f641a403a833d009a102c15f8d5b1ada444469c4629815e1b5c4ee85b91656246c1f38b251646363c50993730c52355c9674d8f8b721b5c5918b25051a363a821c6c10d8a53e26c7c627259d35a64b8857112e5355e36086c70d8a3f4c8ae85f90c752cae05789dd0b7204740b681630aae051c5954c999a56410c6f04b2b8dae1b141f38b25163e2bec31386e10ae2561c9909147165127760578145023a2774595816d16ab14840b14b2b8d8e1b5c1f39153164a4dcc57d8281051a0594507c62702b237924eec0af12371b5c1f38b208bbb0f6c1ec8d6883e3169c0d681cc83bb344c1ef8d1a815f07746ab8b2b0bba07c40a28a0f015e33240908a0103be31cc5aa89dc815f05140f885dd1656355c0ee8a0f06d2246c0b081570aaa2d5431b863f0bc602bc64c81df099a4f5264cc4cd193102be6928d851abe09fc0578d94923705140f885dd1656355c50783690d8e361c48d83e522a636f49878b9d06fa09fc6cb491b828a07c448d47efa0ba1fba507c6d71b1e1b5c5a481ed141d07760f883e5028a07c42ee8d5703ba1b5c6c7cb2d1692363c48dcdaf07b236f20eec5dd03ba355c8aa89d9123607b48e8c56f1959246e1b48d57165617740f886c10d8e1b5c61f934d072a0e8448d94aea2ab1b1c36b81df22a64d320eecd570bba1b1c09081dd13e2077c8a9890c83bb04841b487011aae2cac30585dd0d8a15ac28285e10fa21f740ee948b08c243dc64589e9093206542b341dd82420da40f88d57165617748e886c10d8e07741f289b9072a0e844ca895112373f4c0a3827f050a567a0eec1df03ba0e5446f915518dd07760ee86c10d8e4c1c9c3933b212a01a448d53878d8e19b4181945517c94c1e362866b097a12fc8ae8be49aaf17746ab51558cda19ac99d4b2b8bba) (ReplayFast.packedGroup 6 0x146c36a452b8a562a9455983cb159514ae5518ab1078a2aea293c5270a563efa6b5cd6b04993696a5294f49b1f0e745ed4d7d9b0a35fc2408d329ae703940e34d6b8d120a5a6b3cc3f13720484596414b82961be429b4d578c0a46426aac6d703f608aa622d00d1bb930461d18c8a9807051c2ab455f8abe28725e7c04f02652d6602b813296571d6c17349e9ab8a36121c7c1f521d10c86354832086671b1c1c74321865a0ccc4f48bcf06421aac6f08dc51b9e111c6928ac1809a01d2190c6ab1582004c5ac8bcf13d20ccc19086611a4a37148bf840f16aa0b9c5958498979f2f3c2298ac193d22b025e7c9e9158210e44f48bcf0d56373a5e7c9e916b21aac6924b5993d20cb41998075009a2d643558dc496b30cb44f4833300ea2b0400d86c10d8e1b5c198844f0d563774a658159071e4dca560c6ab1bc127a61968333098227a42258435089a37546958075009200746a9803f0a124f424f4c32d13d241a45608b551b96116468f4b5580a6403a560c4c11427326421f84591a4127a633084c10d8e1b5c19683330642284c20789e909320b9c32a922d07e612e4840841500362b0415e4b2b8caa1b1c36b806b097a0fc480780db21be006ca868ac1ab16029a509c6d71b9634e422c84551a3e371c9ed807502c235fc0248d6d04de068c6a58369031e24ea4f4c40f00b223c24ecc9d91daa09e470149d984da09bc70d493783b216ea49ac1d90b6d24ce2b5856f128924be38a80da924b2eec60683c5188124666088bc7078a313a48bca1323a6294247cc441086a38f2478c41507e61262473c44b1ea1238e00d889580621052440c5730aea31ea426c3a3109920be417888090df0cdc14b401380262254435c82b107304b49f0429d90ce0e8c43540138106004c0408017004e239c0cf81328027239c013801702660a740f081df10de004c466856b105d0a7647881e103be20e414e88e3002523c64738027002e04ca473c89527c220aa471c8e3119b0e8c46648e38ada15ac47348bb810e021485948958026189c31689249073004c8df87150cde186c47c856b122d20be1d188c0905720ac2b985750ade239c8df88f0905720bc2b8856b105646fc41c486f802618b444a475b802e00a448c822a8027004c48f4715819a548a14ec8890ad6220214dc5711209007e32e90c88027004c066802b0856020c76f401393b224bc305801300da007c3ad8ac112560204042829b043e0b84493832d13d10a6e73688b11176017406580bf010e02040428083108621bc47183c5126624d41a1830d1d7a3c0c78c8e7d1e363a8c14e829b094e0fbc06f80370e2924ce333866f126624dc14f958515f7415c99f4ac1925622ec1a782431156543c14a829310de16fc2e58305041a24cc4eecfcd053e53bc3b6475b95f6004c00f806d0c162b044ee832d124e1d6c591c2430529277657d8013003e01b400b80290c162774121822d05252b06560893495f72c8c44d421384262122560c623124d084e2b98904830f182c2239266803f004c13c88648027004c00f89270c16184449781870c4624d4042866711620204421866f11c624dc1e48213050209f41708e6f10dd084e37389330b86084c45d933f069a20648ed87fc830f061c4324a0f8d9a3c42109c08501060f0c92a92b2830f22c4421839b11c5007e00982130c16249c0858187126a183449786f70486007a0c3c927030e199c3ad41878026084c0858937019a032c04280831266283c91788bb078e2b040c382430d21061e040808307123f2c424815502a2061a560c083010a48bc45d8081002e00a4560822d050e3aea560c081010a2b0419682e095830214437956d053e3b5a507c0130426042c06680cb002e00a430588e3066e4704507822d2a621a42507c8e30026042c89f815b1f8d1d6e308892e8427249c4ec8a0f125d042e05f90d48027004c4ee4077819a032c04380852389007e06680cb21fd004e5608937003e018c0658087010201dc04280290106182c109889b254222ec57d88b11cda0f2c6f68deb1c6237e470e810b07020fbc709824704a22cac703804103ee0b14009875b042d2cae0428e1d010237ac13d821f1c460b0c4374afb8c16249c37b8b1d15f5084e4938017010a00a4041836316461bdc9178b1d1176219411582131c0e37dc1d78e049647210ca8f4b1d84861824368838a95f718ac4324ac1941e249a495c085010624aa00fc0831bf6021470f801f0056005c71793e3075e22ea507c66f13d3188c49a49dd925e27663088926935700ac00b8416933b087ca60499b935626742b5899a935715bc2b98c02923700bc27a890d8ace556c2b0490b9376465c4d948ef92de26dc8db894090e730d42b789aa90e34dec8fc48298c4e561a310c6210db61bfca40954710191ffe43989d88ee315bc2b589d08e33127424c840508c223da084c4690b021582057c21f05c5010e7d0915f00aa565a01fc11d0dae02bc021836902120e641d18719007e1dc448d87ff10522edc89f934c90531ffc5d8862120fe1ffc4858bae8ee30f9c619403f8e320c140218109074a0e8c1cc8369015e051408e8121007e21c441488ef1ab23114acc81a3033a022407a890d18960cb456082cd0ee21f3c7fa8c450e0216e40e08f9d0c16102c918490d8c4215ac2828c430bc254cc3eb880d2935)) (q (ReplayFast.packedGroup 6 0x39641bf83d90fd23eac7324391862a396c2888e69002603e40328303097a036c0dc917d06fe1f2a18ace7d0a2239a418a844f1cb90c562888e69062a115473143158a2239a418a84431cbd0c560aa8e4d0722094472a85111cd2004c18a8f8924f2395c2f185090dfa1dfc8bc8e59034a49343fd46fd83f20bbc2888e6904be05547268381046a1d8c3c58e5b07b23eaa2bec161088639921c8c1611caa0e442888e651cd2396c1be82630dfa28ea288c57d1cbe396c2888e5921c6058475e457d81f215f472a828522ba3b5600e80748afb03e480e8e531cb615f4128828d1cb20df4aa083d90ec63e8c3c5816102aa39947268e5b03660eac2a5813c8afb03e403a801d24ed14462888e550afa3b5284ad2991ca53ef62fa8e689e3342d409e4e03922a39823f4c1b305e20f640b08de901ce1d941398e55203e1e7c38e83d5079e0c4c18d8705075a0afc3498f791cae01f4389849f060618143474315897a03e403280850602396c06d909505ee06940de81b91c9a399c1c1917d0f961d143cf871d1fd64a6472981fd0fd2396412d83d904720f541e785e30e0a0eb434782b50d260afc18a47e9850e0b3c0eb8fbc8f9743b473e457d81f2407472982512a8240dc3bd87630f963e8c1468e5907b20df417b857d1cae02141808e0301ae06e40dd87e92382393a701c301010a03e4032953d1cc63c6406d457d81f2407472982c1062a0c4c34980ad016203bc7018e630966139c7cc85a10afa399a933c3af02e148ae0d9805f070600248109033206e003411d4009800e0024915525580fa07e492392231ca6094412e90bb1bd149362f185091caa07e47268e5b05d606cc1c19285047548be2738e62a45b10f473251db8c0a476a912c6051cbd07de0fb82f304ae08da90cc4411cc5149e69684a1094612947308e5f1cce149caa4520f9ca23a8e7519184a3e33dbc3b391db9cbe17d48e2c4471cd1470690c8e4ca36f19542b3517f8eca39528bdc4491cc945e63b18fa3070204f28aec5f922f210b28aac06501f6036a1e9c70506ee0eb472d83db07a50ed621d8441076a397473184db081d44463d98009046943fe1d687c9830a060a1dace670f92143473281571ca202ec02e80dd08761104223841f1cba398c73481031cb2444413983df1cc2121472d83e309c24354429863507691f2605d805d01ba1f242208e63230a040c72891551cb2398403f90fe8f93399c3e485a103d639440d6857ca2ab10ec22084471cba398c73484850d4e1382889c1030f36398a888c1c500da05b406e80c7018634b472c81052222397c2929573085600bc1fd814d20b2204c1c282ef1ca9444672c805d00fe037425384471cd2432439190ff9cb643560d582f10f65432672c827301ba03144b09565006a00147298e1d244639540fd827f2a8a091a83dc07d05ea40823b0c641054502ee3b08de90176399483d84451cbd42ce18180daa0f7051c24f84310ec202ec7328de90be6417622d8e6881771d846f4849f028e02ec73184a31cbe3c3e85b879b889a397205dc7611bd202c405d849f028e050c0338d2d1026397c25584a71cce39842d6879b010e167c72a86f30ab20e1418186d501b6483c32985fd09ba55da409c3771a5a42dcab9842b1cba178c37b90eb007a0e1472a82611e1d1d860ac87608f3701b405c80bb093e051c0a183771cb64174728816d07b616b42cf870507aa1e6c3929037102541760ab8ec5888a39923b0c1551d8a398c3b08e5a9d8b051c25184a11cbe3e7c73047618ec203f40b6476182da39440a3814300ce0ddc24f8e6507b629fc72f84a709563984733808701b60c0c18082fd1caa395c72c825b0ec237da53fca7f1d663b1282bd00b22f530660348d2d2aca01bc729803503f600f4019900b1cb90c6603184a100fe03b421a843d1cba399402690e31cb23f4c81a87b30e9e1ddc50484cd07be0c6c18c825b04ce0afc72a8c191ca540d60d4900d82b2393278dc07f087e39a421a8e5d21c639647e98ea31ca203b42518063035a1ecc78d4fd385d60bb41778e571caa080c14295669e373a8c72885a7035a10d472e843f1cd2438c72c80ed1e213c6617784a300c603bc25f84b91cce398403f8ea31ca206b42d387b31e231d3c504c3df039909ae0ac8e64840f07ec72991751a5a006c0188207040a3c44101820d018e03e407e80fb1cb20b841018e57058239947318e510b5600c4696842b085a149c2fc85bb1cd209ac5044f118a4610ac06380749e0707ec13e82489daf10f47314ed581f205845608ebd9cca10dc72e4a07801a08d2288c305060617d414291a7049209348cf81611cae0d6472982e11cca05541608e4d04ce14448a98a069c07380c2888e7c8fd303e4032909501b639340de87e89d770bc472d4ea3888210f46f48e7d82c23992737d22500e939b614092f100e938c60ac8de89c4740147274e1f80fa493270ec1ab1cb5381e702837d1cb5381611c88171ffe0004a8d4e0382aa39326fdc55d1cc137e683d8e4c834f069c6fbc55d1c9d37ae382859e983309f484845f186360f7c72845ed8be217b25c2c6f30cd24e9a565cacb1c7611047a44acb886a10ec7224897912e2db2057c661065a02ba55dca6f078e2902559d2f718c52a965ed8c65078a3062551caa3172a0f2c5fb4aa387920f1c5c245238a46) (q (ReplayFast.packedGroup 6 0x12a413a8e60800b001473481491caa069406b80c305ee02c472681bf038606ec7278e671ca201ec07281f11cb21acc1ed84770e9e07342d084e688ef052472a8061034a46743d98e610956397c13ac3f924ed07c60588e4d0376394407280051cd2052472a81a501ae030c12e83dd03e207342d086a709cd07c60588e4d0376394407281bf1c9e01ec0e18e670292395417b8061034a1d3c3aa87b3285212ac2f181f11cbd02c60a48e5507060bdc0d280b10fd2394407287648163052472a87451fd609840a48e550706001473481a501aa48ec941908501ce394c72b8e59059e3ff2002c1491caa099405880e51ca206ec0dc8e4d1c9e396c1c187e921d21d147d180051fd61c9c7de85e32af508be35584e6816302c4067c4471cbd02c623b8e6100fe052472a826504ea399c05881a501ae033c0648d2d08b6399439e845320de01bc72e8e53006a001485b83f11f121bd428d85e30bf61b54117922306ba0bcc72c918f1cad1cf603f81491caa1c948cd8e5a88ef11dc2298e5c88ef121420740b18292395413280d7018602c413a8e67095612a472f8e6107f2114c48a8e5d090a50ac23b84e484eb052472a81a50386393491d8e5a83e312a470141498292069475e873d04ea39641408de921da1f2c72d8e670e4e1d5483a8e5101ca0f6c0e681f10b42398c35580d70186139a83ac1bb0a221fa213ac275200303ac073857d9ca2081c6f4427584ea0f6472d42759d7a1cf40a481a504ea1dec3be87250eaa1f2c6f4820704fa394472981cd200215f472f50019cb640348008e66a01b070c0e08e4d22fa43f2800c2071ca2169473282e1201915f62be860501ae03541278f6f806210b213ac3050afa052413a8f6f2002397c8498e53052e17e43b38e5705da41d2849c1fb230540067b78de9029209d472d82f106264004835c27f23894006182857d0292394c14b82c11cae17d43b34f6f9d7a15f40a4827501aa081c13e8e511ca6400472b82031ede397c0318e5b213e0afc15b86551cc201fc25390d49d7b05240d287230e9e1ddc3e58de9040e0a047288e5907be03ac0e685a11d79400617682c120013af613a8149050a39a41408e59040e394475e90399016396a75ec0d701861a4c34a922e8f9705243e58e69050609fc72c8e531c47039cab247cb829209d43e58e5904f6394c01d8fbd088e48923e5c57d01aa039cab284471ca6397c30286888afb0524121857d1bd21f2c13f8e6908a6397422c84471d7a398a3e5c57d1bd2052412182751ca600ec7118e59050639a47de87cb0e453ef603780e908a6111c7318f799cba3af67c48e5e8f9715f41bb873d0fd2394475e87ca8fd306ec0dc87e89c4715f46f4803b06ee09d40d280e700de1c8c3cc893f8786396a3f4ce231c990f0e07383d905e241ac1e782bf05820f0a2bec14904860ddc0d28207050209f40a18e511ca639340b3857d0e8a04f428491911cb60b8472f457d9cb2394c1bb82750f3e1c7472d857d221e4a741e1ce57075a3de20a4c3c3029237a40a187e8829305241e181bb1ca2039402e81c31cce06fc7278e5b04ea069406180d500de1c8c394872520721c7449f82472a9e07cc0fd8e571ca64a7483d82a11cb2129415f83410d56398a49fc143078505261e180d5019e0324696803b007a394c72e81fb0492091c37b83850292415a1e1d0930186006c03a83c31d7a39321e1d0931ca2396c0dc8e4f04ea035c06a80cf019208141018e5707860ebc0ec933b148615bc49f4e6f81ae030c93880748fd3030c06a8e6e8f97050c72642758fd209d43e547e984a20354123801b018601d43e542759f7a17d41228e690fd209d472c4fbd84a2030c06a91768f9703546f4915d1cd23ef48cf87ca9f7b3ef48aec2791bd1424e06a82490bea532c8498e5ea1db070c0de8e4d216b3af472850939cd2424c859c4471bd1424e73480c31582423e21c8e5ca1071c8c39e90fc9f0301ec38b4ed5859e0d0275ec1c51cfb04d40b14ac78c0a10ba515c013020612cc83e47e981f60a0417d824900ea39a40268e5d087248923e5c26d1ca507c607481f08b530f7c841441d897a0f567c3879a85c30b847318063040e39440d484a301da0f5472a837f07b616a43e590130ea610723e5c2071ca206a4031813d1fda144c003917d1cce02f404181c105e2396407d90928b53081c72880ed03521d5420ec5a903990f561bf81f504aa0bdc11a8763206e3e8c81080071fd90b861bf82071ca20f6c0d482e11caa07d412a82f7046a43a43b18e4f1f461e7409e83d50a12144c3828e67038216b4a8242e1840e39441708e5d1f06094414082851cb20f8c20e857d81d60f6c0d482bf213e1df43aa81c7839a15bc0e3441d9cd209441bf83db083a2e54311862710160eac3c5877c883b03ac128837f07b606a4121841d1cae3de41d6910f0f3a1df4927880a883b018c1609555083a2b1a170c0fd06fe081c72883db041a1f2c892857d050a423c1f18e5904ce083448b82e10bea469a3e5c2071cda39641f1826714560a142bec4391cd114461bf8e4c840f144473482070afa397a103c20704a2144473480f904de1bf685d8e52840f05541038e6709760c5403280f9037a144473480132165081e1038e4c87233b547c04207862a0e443a2878d0dfa081ca6546fd862a396c2888e690502) (ReplayFast.packedGroup 6 0x14741b0400981da00bc21685e3085613cc28481151c9a0bdc0838d2d036a1294819807b0012393c72a81190ab104ee08a8e4d020e142409d41b1822a144208bc74d0f3e1dac3a4903703f20e0c15082350612429208ac11505fa39641818e5504b6396c1808e5721a604540898e4f1cb60c0472b83af022e041c3af874702e1045e0898e4f0362396a08ace5b06ba1d2c0898e4f022e045401686530bfe395a329c1b1020e499a2ffd1b70bfd1806296842e86bb181c0898e4f03620d7472a806100f6045c08a82f7005e34b405e87e91cce194c25184a11cbe398429686012a91194e0178115022e044c72781b100f60bdc1ae8e5500c2181c05e80270042001424f80db0fd2399c3be8763005a34b47319185211203f47288e591bd20f7412e831b0d261d0472f84a71cc2194c2f1877f1cae19542ff46538d161a3c329870f0da91d0669687408fd334b42558e5f0e83180486f46078042009c00280dd01da036c2598e628bff0ef415e435d82820d722acc5ff0c0e1b521aecd2d022e045401685ef049d0bde01382eb004200141ae802d05ee1564127867b01b617d473487411cbe10fc73180fd2165156617b8d2d06b6156427b85ee8ab30bdc175802d049217ec0028281050637a473485591456398a3e5c021004e03f4845474185ee00bc30290de86bb0d7439ec4b3097a12fc25c8e631cbe399c730857d888215f2301c43f1cd10d7617b82eb0042009c016800501b60d7415e8e5705da39648aa8de923b6180a350c0cf1cd1180e345833904910d7601382eb0042001406d82f7005e00640168d2d06ba13dc2f7868b04920ce42fdcebb1cb117be2fe860285ef395417b8e5a8afb3c6c6f445598506146e22c8e68898715bc0e644779a5a113472e900b0882116422b8e5f1cd239942f785f90a4610ba1e7c06101da09841be9085206e41ec0d581b31ca239340ab836188ae399218ac4bd000a0bf48aa801700261d0473442e1802639a213ac28d264d099e17e903c82930bf48aa413d827a1aa472c413d8bc604f40a482671ca5052680e80c5233e096c72a413d9fa61a4c1038e51206a178c25180ed00c604f4729901d018a05648cf83df1c9a395418d83810ef61ddc81b9110827b3f4c18286930bc6081c72883191cc2128c076806300ca34b41068149027a395c06286a10caa533c2ac870f04120ba415b4149896e021c25180ed00c6001406d83011cb6395c1ee9554827b01f41608fe0816b081c7288065000a12ec05a801d07e20fe409e8e690e82396412c814902ce39941ef852d14fd09661f88e5d1cc645ec0f8c5f322dd04f605a83f11cba04f42258e62827b02d41fc83f10976081c7288065000a0524732813d1c9a14b453f83db1cb504f605a83f107f204f40a4c5ad124251247c240b5a9ee02d4072c6051ca902d6a7b80b50be639a205ac2071ca202d4a7b85e3097610ac284852d1c9a06a472d8383250a55ea05ac25904be394c7c98e58800b06940a48e55000a398c07682e11bd2081c72880b51cce070c0e08e4d1cb6393c8be82f7070601ec38b84c304e902d60028e6305c237a41038e510b4e129407681491caa01840d280b51c9a06fc72d8e4f05ee01ec05e875503e102d60028e63094a0b846f482071ca203b40728e5f0292395406b8e5b05ee0e0c05a85e3086224542848e6100fe4052170c0051cc6039472f80d7089a116472e8e690be63e1a13ac3db20a507c61ed81cc816b052472a80051cc603b405a81a505ee039472f83832456205c28482511cdd02d60028e6301da039472f81491caa035c03f807b016a398472783f9037e393472d922b0a1210aa076c0e901da15f2072c0051cc603940dec4411bd103960728e4d02b200149168e6281cb001473184a3029239540d281bd1ca203b407285131cce070472d8e4f22fa0bdc1c18f8081cb396c0028e63037a394425180ed088237a40728e650292395406182f724561794734901d05c2394a0dec0051cc6128c0a48e55062a06e40de8de91c9e399c72d80e90a26200a072ced7000b052472a80e51cd2098c002413d840e04d40b34005827a09d472c80051bd2052472a8f931ca6550472d413d800a37a41038e51029239540d280d71a5a1d8c7d1878b0f3a11dc72681f10702399c7f6813d020e14242898e5b0712397c17b83db079e10c47bf83a9075a00c41fd836306c2180223bce5b0a3611dc732451b800a38c223bc7630f16039473480051bd2081c72881491caa0df41ed8faa84eb00146f482071ca203ac0728e690292395412f81a501ae030c23b84e70b4209d428d8e5b07ba07343a9878906fa55f430a83aa8a37081c72880eb034a1d8c3aa8a0888ef1a4c13ac1491caa00146f480e51cd2097c1038e5101d6052472a82ef034a0f7c18d877b0efa404c81b8755039a07c473385a51cca05647268381140e3fb20f8d00d1cb503960028de9040e39440a48e551a5a07c472c82ef01d603920f8c0c301aa0a3435983411ee6557a072c1491caa11dc73380b103e201ec0038e4f037e393472d80e5070609d223bc4770386393223bc1c11c9e396c0a48e550706416c13ac74304e902c625580b11cbd09d60a48e55000a37a47b2909483e300146f48f651ca6052472a8061034a1ce47f581491caa396c1be929881cb052472a81a521ad00160028e5a8163)))) (q (q (ReplayFast.packedGroup 6 0x46742d38f1080170b8473182071ca20c6473081a71c9a002c2898e67001e01ec6fb400f821639647e981a71c9a017c1038e5103520b8473180ed09464084809800b0a26399c18c8e610aba45f487e8e5a8017081c72881a71c9a0b8473180ed021639647e984a303521eac005926d202a10d400783771cba108456085e3018a093409d400b821639647e981a71c9a0b8473184a3040e39440d480ed0f5610f473283191cc212e403e80070016395c09c84210602195480985e30d161d4c09e85a91ccd042e08582e11cc6081c7288005062a052472f83191cc1069e30581a70162398a0e3d0011411069e15182071ca2071c0d68e670a5a397c18c81a71cc1071e00281c71cb20a3408581490546081c7288e610632397c292826b1cc9052625c81488547056473282a305c23b5c72f42e18c1602c2151c00502b239941038e5100ca02d473381ad04d6398c2578a7f07be09d472c426b838e396487184491cb9071e0e3820701da13041358e5f02b202d473385bb094a081c72883df039a1d3c7e9830505461ecc1f188c685470f8c465426b887a09aa0e3c2071ca216ac13540bd897a04fc00281c7017a0b82133d16f06c1071e002813f20f906c61d6910e827f468c729803b01fe39440818e6300ba03740628e1d027e09b4734806f05061c9412491a70a4e395c83d8e5a827f040c09bc4591cc5046672681b31bf1045e22284511ef1041e7c48e5c81cb040435384b3213502c60728e591cd21a9c25984c1020e02fc06080c5230a03f47288de90232395408b8e570162387413983df200204dc72e803d12c241843938755098504de177900106ee438472981fd04e601741ef800900b23b640198e6107e201fc72f84a71c0a3f8c39c85e3057e1e7c34783d3056902c672c8e511bd2395409b8e4d05de09cc80080090161045e0728e59098239a408391851ca203f46f484b30d4e046472a81371c9a0bbc1399001001204fc1bb80b1a1ea399c05881ad022e381a09fc0e51cb209cc1ef9001210a1d8c3aa8e1d038d04de1c087f8823339641398e5107be031480085f5233e1a2c72986412aca0a8c39187670f320ddc70e893e820f396435384b3000a041c732813727e2036c0428e570232395408dc5f50c6d046612d8e650d4e04fc08d83df1ca2081c08c413f822e1dfa08dc25b05de400408d4137a0020bac18083031cb6395c72a837d07b2096c842811ba06e1dec18982c11ca63d9408ccde908a2111472e8e5f022b0fc493b41078d4e12cc2738e590b5a16cc7338e51016206b41ef81151caa041c08bc5e30c6d045672c9001000a01a418185f524023bd413f868b04a21d82083d001000a0bbc12d92551c0e395c6f480850602019406d40e59cd212cc69680e504ea17cc6f48e5f0876558c72e40e59cd212cc08191090d4e34b485184e4817b0a0c900402180ba1d9c3448e571ca601f417a803b1fbd00260048e5f017a393c01084ab094e37ec7334021822e399c0109001026e0bf472c4021822a393413381151c9a008472a8381022e399c05e8e4f036204540728e4c80430c0c08b8e67026e02f4727811b0232045472682f7020e00b469680211bd2081c72881a90bde04fc25a824e8043002472f84410041099e0d98e5a8043045c7338137017a393c0048e5f022a393402f82f7020e00bc0108027005a001473190270962394406d81a901fa37a42ae8e6100fe0fbc39987310f6a00f401d84631cba394c23c8412836301fc6fd41378042009c00280dd01da036c2588e62822f0084013800504ce396c0048e5f020e045472681b1026e404c08b8e55036a144c02f82f7206641ec72b82ff027d05c62f19238822f045c72c81151c9a06d40048e5f0a260bdc08382fd0c0e404409fc0bd1c9e00b403e807f1cae04fc7304117822a39340da80091cbe144c17b81072002045c6f482071ca24044016807d00fe395c73081710caa55d20b8c0091cbe04547268107075a396c1c1813720da443a08bd001022d04fe32a81810579045e08a8e4d05ee06d43b240118f5a004421040bd9cb604fc72c80bd1caa04547268383022d04fe05e8e55022a39340d782f7004e001417e8607027e45543b28de8827f002472f84b9097e12cc7308e670afa398a08bc117200202f472a813f0012397c08a8e4d0042009c002849f0946036c73180fd230a37a492e8e50822f02f472a81151c9a06bc17b81070602396c72b83af022e05c2133c0dd01da400473182671cb112d61bb8716827f0454726807b035e039608382f70e2d02f672d80091cbe04547268021004e001418180bd093e128c06d8e63230a03f485a40bd822a0c0c3038e4d035e01ec02f82f7020e02f47d181b11fd9002609f80e5022a39341c08008827f00bc216800906ee0454726802d01b2093c09dc3811ca9002600484bb1cce0454726849f036a12bc73180ed020e0bdc25a8e6100fe1c5a004c1151c9a0bdc0178019000a10ac21685090bc60024731813b1bd2081c3e580fd1ca201d40d4825104823c6472a413b89e63964017842b0a1210b408a8e4d020e04ec28e8e67036a04fc7d190010bc60bdcab580e4827713cc72c9001005e10b42f1842b05ee399409d8fa32ad639542fc905c89e700247318021004e00141aec10304cd0026017842b0012399c28e8e65016a115c6f442a19cce) (ReplayFast.packedGroup 6 0x393c0038377002239340d9800f001637a400480050176461472883dd1fda41543a281850f3e04ea05dc00b089a37a2058c377002239340d9800f01ba002c6f4805d0f6640843a790130162004472681b3001e03740058de900ba00240028e63230a040c7288e59200a0f748858e4f21fe35ca058c0111c9a06cc0058de906ee02c43898e58816707ec82b40b1801e03740058de900ba004472681b32042404c1bb8009000a03fc09f8e510dee401423b8e4f06ae1f247fb400d8162408438b9037001a113411d8e5d0882178c7c38e5e8163003c0818e63001637a403e81491cad008600882310711004600780110206398c05e80b0802302c40088e5f0a4a399472c80211caa0bbc0058de904ba003c06e84571cc602cc08b87550bc650a2059c0b10022397c2968e670a4a399472c800f020239440d685a5038d00460058de91cb2008472a80b10a12004473385211d890046177800b1bd2097400784ab002206b49074011801e03740058de901760042010c0b11a5a051c0108e5f0a5214c47df9182804302c40a38e59001e0374062800b1bd2008439195651ca607ec8358246804302c40a38e590a12002c6f480b31cce008417691f11cad00860058de91cb209cc72d84ab0f4e003c06e80c5001637a402e81b70f6605c401040b3801e002c0048ea321e902c600780dd018202fc0058de900120014696814d0162397c0838e59016639541c383851cb60bc41ec827318321c8c3948799076a1c7418981191ca607ec82b843b1cb9046615f83d905e20ddc00780c7018a002c6f4800505820f0c72b8e1d04060ad472883ad03d637ac1e840b38162397c0058de9016602ee09e92188167041c72c82ef001637a412e80b11cbe0024002814d01760ddc00780dd0472381422384411ffe02cc73491850e4643247284107827202c600780c7001637a40588157216e041c8898104820f0024002814d001e0374063800b1bd2040c2fd88128163003c00580b1230a05b2058c00b06c237a2007c1371cbe12f400780b11cc604dc72f800b1e1e37a2007c00f0162398c09b8e5f001637a40838e4d036a0a82083c0b11cc602f609b8e5f001637a42928360801f003c72b8085026e397c03580050e7a4aba007c0b11cc6046409b8e5f001e02f472a82ef001637a412e90011c3e178c20e40b1823204dc72f806b001e02f472a82ef001637a412e9001000a12bc058801301b60c0472b81b11c3e178c2298106836304dc72f8e5b095e00140d981b7035639347338e51216214b47cc85b10cde167a08cc00f017a39541779001001637a412e81b10232396a0d8c1371cbe002c6f48009000a02ec0a685250a5a399473384a51cc6116c0584137826e398c0058de9088e02c209ec5e5016102f618180bd1cc601a40588005002640f205ec00b1bd2146c05e81371cbd03b6176813c817b17e400284bd0169003e0058de91cb2003c734813901da395417d85f9017903b672c813900d600140f980ed1cc2021c17e80da81db03b472981bd1cae06c4731800b1bd212841e78e5a83e7396425e8138837b06c47318e59001e39a40058de9029338043cd40ed8362398c72c813900d605240058de9000a03b43918fff03ee395c25e908081db002c6f480ed20dd06c672c800f0161069e24284e483070be476a41398272397a0a4c00f001637a40a48e5f016248620a4c00f1cd2178c0a48e630d6618da0a4c4bd001637a42f183d48273003c0588e63026f002c0de40cf85fa0d1205ac06b01b600ac216400f801e002c6f4806b019d003e009800b1bd200141ae8136801704e472f800f001639a40a480b51cc5052609c8e5f0016180a09cc139001639a40a480fd1cc612f40c1842c8273002c73483151cb2052407e8e630026019400485e30c0a3954177825f02721dec81b823703e607d4729804b0066060e1f8844b1cb904e618a8e59001639a43028e5504be0bbc0a480fd1cc61a5409c4149862a396425e800f001639a400982071ca2019400280db05d60c0c1808e551cae396c12f81f90292178c11b90370ef64a7437e4149840e394472d81ab0602395c03e83151cb2002c73483031caa097c03082eb2002003c0858e630d2a202c3bd8777206e1ecc84284a1094a0e0c7308e671c9a0fe4300413d85820c5a085c0fd072102d67c1908e801f002c7348013000a003c72c806506ba0c540858e62801f081c728800b1cd2004c032800f1cc603f400280b5095e036c72d81ab07ba0c0c72a83011cae07e4175825100120df480b82351f4a393c3b181850f3a04ee0d88182816b003c73180fd200209440058e690026081c7288065000a397c05a84b301b60c0c1808e551cae396c03e81f907ba06ac91184a709563984733855d202e393a05ac0fd001639a40098065000a179472a83032079003e128800b1cd2081c72883df001e39340d4810b001639a434a9001040e394405a81cd0eae1c7481c40b5840e39442d380b4801f002c7348159001d04e680082070be1042e21f8e5e816b02d4733400f88aa3992005c2071ca2069c726805f03520b8473180ed0016094414682850516396472a8e531fa60f7c1c092990ec640dc7f58fa30eaa1dec7f681c70636001c263873880170b8473180ed040e39440d38e4d0352017c0858e591fa6002c72f85f324ee245412c8e611cce)) (q (ReplayFast.packedGroup 6 0x954aa0473d80d23bd239cc70529251cde36b92928e6713bc88347318cb2535a38bc4f528251c4e36d8cd68dfb166496f46a18c4e4d8a34fcf9f24f212620ffc05503fd1a6e02f81b30e71069e25681a68cbb1b2c9514137826e2b2c222843d086e38e209bc1370cba11442248e3e8cbb3d0422b8e36826f04dc7a14653860a130434f455b9ee63eea28bc6d30d961c442ad83bc87b70f6ca358b5e87b72de434d8b7b0db619742bb8653168a0f6c29f85af0e2615544028b5327ca0f9c7b584ed102a2ca42fd8517262e4cac09a86fc87b719741ed857f16a50f6e35083e70d422d142a284ed0d362dec32e85770ca62ca42fd8517073a04d458493e507b5145e34d8b7b0cba15dc28b46fd8712090c5b743db902a0f6c761838905063b4234dc5830cb91a267cf909c89d31c24274869a8cbb1bf43298b770cba2deca3e8b390e2e1a245a985550b6a16dc26981ed16521cc45b794c90dc64cac7d7473196522de41ce8b092766051c7b885fa8e2f194c9f28b788d13194c37e8b790e2e203438f86888e2f19745bd86e50ca62ddc2a591368e27194c5bb853f226d1c3e0f085b88cbb2de432e86fd89821a842dc465d8cba14fc3298b770aaa2d4c36f9137101a1c7c329868996ee4f9434b465d8b6e19740f68b288cbb1c443448b788ca7197432946bdaa5e4ec232ec65d27621a860f0897b0ae62d1232ec65d09b2194a344c6f325a919765bc865d0aee224444984bf0d4214fc2c18b7b1eda182c2c286b50d123e72350cb790cba15dc44888930b7a14c430586a116a616245bd8b450aa23db2350c5bd1126224432e85310c162de42bb86a11eda160c5bd46a18a962de2344cfb9067217ea33fc5c11045197632f8653a8fa2ce209bc1371ea1191654484e50b6918663b383ba8c0f0c3430a87f7262d180e02c8895045918062079403082917fe2ed878506d517ee98592dd14420e9c59445f7a5a617dc5cd83a317d117de1ca839918e517c69609456845f12cc11745d384aa0e0490b8743250516ee0d891dc8b5719fc06d45a98b2a05d22d3d31923f115f632b855986021a3a298d1950d6901f603e903a8a5316cc7f8452780ae1052119c61904650dae1a5836a8a3715bc4ae451186ae454a279d58f0e21131e2c993b489870d343fe44b58aee4c5a255c59323ed11de10694c0885b3f1c86e812f2121107610a87d30f061af42ed441381621b3c8ab43d58a925112132c3c7207d097e132825e87a7157424c43d18816102463f43cf8fee1c321e1cc0b0ad630521daccc9075f15ac677420b8dd21f0c3e6820a870f01aca764385870a0e1c5304393a1d610aa1c8c1a9215d0e1e20391a0870b102c8d04383a93a505a1b0c28104910c6e3778710863309a487c4317853e4fa218ac44d1c910446088934685ff07a47ea42f7847e530a17ac5870b7612bc29d42f38a96107c47d8fd085c3191474983b085831cdc1dd42b5869e20dc82242a38c12182c7b642a197062e42138d517273909aea528bec84cf53845a6426584c6276211bd24f046e189c30d8cf2846f493c11b8cfa84bf276413082551c1d09662c2817484771b047b94237a49e522211ac0bb0c4e4dea103c031040b0c0415a42038ba602c20fac52d220907ce01680190451044e089838c838f050c1ab838c837b19b486341b1a83643720c5c34f025e0dca0b8c055009605a20a4c34f28a904fe33182e8827b021c0348303072504ee04384b7232500360068e811ce60b0473d4139883e17aa09bcacb089a390208cc60d0b822022059c0690165045e1798e1e820f040c7cb4101869608541db829f2556062c1b540dd853e561205ed49902c502ee31385e0817319741578656816311c486c407b8ffe15cc8e8403581ee0292010c663298900462e489dc801f063c7c6400d801a3c1c1628ee0801b0b1c1618eda80170bf435583428013122445b801d2705001e331849c800b1a1c34784b90cad00060088e4d001639f400780ff1cb23aec0088e4d001e03740058de9000202e400380052309001e0088e4d001642d2002d17f000a397c0058de9094a399c3028266800b0044726800f0016128c8c290b480030044726800f01ba031c0058de900ba396c0d980011cb2040c73180051caa0e0c91d826521c239a40068e52800b0044726800b1bd2003c0008e5901fe39440028e5b01ba3f6c729803b001220440378007210500260058de91fb6394c007813f0206398c1288271209639a410285f708ed0006002800b1bd20004134825d0162394c0fd8e548003003c06e800b1bd200447268e5b0366000491d8e54800300140088e4d1cb606cc0058de900ba003c06e80010f661c8c0108e5d00f600d401d8e5303f6003c06280c1017e002c6f48009048e00cc1f8827f0d4101ee0088e4d1cb606cc0058de900ba003c06e80011fbd00860058de9007a01ea000c0051cb60044726807d0002001c72b80211ca607f4058908300f502c600780c5001637a4128825d048e395203dc00f01ba002c0378de88043396c0058de9000e004472681b3001e03741bf80ba800b396c0108e550162001472e800900fa395c101807f1cc2003c060942d1ca6001c1bb80111c9a06cc06e800b1bd201ec72c80bb9fda3fccab2407b8022003c00580ff02c50016007800b1bd2001472c8103089a398a002c0b100f6) (q (ReplayFast.packedGroup 6 0x56b26f4c01527e50cbe00a832e9ae700548ee46a3802a1a8a0bbc01502ed359600a933a8e6700543994d55802a3b62696c01529a933de00a947099e70054a664cd7802a517a63dc0152101306600a9114978f005489d4b9f802a409a5cdc01521112dee00a8fb8901f005440740db802a036a019c01500652de63f387de954b17449b247b38b06451a35ec0150b0646ec35e47a78de21e9c3d949dd8dae248a4d7c20d2379257e2e086e928e9244e282841c920f170c14f82e091bf170c14f88de920304b48b343938dae0d3c1c948bf917e46f246fc34d05c1236e4af944491af198c05182e6919f1c7caa386989187184c1088309117f2a943ed48bd802a47d245cc0152a6d22ce6e58702855f0abc95d80b8915b241ca4a48a58c023eca451c4bf1fc921fe00a84f72aa200ca43bc3a307b521a6093885090b707aca994851802a520a422c0150436517c2e88a60906b196c24c482d8b0616da094c015026204a20e7c0ff05f20d12035d1370c5a4982033c43b1df901962e492f88047277474c8e9a802b00540328015004601ac0e7401580ce008c00a8555039d005600a81cba3aa155a033c01500ce072c8a4925e80cf489c48992cd10fd019600a806700ca216a412c65b22a1073e416883483970054033806503da058a069c2531a2d034632f9150815b073c05681ca818310ec7674023802a019c03281df004501ae00a806700ca07b40b540699eee48f2012c0a3027d008e0968162802b008c9138015073a034445180250ae62092012c06700ca04b40b181e112250056011922701a2009400a88ad108a22e41e2806b018210ec20a806900ce034c753484586a2446c42285731201209e0c9937681a3019c0348389258501ae035806900ce0342069c3811de503464528ea8818301a403380651c260e046f64023804621dc034806707124d62011c0c110a2008c31f40c18046236c4d788cf043e21a410680d100ce0194413915f02c64fc44598ef10182034c41a8f9b099a15b488d8e21117a1b4414f80b111ad034e01188db0aaa230c46f88bf0dbe4762060c0d30182426a413c12d104d26bea60882690a3008c06880c100d2019442883451c212396acb913091a719848a848c986fe0df4750489f935e3be2011c8df00d6019c03288c911a6186c913889f26b221dc5bc88b3004623941e58b7b1d5e37b475486a708823aaa5bdd22726b221dc44f8b791166008c47283cb00d601a40328025002a22941c08e13087610547794023a44e227c46f88c911a64d6443b839f10a22de4459834d01a201a403380230cd2235c15e85c9015e21a414f82e106fe0df474e4b7986a22de2464c06900ce23245bd88df00d601a403286e1073e214431a860905260a542e5820d0d56233c46b87eb0c4e14fca224b7b80d2019c1c486cd26b221dc5bcd11b104f209c2b988be96ef170430685d896df078ca5143c18da613dc15983c0910f0d7c279461f910e187c3158cf4910f2a143088a8a8ec71d8c72388871ea52d7e36886cd0da648743044b538c7e18225a2c657060255a23b1d2430ec6390a49bc555126d2ce63118c20966b33dc67c86231a090ee604183b896534fac6f24aa58eea3f3252dd5710c4e4a343198a82938b07ec025827d138a01d40628f030dee02fc6aa80650bfa2a9452d48e78872239a584cf93118e0faa565cf4d1eaa10d47ac4a5b83f609f452d4aa5869e2982551c51314992a260418a6091d31be429c923f0da623a253fc30906222bd23bec6df0ef923a6a1088e8949b29fc5448c4d073e2932544c39d073629ca53fca31178a0e9c5c84a71869e0e321eac6df07a9298636a84f789ee13d40194a5194a22f6451a83a7172929465288a850736318a528c39f073a294249ec93d14c226141cf89b894c30e6c1d38994927b24f44a8839d1281296e025822a94574e3c6174a218a8a153c5384a15951e28341868a5892c309b44b04a098cfa15f2082c07303d60412503cdf51c95279610f8374934f0214958487398f6102c646480990e620244d349dd87023b4a030c05f00c23a824e2c075018a091a4d7c3811d5d260e277853692f70854aa646cfa74a15cc4e2464f8d9e193c2b3495d8072258249fc37506e2087c83490bb018639fc87d49318206139a490c4d90d6a126407a891d893249cc24a491ba6e226e247dc6f3241123e629f81669197024480c9022918f03e485d414b8b16052a099c02f003a04ca44ec62714a1224e5cf839f14b522468f3896a90e720244c148238432088401948099012208c4dd48379f5a2d62411c3cb1309205e06f91b4902b0f14aae4813a77e276a404c3c7078a265a401c8730ae615ac4d747ffa7022cd23fcca8518c60e845b547f7a7120e8c50a47e989b21ad229ad0f70afe14d23e5c57f27551f2627785350ac11ece2778593252e1bc488185368f5b2bf49c9453589de24c488185348f4f1e9c8f947ab98c222745b447a78a42440c498479f95462a923cec16f229d1e6e1e38fa68f334d6c5b447858d9a1b4c10495748efb1b8436d8bc68ed751dc3768bec8ab7428c2ad47658dca4ada3b1c43f11f11d86236891a8e2f1b3c38b4757894e48ca117c103045d1d3e168916486c30bec1b0474d85a63f0a3a5c0fb1cd9002e081800a8e93197cabf47478aaa35923a2c6f513c91d0e25c891c8e83) (ReplayFast.packedGroup 6 0xe8c5c849cb985a276c2b889ca985b15cc2ba8c8297df4e8c2b992d0930b26142b98b8e9663200c1ce8a35946a2ebc2b78988952715cc9774a3d947a224a4f0cabf17e2037461d498797de0374616497386a23e8489583ba92e34ebc5494949928a25244b8839912e525c62ba8399166125262b98571073225c24a2c945174215d44c449458ae615c44c34943928a15cc4a147718ee227846524933929224cc533433d867a08dc71b833d1da6186c31383270d422f4c646856d19be3c7c62e4bbf8dbe1b845df4ed38c360cf471b8ef11386274a71bc65f22a20cf471b921e9c7f101c4394e37873238da62ec627067a0e7462e4e378c36189c19e832717a52d9e5e9839916cd2fae9058bea8f3318b41938798830f061c9208e37089638fa75ec1c10b3d39ce1d189849caf1b6c3844c7f98fe15d44eb47738ee64fea6c7c577098252da632d42718ad271e2b98571138d25262b9856b129131861cc839d12dd27ae2b9856b13d52e562b58270912322444c24b1d97220e8c5804a358ae6480a0bec4f702fa159a19ec3270c4e18b451a8bd718c20cf437780131c0928d6337833d864e0cf4313862d17ae318419e86271ce5287636392489417152c2a88c9a8f0b363c632433d867a189c96b83270f0a3e9c7ce4785864e28d45ca83a30f0a2c1219ec627143a0cf450583271da62c743198f94963b3b4c540c39d148b15cc4d84a0b864e2ec42b58bc91eee18ce36b911b025a395ca60433d943a18cc313833d28464f1c4a5ca690ae6252a19ec6271d7a18cc9e38b1d148a282c1e5833c9417282c54080dd14893af61938bb11f3628d250ec627064e4b643138a1d281a3e047c18ebc9f030c9c7c04fab891a103a7d3ca510f0b1b5c10f953b015e1e141b74fa58aa230da7d1c55117613e761cc92ca946b0c9c3198a3498c30e746304f9ba81a23f44f04ed3873a3b4a7cac39d0ad631427c1c57312ed3e061cc8f7997623dde2b9898e9ee301548af4a1d864e18cc3138a35073228727b2c3e507ce075c5bd424983f609227a8c0c706853d0617e82949e370cac03982969e33026c24c4f11865e54d2787c05100aa068a75dcd650345191e75d93c112e50ede14f83b7240e191a783cf6b0ec93c0ea5f85609dfb0ca48144c89991232ac2b68c7e991315ac6444ef58b7205742da494594ba15d44a249438ae2250a510c0d501860d022feca210bf925062b989409de3186c44048c782d2231c0b34e7d89ba135406d4e698de6163a4e1c5711385297e1d18b42864f186c73e832714be189c7344e7d8c360c9c31389ed0ae632c262ec61b18b9337e3138cde90ef21dc633456989ee15a25a8c3a316a12dd61d18b7494ef00c400e822894bf39f419393c70d4116a62b88ca487272d6c1d28a76867713bc2d44327872639f41f2833b064e004c52f931101b5297e3388e7c913b15ac2b88a5e8bfb29942a48a668bdf050c1c445cf8e021ad21c9c5fd113a0d3c36b8e7d0dee19c41c985cf0bde091400984f50b75173e009860b2a1e173c77849218cbe2482779c6d7249251b2778c5cd0b753b6e2cf81c10acd3b5604c80da84570b8c11582e4948b189c52245fd913a1b5c1a794550bfa47f258ec6331da9227658e889d074e0e8c3138a1c9db3359409581629daf0c8482f4ed58c4e2a1a44ec633113914c69d585311cb53b4e3138c369d9f090ca614ec582ae16e275ec62716812c7673e82430dee004c3058b1d071212f40a1867301b638040398b229d7715cc9de4e7d8c4e39f2755d20518953aa637c8555028e397273ec2371cfa39ce8ea8e729d4f37eca874e7d8c5a296c1218c610026182c38b8e7d0dee090c1ad86d71cf60ad2751c1350a310d6e1ad95209cd331747e58e689d3b4c745b44e739d3a39ca750c4bf1be93a76316856b19693a6e342868301b531e62b6856b18f12d3e9748b4e9c3b1bcc70e488b911625da74cc4f522893a069a28b6c9cff1c246324e7d87462da273dc223031539ce3168ce293c31dc42b989e09cdf203c1b74e6d98ba39a61d18b669ccf1364012802122d248d2732d15f06a20dbc10d82230dae398e08881271bf1398640387e7284a50e272fc4710e91395e1aa8e568fd3197c3f44e5d8afe260a72dc4d90b79396623090f69caf07840d19249218a562402394e90b71395609681669ca7028c0cf4e518aee4ec2727c29f25cd39363c88fdc9c870ca47eb4e4182de4a047ee4773873a52ea324c3cb1fb1177e1ce8eb2857719ec33e80da84570144115420984120aea23fc5c30f261e543e787730fca177c955847f0c9138c614c80b09c430cd419180da9c3f1bbc70247dd8fa21f74a1c4e1d908a4e9a3d3c5930f4d383e18e832b01b5381e0628f948b1f163c3884e058d0622e2329c653246907460b6816903a2053205ec28b0179380e14891550525257e276895e8a2f145c94d85608783031427240ab81ea02aa00ac0150781269e00a89a6877300541dc48e9802a23a2544c0151511298600a8a6089ef005427b4887802a221a0ffc01503fd208e00a88228b5700542d545bb802a16ea279c01509e514c600a85309c0300549d4413b802a04ea088c0150221075600a81d49bf7005493d4df9802a519215ac015056906f600a81bc9bef005482b435d802a0d726fac0151fdd37b600a94f0925f00544974deb802a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18ca30fc6a10c3d1dae36f876a972f1b349044b0789b2514a49bc58b126d258601d8960930f031c4c34abd80ba3f7a179c61b05e50ad636b82b48e6f46b439b431980760c62075c0eb21a92a0622c916293c32c1c93549b786be4de23c2c78529a5261e0668dea92cb0d7c6f440658dd201923c2c5510aa62b623b4cc550ad630ea035c06b24221da23bec241063a0a3a3b4c06b133a1da47218c768ed301ac89e899d175d177e2a8854b175914c6331809b2b290f167a78f570876392a13ec2e905ce0c7415e41bf863a0a42035c30f00d64f1c03581bf0ce625ca0dfc06b0c6a0cf433781bf0c6609f429f85550efa20ac1e286ff0fd2201c3388e010bbe3db40ec8e50878b103c1e2894484fb2ebc26c865f237e14c20dfc06b0c6a19bc19e81bf0efa2cc409694c1041a4fac2ab86ff1d2e3cfc403879f0fa61784a22850528962f320dfc06b0cde18d43b48b31223604b4a60886b06aa335c3388745048209f46b28ebb033a06fc76a4769881e2e8c1ce94bb078915a62058ba0878b0cf437086ff100e1e441e2839d13c215c42b443c5867a1e141e292ff181915a64c38abc80d70c3c2b491d50ad201ac65187690ad201ac4eb94c103be04b40d18c891086279c42885cd005e484c4db8cae8b37166c4db456980d60cf45f5856918ca2e5c37f88070fa61e444b283511f42446c1068a8113dd259619e934b28fe15cc4b2812d29820784106819d237a05bc5f18c1d102a31b25cbcb9728fd2fae035833d0ee631945f590db28fe15449a586ff1dbe561c403816f17c6341c7268c1c972f15145cb4a81867a2a02651cfbb13ad27be65a857313dd3196632856b28fd2a0611a91bd0816330a035c06b061f0d3c9ec42a389de37e2035c06b067a0a8c3be830f1502508c7d0820d16161bfc8ea87711cc247649e64b0ba3aa4faa540c30f23aa1da62ab8ca9025a4fd2187ca810efa0cf4187892b06a221a488d84f503a21bfc4028baf1ed611b42b08577246d0c3e540877d04a20cf40e8830f0ed21df4585944b0816476410694c1073a329a540c77d067a328c5408b8b0dfe201c3e991d5067a200465489a1135e5302651c33d06a23e8488d820d17161bfc40387d3198246f465c857313e52a063be8b8b0f0a2a045dd882917cd2e2e2a5855119452ac62e182e0934351046764801997215ac67342a380d6094419e82a30ee647545c588010db62684187876993222ed45ea94c1041a4762187d1ed100e1f9c36d8fd929021e7c2959439061e5114186829f0ed1268619e91ed100e1b6c5858cdf2896476410694c11dbe05bc4d04801a3aa1dcc19e878515622a044008be6971747543b9855115621b6c5c58fa317022a9c5da8b8f1c0b0f1c7274b8ba8961b6c5c5839d17e22afca588e4e97170e747d24ab197760e748ea8c4090032e2c558829f1cb22002585c33d23da20147b586db073a2c2a540c33d0dc21bfc4038cdf073a31c24d0c7911fba2a044d08cdf8f221f4c9cf8cde95032a0460245df8fa61e1466085df273e2eea2efc6e10f2230343c2882919810a8e03586d70ee6177c654911b025a5304368835527c2088c66b82a303be068c657952b015132be21386f5242611b404c93e72a1644147c894e88547109c10686f5067a1c0c332921308da4f9ca85910504fe10142bb82a318b61e1411a92890dc20c345584ca9966231dc4218ca593ce237e3b088508bbf32bc2a8855329fa4fec65483cb194a237c56c406b8dde01ac1a7904080d71bbc03588431c0901ae377920900d507462a585510bbe2eb2035c06b0aae2cc488d812d27c20d540e8807326a23a6a71bcc290ada31425e4cbb10ad62f22035c06b10861a0c4db477392563992035d0db067a1dcc598812d27c2320c9f6846d17461b8437f880d00d61c7c34b84cd073a309a6b5c3510dae42e4aac822322c135a678a90771e01337e1ce89e2998f0f1c7ec4cc1998e15cc4ff4cab8fe6552c34c49ad935a30ca653cc7f067a47e443887d10f1e278c603c545135b15cc4d649a1934215cc6034c7f936a15cc61d4c7d954e15cc4aa4b0b8f3e39fa428cd2d10a1299e1cf8b0a94bb130401045018a0215aca37489d913a299c2b68a5c98972d742b58b42981b331c6068c4124b22b825e1cb370ae22d0a585d35f161521466b9802d10a126de37888b89347160c341868503a90d1e16c834692cb264c4fd8965136e49644d1486990d2457a5cbcbc3073a312a4f3c2232331278e4f08c4093a71bbc904498b931215144c549c3938615ac2b989e29387329c2b789d291032e5c44089c293ab35a42b992fc9383279c4e089d493cf15cc2ba8c7c938f271c63f454f8a9e15145a649d793ce275c2b78caa93cf15ac2b989e6991b2ec42a28bbc8ad31b7c3708bc2837f06fc0cb816282ff05fc2b44c8782fe31e42b286d32b1531e60bf856698bb0d44737915e96bf1b1c5af4c319ad60a525ffc39d25ca3142549c5930e21274654989d0977f1b745df45a998f216a46434baf97de0e744a249d1a71627425cbc88113a527e64fc857319812c1e583839926812c1e5cb83a3160d2eae49683709667505459943c5924a15c45d58c31078a2ffa5d1cc5d174615c45d74c838262088c10d8b9098bb15b42b58ba098b7316c2b58c40985b2e549a6413186de0dd40988d2c972334b4094837093b7) (ReplayFast.packedGroup 6 0xafc10e80b7048e3c0417783130ef61c943c490c107523a5c1c0814f1d71091e181824685b7039c17783130ef61c9481b92c6816f039c13983d706c60ddc7e383a9029e1e243c68eb90ef6407c05b8312830707b42ab93eb1c9207a40eb83d7030644c479f8f1517563afc16d834105f63c04130901695a315445684b99839605b4823816a970f18dc035863e96573ae458ecf01070235a2556c32301b6109411787ea9553392440b8e8e954f12bc4984a4587ce07b403d4a3786ea01240ad89fdaaae01d24f8ce0b1c1a10d4704498f931e38624cbc49718ed264e8f491bc931f385421a8e1685b70b6c8a8406780ce11342208efa80cf019c77f47639c4a10d47134187830e1d8a4c5c44d08763ada4c2c05700b20dd2000c817218200024c0d2532495255614f8ade928b15cc4f848f9a64a0faa47bc15b2361216e4fe857319891ff64c0857316951f2e4dd857318811f263e987e723f2507ca4547b99cd21a0c3428cf710b6036a303c3570ec233ca285d0591bf637b227fc6dd0dbe311a0bcd3ed252e11b40bc8032891309a455e41d188f612047464009801207444c884198a16074400484890db22f9c0f08b99067a2f5427f812d12022ed420c81a3155a3eec5e0808901a22e1c2a28be3078e47b4996880717ba1dbc03591e1146d142e0e880091eb62e9a27fc1d1290d122600481d117990dce1ec869883a31ff40048a4503a215541b98bb10ae215cc2bf90f7174a263ca5b81e1025a12240d143738ffa29140e8855521b6002419e8419128a26143e590f708c211dc28583730ae6264c4aa830d11ee13fca40437380121ff452281d1083226141d390db0a1611dc36d894521ee11b43dc8a2f0d420dca285c94521ee11b43dc857f0aaa31743e44477977615cc4cb441998ca155486d890111a615fc87b84ef26fa4cd434341d1801223e40e88f7886e700245538bbb1c0a2e020e8c373067a00243fe8a4511f211dc0e88985128a1b5c86284190ae6262c4aa8993132e0c34a40441980121ff452288f90dae25148628373067a11dc0e88985074e2eb45db8aa7177628bc186806b283a52045d987f30c0e142c20c43738012291447c8c0c83a326144a28b97181a2aa458e8373041a0744a224b1d8b061b5c0ae92090b6a1b2c75885609553160c4169533276214fc26086ff105220345db8aa714ab1c7c7b448f980121ff452286d7067a078409681a311f22ef45d88c8d0dbe15c491486ff174a201452a8f6b17b61e7c3844a55a14254ca47cca450ffa0cf423b88f8948b4b643fe8009067a170c5228555269a15c42b98afd112215fc87b87cb296e11842fb84c1263529160048b1d0dbe307247cc1e1025a53040ce820d22e223e4a224a33954e15ac55447fd80124fec6168009067a28d45e494c1041a511436e87fd0ad62e4c5e583a700d628ca3fec009171e0e9c3fe49b5874e28ca3fec009145e01aca0444778dbe29340358bbe81e30f647e64009873a03c462f8a45187600242b989b4801303c437087fd08ee30ec19e8fbb03c204b45fc81a3033a05bc0048c4909da151437f88070f22130c7ee85c118e2274c6334a4581e21da23fec39d0ff9278e04080bf0196268e1a282e48ffb03c463f839d01e211dc4ce8a5488ef521c078c39d01e10b9e042808105cd03c662a80f1184e1b845958bff08ee0e7c3fe882914891ff652590db00d6278c74989a288ef11dc5ff80f11656309c495839f21ee11b435087fc97ff200c595cc55184e03c40968bff03c22caa5ffcc272982083419e86e1297651145ff4c55984e484423b4baba1f62eaa4d7c405135d309e613839912de15cc58f4c27984e03c4370833d185a15540f091af0bee4d342f88c55266d2a4e3788a92984f03c423b8c2d0aaa1f2a449c555291d11de0788477184e224c5d78c6583c204b4595c1a30013155487b857f001252da449c39d11252926330808501022cac1724a3f873e2922449cc2708ee03c419e8bef03c22674454812d0dc2224c1cf8a512982457c51f820d287931564028f6b101a1c7ca0b8d8f0d2d309e3d686e1067a3e7499e840910e111de1ce93ff073a11da4d4c9a9184a15b461a49a98ad615c4613447798aa38dc4d486e1067a11dca224c5584e215b457e40f1873a03c2480c1e11201301e2a8854b167930062a58c0095a3152c64f4a9b8ae22b422a7ca970ad62a6a2a4c54f167a152459f4b15962615ac58a49b1817e032c1a147fd927a15cc52540f181e21ff449fc9b10ae630da3fecc5501e21b8419e893f0b860e7c37087fc927f24fc4038c070dfd24fe20c84ed13591ff66198a4b00d60bcc61c44198b861f4c3fe91bd069210622e4c5c310610b7e2b7896e81e317240f08c55025a0dc4a608e910346067478786d30da234b48b8816301e241a449f80a900d611b4084843108060b7c8a84c558dc230747ce4c518b064ec260ec829269926be10686528b931b8419e8f63073e172437f88070fa630744d745c9867a30d46218271149e13b4096837106ea01ac1a4820d18a631442e4944c935f15ac9a68c37135e0dd260ec12d073215ac58f41cf804a073c46b4a95a46a35540104917a3a6245c1088a948ca7194c0124c0da42225125f5cb930ad62e3a5d0d4811fb248dca30869693472afc61c831717e121a68dd89a28d430d4443446339f96)) (q (ReplayFast.packedGroup 6 0x53021c3c6af000d0e0e780825b1e59012e003804b0f12001c19491d713c9012e00383831612001c1c189c51f26012c4218979016e0a2c20083710da61b34696874508523e141c38915132d10a61f5815502c214e2200c00711ee0e0e00383750092056c4fe800706ea056c1f5884307060dbc0038375009234b405b874b0e8a057c0a8890f0b3645321c1c00706ea056c962436d90ae15c442c4131826208741128b90854713c420086d5092e174433241ff803a1b4436686d32a1614f42ae846d281507ce5e88ceb19e20e0c6724007a352001a0ebcaef0c462bd2083cb39182d001e8ea800722b602da003cc7701a20f940838c77154e0a8c003837506e240ac1aa8387092e0fe448a8cd70c7e075c15c400798ee041c55382a3000e24540f9902b00aa07fa151c0170102021c0ffd00f092d07ce48a8fa106de1b4c93e4007820e31dc05b86d70dea10a4213893103fe2a1c815805506da07cc85c800683e70db402a86d703e60a8a0ffc107016e1bd436b81ff06de556410d82230512148c15c41ff816e041c21389e71a59041e08380d118ed041e4218773016e14ec31e8779020e016411281870de20fac7cc8984820f210c0838c7722be18641b841078ef2210c3b9853b0c7a31dc08381ff082a203c0c38a4502ba0fac378c98f126107fe05b86f114b6092c106863d07ae29dc15f81ff1c221d8447288ab11be52d4403880d100a1f4c393871f1ed646f442e885f0fd5237e2a895ba915729b42b58a7a83ff02dc0ff9213126107fe53b902b0cc623c479241078ef20db4421812718ee02dc36b810709de07fa083d55909e21004a1b8a8307d640ac08384968ef3210c63b8fa106ea0dbc09786198ec234b229dc8430ee631dc46f837106de015431b88510ef214ec14a86190ec114ee05b86f111be0dc48a6853b07cd1de663b884311be0dbc1b8805510a202dc10d811111561b5caac8a8307ca1de40838aa891bf0d44652477398ee034405b86f50ee62c7446f837100aa2ab410081fb16a5237e3b988de963b0dbc46fc63f16bd1dce05b8c7711be086c1118aad06e234b405b87730ec12ab636b836d1cc5237e05b877306ea04bc46f4aa988da125a291c6d70a460ff46b94a83950614f2543c36f025e34b2346c40f030d075e25e82fd016e149428e816301fe075c18d834101b6007c3464a8382a614ca53cc43b1dd5261629d83710da61b34824453b829e057429d4387930a0e1a358c5bd0b6e040c35884b109c9263e06c80c706810ae64c782b908b6113c22a8e38948b53cc929925713011a9652286a50876113479c4a459e6638b42208f2e946f11342208f2291cb0894472498f8572263c22884491c8d263e71e84571e95262e24a8915030d0c5604c84e685730ae44c5844b0629262e72284531eb102de8d480b690df28343158aee8fd72a0c5d08a868d4b38bc21a8e3288e717d4147424788e6036a0e5c3811bde262c6f98df0816f02dc0e5837502b60f9a0e5c6a5016d05c6043846f10a102de05b93c707ca02dc4f3824721ba0dbc1a983550da23e840b883290646540c3f5886f0526093c0e591d5045e181409b486f82e202dc4f3824706de1b441aa83531f420ca4a8187eb0c6e072c8ea822f0be604da3f5c40f1aaa4362123c1710dae248c1f28247016e279c0e583e703da075c9f5884310a208bc19a87eb155a523411b81b08993061c8b685b8848f02dc0b882890c6e0fac0f481d710860aea05bc789016d06be7ae8c951992132467740b782e21b5c49180b721ba0d8c1b783751f420d4c31f8a5b035e091a2b4c569174902de1f3863f14b602da15ccf4d1e92116471d41ef83de1a8a0b8c17105721abe4c786a59f260f9215cc6af02e21b5c15c81270d4a0dbc7d08a3710de0dbc1a982b9025e43747d088431ae60d8c0d7861f16be10947b24a378da60fac35890c5081e061c7cf890c8d4b1a9415cc3e703ae07b42ab82b88d4b05c402a86a503da05740a793eb25ae0f948d283890f1628d2352c17107d61a948a8498f86ea01240ad913f13f91e36353813685733f1c15c46af8d5e0f923c5c78b07020df4756478b9d3e3bda357c1710d5e45423c4cb09146d1dee64e8cd90a8633123bccfcf20560f8a033c067131d1c9e53c856b14d50ae6aa18168843f3f6c1f241b19e9a3924a79844d2ae63d620b8ca4502e206c410f837502b60f8c10f8375025e3e840ad955700ea09440af8151067a0f5c1b1828106520ae45858b2a843f0cf41eb83631f2627147eb93eb0aae3c04796825b1612087c1f18f3f02b60df48af95011ad10e3e1c08eb882e329140b8836f21ba0d4c0d8838f00d60a5c1498323049d0e3e1b18a45067a05c486e8fa106ea0dbc1a981b10e4e06be1eb81ed02ba064c0a793eb1d7e3ae47248eef035e09b41c78f2d0ef241c478a954f1e010e3e8258f3f071e3c02393c36f06a6437419e824787c6412c8ea93eb0aae39247688eef1e02258479f87231ffe1d020d8cb871489060e36b892b06a229820b8ca45067a0f5c1b18b871732075c0f481ed27d6155c05b82510446087c0528aa90e4e1e2c1d4837710862144017814d1d720dfc79f40b783da155c9f58e4903ae0f5c1b181831e5a09cc05b81f3036205340b88eb9212249fc58e41b187ae0d8c1bb81b129fe49fc6b440b79e5a039c13983d706c6) (q (ReplayFast.packedGroup 6 0x13043e441079cf60d3c36b8aa50312214201ac405006902f603083c9000e002429e8583237652846418031003a21fa057d11b020e04b4a6081e1017a279c057453d8792001c0308009090e2eba1fec6cb104d0f26003800907fa14f41e48ba3073a26a21e4c839079114f60038b308a5f2f5c30a8bd289c720541fc8f66832724b40c9955f2a65121e2c189090f6510662b58c1287ff2fd42b58bf087fb24ac1fe81ff19050ff636b872687f30a640b78412818337f4764844d01810e3e06a82b707750b0e642857119410a1e257956083e71c0c2d684870ac106be0d786651e91075e33286fb0c3638fa088d4d1253d019e60b829f15dd00d68f580351f65018608880670c660182083c6d30d9a0b0a030c06106a2446c088406180c21a1c088911b00c2019c08886d100ee320c00e8107133a04b4a6081e1017a190c057c1a3068e02a402380ae820f044436686d30586019a030c1112846044488d800700ce0e3c08881850da60fe44ce812d29823a440f08c83034606748b8816302ce27141438047141e1dcc10381f307e210646d285610b5a018459a810703ae0a7c784844b1e1501860308f3b1d8e3cf47868eaf1e4206a42508ffa87f30e3c0888067017b04b4a6081e101790e3e088911b0dea019c08886d30587549487b857f19060fe499841ff82f613d423a856680cf0444a11806683eb17042f391230bb507466628955181502be0628c3080cf044403381f3015e20e464183f107fe03441fd81f4815f04440578839190502be088806703e600c41fe81d103fe00c4aba80af000e10646d280312aea0fec1f8801d097a19947988f09071e109ca678691211a02a417e8f331d063c5c23e82c315ad07fe4ce873083a3044403383fb03e607440fac687084e0e3a0e8c111025a00744ce86d700ce07cc1fe83fb000e446c3668b45281619342718031230612f4270852f046e066c0ff8f8b232202a40d181f502c207443c287450c3114be01584bd084e19f42ab91711aca3952271c067091b17cc31b41f3810e0fe4641406780ce03440f943ff8cb6549c88083c9990602de2e88207016d07ce00383c90222019c0c286d704a24844851915108323dec343952b1b4a09041ff8405092612341da911b29821b4c36686d10ac215dc25f93e70c160a2c0f984cd1e163c747428e33058646021ffc111223604b436986d127c2100c64143c98222021c641846d00cd0e3e2b08567097e3af20cdc0c5018e1a3a033c0070222446c368899d03360d4c033873108323694003911b0da226741a9873108321b4c36b8fb7081e100c3328c8300263cda033c1112982446c0cd840f00cd0a86023950880cf1b44369840300ce320c03b868684830bf41a141ff83fe0c0c7a041ff8d1e3d44618419b82225304096808719060fcc25c819b0482138c7f8807302d9066e2ab853f000e0444a60820d22361b34096899d010e320c1f983ff003a12e436b81ff05420e3c0cd86a5116e3fc40d1419b808e05840ac819b0aba14f21c7c79f1b4a0f242058be104690a8631a81e5054107fe27080670c6e1a340ac81fe80cf138415085f505161a94033837d17450a8631e868c82ff05fc48c4241826e0a2c1c7417f85420f2c5c18bf282231b5c357892b06a254ec35087330daa04441fd90a312e6031406a852f0ac1044636a86af12561a840178351022243dc0bf814d09ea158412082b10a5f269c1dd42b180e607ac0b542418e66044436a86af12561a841a884f50ac2457ca9d89e70dae16b48518973018a029424b8d6b048215a2151c5731401090612082fd0bda54420bfc6af0e6654ec36b80d50b35044636a86af12561a84018835113ce04440bf84f50ac212fc2cf417fab1605fa088c6af1256279c8af86a106a21ccca9d800705461b24088815f00e61fac909892f0562147e004807a85630ac405b4111800e279c357953b12561a8439982a322be00c408886d50a3e1584297816b1c0e24a4866883512e51faeac593568a3f1b54357892b0d42279ca9d87330546457c01881110a3e158236ac7330d5e24ac23686a0854724ac8af803102220d4436b900b15061b542e88973018a1c0c052865f1f2e0a8a3c4c543196d1bee30d8627196115a62aa86fa871f15a4964838f1e9610f47a245699596239c7a4843f1e850e3e22484371ea5072e0e5806683a308dc2078acb1eb23d34780891503a20e3c2b446af8f124844399447388e60a5a332c6650d5e32da3c4c7330c86279c3c4478b901215cc1e44789800e0024109464393ce05c48e1864310a2086c2e8820484271d8410988508ef3155429a477393ce05c42e5864304360812200c85109ee10023a2cda50aa20f2649294b1078e0f245c04733800e2ebc367464386ea0dbc09786d30d9a1b443214205840a4362393d0a318ed1abe203840b191d1996204840b1901190e36b81710cb62d121d9c5770fda0eca31ec9c5141d18667868f2105863a1a2cdd0a312e514ee00486ce8a473b0c3c58b9c880300bc20044f181aa030c1a14429928a32da200c47512190e1e4e889c7110255344e54247a9164ee432140b788de4362025c33b048e1cca003c0070f12012c00380b7070e3f5c2aa81ed1c863e4c8b5828d06460dd41b781511086243c17a858b1c05012e003804b21ba23dc7e3404b870e012c00381df2362) (ReplayFast.packedGroup 6 0x64e00382230326484429d4223a282064a109c9b51725064e0038192832b06545e286e917bd065637586ed19a9064e0ca81930a3d06564128c7703272e5c00381928313318c52c8189187d064e0ca800706e200542c18213032619a40048ef502a6057c26c861f0c7655cc2078665078a3ad45518f4483270dc410980150325084e41683fd2411064e30e8639067e160c0a9815d02be064ca9984870ec255cc0048527149a0f145038ea504e628520d7c30b0d321fcc3fa87e70faa0c5c1198b88831306245644195966201ea0c4cb9d18d231345fd834d0dd61704982861280cf019c574418394f615bc4a8406780ce33aa086c5fd14f629cc2a08a6c818315bc527406799d2230c6724011951a2a2c5068a47142a0042030c0d501ae1a2a00ac067002a24ac1a88061048621047e390dd021a088ca5f82b480c3018403386ef002a24ac35089e7006217340c14015832a0184060859321b6062427780150d5e1584641846d1915030603380c1061e0182060c0c1032b0d3c88d81ae818306bc06088391906019c3378015025a00bc27a806b029a05d42ab846d02ce15842b381950b2e1a1475d41af88ea0306033830f018105c60a983708183019c4e98060816702cc1ef80c082271ba40fa40b39c5228dc3b140af99ee1262033c56900ce0d44a198067035e02bc0898686815f019c0d78113227a4374111892b015e196c35081710ba202ca089d0dd044644f41a886f32442044c1d441af80ce0d4488d801500f60184033892b015e1a842c18e9880cf084c20080af0426019c88d89e706a605e2033c21300ce10020cbc4f708da159c2b094a9032e541424c4067842626741098fcb042604b400a80af01a2131c003837106ea0d241068b970a7a019c1d7856b19d2257c667406798c606bc74980668a7b302c65f853d187d131e41280ae8427005405784c70446084a2b4c0d1015d14f656f8cb719923314186860d117d131e1ba812f015e00541094475802a01ea05ec571175102be05e899d015e005464540af817a3f2c05780bc88033f2c03041f5883e07d21c7cab319f9064e2c181930ac61b2c904406799f233d403393e8843739a433a8e0101b6137c082406780ce33e20d7cbd919f2305c92c8aee82eb103c9f5855709c206ba05ec0150d9d01de3088ce880d716640ba4015800e005489e91410011005600a80770cce01aa03bc0150dae431405e8fcb017a00542008b8500ee0d3c7d0821b071e457c49586d718ee11d435684df09ae036c779838902a2567223acef50b020b021c3c017070d10ce73486a28803005406880bd22b602f47e58007017a0c9c03b853d041a10cc389840114163acc5c58c9d237a1f442a88f6b26063002200c0bd00ee14f400a8223043610042308fc724fa21ac27b4433817a3f2c05e88fb18ed10064e089d1224222021c6c5890aaa53221c3c02b082a549a03bc9dd002b02f41878014804f0d3c1c54015802a14fc05e834f0dae39ec013892b1f421a8410d84f700ee1be4875951880ef01dc05e80271f42086c73d8fcb125613dc10686a1071a00541938007070e11b42b08a0b193a2e2c2bb93b72379009e05e8e7b1f96005429f915b0a7a1004013802b010e0334219890d297e271413f84151489100603b853d0436083405e915b1f9639ec00a84f7080224342308c9d14160c9c4c944018a7e049c0a08169138a0e221c6c0bd002a14fc47d84c727d502ce2be819b0966029424c407780ee24ac35085d10dae02f41a78327002a3e848af821b044602cc27b8475071a196c28a9146871b001c00a80bd1f960d3c03b892b0dae3e84111821b064e457c059820d070f27444408bef138e0e1c1ec9128820f313c2a28c4081671bcc91092a7071a043c05989b721d615a203bc0bd020e14f410d84010106021404380cb019a01dc32790ca880339ec7e58400820f02f408380148ad314fc4e2827f1301041e47d810727d514f686e80bc802b02f47e5801482f306240bc43cd846200d62e085e8802b02f41a786d71cf600d44958fa122be1a8410d8127079a1bdc9bf806b1bf62a2400a4515897e15f21e6c0bd1cf600d44958fa1043613dc003915f024e0ea410686a1064e0d3c36b83cd0df23aa4422840393861dc49e586dd28890f3636b87130dfe201c3e9840313de0f3489c8cbc88071c4c37f88051ed6203438f840313a224fc23685610aee14f44f9931713d9100e37f88050f86201c3e985db24ea51142f085bf1102101423685610806428c2bb841b1976145466943a99f4224ac1a786d71c3900d605e834f27b2001c01a80bd064e0ddc128836322b61c4c37f8807100a1f4c7b583a913de0f346658cbd187a4f7460443cd8ae619fc4fa43a98e261bfc406871f075224fc1e6853d8ae6507456d43cd93e6331c4cf43a98e261bfc4028f6b101a1c7c1d485730ad226b461c85c105e50ea638986ff100a3dac406871f0fc6201c29e859b198e0ea44d689b312161e1c27c85c1079a3ffc94c85e88b371f9c3e989f90f96272c4b4923d1ed20c5c20284c11f6627fa29ec53d283a166a2cfc9eb102500d601a867900d500d605e88fb017a0c9c01a877113864f2c36e88da806b02f473d832718ee1dc44e1939b100e1f4c01a923c8ad350742b48ab48b372fc42b989988ad32b749ee8ae08a7b255c2b98ab48793)))) (q (q (ReplayFast.packedGroup 6 0xebc1cc8a168327064c8ea82df073e24ca16fd1d51469064e8ea8a35073219220c8c97d0ae62d1a060c57f0a7500b60168193005a002438281af269a15ac138883f0bfa15143c58fd8805b001c0608399073e00b40c886d506e90306003802d03221bb2016c191035e00b400383990ec228443bc86dc805b001c01680c1032206bc1a885350d1a26443318620805b06440608705035e20fc41291c3005a0b7c1cc86ea85bf177c8f6880718fa084c1d7419183220b7c1cc8e430c93005432342df8322390c51a4191802a06443648a34832300540d781910732192429f82df180d192632486a48dd720fc35286dd8796301c7ec46a592da15cc5894191802a06bc0c885350d1b47b440386db132231f4a228213042a2bfa29ac53f0bbe0b7e3b08534832306bc41f85df18fa00548f688070ede084c57f8989042a10740c891cb1fad084e3e9857312d603464899230818306bc06880c1042648449c8421381a200240d78015018215a461640c181a200240d782df002a24f43468213073e0e740604213835e034400482df002a1a3449e856f04251a36333868c85bf034400481af0ec21a9413886dd07320e7416f46dd8ade2242068c1af01a24f1c37583750dba1bb61ba856f26c225aa375c4d903da41342dc853f1d111b761cf83990dab15bc49d46c98732191a357cafb09c515a68df866c83df0acc4b240c989b207ba016c6630e061b0c7ba8471121a042405c802d019215a415d466d8cc611c485186c50ac2159c0e0866d037a39f478c46ad8db22f9a0f7c1ef2a651a9626c865f08e22292350c40b167d0abe23882ae8d1b11c431d89208c9f193c1ce8a3e8c9f28b45c6461b847a51522e8c61b0ba211d2326ce690789190e5f7863d874e250a319c8c50a8a230230dd0dd035d00464b780111375186614c94b28c2b0054597866f164d17f62fe839913b517f6590839d160117b69eb8435243517a6a2d83a5144d14be43e8399064e14ba2e8d1d518ed10062008fd68b7717049e245aba70a26f22cdc571145d16661828fd68b2701cc19a82968b1303f42724323866a0c8c42180da835f06bc4a44477873211da025c02b0095032600c80c88adb14243b54569817e3c422a6d3e11d7505f600b8ed8819303240be447f842a11fa2a4d1cd10fd15063fb8a2a85e71b7c17944b98d1655dc25c84bf224d003631f800c8a7b2cdc2068b428a7715548a1451fa6a615c43fb44ffa6522d0a27ace6909e913de4d483a31665027600b8d652a59016e04e805a89eb46ec2c18bc689df294c1d28b2689933d8c1d18548898f131c1d3884c898f21ec1d2885489271b7c36e8b5109fd12465ba8c6a88eb2fbc1d189d488074d4c2a294e282db077c0b6440183da051c200855520a205aa0b6c16d1806058a150c15f054110060f68555028e059a1fecb030ad62bfa1d7d58315fd0e0e2a58a6486a3299c1a843758a9a500450d435194720e6451141ef83b607ba1a6cb470ad62d8216ac5771f9102e623880b90afa12fc06b90f0856b1fbc40b42739d660e8c603424b8382036a0ddc16d02d206ec0a640f9958203e40b3424588e215f40cd84b3123908ce5378a4b15761c22112c245297d088e013801514de151453a42099902022c56f41af800e2eba0c9c015031324f42b9817480f3069403c4175a8ba0e9c1cf8b8e804f00447e58026821b05d450a40278022456c013866f002a187c0c48011002a064c4df88fb041a082408681af00f50826201807a8327277401341418f1a2912013c141002226fc00a818911f6009c7e3821d044a049c0b880850196064c3318c76804f06240a08011002a009c1228a772122005c2dd417189ee0ad20a0c01122b60044379834f002a1b5c0138639031207ec4e2824914e2032c06c81411bee3d1c0b88a44804f00443798026835f0e9c7b14193810202fc4d14189a1ba0042028c5ad0e210046008818900a20d4436b870305aa0eea0c4c189002201448969130831300440288f7100220d4400a9597077505d653f8c7314fe09ca021c015008504c6093812f0065019e3ee91bc80a33e84008ca93032601440688015025a4d440038011120204c48b3814d039e155c463401182ea0044377805101a200540c495012412002419f8066831305d4004801500a2034419f80110dde1b5c1b786d3172e0824033d3eb0aae18fc52d838304650046028921100a2064c00a812d0022077c1118374802305d402880d1002a092c106834d001218740d780110a7a06242b58066849753040c94175904a0146549819300a2092c46983af001205d40c9812d0dae07845cb81a31ff20dba098c12d27c204c21d7c19300a24504125c3fd04960024645438380123cb478a81d1075e0c441394233867e2a340868a0d148e2854119424b87fa064c36b8923080219e49f580150c72187419f889d2982092c1c144018aae0ff60c9812d03c22e5ca9981a32b120dba1e2c6810b550d1e2b6856b159906be5238ab91842306c0d78c1e80a304b40ef837507d6068c028834687530e6c5ef4131805e04c21a6c0150c72064c09686d70e06078486d81a30926124483484c8861f39248c08e8e8447510c8794193800e064c111807a84e70c2c5644193832619e400441938f4e064a111d0db0327001c0c982230a3d08ce14f8f048327274c0c942238cf2) (ReplayFast.packedGroup 6 0x1f8c38f832b066602e4755948509da15cc283836912f90cce2ea840b27ee13fc2f69484817321c433185d916ee16fc05c887686570cac20580ba86574fdca42927514be13e2028c093037a02743798e6900a206fc29a858d0e21014604981bd0de609cc249809d041a140c028832b080a08d2195c663131612740ac89c506663fe2028c6f300a1041626d809b06560412281c1bd04e6198c04e83271bca1c0a049d4e501261514264c31322a5025e04b928a86271b1c7b9423f8816372a0dfc23f037d024e04994e4838f4e644774093813a0c9c27981c708020cb40518479030a132412882bf0aae3cb47478f3f01c60f6417883132032024a200c4c9013a0c9c2ab840f09ae3d320f7c5e12272065c29e85712651071e27983270a0613da0cbcc2b166d02760cb915b03de065c04e8401013a4d4c31d863f0cde256c36d8540832f065c46981c68bbf0cc44e586db288a2702198c63d1d65088e61d83a714d5041e0138107074e088a0e3c1ef013a071c7eb83310c7d071e04e94e30dbe4d4c0e381970a8320a433385fa871715c42a041ef83de065c43581ef050a071a145c6db0dbe313c1d38a74850b3f1c1a7836f043a1b5c37b8055024e37ec53041ef813a065c96b94e4838f027431d4197813a18fa0a5c933074a191a04ec09d032e071c19686610aaa051c158828503de17441718f752756052c4d342858aaa078446a92ad050a51520f7c66104fe2354a2a4197832e4b5c0e3c09d1d9e18da0cbc197038e1514196827f002a009427941c7a98602720cbc09d028e1514331863704862354420409da23e027206bc197006502760e380d7002a09cc15d809d065a399a04ec1c701ae198c04e801504e60aec0f0838b22ce049408e81af05160c9c31b82430bce17bc40385e90fa61e0c2ef80250efa07ba2efc015041a086414491bd152a478c1ed8cf707460dac1538bf8871731442ef863685770a2c051847904a20afc2ab8f731a820ad4693428b851a0a2c01241c781ae080c00a8327038e090c139838b0bce201c3e987bd0bde135c2f085d923f21aec303832b05761882303c32704861ef43e9801504e6181c106828f00e60aec26b85d923f21aec310c3db07460da42838c3a8c0f178426bc40b08124e3415e438b8a8a071c37b9208857b102c2048c24838f035c31b8661065a1514877838b04fe08fc11e82e305d2025c30382bd038e1cf426b84bf0e1d181e33087030d8a19ac12c873c8717198446a90ef0715151600a84f68577007c15d40d7a23e035c1218545018f06f43318387018e181c1bd87608c0f0c7412186f706b6208c14780710c0e4f62063c5ef0cc60e1c29a80c7297e13ea2f4c67d0cf614d22f3d49b25e9177e12185ef0d061a1429accf701b6383c04d810487eb090c03985ef0575035e00a86370cc206f41c385350a8a02862cb827f047e15a4330832d299e035c174813d01421d2420a83f509f5165e2cb86c12491165e1968597051e0e240ac81551cb5035e06a80d70d21165e1ad84d90cc2208c1c586c71ff240c424c4545802a13ca29ac6bd09e5145e62b856b1879140e24984c90dfe201c40687d30e3e140c6258517227248f42b5820d080a194c5b04503900e1f4c40283a30a0615ac6298c430b8244e427683650e35140e406871f100e1f4c61c85031879145e5a38b430a0744e44d7923c89f330e427c8c3289f7549408480da89e7200c1d18646837b005423a412f8e1e07848df865b0e0604bc36380990379130e20a852728850276041802b0196033404e9526837b562c0de412f8cb6126424e812f03450ab632d849921b202644d342a988e2196c45241cf83fe02da04ec09d0829043e051865b039e235c0129167033e0aa41569315021e0d1424c9215093911de0af816122cd11be32d8f7d22b111ae00a812d03be53040d7916721e50f4e1cc8ba287931c247d783c910310ebe8d4801086eb47b4406871f0fc6201c3e986db0b8248f49eb84350bcd0c8e32d846b0966125218bc7d3134215ac8de8ae1042a2d2a16fc33b2426388211dc5972a7107f633191b30146067c0fe83e8842751cc9d68ea10e2100b68f1802d0049080e194900883fb43bc38881c105fa2e6c1e941efaa520d7498f8020835f04aca21417788e24ae40bd8c87114504be02b846f08290326018934e808707bc0bb402d83fa55d2008c627008600b407f8027025e09c40648399073a15bc00840c9808600b407f8027025e03220c9c50323fd032613880c90ade39ca097c1af00860024016848701ff28f400a85f08087001c07f8043073200b409793fd21b6301a097c551169503fe0d7820303260f9444383e701fe1b3436092a9077631ec862812e8407010c1cc8647032606bc1018663047646cc27942038326010c1cc820307b6170c37086ff10e2201c35287e70b06130c18d84fb152e0c5c5a1420380860e643238193090e06ba0c9c043073200b43fe412f8b2e145a064c96b0ade2c0a021ca35005a04bc356804305be17a40f6858311520c6c5df8828808700b409781af03da210c0218583019254cc269831b00c20c8c1f1412f835e121c021c477161d00b60d7802d0326084c00493911f42457c021812f055e080c1144213832600549a68b95032600549a68009005a06bc41f85fd055e15148f688070ae63184109897085bf)) (q (ReplayFast.packedGroup 6 0x124c37f88070fa61ef402a83a302e239a4063840b23f615cc2f0923d07b6258c32d864d08e2031404c80ae818f13fc07c8b3c80ab01540f78b2680ab031c205805482e309cc1d184930dfe203438f87e3100e1f4c0b8840b23f615cc2f0923d07b6258c24884711fb20f1c4568b1882e3124c27f8b3d247a50bc15584050666397c1ed4097808a01443dc824304e6007c19385e7100e1ef404b8173032e2c8458f84ed1052102c2b983db0a0e25bc2e5811d03c205c20cbc01f064e09cc2f388070f7a1f4c02a840b02e60c9c13985e7100a3dac00f93f7157e0854a228c3b246e15dc2388f0280ab01542f04097864e09cc2f3880704860e8c0e380968323073c1544097864e007c13985e7101a1c7c04b83a3100e1ef43e98573032e0644a0e8952832f07840cb41c78cbe136433387c907b5065e1d1801f04e60c9c04b840b23f617641ed85bf0d76141c08e817188e248a410283592665025e1d19485283a2a5a022c27300a2007c193804509261bfc40387d3012e05c438281c7032e18540f7c67f163d071e193801f04e6124c37f880702e2155c1d184f30fa6312c0e386a12479071e625856b167a2a5c7658675083e19a458984311ef60f6c14f8f1282e309cc24986ff100e05c44c681978fa6031c20592312a0d05c613984930dfe20147b5880709e605dc1d187d3189648f42058b3d02e22cfa0bbc1771f7505c61d1856b162a09949fb409784e6124c37f88070fa6025c4c681970ad6031e27f9431157d025e13984930dfe203438f8097018e03e62e082f2808b155c1398251064e090c07c86350cde3c04333832704e6179c40387d30aae007c1bb84f31f763dec78a81f9210a1d7c3ac8045074605cca8383ff0326107414f8505187501161ed8b15053e46f48fc8045042d03e60b884f3064e007c07c4197986a315c561821523b105c600f8273064e19e40b881971fea30ca0cbc6df2a0e064c2058b1f186a30ec10a83d483271bfc40387d310e248c41ed417187460f6c0b88b3d0ad62d320b8c3a30dbe1bfc414880d290a2cfca348a9681f309cc2f388070fa603e40b98171288a178420281070ed105ce36d939482e303e4a8382151319015602a85d881f309cc2f388051ed6203438f88070fa60e8c06386df01f2041c7dd83db162a05c4350887082e3099418b41079f6647ac191831481f3101443885d907b616fc0e7847102ee4da410240c79d560e8c1338f691531025e1d18b5d153e4f7c5b8405180a23f2c00a864280a311d4193801f00a209cc26b80c7012e08342f087d7101a274c2f340c789ae09cc24986ff100e1f4c3de81ef247a17645e180558d76015204bc51f00a2025c73486850cde1a0c43480db02061624239409789ae09cc193851f003e01442f388070fa61ef42f091f90bb21aec02a83db07ea090c0f0828f27b20e2436386b102a6068c07a90bc80ab0e8c10a83690a0e2afa028c09709ed007e028800700aa02140638051002a007c33191bf13c5007e028805522b605a486e820d002a0c9c07c801f06da0e9c319944511b103e602880550196437400a8249297e549202ac0510dae03e4862800700a20c9c7e390dd043a456c36b8055024e03e488b86631f9608340b8810682d3009c00a828a820f009c00a8713020e511411191d90ae627ea083c0270e26041c7598ad10ef60f248de83d9204903e60288007064e014486e915b1f96083401380150bbe014436b8923064e01447e390dd043a456c0938fcb041a01540b880270e2603e437f88070fa617841e88193081221ca07cc0150661031e028921100a2025e7e58c7680a301448ea80512352025a05ac26d0569025e04b814a813b08c4a314097a23e0142049c14728aa1974487951929ee108c05a405b847a08641484051813a0c9c028805b098e025c0a380930aaa4d4c2a8840b1bca3d34063852700ae00c421388e8818f03e40b4409780b60144a7186df012e15049a9409780b6538c36f83270a961bfc40387bd0a3e4d4c414840b09da17ec2838573046a08341b4810f261225ba049c05b29c901a603980db02862874420405b80a2090ca6180510dee090c1ad809d00d2024c0f08e9100b606bc6fd950f1f3e403c880405b8126103c04b822100e2016a04bc05100d2024c74882730dee090c1ad809d064e37eca8784bd012e17bc2f38e0f0c0e201a04bc0511d22103c0c28251013a0afc1938e691d36135c0398096812701a40288243018d01a604e83270802155c5948f7280a3024c7548069037a538c0498051092602741939191083e4d4c414840b0bf63d142b4840e80d3024c028809d064e0cb43f4806903c249242078d771b9636cc1ef82bc80d3024c04e8051065a1fa423a405189260c9c02894e3037a152c9a986ff081601a2028c09300a23a440f08185013a0afc193825104e6065c33180a322ce06bc0cf812511f6179c403880d0fa61f8c38f832b041a00940df8333038e11dc94588e3082a355454a83f7015e134c2be817304f9071e0f081af04a23a440c28f4d061e238c1408d550bde02ba0cbc09304e60c9c26b88fb0bce201c3e9923d032e15c427f405189260c9c02894e30a961bfc40387d3037a17040e3857326a506f627783a3074e287a028c1bd0cc60e1c02840b9910a2312028c1bd09260c9c13980510bce201c40687d30f7a) (q (ReplayFast.packedGroup 6 0x47dc0bb8b6318b201dc6748ae919e230542bb840b0dc648c41e3872080a3016c08380510cee19d42ce8e0101b601cc25581138c6a2c8a028c00d020e016c0a38051017313246454051999a00545a486f915be08540288cbf0c221b8c89c87d1191601ec7b591f302ee15dca6f870a80a3090c333939700a2331460594df03a20d24558405b8172102c08380b9001a199461f81131942197c0c9832d001a1bdc121863516460d6c02d807100e600cc6fd86710ce6182406d807b1f3e0feca544113801a00545a48ca115be0854089800d002a2d2456f8215195a333403d817718160d2c13288190fa61e44a1794b3197e199c0e840b9820e003405c832d02d2065c9f58c8b00f615ac15d8077024d065e1218635164601cc33886730bde036a0b4c661194205a4666866f032505a66568ca1065a19840b48193997e184420f93eb0aae322c03d817981460aec0b88f5482d3090c31a866705223314106918b1e0e1f4205cc107002a003405c81690cde15ac5b1807719d2333c57485c109da1ba491887d100f6554c7658c1482d34fac00a800d02d2199c2b58b6300ee33a4667817915d105a603d856b1f762d8c6678ae919e233ac60a8119842a05a205cc107002a00346508adf187e2d2410a80b9022719bc65f8611022502e600680b9195a3284666807b02ee302c13288190fa6462ca178cc50cce32fa080c5bb0fc61f5440e87f50201041e0838119001a06340c9840b001a32b465f84cd032e12ac66641979f6215dc8fb4193831a08dc31b840508164fac2ab8cad194232fc20f84cd03623d547c28f58820f090ca618119080a02e4006818d08164fac00a8c3f1692041c56f807b0dee090c1ad9101057611b40b6c82302d9041e65684cd0c463da410a87f30fa646f403d8107198906362058cc88317028c2d384c10e3105f627682d482f313b4374923d042a40b43ec836702e71f0428341719f3e1a7c24d416d85220a4c0388dfb27a6182411783f10d1105a61a581498dca1e02095d02f16ed0466006812b029218dc11b81190ad633a45bb87d11ed6049c67484ab23ee12d4678412799d2155c9f58127199d04660068cad197e133408c4149825602e400681490ad6519c76793eb0aae316400a8b630dee090c1ad82510ae601ec0a58ae90cc6028c15d8f4d061e1a7c0388ea68297085418692888293090c00a8c3f169232b4266862327922b7c0a4831328a905269f585570cc601ec15d8b290e0504ae00683b4824f3d3420f948d1ea904061b9919681f30d1c54d8ad8817f3b94773844113e102e60068c8a812f066c12040878cb60912022cc85083e3242015c6d327b1007e1ed94db2601003602280cb017e020400b80850052007c193802b0452021c86e84c7012e46e42e891bf06820032043c01f008a005c014802b045243740a580452356021a04bc84b074a219a043c0450056025c263402b8056475405c402b808a007c00a80b9002e00a411680cd017e021c040802b2356174420a84971056139a05cc01f008a005419380f9105e1544417829d002e00a41168081010a3a442e891bf238626c4738855501721b7c205819281f3011400a80f90ad620ba07cc8cd111101461218840808b0114003805123aa0112068ca0919ed014602880f90295014602280510a7e4fac37c814705ee260c17f85910b2a036a028c0f9008a034419391ed100e1f4c36d825107ae007c080851100a2191c09382150256120c2b98ad8825715ac28d412798ee51142ed93cb0b7e11c41024101864e09441eb801f02020dec9e389c306ea275a080d1ed100e1e443c1876f0fa6191c63b899b024e120c2b98ad9042a107408085db031a4f2c2df8e31225d049e8f688051ed615ac2b787651399034607c8045117a167a063ce7914f9012e17b805103be44fc0688125025600cc116804b066a031a068c051028e077c0b681a302ce0a8495f80d081f346a402240d185ee077c89f833b24260b7c06d80c780e6164cad0828e80ab2bac2b58ae0808b011400f8055029202be00a842c80ab0154754804480ab53940228ea909e6011402a81470aaa3b3c15881e105ea53242c582f701b5015602280af297201440a380c700aa034462d4055803e0c9c8f688070fa61ef47678054818f01440a3801f064e031c068c2f7242605e4038817c818f0e8c05d8177198e2c5205dd43f16c902be0228ea909ed01461ac861a808b014402281691f9602bc7598015018e0c9c37f88070fa6007c05d857312b2102c8e740bb864e1bfc40387d3002a007c55f8613288e473c61c8223080a172c8f58fb3017603dc9e19124818f250452540af808a005405783a70aa20e0a057c0451f9600541d38169064e1bfc40387d300a2007c057820d14ee4c34a2285db0b7e02ec1118573129d02ee8f5874d016102be7e58015064e1bfc4028f6b100e1f4c1a780270dae3e84892818b0ec2049c09880af046615cc33f894c815f089428540979f96025c1d38802812f0054499404580a20114a718403064e007c9a986df0dfe201c3e98097122e102c2f04097864e4d4c36f86ff100e1f4c04b867f0379025e00f832726a61b7c04b83a70dfe203438f88070fa61b7c9a98829081615cc2fd80bb1272073c33382a92672288a04bc6ff100e1f4c1d183a501a22812022c051003e0c9c1398045012e) (ReplayFast.packedGroup 6 0x7c0068081010624142b98e6b1091010e00f800d123d007e02891d500a223ec0068051003e0114021807d24921b140598ecb0d9d02ce1ab80a102120b0203ec0511d520144022801f0086003403e40a186ae44ca03ec0690ae615c4049807d03c2028c73b4043808a007c1ab8051002a00340219153016615cc050811312fe27dc3088100822713640978fba8203044c7dd810082271364097810192ce280c4ef89f7042a1ce40fa40a18ae2324436782c3083e02847dd40b3999a32fc5a48adf19421ce4308821503e9028632c840f0cca1b3c38181ff085e3702021c045003e0144754800d00d215c42b9807d012607847dd81af039e010a049c23713ee280450189b90202277a03ec23700f901a611b8c3f199a32fc6648101194101161bd801e805707840d78a94803f0144006801f005601a419680451cd219dc33a821b0d4614d41c680f7183201cc207919101664dd2022c01f00d20144015800d01260cb433085711d521c0c20580a10c1646443f4840f008a3702050c32d002a044c05087e8822715c41618c9116762ff427692910291024e00a8c3f199a32fc5a48c0b078e0d2c30885c10dc6024c20286650e9211847f385691989024e2ec88310fa213ac7b5878f07661c2a034c05111f6007c0158069001a014411b80151d52102c0498cdb189a303c66e8cd502564f72049c40b09da4a442a18093023e046408987df183616ec611411f965a2dfc0808b7282270d2c08c88311032170463493031a05024e5be8c210292340203ecc910586325464b8101185d01a602882370c6e003461f8ccd197e332460583c70dc604049ee954d1f5e328440d820d098215543ea81bf1e3624dc1e680928057007c121802b065a044c338867300d100ae02889d30dee090c1ad80511d9e007c006802b00fa182c31185710ae63254500866303c2028c0d781711d4d01f60068051003e00ac1218ecf002a047c5968b7d16fe2c6c5ab83c70dca15c459d8663079201f41ed411f801a014400f802b08163b3c08f85730246336c1618cd913be198c0c541238ae215cc20584ed0a8604643f9881902461b940938c2117f60dcc38441278696172409341238a8613b42058d0b1406325c68481e122ce4b6c08e81730fb1047e0068051003e00ac12180511d9e003408f807d0585047e2b8857300a2090c205800d09da150c08c87f31032047c37287090e0e15dc1c494bf0246050c1e385e917f9048e8a38c2e823f342c5018c970d2e11c452e41198fa61ef42f083690a0d00ae7678c3f199a332460594df005619943318ccd1d9e3284372862329be090c1e48cc500fb17bc2f4402b99421b94311802b198a5274384402b99421b9400a8b490696188c47f82bf0c823ebc38484cb099e131440c881d19021f4c3c8871f0bd21764a598699034a171c183807c803f0144015801f1cd219dc33a821b01b603dc60c9532803f00ac0288015001a046408f8b4915422dcc2058611003e15cc2b8897f02962cea08fc00d00a200ac08c811f1d5205a4091417783c24ec20b4c61119aa306c57892910ae215cc0bb8c9113ee33fc0a5c4d90321048e0918c0f19ba2b9466a834b0e7208542e0902d09fa17fa091c40b09da4a442a1857102462bc455c81498b820d2c4184123842a48c43e887d90f1e1f0428383670b9220c48168cff0b7e31a46818c1b19221864058411f987e333465f8adf1816537c30886e3042a0d2ca17902d0fa213ac7b5878f0e161e743cd4119802a3b3c12181472832199c08f8123058615c464b8975192604645fe41478c6a090c3f486710bde3802091c667023e102c3338635023e15cc2b8812317fa269438b87e9021209647004123823e0d2c0918c4d19ba2b9466c83c7120d048e1a584ed02462bdc57986e50b91048e1a5821524621f443ed8f6b0eea048c3f4830505923f34a6c86e5024f537438441238ae2325c0a48c92823f30fc6668c0b03a233141e3834b156100ae02888fb002a00340158b2d16fa2a845bf8b1b078e188c08f8b730dc6041a08fc0150c462cb47678b570dca041a015c00d00a200541288377005608dc09381471d5216840b4811f18362fec0808c0e823f1ce408f8c4d02462b9208fc4ed0696102c2a188310ae217142e385c1023e2bc20a3c237031a342c680947b18421704371834b0bfe13f44184127987e333465f8cc915be302c1e3897a805700340288ecf024e051c0158c4d15ca0c3410a943a805700340288ecf028e049c2d0825106ee05a40a5802b06961b94276840b0c46150c41885710ae617142e3811f12cd052e59c8bfb1572102c0a5402b8696003402884ed02d21b942d0825106ee102c31185430b9220c42b885c50b8e047c5798ad7039e19f4154802b04b233da0bbc21506961e02091c3c7020d047e37284ed042a48c43e887d90fb63dac3c787c10f461dd495a85070246047c0bb83c7061a1c2c1f082cd0af637fa0bbc3ab11ba471a0b4cc7515ee308c20586230ae20854a1a93c9192e342426080b70551051e09380151a16336ca3d8c210dca0d2c2b885730f0232545008d05016e11c4154802b0cfa52a426d84fa824f30fc6668cc919422b7ca6f86e50c46041e8e4941c8173077c0d7405180a201de006805ba35201ea028c05b1d9e12ac02d800d0172016c7678051002a0034645807b0ad6))))) (q (q (q (ReplayFast.packedGroup 6 0x1e443f3879b296605bc14c8565082611845f2948b17b1021e5ce808717125294a55870d28ee15dc9064087a31a51dc383857710d9020610a834b053e462c3e887db0f1e1dd407883b0809717cc8c8402b81aa030c1a2401f89661a3a006c04b001a007c00a802b10c223441d389268097007c015800d111e23441d189268057007c02591b9001a00aa03bc6df26cd012e00f800d122215ac47a402b907a15cc47a401f803e3f2c00f802b002a00344a5810f074e24fa015c007003f00ac00f800d00ed00ae8ea801f001a00ac2b5804a80ef02bc3fc40699f820daa025c39319c900ae0808cb6803f00ac75480690096003400f8203010d00ae03b800d0102043403b800d00560204083804b0126152c36f8327028e041409c8433083e225c8f6880d0fc617ac1188596812701dc0068081010f021c049408180564b5c025407780d200ac025800d00ee323c2b88cb680ef003408c84288057012c0408e430056003403b812b0ae21ffa040c02b001a16a203bc077196d00ae06b88fb0262012c06b81e122ce049433180a302e206bc0068e43020e02843d58251112e027437286f7048637ec304860b01021bfc406871f27b21a5c1ac84c1005502060068e43112e1b940f09167024a1eac0408faf098200ac91a80310a4d04c602580d71c8600340a1810e8143282c3c4409d801a225c3d58139020e012c04e80a10d0d02760068377026201dc276809c82632dac6318cb7182e13b409840d7801a012c00f80d70cc6028c0b88093020e151c15d855702921bdc121860906b617340b64149801a041c04985470cc608dc0bc841f027339b467a40d78146198c45e81df01724d248b38219024a035a098c41f0c2e1b949ee83c71032206c3c887c50faa1e6c855851920e604e2083cb4f19a1024e9718ce48097012c754800d0262041c0578131020e0034086804b11f6041c098800d0126012c0a38e6d09b22d3c2a583270bce20143e181490e1e05f403b40938262041c0068e9d012604363ff857100ed024e0258107026223ec0068b4f00ee13b41938e81013a39b41bd8b4f0dbe152c89b880d0e3e04340a58093164a331c58b409387462fdc0498c5e829702dc34b84c10551027636f854b226e20143e1880d0fc60c9c20f8519013a17aa0a4c00d020e04c40a1c88b0ae601da098d1d50095047e07d8ac0820f012c083811f001a1fe2097c5731371049eaa49573291a1252091c57512fd041e0258ea90246012c087800d19a232dc083812719ea051c095c571191d049e0f0812709ea33f2093c6e9196e150c2768571191e4ec42bb8fc90f8e207c3834107801a33445778cfb024e041c2b887b9191d041e0068c63061a150c2768cfd0dca020427481070e1210fc40d89cf0f8a3a8a040c00d0101049e0068cfb19ea08dc37488fb001a318c67e81071d960e3a091c04b023f4524087c00d085104367e28ac481030dec1c7404b80d2012c040800d072502060408069001a012c9714081801a0204a0687708103012c040800d19c5012e034804b001a15ac080ca69074a2d02057c55f074e0e9459240878ad601da034c069010d020e73e8498810300340408083074a2d6c0408083074a0e9c00680af117a2c92057c553099a0e94318800d16da461c54e4083801a33940408631001a133412886930c7e089c577820f06163bb43788082812747b440387e70f2202ba040c00d0102024c971800d23521dc2057cf6d0aee0eda049c081010f00346724081801a012c2b58a688097012c034856b001a01dea288c3680d315ac0068cb6809722f4034800d00961dc2034c00d0ad6200465b83271416326c2bc8f6c803f00343b840179aaa1262006c00d003e01dc0348029002e4374114829b242223aa034c07722b601dc034828500d201dc1a780af266501a603b808711a6003403b802701023f2c03485730125021e08080771f96009c36b801f001a29dc08681310402021c34390c50d9d021e49180870d9d04367e380768203437403b4081800e01de03b88fb001a020400f8077021a04045a4811f024e2d242058a250c562df4a2c838b0d321fcc3e985e123f2083408783da823f01dc8a48100821b003400f8081144a18ac5bf8077044e2a84108810102462cb4184811f1692102c2f085710fa62cec449810d16ad048e8a48076823f0cfc0414101801a02044bf857316910206091801f023e256c03b800d0102296ca638127001a007ca63838b003e01dc52d860b03c2224c9d8865f09b21fa46ac81090aee4eec37285fb20c6170ca4f91ee810301dc091801f023e003404094c70202049e1c581198cc2078405184d9035e23c45834101801a007c08f94c7071601dc08f801f12b6048c0f0800d0102531c08088931cb6356429f84ed021a10742828118821b07849d886e50aee20643834081803e047c00694c70716003400f811f024601dc08694c726aa256c33180a31d5202046ac85fb0dca13b42e188cf0e321afc26083651065048e006801f023e048c48d410da922089c19f810d0105048e2b994c68107296c041411fa3aa01da089c665081e3ba2084c6670c3d040650683a1159101de03b801f26d60034a75856b295d02ce574856b15bd020e31f8ee08103028c08790a723d501f6678856b199901460ed83e6808b1c24311949c808717745b1401f8086) (ReplayFast.packedGroup 6 0x1262019c6c50ac231e4019808589ba269a03fc6d7020d00ce36294950dae159c0c08bcf013625e4042865f0d2611e448e8495018a03d407980950d6a045405d86410cce0acc01983ed0c76094405e80c300fe25746a784411a9901fe6928d1b1a3a348c690807f0942018c02a40c38e461ca43d2871d08ce36ac4058db8817b344c6b884411add02ee44a82b68137197c05d80bd190e1c0c19080c305d20b8c04d89a6818702f432f870324222924643936d054e0b4c04140bd8176197c2ae914a817702ec2b086c5218902ee1579211014d027e0068b0d013e2abc00686d70e06198c061409f857e0034010809f132a02ce09694c103c23c3c879409f801a02f203ec00d06a100965b4802500f700342fb406b853e065a02dc031003a08b202ac80b01d61dda021c2c7056900b66a98702804301f4010839b072a00b2010c02100fa0ddc02a800929d500b603e837700aa00840048043002a22aa010c05500b6196c016866922a201f4010834d072a145a010c07b00b6196c0168021057e06bc8a8867908e2073c03e806b072a2c540d88c4b09c6183404f879509822952035c05500b6196c8a8807d00d60e64a75402d80b6008415f807b035e01f402a802d002a066c03e80550166316c1ca80ba805b031c03e805507fe0e6c01640c780fa01540598c5b0736031a059c07d0322016a03ec00d016601f479483a701e102ce006805517d501f6006801507fa0e8c078406b80aa263202dc055135201ac44e807b00b62ccc7e5839b174501ae00a8b3300b7015460889a880ab003402a806b002a2ccc1e9805a80d7065402ac05b001a0ebc5e4839900aa009c0d8405580b60ebc5e4880100f6008415f81af038e0f2c02d8e570322206402a879101b901a600683af0b5501566598ce0805b290c2b58a40804b00341d74021801a03e4059866300f601540128471004200b438a866d09663dcc36286c3295228246fa402d8cc607f48d981e303a60f12012c0f90166198c02a807b004a3dcc8d986c50d8e1b0411d806b04260cbc016402580aa009440083af00f9009602a81bd075e03c4373806907860f2c720802480d301ec0bd802581e21c5403d80f90166028c02a8e5316de06840e9811d037e04ec06c831f1fca478c152802508da0a64153820d02520f0c02180692b0904ee09d8b9f004106f60de8bc8838f106460241bf81f24bec05941bd80aa01ec07c944f08d614020d8cb5b0ad62d02059c055016600341d78ae6832708ec45c40f980aa064c07c4195801a06545d14193801a2e8c0c98195913a0e5c0038b328327080c03d4055801a01544d481931915015602a856b001a4d340d880550ad600345dc819529d506c602a856b02eb00349a6801502e9015602a8663001a45441384195802a0e6c4554193873a2e8a02ad50700aa02cc01383a30a9d0156059807b01f206bc0c9950700aa06541bb86af001106be2378fba83372c541ca83fe832f170c97386b905c106560068a3283272ad42b58ab683231b9c1e5870910321e44ac283f91fb901ee3b8800d002201ea0c6c5430291062e0068c2c82fb062c00689e102fa0054545417d831605f4634418b831627dc2b98cbe83174524674856b197d0466373811882fb00341d44179801a29420bbc3030ece00120b9c00d269904864ca8121177105be00692d882db0e945804169872e0e7c5ab414b94e60e6450c4149801a17f45ab940f1789051e395808e8287460c0188ac68273232444f4131801a093a095c2271b1604963178125041e52445504125950a083c57740358dce3dac3e6919706fa00d208cc0dd07964a02087cb3b072e2ea2086c00d2721041e0069372820b098c13c8e12820300340a640d785de094c92d409f8932125404f841481a300341d7800881430034004409d857243945224093801a2782043cbb90c5211c40438be90cce2f7c32d883f0ad21d2406b8bc5032a4544557840508de2c345dc8b8909da2f6405085c12aa61f42043cbd9017a2654078846f010e160c04e40878d2602f44ca80f108de11c432d88b1010e2e7438180930d8616142c080d10559035e41f8bc508e2196c26c85690e92248424c8aaf0c16014c49485b91cb615dc29f841f04161f445ec80af285d02f62b98bb8810f0f5c1358bed171202f458680c301ae15dc04380f197a215ac5dc40d7817a2c341a58e2b0e1a0a6440c88210f221e8c3cd816f082603c455780a323c6067c18293ce8187035c5d440bd87ae030c05e8aae81e32f9414f8bd9015e188c0334087810e024c5ce40c381862f6206bc5711771030e5ce802728462e2400a8a3b17da52b436b80c3222e2f92061c62506224a1c34c83cf041a1fc42bb836f1ed61b4c35b8708817b446c5dc86d101860a6414f8be5016202f2061c02717da0f1c06b80c317b1035e3b6878f21560ec458683492235030e05782c905963d7c184808917d228ec00a8b0d21561e5c41080c317ca199c8cb8bde81871e543f287930f9e02bc23f911923162ea42308405289102be10a8211161a005451d40a1842a434204ec093173a05dc5f4809d17ca196c8a391510d962c34904808717d902765dc809d0fe61c3c26086230d2d02763e992da81272ee40f38fe9226a4ec42608be517d22f64311840b0b4d021e5c483d70126206404394ab17ca20fca3b40938696)) (q (ReplayFast.packedGroup 6 0x25601481b90d0d00a63618029117606e404a402983021b5c09f80290272042c0c341399c02042e4c39042805304fc0c0802901f61b04362810b064a380409c89870e69042e0148159027e060401480fb0d821b5c362959b021614cc4c3818796f6041a0c0c029051a18ea09fc747004104e629287fb2b3500a619086d700520cdc113863b0c3e362c096c0690249004e36188bb0012004a014c6a900520c8436b8173020e03f4049829300b64c34308823e825311346e5412388b23712009c3210dae004c3ad956d1b15044e02b900e813b11342208dc1007e0fcc2938d4c8053044c014809d0506155400682fb049e00c447190df045e061a04ec2fb0139044e1b0828101f645d2014c2fb00520276006824c80530bec1418131067200a401881131c02566c26a90870139048638082e71361044ead3940681ff15c407f40f3a61a04fa078c58f065d031e34286ef0b1e33da042c023149600540b94055810a0152060c08501e102f6042869a8163021455e409f810a3b7203ac085248d000e04280028093021439d4027810a3f82012c0851021008e012830300450096012802304a200347959592804b009c128800d004606540798113004a027c07981b9073e2dfc3188027013e03cc128800d0046553c1cf802116920304094857109da02f405883db16d61b9c20581b10089009e04f80f3073e0e6c59640238046044c128863e8047027c011826304b609541be8ee3018e3e4c7904023804601b413c89d91c223664867802300da09444ec8227000e008c03689d91c220944089833f059e027c1cf839b01e600340dc80c7165a44c46d2402384a2008c08380270046048470d809f073e0034024815122be369477c4049824204e404f4023800e048470d802303d2555a011c12104a2386c8348e75013e03cc1cf90bb00ea008c0248ec103463a540c7897e8243044c04f839f2add044e08980070226234c04f839f073630fc010809f07360e7c0898251016604ba089c1b9013e03cc1cf839b165a044c128863b0cce4b5c04f839f01e62dfc07983db013e0e7c5b581130c1609440928aa1237a1f443c780dd163600cc7dd81230179044e04f80f3073e0944090810711362dac96b8227024a2a8433383db0c5646f43e8878f1c3e2dfc06e8b1b0066044a090c251001a4cbc090402384be027c0aa813904de008a090c09f01e60e7c1cd8251165a4b5c113812502fa20ec479409f813e094400681da813f0084128800d06c6001c04f8009024204b4a60911b03c20d541a981a31e1e41a40c085488243001c09041e3800e01a2079c3a501e5076e0348b0d01e709440798021001a0e5c5dc800d072e45240ed41df8aaa00820edc5731329060e2928f9e82d30a5470881691fae0fac0ef818282d3001c14a8068829701a451d40bd801a02f205dc025017601f2094c12902d2052a094c00d025228c20e9c3e5020d074607e840b02e5073e00a8635038f0cdc04941bd8962092a058c5cb0161021600681c7037a02141d183a710ea005442741c7810a0e740dec1bd001a02141d788a7010a071c1cc888c838f021400a839f10bd06f6042800d037a228443c839f002a214a0dec085001a0e6445041b980c20082042c1b9037a23840e38899002a021443141c7837a0e5447041bf801a1d9a0dec903235215cc42341b9801a22ba0d8c3790b9103f60b780fd16d506be83282e8817f02fc4f8844d14f1035e07382ef1f52035a0d0d4770ada33720cdcae5075e2b8a09fc40f082a014c09f419799ee16d20cad2a507c903460688a0a831309a4021418186e2058c1aa90f482db05f400683af012504ee55583af155d04a6006816d178902161d08084824300340c4410f801a193a086c6df1051041600685f081ff003457e40fd801a4d72034c069021901de316807681f3003407f40f3801a4fe2012c02516f903c601d848881d70034a5e40d584ba0b6a03eca8f00fa295c0068f6080fb001c03e8a8e818f041471a82611df103160618b63001a0ebc5ad40c3801a09c205dc00d072e2fa2032c7bf0d3101862c1831b018e54cc259806101aa0194061955e80cb031ca9992090d820792030c0c72a6646ec05d91bb018e54cc86d80c500c2160c90486cb0de615849bb91710c6e118486d816301fa0f1409e8009046e0192062c027018a03ac063953301e2121c2c186692b0220dc94a955f0ba243c431b82370cca192c45940c581e21a04063953300c219a4416815f237623ec37e835d004e0312078c0c72a6620b407892090d961b040f940f181d6031c90495330b061b2c2b0802702664e0a075c0c7105a54cc2c192090d961b042b081f321de192c06395330b061b2c2b084ad04b246ec5e383c10971033669580cb9baa10ec6e540c7801a031c2c187110d9619d433b937703d60ee2063c1eb0b06018438886cb26ee06e48dd83c50012158409e90db22e2118411b863700cb04e40be86d917d22f140328b79048d031631b8c31020d01860f6806107c5030e2c1848727621a2a030d5330186160c8dd86ab02060d7418d8061090e1392061c1ed096654ca045c2090116447205ec10f14c502ee26f86a2814f0484586409b801a1eb204ac0cb019a1a42042c39b013d00ce32f936f006611c432f914b0aba1c0c36b80a68067197c381865f0d8a31e42b08033010a) (q (ReplayFast.packedGroup 6 0x2bc14182890032001438086d70882111421d80bf1b0a37146ca8ddd0076103c84c800d0aae11e415a85a1009a122c30080f5029a357c1c080cb128e05740f080fd1a9e004405340cb9abe01b436b8d7102c6032c1c840f58b421b5c006806d034a07646b885b9248a0364065c185026502fe21d844508820944057860b11da001418286d70d660d74117955f00a20ca40ec80fd00f605cc0a4869d231213b43f980770fa61ef42f085070ae604741b4916712fd02be0368019008e103c23c80af1932123c15a8d44815f103c23c801908b2111c6e780ab891e0ad469d404780da007c0654019800a1b0c36086d7057e006402d82271f264c34144827b27a610bc0234019857e014400c40a988b611446e540a59b8e114c6f2404f8036406c023c0cd003f007c85f8d20803f10e42238d1e8037351469d84471a19002e08f800a8033007c00d82bf000a1c0402680a500320a341408047021636546f086c30d821b5c6e786090bca071c11b4019814a006c00f804d057e013c6928dcf088e11146f08ddd05060062052c01b003e013415f8093009e284c00f82bf00360134049804f050602a400cc0050aae007c15f801b009a013c07a86d7001a02ac9d080a524e6006405f80d90fc216e407e81570022072c05740d98b5e53a2055c01f057e006c02680f5235242f2054c0f5000a1b5c09b909924e600340dd91a9033216f40888d750185013e07a80050e023e7c5aa8495015202ac00e804f085e42b421580d9000a1c3c2ab82b92b4a18d41a14093800a1c044bc80470126042e7cf810996aa1252049c281051a1b0c36086d70c1204246ea8237066e024c30880fc82130a3438086d7087e10f46f2815f005a46a401f808b883e024a026c0050e0234fc0458d39081e05c424c8d3b07e6110420a804d1a19022e225844d1a8a0a34686401f857e006c00f8035910600d46f08d4520d23264695806996aa04a201ac6d714b6042419e81251a6636148349478803f007c3558a5a803f0afc993801e8037006c0028035057e006c00286d7012e04946c38b0b020d00d62ab86d723aa041a00fc6d700d2007a00dc03501120afc00287010036042c028801702e2103c04581210246347a090c45308963492045c0050e02022415f80350036042c028801702e2103c7cf860b05f21b0c36082810116113c22581d70cca37749e985d102be10942a6408b857e1b5c6e28dc308aa11f46e382a102be17444e4808b1a95005e3808dcf089611646e080171a41042e028801b01120014380810b1bc237540b8840f1b96113433284491a5617441508de48217006c04487010dae0a0c146810b093a04846928d1f0902199404d91a90ba10486002804b24a1042e04480050e02103c0b88d211b02364c06f906f01731c8c7ff87411b6d006e17c80890e0202e421d844100a2006c6e240b9811202e4028810a823f4754117410b85f21c0405d828d1a4a10d468f801b881e12641f98415003655e205dc7011bc234ac21a80171b9502e60448701087210fc0288dc51a4a005e207909911c6013400b405191da0d740058051045d00d604480050d861b04380810b081e42640b88121006a182c22388e30172047c140804d0c12355411b86ab093100d600287010112042c2078171024200d408f80b9088202ec1628d8b264e361205dcda3264e367a05ccd19058a345201ac0050e020224085840f02e2048436b803527d647540c68172806b02e405d8061006902ee20788ed0d821b140c940b9817604ac20782bf0d8e02e409c83bb2132103c362890d08d2419a09cc00d000a1b5c19b8033027102e600680050dae3eec05c8337027336940a48dbf083e073a05cc00d081e1c0409c849907e6105426180b903c200d209cc6c50206069c2b091a91f2e16b46d28dbc82571c0420786c3025502ee380840f0d8602ec095c4710cad02ee00680bb0011042e04480050e02042c0958171024210e409c412b800a1b0c3808665025617440908f9f0cae00348d480088273042c0448701087604ac24e8139058a368c13a8d188273362c13a8d14825710dc21d82bf0cca174409582c51b0e0a8468a412b9b420a8468c41219b020b146ce410b9afe0b146cd40cf803e0c8406740978dae01a2009c6d7002501fe1bf8b9c80571b5c061401381861b5c0a485790209001605d8005001a01fc01583250c6a0ce43388013027e036a04ac6d723c900ae01582fd1f1e025483f8034812b13c44d8835c806b1b5c0c5402b80fe1b5c0b9802b0512048401a856b01861d1c2aa835d0b6900d636b817300fe12fc2b58e0f0e8e030a015c6d702e601ec07e807f063a1c04015840b0c4615ac6e580c3081e1d1c2c383871c1d00ae36b807b0dae05cc07e87010816188c2b58dcb0186103c3a38555070e065a014ced70055001601486370009007e36b812a800b2a4c04a810b001a007c0be8029060a1b0c36087010d8a00d405d8f8b229a0bf400284bd02ee025c9378735262502ee8ea8020806b008c00686d70176052c5488035200d042e0148236812b1b5c07e8029229a14ec010401f8dae007c006816d16cd007e01486d7027214bc36181b900521c0417e80050e8606e401486c30e02025417e86c10d8a14542be801f021504e60dc802905fa1b04362860f003e1a3c8a6810b897a49bc29981591931) (ReplayFast.packedGroup 6 0x349434a863f1a55019601a804d00fa003c94780790c7e37840348064809b01340448d1504ba35e2044c26901a501360028d1b1af6095c6c64035800a1c0436b8035011218e430e91a7009a362c171812c809b001438086d703f60132044c005011200d431b82968113003401a91de80f3003c31f8c98806b181401a800f0bea326203bc6551f6900d601a800f088e11643028dce806b003c692843f0c0a3482007c00f0c1600d4002829714b501966c580050e021b5c174812c80af18147b79182809f001414b811b051d003e00286d7001e074a01dc0051b5236dc6b78f8d1a75003e0078035000a11ca016c0051a3611446d34025895e1c0405490b7201e142402b81450059003e01d804f0c6e34ac6df8de700ca003c6f2844501523e246ea400f800a36cc69580351b1609a417887010b6635dc0078127122a14946ed8d6309520092007cd2b006a003c6c54065806a013c31b8d2b1b1636fc0028db300ca16cc1f48d7707ba01dc007cdd5001e011a03bc0851f12372c20382bd1851019601d804f0c6e34ac6f284451baa12bc322404f89c200d40028701009e0ba407b848f09ce18dc25780cc809f1b0401d87110e02013c032855926dd019602786c100761c44361870100ca15f405b84850c6e437c0664067800a039c06f8d3680cb1b0401d87110d0d013e23c803b006a001424f84af0c6e013c6958db31b1636fc6f3803701c60b1c02e82f1036e22d201dc6371a5600ec6e5804708a245bc052403b9f1218dc01a8d8b1b7e37547cc800f9a5600ec0028db304d20bc43808d77035601942538ddb09160fcc2428d450822003c01640659a5600146d980e7016101361158226806b083426086d7005201340328d1f00ce106c257803500f603f431186c10dae03f40b985e10fb21ec422e853f01d6150c0a481451a9639742bf814f0b6d019e0028da701ce1b5c01180471b8209fc31b84451b22178c6e382ef01ca50a41f58d6d0eaa05cc1ef856b018607342d681ad1b91019636b8059201e0194690930d00b60afc207802308f202aa032c08900b201dc69183ef094e001468d804d041a1c0436b840f261a11e41c3848f00b60b94686829900ca182c13f8d17002e0c0407e81730ad6019c061846519ee1e8403c40658dae34ac00b80648113103c36b804d261a016c15f8059201e008c0028479091e0ad469b84450036350413f863701ca34d42f18d3107be035203bc3f324d1014602c80050e021b5c11380c9221a105c24781ae809b1b5c002800d020e087c31f8168806b00147eb88f88053005c00cc6d703a1005e00283e480171b5c07e8173081a026a002c7010dae0014476803505fa00a4305804d0032005c25e93d1216e002c68f81210ff61aacaaf817105260b6402d400b809a014400583290d5600a436b806580f6188c07e4051809a3e4c00b8005097a42dc8c88f9f083600a401a87010dae125403295b11b0a175c33280510f31019600280171f2612f485b8019005211542258dc71b2235fc0af81591a96356c2e98db4802f006402680290c1600d436186c10c1208dc19086ab00ca34846e78093002d01960148237009a0cdc0444019809a00a401a801911da001436b8d57050209ec690801f1a2a10fc221840f213234946938479091e0d7411785b31a1a06942d08d13008207246ff818516b2343a026c0290032187c52d83210cce0cf44374029805201341418882809b00a401a804d1a5500a600c80050dae00a4032919100ee375400680890652066c20f816d15d9022600286d70116052203bc6a90c6d0196014803500320224144828d0c6a345468b800d00ca0ca4050813a80cb003400283050dae01ec07e8173029213b42058543231201dc0578b0d06d2019428340af806a02861be8d1c811300a417e803511da001436186c10dae18249e98d2b097a0fc48aa8dcb00a2022419481d0811300d469580fb26220902028c00d00320c8419b866700120252014c035000a1b0c360802911064f4c695801d212d00a601a88ed000a1b048c8863b1baa34ac83480bb06ba1aac259822f005228840788f8a809b00343a54035809a0014380803502e22d547cf80512202125436382d107763dfc01786c51219014602680050e023e7c01a817116aa014424a4035800a0134025840f009a01b401a8287011211640908dc4806b00d4002804d00320c8419b91910cce02bc050857115bd00d60268035020612bc05a86ab09c902d6002804d006a49e499380a9014a155c0818f9f0e9202d417e8340816b01340028035264e3e7c93c80a9014a155c3a48a5b0e0205c43a786c30cae12bcab9810311da025c06780c72a520cba01ac005009a3e7c3808035021205c201ac03511060064207808914b60c844ba40898252378201ac883000a01347cf8479081e00d41908a5b1bb6378423d8dca806b11e420786d7044e00d4044812d1af902be00c8005159a2b5c5698ad5021a2b3a026c04d015e02d46e784591106375205ac0af009a006436b8441088e10ec6f08dc50c7e103c1908479044e00d405a8d84815f01349938023015d013600c88ed04a202bc1448283009a36046c980b90d6618dc2f1835d045e557c0ec84791ade0ad44b080511a761c8c1688fff03ee367205cc251015e0a240268d810506364c01d8dcf01d202e4037404d84a2)))) (q (q (ReplayFast.packedGroup 6 0x3c3498269003701546dd40039ae200146d683f30916149c9868d3f1a9e36140c783191b75000684c8441002e11e400580050aae14840008dad1abe000c6eb83f309164c3469f81891b09000e22080051b5a003c38085cf0a1242641c38461094e12640298415006200a42fa801b1b2a06940014029800a56f431d806504a236549328dba8037002c25f800f0d8a19cc06d803301322432000d0990882111c00b800b0aae14840028485091e019c0008db30036358c6ed8037094e36fc17881b3018202c40148d8a800342642208017001e00cc2478067090a002c2ab85210a124264380838708f2003c00286c50b2a2434041818505d600046d58d3d006e023c39787251c46205c6c1802984a20142000c06700ba129c1f787570f6e1e843d48725009210842f1863b04a2205c0008d2f02ba06a4698401788f2003c00286c51bba36bc242848f01ce37646a08037006624343ab8185028d004e13b8269009a17e46c5400b802e1b5c0b98013001600a4015840f0072055c0a7803f9b8e352c2a18144807300146d38dc90dae35b40d683df0072352c0a985b701d6371a01cc6d701fa008c006803920c2061401f402b8056003c36b84d90315002e002800b07ca0062005c00f0056004c36086c500b214dc937800b095e001402f80571b4d017e02f840e80af00346ad81b520e2015c6c8405f80561b142428560801712bc0028db10046002c23c805f1b922d541f8930d1a86010c6c4405f88a61a9c6f3400b800a103c294800b1b910166009802b001e016402f8de300d2374c2ab843b09b2103c6e44069801a001425792790862155c6e4866709b23f5c004866480bf0164009802b088a374c93c84511b910166009802b00b2017c03484451ab901a693c84511ab5017e02c802b001e017c6b04059802600ac0078005036a01642878513001a017c6d78dd120e2050c6cb405f8aae001436b84d91fae026c2b8817280b3001436b83e50291004e36086d70d8a34a40098d1100b2349c29b850f27d616dc0f6814880b300ac02c800f000a155c26c85b3081e347c005c3eb001501660098d29005649bc2aa84af0a1234440da86d700b2344c0ae8ff11a1e11e4a7d873f0e5a017c68f801703a1017e0028d1b16aa0fc49868d0d0122345202cc0051a361b5c0e283df07d6058c04280fd0816044c68f40139a521b5c02c8d27002614240a28d0f006a053c68985b70b4a030a009c02b00b2003469486c100be343c8618035126a1c44009405f80b2349c006811d028a06ec286802f1efe348202cc00d000a1b5c0a981571a1e0fac0ee80fd03be45c40ce803f8022359a015c02b00b2017c28480691a22349c01f81531a1d01a6002800f0b9e016402f80690a1200ac03c8ddd02a600fc6a74079800a003c2e7805900be01a4284802b0d821b14220844d00f20454541803f1a9901e66e3852500dd01a66af926f022a11346ad405f80b200ac00780050b9e012c02f8d111a4e3b142ab405f988a155c2dc81571abe11046ae4059800a003c02c85cf00be012c034806f00561b5c03c8d291a4e01f46904079800a173c02586350dae01e42208ddd1bbe01f62ab851311fa052203cc00d000a1c046e98dd11b5206d42ab90710b7207640f58d930606093c09e80310c0101be6e08dc50882347a034c005001e173c02c805f00961b5c20281410aae23f40e8405f80d201bc02f81b51bbe1134694406f800a36b42268d1a80bf001400780590b9e18d409a926f122a01a493b83ed0062142402f806f1a4a34a4691804f08f601e417582ef0262345a03cc4a520f20122037c44d1bbe375c254806500063652034c005001e01642e7813524de49dc01881150a1218d46e28d1f1b4e372425281b500063644032c303026101660078023000a173c31d86710ce6025c5368865004215cc0ea895080571b04362853f0b6a00ac09a853727d5013e0028058805700ac0274059ab7a03bc68d404f8a7e16d40078d25009e00f46a7404f8a7e16d400285cf0d821b149f595a3022a2a0a015c53f0b6a115c6948d11005600f401a8d0e807b051428493ea806b00140a783ea8057168c015400f80ca00d4002828f007a013c68f9099081e01a40078d2501de00d468b806504a21c0436b930d00b200c41f883f300b6348424c8a9505a6128c21e843f179e34646938d2b1a1e18dc2f1800d007e045c28481a50aae053406c8d110a2634a2027c00f007a349421a844b1a421234695403d80d201941288035001e01e46ca82ef009e3714ad1843b024237746e78de10c6e178c6e2803d000a56f4362800d00de1c8c7ff82390702357c0c191730acd013e007803500f2365400295bd00ca094438086d7081e426403e8dcf088e378431b85e3009e4c3402c803107e6016c24c8a9505a62d646cf8d4f0efe1d74860407d806a019400283f1261a0a3a03cc035089a110422c80791b32364408a8d9280f31104034806504a2003c0278a810c6e178c03c85f324a101e638086d7081e426498680592b1a00c41f9805b09322a5416981331b3a35343bf875d2005013e027806480d3003c0028dad1a36113422084591b4e36a408a8db280cb0014011807d00ca4a3c31f8db280cb008c03e800f00ca01a403c928f0c7e378203cc63f150101a6011807d001e01a2032c035009a01f4007806500d3) (ReplayFast.packedGroup 6 0x38f2008d06900220b7471e8ee91c463c9a00ec023001600740028efd294d00761b1817306c6002c002801c803715c40c8809a8017002c1b1914902e615c47dd846f0135002e1b1800d229205cc00c80611b4a006c2aa81a1081600741b18105001a002c000807b008a4baa00ec5710135006e0f085bd0b6e003c8a4857f02e605242a1840b1f563cd200cc429235205e400a80fc8003000485140178002156a009c001249100460008ff8801f00043814009802600240088015002e003c011839d0b36043a008c0150042004448080b28013005c009800f0372189c008800902ea03e41d1839d0aa203fc2378cc715f1005e009802100c2189c008800f001202142a8840b004603e40f0857123da201c3e987bd002e11bc7ec8a29002a2c4441f817f246213b429593430a0d005e04d8015021d004e007816f002a05e2007c00f07320ebc8d48f78801f0ebc0038b050dc2003c5b48013226e203438f862d002e03142668696802f452400383af12ee15cc5a040138aa22d02007c1e3000e0cdc0098007075e4b5c0f18b0511fa2a740dc8b6d018a003c19e83db23da201c3c8856f01ba25dc7dd8b168027154c7eb80c4801f0004491400b80024312002c0011ee5000e3e98caa8003000403680050dae00340108fd7003203f40b980030372154407c8627002247b47b681e1101a15dc3d7845f0b71000e00086d7000a00847eb810700e601c40b98019001a1b04362800b001e0784009815f02a216f42db8003201e498c29c819f029206f42a183030a45004e010800f03c200147eb80010032068c0098159002e16e49318002802f000400981590042003c0f0819d03461b5c0028fd702e6002c083807301fa006400686c30e0212fc2d681c10006036c4d3840f09160c0c9b78477055a05945c4809517ca2c340408b9c8027008400781e1033a00342db92bd02cd003e01086d7000a3f5c0b98001020e01c400686c10d8a003c84c900f16b2004c0b081550a7205242a18d511ac2029c1bf8dbc80271b5c00280211fae00340098d67014e0e544bf86d7000a00847eb857302e5004e36b800500423f5c007909916b205cc6a48d4707be04ba007c0210dae00147eb8173000200646d3800f1ada0f7c6b38d4b02a2000a007c00102c2056c01f400b8e020e1c74889ab0e6d000e00680051b4e35b46ad8db507be01fa000c00b001e1a4c36b80010026114422d80030976005c00d8025038614b485490b10856413c01686350cce00c4017801d1b224434068814d04ba35fc5128a8506ee085406b400380420004009844508a2115c007800309b2373a00dc0210002004c29f800b001e005c2d8816a802f00142e781152b45004e000800f0dae005c0098d110036136401e8d0f006a03aa00dc0131a220004005800f081e347c21b86651a4242c4296866701a1004e00980178002003c00285cf1a4a10f42248d21022a347a009c135000214fc0b5800b000a1b5c2d883e501d5000600780011a4e006c69080131a3e007c21a8d2b0d4e3492009c0011a4e002c84c80131a22070c29081008027103c0008d270036348403180051a36004c00b80290056123c029848b1a4a10540278039004e0bbc1768d17037e3462013cd151a46128412880051a36003c349802700763464076871d017a347201dc00f0066081a013c2510016003c34980050e020afc29882e3004e06944d3403980a61054207801704a2426436b805b04fe028c1698d1716b2346468e90e71a1d00ae01480010026005c1288d0d081e11e40028d1b001e1a4c38086a709320fcc98680f31a2a232c17782ed1a2e01dc68c402980021c042078d270036348403180051a36003c34986b51a5612142478d231a1a129c0718d1d0366027a00bc61f0c7634aa009c001002e008c00940178bc6103c0028d1b0016003c36b848f00a6122c2e78d25082a348c31a84bf0ce617d402784a10192345c68a8075034a06a460c8d128027103c23c80010016003c36b8013002e4c340648635130d005e380840f08f20004005800f000a1b1c36b8013261a016c064803107e60b9431a86670cde12643f4957509ba19ccac5892e802734340028d1b001e1a4c3808d1505d2232c17782ed1a2e34643338fb48003002c00280010976005c00d8daf1b8e103c5aa83f11f0e11e46a0930d0026010c6c3401b8016003c002851d005216b402585ce802f00042268017003500a628e85568037002c00780050b9e07c46ee40178372114c0058001001e005c3538de4802f12ec36295910a3a16b476d4001801e000420780470006113421d80168007103c00140018002000c21d800f008e113400bc6a71b9d000e023800f0d4e01ba000c479000a1b5c0008dd11b52000c2478d3b002e0ad415f82c70c06360200bc0051b52094413480511b01000e0028da901ce1c04005800f0b9e000c2ab85211aba005c24c8053082a00c400d8d9304ba49946db401b860617d409840178aae142404e8dce800700146d4800b0b5e35bc0018dcd07e6122c293930d1a7635344f4818f04d200ea001c5a11b9e003c00287011b52039c23c869308c2128426886010f760fb43da846280034264380805d0016003c2208017000213642d780030c02375c253801b0052361200dcd71000a36b400786930dae0324128801a805335c40028dad00ba)) (q (ReplayFast.packedGroup 4 0x14c01d80118322010a001c001007e00640108061005e000c2b9803b00d6003400e40038032000401f802f006a01ac1e5800d0049000600680530052006401f82150002014c0198011003200a401080030ae600941ca943b0b3200da001c00b00a600cc00880190b8600a40208395010a188c00185da8053008c0188015007a00a2021c00d00a900fe0268573007d00f62b98046805f0084030803d0ae600ba008c057002100c60278573003d009e0118030803b00f402083cb0075002e0068043001601140118395004e00541ed40098012007200cc0090031015e00482a280ab0024043405380121b3a028c0091675013e0048950809b00244b3404b80122c6a024c0091619011e0048b48808b0024637404380122f92020c009177100fe0048ade807b0024666403b8012302a01cc00916fd00de00489b8806b00244d240318012291a017c009140500b60048a62805700245504029801225fa013c009151900960048994803f0024536401180123322005c00910b6002c00880208017002442d80210012007c00583da803f002400a802315190026006800880270054059401184060014008802307090046002840f0406079c2d082bf030a0f5c0098a5b0c7e3b34056800f0ea61d44392872d0022544c74580e1011a010401b8ee911ee) (q (ReplayFast.packedGroup 3 0xac02381b90002000c00785710cb60142000c00b008e001c00b8000800f15c402840058012002c0038004801b001c004c001001a004400480208023004c00880190095004e00d80150026008c00e801e8027006c01089010025006e1d68047009200840308005007200ac00d80028017002c01040138026008200ec5710059006600a8026802300440bd83bd02f6003c36985670ca20efa008cfbb02f60d7c00783bf077a0a9c16b86d3033e159c2b184b71ac9002e0048000800b00140288571008d000e005804b0072046400680488003014c0028001005e014c001800b003215cc00880348033000c0058001005e) (ReplayFast.packedGroup 0 0x680050016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33735 : (runProg 6 (evenMask 217) (s33735,get4 s33735 0) p33735).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h36 h46 h64 h76 h94 h95 h100 h106 h109 h114 h119 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s33735 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3839,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),(R Z5054 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),(R Z5542 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u119 Z2656 119),Z6788,(R u119 Z2656 119),(R u119 Z2656 119)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4276 u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1002,(R Z5179 u114 114),Z1002,Z1002⟩,⟨Z1937,(R (R Z5715 u106 106) u124 124),Z1937,Z1937⟩,⟨(R u119 Z2866 119),Z6990,(R u119 Z2866 119),(R u119 Z2866 119)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4582 u106 106) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u119 (R u71 Z1171 71) 119),Z5318,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u46 Z2149 46),(R Z5866 u124 124),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u126 Z3204 126),Z7628,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u109 Z644 109),Z4951,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u28 Z1349 28),(R Z5421 u106 106),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u109 Z2429 109),Z6374,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z902,Z5084,Z902,Z902⟩,⟨Z1791,(R Z5584 u124 124),Z1791,Z1791⟩,⟨Z2677,Z6824,Z2677,Z2677⟩⟩,⟨⟨Z292,Z4319,Z292,Z292⟩,⟨Z1044,(R Z5206 u124 124),Z1044,Z1044⟩,⟨(R u7 Z1981 7),(R (R Z5759 u106 106) u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u119 Z2905 119),Z7225,(R u119 Z2905 119),(R u119 Z2905 119)⟩⟩,⟨⟨Z459,Z4670,Z459,Z459⟩,⟨Z1212,Z5343,Z1212,Z1212⟩,⟨Z2222,Z6002,Z2222,Z2222⟩,⟨Z3341,(R Z7703 u95 95),Z3341,Z3341⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4975,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u28 Z1405 28),(R Z5454 u106 106),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2454,Z6478,Z2454,Z2454⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4106,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z950,(R Z5105 u106 106),Z950,Z950⟩,⟨(R u36 Z1825 36),(R Z5616 u106 106),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2719,Z6865,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z319 71),(R Z4432 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1077,Z5238,Z1077,Z1077⟩,⟨Z2030,(R Z5782 u106 106),Z2030,Z2030⟩,⟨(R u121 Z2949 121),Z7421,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z522 76),Z4908,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1231,(R (R Z5376 u106 106) u114 114),Z1231,Z1231⟩,⟨Z2243,Z6086,Z2243,Z2243⟩,⟨Z3425,Z7798,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z746 71),(R Z5006 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5477,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u57 Z2509 57),Z6602,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4168 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z978 28),(R Z5142 u114 114),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1871,(R Z5640 u114 114),Z1871,Z1871⟩,⟨(R u126 Z2813 126),Z6895,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4463 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1123 u94 94),(R Z5276 u106 106),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2077 u100 100),(R Z5839 u114 114),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z3022 57),Z7520,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4931 u114 114),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1282,Z5400,Z1282,Z1282⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z6218,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,Z3501⟩,⟨⟨(R u76 Z797 76),(R Z5036 u114 114),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5502,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6682,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3860,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),Z5066,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1724 36),(R Z5548 u106 106),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2663,Z6798,Z2663,Z2663⟩⟩,⟨⟨Z247,Z4288,Z247,Z247⟩,⟨Z1009,Z5184,Z1009,Z1009⟩,⟨Z1954,Z5735,Z1954,Z1954⟩,⟨(R u119 Z2873 119),Z7012,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R u1 Z389 1),Z4603,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1193,Z5323,Z1193,Z1193⟩,⟨Z2189,(R Z5871 u124 124),Z2189,Z2189⟩,⟨(R (R (R Z3233 u55 55) u61 61) u64 64),(R Z7652 u95 95),(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R (R Z3233 u55 55) u61 61) u64 64)⟩⟩,⟨⟨Z654,(R Z4956 u106 106),Z654,Z654⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5429 u124 124),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2433,Z6390,Z2433,Z2433⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4072,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z913 u114 114),Z5088,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1808,(R Z5602 u114 114),Z1808,Z1808⟩,⟨Z2681,Z6834,Z2681,Z2681⟩⟩,⟨⟨Z296,Z4354,Z296,Z296⟩,⟨Z1053,Z5215,Z1053,Z1053⟩,⟨(R u7 Z1992 7),(R Z5770 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u119 Z2911 119),(R Z7258 u95 95),(R u119 Z2911 119),(R u119 Z2911 119)⟩⟩,⟨⟨Z472,Z4695,Z472,Z472⟩,⟨Z1219,Z5348,Z1219,Z1219⟩,⟨Z2230,Z6018,Z2230,Z2230⟩,⟨Z3357,Z7713,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z710 7),Z4980,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u28 (R Z1415 u12 12) 28),(R Z5462 u124 124),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R u46 Z2469 46),Z6506,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4116 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z966,Z5116,Z966,Z966⟩,⟨(R u36 Z1829 36),Z5621,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6879,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),Z4442,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5245 u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u36 Z2041 36),(R (R Z5786 u106 106) u124 124),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2955 121),Z7461,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z531,Z4914,Z531,Z531⟩,⟨Z1235,(R (R Z5380 u106 106) u124 124),Z1235,Z1235⟩,⟨Z2248,Z6126,Z2248,Z2248⟩,⟨Z3445,Z7808,Z3445,Z3445⟩⟩,⟨⟨(R Z780 u12 12),(R Z5010 u124 124),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1560,(R Z5488 u114 114),Z1560,Z1560⟩,⟨(R u57 Z2518 57),Z6618,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3750⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4202,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z982,(R (R Z5151 u106 106) u114 114),Z982,Z982⟩,⟨(R u109 Z1899 109),(R Z5645 u124 124),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u119 Z2853 119),Z6899,(R u119 Z2853 119),(R u119 Z2853 119)⟩⟩,⟨⟨(R u7 Z341 7),Z4535,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1128 u94 94),(R Z5296 u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2082 u100 100),(R Z5845 u124 124),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z3032 57),Z7544,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4936,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u28 Z1302 28),(R Z5405 u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6306,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3519⟩,⟨⟨(R u76 Z801 76),(R Z5040 u124 124),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z5506 u124 124),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R Z2635 u55 55),Z6713,(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3868,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z877,Z5074,Z877,Z877⟩,⟨(R (R Z1760 u100 100) u106 106),Z5558,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u36 Z2669 36),Z6807,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨Z270,Z4298,Z270,Z270⟩,⟨(R Z1018 u92 92),(R Z5192 u124 124),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1966,(R Z5745 u124 124),Z1966,Z1966⟩,⟨(R u119 Z2877 119),(R Z7059 u95 95),(R u119 Z2877 119),(R u119 Z2877 119)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4652 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1200,Z5327,Z1200,Z1200⟩,⟨Z2198,Z5962,Z2198,Z2198⟩,⟨(R (R (R Z3260 u95 95) u125 125) u128 128),Z7668,(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R (R Z3260 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R u46 Z670 46),Z4962,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R (R Z1392 u92 92) u95 95),Z5434,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u109 Z2438 109),Z6418,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4086,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,Z5093,Z917,Z917⟩,⟨(R Z1816 u100 100),Z5607,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u36 Z2685 36),(R Z6850 u95 95),(R u36 Z2685 36),(R u36 Z2685 36)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4364 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1064,Z5221,Z1064,Z1064⟩,⟨(R u71 Z2012 71),(R (R Z5774 u106 106) u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2920,Z7265,Z2920,Z2920⟩⟩,⟨⟨Z483,Z4707,Z483,Z483⟩,⟨Z1223,(R Z5363 u106 106),Z1223,Z1223⟩,⟨Z2235,Z6042,Z2235,Z2235⟩,⟨Z3382,(R Z7770 u95 95),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z719 7),(R Z4985 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5467 u106 106) u114 114),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2489,Z6522,Z2489,Z2489⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4138,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z970,(R Z5121 u114 114),Z970,Z970⟩,⟨(R u36 Z1833 36),(R Z5632 u114 114),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2755,Z6886,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z328 71),(R Z4448 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1105,Z5261,Z1105,Z1105⟩,⟨Z2054,(R (R Z5805 u114 114) u124 124),Z2054,Z2054⟩,⟨(R u121 Z2962 121),Z7484,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4919 u124 124),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u121 Z1268 121),Z5385,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u36 Z2256 36),Z6154,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3470,Z7823,Z3470,Z3470⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z5015 u106 106) u114 114),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1575,(R Z5492 u124 124),Z1575,Z1575⟩,⟨(R u121 Z2550 121),Z6638,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3775⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4253,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z986,Z5158,Z986,Z986⟩,⟨(R u109 Z1905 109),Z5649,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u119 Z2857 119),Z6955,(R u119 Z2857 119),(R u119 Z2857 119)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4564 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1137 7),(R Z5305 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2123 121),(R Z5852 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3056 121),Z7586,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z625 u45 45),Z4941,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5409,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6330,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3530⟩,⟨⟨Z808,(R (R Z5045 u114 114) u124 124),Z808,Z808⟩,⟨(R u65 Z1689 65),(R Z5511 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u119 Z2644 119),Z6757,(R u119 Z2644 119),(R u119 Z2644 119)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z891,Z5079,Z891,Z891⟩,⟨(R (R (R Z1764 u100 100) u106 106) u114 114),(R Z5576 u114 114),(R (R (R Z1764 u100 100) u106 106) u114 114),(R (R (R Z1764 u100 100) u106 106) u114 114)⟩,⟨Z2673,Z6813,Z2673,Z2673⟩⟩,⟨⟨Z288,(R Z4307 u124 124),Z288,Z288⟩,⟨Z1023,Z5199,Z1023,Z1023⟩,⟨(R Z1974 u110 110),(R Z5754 u106 106),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R (R Z2900 u54 54) u55 55) u64 64),Z7202,(R (R (R Z2900 u54 54) u55 55) u64 64),(R (R (R Z2900 u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4658,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1206,Z5335,Z1206,Z1206⟩,⟨Z2213,Z5982,Z2213,Z2213⟩,⟨Z3323,(R Z7698 u95 95),Z3323,Z3323⟩⟩,⟨⟨Z689,Z4966,Z689,Z689⟩,⟨(R u28 Z1398 28),Z5439,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u109 Z2443 109),Z6442,(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3606⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4096,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z942,Z5099,Z942,Z942⟩,⟨(R u36 Z1821 36),(R Z5612 u106 106),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R Z2714 u114 114) u124 124),Z6858,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4414 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1073,(R Z5233 u124 124),Z1073,Z1073⟩,⟨(R u119 (R u71 Z2019 71) 119),(R (R Z5778 u106 106) u114 114),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u57 Z2941 57),Z7288,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4904,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1227,Z5369,Z1227,Z1227⟩,⟨Z2239,Z6070,Z2239,Z2239⟩,⟨Z3388,(R Z7777 u95 95),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z733 71),(R Z4989 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1490,(R (R Z5471 u106 106) u124 124),Z1490,Z1490⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6578 u95 95),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4152 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z974,(R Z5125 u124 124),Z974,Z974⟩,⟨(R u36 Z1837 36),(R Z5636 u124 124),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u126 Z2800 126),Z6890,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4456,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1114,(R Z5270 u106 106),Z1114,Z1114⟩,⟨Z2070,(R Z5812 u124 124),Z2070,Z2070⟩,⟨Z3018,Z7508,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z581 76),Z4924,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u121 Z1276 121),Z5389,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u109 Z2332 109),(R Z6198 u95 95),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3489,Z7844,Z3489,Z3489⟩⟩,⟨⟨(R u76 Z791 76),(R (R Z5019 u106 106) u124 124),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u28 Z1611 28),(R (R Z5497 u114 114) u124 124),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6658,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4263,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z990 28),Z5174,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1924,(R (R Z5711 u106 106) u114 114),Z1924,Z1924⟩,⟨(R u119 Z2862 119),Z6978,(R u119 Z2862 119),(R u119 Z2862 119)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4572 u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1158 71),Z5313,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2138,(R (R Z5858 u114 114) u124 124),Z2138,Z2138⟩,⟨(R u121 Z3060 121),(R Z7603 u95 95),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u109 Z632 109),Z4947,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u28 Z1342 28),(R Z5413 u124 124),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2407,Z6350,Z2407,Z2407⟩,Z3546⟩,⟨⟨(R u1 Z823 1),Z5050,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),Z5517,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,(R Z6770 u95 95),Z2649,Z2649⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R Z5056 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,(R Z5544 u106 106),Z1706,Z1706⟩,⟨(R u119 Z2657 119),Z6793,(R u119 Z2657 119),(R u119 Z2657 119)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4278,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1003,(R Z5180 u114 114),Z1003,Z1003⟩,⟨(R u46 Z1942 46),(R Z5716 u106 106),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u119 Z2868 119),(R Z7001 u95 95),(R u119 Z2868 119),(R u119 Z2868 119)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4583 u106 106) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z5320,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z2151,(R Z5868 u124 124),Z2151,Z2151⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R Z7634 u95 95),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z646,Z4952,Z646,Z646⟩,⟨Z1358,Z5422,Z1358,Z1358⟩,⟨(R u109 Z2430 109),Z6378,(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3955,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z904,Z5085,Z904,Z904⟩,⟨Z1802,(R Z5586 u124 124),Z1802,Z1802⟩,⟨(R u36 Z2678 36),(R Z6830 u95 95),(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨Z293,(R Z4330 u106 106),Z293,Z293⟩,⟨Z1046,Z5208,Z1046,Z1046⟩,⟨(R u7 Z1984 7),(R Z5760 u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u119 Z2907 119),(R Z7239 u95 95),(R u119 Z2907 119),(R u119 Z2907 119)⟩⟩,⟨⟨Z460,(R Z4675 u114 114),Z460,Z460⟩,⟨Z1213,Z5345,Z1213,Z1213⟩,⟨Z2223,Z6006,Z2223,Z2223⟩,⟨Z3351,Z7705,Z3351,Z3351⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4976,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u28 Z1407 28),Z5457,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2459,Z6486,Z2459,Z2459⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4108,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z952,Z5108,Z952,Z952⟩,⟨(R u36 Z1826 36),Z5618,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z6867,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),Z4434,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1079,Z5240,Z1079,Z1079⟩,⟨(R u36 Z2035 36),(R Z5783 u106 106),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u121 Z2951 121),Z7440,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z525 76),Z4910,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1232,(R Z5377 u106 106),Z1232,Z1232⟩,⟨(R u36 Z2244 36),Z6090,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3427,Z7799,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z749 71),Z5007,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1499 u95 95) u125 125),Z5478,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u57 Z2512 57),Z6606,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4183 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z979 28),(R Z5146 u124 124),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z1893 u45 45),(R (R Z5641 u114 114) u124 124),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u126 Z2818 126),Z6896,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4464 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1124 u94 94),(R Z5279 u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2078 u100 100),(R Z5840 u114 114),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z3029 57),(R Z7537 u95 95),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4932,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1288,(R Z5401 u124 124),Z1288,Z1288⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z6226,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,Z3503⟩,⟨⟨Z798,Z5037,Z798,Z798⟩,⟨(R (R (R Z1653 u92 92) u94 94) u95 95),Z5503,(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R (R Z1653 u92 92) u94 94) u95 95)⟩,⟨Z2613,Z6690,Z2613,Z2613⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3861,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),(R Z5067 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1726 36),(R (R Z5549 u106 106) u124 124),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2666,Z6799,Z2666,Z2666⟩⟩,⟨⟨Z267,(R Z4290 u114 114),Z267,Z267⟩,⟨Z1012,(R Z5185 u124 124),Z1012,Z1012⟩,⟨Z1957,(R Z5736 u124 124),Z1957,Z1957⟩,⟨(R u119 Z2874 119),Z7014,(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4614 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1195,Z5324,Z1195,Z1195⟩,⟨Z2190,(R Z5872 u124 124),Z2190,Z2190⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7655 u95 95),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z657,Z4957,Z657,Z657⟩,⟨(R (R Z1389 u92 92) u95 95),Z5430,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2434,Z6394,Z2434,Z2434⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4080,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z914 u114 114),Z5089,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1813 u100 100),Z5603,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u36 Z2682 36),Z6837,(R u36 Z2682 36),(R u36 Z2682 36)⟩⟩,⟨⟨Z297,Z4356,Z297,Z297⟩,⟨Z1054,(R Z5216 u114 114),Z1054,Z1054⟩,⟨(R u7 Z1995 7),(R Z5771 u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u119 Z2914 119),(R Z7260 u95 95),(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨(R u76 Z477 76),Z4699,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1220,Z5349,Z1220,Z1220⟩,⟨Z2232,Z6022,Z2232,Z2232⟩,⟨Z3372,Z7716,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z713 7),(R Z4981 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u28 (R Z1419 u12 12) 28),Z5463,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨Z2472,Z6510,Z2472,Z2472⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4124,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z967,(R Z5117 u106 106),Z967,Z967⟩,⟨(R u36 Z1830 36),Z5622,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u119 Z2748 119),Z6881,(R u119 Z2748 119),(R u119 Z2748 119)⟩⟩,⟨⟨(R u71 Z325 71),Z4443,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5246,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u36 Z2042 36),(R Z5787 u106 106),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2956 121),Z7463,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z538,(R Z4915 u114 114),Z538,Z538⟩,⟨(R u57 Z1242 57),(R Z5381 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u36 Z2250 36),Z6138,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3446,Z7810,Z3446,Z3446⟩⟩,⟨⟨(R Z781 u12 12),Z5011,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1566,Z5489,Z1566,Z1566⟩,⟨(R u121 Z2544 121),Z6622,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4204,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z983,(R Z5153 u106 106),Z983,Z983⟩,⟨Z1900,Z5646,Z1900,Z1900⟩,⟨(R u119 Z2854 119),(R Z6923 u95 95),(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4548 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1129,Z5297,Z1129,Z1129⟩,⟨Z2083,(R Z5848 u124 124),Z2083,Z2083⟩,⟨(R u57 Z3033 57),Z7547,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4937,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5406 u114 114) u124 124),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6314 u95 95),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3524⟩,⟨⟨(R u76 Z802 76),Z5041,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5507,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R Z2638 u55 55),(R Z6722 u95 95),(R Z2638 u55 55),(R Z2638 u55 55)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z879,Z5075,Z879,Z879⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5566 u114 114),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2670,(R Z6809 u95 95),Z2670,Z2670⟩⟩,⟨⟨Z271,Z4300,Z271,Z271⟩,⟨(R Z1020 u92 92),Z5193,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1969,(R Z5748 u124 124),Z1969,Z1969⟩,⟨Z2878,(R Z7073 u95 95),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z424 65),Z4654,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1203,(R Z5330 u106 106),Z1203,Z1203⟩,⟨Z2207,Z5970,Z2207,Z2207⟩,⟨Z3318,Z7669,Z3318,Z3318⟩⟩,⟨⟨Z679,Z4963,Z679,Z679⟩,⟨(R Z1393 u95 95),Z5436,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u109 Z2439 109),Z6422,(R u109 Z2439 109),(R u109 Z2439 109)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4093,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z926,Z5095,Z926,Z926⟩,⟨Z1817,(R Z5608 u106 106),Z1817,Z1817⟩,⟨(R u36 Z2686 36),(R Z6851 u95 95),(R u36 Z2686 36),(R u36 Z2686 36)⟩⟩,⟨⟨(R u7 Z308 7),Z4370,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1067,Z5222,Z1067,Z1067⟩,⟨(R u119 (R u71 Z2013 71) 119),(R (R Z5775 u106 106) u114 114),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨Z2923,Z7267,Z2923,Z2923⟩⟩,⟨⟨(R Z491 u106 106),(R Z4716 u124 124),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1224,Z5366,Z1224,Z1224⟩,⟨Z2236,Z6046,Z2236,Z2236⟩,⟨Z3384,(R Z7771 u95 95),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z722 7),Z4986,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5468 u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2498,Z6526,Z2498,Z2498⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4139,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z971,Z5122,Z971,Z971⟩,⟨(R u36 Z1834 36),Z5633,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u119 Z2757 119),Z6887,(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨(R u71 Z329 71),Z4450,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1108,(R Z5262 u114 114),Z1108,Z1108⟩,⟨Z2058,Z5807,Z2058,Z2058⟩,⟨(R u121 Z2963 121),(R Z7492 u95 95),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z576 76),Z4921,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u121 Z1270 121),Z5386,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u36 Z2259 36),Z6162,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3471,Z7825,Z3471,Z3471⟩⟩,⟨⟨Z787,(R Z5016 u106 106),Z787,Z787⟩,⟨Z1576,(R Z5494 u114 114),Z1576,Z1576⟩,⟨(R u121 Z2551 121),Z6642,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3776⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4254,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u28 Z987 28),(R Z5163 u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u109 Z1908 109),(R Z5650 u124 124),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u119 Z2858 119),Z6957,(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4566 u106 106) u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1141 7),(R Z5308 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2125 121),(R Z5854 u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3057 121),(R Z7597 u95 95),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z628,(R Z4942 u106 106),Z628,Z628⟩,⟨(R Z1339 u94 94),(R Z5410 u124 124),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6334,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3531⟩,⟨⟨Z811,(R Z5046 u114 114),Z811,Z811⟩,⟨(R u65 Z1692 65),Z5512,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u119 Z2645 119),Z6759,(R u119 Z2645 119),(R u119 Z2645 119)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z892,Z5081,Z892,Z892⟩,⟨Z1765,(R Z5579 u124 124),Z1765,Z1765⟩,⟨(R u36 Z2674 36),Z6816,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨Z289,(R Z4308 u124 124),Z289,Z289⟩,⟨Z1025,Z5201,Z1025,Z1025⟩,⟨(R Z1975 u110 110),(R (R Z5755 u106 106) u114 114),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R (R Z2902 u54 54) u55 55) u64 64),(R Z7206 u95 95),(R (R (R Z2902 u54 54) u55 55) u64 64),(R (R (R Z2902 u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4662,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1207,(R Z5338 u124 124),Z1207,Z1207⟩,⟨Z2217,Z5986,Z2217,Z2217⟩,⟨Z3325,(R Z7699 u95 95),Z3325,Z3325⟩⟩,⟨⟨(R Z699 u94 94),(R Z4969 u106 106),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u28 Z1399 28),Z5440,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2444,Z6462,Z2444,Z2444⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4098 u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z943,(R Z5100 u124 124),Z943,Z943⟩,⟨(R u36 Z1822 36),(R Z5613 u106 106),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R (R Z2716 u100 100) u114 114) u124 124),Z6859,(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R (R Z2716 u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4416 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1074,Z5234,Z1074,Z1074⟩,⟨(R u71 Z2021 71),(R Z5779 u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2945 57),(R Z7298 u95 95),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z517 u12 12),Z4905,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1228,(R Z5371 u124 124),Z1228,Z1228⟩,⟨Z2240,Z6074,Z2240,Z2240⟩,⟨Z3390,(R Z7785 u95 95),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z736 71),Z4990,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z5472 u106 106),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R Z2505 u128 128),(R Z6582 u95 95),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3690⟩⟩,⟨⟨⟨Z87,Z4162,Z87,Z87⟩,⟨(R u28 Z975 28),Z5126,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u36 Z1838 36),Z5637,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u126 Z2806 126),(R Z6892 u95 95),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4458,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1115,(R (R Z5271 u106 106) u114 114),Z1115,Z1115⟩,⟨Z2071,(R Z5814 u124 124),Z2071,Z2071⟩,⟨(R u57 Z3019 57),Z7510,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z583 76),Z4926,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u121 Z1277 121),(R Z5397 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u109 Z2334 109),Z6202,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3495⟩,⟨⟨Z794,(R Z5020 u106 106),Z794,Z794⟩,⟨(R u28 Z1612 28),(R Z5498 u114 114),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6666,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4264,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z997,(R Z5176 u124 124),Z997,Z997⟩,⟨Z1925,(R Z5712 u106 106),Z1925,Z1925⟩,⟨(R u119 Z2863 119),Z6980,(R u119 Z2863 119),(R u119 Z2863 119)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4574 u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1161 71),Z5314,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u46 Z2141 46),(R (R Z5860 u114 114) u124 124),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R Z3069 u124 124),Z7605,(R Z3069 u124 124),(R Z3069 u124 124)⟩⟩,⟨⟨(R u109 Z635 109),Z4948,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u28 Z1344 28),Z5414,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2420,Z6358,Z2420,Z2420⟩,Z3547⟩,⟨⟨(R u65 Z840 65),Z5051,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),(R Z5519 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u119 Z2651 119),Z6772,(R u119 Z2651 119),(R u119 Z2651 119)⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3858,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),Z5060,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,(R (R Z5545 u106 106) u114 114),Z1712,Z1712⟩,⟨(R u119 Z2658 119),Z6794,(R u119 Z2658 119),(R u119 Z2658 119)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4280,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1006,(R (R Z5181 u114 114) u124 124),Z1006,Z1006⟩,⟨Z1951,(R Z5723 u124 124),Z1951,Z1951⟩,⟨(R u119 Z2869 119),(R Z7004 u95 95),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z386,(R (R Z4584 u106 106) u124 124),Z386,Z386⟩,⟨Z1182,(R Z5321 u114 114),Z1182,Z1182⟩,⟨(R u46 Z2154 46),(R Z5869 u124 124),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3211,Z7639,Z3211,Z3211⟩⟩,⟨⟨Z652,Z4953,Z652,Z652⟩,⟨Z1381,(R Z5425 u114 114),Z1381,Z1381⟩,⟨(R u109 Z2431 109),Z6382,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4062,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z907,(R Z5086 u124 124),Z907,Z907⟩,⟨Z1803,(R Z5598 u106 106),Z1803,Z1803⟩,⟨Z2679,Z6831,Z2679,Z2679⟩⟩,⟨⟨Z294,Z4342,Z294,Z294⟩,⟨Z1050,Z5209,Z1050,Z1050⟩,⟨(R u7 Z1986 7),(R (R Z5768 u106 106) u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u119 Z2908 119),Z7246,(R u119 Z2908 119),(R u119 Z2908 119)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4684 u114 114),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1215,(R Z5346 u114 114),Z1215,Z1215⟩,⟨Z2224,Z6010,Z2224,Z2224⟩,⟨Z3353,Z7707,Z3353,Z3353⟩⟩,⟨⟨Z705,(R Z4977 u124 124),Z705,Z705⟩,⟨(R u28 Z1409 28),(R Z5458 u114 114),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2461,(R Z6498 u95 95),Z2461,Z2461⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4114 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z958,(R Z5109 u114 114),Z958,Z958⟩,⟨(R u36 Z1827 36),(R Z5619 u114 114),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z6874,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z4436,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1082,(R Z5241 u114 114),Z1082,Z1082⟩,⟨(R u36 Z2036 36),(R (R Z5784 u106 106) u124 124),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u121 Z2952 121),(R Z7457 u95 95),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4911 u106 106),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1233,(R Z5378 u106 106),Z1233,Z1233⟩,⟨Z2245,Z6094,Z2245,Z2245⟩,⟨Z3428,Z7801,Z3428,Z3428⟩⟩,⟨⟨Z758,Z5008,Z758,Z758⟩,⟨Z1554,(R Z5479 u124 124),Z1554,Z1554⟩,⟨(R u57 Z2515 57),Z6610,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4184 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z980,(R Z5148 u106 106),Z980,Z980⟩,⟨Z1894,(R Z5642 u114 114),Z1894,Z1894⟩,⟨(R Z2821 u114 114),Z6897,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R u7 Z339 7),Z4466,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1126 u94 94),(R Z5283 u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2079 u100 100),(R (R Z5841 u114 114) u124 124),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z3030 57),Z7539,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z594 76),Z4934,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u28 Z1290 28),Z5402,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6286,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3505⟩,⟨⟨Z799,Z5038,Z799,Z799⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R Z5504 u124 124),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,⟨Z2623,Z6694,Z2623,Z2623⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3862,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,(R Z5071 u124 124),Z864,Z864⟩,⟨Z1729,(R Z5550 u106 106),Z1729,Z1729⟩,⟨Z2667,Z6801,Z2667,Z2667⟩⟩,⟨⟨Z268,(R Z4291 u114 114),Z268,Z268⟩,⟨Z1015,(R Z5188 u124 124),Z1015,Z1015⟩,⟨Z1962,(R Z5738 u114 114),Z1962,Z1962⟩,⟨(R u119 Z2875 119),Z7023,(R u119 Z2875 119),(R u119 Z2875 119)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4616 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1197,(R Z5325 u124 124),Z1197,Z1197⟩,⟨Z2194,Z5954,Z2194,Z2194⟩,⟨(R (R (R Z3235 u55 55) u61 61) u64 64),(R Z7658 u95 95),(R (R (R Z3235 u55 55) u61 61) u64 64),(R (R (R Z3235 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u46 Z659 46),Z4959,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R (R Z1390 u92 92) u95 95),Z5432,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2435,Z6406,Z2435,Z2435⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4082 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z915 u114 114),Z5091,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1814 u100 100),Z5604,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u36 Z2683 36),(R Z6848 u95 95),(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4362 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1056,Z5218,Z1056,Z1056⟩,⟨(R u71 Z2007 71),(R (R Z5772 u106 106) u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2916,(R Z7261 u95 95),Z2916,Z2916⟩⟩,⟨⟨(R u76 Z478 76),(R Z4703 u124 124),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1221,(R Z5350 u124 124),Z1221,Z1221⟩,⟨Z2233,Z6030,Z2233,Z2233⟩,⟨Z3373,Z7728,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z714 7),Z4982,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1447,(R Z5464 u106 106),Z1447,Z1447⟩,⟨Z2485,Z6514,Z2485,Z2485⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4128,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z968,Z5118,Z968,Z968⟩,⟨(R u36 Z1831 36),(R Z5623 u124 124),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u119 Z2749 119),Z6884,(R u119 Z2749 119),(R u119 Z2749 119)⟩⟩,⟨⟨(R u71 Z326 71),Z4444,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5258 u106 106),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u36 Z2047 36),(R (R Z5788 u106 106) u124 124),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2957 121),Z7466,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z545,Z4916,Z545,Z545⟩,⟨(R u57 Z1248 57),Z5383,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u36 Z2253 36),Z6142,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3447,Z7813,Z3447,Z3447⟩⟩,⟨⟨(R Z783 u12 12),(R Z5012 u106 106),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1568,Z5490,Z1568,Z1568⟩,⟨(R u121 Z2547 121),Z6630,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3756⟩⟩,⟨⟨⟨Z141,(R Z4214 u106 106),Z141,Z141⟩,⟨(R u28 Z984 28),(R (R Z5155 u106 106) u124 124),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u109 Z1902 109),Z5647,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u119 Z2855 119),(R Z6937 u95 95),(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4554 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1132 7),(R Z5298 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2086 57),Z5849,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),Z7559,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4938,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1322,(R Z5407 u114 114),Z1322,Z1322⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6318,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3527⟩,⟨⟨(R u76 Z803 76),(R Z5042 u114 114),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1659,(R Z5508 u124 124),Z1659,Z1659⟩,⟨(R u119 Z2640 119),(R Z6755 u95 95),(R u119 Z2640 119),(R u119 Z2640 119)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z882,Z5077,Z882,Z882⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),(R Z5570 u124 124),(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨Z2671,Z6810,Z2671,Z2671⟩⟩,⟨⟨Z286,Z4304,Z286,Z286⟩,⟨(R Z1021 u92 92),Z5195,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R Z1971 u110 110),(R Z5750 u124 124),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2897,Z7105,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z427 65),Z4655,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1204,Z5333,Z1204,Z1204⟩,⟨Z2210,Z5974,Z2210,Z2210⟩,⟨Z3319,Z7683,Z3319,Z3319⟩⟩,⟨⟨Z680,(R Z4964 u124 124),Z680,Z680⟩,⟨(R u28 Z1395 28),(R Z5437 u114 114),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u109 Z2440 109),Z6430,(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3594⟩⟩,⟨⟨⟨Z35,Z4094,Z35,Z35⟩,⟨Z938,(R Z5096 u114 114),Z938,Z938⟩,⟨(R u36 Z1819 36),(R Z5610 u106 106),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2699,(R Z6854 u95 95),Z2699,Z2699⟩⟩,⟨⟨(R u7 Z309 7),(R Z4384 u106 106),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1070,(R Z5225 u106 106),Z1070,Z1070⟩,⟨(R u71 Z2016 71),(R (R Z5776 u106 106) u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2930 u128 128),Z7270,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z493,(R Z4724 u124 124),Z493,Z493⟩,⟨Z1225,(R Z5367 u114 114),Z1225,Z1225⟩,⟨Z2237,Z6050,Z2237,Z2237⟩,⟨Z3385,(R Z7772 u95 95),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z723 7),Z4987,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5469 u106 106),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z6570 u95 95),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4140,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z972 28),Z5123,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u36 Z1835 36),Z5634,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u119 Z2761 119),Z6888,(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨(R u71 Z330 71),Z4451,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1109,Z5264,Z1109,Z1109⟩,⟨Z2059,(R Z5809 u124 124),Z2059,Z2059⟩,⟨(R (R u121 Z2964 121) u125 125),Z7499,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z577 76),Z4922,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u121 Z1271 121),Z5387,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u76 Z2275 76),Z6178,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3472,Z7828,Z3472,Z3472⟩⟩,⟨⟨Z788,(R Z5017 u106 106),Z788,Z788⟩,⟨Z1578,(R Z5495 u114 114),Z1578,Z1578⟩,⟨Z2570,Z6646,Z2570,Z2570⟩,Z3778⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4255,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u28 Z988 28),Z5164,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u109 Z1914 109),(R Z5652 u124 124),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u119 Z2859 119),Z6969,(R u119 Z2859 119),(R u119 Z2859 119)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4568 u106 106) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1143 7),(R Z5310 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z5855 u114 114) u124 124),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z3058 121),(R Z7598 u95 95),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u109 Z629 109),Z4945,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5411,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6338,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3534⟩,⟨⟨(R u1 Z814 1),Z5048,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),Z5514,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u119 Z2646 119),Z6762,(R u119 Z2646 119),(R u119 Z2646 119)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z895,(R Z5082 u114 114),Z895,Z895⟩,⟨(R u36 Z1771 36),Z5581,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2675,(R Z6820 u95 95),Z2675,Z2675⟩⟩,⟨⟨Z290,Z4310,Z290,Z290⟩,⟨Z1028,(R Z5202 u114 114),Z1028,Z1028⟩,⟨(R Z1976 u110 110),(R Z5757 u106 106),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z2903 u55 55) u64 64),Z7215,(R (R Z2903 u55 55) u64 64),(R (R Z2903 u55 55) u64 64)⟩⟩,⟨⟨Z440,(R Z4666 u124 124),Z440,Z440⟩,⟨Z1209,Z5341,Z1209,Z1209⟩,⟨Z2220,(R Z5994 u95 95),Z2220,Z2220⟩,⟨Z3326,(R Z7700 u95 95),Z3326,Z3326⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4972,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u28 Z1401 28),(R Z5441 u124 124),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2446,Z6466,Z2446,Z2446⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4100 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z945,Z5101,Z945,Z945⟩,⟨(R u36 Z1823 36),(R Z5614 u106 106),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R Z2717 u100 100) u124 124),Z6861,(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩⟩,⟨⟨(R u7 Z317 7),Z4426,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1075,Z5236,Z1075,Z1075⟩,⟨(R u119 (R u71 Z2022 71) 119),(R Z5780 u106 106),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u57 Z2946 57),(R Z7344 u95 95),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z518 u12 12),Z4906,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1229,(R Z5373 u106 106),Z1229,Z1229⟩,⟨Z2241,Z6078,Z2241,Z2241⟩,⟨Z3422,(R Z7789 u95 95),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z740 71),(R Z5002 u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z5475 u114 114),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z6586 u95 95),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4165 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z976,(R Z5138 u106 106),Z976,Z976⟩,⟨(R u36 Z1839 36),(R Z5638 u114 114),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u126 Z2807 126),Z6893,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z334,(R Z4461 u124 124),Z334,Z334⟩,⟨Z1118,(R Z5272 u106 106),Z1118,Z1118⟩,⟨Z2072,(R Z5816 u124 124),Z2072,Z2072⟩,⟨(R u57 Z3020 57),(R Z7513 u95 95),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4927 u106 106),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u121 Z1279 121),Z5398,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u109 Z2336 109),Z6206,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3498⟩,⟨⟨(R u76 Z795 76),Z5022,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1614,Z5499,Z1614,Z1614⟩,⟨(R Z2584 u58 58),Z6674,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4272,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z999,Z5177,Z999,Z999⟩,⟨Z1928,(R Z5713 u106 106),Z1928,Z1928⟩,⟨(R u119 Z2864 119),(R Z6983 u95 95),(R u119 Z2864 119),(R u119 Z2864 119)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4576 u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z5316,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R u46 Z2143 46),(R (R Z5862 u114 114) u124 124),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u28 Z3091 28),Z7607,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u109 Z638 109),Z4949,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u28 Z1346 28),(R Z5415 u124 124),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2423 u45 45),(R Z6366 u95 95),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3548⟩,⟨⟨(R u65 Z843 65),(R Z5052 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1701 65),(R Z5540 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u119 Z2652 119),Z6785,(R u119 Z2652 119),(R u119 Z2652 119)⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3859,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),Z5064,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1723 36),(R Z5547 u106 106),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2659,(R Z6797 u95 95),Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4286,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1008,(R Z5182 u114 114),Z1008,Z1008⟩,⟨Z1953,(R Z5732 u114 114),Z1953,Z1953⟩,⟨(R u119 Z2872 119),(R Z7007 u95 95),(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z387,Z4594,Z387,Z387⟩,⟨Z1191,Z5322,Z1191,Z1191⟩,⟨(R Z2160 u58 58),Z5870,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R (R Z3232 u55 55) u61 61) u64 64),Z7641,(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R (R Z3232 u55 55) u61 61) u64 64)⟩⟩,⟨⟨Z653,Z4955,Z653,Z653⟩,⟨Z1387,Z5427,Z1387,Z1387⟩,⟨Z2432,Z6386,Z2432,Z2432⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4070,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z912 u114 114),Z5087,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1805,Z5601,Z1805,Z1805⟩,⟨(R u36 Z2680 36),Z6832,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨Z295,(R Z4347 u114 114),Z295,Z295⟩,⟨Z1051,(R Z5212 u106 106),Z1051,Z1051⟩,⟨(R u7 Z1990 7),(R Z5769 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u119 Z2910 119),(R Z7257 u95 95),(R u119 Z2910 119),(R u119 Z2910 119)⟩⟩,⟨⟨(R u76 Z469 76),(R (R Z4688 u114 114) u124 124),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1217,Z5347,Z1217,Z1217⟩,⟨Z2226,Z6014,Z2226,Z2226⟩,⟨Z3355,Z7710,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z707 7),Z4978,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u28 Z1412 28),Z5460,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2463,Z6502,Z2463,Z2463⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4115 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z964,(R Z5113 u124 124),Z964,Z964⟩,⟨(R u36 Z1828 36),Z5620,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z6876,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),Z4441,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1088,Z5242,Z1088,Z1088⟩,⟨Z2038,(R Z5785 u106 106),Z2038,Z2038⟩,⟨(R u121 Z2953 121),(R Z7459 u95 95),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z529 76),Z4912,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1234,(R Z5379 u106 106),Z1234,Z1234⟩,⟨(R u36 Z2247 36),Z6110,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3443,Z7804,Z3443,Z3443⟩⟩,⟨⟨(R Z779 u12 12),Z5009,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1557,Z5480,Z1557,Z1557⟩,⟨(R u57 Z2516 57),Z6614,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3722⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4192,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z981 28),(R Z5150 u106 106),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1896 u45 45),Z5643,(R Z1896 u45 45),(R Z1896 u45 45)⟩,⟨(R u119 Z2852 119),Z6898,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4516 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1127 u94 94),(R Z5292 u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2081 u100 100),(R Z5842 u114 114),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z3031 57),Z7541,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z4935 u124 124),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u28 Z1291 28),(R Z5403 u114 114),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z6294,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,Z3517⟩,⟨⟨Z800,Z5039,Z800,Z800⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z5505,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R Z2634 u55 55),Z6702,(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3866,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z875,Z5073,Z875,Z875⟩,⟨(R (R (R Z1759 u100 100) u106 106) u114 114),(R Z5557 u124 124),(R (R (R Z1759 u100 100) u106 106) u114 114),(R (R (R Z1759 u100 100) u106 106) u114 114)⟩,⟨Z2668,Z6804,Z2668,Z2668⟩⟩,⟨⟨Z269,(R Z4292 u114 114),Z269,Z269⟩,⟨(R Z1017 u92 92),(R Z5190 u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1963,(R (R Z5741 u114 114) u124 124),Z1963,Z1963⟩,⟨(R u119 Z2876 119),Z7032,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4650 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1198,Z5326,Z1198,Z1198⟩,⟨Z2196,Z5958,Z2196,Z2196⟩,⟨(R u119 Z3254 119),Z7662,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z663,(R Z4960 u114 114),Z663,Z663⟩,⟨(R Z1391 u92 92),(R Z5433 u106 106),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2437,(R Z6414 u95 95),Z2437,Z2437⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4084 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z916 u114 114),(R Z5092 u106 106),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R Z1815 u100 100),(R Z5606 u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2684,(R Z6849 u95 95),Z2684,Z2684⟩⟩,⟨⟨(R u7 Z305 7),(R Z4363 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1058,(R Z5220 u124 124),Z1058,Z1058⟩,⟨(R u71 Z2010 71),(R Z5773 u106 106),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2917,(R Z7263 u95 95),Z2917,Z2917⟩⟩,⟨⟨(R u76 Z480 76),(R Z4704 u124 124),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1222,Z5351,Z1222,Z1222⟩,⟨Z2234,Z6034,Z2234,Z2234⟩,⟨Z3375,(R Z7769 u95 95),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z716 7),Z4984,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1461,(R Z5466 u106 106),Z1461,Z1461⟩,⟨Z2487,Z6518,Z2487,Z2487⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4131,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z969,Z5120,Z969,Z969⟩,⟨(R u36 Z1832 36),Z5624,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2751,Z6885,Z2751,Z2751⟩⟩,⟨⟨(R u71 Z327 71),(R Z4446 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1103,Z5259,Z1103,Z1103⟩,⟨(R u36 Z2049 36),(R Z5800 u124 124),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u121 Z2961 121),Z7469,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z573 76),Z4917,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u121 Z1265 121),(R Z5384 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2254,Z6150,Z2254,Z2254⟩,⟨Z3469,Z7815,Z3469,Z3469⟩⟩,⟨⟨(R Z784 u12 12),(R Z5014 u106 106),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1574,Z5491,Z1574,Z1574⟩,⟨(R u121 Z2548 121),Z6634,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3763⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4248 u124 124),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u28 Z985 28),(R Z5156 u106 106),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1903,(R Z5648 u124 124),Z1903,Z1903⟩,⟨(R u119 Z2856 119),(R Z6950 u95 95),(R u119 Z2856 119),(R u119 Z2856 119)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4562 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1135 7),(R (R Z5301 u114 114) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5850 u124 124),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z3055 121),Z7562,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z599,Z4939,Z599,Z599⟩,⟨(R (R Z1336 u92 92) u94 94),Z5408,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6322,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3528⟩,⟨⟨Z804,(R Z5044 u114 114),Z804,Z804⟩,⟨(R u1 Z1672 1),Z5510,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2643,Z6756,Z2643,Z2643⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z885,(R Z5078 u106 106),Z885,Z885⟩,⟨(R (R Z1763 u106 106) u114 114),(R (R Z5575 u114 114) u124 124),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u36 Z2672 36),Z6811,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨Z287,(R Z4306 u124 124),Z287,Z287⟩,⟨(R Z1022 u92 92),(R Z5198 u106 106),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R Z1972 u110 110),(R Z5752 u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R (R Z2899 u54 54) u55 55) u64 64),Z7168,(R (R (R Z2899 u54 54) u55 55) u64 64),(R (R (R Z2899 u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4656,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1205,(R Z5334 u114 114),Z1205,Z1205⟩,⟨Z2212,Z5978,Z2212,Z2212⟩,⟨Z3322,(R Z7697 u95 95),Z3322,Z3322⟩⟩,⟨⟨Z683,Z4965,Z683,Z683⟩,⟨(R u28 Z1396 28),Z5438,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u109 Z2441 109),Z6434,(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4095,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z940,Z5098,Z940,Z940⟩,⟨(R u36 Z1820 36),(R (R Z5611 u106 106) u114 114),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),Z6856,(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R u7 Z314 7),Z4403,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1072,Z5228,Z1072,Z1072⟩,⟨(R u71 Z2018 71),(R (R (R Z5777 u106 106) u114 114) u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2939 57),Z7273,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4732 u124 124),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1226,Z5368,Z1226,Z1226⟩,⟨Z2238,Z6058,Z2238,Z2238⟩,⟨Z3386,(R Z7774 u95 95),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z725 7),Z4988,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5470 u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6574 u95 95),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4148,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z973,Z5124,Z973,Z973⟩,⟨(R u36 Z1836 36),Z5635,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2770 u125 125),Z6889,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z4454,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1112,(R Z5266 u124 124),Z1112,Z1112⟩,⟨Z2064,Z5810,Z2064,Z2064⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7503 u95 95),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z579 76),Z4923,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u121 Z1274 121),(R Z5388 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),Z6182,(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨Z3473,Z7830,Z3473,Z3473⟩⟩,⟨⟨(R u76 Z790 76),(R Z5018 u106 106),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1606,(R Z5496 u114 114),Z1606,Z1606⟩,⟨Z2576,Z6654,Z2576,Z2576⟩,Z3780⟩⟩,⟨⟨⟨Z194,Z4262,Z194,Z194⟩,⟨Z989,(R Z5172 u114 114),Z989,Z989⟩,⟨Z1920,(R Z5710 u106 106),Z1920,Z1920⟩,⟨(R u119 Z2860 119),(R Z6973 u95 95),(R u119 Z2860 119),(R u119 Z2860 119)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4571 u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1146 7),(R Z5312 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5857 u114 114),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z3059 121),(R Z7601 u95 95),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z631,(R Z4946 u114 114),Z631,Z631⟩,⟨Z1341,Z5412,Z1341,Z1341⟩,⟨Z2401,Z6342,Z2401,Z2401⟩,Z3545⟩,⟨⟨(R u1 Z817 1),(R Z5049 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),(R Z5515 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2648,Z6765,Z2648,Z2648⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z901,Z5083,Z901,Z901⟩,⟨(R u36 Z1773 36),(R Z5582 u124 124),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u36 Z2676 36),Z6822,(R u36 Z2676 36),(R u36 Z2676 36)⟩⟩,⟨⟨Z291,Z4318,Z291,Z291⟩,⟨Z1032,Z5203,Z1032,Z1032⟩,⟨Z1977,(R Z5758 u106 106),Z1977,Z1977⟩,⟨(R (R Z2904 u54 54) u64 64),Z7223,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z450,(R Z4668 u124 124),Z450,Z450⟩,⟨Z1210,(R Z5342 u106 106),Z1210,Z1210⟩,⟨Z2221,Z5998,Z2221,Z2221⟩,⟨Z3335,(R Z7701 u95 95),Z3335,Z3335⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4973 u114 114),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u28 Z1403 28),Z5442,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2452,Z6474,Z2452,Z2452⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4103,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z948,Z5102,Z948,Z948⟩,⟨(R u36 Z1824 36),(R (R Z5615 u106 106) u124 124),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R (R Z2718 u100 100) u114 114) u124 124),Z6864,(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R (R Z2718 u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4430 u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1076,(R Z5237 u106 106),Z1076,Z1076⟩,⟨(R u119 (R u71 Z2023 71) 119),(R (R Z5781 u106 106) u124 124),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7393,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z519,Z4907,Z519,Z519⟩,⟨Z1230,(R Z5375 u106 106),Z1230,Z1230⟩,⟨Z2242,Z6082,Z2242,Z2242⟩,⟨Z3424,(R Z7792 u95 95),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z742 71),Z5005,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z5476,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨Z2507,(R Z6594 u95 95),Z2507,Z2507⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4167 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z977,Z5141,Z977,Z977⟩,⟨(R u36 Z1844 36),(R Z5639 u114 114),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u126 Z2812 126),Z6894,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4462 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1121,(R (R Z5275 u106 106) u124 124),Z1121,Z1121⟩,⟨Z2076,(R Z5838 u114 114),Z2076,Z2076⟩,⟨(R u57 Z3021 57),Z7518,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z587 76),Z4930,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u121 Z1280 121),Z5399,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u109 Z2339 109),Z6214,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3500⟩,⟨⟨(R u76 Z796 76),(R Z5027 u124 124),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u28 Z1623 28),(R Z5501 u124 124),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6678,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4274 u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1000,(R Z5178 u114 114),Z1000,Z1000⟩,⟨Z1931,(R Z5714 u106 106),Z1931,Z1931⟩,⟨(R u119 Z2865 119),Z6988,(R u119 Z2865 119),(R u119 Z2865 119)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4581 u106 106) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1167 71),(R Z5317 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u46 Z2147 46),(R Z5864 u124 124),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7613,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u109 Z641 109),(R Z4950 u124 124),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u28 Z1347 28),(R Z5417 u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u109 Z2428 109),Z6370,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3550⟩,⟨⟨(R u65 Z845 65),Z5053,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),Z5541,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2655,Z6786,Z2655,Z2655⟩,Z3837⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33735 ok33735)
