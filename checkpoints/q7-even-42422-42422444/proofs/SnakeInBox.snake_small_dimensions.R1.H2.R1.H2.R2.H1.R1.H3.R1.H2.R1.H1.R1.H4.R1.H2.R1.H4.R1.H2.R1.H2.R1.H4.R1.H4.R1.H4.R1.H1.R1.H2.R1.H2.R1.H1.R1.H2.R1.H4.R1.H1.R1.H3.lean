import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s26473 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1035944471588290644) (lf 155653) (lf 155653)) (node (lf 792726454291169416) (lf 139650057355316) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5839167571) (lf 8855464093750886432854) (lf 5839167571) (lf 5839167571)) (node (lf 8523800631) (lf 7453232293481722200100) (lf 8523800631) (lf 8523800631))) (node (node (lf 112709673787525) (lf 963856087936204828) (lf 112709673787525) (lf 112709673787525)) (node (lf 12550824083) (lf 8412724203990356328502) (lf 12550824083) (lf 12550824083)) (node (lf 123709622509781) (lf 5903624711100845686792) (lf 123709622509781) (lf 123709622509781)) (node (lf 3162395) (lf 7305793455477668479024) (lf 3162395) (lf 3162395))) (node (node (lf 1252047979033059346) (lf 1080966176425508922) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 140200551833759) (lf 126458065109076) (lf 140200551833759) (lf 140200551833759)) (node (lf 6913040483) (lf 7674512144379207122956) (lf 6913040483) (lf 6913040483)) (lf 3473755)) (node (node (lf 19328139297) (lf 8412535047308448284716) (lf 19328139297) (lf 19328139297)) (node (lf 48933703852041) (lf 1080987063388209224) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584194667) (lf 7969687076654419230742) (lf 7584194667) (lf 7584194667)) (lf 123156577706080))) (node (node (node (lf 1597579) (lf 1080989263955099748) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 7896161325630509187124) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 8634112177562782056544) (lf 1744981) (lf 1744981)) (node (lf 1040507) (lf 8781623046772594769956) (lf 1040507) (lf 1040507))) (node (node (lf 1695883) (lf 8634058096983858167836) (lf 1695883) (lf 1695883)) (node (lf 4228309015) (lf 131953878499386) (lf 4228309015) (lf 4228309015)) (node (lf 122610245001371) (lf 6272631650169745866760) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424565) (lf 8781541996272953114686) (lf 3424565) (lf 3424565))) (node (node (lf 14563844233) (lf 123156577386568) (lf 14563844233) (lf 14563844233)) (node (lf 15235342531) (lf 125359358771296) (lf 15235342531) (lf 15235342531)) (node (lf 13134604253569890156580) (lf 7674566187574735667212) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3506533)) (node (node (lf 15235113123) (lf 1008900880974020652) (lf 15235113123) (lf 15235113123)) (node (lf 8634058124478226456714) (lf 8855392030659290234956) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 8523735143) (lf 7453340372176197894166) (lf 8523735143) (lf 8523735143)) (lf 954863185889493046))) (node (node (node (lf 11074084997) (lf 1080956280015552540) (lf 11074084997) (lf 11074084997)) (node (lf 401447) (lf 8634085131775761973300) (lf 401447) (lf 401447)) (node (lf 48934106587159) (lf 882782501033508876) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204243271902) (lf 8191237165519779430438) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1204243) (lf 1008900885806055468) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 8634031091878768312378) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140202833862875) (lf 7305703361494888349704) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211591) (lf 7969930297422576746566) (lf 3211591) (lf 3211591))) (node (node (lf 120409073868947) (lf 1080980470076670036) (lf 120409073868947) (lf 120409073868947)) (node (lf 125908377247941) (lf 963882476215304264) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007335) (lf 8191327223218675843084) (lf 15504007335) (lf 15504007335)) (lf 3506545)) (node (node (lf 99517145063557) (lf 8634031084182186917932) (lf 99517145063557) (lf 99517145063557)) (node (lf 114362968260748) (lf 8043744303011894837332) (lf 114362968260748) (lf 114362968260748)) (node (lf 62129856716849) (lf 8781587010278994346006) (lf 62129856716849) (lf 62129856716849)) (lf 1105992))) (node (node (node (lf 145140366778372) (lf 837755297430192156) (lf 145140366778372) (lf 145140366778372)) (node (lf 131953274978448) (lf 126456051843126) (lf 131953274978448) (lf 131953274978448)) (node (lf 122609976631447) (lf 936857581996605510) (lf 122609976631447) (lf 122609976631447)) (node (lf 3326217) (lf 7231979454286396899370) (lf 3326217) (lf 3326217))) (node (node (lf 46732801187861) (lf 954863187835650102) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911211163) (lf 14362001480) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332689952801) (lf 8191246156226359771144) (lf 53332689952801) (lf 53332689952801)) (lf 3424597)) (node (node (lf 10805813389) (lf 1035953269895905380) (lf 10805813389) (lf 10805813389)) (node (lf 1468229559387742274) (lf 981902372551442504) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 16175112361) (lf 8191093040436098662420) (lf 16175112361) (lf 16175112361)) (lf 3539325)) (node (node (lf 127005875298467) (lf 8634112148975479734316) (lf 127005875298467) (lf 127005875298467)) (node (lf 62127843418185) (lf 8855473099850629562452) (lf 62127843418185) (lf 62127843418185)) (node (lf 811059) (lf 8191210137324945391642) (lf 811059) (lf 811059)) (lf 116557292929096)))) (node (node (node (node (lf 548899) (lf 1080980468130512980) (lf 548899) (lf 548899)) (node (lf 10994736881380184383522) (lf 1008905279020531764) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 6107619411) (lf 9371981935014948159574) (lf 6107619411) (lf 6107619411)) (node (lf 2089207) (lf 7231979450987862016036) (lf 2089207) (lf 2089207))) (node (node (lf 112711552835717) (lf 1080949679992668188) (lf 112711552835717) (lf 112711552835717)) (node (lf 3557187605) (lf 8855464076158700388406) (lf 3557187605) (lf 3557187605)) (node (lf 1777879) (lf 7453160220494521352200) (lf 1777879) (lf 1777879)) (node (lf 3211553) (lf 7969885249331675054128) (lf 3211553) (lf 3211553))) (node (node (lf 12282224791) (lf 14228455508) (lf 12282224791) (lf 12282224791)) (node (lf 139650796011678) (lf 119861129461846) (lf 139650796011678) (lf 139650796011678)) (node (lf 15772459235) (lf 6051225687487578062860) (lf 15772459235) (lf 15772459235)) (lf 3318163)) (node (node (lf 1008894837821505680) (lf 11543314476) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 58829979623499) (lf 1080989262411497544) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584194661) (lf 7010510428015306260502) (lf 7584194661) (lf 7584194661)) (lf 128654135877738))) (node (node (node (lf 7158066364012550996100) (lf 810740302372831260) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532859376786292772) (lf 8486457135990288580660) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12544308436063486623764) (lf 9372026976508780085344) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1007725) (lf 7453277330577507614758) (lf 1007725) (lf 1007725))) (node (node (lf 927828394321723526) (lf 8634085118581622439964) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 105015642841255) (lf 1026922976333332538) (lf 105015642841255) (lf 105015642841255)) (node (lf 120410617757850) (lf 7674584199774221926408) (lf 120410617757850) (lf 120410617757850)) (node (lf 3277113) (lf 8781587032269226901566) (lf 3277113) (lf 3277113))) (node (node (lf 118757323341960) (lf 139649252048968) (lf 118757323341960) (lf 118757323341960)) (node (lf 1613893) (lf 139653010145376) (lf 1613893) (lf 1613893)) (node (lf 15369789605) (lf 7231889365801174908940) (lf 15369789605) (lf 15369789605)) (lf 3457383)) (node (node (lf 55528894341157) (lf 1080958476085690412) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921925) (lf 8412724216084984234060) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203907735783) (lf 8781505945485701529622) (lf 140203907735783) (lf 140203907735783)) (lf 1008906381418037302))) (node (node (node (lf 13221601413) (lf 8486276978811053899804) (lf 13221601413) (lf 13221601413)) (node (lf 516139) (lf 8855464075059188760628) (lf 516139) (lf 516139)) (node (lf 47834326425623) (lf 891802894427799588) (lf 47834326425623) (lf 47834326425623)) (node (lf 1148553160883421374) (lf 8191246172719034187814) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 5570256915) (lf 819754099502661684) (lf 5570256915) (lf 5570256915)) (node (lf 2555956) (lf 9371909862027747311674) (lf 2555956) (lf 2555956)) (node (lf 122610245099679) (lf 7674701293364533772296) (lf 122610245099679) (lf 122610245099679)) (node (lf 3408201) (lf 8781623065464292442182) (lf 3408201) (lf 3408201))) (node (node (lf 8043618171440365453450) (lf 1026938374059753558) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1026937276964839618) (lf 1035940071326974024) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16577781927) (lf 7010456383720266088468) (lf 16577781927) (lf 16577781927)) (lf 3473779)) (node (node (lf 125905692565637) (lf 8855401020266358947884) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027448519) (lf 8634040113371674230868) (lf 14027448519) (lf 14027448519)) (node (lf 16175194321) (lf 6125039693076896153626) (lf 16175194321) (lf 16175194321)) (lf 14362402902))) (node (node (node (lf 11342585993) (lf 112160655638556) (lf 11342585993) (lf 11342585993)) (node (lf 3557187619) (lf 954863182198407222) (lf 3557187619) (lf 3557187619)) (node (lf 9076798002144061571222) (lf 972891876573773904) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260685) (lf 7305793452179133595690) (lf 3260685) (lf 3260685))) (node (node (lf 14295408787) (lf 1035927981128466486) (lf 14295408787) (lf 14295408787)) (node (lf 1532061) (lf 15435874376) (lf 1532061) (lf 1532061)) (node (lf 12986944728738332016672) (lf 8191327221019652587528) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3359063)) (node (node (lf 10805829783) (lf 1080990365681320038) (lf 10805829783) (lf 10805829783)) (node (lf 1035945575395639430) (lf 1053959967663112264) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 61030076604459) (lf 7674611227969055965204) (lf 61030076604459) (lf 61030076604459)) (lf 3441023)) (node (node (lf 1035927981128999046) (lf 100067638165556) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1513271053890756680) (lf 9372026969911710318676) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2023635) (lf 7453232291282698944544) (lf 2023635) (lf 2023635)) (lf 125353386082376)))) (node (node (node (node (lf 1204357) (lf 1080981567373705302) (lf 1204357) (lf 1204357)) (node (lf 837764100167843978) (lf 1080962874132201524) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14698586323) (lf 8855464095949909688410) (lf 14698586323) (lf 14698586323)) (node (lf 17114783975) (lf 8781505953182282924068) (lf 17114783975) (lf 17114783975))) (node (node (lf 7527046280383705464964) (lf 8855355975473992138780) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12148170901) (lf 12482838586) (lf 12148170901) (lf 12148170901)) (node (lf 1843417) (lf 8781325793804024987656) (lf 1843417) (lf 1843417)) (node (lf 3227941) (lf 7305793463174249873470) (lf 3227941) (lf 3227941))) (node (node (lf 10805764245) (lf 15302197348) (lf 10805764245) (lf 10805764245)) (node (lf 5033730115) (lf 128657222615126) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 7231817308207136849932) (lf 15504007363) (lf 15504007363)) (lf 3440993)) (node (node (lf 11208532131) (lf 125355869110316) (lf 11208532131) (lf 11208532131)) (node (lf 129206509478091) (lf 1144040757645852744) (lf 129206509478091) (lf 129206509478091)) (node (lf 7315693613) (lf 7969741119849947774998) (lf 7315693613) (lf 7315693613)) (lf 12080701492))) (node (node (node (lf 2483101701) (lf 92369446305820) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 8265105214304626065460) (lf 95119232770189) (lf 95119232770189)) (node (lf 117112149942421) (lf 8855491123045232099428) (lf 117112149942421) (lf 117112149942421)) (node (lf 14093884496544902529118) (lf 7674701309857208188966) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14026940557) (lf 9371972895929856196636) (lf 14026940557) (lf 14026940557)) (node (lf 135802505322663) (lf 1144016568389795898) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825498701915) (lf 7453232278088559411208) (lf 69825498701915) (lf 69825498701915)) (node (lf 3506491) (lf 7969885260326791331908) (lf 3506491) (lf 3506491))) (node (node (lf 50031738724379) (lf 1026932876501614668) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042054213) (lf 139653278580836) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808365607) (lf 7305703363693911605260) (lf 61029808365607) (lf 61029808365607)) (lf 3441003)) (node (node (lf 10773348927598900822020) (lf 8412634126500250615852) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12249124496039062568972) (lf 8486529206778466173004) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1144046262788374758) (lf 8191237156723686408214) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 1035927979182309430))) (node (node (node (lf 7231862348606289805445) (lf 8043591149838238384156) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 909375) (lf 9371999930721760002100) (lf 909375) (lf 909375)) (node (lf 103367511432038939215151126) (lf 855777395541000234) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260675) (lf 8191264187117543702566) (lf 3260675) (lf 3260675))) (node (node (lf 14161191059) (lf 963869287578779700) (lf 14161191059) (lf 14161191059)) (node (lf 11585104749883086422042) (lf 8855446063959214129210) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8265145767599913156766) (lf 7305793433487435923464) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3162443) (lf 8781623070961850581072) (lf 3162443) (lf 3162443))) (node (node (lf 18143888236557) (lf 1144031964371599446) (lf 18143888236557) (lf 18143888236557)) (node (lf 8412670172895966150788) (lf 963886874261880904) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805726941351) (lf 6051252713483388846100) (lf 135805726941351) (lf 135805726941351)) (lf 3187075)) (node (node (lf 8412490009117514285188) (lf 8412724198492798189612) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14966972619) (lf 9371927890719907987540) (lf 14966972619) (lf 14966972619)) (node (lf 132507124760752) (lf 7674566195271317061658) (lf 132507124760752) (lf 132507124760752)) (lf 15301959780))) (node (node (node (lf 1400971) (lf 123155772080156) (lf 1400971) (lf 1400971)) (node (lf 12282405043) (lf 8412634131997808754742) (lf 12282405043) (lf 12282405043)) (node (lf 1777753) (lf 1071978764957499486) (lf 1777753) (lf 1777753)) (node (lf 3227925) (lf 8781541985277836836906) (lf 3227925) (lf 3227925))) (node (node (lf 12147925125) (lf 12483625018) (lf 12147925125) (lf 12147925125)) (node (lf 102266662387868) (lf 116561923440716) (lf 102266662387868) (lf 102266662387868)) (node (lf 123710025113761) (lf 6051198665889813790732) (lf 123710025113761) (lf 123710025113761)) (lf 3490135)) (node (node (lf 12819095707) (lf 1144046258022760560) (lf 12819095707) (lf 12819095707)) (node (lf 48933166964805) (lf 1026940568519524424) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411962027) (lf 8191210134026410508308) (lf 131407411962027) (lf 131407411962027)) (lf 85771235688476)) (node (node (lf 11342766245) (lf 12080185396) (lf 11342766245) (lf 11342766245)) (node (lf 132506252353741) (lf 9371927891819419615318) (lf 132506252353741) (lf 132506252353741)) (node (lf 1728691) (lf 7674701306558673305632) (lf 1728691) (lf 1728691)) (lf 131950455947336)))) (node (node (node (node (lf 1335431) (lf 1035951068658057312) (lf 1335431) (lf 1335431)) (node (lf 1053944578863022218) (lf 8486421107193269551156) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14430134419) (lf 8486529217773582450784) (lf 14430134419) (lf 14430134419)) (node (lf 16577781943) (lf 7674737337554715590692) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187975) (lf 8634040082585348653084) (lf 1187975) (lf 1187975)) (node (lf 1499191) (lf 123157785346106) (lf 1499191) (lf 1499191)) (node (lf 12765696389844703002650) (lf 8191047997842755108872) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3195179) (lf 8781532989073698357310) (lf 3195179) (lf 3195179))) (node (node (lf 14563942551) (lf 17047027838) (lf 14563942551) (lf 14563942551)) (node (lf 14161584323) (lf 126458467762266) (lf 14161584323) (lf 14161584323)) (node (lf 8634112179769926238370) (lf 6125039685380314759180) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3375461)) (node (node (lf 11476983971) (lf 139649520484396) (lf 11476983971) (lf 11476983971)) (node (lf 129207314800843) (lf 8265096220299510841420) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826572574827) (lf 7010555464011580047382) (lf 69826572574827) (lf 69826572574827)) (lf 12214951990))) (node (node (node (lf 2483200005) (lf 1008898685977493532) (lf 2483200005) (lf 2483200005)) (node (lf 11879686285) (lf 8412697181293080428596) (lf 11879686285) (lf 11879686285)) (node (lf 117112082825364) (lf 882780302010253320) (lf 117112082825364) (lf 117112082825364)) (node (lf 140204310388959) (lf 7305793449980110340134) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 11879587985) (lf 819749701456150572) (lf 11879587985) (lf 11879587985)) (node (lf 1107989974220161190) (lf 9371864826031473524794) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1576329145255452762) (lf 7453250292487068925960) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 3547567) (lf 8191291225207982391364) (lf 3547567) (lf 3547567))) (node (node (lf 1270064576834265106) (lf 981901278274338900) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 97926681079912863791333380) (lf 131957099724906) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13208400242012121219110) (lf 7305793435686459179020) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408241)) (node (node (lf 125905692565667) (lf 9371864818334892130348) (lf 125905692565667) (lf 125905692565667)) (node (lf 112713566560397) (lf 8634112166567665778764) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144045712696983758) (lf 8781541974282720559126) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 102263910105146))) (node (node (node (lf 1630343) (lf 100066027552796) (lf 1630343) (lf 1630343)) (node (lf 97318323159184) (lf 117659958689846) (lf 97318323159184) (lf 97318323159184)) (node (lf 122610110881943) (lf 972881980969123902) (lf 122610110881943) (lf 122610110881943)) (node (lf 3211529) (lf 8781587019075087368230) (lf 3211529) (lf 3211529))) (node (node (lf 12013756563) (lf 1080962877890625588) (lf 12013756563) (lf 12013756563)) (node (lf 12550824107) (lf 9371999934020294885434) (lf 12550824107) (lf 12550824107)) (node (lf 9371950412022486253726) (lf 8191237149027105013768) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3244369)) (node (node (lf 88521223397517) (lf 1035951070872649824) (lf 88521223397517) (lf 88521223397517)) (node (lf 56630687899719) (lf 1035944469373550664) (lf 56630687899719) (lf 56630687899719)) (node (lf 1974503) (lf 7305631310497920057364) (lf 1974503) (lf 1974503)) (lf 3416479)) (node (node (lf 1368103) (lf 8486529189186280128556) (lf 1368103) (lf 1368103)) (node (lf 16040845519) (lf 8634103163766457532500) (lf 16040845519) (lf 16040845519)) (node (lf 974931) (lf 8191147086930162090010) (lf 974931) (lf 974931)) (lf 17046757502))) (node (node (node (lf 1206988891270258692) (lf 131951865233436) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 12550856883) (lf 8486457137089800208438) (lf 12550856883) (lf 12550856883)) (node (lf 53332287332425) (lf 6051162634893771505672) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227927) (lf 7231979457584931782704) (lf 3227927) (lf 3227927))) (node (node (lf 7822230220957683957892) (lf 963872586113663034) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1432213954964701238) (lf 117661971955796) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 123709957996704) (lf 7010429357724455305228) (lf 123709957996704) (lf 123709957996704)) (lf 3342681)) (node (node (lf 14966841503) (lf 8855247897879028072492) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964745) (lf 1144034160575987784) (lf 48933166964745) (lf 48933166964745)) (node (lf 130857656139946) (lf 7969885233938512265236) (lf 130857656139946) (lf 130857656139946)) (lf 1376395)) (node (node (lf 97318121808009) (lf 125356405981236) (lf 97318121808009) (lf 97318121808009)) (node (lf 1080978823360118928) (lf 8855446079352376918102) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 958517) (lf 7674728328156437577760) (lf 958517) (lf 958517)) (lf 1026932874287022156))))) (node (node (node (node (node (lf 286725) (lf 1035944471856726100) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 918833285130944564) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 9371972927815693402198) (lf 6107603027) (lf 6107603027)) (node (lf 7986798679) (lf 7305676355290286866468) (lf 7986798679) (lf 7986798679))) (node (node (lf 112710479126669) (lf 1026906483658915868) (lf 112710479126669) (lf 112710479126669)) (node (lf 6863008549520194945170) (lf 8855446061760190873654) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14564384981) (lf 6272568599774962565128) (lf 14564384981) (lf 14564384981)) (node (lf 3195163) (lf 7674728336952530599984) (lf 3195163) (lf 3195163))) (node (node (lf 152837888065559) (lf 1144016571208810554) (lf 152837888065559) (lf 152837888065559)) (node (lf 105015844192414) (lf 128657088397396) (lf 105015844192414) (lf 105015844192414)) (node (lf 7181475939) (lf 7969660049559096819724) (lf 7181475939) (lf 7181475939)) (lf 3490139)) (node (node (lf 15100813471) (lf 8633895976193365557292) (lf 15100813471) (lf 15100813471)) (node (lf 12101460473106039095364) (lf 1144037459110920264) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 7315742821) (lf 7010483406417541988374) (lf 7315742821) (lf 7315742821)) (lf 125355600961636))) (node (node (node (lf 1335443) (lf 1080990363466727526) (lf 1335443) (lf 1335443)) (node (lf 59926403964941) (lf 8043735278220454035508) (lf 59926403964941) (lf 59926403964941)) (node (lf 46734814781461) (lf 8855473106447699329120) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007723) (lf 7010528451209908797478) (lf 1007723) (lf 1007723))) (node (node (lf 1302663) (lf 8855419025868775440412) (lf 1302663) (lf 1302663)) (node (lf 3691307031) (lf 918836583665827898) (lf 3691307031) (lf 3691307031)) (node (lf 122060489244874) (lf 6493992579054663139336) (lf 122060489244874) (lf 122060489244874)) (node (lf 3506485) (lf 7969903271426765963326) (lf 3506485) (lf 3506485))) (node (node (lf 14563942537) (lf 125355600674888) (lf 14563942537) (lf 14563942537)) (node (lf 14161633475) (lf 126458870415456) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076771388835266596) (lf 7305649320498383061004) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359079)) (node (node (lf 8338730055520019054755) (lf 1026915279751938092) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8634058123378647646346) (lf 9371900864724097204300) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507192090855) (lf 7674701301061115166742) (lf 132507192090855) (lf 132507192090855)) (lf 963870384875814966))) (node (node (node (lf 13221568645) (lf 1144006674798854172) (lf 13221568645) (lf 13221568645)) (node (lf 516145) (lf 8855446060660679245876) (lf 516145) (lf 516145)) (node (lf 52232775721031) (lf 882786899080019988) (lf 52232775721031) (lf 52232775721031)) (node (lf 140204243271870) (lf 7453376409769309945894) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1543675923) (lf 1026915284315570220) (lf 1543675923) (lf 1543675923)) (node (lf 20938407988) (lf 8265105217603160948794) (lf 20938407988) (lf 20938407988)) (node (lf 123710025195679) (lf 7674638242969750470664) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227975) (lf 8191291226307494019142) (lf 3227975) (lf 3227975))) (node (node (lf 6862900449933387776138) (lf 1144030864859971668) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 117111747289221) (lf 981896874993221704) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577847527) (lf 8781623033578455236620) (lf 16577847527) (lf 16577847527)) (lf 3359091)) (node (node (lf 125906229469349) (lf 9371900847131911159852) (lf 125906229469349) (lf 125906229469349)) (node (lf 112713499443340) (lf 8265105231896812109908) (lf 112713499443340) (lf 112713499443340)) (node (lf 62129722499121) (lf 8191327228716233981974) (lf 62129722499121) (lf 62129722499121)) (lf 13691347020))) (node (node (node (lf 17717329929) (lf 8855274910680699322396) (lf 17717329929) (lf 17717329929)) (node (lf 1466419) (lf 128655075131446) (lf 1466419) (lf 1466419)) (node (lf 122609976533143) (lf 936857582399258694) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178765) (lf 7453340383171314171946) (lf 3178765) (lf 3178765))) (node (node (lf 10182836931262867980292) (lf 963870387090407478) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 855786745484361882) (lf 14630469704) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332287299617) (lf 8781541966586139164680) (lf 53332287299617) (lf 53332287299617)) (lf 3473749)) (node (node (lf 10537312397) (lf 1053967668405420132) (lf 10537312397) (lf 10537312397)) (node (lf 118211393151171) (lf 1008923970718318664) (lf 118211393151171) (lf 118211393151171)) (node (lf 1876137) (lf 7453232284685629177876) (lf 1876137) (lf 1876137)) (lf 3359103)) (node (node (lf 819747502366670982) (lf 8855473077860397006892) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 62128917192781) (lf 9371981933915436531796) (lf 62128917192781) (lf 62128917192781)) (node (lf 679987) (lf 7969885237237047148570) (lf 679987) (lf 679987)) (lf 117656804573256)))) (node (node (node (node (lf 1161964990027153412) (lf 1008923973335646294) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 129204227498147) (lf 1026919677798449204) (lf 129204227498147) (lf 129204227498147)) (node (lf 5839151171) (lf 9372026971011221946454) (lf 5839151171) (lf 5839151171)) (node (lf 2023655) (lf 7305766427282834440228) (lf 2023655) (lf 2023655))) (node (node (lf 112711552966797) (lf 1144000075715379228) (lf 112711552966797) (lf 112711552966797)) (node (lf 3557072917) (lf 9371972910223507357750) (lf 3557072917) (lf 3557072917)) (node (lf 15101272277) (lf 7674521149379438624776) (lf 15101272277) (lf 15101272277)) (node (lf 3244321) (lf 8191246178216592326704) (lf 3244321) (lf 3244321))) (node (node (lf 14429905047) (lf 14362673238) (lf 14429905047) (lf 14429905047)) (node (lf 1144019321196298398) (lf 123159664394326) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 15369789635) (lf 6125012663782550487052) (lf 15369789635) (lf 15369789635)) (lf 3342687)) (node (node (lf 1335331) (lf 116559775957036) (lf 1335331) (lf 1335331)) (node (lf 1486237360156401730) (lf 1144039658134208584) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 7584194637) (lf 7305658333195195957270) (lf 7584194637) (lf 7584194637)) (lf 131952670728304))) (node (node (node (lf 1089541) (lf 819747501627588636) (lf 1089541) (lf 1089541)) (node (lf 97318390292645) (lf 8634031088580233429044) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544308434414017740820) (lf 8634112179761805312100) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 208915397509228) (lf 7231979452087373643814) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 9731940489) (lf 8486529180390187106332) (lf 9731940489) (lf 9731940489)) (node (lf 105015642841239) (lf 1035930175722291258) (lf 105015642841239) (lf 105015642841239)) (node (lf 999919527894007962) (lf 6272640657369000624136) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309881) (lf 8191327250706466537534) (lf 3309881) (lf 3309881))) (node (node (lf 118757994446984) (lf 954875282463555660) (lf 118757994446984) (lf 118757994446984)) (node (lf 55531042021443) (lf 126459138850916) (lf 55531042021443) (lf 55531042021443)) (node (lf 15369543845) (lf 7305676342096147333132) (lf 15369543845) (lf 15369543845)) (lf 3506535)) (node (node (lf 55528894275589) (lf 1144008871808401452) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535388921869) (lf 8486511192379956658252) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203907735759) (lf 7305793441184017317910) (lf 140203907735759) (lf 140203907735759)) (lf 1026920779659116598))) (node (node (node (lf 11074183301) (lf 8633850931400998748188) (lf 11074183301) (lf 11074183301)) (node (lf 909355) (lf 9371972909123995729972) (lf 909355) (lf 909355)) (node (lf 52232641372183) (lf 909818392046288934) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 8781541983078813581350) (lf 3162371) (lf 3162371))) (node (node (lf 10134659219) (lf 12080971828) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 8634058113476532584506) (lf 1531963) (lf 1531963)) (node (lf 140202699612367) (lf 7969849198544423469064) (lf 140202699612367) (lf 140202699612367)) (node (lf 3424585) (lf 8781650087062056714310) (lf 3424585) (lf 3424585))) (node (node (lf 8043618172539877081226) (lf 1035945573314510934) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 954875284410613892) (lf 1053954470104891464) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15503777959) (lf 7231817312605183361044) (lf 15503777959) (lf 15503777959)) (lf 3506547)) (node (node (lf 125906229436549) (lf 8412697176895033917484) (lf 125906229436549) (lf 125906229436549)) (node (lf 14966989007) (lf 9371909876321398472788) (lf 14966989007) (lf 14966989007)) (node (lf 16175194289) (lf 7010483408616565243930) (lf 16175194289) (lf 16175194289)) (lf 14630871130))) (node (node (node (lf 756683911430455428) (lf 116558702215196) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3557187603) (lf 1035927976699035702) (lf 3557187603) (lf 3557187603)) (node (lf 9076770979996205891734) (lf 972891876976427088) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293453) (lf 7453367404769078444074) (lf 3293453) (lf 3293453))) (node (node (lf 117110136283283) (lf 1053942379637981238) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482925) (lf 15704342600) (lf 1482925) (lf 1482925)) (node (lf 1585320401054597152) (lf 5534689831825006821388) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3408215)) (node (node (lf 12819112095) (lf 1144040760464621670) (lf 12819112095) (lf 12819112095)) (node (lf 1035945575865442438) (lf 1080981565829988424) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 109412288176133265261609034) (lf 8781415872393642328084) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3473791)) (node (node (lf 1035927981061849222) (lf 8412535051706494795828) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 123709085573325) (lf 8412697199984778100822) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023603) (lf 7453250305681208459296) (lf 2023603) (lf 2023603)) (lf 126452897726536)))) (node (node (node (node (lf 1335429) (lf 1080981567642140758) (lf 1335429) (lf 1335429)) (node (lf 1053936882281627786) (lf 1144013269854912564) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14295916739) (lf 9371972930014716657754) (lf 14295916739) (lf 14295916739)) (node (lf 17114783959) (lf 7305793448880598712356) (lf 17114783959) (lf 17114783959))) (node (node (lf 7527046286980976582794) (lf 8412670146501176623132) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 99517816152213) (lf 116560715481146) (lf 99517816152213) (lf 99517816152213)) (node (lf 1794139) (lf 5903651732698609958920) (lf 1794139) (lf 1794139)) (node (lf 3309861) (lf 7674728344649111994430) (lf 3309861) (lf 3309861))) (node (node (lf 10134659209) (lf 15436415078) (lf 10134659209) (lf 10134659209)) (node (lf 5033746499) (lf 131955757547606) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 7305604284502109274124) (lf 15504007331) (lf 15504007331)) (lf 3473761)) (node (node (lf 11476967587) (lf 126455380754476) (lf 11476967587) (lf 11476967587)) (node (lf 120410282221763) (lf 1080992560946430024) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315497005) (lf 8191102048734865047574) (lf 7315497005) (lf 7315497005)) (lf 1080962875944468532))) (node (node (node (lf 4630585349) (lf 918826693429919772) (lf 4630585349) (lf 4630585349)) (node (lf 11611234445) (lf 8412679166894570913844) (lf 11611234445) (lf 11611234445)) (node (lf 119311307415701) (lf 9371999957110039068772) (lf 119311307415701) (lf 119311307415701)) (node (lf 14093884496544902529086) (lf 7969849215037097885734) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805715081) (lf 8634112140179386712092) (lf 10805715081) (lf 10805715081)) (node (lf 135802505322647) (lf 7822338323837052616762) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825498701911) (lf 7674593206973476683784) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522875) (lf 8191246189211708604484) (lf 3522875) (lf 3522875))) (node (node (lf 1270046982634954770) (lf 1053954474265886796) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 55531042086981) (lf 128658296356966) (lf 55531042086981) (lf 55531042086981)) (node (lf 56631493189671) (lf 7231979437793722482700) (lf 56631493189671) (lf 56631493189671)) (lf 3457387)) (node (node (lf 95119098552483) (lf 8486421102795223040044) (lf 95119098552483) (lf 95119098552483)) (node (lf 12249124497688531337228) (lf 8634103159368411021388) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1080995317913796814) (lf 7674737329858134196246) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 1080963975187660854))) (node (node (node (lf 1122439) (lf 8264952078723155656732) (lf 1122439) (lf 1122439)) (node (lf 1450033) (lf 9372026952319524274228) (lf 1450033) (lf 1450033)) (node (lf 103367511405016791359471638) (lf 882798993707925546) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3318163) (lf 8781559997477323096102) (lf 3318163) (lf 3318163))) (node (node (lf 10403111059) (lf 1008905283852566580) (lf 10403111059) (lf 10403111059)) (node (lf 12819325107) (lf 8486529196882861523002) (lf 12819325107) (lf 12819325107)) (node (lf 9371954918371161194654) (lf 7453367386077380771848) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3195211) (lf 8781650092559614853200) (lf 3195211) (lf 3195211))) (node (node (lf 15944730714125) (lf 1008926174573494362) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026937276964839556) (lf 981901273039798344) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 131407143297191) (lf 6125039689778361270292) (lf 131407143297191) (lf 131407143297191)) (lf 3219847)) (node (node (lf 8412526037914533249156) (lf 8486511174787770613804) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16040714443) (lf 8412724220483030745172) (lf 16040714443) (lf 16040714443)) (node (lf 958547) (lf 7453232287984164061210) (lf 958547) (lf 958547)) (lf 15436144742))) (node (node (node (lf 1663115) (lf 125354795368476) (lf 1663115) (lf 1663115)) (node (lf 12550840499) (lf 8855355989767643299894) (lf 12550840499) (lf 12550840499)) (node (lf 53332287348821) (lf 5460866824533992112136) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293461) (lf 7674755355251759988778) (lf 3293461) (lf 3293461))) (node (node (lf 14295408773) (lf 102265856262202) (lf 14295408773) (lf 14295408773)) (node (lf 1564735) (lf 125358016593996) (lf 1564735) (lf 1564735)) (node (lf 123709622460577) (lf 6124985642184786214924) (lf 123709622460577) (lf 123709622460577)) (lf 3178841)) (node (node (lf 14966579355) (lf 7527082324569524437036) (lf 14966579355) (lf 14966579355)) (node (lf 40136939708425) (lf 1035947767908483144) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411765419) (lf 8781505944386189901844) (lf 131407411765419) (lf 131407411765419)) (lf 1026906486276390940)) (node (node (lf 97318121824393) (lf 116560312827956) (lf 97318121824393) (lf 97318121824393)) (node (lf 123709085556881) (lf 8412724221582542372950) (lf 123709085556881) (lf 123709085556881)) (node (lf 135255098540210) (lf 7969849211738563002400) (lf 135255098540210) (lf 135255098540210)) (lf 131950724382792)))) (node (node (node (node (lf 1597575) (lf 1035951068926492768) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 8633995059783214399540) (lf 1417261) (lf 1417261)) (node (lf 14698569923) (lf 8634103170363527299168) (lf 14698569923) (lf 14698569923)) (node (lf 16577650871) (lf 7969885242734605287460) (lf 16577650871) (lf 16577650871))) (node (node (lf 1302673) (lf 8855401011470265925660) (lf 1302673) (lf 1302673)) (node (lf 3691405351) (lf 125356808634426) (lf 3691405351) (lf 3691405351)) (node (lf 12765696388194831515674) (lf 7231844327605877866504) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3309867) (lf 7674737351848366751806) (lf 3309867) (lf 3309867))) (node (node (lf 14563860617) (lf 112161460944968) (lf 14563860617) (lf 14563860617)) (node (lf 15235326147) (lf 128657491050586) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 7010483400919983849484) (lf 1876069) (lf 1876069)) (lf 3391845)) (node (node (lf 12013854883) (lf 918828887084433452) (lf 12013854883) (lf 12013854883)) (node (lf 129207314768067) (lf 8412670172889455689804) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826572574823) (lf 7305703369191469744150) (lf 69826572574823) (lf 69826572574823)) (lf 100064618414134))) (node (node (node (lf 4630814725) (lf 1026913084487008284) (lf 4630814725) (lf 4630814725)) (node (lf 11611185293) (lf 8634058110177997701172) (lf 11611185293) (lf 11611185293)) (node (lf 118761551593620) (lf 666609718516678668) (lf 118761551593620) (lf 118761551593620)) (node (lf 140204310388927) (lf 7453367402570055188518) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14027071633) (lf 11544100908) (lf 14027071633) (lf 14027071633)) (node (lf 1107989974220161174) (lf 7896161328929044070458) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1576329145255452758) (lf 7674611221371986198536) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3178821) (lf 8191327254005001420868) (lf 3178821) (lf 3178821))) (node (node (lf 120407194837147) (lf 1008922876038611028) (lf 120407194837147) (lf 120407194837147)) (node (lf 117111747289283) (lf 139653681234026) (lf 117111747289283) (lf 117111747289283)) (node (lf 13208400238163494748198) (lf 7969876222341210996748) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3441009)) (node (node (lf 125906229436579) (lf 7896161321232462676012) (lf 125906229436579) (lf 125906229436579)) (node (lf 114912724033677) (lf 8855473095452583051340) (lf 114912724033677) (lf 114912724033677)) (node (lf 1974385) (lf 7969903249436533407766) (lf 1974385) (lf 1974385)) (lf 1053944576715079738))) (node (node (node (lf 1122313) (lf 8412535038512355262492) (lf 1122313) (lf 1122313)) (node (lf 131953275011240) (lf 119858981978166) (lf 131953275011240) (lf 131953275011240)) (node (lf 135804250415303) (lf 999903578733396030) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227913) (lf 8191327237512327004198) (lf 3227913) (lf 3227913))) (node (node (lf 14161240211) (lf 1144013272673927220) (lf 14161240211) (lf 14161240211)) (node (lf 12550824091) (lf 9372026955618059157562) (lf 12550824091) (lf 12550824091)) (node (lf 1843297) (lf 8781532959386884407304) (lf 1843297) (lf 1843297)) (lf 3342673)) (node (node (lf 10537361549) (lf 1053965469382164576) (lf 10537361549) (lf 10537361549)) (node (lf 1468220762355195970) (lf 1053958868151468104) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 16175128745) (lf 7674566191972782178324) (lf 16175128745) (lf 16175128745)) (lf 3441021)) (node (node (lf 1324114369164140578) (lf 8634103141776224976940) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 8781650092566125297862) (lf 8855464092651374805076) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1007715) (lf 7231979445490303877146) (lf 1007715) (lf 1007715)) (lf 17046790270))) (node (node (node (lf 1207006483456303108) (lf 139648446742556) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 12282388643) (lf 8265105215404137693238) (lf 12282388643) (lf 12282388643)) (node (lf 12691792317210438565960) (lf 6272523563778688778248) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3277079) (lf 7969849220534656024624) (lf 3277079) (lf 3277079))) (node (node (lf 1237015) (lf 1008908582387449914) (lf 1237015) (lf 1237015)) (node (lf 105015911309471) (lf 119860995244116) (lf 105015911309471) (lf 105015911309471)) (node (lf 1013431976446263456) (lf 7231790286609372577804) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3359067)) (node (node (lf 1318945) (lf 100067101294636) (lf 1318945) (lf 1318945)) (node (lf 48933703852101) (lf 1026943867054456904) (lf 48933703852101) (lf 48933703852101)) (node (lf 130857655943338) (lf 8781587009179482718228) (lf 130857655943338) (lf 130857655943338)) (lf 11275395144)) (node (node (lf 11879653541) (lf 126455917625396) (lf 11879653541) (lf 11879653541)) (node (lf 1080987069898670224) (lf 9371954913417183887446) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023543) (lf 7674737335355692335136) (lf 2023543) (lf 2023543)) (lf 963886877550231636))))) (node (node (node (node (node (lf 548869) (lf 1053958870097805396) (lf 548869) (lf 548869)) (node (lf 3959791659) (lf 954862082686779444) (lf 3959791659) (lf 3959791659)) (node (lf 5704933443) (lf 8634112172065223917654) (lf 5704933443) (lf 5704933443)) (node (lf 7986798647) (lf 7453250307880231714852) (lf 7986798647) (lf 7986798647))) (node (node (lf 112711552868493) (lf 1035913683047874588) (lf 112711552868493) (lf 112711552868493)) (node (lf 1482805) (lf 8486529194683838267446) (lf 1482805) (lf 1482805)) (node (lf 15101272279) (lf 7231799291609604079624) (lf 15101272279) (lf 15101272279)) (node (lf 3244315) (lf 7969876242132420296752) (lf 3244315) (lf 3244315))) (node (node (lf 1252047979033059346) (lf 1376328) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 139650796044470) (lf 131955623329876) (lf 139650796044470) (lf 139650796044470)) (node (lf 7181492323) (lf 8191020978444014092300) (lf 7181492323) (lf 7181492323)) (lf 3162463)) (node (node (lf 15100813469) (lf 102266124582956) (lf 15100813469) (lf 15100813469)) (node (lf 12101460473106039078920) (lf 1035953265466703944) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7315742797) (lf 6125057705276382412822) (lf 7315742797) (lf 7315742797)) (lf 125355600994404))) (node (node (node (lf 1597587) (lf 1080990363735162982) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 8265096207105371308084) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972254741) (lf 9371981940512506298464) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007707) (lf 7453250308979743342630) (lf 1007707) (lf 1007707))) (node (node (lf 1695879) (lf 8412724189696705167388) (lf 1695879) (lf 1695879)) (node (lf 7986405399) (lf 954865381221662778) (lf 7986405399) (lf 7986405399)) (node (lf 122060489244826) (lf 7231862342004387381256) (lf 122060489244826) (lf 122060489244826)) (node (lf 3522869) (lf 7969930293024530235454) (lf 3522869) (lf 3522869))) (node (node (lf 87970997764232) (lf 126455112319048) (lf 87970997764232) (lf 87970997764232)) (node (lf 15235375299) (lf 128657893703776) (lf 15235375299) (lf 15235375299)) (node (lf 13134604257418382180388) (lf 7453232280287582666764) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3408231)) (node (node (lf 1351717) (lf 1035922479140896812) (lf 1351717) (lf 1351717)) (node (lf 8634058124478159274122) (lf 8855401037858544992332) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140203907735787) (lf 7969849206241004863510) (lf 140203907735787) (lf 140203907735787)) (lf 963870385144250422))) (node (node (node (lf 10000375941) (lf 8043555121041219354652) (lf 10000375941) (lf 10000375941)) (node (lf 909361) (lf 8486529193584326639668) (lf 909361) (lf 909361)) (node (lf 52232775720983) (lf 882793496149786656) (lf 52232775720983) (lf 52232775720983)) (node (lf 140204243140798) (lf 7674737338654227218470) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1812111379) (lf 1035922483570327596) (lf 1812111379) (lf 1812111379)) (node (lf 20938407988) (lf 8412679170193105797178) (lf 20938407988) (lf 20938407988)) (node (lf 140202833862815) (lf 7231979435594699227144) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260743) (lf 8781587036667273412678) (lf 3260743) (lf 3260743))) (node (node (lf 8043492070650799079562) (lf 981902377785966678) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125907840311429) (lf 1008918473160097864) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911047) (lf 6051225691885624573972) (lf 16040911047) (lf 16040911047)) (lf 3391859)) (node (node (lf 125905424130181) (lf 8412679162496524402732) (lf 125905424130181) (lf 125905424130181)) (node (lf 114362968211596) (lf 8412679184486756958292) (lf 114362968211596) (lf 114362968211596)) (node (lf 1657386792662171728) (lf 8781650060673777647638) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 14228185172))) (node (node (node (lf 9731907717) (lf 9371783744745506291740) (lf 9731907717) (lf 9731907717)) (node (lf 3691421747) (lf 131953610063926) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571270) (lf 972886379418288198) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195149) (lf 7969849217236121141290) (lf 3195149) (lf 3195149))) (node (node (lf 10182981059645083369476) (lf 1008906383364194358) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1532085) (lf 15033172040) (lf 1532085) (lf 1532085)) (node (lf 1585320401457315920) (lf 7969930263337716285448) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3490133)) (node (node (lf 720662262378037388) (lf 1080989266169692260) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 963883583311200390) (lf 1026938369496236104) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1974441) (lf 6494019607249497178132) (lf 1974441) (lf 1974441)) (lf 3383707)) (node (node (lf 1035920284480454790) (lf 8855491092258906521644) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 62128917192777) (lf 8855491114249139077204) (lf 62128917192777) (lf 62128917192777)) (node (lf 111830139851395718072385586) (lf 8191327230915257237530) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 119856096297032)))) (node (node (node (node (lf 1106053) (lf 1008923973604081750) (lf 1106053) (lf 1106053)) (node (lf 129205167038635) (lf 1035926877187407924) (lf 129205167038635) (lf 129205167038635)) (node (lf 5839151123) (lf 8412724223781565628506) (lf 5839151123) (lf 5839151123)) (node (lf 2023639) (lf 7969849213937586257956) (lf 2023639) (lf 2023639))) (node (node (lf 6346382602072256233604) (lf 8265060165114212745244) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11363716796102272647188) (lf 8634112154473037873206) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101272277) (lf 7969669054559328321544) (lf 15101272277) (lf 15101272277)) (node (lf 3277089) (lf 8781623053369664536624) (lf 3277089) (lf 3277089))) (node (node (lf 118209782145171) (lf 14631108698) (lf 118209782145171) (lf 118209782145171)) (node (lf 1597507) (lf 125358687682646) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 6272586616372495335436) (lf 15369789603) (lf 15369789603)) (lf 3375457)) (node (node (lf 2617548835) (lf 117659287601196) (lf 2617548835) (lf 2617548835)) (node (lf 1486246156249423938) (lf 1053968763756265544) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 7584194605) (lf 7453232285785140805654) (lf 7584194605) (lf 7584194605)) (lf 11543863340))) (node (node (node (lf 872488965) (lf 837761900137103388) (lf 872488965) (lf 872488965)) (node (lf 11879686315) (lf 8855392017465150701620) (lf 11879686315) (lf 11879686315)) (node (lf 12544308436063486509076) (lf 8855473108646722584676) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2089087) (lf 7305766428382346068006) (lf 2089087) (lf 2089087))) (node (node (lf 10805715085) (lf 8634103132980131954716) (lf 10805715085) (lf 10805715085)) (node (lf 100617327796375) (lf 1053944574500208698) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 7231871349203642138632) (lf 1826911) (lf 1826911)) (node (lf 3359035) (lf 8781623061066245931070) (lf 3359035) (lf 3359035))) (node (node (lf 118757994430600) (lf 963882481718313036) (lf 118757994430600) (lf 118757994430600)) (node (lf 46734412161093) (lf 128658162139236) (lf 46734412161093) (lf 46734412161093)) (node (lf 125909249589412) (lf 7453250294686092181516) (lf 125909249589412) (lf 125909249589412)) (lf 3359083)) (node (node (lf 10773132750418740527108) (lf 7822338316140471222316) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12249124497688531386436) (lf 8855446073854818779212) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 140203773485287) (lf 7674728322658879438870) (lf 140203773485287) (lf 140203773485287)) (lf 1026920779927552054))) (node (node (node (lf 13221666949) (lf 9371720694350722990108) (lf 13221666949) (lf 13221666949)) (node (lf 516135) (lf 8855473082258443518004) (lf 516135) (lf 516135)) (node (lf 65426780905495) (lf 909818392448942118) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195139) (lf 7674755353052736733222) (lf 3195139) (lf 3195139))) (node (node (lf 10403094675) (lf 98967321378868) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909034) (lf 9371927876426256826426) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 140202699612319) (lf 8191210127429340741640) (lf 140202699612319) (lf 140202699612319)) (node (lf 3457353) (lf 8191327257303536304202) (lf 3457353) (lf 3457353))) (node (node (lf 1286173) (lf 1053959971824025686) (lf 1286173) (lf 1286173)) (node (lf 1026932878448541828) (lf 1080976068271767624) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407143526599) (lf 7305604288900155785236) (lf 131407143526599) (lf 131407143526599)) (lf 3252619)) (node (node (lf 6641602578041397330052) (lf 8486484153190006341676) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 16040730831) (lf 8265123246295321624660) (lf 16040730831) (lf 16040730831)) (node (lf 132507191877809) (lf 7231844337501482516506) (lf 132507191877809) (lf 132507191877809)) (lf 15033491552))) (node (node (node (lf 1155211) (lf 117658213859356) (lf 1155211) (lf 1155211)) (node (lf 3959873587) (lf 1080963973643829302) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061472918) (lf 999913474338046032) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178773) (lf 7674728333653995716650) (lf 3178773) (lf 3178773))) (node (node (lf 12147990677) (lf 1080963977402253366) (lf 12147990677) (lf 12147990677)) (node (lf 1482909) (lf 16107044936) (lf 1482909) (lf 1482909)) (node (lf 123710025179345) (lf 5682263784414951669772) (lf 123710025179345) (lf 123710025179345)) (lf 3424599)) (node (node (lf 14966595743) (lf 1080992564704575594) (lf 14966595743) (lf 14966595743)) (node (lf 8486466157489704943750) (lf 1144031961552699464) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 109412288176133265261609002) (lf 7674638249566820237332) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3506559)) (node (node (lf 97318121824421) (lf 8855256909476329340980) (lf 97318121824421) (lf 97318121824421)) (node (lf 132505178595533) (lf 8486484176279750525014) (lf 132505178595533) (lf 132505178595533)) (node (lf 1859795) (lf 7231979448788838760480) (lf 1859795) (lf 1859795)) (lf 128651921014856)))) (node (node (node (node (lf 1597573) (lf 1026940570868416602) (lf 1597573) (lf 1597573)) (node (lf 1053944578930204810) (lf 7822338320538517733428) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 14295916691) (lf 9371981937213971415130) (lf 14295916691) (lf 14295916691)) (node (lf 17114783927) (lf 7674728330355460833316) (lf 17114783927) (lf 17114783927))) (node (node (lf 7527046286980775231620) (lf 8855392004271011168284) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12148056213) (lf 117660227125306) (lf 12148056213) (lf 12148056213)) (node (lf 52232909840411) (lf 6272586614173472079880) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162407) (lf 7969876249829001691198) (lf 3162407) (lf 3162407))) (node (node (lf 14563860629) (lf 15704850538) (lf 14563860629) (lf 14563860629)) (node (lf 13356277955) (lf 139652339056726) (lf 13356277955) (lf 13356277955)) (node (lf 15772442819) (lf 7674539165976971395084) (lf 15772442819) (lf 15772442819)) (lf 3490145)) (node (node (lf 12013838499) (lf 128654404042796) (lf 12013838499) (lf 12013838499)) (node (lf 129206375243971) (lf 1144042956669141064) (lf 129206375243971) (lf 129206375243971)) (node (lf 1957999) (lf 8781397859094644441110) (lf 1957999) (lf 1957999)) (lf 837769595577647158))) (node (node (node (lf 1409392645) (lf 954855490448949276) (lf 1409392645) (lf 1409392645)) (node (lf 11879686309) (lf 8634040095779488186420) (lf 11879686309) (lf 11879686309)) (node (lf 118761551708356) (lf 9372026978707803340900) (lf 118761551708356) (lf 118761551708356)) (node (lf 14093884496544902398014) (lf 8191210143922015158310) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11879456905) (lf 9371981903129110954012) (lf 11879456905) (lf 11879456905)) (node (lf 135801968320663) (lf 8412634134196832010298) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825364451415) (lf 8781397851398063046664) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309887) (lf 8781541999571487998020) (lf 3309887) (lf 3309887))) (node (node (lf 1270064574820999186) (lf 1080976072030158924) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 55531042021381) (lf 131956831289446) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029808136231) (lf 7969849200743446724620) (lf 61029808136231) (lf 61029808136231)) (lf 3285391)) (node (node (lf 99517145063587) (lf 8633995055385167888428) (lf 99517145063587) (lf 99517145063587)) (node (lf 114912724082885) (lf 8855464088253328293964) (lf 114912724082885) (lf 114912724082885)) (node (lf 1144046262788374734) (lf 7969885235038023893014) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 12483387450))) (node (node (node (lf 1237127) (lf 8486313007608072929308) (lf 1237127) (lf 1237127)) (node (lf 132503030833297) (lf 12214403126) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511432038939215052822) (lf 882809988421550142) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3482023) (lf 7969930279830390702118) (lf 3482023) (lf 3482023))) (node (node (lf 12013723795) (lf 1026919682362081332) (lf 12013723795) (lf 12013723795)) (node (lf 12819325099) (lf 8634103149472806371386) (lf 12819325099) (lf 12819325099)) (node (lf 9371954918371161129118) (lf 7674728314962298044424) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3457357) (lf 8781650096957661364312) (lf 3457357) (lf 3457357))) (node (node (lf 18143888187405) (lf 1080983768611553370) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 1008922871206674504) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 7010483405318030360596) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375485)) (node (node (lf 8412526040113556504708) (lf 8634085127377715462188) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14966972615) (lf 8486511196778003169364) (lf 14966972615) (lf 14966972615)) (node (lf 1007735) (lf 7453250302382673575962) (lf 1007735) (lf 1007735)) (lf 15704612970))) (node (node (node (lf 1155085) (lf 126454307012636) (lf 1155085) (lf 1155085)) (node (lf 12148170915) (lf 7896161326730020814902) (lf 12148170915) (lf 12148170915)) (node (lf 48934106603593) (lf 5682227753418909384712) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162391) (lf 7969903260431649685546) (lf 3162391) (lf 3162391))) (node (node (lf 14295670933) (lf 918836589839876154) (lf 14295670933) (lf 14295670933)) (node (lf 69823216705591) (lf 131955086458956) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709958062288) (lf 6272559594774731063308) (lf 123709958062288) (lf 123709958062288)) (lf 3211609)) (node (node (lf 12819095703) (lf 8412526040109193527340) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852103) (lf 1053962166686400584) (lf 48933703852103) (lf 48933703852103)) (node (lf 129207851638955) (lf 7305793440084505690132) (lf 129207851638955) (lf 129207851638955)) (lf 100066833522742)) (node (node (lf 11879653543) (lf 117659824472116) (lf 11879653543) (lf 11879653543)) (node (lf 132505178579089) (lf 8486511197877514797142) (lf 132505178579089) (lf 132505178579089)) (node (lf 958565) (lf 8191210140623480274976) (lf 958565) (lf 958565)) (lf 139647037456456)))) (node (node (node (node (lf 1204363) (lf 1080987065200279648) (lf 1204363) (lf 1204363)) (node (lf 26941055131685) (lf 8855355988668131672116) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569875) (lf 8855464099248444571744) (lf 14698569875) (lf 14698569875)) (node (lf 2023641) (lf 8191246171619522560036) (lf 2023641) (lf 2023641))) (node (node (lf 1695889) (lf 9371909845535072895004) (lf 1695889) (lf 1695889)) (node (lf 3691405335) (lf 126456320278586) (lf 3691405335) (lf 3691405335)) (node (lf 122610245066955) (lf 7305631303900850290696) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375405) (lf 7969885257028256448574) (lf 3375405) (lf 3375405))) (node (node (lf 10805747849) (lf 116559507521608) (lf 10805747849) (lf 10805747849)) (node (lf 13624729795) (lf 131956025983066) (lf 13624729795) (lf 13624729795)) (node (lf 13134604257418382426180) (lf 7231844329804901122060) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3424613)) (node (node (lf 15235080355) (lf 954857684640268332) (lf 15235080355) (lf 15235080355)) (node (lf 8043708269824413548682) (lf 8486457149184428113996) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523751535) (lf 8191147084731138834454) (lf 8523751535) (lf 8523751535)) (lf 918834388870463542))) (node (node (node (lf 9463472261) (lf 1035920283741765660) (lf 9463472261) (lf 9463472261)) (node (lf 792728653582860428) (lf 8412724202890844700724) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1761367) (lf 666609718919331852) (lf 1761367) (lf 1761367)) (node (lf 140204310257855) (lf 7674728331454972461094) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14027202705) (lf 954857690277511212) (lf 14027202705) (lf 14027202705)) (node (lf 1107986125593821334) (lf 8043735281518988918842) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123710025195735) (lf 7010555456314998652936) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195205) (lf 8781623064364780814404) (lf 3195205) (lf 3195205))) (node (node (lf 120407194820755) (lf 1026937274548125780) (lf 120407194820755) (lf 120407194820755)) (node (lf 125907840311491) (lf 139654083887216) (lf 125907840311491) (lf 125907840311491)) (node (lf 13208400242012120989734) (lf 8781532961585907662860) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3457393)) (node (node (lf 95119098552453) (lf 8412670155297269645356) (lf 95119098552453) (lf 95119098552453)) (node (lf 114362968260804) (lf 8855491109851092566092) (lf 114362968260804) (lf 114362968260804)) (node (lf 62129856946257) (lf 7969930271034297679894) (lf 62129856946257) (lf 62129856946257)) (lf 1080966174210916410))) (node (node (node (lf 17716813828) (lf 8855256896282189807644) (lf 17716813828) (lf 17716813828)) (node (lf 1080961228892078224) (lf 123157516910646) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 119311441649815) (lf 891820486613844036) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260681) (lf 7305703380186586021930) (lf 3260681) (lf 3260681))) (node (node (lf 7748434236364146507923) (lf 12215189558) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550758555) (lf 13690830920) (lf 12550758555) (lf 12550758555)) (node (lf 53332690018385) (lf 7674737322161552801800) (lf 53332690018385) (lf 53332690018385)) (lf 3375445)) (node (node (lf 88521223348365) (lf 1080987067146436704) (lf 88521223348365) (lf 88521223348365)) (node (lf 1468229558448218178) (lf 1080980466318344264) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 1892521) (lf 7231862348601457147924) (lf 1892521) (lf 1892521)) (lf 3473789)) (node (node (lf 100616656707747) (lf 8855464070661142249516) (lf 100616656707747) (lf 100616656707747)) (node (lf 1712209) (lf 9371972926716181774420) (lf 1712209) (lf 1712209)) (node (lf 1007699) (lf 7305766421785276301338) (lf 1007699) (lf 1007699)) (lf 112159246352456))) (node (node (node (lf 1207006484530044932) (lf 918820090991411228) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 12282388627) (lf 8412679167994082541622) (lf 12282388627) (lf 12282388627)) (node (lf 1549291054346977364) (lf 6493884492663606050824) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 3293463) (lf 8191210149419573297200) (lf 3293463) (lf 3293463))) (node (node (lf 152835740327954) (lf 1035930180151722042) (lf 152835740327954) (lf 152835740327954)) (node (lf 140200551866551) (lf 123159530176596) (lf 140200551866551) (lf 140200551866551)) (node (lf 123709555343520) (lf 7305577262904345001996) (lf 123709555343520) (lf 123709555343520)) (lf 3391835)) (node (node (lf 19327623196) (lf 7822239236948668891180) (lf 19327623196) (lf 19327623196)) (node (lf 44535120437257) (lf 1035951066443415624) (lf 44535120437257) (lf 44535120437257)) (node (lf 129207784521898) (lf 8191327227616722354196) (lf 129207784521898) (lf 129207784521898)) (lf 116559507939412)) (node (node (lf 11342749833) (lf 128654940913716) (lf 11342749833) (lf 11342749833)) (node (lf 1080987069898653840) (lf 8486529212276024311894) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8523800679) (lf 7969885240535582031904) (lf 8523800679) (lf 8523800679)) (lf 1008922874092453972))))) (node (node (node (node (node (lf 548883) (lf 1080980467862077524) (lf 548883) (lf 548883)) (node (lf 58827831877675) (lf 963869282075738164) (lf 58827831877675) (lf 58827831877675)) (node (lf 5704933395) (lf 8855473100950141190230) (lf 5704933395) (lf 5704933395)) (node (lf 7986667575) (lf 7305703376888051138596) (lf 7986667575) (lf 7986667575))) (node (node (lf 112710479093893) (lf 1053928081825792028) (lf 112710479093893) (lf 112710479093893)) (node (lf 3557187621) (lf 8634103147273783115830) (lf 3557187621) (lf 3557187621)) (node (lf 15101272279) (lf 7305586267904576503816) (lf 15101272279) (lf 15101272279)) (node (lf 3326235) (lf 7674737344151785357360) (lf 3326235) (lf 3326235))) (node (node (lf 12282159251) (lf 13691584588) (lf 12282159251) (lf 12282159251)) (node (lf 139650796044446) (lf 139652204838996) (lf 139650796044446) (lf 139650796044446)) (node (lf 15504023779) (lf 8781316788803793485836) (lf 15504023779) (lf 15504023779)) (lf 3277151)) (node (node (lf 15100813457) (lf 9371783753541599313964) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 1053967664244621384) (lf 1663051) (lf 1663051)) (node (lf 7315742765) (lf 7010501420816051503126) (lf 7315742765) (lf 7315742765)) (lf 126455112589414))) (node (node (node (lf 1597603) (lf 774711505353801756) (lf 1597603) (lf 1597603)) (node (lf 59926672416805) (lf 8412670159695316156468) (lf 59926672416805) (lf 59926672416805)) (node (lf 12544308436063486623812) (lf 8855491120846208843872) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1007675) (lf 7010555472807673069606) (lf 1007675) (lf 1007675))) (node (node (lf 1695903) (lf 8486511165991677591580) (lf 1695903) (lf 1695903)) (node (lf 34638307581975) (lf 981886979388538938) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060489179290) (lf 7305649318299359805448) (lf 122060489179290) (lf 122060489179290)) (node (lf 3178809) (lf 8191291221909447508030) (lf 3178809) (lf 3178809))) (node (node (lf 118757994446996) (lf 131952670539848) (lf 118757994446996) (lf 118757994446996)) (node (lf 8338874188302428700867) (lf 131956428636256) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789637) (lf 7969741114352389636108) (lf 15369789637) (lf 15369789637)) (lf 3424615)) (node (node (lf 55528894275619) (lf 1053936877918814252) (lf 55528894275619) (lf 55528894275619)) (node (lf 1679437) (lf 9371909871923351961676) (lf 1679437) (lf 1679437)) (node (lf 132507192090831) (lf 8191210135125922136086) (lf 132507192090831) (lf 132507192090831)) (lf 1008906381149601846))) (node (node (node (lf 11074117765) (lf 8412490002516081475612) (lf 11074117765) (lf 11074117765)) (node (lf 352295) (lf 8634103146174271488052) (lf 352295) (lf 352295)) (node (lf 48934106488855) (lf 882795695173042212) (lf 48934106488855) (lf 48934106488855)) (node (lf 140203706269886) (lf 7969885243834116915238) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1812127763) (lf 1080958479844114476) (lf 1812127763) (lf 1812127763)) (node (lf 2555958) (lf 8855401027962940342330) (lf 2555958) (lf 2555958)) (node (lf 140202699612375) (lf 7305766411889671651336) (lf 140202699612375) (lf 140202699612375)) (node (lf 3342663) (lf 8191327255104513048646) (lf 3342663) (lf 3342663))) (node (node (lf 8043618172539944263818) (lf 1008923975550238806) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 125908377182341) (lf 1026932871938015304) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911015) (lf 6125012668180596998164) (lf 16040911015) (lf 16040911015)) (lf 3424627)) (node (node (lf 125906229502117) (lf 8634040091381441675308) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027448523) (lf 8486466160781729382484) (lf 14027448523) (lf 14027448523)) (node (lf 1657386792662171696) (lf 6051252716781923729434) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 14228217940))) (node (node (node (lf 11342520453) (lf 10469572636) (lf 11342520453) (lf 11342520453)) (node (lf 3959857203) (lf 139650191573046) (lf 3959857203) (lf 3959857203)) (node (lf 8191327264458147414166) (lf 1071965570817966150) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3244301) (lf 8781505956480817807402) (lf 3244301) (lf 3244301))) (node (node (lf 12147925139) (lf 1026920781873709110) (lf 12147925139) (lf 12147925139)) (node (lf 1532077) (lf 15301640264) (lf 1532077) (lf 1532077)) (node (lf 1585320401457315872) (lf 8191291192222633558024) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3539285)) (node (node (lf 10805829787) (lf 1053968767917047910) (lf 10805829787) (lf 10805829787)) (node (lf 1035941177349128326) (lf 1035945568885194824) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131956832239784) (lf 7453250299084138692628) (lf 131956832239784) (lf 131956832239784)) (lf 3408255)) (node (node (lf 8486322021408760414342) (lf 9371999926323713490988) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1513262256791060552) (lf 9371999948313946046548) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 2023651) (lf 7010510433512864399392) (lf 2023651) (lf 2023651)) (lf 123154631229512)))) (node (node (node (node (lf 1138821) (lf 1026938371845161046) (lf 1138821) (lf 1138821)) (node (lf 129205167022243) (lf 1053941275965325364) (lf 129205167022243) (lf 129205167022243)) (node (lf 14430150867) (lf 8486529214475047567450) (lf 14430150867) (lf 14430150867)) (node (lf 2023607) (lf 8191210142822503530532) (lf 2023607) (lf 2023607))) (node (node (lf 7526974222789667537028) (lf 8412634117704157593628) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12148170917) (lf 9372026953419035902006) (lf 12148170917) (lf 12148170917)) (node (lf 1777877) (lf 8191029983444245594120) (lf 1777877) (lf 1777877)) (node (lf 3195173) (lf 8781650074967428808752) (lf 3195173) (lf 3195173))) (node (node (lf 7896026205551422750854) (lf 15033761888) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4765294659) (lf 126458199326806) (lf 4765294659) (lf 4765294659)) (node (lf 15772475619) (lf 7010456379322219577356) (lf 15772475619) (lf 15772475619)) (lf 3408225)) (node (node (lf 2885984291) (lf 123156845821996) (lf 2885984291) (lf 2885984291)) (node (lf 120410416455883) (lf 1080990361923141704) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315693645) (lf 7674593214670058078230) (lf 7315693645) (lf 7315693645)) (lf 94567328710700))) (node (node (node (lf 1409359877) (lf 11275567132) (lf 1409359877) (lf 1409359877)) (node (lf 11611234469) (lf 9371900851529957670964) (lf 11611234469) (lf 11611234469)) (node (lf 119311307530437) (lf 9371981942711529554020) (lf 119311307530437) (lf 119311307530437)) (node (lf 69826438225983) (lf 7453340380972290916390) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11879456909) (lf 8855464061865049227292) (lf 11879456909) (lf 11879456909)) (node (lf 105015642742935) (lf 1080966172667084858) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690034775) (lf 7305658325498614562824) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391803) (lf 7674737355146901635140) (lf 3391803) (lf 3391803))) (node (node (lf 1269787) (lf 1008918477992099916) (lf 1269787) (lf 1269787)) (node (lf 55530505183301) (lf 131956697071716) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 7674611223571009454092) (lf 1892455) (lf 1892455)) (lf 3391851)) (node (node (lf 10773348923200854310916) (lf 7896125292435443646508) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12249124497688531386380) (lf 9371954907919625748556) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 140203773485263) (lf 7969876227838769135638) (lf 140203773485263) (lf 140203773485263)) (lf 1035927978913873974))) (node (node (node (lf 13221798021) (lf 810733699665920028) (lf 13221798021) (lf 13221798021)) (node (lf 909351) (lf 9371981916323250487348) (lf 909351) (lf 909351)) (node (lf 103367511432038939215151174) (lf 936839990213214246) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227907) (lf 7969903258232626429990) (lf 3227907) (lf 3227907))) (node (node (lf 12013707411) (lf 954862088324022324) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957909018) (lf 8412724206189379584058) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9371954918371161194702) (lf 8781505937789120135176) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3490121) (lf 8191327260602071187536) (lf 3490121) (lf 3490121))) (node (node (lf 18143888236565) (lf 1080981569588297814) (lf 18143888236565) (lf 18143888236565)) (node (lf 1026937276495052932) (lf 1144026463994478664) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407143526567) (lf 7674539170375017906196) (lf 131407143526567) (lf 131407143526567)) (lf 3449251)) (node (node (lf 8412526040113757855906) (lf 8634058105779951190060) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13893198023) (lf 8412697198885266473044) (lf 13893198023) (lf 13893198023)) (node (lf 16174948529) (lf 7305631313796454940698) (lf 16174948529) (lf 16174948529)) (lf 15301927012))) (node (node (node (lf 1269899) (lf 119857237147676) (lf 1269899) (lf 1269899)) (node (lf 3959840787) (lf 7822338321638029361206) (lf 3959840787) (lf 3959840787)) (node (lf 9076798001593970114710) (lf 999913474740699216) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195157) (lf 7674737340853250474026) (lf 3195157) (lf 3195157))) (node (node (lf 14295474325) (lf 1144014372185554998) (lf 14295474325) (lf 14295474325)) (node (lf 1417373) (lf 17046683720) (lf 1417373) (lf 1417373)) (node (lf 123710025179297) (lf 5903624713299868942348) (lf 123710025179297) (lf 123710025179297)) (lf 3473751)) (node (node (lf 10671579287) (lf 1144042959487877226) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453701) (lf 1008926169741606984) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411962059) (lf 8781442893991406600212) (lf 131407411962059) (lf 131407411962059)) (lf 10470121500)) (node (node (lf 92919941079177) (lf 8855274923874838855732) (lf 92919941079177) (lf 92919941079177)) (node (lf 132506252353743) (lf 8855419057754612645974) (lf 132506252353743) (lf 132506252353743)) (node (lf 1859763) (lf 7305766425083811184672) (lf 1859763) (lf 1859763)) (lf 128652189450312)))) (node (node (node (node (lf 1204359) (lf 1080983766665396314) (lf 1204359) (lf 1204359)) (node (lf 8633913990596238000266) (lf 8412634130898297126964) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14698602707) (lf 9371999951612480929882) (lf 14698602707) (lf 14698602707)) (node (lf 16577781975) (lf 7969876235535350530084) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187979) (lf 8265105201110486532124) (lf 1187979) (lf 1187979)) (node (lf 99517749035156) (lf 119859250413626) (lf 99517749035156) (lf 99517749035156)) (node (lf 12765696389844703002698) (lf 7231817306008113594376) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3309863) (lf 8191237178713918963774) (lf 3309863) (lf 3309863))) (node (node (lf 10805764233) (lf 16107503728) (lf 10805764233) (lf 10805764233)) (node (lf 13624713411) (lf 125358956118106) (lf 13624713411) (lf 13624713411)) (node (lf 15772442787) (lf 6051252709085342334988) (lf 15772442787) (lf 15772442787)) (lf 3514795)) (node (node (lf 15235063971) (lf 131952938975276) (lf 15235063971) (lf 15235063971)) (node (lf 129207314784459) (lf 1144046255204073544) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856929895) (lf 7453250300183650320406) (lf 62129856929895) (lf 62129856929895)) (lf 12214919222))) (node (node (node (lf 2483134469) (lf 963862689703706652) (lf 2483134469) (lf 2483134469)) (node (lf 97318390243469) (lf 8855401024664405458996) (lf 97318390243469) (lf 97318390243469)) (node (lf 118761551708308) (lf 855758703843328008) (lf 118761551708308) (lf 118761551708308)) (node (lf 14093884496544365527102) (lf 8781505954281794551846) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14026940553) (lf 9371999917527620468764) (lf 14026940553) (lf 14026940553)) (node (lf 855784546461073558) (lf 8855355991966666555450) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1576312652513886294) (lf 6494019600652427411464) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3350935) (lf 7969930296323065118788) (lf 3350935) (lf 3350935))) (node (node (lf 1270064576834273307) (lf 963886879764824148) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 97926090784102505085681668) (lf 139653412798566) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13208400242012121219142) (lf 8781505939988143390732) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3375473)) (node (node (lf 125905424130211) (lf 8855355984270085161004) (lf 125905424130211) (lf 125905424130211)) (node (lf 114912724082829) (lf 9371972922318135263308) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144046262788341966) (lf 8191246163922941165590) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 102263641669690))) (node (node (node (lf 1368199) (lf 9371756723147742019612) (lf 1368199) (lf 1368199)) (node (lf 132503030800529) (lf 116560447045686) (lf 132503030800529) (lf 132503030800529)) (node (lf 122610110881991) (lf 936853183950094398) (lf 122610110881991) (lf 122610110881991)) (node (lf 3178761) (lf 8191291208715307974694) (lf 3178761) (lf 3178761))) (node (node (lf 14161207443) (lf 1035926881616838708) (lf 14161207443) (lf 14161207443)) (node (lf 12819325083) (lf 8855464078357723643962) (lf 12819325083) (lf 12819325083)) (node (lf 9371954918370892693662) (lf 7969876220142187741192) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3490125)) (node (node (lf 88521223397525) (lf 1144034163394855002) (lf 88521223397525) (lf 88521223397525)) (node (lf 56629748359235) (lf 1026937269984591944) (lf 56629748359235) (lf 56629748359235)) (node (lf 1892581) (lf 7231844334202947633172) (lf 1892581) (lf 1892581)) (lf 3391869)) (node (node (lf 8412526040113757855876) (lf 8855446056262632734764) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 16040714439) (lf 8634085149367948017748) (lf 16040714439) (lf 16040714439)) (node (lf 974947) (lf 7305703371390492999706) (lf 974947) (lf 974947)) (lf 16107233392))) (node (node (node (lf 42334217805837) (lf 128653330300956) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170899) (lf 8412670160794827784246) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348809) (lf 5903588682303826657288) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211543) (lf 8781559999676346351658) (lf 3211543) (lf 3211543))) (node (node (lf 117110136283269) (lf 954865386858905658) (lf 117110136283269) (lf 117110136283269)) (node (lf 8523341879) (lf 139651667968076) (lf 8523341879) (lf 8523341879)) (node (lf 123709958062240) (lf 6493920523659648335884) (lf 123709958062240) (lf 123709958062240)) (lf 3277145)) (node (node (lf 14966579351) (lf 8633886968994110799916) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453641) (lf 1080983764853276744) (lf 44535120453641) (lf 44535120453641)) (node (lf 130857656139978) (lf 7969876226739257507860) (lf 130857656139978) (lf 130857656139978)) (lf 1376391)) (node (node (lf 11342766217) (lf 123157382692916) (lf 11342766217) (lf 11342766217)) (node (lf 1080987069898670284) (lf 8634085150467459645526) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 958549) (lf 7305793446681575456800) (lf 958549) (lf 958549)) (lf 954875280248963148)))) (node (node (node (node (lf 1335435) (lf 1035953267681312868) (lf 1335435) (lf 1335435)) (node (lf 26941055131661) (lf 9371864822732938641460) (lf 26941055131661) (lf 26941055131661)) (node (lf 8043744303020015894674) (lf 9371972933313251541088) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2015448) (lf 8191327236412815376420) (lf 2015448) (lf 2015448))) (node (node (lf 1302667) (lf 8412697168098940895260) (lf 1302667) (lf 1302667)) (node (lf 4228309031) (lf 128655343566906) (lf 4228309031) (lf 4228309031)) (node (lf 122610245066907) (lf 7674566185375712411656) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391797) (lf 8191246185913173721150) (lf 3391797) (lf 3391797))) (node (node (lf 14563942549) (lf 117659019165768) (lf 14563942549) (lf 14563942549)) (node (lf 14161600707) (lf 139652607492186) (lf 14161600707) (lf 14161600707)) (node (lf 13134604257418382426148) (lf 7305631306099873546252) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3457381)) (node (node (lf 12013887651) (lf 963864884029227052) (lf 12013887651) (lf 12013887651)) (node (lf 8634004080183119200394) (lf 8634031101774372962380) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438324327) (lf 7305766419586253045782) (lf 69826438324327) (lf 69826438324327)) (lf 954863185621057590))) (node (node (node (lf 10000343173) (lf 1053934682251280412) (lf 10000343173) (lf 10000343173)) (node (lf 401451) (lf 8486511179185817124916) (lf 401451) (lf 401451)) (node (lf 52232775721043) (lf 855760903269236748) (lf 52232775721043) (lf 52232775721043)) (node (lf 140203773386943) (lf 7969876236634862157862) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 7674638256168252833928) (lf 963864889532268588) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1107989974220062870) (lf 8412670162993851039802) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123710025195727) (lf 7231916385199915925512) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162439) (lf 7969903275824812474438) (lf 3162439) (lf 3162439))) (node (node (lf 120409073901723) (lf 1035944473802883156) (lf 120409073901723) (lf 120409073901723)) (node (lf 125908377182403) (lf 954875276826345544) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040911075) (lf 8191246158425383026700) (lf 16040911075) (lf 16040911075)) (lf 3482023)) (node (node (lf 125905692598437) (lf 8486457131592242069548) (lf 125905692598437) (lf 125905692598437)) (node (lf 936861435992506508) (lf 9372026965513663807564) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129856946225) (lf 8191291199919214952470) (lf 62129856946225) (lf 62129856946225)) (lf 1080966174479351866))) (node (node (node (lf 145140366778372) (lf 102265050841116) (lf 145140366778372) (lf 145140366778372)) (node (lf 131953275011216) (lf 125356540198966) (lf 131953275011216) (lf 131953275011216)) (node (lf 122609976631495) (lf 936856482887630916) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293449) (lf 7453277332776530870314) (lf 3293449) (lf 3293449))) (node (node (lf 1220629) (lf 100066833006646) (lf 1220629) (lf 1220629)) (node (lf 105015911276699) (lf 14227767368) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690018337) (lf 7969885227341442498568) (lf 53332690018337) (lf 53332690018337)) (lf 3391829)) (node (node (lf 10805813397) (lf 1144037461929738336) (lf 10805813397) (lf 10805813397)) (node (lf 1468229559387750471) (lf 1144030862041055304) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1974501) (lf 7305649324896429572116) (lf 1974501) (lf 1974501)) (lf 3506557)) (node (node (lf 127005875314855) (lf 9371972904725949218860) (lf 127005875314855) (lf 127005875314855)) (node (lf 53331750395977) (lf 8634112170965712289876) (lf 53331750395977) (lf 53331750395977)) (node (lf 811091) (lf 7969849208440028119066) (lf 811091) (lf 811091)) (lf 112159514787912))) (node (node (node (lf 95117487743109) (lf 954848888547246108) (lf 95117487743109) (lf 95117487743109)) (node (lf 12550824099) (lf 8855401025763917086774) (lf 12550824099) (lf 12550824099)) (node (lf 1549291054346977352) (lf 5682263782215928414216) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3326231) (lf 8781505959779352690736) (lf 3326231) (lf 3326231))) (node (node (lf 152837887811602) (lf 1053944578661236794) (lf 152837887811602) (lf 152837887811602)) (node (lf 140200551866527) (lf 125358553464916) (lf 140200551866527) (lf 140200551866527)) (node (lf 1859683) (lf 7453151215494289850380) (lf 1859683) (lf 1859683)) (lf 3440987)) (node (node (lf 158336117121052) (lf 7896026213243641315372) (lf 158336117121052) (lf 158336117121052)) (node (lf 48933166948361) (lf 1053965465221333064) (lf 48933166948361) (lf 48933166948361)) (node (lf 1071985919098699946) (lf 6493947550754970746902) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 117659019567190)) (node (node (lf 11879653513) (lf 131953475846196) (lf 11879653513) (lf 11879653513)) (node (lf 1728595) (lf 8634103164865969160278) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 7010510435711887654948) (lf 8523800663) (lf 8523800663)) (lf 1026937272333533268))))))
set_option maxRecDepth 524288 in
private def p26473 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3dfa396c6211e8515b6311856c8ad7188c2b544978c4a125a290c5f50a41148e2fa8522851b17e4146442d8bee10b2215c5f7085510a62fb84288c63188431842cd8c4e0b3224dc62509351266312849885a3189c16842cf8c4e0b3a213c5f7084d18ce31086328c6f188431b45258bea149228ec5f50a39147e2fa851e8e4f1d3c3a3471d8e9e1c9a376c74f0dd91b2e3a786ca8e2f1d3c38e46d18eb21d5a327c74d0c9d1a463a686908ce31d34338464b8ea2192a35cc7510da11ace35c86b28d4b1ae435247158e2e1c52381c7170e051bc638b86f08dcb1c5c37246d78e2e1b5a367c7170d9d1ca639f87328e471cfc39446d58e7e1b52366c73f0d991c7e39f871e8ca31d94328470b8eca1cb2384c7650e451ade35b870a8df31adc37c46db8d6e1b6a355c7090d551a4e38486928e0f1cd438346f78e6a1bda354c7350d511a3639a868c8c9b1d4c32646bd8ea61af2347c7530d1d18ae3b0862a8eb71d7c31547578eae18aa3aac7550c551d2e3ae862a8e931d6c31545e58e9617923a1c7490bc919463a185e480171944005464f8c9e002a326c64d0015192e325800a9f0f18947c346358c4218d2241c60d09051aee03886ba9e4b01c47924ef780b23bda785c0bb1e150e76039839c812b01b404a409180da0242773c0571dcd078e02b81e2873f01cc1cf43a380e60e8a0f5c05703d5079e02b81e683cb015c0f241e980ae07a210cc071043108460388210842701c41094eeb80e23baa10bc071042d0d9e02c8366821f0154087408f80da023a046c06d0119024e03680929dc301bc770414580de05120a1c06f02850526037814886d301641b4436b80b20daa1b2c05906c93c6e18e8f1a9fab02dc7804edd80ae3b727c7cf8f00b93f4e062814f02653f4628a80289f9f02b4036823b01193f362708e5086db01641b64fcb89aa135c7e4c41709513f1e05d83f88d6b1c2435a4fc5853e0a846c646818ea21a027e1c2a311b93f0606180fc9f7f00941a84fbd804a00441a7406b80a601aa7ddc0cd00513c0e0208f029f730f647d34fb7816a00640098fb29f6b0f2c0544fb383fe01aa7d8c6bf0cad1a0e34186c09f5f19e40c04fad817a3eaa369c7530da53eae03880a8874301cc1d0425584aa02a21d2c07307493ea64b4896d0b3e25c27d3c05701513e960318f7903013e8e26d83e89f43165c5ca4f9f813a09827cec3131f370ddc1ae47458eb21d142f24f998b9e09827cbc03100b93e5627083e89ed7197c33e8f6a84bb173c12e4f9382ea0ae2363c6b70d8d3e462e582609f1f3de40be4f8d813609627c5c07900be196e32d86669f13031c07e4f87881212bc24c46af8eb21aba34dc17d01fa19e633c868a8cd71a6c384866a9f0b02bc11b82589edf01b405782371edd3e0e3b386fd8eb21bf27c0c6f10e2e1db236fc7590dbd18d62ff84b30c693dfe13682f5059d3d8e0568f629efb0f340544f7b851606b2455c0ab11553de6345865b8e9a196a356c7650d590c2e053830a9eef00bc02e46658ea61992776c5e50c563bb43a14f758c6a1d8e3158eed0ec53dce77287189ee3147c78cc5e51e321c627b7c04701191a663a98698915701b401e808c9093212442a81a911551b0e3a686c29edb0c4c22583609ed7017400080fc9e0301047804f6580e60f1c05446798e9a19e27b1c06d02ba3d8a33ac7510ce91a567b286949ed31d4434a46838ea61a0a35fc7510d7d051e03781469ecf19d47b2c7510cad1a260be80e30d1219be3a9866e9e331d943a1421580e2085234bc0731e31194e32986968e5f1d9c0ebc7590e5d073e0e7801303ad3d8e022808c9ec3015c0c881e29ebf015c0c881e48e7b171c32ac6550e793d760218efc9eb70f741de414b80de052a7acc3d509b13d5e1ea84f49eab16a432144838906187a7a9c19b033a17ca7a8c10b05793d3e04183c48d3f1d6434f4f4d8aca09627a5c60306b2113a7a4c179060d3d1e307861e9e8b06540144f438c0218d27a0c4e51e7f1b7c3ac870e9e7b03bc21b4f3b8c4218d23a3c7470bc93ce61fa85d08dc31d3c3704f378c12190a79ac6dd0df71d9437d4f3381720962798c44f1e5f1b74374c7650dd11a863a786a09e5b008c01285188d7706841094337866e002c35d87510c953cae1cb83bc87fb188431885c50ec61d9439b43f787ee02741fe4f298bee11d420084269e4f0044012834a9a7734ec1128e849e4b064c117821088db0c742364f2380e60f3c18e83a49e431b1433dc7350cf53c7e05080a500513c762fa8525032f18ac38e874f0eb506560ca81970be53c6e02c83cf06c93c661e883a49e2f0f640544f1581a2107a789c5e70bda11a2788c16d09a11c163a887049e1f026405181889e1b182430f4f0b89e23c261e583fa9e0f159c782c60b0c3d3c0e02980b503f201aa780c05303fa01aa77fc0b904bd11b603983cf0739119e23685e908cd3be603983171df1134e1e48059062a0d9a267c4d3014e133a77ec053016e01aa77dc05307920d9a77cc3b5078e0e7277bc3c906c93bd60e581bb00513bce31283890b0a3bc624b8eef8c561bec776c7650ea93bae0cc82108e371d6438d4ee98c4a0e2424d4ee78aa63b72772c7650ec53b8e248861e9dc3036c0a24edf882610540144edd833207aa76dc625095e102424b4ed988ee0f7c76bc3590705) (q (ReplayFast.packedGroup 6 0x186c2374e2f8c360aea714c40f086d389613882969c0b0e5c2544e01868214b26f5c3f109f937a630d810b057537562148dd38dca1d6a6d0c5090aed365e1cb84a29b1b1b7c2598d678e1e13926b1c3290869349611b83c48dff100c37f86e108510ebe1f1858b075d32e6286850b005131362f3852c98970ca41de4751841a15e23a6c75504ce1ab416846738ce63f141518e2e8937100c24d47438e461d0a37cc049011d1a761d083a5062e0f1209ac0bb0269198e33a86628d33055403c468d8a1e15da340c03306e619e61ae86779f62017a339cfc51b4119be20b84a28cdb05bc0698142893f127c770425d83f60972332c5cb04bd192e06c82730285032605a804301910a9e15380fc8453043c22c812c82af03340b381570285088e0a1814701b6128a0bec6f90cfd058e28b8fd082bb1854320413786420c7c2f9413386360d2a071c5ab0c8100e609b8e29007205f433680e31ace37540998d2d005a017432b86751fde365c0ae86590cca01e410d81111bd6058c05e8e731fea39d20b1c25f0b96093c73b413381c6359c0b1813282bb038c6b38dd5029a04cc696802d02a201746f586570cea044433b41339baa02bc735815c81c70bcc6ea8253018a00bc02e86570cb21a04332866f0ce6192c0718289044634b403c807b0b2608a434e86ad059a04ca111cdd5005e017432c866f0ce6192c70286570cea3fbc6cb817500da02bc7b782370446093c12f817f0b5639da339c02f00ba1964347814d02a634b40578e6b1ede0234702821b031a3dea336c13700720934731417d826e38a465c80b51baa05f469681ff04b219b433946779fde365a339c2ef105d19b60a981511ace04746f5466987ae0d9a0bec66902fa32e2334c1ff1971192e06290028b9b02f47cc422380aa3fda102c5af0c8107e6007806a836316942bd417f85d20c1a09bc247007103962e585b6819307fc03540399c52312c6e98c4d1c4a00e465880e51a4a00b43a681b103f237a41258e530b9a027405e8e4d0c96017c7c586570cba088c10286810d1a04cc09b817f01921384778464b86fa0ddc71d8e43062a15141b345cd8496394c0168c4d1896017432b86590cba1a04332868d00f205fc10d8223040a097c09981370eaa173406486fb1c9a138424b432b805a01720fccdd31c4a00e465880e51a4a1d340d8802d03f2017432b86590d02199403c82050266031c0888d8c83f3374c65881b1005a358c062805d0cae196434086650266081403c41b1805a05440a98de91ac605ac0d8413589e20622072ce29015e01b401c8cb11ba638940728de903f209247178135006200bc7008d6302c63dba09ac05d0cae197433a86810d1a05fc1958d8d018e03fc7c48133026a12bc14c82cb1ca212de0bc8302865701540ba824b1ca6401c78b8fcd1c9907e6057814d029e358c022815d84720232072ce29015e00e46588e251ba607e41248e2f0ea23804018805d0cb219bc072815d1ac6031480041f99c5202bc01c8cb11c4a374c0a68f6f1c02092471780e582d600c40c7805d01ca358c0d8c11f0222393c25b8d8c81cb1964347866f0cae0314145864b035a06c4072821b065607e225bc0c700ba1d7432b82990cea0c2407f84451ca2092c31f8e5283f302340248e3a82fb02d401e806a8073374c71281f91bd200e46928e291e06054401b822100f219a4346817c807338a46e98e2503f237a41248e2f1cbe380403680b500a612dc1258e530072358c08981211b1a393c06386790ced00e60c780c500720a2c801866d0ce61a043498fd3040a06b225bc06d016a014c0a6814f11563dbc6b1821b1c02044c090818f1b1a393c1258e53096e19de728867182f23c5a25bc0c7088a137c07f86770cfe1a6435b8209026212da23dc5b70b6a143c2be41f99c5238946e9874d08f6349408b811d1b1a358c0a980c7016a092c72986711c0207e47c845a78b4e02a2338c035044219c2781cf031c0111ee05a847a9cbf07e47c2447b9ba6045c6c680c70246393c029816b00da02a401e824b1ca63c5c1e683d71ca23934721844509ba0dd407f867f0d8e1b6c37c835b07ce11ec186830f074e10841a58e3a9c533fa472f82471c51032e065810ea00f05d402a8f7ca00b010403550038072400614580e29fff0c6c1a74e75822a39d27fecfe705993fa61208fe89fe30f647f8446387aa118a7fdc31506c90ace15982ab0be53fe6284857c9cd700ac0228047009201746b38e051cd61964062818d051619bc347864d01ca0cac0d84671851601e407186710ccd3fde0ba80a888c70c542314ff58702138c0318f799ef205fa7f9c3d506c93fc631f85b69fdf0a8c7c44fed8a5217ca7f5c26705993fa611f8e2488c7118c1b2400b8cf6002a7f3c6ad0ea93f96013834c9fc70e040314fe1832a07427efc05f000a0d6a33cc4df088a05fc33c80fe820b112c0824fdd8afa142428b81d49fb718fc26c4fd9832a07527ebc6130c813f3e35482c282c305840464fb38c7e0c227bfc52b069d3dd637885e49ecf1bec24b4f438cea3e223b2c0ab00d51d8629581ce8ebf0c541a7431b86360c642f9475d80ba3d9c7c447598ec618c23abc75b0ea71c542724751808e05847e7474f8d520b1a15bc2b70bd60afa3a6ce2f049238923a3c6211ee91cfe05c82608e6b01647d947338c4e) (ReplayFast.packedGroup 6 0x1dec3ba878706b21fa2298c0a50146187c728860909ad0afe24482bf0f3e028c05284d71002157c2b2852f08e2123c29848018a5e029404c805900ae0fec2db8e571d8614d4769479f8c3a0afc05280a30132015c02a848f0912135c400880507f61e7c15b82bd04f20c1a405d04700c120162b285590f0d2006052809900ae015400d800d0ff60fec2ac855f0fd6200440f834f066239041518db08ff7015c02a90ae8fdb3fd438647e980b2015c02a8db7054639223f0cf3b0ea71d4c3b642c180ae015417e8279058114ce228844d9e5e109a224c2e506050afe304847100b2015c02a8053003600342478489057e1904858906318da36fc6738ec31cae31bc3cf82bd04c61f842ae85650ac60d3c75c83730fc61fac3f487f10892113429987fa8fc3014c67380591d86006c006877b1c620dcc2ab834f1d710afe0528099057e0fec2b285590abe14c23dbc1d305d60742298c77b0f0e14c41ac877e8a631dfc3be878308020cc47a583830d9a1bba15fc609014a028c268805900ae015400d800d057e3cdc6c7879f05fa0af413185ef0aaa1fb471885650ac60d3c29887e30fc21edc3f587f10fd217dc20086270c0614043fdc5891dd914c63fd8531103220044118805103d1fee408880b0ff6203c402d0851acd14c602c835918c631847628eaf0a62396420088070ffe165c19788051e561fda72cc6031eea3d2a718c7c10f021dfc3be87871b8310046d1cf4b09ca1ba438647ed80ae39643f687c100ae014c65980591c8a006c0068da29b1f016402b8053003600346c78e591c8a32cc3f687c11b470dcc71e834f0efe0d643d547ed80ae014c65980591c8a006c006855d0aca158c1a78e3d06e61fac3f087f10fba165c79587ec9b1f016402a8053003600341518c8b1b66370429a87ab069e36b41b9877b0aba1faa3d5c5570ac61e1a3cfc79b0f461e7c1ac87af0aba1dd23cfc79f0f36016400d800d0eea158c3d5834f1c610afe304805900ae015400d800d0c7e0afc6c7879b0f461e7c6d1855d0ac61ebc3d5834f06b238c61988eae9b471dd46c7c0571b1e0a841518e309b1f015c02a8d8f053e368a858c05700aa190483190af9cae0a8c6df5063814a026483150ad8026078a7efc65d0d8a0ddc7ef50ab8bda17c40d150a984320b9c10950a7861e0dc41ad50a58a9640ca851c09d0c7e16e2850c3170739427e7a981e2a13b0ba40464139892a04e20acc0ad02b2023284dc3250be5426604c8097062e01340145097809a0d3284ac08b0781424e3a587290ad51ac6358870309311c063948700a123015c0f2801f0151423e2d4908d8c221902845c61b0be540062c79000a1130cc4843c5030a394006197851c8bb3160425890010bbe17642b5872f0c6140062588581200241ea842c58908f20cc472644238bbe108c29150839e4a3fe2840c397078541fe36b8720a0fb1d2c36a83b2a0f712c424b50798b2e14142b54fbf80223efa83bc51b0acd41d638b873aa0e7123c30f4dff8da217742144da9854237fa6cacda9053e3652838c6050a0a3bb27aac6111ea941be2fb826d05ea3552836c3e10b8941ae28085f51dd941a6039806f094d419e6d382a31c694196050809720c717241fd506187c61d5a809d01309cd12162428e508c673b94319505f85ea3fda82ec5e520b71b942134e29869a10e2240c4811c5141666a8815119e1415e039806d07e20f0282ac07300de1304253505380e601bc82946e78d4a1b9a829c4110951414629f85f2a09f007404f904da07a043a825c74b0caa171239ec73d0e9541263a587db8e3e14723ccc79905ea1f6a81fc7630c653ff620b84c70955372e0398071036135563138ffc9a1f343c68dd03f1aaa054c68d4d0f9a1e372a823c6ab0cbd41161fd83c09bbf377c6f981511a6934560aa814f1a291c9e3938768a08701cc03683c0a083374c2134d498e361b442ed851e9a1f35240aa8d0ea07f053c0a88cf8a07b183481dc4890c3d40e60cc81e4a06f06440f681e4925724f4495832f1239175e2eb85df089d3ff62c382071ff940d60cf81a10be540ce0c881f103c940c627784d6a05f14d41af502d831a06b2815c17105c2050a814c5fd0c65409e0b580a8a04b02e4811c16d015140861eb836aa03f08ac80ec193042140662c48fd28ff3015480c47dda03a1f7419887f8a03b0ccc19687e8a0370eac1d48cfa8cef19dc1ad4f839f06126280cc05908cd405e05d80ad1a0140561bb867706bd153622b83210c8215341b3465b8aa607aa03cc65b00f1404e38a875a9923030c0638cec991332442b48c88a023013c014500f8a2218642f9500d813a402e0f2816f802601aa069c16f01a6043a804c457200f0f541b54e63879e398a801c17105c20c0a800c7030eda1c0439485990ad6175c3184ff7840e16647334ff59dca18c27f4c2a11b213f4e280851e9fa3100423984289f9b14e47e2c7090e313ec628086509e2f100478b4f718a023dc27ccc4b30c6a3e2e2738f7b8e2a1db278bc4730c6a10a437087689e07105c2524ef1819a050a73bc411086939d62fa874a9ce7122c7274e6b87b216da731c31d06cd397e21a8e538bd2187a1a9c7170e610d261a4801506a50ee602483b9062e0d2a728c60d0c3d393e20884369c9b1b7c38d851d0bbe109a721c411087138ee0e1829688df))) (q (q (ReplayFast.packedGroup 6 0x1d2438b86e1141e0cc47948a35082e183478182db0be613fc28e514b8a9a452c4fc514f87e213d28a6c5f105c544a68948a00a297160c2fb91498e921c5c7bf89f0a28f159448443b1876241fc29151458c121902522c623148a14143a586090e5219042ca856aa287011c04a49c3938644fc5ee509b8646426a7a6c09d1e9945062fb913f8352446a898c583226144b601380152259158604e86a50ac2096289ec5050b3e15aa89dc5870b0a25ca89cc3330d2144de50b897500ee1d6c36b83b1065a282a89ac7490e2e1a42899c3d3015126d689985910b1e26d2899c9db0b262eca898c5870b0a26c27a6cf4d0d49286e2fb8977148e286c2c98333225f01dc3ad86d7076144b619283170a5a15840e6512b808e023a893d127051944a62cf89faa24f178c21551258dca10b2860c59f21251a961e390c08d471a8c35286e50c561774215512385fa18543224dd39ba610b2890c3330f45447e7528e9d06de3a5288ec33115d5446e31185030b0644660cb851ea127188c28185832125445e009834ea22b0ed41e38435082610441d251138c2617ca888c3c707f5443e3058554a21b0f1c27a510b896a125a884c5ff096a1d1a883c3a5078e0f12882c0a706113eee0398435086e0c5c7dd510389662faa880c31721f943fe3988717210d43f62478434a1f7038479a50f982e20c1a6b3c6fd1acd074e00a81d2a1ef006c05283a4a1eb0c941d250f185fa43c2381c7030eda18c2879c4f507ba1712878c6150c9143be3728720a1db18442aa45d99446176451550eb890e1192874c5ed0bce119279acedb1e6a3f42873c0bb07f543961988b94a1c711c423245d98bb228ba870c6e50855437e280858920911bfe23c86ff20f54376777907a8e031c0483d50db8e721712869c4b521a543662fe859b0c61176651685d91449435e83d8b749af735ec5f250d5817a0982869c3591d9535ee2cd8bde8b7f170c2df8d7aa1a316642cf8b8ea19f16642cf8c22a19b16642cf8be0978312c42598bc0a0f7100c83d50cb884e113c1b784e4a19310642f950c78c12038a862c419021a11ba34ec3f10d39430e2a185b8a1830f4c2e850bf9b9e04aa85ec59717c542ee1ac8536a17303847e850b786623ca26c7cd8f172542d6238861e9f63180c7d850b388f211cc5b450b1868a072429650af8b3640a2844c167015141e61a783c4a0e32f1423b8b56979311dc5e4503188f211cc570502d88f211cc5034ff5833208627e6c6090c893ece0b381889f4316042c18c1c8e9b189c3a6454d8c42188c528445b88b61532114c17704511e2e2b1878a8fd317f43f4407d806e01f22ecc5990bb13dfe2c190889ef300c4816469982da40c212ec0bd04b900d601a8698993f013c64f407b806a01ea737c58120f139b60bc8fb2826b05b409a4735816a1cd2637c54118dd1d9601e8764893f05cc24f46bb8ae21aea65dce6f1cda0dcc65d4f7587420e7c208831708713d661f184e49e5f09e415c4ed38916187a762c7390b8d395e011801103a5058605681609c93162428e40038006076a720c5f1057938c60f68f609b9f032c0964dc587a615cc2d944d587b205e431f84d49b7f131c7814db7809603e25decdb7177a162c2c48bb2977b36dc618858f177936de2c085850b062ed26d8cd8f1f422e426c7c59b0b322e3268fc3330662246a689cbb9065e2e3203cc02d00f1117e22f8f58993f07ec115852b193b064c0e84c9b88221292649c1731de10e2e2f9831b0a2600a2188c31107520e2a640c5450cd120ee0cc821280f301e402e415d860e057418148298a2a0e542bb4827904e20ec0d4882898ff05d41844c77832207aa63ac5012032166c7e64c6f8bce17b40fa8c6d9ea60792411c04901191a462c7851c8ccf199c34881ae9043100c213481f8806201240cc49309a1201e16a8f2486c33c841b048058dbe109a400c41f0be51ffe22580fe8fef0cc423a8eb080f7055403d47f59936327c1b78c9c8fe30264116825e8fd70dbc645407d844a01f23f4c59b0a6d1f763ee87f7065e1ffa160c6150581175e2eb85368fc737dc1bb8df88f673de47cb47af8a06160c28f47a78bda179c235479b8a0214723c3c01b001a3dfa3c1c7831b9e054c68f478382aa053c68947818cea03f23bec3970aed11362268c8118e6054463f444d889a31dc0a98c92889b05540a78c74857f06a42c8852480131f0415f80090aca11323bdc01b001a0d3c02c805700aa201c410882310220cc41ac8dab054638e233cc79b0f4d14c61458520889b1f341f287d6801314c424787c10a6211c415f87810efa1e2c244877b0f061dfc3c38331080211347a540038012000c33c46bd84ca161c83843398066017c19c86bd0cb11e7e2008f4a8ef715742ac877a8f370f943d945318f3e0afc02c805700aa014c2988ce91b86396c76382a306ee3d1c3cd478b8abe1dee3bd83e50f151e8e20084268f3f016402a879f0f0214c4233877f08ee1dea3cfc2bf0a62187c02a805908ce0294305860f0c1215942db87a30f3e1ebc1c087f10fd6166c3fa47a38f461f8c1ba87e88d030c3c340479f80b201540298ce9191e111c67042bf857e1e7c30f47fb9cb6111c6c947af80b2015476a8ecb088e37123cfc2bf0a62015402c8467014a0264305860f0c121e7c2b283fb10021fec3d7479f8efe) (ReplayFast.packedGroup 6 0x1c2439b4d638b2e30926b0c4e50e1e1b7c6ff4d5f87a20e7a6aec32d1e51305e1ee84ad09c9304e2ca8640981f17ac3214bf38026009c1a54b1b87a2135a53ac06d00e6025c050904494a30fd41e04a4780aa014c0944a4587c60f945014a419f0e12bc6b34a3b874228e61e883d3228928d628285970ad928ce04e84d089bb137475384e31be9137626f84dd1be1286e6f98ea509c23aaa507c27f050200a24edc50d0345273e88383c2939b0f0c05883fa93971d5437d8ee893870bf415d49ab862e0e7a4d3c4af1ace3b6a4bbc4b3161125d610e85c6915b102488544f98c4a13e2453c02904fe0e2a42ac1a91e390e8e18b83a28d7b1af42c6858913b51af6618859113c91a86022808c82c3215435e89fd02c21af42af8411094a0b5c7e682e70d421b0459646a18bf22cec31087490d421c5c2088b2d115a26540d488a6915b037c2478e4e914f0a342f08523091e358a450c409092d1af635e885590aa058244fc4b12205215650d83a50646440235ec1610822129442a86090d792156173855f1096156442a4197832e421a42ac8550abe0e1c4fc85f52252424a42ac55902c217e4311874b0e521d2438b84110abe215242bc4b3161d21561c390fd0652421c598913d1655214e30c85130be5214602280af0119213625a8bf29097160c51a472f862e425a351c48d09e9191e19480df087105860b08b030abe1cbc1738a3302c21a8c2ac83870c8e16542fc909315fd191e7a686470bf2188c1c3884b2282161c8a88754909717e44e1472f8ab2058451986a305ce3d3451385830bea0e1c514872f0c8e1654522472f8bea0e1c8608a2e8e03167c89e872f205109ae13c860f0be509a613c82e282c309ac13486a31e460e1c30490c702c20e9438082e913fa2c9458d8b1121f621da135c26b02c31a8c0b048478ac2421a422c3311efe158682d872084d709ac351856084d709a43518f23070e0b9c30490c705d219041d285950e0209ac8a94827835222ea135c5f7212621cc070826a8e030c8c3804647874a0c5c87b80730c8e0bfc05483f50ba202bc1e2433585d203e2135cb21161a3cd458b42698d4609a40b0c26b05ce0582134c55f0d460cd4134838705ce209c17486210bee22a4450884b115a41ec2c88eee904f0ba445b47018912119237fc33306622d2a360c59113291a762c783332081193623c8331084d0cd613486a305ce157c19a826b02c10cd617483870d82160c37f864d0a06160c2fb8565104e229c28f8719066a1a72326c5f70c991bfe429885710a21c0442a46c18c4617dc45288b1113e28e4423426b878e09aa34ec845227e227a326c8b1227e21322b0c2e70ac115362c3875a89f3100c820428985123bb2134c6a305ce15841344487851a178428f43358df641ea135c3f1074109a60a68487070e1a8c17385f709f203842a686211e9a0e941d08027004a005418b81d501f209a41f88b2d0d3a16440d487551aba1bec19890d716fd09a67a683a5062e0c3431080e11e460e1c0b08b2d0d3a17dc2c881a90e92357c6ae8d610d421b8419a828d0bc609ac13484290c9a110c36090a68d3b03844e789d50dfe269a0b0cf4d02c20e822a6c5f7182e30cc4f38625035216443a486a10dc2439489344f98bee0e1c51d854d14a2291c4bb8a0f0b221d5437d907b12ea2902243c2e70d46158451982e7090e1a8c4d589751395058627c8f4d074a058434e49cb81c217dc1c389cb2126167c89f83870ab226944e986ff1399272e31185f7070e272c2c387550e1644f42ac8c0f18321bfc5c249cb9396274437f89a29473161c86e49ab94660b9c24380e10d4626ac51c89759e9a25d24d5c5f70c46160c3a4871722363dfc0d489aa9473188c2fb8f23070e304c4ef8c1f1e9a100c2c38f35074a1d2460183230dc218348718428946b161c4c84a338d460e8450dc2e71e9925d61d2869d07e213e40b0c01502c1121e31185f7090e160c8a444878c4617dc351838714360b9c4ba87550df6158451c8a4b080641ec24b8a3d096a0fc4519848709e925d64ba8561a25a15841d24a1b8c4617dc1c383a314360b9c896913694370b9c89d4a0f8a9a286a4bed1250e411cc625986308d470b9c50791570b2a1a8c51a8b032246423c1c3897d13162c0456f8af90b0e1414302873092fb0e1c4be8a7914ea29a42c385050c061cc61ac856b0e621c7429b5155827e0bfc252911d8bd21912351c55f0d4528d63098dbf0d7b0b5c32246a3941e0ba4351887722ae165417483870bee424c43946a3941e0b9c8aa83870d7a03842fb908f165a18244ca8b330b2206a42808a35223a1a8a35ec5f722ae1654891908f1f9a0b5c25283ff0c46424c4c88b2b0d7a297a328c2650c0a19428abc6470c8217a416b84a4a2ab27f48a9c5f7211e0e1c30486410b2a25d4522d093148925d62c1858712e9283e2af8a0ea2a31c2c89e8b00941f283c17389f316062bfc4c5914b8bf244fa8a0c9bd218226fa865c7150de21b942ff84010966432a507c55f141d215689e855910a941062fb9040914f140c2c185590a3e229c38c870b2279283e5078565122928d614685e30c3e11c421490ef0a3d283e1738a0f0c4617dc51a86230bee0e1c4c885870e961ca42c38b31227a15645954a358b061d2438b8f7f22822622507c5f70a9a452c4bb8a470b22)) (q (ReplayFast.packedGroup 6 0x3cc28e4c2f504da0b328b7c25703ca143c8b751c78b9637121fec59b0bfa0ff22d1c5a30d19342e0aa814f1a1545062f49140953b2cdc54e82f514c147161038aa307122a9a8e1c5b10b660f6432251c187920daa6e6c4f5017613da68ec5f70da134466888153029e3472688cd1102aa37326a6cd4d19f9351e6a38cf29aa7352c0a88d569a9b35640a88d4c9a8f351c0a88d52a37f093c6794667804a043a03ec5690fdd00de01b82250cce01f28dec03100bd46ee010834ca373031c07f51b782e20b8411151b58a8e07920a2c493028946ce81a8210a36316342c489a2a35f035c08751a382864436008910ca34309b4167519582e6050a335ccf7041308fc67a4035831e0884104866b00694436012834ca10b009c012828306353ebe7d780fc9b0b0a7c6c24e2d854638b250dc0b707f61d941fb83c70785137626e8a1aa0c706640f14fc1816a098218ec3cf063a0db27dac3171abd3dce26084a49bb312fc88684a29baf013c0ea4d7f8bda129425483251abd1c9e3938f3a92670f441ce481187c20cbc2e290750d21203e63a829f0f211d0e3a185368fbb0f141fd839107851f3617981d905711ef6391876a8f570e6c2514791a15e3dcc80c478b809e4592337c4c70cdd1dfe2c589328ef7059c0a147759ea6079a0e6c1cd05ca084233cc0b700a605e47da466386260d6a0d0c215042206842bb407b80f6198c7e045b58ae616d2160cdd71afe112c6ec401b8a1215e2006c5a50af100268d087cd00123c34256848f228a16543e287c1001a1dfc2b18565101d00368d08009095a3c3424791450f8a0b043e080090f9a12bc83180a5003600343ba834f0eee15742b285b30fba46bc1f2877b0cf11dd602c805700aa158c3c587ab0eea0d646d982a31c890b063e091a10582468c3c880091e1a123c25691450f8a19143de87c8901f204440783e50b1242123dec77700121f34257906305e6029402c805500a6006c00685650aba158c2d9834f0fba321479491af08961b741f291950d5a1ef440ac2471fd51f7619887dd1e5620528d7c05900aa014c642844b1d5d46b62478f0ca3571b7c36451a99ace14da3a8c50f0ea1469e13c82bca34346843ec51a5805a1d728d0c00923421f328d1c7cd0012182430687d9234312cc3e4519f870e15da8cec267059d466e200844e9c5b0a847164d9385420a7c6c9519981c210b28cbc5ef0bce0af2787c2ed1e1d465602c805300ae32bc0528099003600342b283fb0ac639141a7837d1c71464e2258676a32340d48544c758bfa31d2045c08b078515ae2c1856aa10f160c8434acd8c422b3256cc62115b1463e3078ee29fbf0df4019805e8cef3f7c1bb867b01fe001c00086769a9317d46a4518d809a0d2a8c5c6091dc546262468436a30f16ac054472d89621cb28c2c049009a05928c1c0a70b6946062bc8eeb0aa945fe0368073078511ae037807309510436086846b1d0611a27e5c06f00e6027c7e59068a2fb041c15e4091815602428bdc5510be545e625684f6a2ef079415b4f5184f23d428bac4b30ead403e138900ea2e712f4781517186820f1256cc6270c462b62566c6250c4e2b328b7c5a30af145ae8b58e94a2cb01cc8b24fc99f92129c8b6c3cb09ad45ae75d862f1d79422e20b908aa2d3027412c51678326085a8b2c31700513a1e191839c96372c6c2544e8387aa0d9a661ccc31d060dcc743413b827612928b1d1590be540b681688dca2c308a4092515f81ae17ca8aec09b060d374e2fb8dd2a193186c864515b842215f28acc27504ee00a28a8c27b22a1454e8a985d0a2af05dc0955153813a16e28a8c27d005140b617a88f097872f045e14a6394c6167c5304f41a05a3d04510514982160ada8a0c5f105711d362fc874c979b0f8476b4bc3978612d45e6513f95260bd452b40d187be2efa067c0cf01a217ca89dc16d09ad44de0b583069ac317dc6b05131883a1292896c4ad09e944a620d839ea24f16641fe4dad88063b6a642cdad190a0ddc6d551259ca610da88dc09b0611442e0c284fc862b0c541b4456b8a0615aa883c40308022fba4a2c4011289440e2018401161142ee2cb90ba9a7734ec70b4edb9db61d52377c7230ddd44061998331168543fe2cb908ea1f70fcc1f580a89397188c4e5485390a600a287bc33b0871439601381d09f033e0422844998bc61262609c4ad1825438e0da81c100513d4630d8f50a11f16442fa86d10eaa446c39c870b0b8e087484750dda1fe423a7b3c33306622d325a2c33316891cde7b387188c6718cc39b4b4586622d127c1c5ff081212d47c18f3aa19f3f3483d84d09ac7433c6b18c28a1b71b3c3904f8b9f163cea860d0730bd2430286bc33117451af635e85810b0e160c4ee47ed8fda139a863c5990c6d43060779097891e10da4bbc4b112ed423e281856c832f188c0cb5085a10a436a83dcf3707b23f3282dc4cb071e129a822c027083d40a650381a9133d26d689889b49f0f04dc1b64f7f8bea446a7adc33310423d368778524875b0f841d64f4188ee281279ac60708a13c8e04e84d68a9b188c2a64eef8b2a12b48a24ee99be62bd2515c3871eb5288e1c38c4a8bb328545118a2b0712176276dc6fb0931393e23c8d8d1e5137fe19683df08f23d044104df5896643623a0c7150e8137ce1f183df15d937c619690409acf) (ReplayFast.packedGroup 6 0x3fa7d2cc731f4a00c48528cf09f4b48ac3ae8ced04a205c467c4361813642b21aec09b1b2633ec14c835d1a020d847d28cf886bb0c3c1b7825106ba33e4362817102f219ec64881051a09489e121922719ed48ae14c90632453092c67a522781363e42852cc73032242948198cfd0a5e1a0467d804f0a561eda912cf8919d9488e8648364a42b05ec07d81248033151c0cc8cf5032233c421e8027003e00649108cfd0896111c6828d0307b219c431f81790cc21a6490a80bea4430f5c1b6521f8496341c11f8cf70a8e198290ec175021d3ede1578cf9243a07cc7db81e4a43b151c90dc2511a0d486667591f9855e47f233cc1f519ed0b1e1638cf90cf23f0667982410b9b33dc0ff85cc8cf307dc1b0c0b703f23d74035867919f6004c682830f03ca112c297836102053ee60648cfb061e0a6405a81f900a6482c1b78cff06ba1b1433d810301fa112c6488fc104b234140b983d104a90b1e1268cf305420b1c08180fd08963244682806f02e6090c1288cf71a0e02d47dc516fa41633fa8afc24d19e53e9690c81f70b993bee8af8efa86ab02cc7d28cfd23f2341c1aa8cf703fe3e427d2c0b31f4a33cc0fb8c3b22bf00540354fa59f4a43161268cf8a147090467b508b848e33d27efc06b001e02a27d2c053016605ac640cc811f47093c6834c8199020f5c01080a88db733ac1578cf88d2b0abc087867781aa457a02fc69500bd198605a8c73048e33cc018809d0cc233f47d281eb0532017432b82490cea33e408182a9056210f47c34661816a31cc05e8d01013a026c1bb8677089646f421e8d050cc21b6c124824b19f2341c7f8863f0b763e8c26b4fa5804e02741b346ab887a112c3554617804603647d285f32192185c0f54fa5804a008c03780570a9e07ac7d28cf50cd243143388ff1214645bc11f8cf69f4b05c4154819905c208642b8908b2192052a7cec6751f2a0a64157810319d53e562a38edc987b0dec48d4c3b8a9640341b340e58a5e039239ec053016a02a217cc62d05320b2c17e82f919f10f9e7ef8d051f3a110c681811919de3e9467c82af19e6018c33086db013a026c04c8c3b187a09047d6824f1a0213847ca83e70b161cf27d2c24319ee02f468084e11f4948360a681429f3b3e747efc3771a0202f467b82430482483467c4f9d82162b8235cc05b0172049408580bd1a0202741888ffb19fa3e741bb86c70cc2018a188c0bd1a0202e4677809d013633ec80d8fdf06fa195c33086b90db60c441f3849309b613842688d04a1270abc67c8249212633d290cc24319ed485e1e68fad8482091c67b8fad19e948561e6863f09da135a909cf1b19fd484677b91c1002a1574035501186364042907c0571f2e0174678802b032200cc014831b19f5482e904920b240d48361578cf2a4170f741c380c9077e406c0ff891aa4130dbc67d80c9240f33dc902c23f0482091467a8cf31a0e06640fb91b4a3f7046c6815067a3f600c402f86570d7e419c68383d907a6341467f86630896110c67581191a05480e1228d068d57043c675416f82de0274013854b06cd19f60c881ef03c90b1e33e86ab058d48068538cfb03ee3d721aac3551bd30904679435584a647e468380b300a60d542a381f7207207940f49033024633d400f827b19e208f46818117043a33ac22388bf08ce19c46f451f9822e33ac83391f9019233ec0918d03214e1b1433d91bf0166040c14c91f6a3ff3e9c8df51f9a3f2045c67551f9888e47e28fec24319f147ee1bb837518e647e60918d02a12715cc84951f783e642b6856806aa3a70f448e9518782120aea849c83b05ce3fd2833c24519ed416616a82ef042141462a1905099cb02a48c380e30796174266bcce519ae0ddc75b4ce586de0dcc6724acb8c462b2a7e7c08d0789261652f82f5153525ee4bd898505ea26627e5ca5d05ea2a62565c6250c4e2b2a7b6c4470205371e02680f89b27010c0354d519b26419a696c18309ed343606c8142904f232c413891093970d3c18b83c08fab124424484ce8f97004c013834e8f1b16144e5476f8ede1e323e1c09f012e06223ddc6270c461eea3daccab0bda11aa3b7c76f0faa1f2c3e187b50f13081c039806d00e201bc03b8d2d1a1a0e2409887ba8f0b1e248f6878486830d048bf4d4d81423f2a6a2c2eb04b134662fa90929a2f00b402e8fcf0cb9328e82c8d4498fb345c6e381531aa131ee0a98d188f071e0c6a64c7998f6328c63c821d18f9328e10f8221194532de04f830283f3025c0fc4cb580e201bc17e8268991332246414cab80e601c42be4ca1995615a465a443388660d3a341cf6d0d0604e263dcc7b1942089465b51f5804e009414151f3804a106c8f8c4a9232a128a8f7c87910f642bc43a51ed80e201cc7fc51eb8a1a06e470051e988e23c327ebc4c71fad479e2aa8f1b0aed47963b28124a3c70a8c7d74a07946e0f9450341db831a076a78ccf190a3947860f58200a3bf140482441978b06065a8eec0e11135476e2878578a3b3143c2d68578a3af155484f82a90be5475622b8f1aa3a70c8c24e83a4a3a33d4c8e84fe580263f928e8c2a903c5473e0228094a39b0d0421a4f818b5a451279dc3832356208239bc5ff1f023cea048c4010bfe18d425984731f0100f601e80908d23100c28183330d220e2439b51cb809a10d2798c7a30802)))) (q (q (ReplayFast.packedGroup 6 0x45bc67e4209a40a17320c0d1fb061e340405b8053003206041e482c7074906061aa8cef03020c3c68082091a0a137c21e8cfd06b6010c67d90a706e21b1437b847e86b70be468380b700d607dc8df430f8032481467b81ff016a07e41ad825d061e341c68283d123fd0d6e0c08cff241633f422e86171a050c3e256920519ee032467d835503fe07e427183dd0302006412e8d07061e117468184fb06f62482187d20519ee032467d84e3030210f467e836f061e0d6c36286c30e0e1b6425d859d07d109761e9873c83030d5408d8d030cb6060467e8d0109c60dd412e8d0509f6110c5b1425d80320604680865b19fa482c67f920519ee01cc12e41818cb633f408d8d0306aa33bc17c8d070412341426f8443030246fc34586c32401196e08d8d031e36185c68080b72421185e67f83dd240a33dc0ff80c919f60efc80d8c3c89c70d5467784e323f515d608d8ceb03ee482c67f80730032091467b873d016a47dc806852f1f710d761ae83d703ea19fc852435d855a00641ae454f99ee47f40bd805b055e0492156c2ad03ea07a2156d03719e207d481c8cf50492198436d419b83360ab40f544ed802e006421e844719d60abc08744b98a1214b2189c54721210be618983dd0972405c05b8c73079a172417c8cf30626428a17cccf70a8e16dc3358edd05f2486225cc3cd19ee37a400c8057074b3eac33543138b920f341d28547062633ca1d2c019079a02f41ae8cf30b920c4a1aec1f521210c4e00c8fad048e1fc467a42cba14a33f40f2852f0d010ad682c902a84af33f41bb806283e70f6431f869883c70f2c27684d0827315bc082c4a5074903fe31c85f281b715042f9401781fe341c0118139002e151c0f5401781fe341c09c854704fa0a6407f8d07002e04e401181e503ea33dc11f824319ea33e42b882af056217cc67580db19da0d743ae8031206633c207fc0170272008c2ca824519ee03fc34681f503c903fe1228cf70272008c07f81f503c503fe00b824b19ea15d41228cf704a233e407f8cfd02720304011829904fa0abc15885f319d6107406d8ced020a14bc0ef81f318e60b1c7dc8d0083e71a0407e8cfb0cf63be464f865d1a0233c41bb91bc820b079481b81f319e231cc018875c81ff005c09c80ff19fe041412b8d06820b0094011865b0aa615bc13e810484af04e401182570a9607aa12bc0ff19fe0f3c00b824b19ea15d4012827d244503fe00b8139070e03fc13e825719f20abc15a8d07048a33dc6378576856b00942a992210832185c06e425784fa005c09c802504a209246838cf50aa615c4082d0c9244103fe1c380170272008c0f5865b0d19005e09c80171a0e092c67a8ff504a20c4a00bc1390182008c00b83cd07ae0f641e98d0119fa341467f825703d60a6416580ff19d6112c0828f210cc503fe011813904ae07ac06b82b5055e33e48c880fe85970ddc9048c7284af151c09c40178272005c00e8023003202a4165821919ea08fc67b85470b66095c0f242cb803a005c00c80a9027200940088023141e0b2c25c81eb0b6607942dc825705fa47f467b44b98a9e45ea165c025003a005c0088a0f059604e406080230032035c20e80db083233ac1d28ced19fe12e4297855319fa193c3418fdb1a09193e173883b05c512e60f585b905fa42a4134413999e609341238cf919ea0b54679824119ee006400e81390e7a31cc1268cf9002e1b1c680824719ea093c6838025004608642b88303060e09f4864863f0c7616b468280d7244233ac8c98cfc827333cc1268cf9003204e4183824719ea0934189c2d519f104e61278d0707a633fc1eb8cfd06260f6468280170d8e34041238cf5048233dc1268cf90182008c31685af0426086411582cb05c233c4676818d092a04e434286870c9e1adc01884b918e613843ff46c7849e341c00c92168c7718ec2b885f28d6b19042f385768cff06649148d0685f333bc14c80191ed61ad417c867f01fa19ec32e8f9719e2151c819467f81820004648920d1f1d001e1248cf50cae1afc003824d048633cc67b867f18e61b1c0fa90388d8f14bc2a98f9b19f919fe0f98547207100160028001006203f4678867f206e1b1c2978f9b19fa154c90d473587ae006439e800f0e690b1e05e81ff0032014c0fc8f7d1a0e46fc05e81ff00d600548fb8c3b05323edc67e82c719d519e61258d0684bb0f4439e4209816e0f2c0298019240a33dc0ff8fde80330824680867919de097467c817519d605e468284e102e2324400c91e319e51ffe1aa8cee8cf30064679816b218908261048c7300323f02104c01919e6097467c817502e233ac67682090cf63fba104c65d1f2e33c400c8cf3048e0904104425d8032457a104ccf519ee08ac12e40198032082433c4361814e026c1fd435d83ee31ca104c36106ba33f42a58edd04110d761ae867523fa05d40b8817919d632443ff8d0486bb195c7d2835d18e53e9600c81f11f2e33c21b0c01903e20064678867906ba31cc018829900ba195c33a91fd02ea05c49128cea86bb07dc00cc01902ea33e41ae906301fd0d76084801980320d847d28d0719d6026c0b78cfd06ba14bc805416f82de42962a581e49f4b46d404d801300d6006600c8cea81ff092467a401998e63e9468391b5032233c4018805d0cae19d400c922719f100660b880191922) (q (ReplayFast.packedGroup 6 0x92e1258eb08f7b179c2f7845c892f139451584968f67436c76c47818a02198487791388ebb12cc3f0474f8da20f94387904b18261392071c4cb01c51cf62c5906086ab162c1aa473583c2068a383c5f71ba91bde8c7810e8d830cc436090b68db7122c7a386d9a35e032c21b46c783ba0af2362c1311db51b0e1e690268d8343bc28e46bf8a0214da125c24b1d811ae66e683f909e91ade1c9833d07851aae2c186c08d3f21cc2c488788c93133425384a302e217a432446958152132c2d784a70946088c2f485ed21e21924801857e8d2716b4346468b8bea17dc5ab46878a0243643de87e88d0b16dc2bb46338c661712341c59b045510ce02684328d03083c0d1467f98da0af233dc4c7082e365a33cc48f1ca519ae45f8565139119962398f98890f16440d4871b0d3e121a331c14d0bda3812330c4732241197e0b1857c8cb73d9c5ae832f1741195e23b84af0ead0396284814d097242040c9804704620392329c54703d1175e30186e90e12175a24cc7670d5e1bf424c82ce8aeb15d430b8930826f04dc1b24617925615d419689228b9b01347ff45759a3e24aa2a9c0491ffd154631386d08a9f1844322453d86061912288c2f515dd13b60b5830283e7081c0f944e38e92176c28e44df84e2403c429447f808a023a22ec13706d10fa620e841b1de90f9e25887ec874b281c51843a1804e08421afc39703610d7628b814c86b7008c00881d086ab0f8c2e243138b4a190a188c34308710be613882e181e20a5a165c04b008204a2163c2e5060d0ad6039805722650abe1e383b707410ab603983d120450aa60d48c7484bb17a42f882ba84af0d6429e424b99ae0df466f422b8b1214042e290750a3908262c9912e83e7160451a41ed8b2e17120edc207239107360bc84d6830308342be414d872e15f2072c08d01623cac10940638786017e058808c806718942fb8dac803317bc2f382b8802f01248b240078b6216dc1e9857c800b0e443464003800a0a6400c8cf3000633ac02f80071c6233c490f8cf503ea418a003c18101ca001c02f40058302039402f8005000f33dc12e80be800b0064679800319d6017c04c8097030231cc00b82ad000a33e40038cf5243e092c6788d071c6206440f685510552018a003c00519f20064679800319d60604639801703320ad4676875d005600c467881ed04560732002c05f017a340400c8cf3000633ac0c08c7304a20014683805d0cae001c3c04019800633ac0c08c7301ca33bc02f8099002e006412086c7049e09341238cf71a02341c67c8cf505463dac329803319da0b84815901f029a33c43d982ef03b6138410a852f1a0a0c1c2d28ff08067000c67582a3048e33d41208cf7030231cc3ae8033006233ec64f8cf081cb017c05c8cf7048633e411f8cf5048a341c1208cf3000633ac0728cfd0412195c7ce843d09da112c68181f31a09082602f9017030231cc05c8cf704ae03961218cf9047e33d41228d07048233cc02f809d012e060463980170aa63b9c15482b11f0e10f49078f9d0cad018e03182cb19f5018e0c890108007018c085800280c7018c1578cf280c7017c03180b90006060410480e50d7e017c03180bd1a02000c21e818118e60ddc817866306be341c67f852f238e422a157c063030231cc7188cf10062017c0c08c7300c60ab429780bd1a0202e4001843d202a0826096845d19f9039632b805f00c602f46808003030231cc7f18d0308ba095a031ccf71bd2000c0858cf7048a08fc6838f9519e9000e00b8019021e000c67b806323f233ca031d0a30007082467e80170032043c14c805f030231cc05e8d0106ee0b1c67c82af19e6018c32b8f6907ce000c02f809d0a6a341c31f80e4858f457c02f818118e6005c00c810f055a14bc35c8cff2126486a104c05f013a060463982c702323fec10480bf0622484a104c0170032043c02f809d013202f467b8ef723823eb412185110c32082467942c780be0604163901702590b1e0c08c731a060e0400b8019021e0a64031874f0cb901f62a2902080bf017c6f4807d1a02017c12ec2f9240501f602f807d0a8e480a03ec07d19fa017c8198cf1047e33d476e805700be094c0c08c7300323eac2a7906719dd01f602f92030a9600641eb82c680bf33dc02f807d19e6152c1ae407d99ee017c02c80191901017e02f85cf00fa33cc0fa8260845b0ed41fc407d80be0be47d1405f845a33f40c08c73003234041bb807d19ea01c47d38cf306aa017a03ec20304ba33fc67e818118e634041bb822d0032091c67981f518de0c4c7d3857f00fa341a12eccfd1a0206046398377045a00640398fa719e60d6c845805f84ba060463980191f56097c02a822b19d633c4151805e86b708b400c80731f4e33cc1aac5cb1f4508b612e8cfd06aa45a412e83551f22341c116922886ab07ec0fa8cf119e63e8c0c08c730062005c00c82f907b23404682901506ee1aac14c805e84bb0974679835519fa14d46838665048e08b467a435584ba33cc1aa83d71f450d562978019058d0c3e349865e858f0164054802106cd097629781f5207233d433c81f51f21017e0ed803100bd082634a8cf883f302dc77d4181830207fc9034181a40e0d540fc8181016a0974683806b002a049c1048cfd187646fa104c2091a0215d48df425d8412340400c873504ba) (ReplayFast.packedGroup 6 0x2d1c3a68a028ff31a2c3e9884f16e22d4c5bb83330ff1213e3e9868b0c76213c33ecaa50cfa2812427c3330ff22abc33e8a108ff3006c3aa8de90d5a2aac7f58a0c8c771f4c554867d1415067e3fc82110342067c31d47f985e6080c345801b04160bac82c886110fa22244278feb0d5a33ea3e9c58b0b1e2e223a8c081078115b6057825e8037006c3108aee80371d4430490b50c1215b400d83128adb18243e9856d12fa12b426087f910a60ba44f88933235a18a45728add10ce37cc56f80e11ac124ce00482e923da142449980e490a746b456f801b1e6e16b42b6885305ce1fe44f88aed0bba26245738ae910ce06a4070901921de10a2523c397029a46dc253497d80363f32499c14d068a083c16c886e8f57002443687ab005121ee0b185f290a70ba42b641638012058a3a8c62315d51b0e00484c120aa1b0c16a42d78b5a1d4216ac4c10c81006e2b682fd003639b43e986230bb62bac786847105d20b9416a82d710ce27c464d866315be2b7448280e112fa158c573401b8ada188c57587d31e1a1f6c00d8adc876344e487791208037188c575856d0bb60ba417382e505aa219c4c489f1003615ec03b8ae7070e06a41d8848f06662b7a3fcc2e50ad91f6e1cb82d50af51f6600481b521c6145443747d787321a523e9c62515c51f3e28a89328adb189c548454f8c22153c32082f30b2a0b342f0856c8d130cec21a40c5818a053c34447c986e638f23e2c50521751f066838d851b0d1e5e20087068f0f0dcc6fd4777840e214a052c3310a0242dc051d0ef1c9102662f8843880b321ec6d340558dc6162402a40578b1e140489a40558a021f6a029ce2d1b3d00263bb80530aba026400487970fa61f0470287d7014a028c02c805700aa462c24287d9061216dc3e4859b06b238b46ca409980a6463c004d03d0011014e3bb805500a602640928a4709223c3a04cc0531c0a02643eb81c30f9e16243e081a500b2015406f80f50f8a1e1c19885250e421b94794842d0f9211c43fc812b1e16092a04cce050132015c029820105d6097a6c5ce2d1b3e0a7c6c54e058aca1dda0f6c58103d9380643d8da49bd317d486f4dd5826229026add1b30af934866908aa307c62aba690c3df07ca2ada684c0b30246364c21d4ca38b1641b263ed08706a70d4c2b547b782f24234182415582aa328a0a9c7b702a605446ad47b78006053c690474d8b1219f6098874c8c5f01bc844415598fa05540a78d0883df18bc752419183de010433e81910aae1eda122c23f048a39c26dfc49d07a23a1a6d6c1311f0536a604f82c69b473b042e08e889ad33b7c21c4aa185ea2a824b7c447088a3a2a43dc87b0896111474e487b9d3e111c75548778b2e25ba43ac40915f521be2f9886d883a106c01440c7818e3eba395c4fd02da13d2361c64509ee1b0c27a469b9b6e371c29640c38c1e42d48c78871207a21b46b6886b0802219c06188750ab221e41f2869b0f46393c36f887b0e1e13942ab84ad10e63e0442388768d370cc46b440c3818621e42b2882e8187463c438903d10da35b4435886706b2100414c83e519fa0ca4198832d10e621a46b7887b01861cac6d18603095a12bc8a2886f0b2a039429b850510ed030e30184010dca1bc438a8fd108a6030c34d4d6f946a1db46fa4d6d8c1e41ca6b4c55710e51a6e301886707ca0d64275869b08a535962c5832f0759358e1ac87829a3f145c10585789763358c61340dd8282107406e416f83ee05ba16fc17105be34325a4cb49173a0cc45d8484d909a307a5b6c4b1095e2db260bcf2b182e365a683c2a31b511e9e3d38f129a0b14541cd857e9a0735946b585c11ad119c60508399094e12a433885ed0afd2dbe6868b6f014628c48ac4d01817a0fea4bec33312fa44e267fc443088a367a411c3c110460ef267ec4751e5246ac1c1470d8e1a139267dc58b0ea933e6280900099ef185426086448aab04dc2aa4cf5a39a17b47004cf388ee10242578e5899e316943204cef8b1241aa2a8c5f50b121542676c5f5032d33ae81a823c94373d7450d4cdd801e46ea2c2cbe50b0a2e8266bc16b0a7933461e48f56993f16642c0904a8b7f009400a80f88b7b16fc6b685bd1add217e55b858f15ad1e9e74187a68d6304c420186b123411cce399885e836706cc0de80288e671ccc43d4c3d9e4e371a399c2f510b1184e7f3873288b7131c6df86130c8a116c61e4c918b360d52640cd1d0e1e17dc19683df08f2374c275815520f931ce2fb85f913e5233e2fb85f9119d30ee2c48a1c88df2e7c2c08ba088d345748bb445b882e131c7eb8dbf187611a425183d30cda116c2374c6f882e3ecc0c484c90949218e43180e113dd11a620b84c71b7e184c3368468987b05c429e46e7a21a47c2146c6e7051930ee20b84c71b7e184c322911302e2343222cc4590cda3c0a4c2c98516612de606a921c96df03640a44b61896a2ca2079c0e901e600a2361c0bb0d8528d623a90ca8e6317fc3984a31872647ca515c58907f916d61e985b4940f17dc82e49318c46423a423c583108d0ec62c783b09257188c87f49238b1e3d6a429c58321b920ee26691548fff2d845bc84b316dd1fc605686f88097012c7a2422d878e08b2250c4a10d2d1fb62f48e408497092c66b837906ea0dc466a424b84961fb41bf837b19b91fb6757838119a1))) (q (q (ReplayFast.packedGroup 6 0x2a4c0ed8b028d571aac4258b2c9b0b264459681db153535a64c88b2d040e2a6a6b0c5dd084d357e1968bb49a830b941824d07813a097a2c2c301230d11be237858b0b0933ee41788f10262243254fc6270c462a7a20cc5ef0cfd043620c810c836f10540db41c58ec61cc20dbc1c5036e00a2079c55101e533ae0968f5d09f903ce079918899cb0f643514cb99a8233a46e191a51bc9186e89b82b6821b186c0864c7d9abe05824bbc9771645305e1e283ed87ea0fb40544c0d813a029c0c444c58c2a0c042624b7581c21c1a332cf170122199406f921496e31f4c2554a0f8c4e283a12ec25d18d921364268c0c834306842bd4b57824e04ac01f8efc96a7390c8d18c9a968f026c7914b43882217ca571c1190579178608482b685f70bec05440f7955a1782075c0f701d52b761a18437086a0cec079434388261544079834308752b561e084a301021f4a2a9c3bd0aa60f02556d1cb086d2a9e0bc80a8952303340a440eb81d600a2511c2eb06b509f613e917c89bf1f4c26f4a0f8c462b52146c40101c20a342144a0ba3e213424e1c1c105f11cb633d85f289330bd439684b10262126242ac59110a925f61cd8576924b1ffc25884b516c5229e1c391f08c2704c430948838a9e46c45c4451194aa14445484881a06a085a43fc5f52091012e0258cea90fb13347e68171193521be268853c8f171e2c14b486da386190a0cbc1971e19219e2a88436832f123c0cb4861896e3cdc304863f238505760b5815c898b1314322484f8c124514427853c90a726940d48a0c8aab17b42f88554909f029c2d947f9815e024a0cbc389032d00260048d688c5f002431747d7801221ba3e9c00910d9012e004804a836700240d940f3801203ca338c0090ce1197e004865e87d300241f442ad80120ab23e7c00922c5137e00484de8b4f00242d3478d80123d9200bc009002d1e2e00490108e9b00243c546fb80123392361c00919711a5600491648d2700248ac4691801243ea33dc00922a1192600490e28c23002450745e38012229a2f0c0091f750e2e004838a8b470024812456b80123eaa2adc0091de902a600480a880530024014455180123b7a0cbc19715bd126e13986091385065e0cb868b00362b9c576858923162b9424d886705ca27c4070875b0dca3f4481e8ae0833f067c2be454f8b2216244d4449b85d2065e1c4819688b713047b99129094d0d7e13384010c0614045034255801216946e5839708b60d7c32482551e721a521afc5a5072e06841af445b8012027405387d6873b0ccc56e419795be2bb42a7855b09362a440cb868b00363c342388ae715ca16242a8874b0eb61c3c38f86e508b626241ce89050aba2ba46f4892b06522bac33d8f2b182e420457083ff0162023407885890e961c7c28090190c0606947768263052d116e43382eb13e2116c0708fd115c1156e57682ef0d16006c8d88ae70e961c7c176839c8a9f065c27cc60909221b0a111c223094d126e57684f90b12065c345801b093612b426086d10e1e153c59f8b5523d23d622a7c01b0d16065c24d84c109f2162426387490dc22b74572903122422b8224dc68b032e13e424d801b0b1245142ca86d10e722b741aa8ae489f3065c345801b16ae2e245a387d30da21c3c27c84ad0982131c5bd8b6508e63d6227cc01b168e1f4c5c486d10e7245142ca849b06aa2dea24dc49109821b0c35c85e91bb111b619985891c9a1c3c39c8f591dde0d520cbc1970713159448242058922442a0cbcadf032e1a2c548820507122bb457391b100361d2c38f839d8c1226244f881a92296147c7e98aeb09fe2ba478686930b5a46042448f1a87132b8c576868b040a2b9c345838902621624201801b0eaa1b1435684ad1f9a0bcc8ce89f087130bbc433420595c62b9c57685890806006c3a587550e3e1bec356820502621b1424d84ad070e45147e6859505e6412c16783dd0bc2312c28e420585da219a0d8ca230ad5065e56e8adf032e1a2c57381b115c60ccc2c7854f073a15645c641b18666163c30485a5040a0c4c8a2856505e605e40d8820306060e2423687190e421ab437282cd1e8e178c238842688db0ccc2c7879b12490e265538aab0f361c8437291e9104106c60d887cf001908167aa85a90c22143c2d1846d040a156c8eb419f840a17ca0cbcadd033e1a2c1c484f916a644040cb8b7489f30e2427c854f15bd13e61c4819f177a2d6c37f8403003647a48204389833e2ef4348868b16ae2e1c5b8838908062e2400d8cfb0f1a3bcc356870b026212b4737888309f22e12348caad15522a94553854f86660e243488eef18f913e62a7820705de268a0cfc19f040a1a4c27c467d80464112102c5e91d0e36fc102463b82ea14f21cec01b23bd067e0cf846d14720e74192863b09f313e456e463b8c1217cc2d6910f1e6e15748e8419f833e2b7431d84f980361fe45738adf0fa60ccc8f484f88c77143c2d6857e833f080c0cf86930c123cdc7e690350ae212b410885f305d640f417782630c762d0c5518b4d168e280c3a6887c8c77006c3fc87d30d1618ec427867d0036100c19988530d8a2aba429c85300361b145554853803637a2427c01b110221fc444888519f610047d8463b8c76220a3fccb7116a62ddc5b991011bd1067e10182f3033e18248d982eb0d261fe45a18aa3169a) (ReplayFast.packedGroup 6 0x1ace35985249347006c2388489085a1c1c2008b4106662d92359cc0920320ccc5a4462b955e1f220f9c39b064d06b62fa8ced17be437c5f2418f930a2adc6c38511153a17d4198879b0e421c5c372842b0bba1d22018c03100c2196434781ad1ef2063c71b8edd1ccd04be35e8ad90e9218ac3a5871d0d661ca40978b85170e2aa44d181f3171104be0978a84871b3dfc78e8d59071a0cc42808bde986f31643458c3706fe3152610c5f50e923dfc78e87170dfe37ca5dcc5011601261e4bd8e051539081e2fb8c51040e2f62425c84b14ad1b5e2818f7f0719140e2fa87490e2e35647e98503116630846f98c81177109b62fb826d18ad0eae2d884c11312384473382211a6d076e56c85f50c561acc3ad86d70e921c5c0ed8b99130e34cc3cd8e9319da0eac5dc4bff8bde17c478d8bff06d12eae2888985153a357c6d849879aca2e643cd8baa92c71d24370896290cb18843138c3f10ca2ae403b89869c7312e434a8d5a9c63026c60f4e2d8bda32ac2a84e198b2238162808d589bf738cc6e4c2411cf515a67518e650ad23ab255bc5890b1e29cc5df82f5156d36c6280851d19f236961988af09abf1c7c73a4bb79e3a2612139c2730d260e845db4d598bea4462334c6691cc606826abcb2f07c22bca6a5c09b04bd34be18281510e663212612cccb06e63a7260fc25f23c13056108857e981314947e9833317752ede2f78b5b0d252ece5188d4d00512e5610887de97270e6c8f84b8d8a2a1ee478f85b696b70e542be4b1b8bea17dc5ed489f8b2e227a4dbcb1b094926c64db858d0b1616244d849b7936e27742c98bb4936f163c2c889b696ab25dc60a84af18112ad64bb8c24954b1f7c35e438d970e2e345c98791172900e61c6803894e32ad45388bb3136241bc5db4a6994d22d7c5ad905f15492d165a28b5495a32b444ee49d195022b3c60d89d120be307a568cad1151134a66af8bda99832f4c1968ba8984f0cbc19889ac97330cbc1988b988eef1ddc32d8c1c935326a45c94ad1986a2f6c618906f15ad1dde60e8bb115a2275c3bb8c26862301b4039809701420c425a7ca7502c50f8e5cb8b4f07c62e0a3c4c3731c310b0e3e487eb05460b0c3c44caf87960fe2641c04f190532166578c8506e60df474d4caf9d2633141bb8e9082a31e0c22683731a22000c65781511a9532e6850868499670df41bb8e80995f355c1b98d58995b31e4654837d06ee3a0411f8e689953330c11f8cba92cb160c2c08964926b32a41ef83e5126932a64ae83e1125d020e04183fa990b331c1b78cc88aff3c6c2bf4b6d9e3640846d04aaf85461fae6428dfb0fd6321a260caaf09811fbe25c86951ff115fe810857e8fcb0a8c65c430f861e3de23efc0070af11ee62bc857b00e6058a3c7c04d069d1e261518b6c8ee31fbc3ef87b90f1e1dc43c487e48587091c16186a90cba0cac694837d1a5d32962958c82924b2494151829f1b4924967f48e328f931f244924c83a1ca0d3a5b6c2c3048e1a9c6418f43192929b66538ca906de3292492ccad19651ffe49287ff16da2e0a3d7cb8114da22221a9c3530f5d32b6656836f195d32fe16490471b911f263e4837d06ee38e23e4c7c91c8900b6017802d000532c665f836f19812abe6d88aae994332846584dfb86fa0dcc6d94bff97fe12aa6e4c32b1eee000a5fbc3cb09ed2f262cc863296ff17bc1934b77a00e40848a24207957e081c4de4aafa1a22e5a536caaf172e29b424c8b7693532e5c5ae8a6d155e41bc4d44b6997922da45ad847316fd2f265e490b308ea2fda5e4cbc917ad363e5b48b5b172a3c5c5bf4cf786623d3485b4bffa0120c9a262c5f70e961c7c198851d0bbe4102260cd8f1729116e5d98bff170e37241f0832d19f90b561ac8cfc83af131430a81d709820b5411183d3073e116c012814283af0bf467b41b18e36075c0d8908695a72b5c3e28ad29b0b065c5094ceb9ec602341f984fc8133026414b4481890233aa6aec27704ea14b419e834500510d0e1a091eb06864732675c48d087635746848cea90eb440c43a4d5d891a10dc0968129082a060c0874b9b8c46140c78c496395fe2c345738d5d15e51a5e4b1858912d90b461ef8a1c84db2e6c1f18bd282631a5c0b0412f90e62a6c6b48d8504da0b341688b3105e604bc0988b171ee6130488e4a6394c6299a6f9cbdf173e33e45ad45878b0e16044cb4de593162c1458081f3152537661f281ec9b970f945d44dc998560d645c34b5f832e2d7a543d0a905c52a165448a85150e1f1453e431f86d20c7c21a41398bda04e26dfc5890f352e2e31189fc96f3065c5c5472785562de2271c5f509c5195e31286568c2f18843934325874e185a09cc325027120462c788108ca317e432847c58c061f122aac5e90aa9369e75b8e850b823af25a9c0a716a510c62f9831b086246326cac5f1082a104c324829692f726142c8897a95670cc41978ab29b0f44fc58341db93ae309c5418c2903b62b42188c3fb077d03ae2f890f704ea03ac188869290eb21d457c4cd799ae1912362c409096a1b12617d0bf02ea04aa425c84b160d1dfe2c0877e913f1664617484d913e21326a3c17702ea1912685c13f095131ee07089fc9307351c6858c7b1b9123fe313862311fd037614080dc9097212c4c549819b0e26042c189829b0f161c2c88a869097)) (q (ReplayFast.packedGroup 6 0x31c1e1819d081d031e08e811309b6398c003812109ee07dc0ff8c931bf610541b88ddd1b3e014c0638dee882b3a641278e2a881f047424884fc83b712141d483051636076c0d08ba7079a145c34241db860a12141d48b1b000e0f1c05e85e71dc502f62bc81db1dd60fe405e820083b715e477581db04010ea64c28a9d1b0e25ec17a85010d81001e2b7800686db122c72f40078b6a001a164cb650f1d067609080b7195e13da0c7c65d0d520b220a4c37f06e2331a075c32f1b4900c617282eb0062069414a81b5038607040758a750292085c2ae819d031e0db418285b115a22e2444f8b2c86db1af456c838c833b154484b414981d600c414781c1038606d414a82eb05da0b942ae8149033a3ffc136c34f0bce2d6a0cec1a5033a006c345888315ce1d2c38f826d0643420402f8f2a84db1ebc80c8885155629ac5b98b9109322df20cec1a5031e0b3c1828ab506c2017c3ee9081017602dc5668147172a054427f869f1ab221ca0c7c511130a2a746c3897b1fa60cc45db87210c421774372864d1651052601881b503820a54716909681d700c40e181b5034a0b9418282eb05da0fdc4d880eb15b2085c2ae85b1031e05241a486d715a22b9c4e88b5d07ca29c41968e9282930b9417682eb0062070c0758295036a0704147855d029233741a685510636187421b418f930e26120a4d14307ee10e4721800908261054207814901421f0c3b8836d03fa34ba075c2eb0062070c4d882ed22860fdc0e081b5052a069417283050aba03ac0c7819d10ca09b43a48717059e2ad457386b315bd0b3e33483210a2a30520cec9b10a22261454e8bab1b0e36c43108627207a1c845948ab915921b94330418f9c5a10e2075c34d0a2a2e52018c18f14ea067414b85ef1aba0b3c0ce8297031e29d4075855d0bd617c417282eb11022b6413b8275060a0bb435e83a9040e187c238803100b622ac31b83290086048c5b786951a1e0f043a486d107ba1b2c39c8385110e22240f688848c6f0f141e18361016e1e32018c19d052e17ac0c78a7501d60b3c2ae85b105ca0c1417682eb15b20ea42f88881040e1af413b8275050a18dc4d484c10da238446678e670e7225d401846378c6e0ca4718814315b2187c23886bd0eaa1d2435686e1207a26dc42584c510421e8c5f546379c620c1456c83a9207a043c58d812508b7303487343a9a16a0ea2167c19d052e09d42f782eb05ca15745ca419d8ac6157416782e515b203d481e80df031e0c1417582ed0d7a116c0ce83290f1e28c41d08637040e1d24370842b080610048838bed21be2faa0cec18f05d60bb40ce88ab00d20f1488883c2833b0b942ae903d01ea0b3c56c82eb0d7a116c06f818f060a06741de8b1b070e13046c78d1915cd067617282ed0aba40f407a82cf15b20bac35e845b01e2039c148818f060a0f741b0810f00be0f0c1c383c71a02080410a81eb033a081c38090e702551c0606f84710c3a17cc1ff86d10e0e1ce455785c50e01116e28882f5130a361c23a84c4859f03d40c78a7505ca0bac17680e701e2058c16788ab00d21f745ad845a859f063c2ae82e505da0bac07a80f101ce0b3c53a816304022e540ed802708b7158c3c743a98a2226146c3897b09890b3e76e8b4f0fbd076e428825f017a0f120c7c2eb05da0b942b1855d1362268c56c85b1031e0a5c2f882630bd609dc30f8881091e0d245d5903d03b62d2c45383a883b726c456c830507ee2eac13687550e121ab47728349163622ac09191ef1a360b3c0ed8ad1158a2bfc569845a83b70fdc0ed8b7f1a423a4a3bbc7330a220bd46b18a9c831f15744d182eb0ac60b9406f903d01ea063c3bb89a91b1e262457384c112611dde17682e50aba158c06f80f5031e0d2481e89a30b620bac4d883f7060a03c404a8b1b023a0484604900706d2137401382190eee076c4e84b1b990a0dac1b4809d004e307a4d1c2eb0aba0b944d18bf084db17d41368b1a93470b9417585630aba40f45a989b1060a037c07a83491806006c3458ae715be1d2437089a3168240c45724b4180363a543cb83331681300e2b180f506920b94175855d207a2d4c1fb830501ce300c0138369190a0484604d11f18123a4c1ba8e9098130dc41bd8e9a98070b94175855d01e22e542b8c1630ae201c43dc4b5396a62fc614b85ef04ea2e525a9c0df01ea063a1d1c3a31f6a2d4c7ba4be9821e04925f2c06704010c86731866906420d8c3424199813a1f7c12f819904012f666c182a31bcd2f467308e09044234ca5d3cb55183d2e3625e90ea971335a47334b878a0214dc7e2851e96bb2afc5ee8bd91fee26f231bc305040e1af4557863694d329a45ae4aaf955e43346bd4a6994d22672380cbe517c21c045f44b7f86622acc1978c271aaa2e7a37fc5f116fd0ea618283f709822d2c7548e991cce2b7c57386ff075247144cd4b4b8a220c142608adf15ce346474c833316952e160e184b888471d2c6e990410e3e108a31bcad90da21d9c5838bc30c6d2d9628a8b5b87422d6a34ecacd0d392d5604e85b68ae316c42b88b8c956f14548ad4ab583fa3212103c5f5040d0bd617a8b14952b07f4125469d974e2fc45e58c0308061a7217aca5905ea2a52557cbe9217a2f9a554c069030e04aa3acc6210eb12a165aa8ab494f318843128bd094df29bc53b8cf914f1) (ReplayFast.packedGroup 6 0x7d435386a90cea197408180fd1f121ee400084d500ba0b0411f8c94812700d45488563032e3c342b2918b07ee2ddc07a83490242045430491cf050a1e1c12f8093203a31dc1614093983e08040138f151ea500d617580c1006a09c430a89c31c4a38ec04a81a5036a26d404981d7033215947868b7703fa07c443681971ffe09f45718301028605446bf87d70f76140c3b94093806a09c430a89c31c4a46b436082eb012a38ec0cb845d1ffe3c340fe81f108d500d606082eb012610944da81992316065c01a81a5096e2a7c610403581820bac10a8f0d08e2024c212819923160d240cb8565136a052401e8123096e00d432d8331184e0cbc5cf892b173900d667681ad0c4e311c6228c43188200d462941ad898a06b225bc9b5141e11b64398aff16423204579414982920bac14b85eb04ea09dc0f58e310402043c29e81250996168a0ccc4110332390a212c1c31c7617c42f585ef04ee14b48f88317073e3ed41e986408127159406082eb050a46b42b1918b1e1a18245bb8a3b0692065c1fb86e70f0e11c436080930ede10940d281fd02a232fc380886b0ee215fc66a442585d60a5c13a86ff183e019c349419fa28a12dc79b40c18aca067c0608e2503e206d44e1861504e209f415c84250a720c047f880730445067e06082eb0cce067c71289c3012a09c430a86c11e1a2ddc0fe81f10692065c235cae307430544061419f93861854138819f0afa2d0a0cfc271033d03068d6856316ee0d241d080c100ce07f414b85f10bde09d413b846b054f07cc01440c1a3161594786860916ee0fdc2b191ad0692065c1d080c108e20bac0a481250f16034c8a1815110d621c4434887308da21e2060c2850f86048c08c84ed0f161fac63b8c8503820a3c3e4862b0fb20b1406086a70cea0a9a1d0cf0d08e2158c0cb91ad069215948c583f716ee182417586c10f0e024c1d081a5036a07ec0fe82110dce05443808ca90ee30f941f0888c8dcf303437343a185d618248c58f0d08e2158c0cb91ad0aca26c414b84390be217bc13a827700ce356c10883870f7216541d08791098a2c143b884c517711e4658b8b21161a355c4d3478b85d60a5c2f885eb0bde09d413b81eb1ab638c41008399021e14f42d1812488730bac14b85eb04ea07ac3c3825f0401067e1758297036a070421c8211033e15f62f685151c5110e62f485e70872443434a901d0af91e1e04d809d10dd0d460e08fbf06a200842124771898a20445784701914622544488923115d000e6888d5300051b9e7888cd68daf0c0c43646c1828e05c40b986448277133409d46b3896e190234fcc1d0b1e2eb2334c9cf008a017c04683bd013a43d2333c1c31c4a2e1402682e501ea039c5f982110fdd19866a1824f1a4d197e18d88008c2736a43e985508b6b0d348868695156d07ce3e981f28aff0cb4198888e858f09c415e8f93058d15c6010834f22fd15be0b18b5b0051154687c8f4909490e6e014839b0cbd14e63dc807102c625f401442c784e20b1c15c44f38f221f3463a4425836a1f4c5c986488013365400485f31e5a1e2a20ac5010a71103e1ec86848757143c8f343a98b1216444f143a393621b421d0c6250c4e2a5a1c6c38d0b1a1644597438d932e16244c8436d9f962ca2164c5f523bd085e3fa87e306fa1e1a103c08900a1076e3de857e833b1884262419987461b9a0a4d04f0f860492003c565000d031e02189ca817b16442c489d6813305a436c4061813210e40da81c11c5900c628b8570800f0b9418280310aba031c28880070ac6121403080bd0922187c2f485eb086e0a5c0e081fd025204b41a781690ccd02f617582ed05ca0a54026849101ea0d243c78ceb07420eaa030c56305d60b9416484910c3e17a42f58437052e0704136400785ca031c288855d00620c141758563000e0a540da819d0922187c2f38b950b62459c2608a691d3235cc2128eac800f031c17582e50a22157418282ed050a001c2d884c11c223a6401d898900c2333c45581ff1a6e089473f4061831e0182003c0c705d6158c44182e50a22157401882ed03b6187c2f485eb0bf610d414b868b000e047427b84ad0e8e2bba003c61f0bce2e540cc8685000e15e405e8eeb09fa04be77f8200818f157401882e5060a0bac17680c7034a06d40e1836d02922b6435e8217090a0ea4103838d025d0b3e668836a82930db4063828f0382070c0da855d00620b9418282eb059e09b424283a903b607f42da8149184909b67ff826d06910db606382950062122c892419d891610ea063c031033a00c4242855d018e0ca42b182e5060a0bac176804d05922b6435e80f506921e3c1d48027062e0e845188491040e33ac1e083f3025e307c0fb81ff1bf60db42078ad919da437c602436d95b20db4207c47503590db66058a7f11362b1c3098bee8593158c17582e501ea0b241a440c7806206742ae80c70b6200c4242856305ca0c14175836d075213cc089840f024247040fb81ff1bf610541b88ea100a6298a279c2e505da0bac2ae8563006212141b683a9018e0c1458d91c10aa213cc61b85b50ade04ba2dace91198a0de474a456f8b6205241988aaf1d591546018848503b613dc24cd157217d076e2488030818f00c4063819d852e17ac77140c7806212142b1855d05ca0c1417582ed06da0ea40ed88ab023a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e2e7af82bc8bc314743cd85df084e2e72180c3010bc10cce1998b008f0f010c1a7478183aa064c7ee440f881e15da3b9c39500511dbe0c982008ebb0e440d0874787220f341de4735905215e4107802883a7009c0e946b38d6641aa380c48d09f906c62ca81b08dcf16242c889788d8f1884312895684ff09fc28f46b3850e356234fcab315451a763108e048d37162434f46978b6a29242c58a168d131234696468184ce0a322c2c51b0b09147e28b8680821b009408645138a26147a09cc3d30271104e20986888d2317d478c468b812e2b52161c2c31fb119c63128cf28cd341a43d54667823a3422324c5ff0eb9184e50f8a4f19f236122e9c58910bd16d62c78c3a8b27163c2c48bbe8b0b0ccc1978b5e8aff2e64660457da3ea426a2b7cab115922ae45e68ada8aa72fdc27e43ad99460eb42ca919e89db13b459e44258dbe10922a8c6270c462b0220cc5ed0831033e067869a8a73343c12689828a3f09ec39a4511945e28b45108df51449140e47c88fb11ea23cc76c88fc89db2cdc57b8aef179a2c5226ac4d512f2164c50e44d58b1616344b944b78c4e240a105c2f31fd506061f28b8307c22eba0a6cd0d136d03fe1cb877d03021a141ec80a7044503661cb877d029a082c01487d30952365c06c80fe88db0bd42888359153911ae3b280c9047911660c181870b4d04b6096812902d2043a21cc5eb0be22e32156c3970efa1a145aa83cd10450a4e1568292884b3584368440da2d217421a8c3f50aa50cde4b28696864319f47a942e18d861f5a163c01f00421462161c0011fc10b0600e8021083d0ad615284d104b2028437d42a5813628ca14ec83d0b2e20fa139c391015107760ee857a84db054448241dd8b5e02a20e1c69f0b162ea20e0d035043106d65dd858f185906b62c5858915e505262c68589118503062f683e90a5902fe201894480af103419b40098666015a003c58f0b1229ca000c55d207a0b9417680c1000e09b400480bf01ea039c30789c305d609c410a85650ac600040a481dd03e22ecc53a81ac8293183c16340bf801209b4003860f0aca09c417580c10ac6000471281c103e229d415c80bf22ba3ffc15a808d0291002613680c1000e0bac3078271042a15942b180011e1a00248d689c301ce045415e81dd03e229d40d68a3100510026307856504e20bac2b180011c4a06d40e08a7500123ffc0e1829c84db463c003c00701821594430884e81830a94136800104e60bac5b2860f0aca0ad44e180e7169e030416342b58c1e15940008e2514ea0a72152d18f04e509b6000827305d62d9430782710ac63c348d689c304da45fc14e8e2501ce0454363856e853b07c413e86488523180c0cc428f998632cc658427385d6001c30485650002462c53a829d0be217bc148828f04e6356c033839708710a76003918b235a18242b2856300020a740e082e0853b09b414e83210f0d0a7604687dc85271a441e041d78c2a16120d6cfff035a00a40e1d09b00c6154a0d6c02703ba19a40d14149a1360f0a09ec4cd027a44c2030c65f0a590006176800080630f846e5400185ca00c4000800704e2018420b8f470aa21164717406180620004003860f04e201840a482c703ba3d1c4e181150c260aea0a4c0070c1e09c471281b5038207c40a482bd0be619b46bf4061800200c403080070c1e159413882eb058e03047a385ed0aa2045415d40618062000400382710c1e117417585630aca26c47128061034a06d40e0914306a23d1c23881f103fa052415e82b90be603ec33682f322ba201c27f8671094a12b434c81ad0a3e1c646ac86e90c42189c2ea85dd08a22b220d6c1ad03861d1c2fb85d30e6e2f120e1c5ff0bfa2ff20d6cb7902a222c20ccc359170d05263e98da9228100c681e8030817f09c471281b50386070400440318002001c2b28031029206b48c7856306920bac4da860f239e037c566827105320a141638f4703ee11c408a82bb05e606640eb80bf0da2258c3b3865b215e25dc8638d12817f02fc34541d7936a2b3434e8797160d06662d881991ba62aba0d6c0f50291066666d8d171a7905260188001000e09c41758299050a38940da81c30382450c3078f4708ba07c40fe82bd057219b46d4800906922b8c061844d02a20b14016880a8063052414a8001000e0be4000800702920bac2b2860f058e03040738030829300040038e2504e2183c0f882bd057205d418340c183ba2e52030c00705d6199c71281b5038216d403040358c763f32000d03d05d600d4786812116ee158c0cb80f50692462c2b283f7029211c40008bbd017e2ef423687550e961314385871f1bca37ca05fc5f508d900061758000812716943598312800300d407380f1239e15948c58f0d0c120fdc090811f022a0004049827105760af418081dd03ea3bc405f85390c7e0ad42534093806a03d42b1918b16ee3c342b283f7032e0d240908149000204542388609239e039c07880df050a024c0f580c10c560a4c3ec87a10f5a1e743d287b10f021ea20a4c62715362acc081cc3918be0ddc62e40c19c6208440f58ef10585024e13a85170be60ffc1a487eb13621c1c23685f50e961c7c53782a5053a41ac58040018ac6065c786856523160fdc5bb803501ea0d2409081150fd6182407380f1050a2a44049829904e20aec15e82c51dd6) (q (ReplayFast.packedGroup 6 0x407e8589021a052c6f48627003602941738ac282972df451f8bf5080211d479484c50dc61b942ed85d5029504362c485f5014637a43ad87490dca1c5c086864d084e11cc5b340fd8216157400080fd17022fe46118a430802180c7948501030103f60008d6d0216157405e851b05322cd4280817f1e1a065c23882ef02b618a40d582c5146e1a9c17384010c060d6479481650cea27bc36e826f0dd203f422941ab8a0206ac29087210dca3ca48cc889a83570a1c58981658802180c503415b800205940ad862705ce218a0bfc50102fe17f40da8a1116d6100423981aa836b06f40da8a36837b11e42fe835909663cc20dac4790a621bac0818b1282ff14045cb8a531816100430181811e5102f681e8001017a05fc2c485f5036a36fc8ef87210c42177400d86e5084e02942388f0d17f506d65be8a3f17ea274c0d48cf682ff00042c485f501461d24370874b0e3e37a478e8e4910a6177c32640bd800205fc2c880bd0dce153c1d4866b08f21404200860303571e8c0c0c6e30dca052e38f814a82ff05942ed85dd0036147439086e51e5219345fc410b801635b42ae8b0515fa162430785f503560f940858f0d08e21d3c2ed8e490e421c6c38a873909ca304c2e2410b83560f9467685890bea0604085848916021a0c11591df17ce165453c817f0ef906ae00d8de916b106061f281810d062c020c0c3e517c62f2c6df847721b63b5a0bfc5150f4d058e21185db0bba1584291415b8a0217d428e91df0e421774870414b8bea14742908629050e1792086c5df1c91028e2ed85dd0036028c32640eb88f203ac3cd81018bba1e4439040eb8bea374c145842281a318842cd81c4801735b4005865b0aba0ccc2c485f50a3603ac00d8b450e9619541ce8b3f19222d7a01ecd670f89002e01e80d107ee35b4000851b0c5216242c7869b0b6a2e845a6847900163c3417384890aba174c5d2835f0369002e2c4858f169a35b45d084790a362ef400085b50c520d2414c85930aba06d428085fd0a621bac0818ba5021612240868daf0016385c0de81b3152a058c1b18e630d09002e0d581a7050e281c202840700160402081c479080212cc7a540d18c1e0fdc28d8d6d06920344786819708e212242ae8b770296040c0fb817e81a335b42ae903d07ee146c1a480d10302056c78e41818c42006c0c08c5e82b700042fa87490dc21d2c32a86d50e3e37a4676851d09fe177c0ec8b6903b610ac145815a83b72e741d68b5883b314742ef84ff084e17845ac83ad17bd03461fb851b06920594310801b18be034461441658bea1d2c3a4871f0dc21e6c5c78c071e522f8201ec03d1e8d056e7a08a3e807b35b401e84890a36056c0cb861503be11c43d68b7703ee03ac0b2415b8912183c0ef81d908e2146c3d680010bea07dc0ad865b066614040ed801b1ab21d243aa86e11dca094c0d485110012280a129c99f133a44844cd41db984e0cc41978ba3055228520adc25303b609e422e815a857f384c70a837714d9076e1298eeb02b6076c3dc42538bea006c8ef89a510aa28320adc3f70a360d242fa810323be1d2c262871f14520afc4df403d891200f428d819708e235b41a4855d16ee05fc0758b770a36065c30a83f706921eb40ad417f86021854033806902361fb48cb82bd0cf602a451c832682cb146c0cb83f70692056e081814b8bea477c2628be10e9e2f5201ec4891ada00f400084710a360d243d685f50c3a15740a581211156048c08d82b70fda465c15e82f304d60b7c0b2800302fe21243cd91df0e42188431386cf0add052e6b6855d0c3a000428d87ad029608040d2815b0666059428082f31ab23cbc292415b9a921b242388f1d0c4213b20a5cd6d0c3a09f42ae8001007a146c3d687f91a9607ec0a582791e5e0af457182f3022a056c0b2c1650c42006c2c290d682cb0ccc280865b0bea146c1d1874b1ab21d9c38f90af0c2616140d489b882b7146c1a4805108ba0fdc0ad81030035056e28d83490bea3c743b191df0a3e058c43d88490fae3b84001414b9a961fe4129827d000211c428d87ad060e050c15b81150232052c32d83330a4a15b4280871f0caa35642e3859b0c262c54583828b0f2d052e28d83490006030a01ecd6d02b6019c090803d0246046c28d87ad09120adc0b28171232e1fb400085f50c3a1574135827d057a052c7a4827b094619a41c38ad90e9630843b187550e52196c1998ee51cde191a0adc51b0f5a35b40ad8201034a12242ae84c106663f4c38f82e90adb17d43a585258c42189c2c2869e898311c4174817f8a4a1c843678f1d0c42189c2b78b3682b7352c0fd861d0aba056c0bf914082b70ba413e815b1a960c1c0a582b7022a04642b6816482b71ef46b68d4b0f62094c28d87ad000217d417489b7060e0adc15c811504f608440ad867b0f76196c68280eb15b21b442608ec48f7b2d5412f47bb84be2d5468287b995b21d8e2fa8c2119da1d8a0adc51b0692056c02843338a360ccc5a447b1a2923d4418342738b4e09cc2bb47638ec6191e4fe81a913ca191c4f347af99da3c748ef89fd035227823d6c56513611eae2fa8f708c8f27844ea8df5138d06861c881a0890f1c6c2438647057d1ea62c888ba8a631c6c36f8427085a177c29847a58b2a1afa3d0c51b104d1e763b29005016e0f123c8c6e50c99) (ReplayFast.packedGroup 6 0x99c6aa8c31058e1d0c3d684ff072e2d94523915b222e020a163cad70c4e37c45ba9041176a22bc19480828583180c1ac8bdb0f3e3cc46e086f1065234a41ee854d1e5630c215ac60306b210042578dff0f3e3cc45da86eb0dda0ca437e8711092d0a262b180050aba3c342388b211656002c5868aff032e0f9430783590c06370425691450b2a26442c6874f0b8a176c8d442538ac6094a143c59b0bfa188457e85f7207e1d2c32a82430b8d09ae2fb85f9140909762728f7b21b103f631080fd10ae1d5a12ac62101fa2a143ab4253a07a00146b68b21000a2b9c2b280050aba2cbc00282530b1a277c4de89d91ade2712129c00504a6002c12a8621166109561f28757166212cc586425388f241c2127c587132a163459c422b8bf22352105c0510d8506ae45881ab149507862fb85f9144227f45128a2d145200f4502414d8be205320ecc5f703b1077e12e8aaf17861d620ecc5f90bb107163078347085e0cfc39641b58b3630ca0d5c0e117b9002e2fb85f9144d0016002800b0ef100168c780048303253c0d5896c82031b1c49c8835126e23dc3628942800b0014175810082c7065c577410384e21e2a080c00b1ada058c2ac903d02022bf44ac894711a624842808603080242dc19881808203002c4828d6d02c6156481e860f0c3e11c4080800b0206244c02b890a82070cc408188d111b606f446b4103866214c4392810312a225ac1ac86030a021afc127853a82070cc429886eb1226040c4854163a07a35b4002800b03b2058c49d89471242257419890b70b121b8c370819d8e3e138a0b1c00b0a3604040ce8163032e06d446c894f216e06ac36e896d0d5a16b48ec82e71e6e080c1058900836b146c0e2819682c706740b18929038a25c20d3c589014600820b1c19d02c6245a0cec47308f2247a0b1c1b512090406005890881d7028c8204021a082177c43f400d8bfa17fc4a5400581d6146c0ce8f0d05ca11c40cb8d6d00160014006855915fa23ec010895c801b40f46b681a70a36159c78682e5207a35b4138860f034a389408a82bd08323bac006822a800b03ac28d819d1e1a0b94238827103ae065c81e8d6d05da183c2fa81df02c6156400282530bea2c140808a92800b1af44d8850f1f0216b4002877d09a1058e28d800b0ace002c307851b032e3c3423881630b22002c16341638bea3dfc12a833102c6163c13581e1138e015c4f041e18b4a0782135c9b300ae26ba12ac9bb137e270408685a5135a07868a282550569077e075851b033a3c34172847104e2075c0cb903d1ada0bb4307800b0bea069471282f901ce173408a8121057a3bac0ef855923b207842a3854b04b61af426f91451596078c152874f0d4232b44cb41df8c1e0af47758f0d08e2146c0cb800b0ace106400682890b2223fc2628908833b35b4307800b0c3e11c40ce40eb8016183c1358d6d03be156481e828701d50a264c5899300ae2632143c51b032e187c23882890b220b1a075c0eb034f263c2c882c081d70a1c07585911316264c4cc81a7131903ae16f833119ee27d40758b0e85bf2c1c34e8b00833b24143d4819c858f242467b890a83bf002c30781df0c3d0b065728afd19ee2c2a0efc47103be17d44848163055324241988904851322fc462805711790a1e00d89891c322ba2137c621096d067648c819d121109ae00587a084bb17f42ff8bc684a70cc40b1422b9276256c4a381ab1241077e2c48591118d0776307825d056d076e258895083b3002c83b4199835206620e2c15b0662028a085c603021506d6310815a834f0cc40de40098bea002202bc33100ad043619787b319f10086313815a8017463c81e856500161574050807300e2146c0108cb508f635b46a6857b05820b1c13540218016025c050856507f61574039806d0042003c000851b036a35b41a783bf038a04343fe87e7014a2032086c7c7034e0cc408641c59006206c199810c836b17d43c9881d104a204c3f987bf0a02189c1338671102e414c40483310369002e8c7800a836b11d40b241ab880211d4422415b8b1213120a5c58907ca13943a085c48203189c3a740bd8c4245d2005c5650015015e1ac86030f463cc437184ad0e461e94320403b82021472005d03d0aba02f40058d6d0002056c0a5858900760cc400d81a716fa2d8c50484010c06015a0d3cae9034e2b8201dcafd06520e9c58081ab00362d4401d8a04835717d4307858916020f940d580fd17963c34238874f0c4e0b9c55d41ab87ca17d4307858916020d6423b803d01a2195c5838b7705de1d3c3138c6303560b9c55e41ab86c20b9c5609081072e02147848222829702f40a58d6d160905fe84083971e560214119836103b9056e6b680bd0aba056c2c4860f0002146c0bf8331032e006c0d58b7d16c628244d08b830802180c0d484f304c61eaa0d5c01b0b1217d43a5871f15d2406481481a78036146c0cb85890bea100430180d100ae284a0bfcd6d001602f42ae8afd02b60ca400089f315f22c0428085890bea146c0688b5f06b20f9401e865713162bec5838b0303522ddc84083971ab231240238780807b00f46ec4083a1021d740418f2a82b72c140a5c33115d9015e28086b28077140430185891ab200ec0d3828719de102c02b410b88020a243cb40fd8c42166c82540bda07a35b4085855d017a))) (q (q (ReplayFast.packedGroup 6 0x10c091846b057a1fb415b86950406098c17984a9011d04061f28dc0811f3c3423883f70c1e00640478101020e053649a8904820f054c68a8d4e80eb30f4194860f04fa0b9c18081431e1a11c410d80c300ea0af43f682b7024a098c179817b0e7e1fc411e8203011e040425284ad120a24d42748afd12b20b544a34101920a24d42758afd12b2254c4a383591e75023e38787110d5e1b2c166850280eb30f41948f0d08e2183c0028119005a012409982ab119e3f34256807515ca006c48d873d124d01d649a805d9226242416a890a805b113401681008033233c41688311066210441c86270b161d3a00bc60f0c3e020c17380310c1e00ac00b8083050e35b400c84190a5a072419f85bf024a0e7478040198062183c00b8083050e35b4068810700ba01d40f28019039208c4895833f0d8602748ae87df06d6450456c8917064e07841c3877f0e961b5448383af121d00660188287002e0794084852d060e006202ec66d022a046c08380310c1e00ac238801701060a1c6b680d1011e05340aa81a503920174170826317fe030c0a8818d9212247c14688cc80bb0fdc14c81d9018616c42268983005a08d4117805d0cba1aa412382c5063a038423781df12850556105852c829b19b408a811b020e00c4307802b08e2005c0688083050e35b42848b6d09720724153891701862b340a8826b15ca1ffc39e891a811f00c40f2402b8232081c0f291a6802f183c30f808305ce00c46b680d1187a081c00b812508d2364a00bc031040e35b40688f27023619b4047802b0df2012400b8b4716e100ae33681091e4e183c041828700620794015814d05c100ae61e821b000a00ac0e480c3020311344c18155031a06bc347865900b9023e018820708e235b406887d5011e07642d88acd062a0ca4080408f84aa0c64143850b002a19b40188d6d01a230f40f28cb9013a023c11b4255959a19b40418031050e35b40688f27187a0c54194860f068e107c02481e5119e08dc2d8810186661dfc08080bf208108de28482b30a72030a103c11903ca186a068c60f010600c41438d6d07463d1c068820705ce42c4296833f0b7e28c411b82550f3a049212ac60f181a3c440f29145057a0e542d9423785ce28c42968109219e0acc19183a882bb042c14782410f91042e5758adf15d22b844f885810a0a042a068c031050e183c1d180831ada081c858852d067e16fc0ae80d1024a064480282bd056e09e48ae40d18062183c04182871ada081c858833f07460b9c08d860f02ba0094858847117661f543078109046e19b48588025176616fc29680d115ca0954131825723821bfc15783a084af349457e85f70b6206941d6836305f1095612a852c846f14b47af8395060e0ae2068c66d216200945d9852d04ae034411b90d5078903461ca82630b7e0c340d283a7000a0eb406891c10dfe0abc19c80c286bf22d41af888a867311340a8833900050eb658980c313fe0a3458240d1959a21d42d880d112310e565b683950dfd095e296860f04ab426c1d440d18186034459989fb04ae2c02068c1e1075a03442c08c7b0b79034612a80d116ea0e921d6c59b1782077c12e85c31d1d0ea611d83c282bb303434c811903ca16dc15e82b704f20572103c3a30a161064294810702360454103802887470cf41a2833e873b06448ae82b686c716042de88a913fa03845eb435f913a00f445b434b9976091c3e4434786960ad419fc02903ca09f215ac50d037214b2143c0050062244212bc58116e900c681e8030836706cc11e40318aca00c20bfcb111bb22c2a06cc50921620362018c563231e00145978d6d02fe0fdc307800504ae2de45988f0d08e215745bb8b0d00620a1c60c8bd30afe0b52143c00b16560d6463181ad0e9d095e002855d056a30640e1828682ff463c04182ef000a35b42ae8b2f000a020c19f8b7916622c347868471000a020c0bf8a3d114a2f4c60c80e10802180c21486e30dba1c8c35686e90f3e12b417391451f9a2b3c2ca82f3102a095a0bfc3e5165600f459682e706b20d1c0bf832919fa2bfa1a3c3471b8212bc58b434791262afc6ea8bce867f0cfc1a382b5856a2c321a3cc1918363e84143433f961a18b415a8a3d16f622945e98c1901c211d4200859b06b210a437186dd0e46175c3f4884d09fe03fa15ac2b515cd020e8c780828667253c4b88969124e3ea48698954863b340c7d48d6a858f0c748e082c6855b142415642f9959a251c47d895310721b144af42df8a121f7a163c31507790b061f683c084a70dac76341b7882633d40db91cc8107020c12989048443088472e42538106094c00289110abe245a129c08304a646b481e890f119e0b042ab8f0d08e2183c1f289091176244c485858d1b821d3c2568627224623c2160c0051221094e0418905000a094c1608b210abe2c9a160c2531ada0b042af8557167a2cd45828289207a2c4a160c005165e156481e8b0d16620ad65958aff051328d43b685a10e61094e041890f207a35b412983e50106155c16082b50b1a0a22160c47908ee2be215acc7307ca03f448c4289931626344cc899309663702133c4b304b9094e0028911010700142b282531e1a46b481e855d0ac611c40058197051229244ee8c1d18022f6c616840106b2180c15a8c11058212b48a291231f9a165456b82f30c4e) (ReplayFast.packedGroup 6 0x8b61248e268427244446586ab1176242c3018199032d07564b388c511ae2584311885482830f04173807103720ba441180af0ba2084c2a38141094642ac345414187820ef4024807105ce06e41748823015e1744109854703aa05042a1849f05b60e2a0dcc3970f6a198c1ae857b037204fc2d383ed0ea1088e00790530ae1086e09f914d1a15084e1e0882303af02bc8a940718aca0b6410d83970446474c173838f00e2075c11682130b9e168c7c690350c12183438084d6845b0e5c1c791d3045a17441da90fc845b1aec82885f30c1216e20ebc2e904360e5c11191d305ce0e4c116809b098613241098013206a0234009834f078a18740eb422d84360e5c11191d305ce0e4c1c780710426004c81a822d0c72430a116c0a907da1744057907884470b940b0421b85ba12a4208841b04360f041e18223069d086e17382e905ba086c04688230447004c2e484a90bda1df4854421b85ba12a420885e905b20d42106c2b118d9082e28485f10bd609dc71c42078b3e0662101c8ed000227b2089c00514cd03b62638fcc80f303b41018f0d05ca023c03c8113199501e610181e11e1a0b940478e331b92080c0f080790222081a03ccf0d05ca023c101828503c238cc1058d35065619743548079124a0b1203ccf0d011e080c69a866d1bbe01e4728821b1f1a032a105cf6f10a2383410d830f1f2d044e10181e10226081e49288dc83b307647d442039e1a446c09582031ca201ac008803f243a049a101cf0d02d705ac184412b9e1a0c2463f816b0255078e30581e883c33c140f441df88c246ba0ecc59b0b32259a0ebcf0d07963c248b6913b0aca05dc5ab40e58bea16243aa40d981ca24cc19e80d905e1075625481c9a1561f4a0e2c20d05bd06e60a0839a82b718240ad85668363160489341af876a3be411683f71fca0d2488690991ce5016602c8e00834b12cc3a9873083270f2c553400b8bea002a0bfc493099d058e25786b080372bb40bf89f10bf2001400d8a55120a158c2ae8ae702c62ba42c48755031b166c3008ee50e1242bc14f8414830305e42b540f581ea44920bfc00112090576305856682b7476c83183aa82ab057c17841538166364a0a8c61105c5042e1f487ce820f0b9408485590aae0bb478682970be217bc13b918b020e3cdc87691450f6e0f548ea84571415041e7868471032e18242d688ff235a1224488810703022502084c653033d041e2fa85890e9e056c57e4103832607540008c9c81ff0fc40d885d081fb026c18140d192de36742218d9a818705ac0b68fcc80b333fc02c40c181360982047d02d1231020e154891080eb17d42fb893c80c7026c18190ce80c30d840f1853c80a3401c810864080630f342db402d804600440ea40198ae616e200bc5f50f5d001600b87790ac6005c00287d0802f40f40168557002e0bb400c402ba3820dac810840c8033005c01682eb04e20004307855f1ada00ac78684710062037c08a918f0936006415e867f207207941ff867d018210c41ae824f153e1c1c5818adf16022be457e803d160900c65bb8f0d05d6157c0008d6d0c1e09c417282970376072c295852903ca1f5c2f9827d057a2b8c360841f0646463c08d8063077a450c13680c2805700b400b802b1ada03c407386c3052a000430782710abe463c073852d0862197c15680308057463c307801704e200b414b85290be60ffc0dd81cb0fae117430f84710a56157c00082eb05ca35b4081833f005603ec336811b2136420c03183bd22860184061815107c60142030cacd00c1018e03183f680c3093c0308d1d0dd61ce403a8ae1161e05fc58940758bfe11442298a8506b21ffa030c5b1099e2abc0ef8bc318e100c648289171226243c485803d122900b600b80050002244200cc5e70831005e8c7808305de0a1c2af903d050e155c307861f01060a1c00b82b50a1a00640e28bf28033020c1438017006211c43078027056a0ca413d81b90a1a008c009821b000a47ac07c801905ce075c2f9865f02860ffc82d80d903c20184256849d011e0f047ae8f0b1a0208f481c802d108201d441c408f810a02a203ac0750036042a03ac3e509ca1c3c36f8427160615442c0874e80c316cc8a2401988e2183c194806101fe17cc1738ad907fe01d400c8afd164a41042c08b2680eb0af415d9039226e11ac0924019865201d423881090232006203acaed167a2c4c58281bd166900660f0866d15b201d400c810a80eb0ed47e4401995b20f9419480190b022c0c21386df0e1e13942568223077201441af88b30512226200cc0fd20822c1a00bc2870aae40f40418031050e35b430780d107ee005c1738f0d16ee11c40f2830104fa050c03a80190eca046c091812108320af42968263034a023c5728adf15c22bb4061828d148a0142047c0c300ff000c3c1836f00a3054c0838dd08033020c01882871ada034400b80750c1e079413e82e70602050c786847116ee01446db807f034a0fdc00c808f11e6247c48e86811199023e0a8893504620d2a03fc0830c1e3c34238803115c6098c0d283f7003206343e48935045e091c65d4051810600c41438d6d01a2005c03a860f03ca09f41738f0d08e22ddc1fb852d0972106436181e1022a014403f8261122e23fc0ae40758c1e079413e82e70602050c7868329187a14ac03a87650236)) (q (ReplayFast.packedGroup 6 0x15a06cc01b00523c34238860909f2243c48b83e502961394389865506aa17142c685810f0a244448388bb122a0bbc06c40db8b1e036a078c9f70052257a073c2bf14da0df43c440bd80e61dca021c43b0086219a04fc6030c0e23a204bcec723823b3a00ec01d221901fe15181eb1c8d01f6310818d01c901d663480bc80e322d40708be280c327ac070885a80bb3234674844b19bd01462fa822a8083061c1f987008053462c17586091e1a00a4090805105ca08c40008041020e0a5c130856704ea364c021809b04161b5a020cf0d00021824014812100a20b9412a848908e203d47808041009e025c04d809d033e14f42688595095a042c134819680a308dc0c88e248053001401440358a8a3fcc8a24029806a05ec304802900c2014413b80e7024a0a5c0ef8fec80a30144053844920f5014678684890c1201842ab80510052042401a817b0462000448288dd00ba01c417282610972045402683610dad01c6000807500e208a4315405d80c20ca40008f0d120a12242ab825501ea01741f2890e80eb0fdc1b08f0901620c4426886b70ab50186786815b032e08c4000825508e2182407a8075066e2454311874f121d00a6172806101ce03c478681150912451403e8fcd02120bb412a84710c1203d411880010a7a03f404f836102e201fc1758295120a013418d85cd026600a42ab88231b8a276a03fc0010be209d448288dd0c561a54255890f07ca242c67d8a41121901867e6803502f61824172863b024900d6176823100360954786848908e218241188001000a0424109807f006a0b9413080f1023e039c12b84ad0376165403e83d9042e0fec1fb906500c205841758a31042a09a4014869313b506ee00282e5033d00d614a8f0d0912182401a855700a214a40e581bb00fe084c0028109046200040f982e51e1a12241188609024a085c12b8229209e018413b87d6806b01fc1098295006909a6488814b121d095e7868489046218248a2853d00fa0d8410b4035846200042b380050c120b9412b812504d200d212bcf0d000a0424118800104ae07ca134c001024a288c11441f38232116c026407f84263c340028255091203d411880010246048417282611e023f540208097013602740cf824900fa042c175876506b6050c31b807f0ee215d46fc410b9e1a12240cf807d046218242ab8529021607cc36b42618462000414b81070bde14b42b3421386523c3412a848908e203d4000821307ca2bf41728a99128e098431384010b1a4102130c00105d62302109c00101ea3c342448255065211c41758213117a230445f84eb1e7e3ca2109c58d121e242427582130e1d095e2a2819e84ab08c4000891682b708c40008f0d0ace12242d6815a849f238419888e6809b1fac02687c882130004172810884931824437423784e2046c15e42319e1a123c11842358b96067a118c0010ab2157c78684710c1212248c580579216015c487407180e21f220aec15d1dc50076011801d15ba3ef20ccc5910331088e51c839e837b3afc2258dba8327064c8574057920a242404189111226015c0de8918843706e42b3420d8bea0832095c12b18f906de1a081b683bf05dc0ef42138bee10920f9c02703e508362c18b9a840f16045e4404f809e32920f1c3cd19c9075e81e81d58922463c27e84f709323bf45ab801102ee043a0e1c55f003506e62d682d7033d064e28085890b361d9c3b4876b0e361c7432a8dbf0fd20dbc2e241619e5602c484041518d36070a0a0cfa903b221da09fcdbf0e323b9417b90ae81eb123c07a41318b320692095c00d0261037612584351cee117a06dc3df076641fc67c4081891a13da038c1150fd601360028fc2801b003417382e50aca157c0e7400d8abe0b9403881b90aca04fc1c981610942474c006804d04f209a415880db041901360b091d303c615643ba4045919222e40d488e6801b0b9c2b2800d05ca209a006c005001a088c1f6800d00e206e409f82e502c20e4c250838f070e15940228e6d05c60a0473685950ab216e4263810f0f8223ac1a988e6808b01141e28071037204fc17281610726128400691d3071e088c2e880c9009a3f5c05480b9010218f416985f3025610cc2ac8f2d17d1020660782e2809b17442b282e7009a446c12c404d808a0f142e880c9001a01c40dc813f05ca05841c984a105d2088c17181510502013404080b922c102062f583c50ba20324040861f024a13bc0c4408188c6043c21c8192808b003403881b9027e0b940b0839309420b9c17483b71156050406e80450ba202bc428909d00220752022c2e705d222ac1118e6d05c605441408081008a075608784bd032731bc1144141827e0edc03881b905ca05841c984a1071e088c13c826905fa0bec0eb8081015e144c30c87d70a7e174206ec2e700e206e417488ab027e00341728161028202bc42880dd024a22ac1c984a1031213bc8b9812c828301c40dc813f076e00341728161072612841c782230ba239b40a880810151003603881b90aca04fc1728161072612840bc826923a60b8c2f5909f05ce13240bb883b1232156441388bb0f822604489800d11be23ac47188e7040e232209fc071044605040ea83f5027e086c0c984a683ab0fb40a0c2e700e206e417482e50782208c05781410ba216a43378595077a0ca42b2821303a9) (ReplayFast.packedGroup 6 0xf747ae8005001e15640fc85c90b9e3f5477e8013007e010c0f387650abe002400d803b06b2011423b8475117a2bf41f8857501b5011672382411d1100ee4b088c5127e0cc423a8d3a80130f747ae8005001e15640fc85c91dfa004c01f80430abe00ec1f88009207a2c3a004c55f008a002481e8948801300347288951125a18840044045a07a24da01dc01b207a22fc49b8949128e164401d40438eca11c4091811b091e1224248855f03ce006c006804500c6010c1ac80ec8087006c7258eb51b720c941518042808b006c006891904a20112032c7fb0896110c6c84063961e25ac0d289588087093c6fb8d7500f634e2007c005001a15642e78efd0026003c01f81e505ce40f4031804300c901b600d82f508da361c3fb898480cb0034002830500363d742af83dd1232023c02283f10aea09a41208e2a808b0114487406380360f742488919121e023c022c10b01d90036002800d05d20112006c06d000a0114032800d00c6462c2af8565122222ec417890f00ee241a036c5590aca244a032c5590aca244c2af80650b4a00a42ca801b00c6159481e86ab104e0634148891080cb00143048045042a0bfc8c5864100ca028481d84d080cb182432080630aca0014022821505fe462c81e82a504b21bea031c00505ce0112026c23f04590116304903d231601140cf85ab0492351c01485590abe46b403681090386018c2b2801b16ee01ac2e4804d00520192036c60901250196842834e808b182430f80451e6e32dc083860901c609d2022c48f00da157c014918b0ab2182410f8085018619bc2b281cf03d2041c071808901520d245bb801b0382172403280e7008a015c3158197235e034c255406583d201940e480870945041e10f80850186041c26684a681871824014857d0445022665b8214810b074c04240878c7e015a042c06d0abe00a42b281cf0ab207a482181c105e202140618107027607248c28087078902162b2830300ad01b603680290c12070410f80e30abe15640e990430aca067c0f485cb011202a429e80850582305c11e91d31cae06543a6408985de182404d80c310fa041c6a384cd027a129404490050431022611e8089039108660148db70249074e2e4819e80db157c0cf8565043e00a403681d31cae088c10c810705de050a10ccffd0aca462c02b8197094d01b62b281c10c12038c10c806d0eca015c07e80a90186351c09282ef08fd086611a823c8383070410ac56500ad070610f86090382104410a82190026106c2af819f051e08cc1a785c907890a3e10f86090382105c8c5819f032e400c20d8223094d09d607e80a8843f182467884cd06060c4a0e6ce031a46087c70340db84ea3a0203bc07700360cbc06d41b5836a0732146c411014902f605e8da08513128c052428799360292141c32d00350a0623a801a84fb0f7c00d427b9dae006a13cc5410a9217ca06ec01b2316124435187010e56199c06e42759c26089469c4271992e1254669424b8496006a0c9c01b059e092a084c013002200540848283100106360028a591216063458980ed2316158c58a801b0aba2c3458782f7032503b658580ed161a158c48540ed831a2c4c485800514b203b401e91ad04e103b60c68b131216001452c80ed04e32c5403e855d161d09b6262801a81db063458980ed003506362b2890a8213004c00a851881cb0f8400d40a5814a159448640a5921a02942b18b1702122c7431080e50aba063458c40a5814a158c58b40bd9a3e02f2135c5170046004c68f873505e109a61a485751cf109861bd801a84af0de400d425586fe006a11bc381003508c61be801a84570ddc00d421b82f20c2210bc3310035084e1508f34841716fc3c741f3817206220efca8b0b362a220dac1b50b3e165c61a41cd9856227c61641b5836a30c20e5c5f70962072a00dc3890035072e201861682e705cc4fb414f90b203844f4403b866211e401d8020820316ec2578101003500ce31284af00661e5c0a7901280ab01543d141c58e4a14ea0e1c32103d506ee32283d90c85066635e86d0821b1e643ca410b88ee192200cc6a5003100f6002890915be00f42b18afe807b242401e855d160100f68a38b05007a2c1c484800113e6295c40781930352361c173898a807b451c582918b1e1a182457e802913e631cc238800514ae24242ae82650ac640f45808adf15fe2be4086803d0a0216245788b030ce21d3c57d862715260b9c4c5810b0b2a1f6c79b419787b218fc0e6417380362914168417195422cf20b0d1050399056e0148d40829717d42fb8a768293173c12d41339c3e0a2c6be410b8c060662083c17102e63f3201dc3310bb618a401d40ed866216242fa860908f2028c3a740a5963a041c48680ed15f62c7c786855d163202942448b088213001452d4107a35a2c7a076cb1f0386065a06cc21f044a380a05fc5b10b6e07141854057817e3d542af8f0d08e218248c591ad0912015a05fcf370b2a3f342568f0d08e200148c5890f0036245c1f284e50e2619542e280bf066e086c0a440bf9e1a11c47e684ad1e6e16548d684892316243c00d891707ca1394389865519461c3c36f80d920f613440bb82a51e2218242ab886d091211c448480bf084e10a419480df120e47943ee40d989f246b4786860901da3f3479b8471095a165406c855f1eaa)))) (q (q (ReplayFast.packedGroup 6 0x13c0468f8505da014a014c007006601e400880a706d6000402680c102420454017816902ee03d406982e5009e00a47c6901d031e02342af82df122e16dc03d8143032a3a82046c36b0002159c062857480230304003807901ea013406982e501f600cc02780290002043c06591af00460044012802f06d20bac17681d10242157c08c8053012a023402f809d168e2d541de8f25020a14a42bc40538066013c01480011a1e014c41b8843012220d2060c0f5009a030408780cb1f7a14ac01740c180f20c5400080f5009a034c019804f0136029c0bb80c10abe0d240788d45018903c607a8349009e00041da82eb0212320c07840c5800e00a42e885b901b6031466682491d3d0306026807901ea00cc02780010ace14ac01780df022a052c09b407980f203d402680d30066013c01480010ab2047c0bb816906c203040b78557031e0d240b180c51c6a090473e4163814e058a0c7c033009e00046f68e931d2e1384487416f81ea155c000808282c7036c05291830aa9047e305804d021e032c8d7801104ee00bc2f982eb0a0e0b0a03cc04d00023d84017811500f10136000804d010e058c08f8f61005d050e6678cbd0b82332203cc00103c101360b7804d0066360c00082eb1e6636641208d88809b0004019802902de050c17282eb031e01e449282a317b2047c799802f1e4a0134711418f8002013c487416f82f6058e027800101ea00cc003812501be243c0a5c14b007a3c5c0c6414b8052000448c414385da000407a8033009e050c5ec8001009e03d40a18029181a44ec6a88445126e04ec4a3414391c6239423988e080f3238c7cc88ee809f00cc0028079090a00a42488ee30c160b940038305009e14ac16781218242050c66382551d39050e0a381951995048674a8cc504ae3a42027c485000e3b8c3058491000a00a4172830501ea01e4000815d02420bac1f8804f032504861a485751d2a331412b82371d224704749407b8052000403b807b12d501e60028485005e03d42488079000206341408908820f0bd46c3846d05023cc2078d03d05ca001c0028029060a0a140bf8033018a3334707818f1f2d03160148001018a076c4a340c580020a1425784b501e100be17680f5000e0b94002802900020a5c17585f10bd609dc81e8ee30286041c062808f005d03167c681f317d100be1758001117600a40bf82970bd6187c23885ef04c617c41758007000a0b941828001050a09bc090802f1286210c477895102c6240a017c4b11bc235c46668e0f1cfa00bc11380c518b6404a083c107014a0f4489d9160828719b43bd8124824300a400082e504de0a1457e8a991072251c07885f71b5a35544ad81cd1ab624bc1c38283041100fe1b0845b17d1001e0008007001202dc802806b007e0a5c2f58ee31435001e17680f500021d94002802905ca0c14003900500d6364c009803f05d60a5c2f783c50a5a0844047857517a222ea003d03d000d014e002802905ca0c14000836d1a1e20e2003c0b30052000400381d7168d001e00380b301ea000400284fb00a6048409bcafd00f20a044a34121800a00a417283050002093a085c059128d014e059800709f6027404d80010eca001401482e5060a049c336810f004a09dc1b282eb052e0d6c2ab877704b2343c43840078166000404d80f505ca00a430e812109222d1c0038137052e0bac0c880530216050c0498fed06b5014e0148491168e04840028001023602cc07a876505ca0c140294137892204840028001023603d43b2802905ca0c142f8864b213e014e0198d0f026e35440298837106a20e4421844b012104de0028001105500ce172800500520004047400780522d1c00280010236187423880b30eca027404d82e5060a05bc78d813706d63fec2f8864b0aae15641df80ed04e6052c134836d1b0e261417a8733000e00ca139c3bf000a00a41728305000235443398495011e15d46ed42699a1e216212fc5591ca20daa0ddc53d060606ea10ac30504290966786824f811e1372039cec31d9e095c673406f80de01ca11cd05704720a4a124c22b1d4d091e07181c8847f11646f54213842618d211ac7a3235609ea119c0e30d0908b630185bb0c5a166c342838701c622b425a870284470504227422187fe0a2210fc13b104106ee40c81bb02fd0876241803c8433038c1de416782ce051210ac08f0429005e00b8ced0c422cea10ac4dd121d072e2fe8501039507e648c84b1121d01ce039810683cf079c27b40d981b213d20f3c553024503360668144802b208c00a83171f9d07960448288834b04f40d241d9a23644141fd41d3851a10da0e6c0e322b6041c144802323290726146828881b7038c08440a18b5e036c05086b480370e0c00d41c3870a006a0e0c3570035067e1b7801a832f0dd400d419586e6006a0a3c371003505061ac801a827b11dc00d413b88f2006a091c49309b1042e2498146814b12940524109894e0292083c4a9014903b625580a481cf0e3c05240e3872e029206dc3990149036625f80a48187130c05240a189960292049c41d0149022620b80a480f3000403c4087800a0782042c00d04bd0136123804c80f714bc0a040778c5a0762031ccab04e5010e1f2801a8077073401d8d2b043a34c201dc0d9044100261ee8f5d000a15640fc85c91dfa004c01f80430876) (q (ReplayFast.packedGroup 6 0x245c021890e802f005c05d80b30496007c2958cf5030e157c24180bb0166092c7868001013a44ec03981f903a60a1c0e481571356083c16f407380e602b4670819719d102b611b822b1d8d007e00b80bb0166092c7868001015a02e404e80270046004c2b3834d14a217442dc857301c6007c892404b895e2d8200fc09b013a120c091811102be187c0a285eb0c1e0c24171808f01d5005e05d80b3049602b405c80270046007c009860b0aae1f2c33c8011086e178c02581548003042c8d680bb0166009c04e810b09060d9412580130aba158c1a680b9015a008c00f8f4702de06cc0c38001016602ec2b1856516aa092c19480ad0c3e00842f38579154a0f041c3818f0086005c597418f93ee2ca42fc862116461d54385913d164905be2ae80b301723b743b7410b817602cc04e80270ac61f2c125855d06cd03ae02c818c81470c141b6810a8107361c10b898480a700f410b828315e5014610b858901d500860b78471091e1224248803d031a00840288083121e2c8c2b18235042e2c82028c16f091200840298b77091e00f40c6840108e201440028011122e27fc5328b350ac609943038141165e318c2808217140d020e029816f091200845bb848f007a06340088c7308e200140418143046a028c10b8a5e82872cac10b81a6814710040a082350202318c1948217050627e45798265011a0864596408380a605bc244802116ee123c01e818d080200446398471000a158c48988cb11ba050411a810104ca318c1948283011a241c10c891480a700840b7848f007a12240c6840108e201440a18083031e028c029418f800a29940a58b3c814700140a5826714c1020e010816f091206340a18491032100860b7848f007a12240c68401092211c40108083014615744874083807a00142ab855d01062444831884723b22452051c18d000a028c200814b0aba2462010c0050042028e2ae88dc8043155c0518c4f02de155c247803d08e201442ae89170106008448840a382de12240c68607091e00f4200849100a20014008829f05460a6c0c7855d1196245c48780831222028c42a820d117606e448a418f82de12240c68491091e00f42ae818e81232cc40488b20831f2464048890e82df3c14728818f02de3c340288005031a064c760814114c206540cd85b71da1066e2ce8b34832b00148828ea5153a0a8414f8dbd1caa034c0cd8edd05c5064e810900706d63b44767910503dd063e0c7816f18d63c340288b37167a158c5988193031a0504760831500ea3adc10b803c8327120c01e821700431624010418f82de3c3400288dd010e3954151829f1b7a31fc752416f82de182c2ae8ee3121e04f409d821d031905be7868051000a05bc2418485007a04ec594890f164e2974591856302e701f4590416f831a04f4140803d00ea063c0b9816f0323158c487416f9e1a00142b186a309021cac46e80cb02de36ca0c7c18d050200f409e800504ae05042238b231dc61c0439585e90db210dc08e8c8a82e70634140803d00ea3c3402880050022318463181630d461cac25686d91b6605bc5328a6114ce28ac52f416f800a0a8410d8e9a82c704f44fb8b2716422ca452e8b230d0e18042cd82650a0210fc3a1415b82ba243a028c005002200342af8559207a06340a185651226232c48888dd1232014404f850102820994310815b027a0a04487803d0e02120403a81111b66110415187450389056e0c6891302823b0418a807501063ada0a1c00508e2123c248803d0802050c52f8b311642052e06084b30e19050e20082170f461b8c36e86cd04f604de0028b371646030453040c7818e0f1208fc1b5042e2aba026c0a7013a0f2c02640ff8a12155c2af8da1081e00c427a407589060c5418f40538ac62462020c07500a6047c241848b07e21cac8a784ad0aca37ac209855900f6415c2af804115ba04dc2e88595047e18c44fe876701fe235209bc3f120ae172c11c826b104604ac178411f823e232a098c48b095a12d427a81c9048e445208fc483031a120c029855d00f601d424581b713fe27ec4fc859b0282162428085370d0e1c74256873b21e5041624584f5035e0722029c07513ee232c08f8565027a12cc4ff804300a60694272813113f6165438789fd0d1a1bf4082411f89060632082c3871142038a078c4830cce075203ac8cb01e2122c2b285631dc617a421a832900e903d650c80e5149901d603a89fb0d2e27e431082c881e301d4241848f0aca00140b983f70c5a27dc310818d096604f432484e51d9e31a438790071d8211b436882e709a901d62ae85570ab21a5c3058483091e3b8c4fb83f702e6234409e8074818b085c02a40c18dd23b942598212814312cc1114095993e245a001c0030f06065422640478142011a046c6050b2e14140a0874280f717f42ff8b0e80f3010c133405380860972027c4b50962225a026c78d0391011e4e683f6806700cc66c8ce7033e3382019c033046208ac75940339d720654761402f808603944974029990e0a846634011800a40f40ad807901ea013406980fb0066001c0608011014e05a41b58121022a00bc01482ed00a6011c11d805e805301e400880a706d60304003803300523314749822b1d2100a60148079000e00cc00880a706d6000402680c10242045401781c702d205dc07a80d301f6) (ReplayFast.packedGroup 6 0xc400d848300d6074c094817f03ee063449284431aa101ae0778c0c80cb00040138129014e158c76985eb003a03bc01c8007028a013201ccf0d000244142b1855d0aca0b8c1738edd015604ba018c00500361574241810314c1006e2ae8075090600042b185651e1a006c01883dd046e00140c6910501763b4c0f185e9086e047404d825119c500a66c581f7005100c600d855d00ea120c00085630aca3c340108f0b00620a6488280271b1607dc0f5802904aa063402c80bb05420fac7f28daa806300142b28a65000a0004010804d079a1594785855d00ea120c2b18f0d022600c453e8b2b096a077c7654031800a0004010804d09061574530818d096a28aa00dcf0d0aba01d40028001004e441474e801b01de04a40fb80a280373c3400291051d3a30340f182511d9100062b1855d0aca3c3400880050062006c0138001030a060c7718aa90bd217ac2f39189086a03a40378483031a047401380750246051435186b907ba06bc1dd868500d6036401c806500e21f946e14071889612546c04039812e12546f140018aba006c03a8483006200142b28f0d0022439c89d802100723b1c000805d80960632000c28d050e072479e80f700023eca01cc02700ea120c1158103031a02a402e811d03fa074c0258132804f120c04c401ba07a00c400285630aba1594786801106d600e4038802707ba439c7858fc703063b8c2f485e7031a00f40a0806100fe085c758801b035e1b2440f828880ff077c5448a8b1d9208b42d840619b6a0a841848e9c804f01c40088f0d0aca15742b18005006200e41b58027020636d403f80111e1a15942ae8563000a01c40108103006200e41b580f3030a03ac01e811d03fe0184070410382820632030cd7918ca3a2403085c304d9038653f820310ba05040708d7881e744ec0798a7f151e2a0c07ac14109663b1a079c04315fa29ec0628a8080e300c42b1855d1e1a2c3c595803d042e100403887a3026e1b72054c9f700862932038c55d161e004478685650ac6001401e8b2b042e00c401c836b030a060c5548071004203ac08e81fd01e6410c05440f3869203d46bb828b1c2d03ae00881290416092a038c185002215942ae8563007a1004595821700620f7478588050d92070c02d81290b7e1e3c6d78ebb0896006a01cc36b022e04440b491af01a6043c00e824b07ba439c7858185014a00e46bb818d1d623aec0a084b500e2293a01cc18d007a085c01c8141165500e604b8d79096a06aa018c0050ac615742b28f0d006205a401c843d050202ec36d803c806300142b1855d0aca3c340188039087a0a0401e80bb03063b8c55486a30bd2048c037c06f015102ee09e80b5165100e60c68483090a00e405a813b007902d65938a5d02e62c8a01ccb2902762c1a018c56521ce12140c680390aca439c77185e70bd617a42ae848506d6060c0c280bb1f8e3c2c00285631e1a0044140803d231203a421a833b155a041408e81af07760514018868501b202d40b581fb0ad60b8c02c8d8b0346043407940d983e23b740fa8309047a193c0aa40b58ac6080406880ab048900e62b290e71dc617a42428039023a46240c680b3850200f201cc257028e15948738ee30bd2060c05d8f0b007218bc66c80a50f1a09c201cc12904ae15948738fc7074e060c0c2848509b63c2c05d80050ac615747868011003a06bc1dd8dc7006207242108145007232646478447237205f423e403984ae051c2b1855d0aca110c587847d03821bd437986d30cea1c1425d80b30ad600e2055c22f015500e601c8ca119120a8c7b640b3961e07c476e81f518f208f44e2897f027e2722013c02706ce004a055c2cb0205028e1268e4680d706f476640378166187c2b181531e02313200cce511e8e00441b480250b7e04b2009c0190f9614ac00980190f962fcc035800105ce42742b1855f04b6028c1d3851b03d2062c13f85b1123201dc3308e8d006e3882051c03d050239440c6406b80d6006204dc0ab013608dc0cb8cc680d71f2c00080130ac601ac05140ab99923a6c12b8ea481470c1401080a3046e065c0478cc681470c14047809b999608ac74e40198002004c125806b1e02158c0fb801904fe0c1407c8e5100d90066125802103ee15940ff85b1002e00646d38ebd1d6238fc29a8b34803316c40cb8e811d6a1704557828102762ec4242818c802f16c40cf8261023e3b22003c16701b100060518559013a005c05a80b70aca3d1c0f4800d0abe02ac00380010136394430f85e90bd6179c0758701086a135c7f28a510ba200640d181cf05ce0852075c0170146156404e80b70002008c04d8f471ca2043c093800d2236009c1b3855f0f0e053408540a3800a026c00080a301d6053409380231ca2043a0a6c023002e004c003833481473c3404d830301d6005c05b809d004e028c2b1855d0f0e39441b3810b80da03e607c8e9d1d4a067c74a40f981f23a6c0a38e9281f309840cb8e908147005c00980eb016e001c000809d0136009c011903d0c3e0d94087860b024e03e410284d7014503ae00b80ab016e03ac8b8800109fa01a40a6802081473c348ae81dd04b2028a075c01700d23c1a00bc005002d02e63128a9d0592261200bc09b1ca242fc000c027013a000472883648003061c05d80b30496005c3e5855f000202ec056c021003f))) (q (q (ReplayFast.packedGroup 6 0x2747288001031a3c14047800f1f3e157c48885cf005201d418a803d0502085c74a40298136364c07c400f9e1a00040479105014e39440c68013001e0f341eb83d907a6008402c80d3235e03b425a8eab032e3a7a007cf0d0002023c05380131ca23c1403d802f0ba2003c1f78029217d00be7868001011e441404e80131ca23c1403d8917005e0574018802101ca241c72884fd058e00dc04d4031814e02741ee878d040e03fc48a402f9ca200040c68013121e007c09e84b300423c24755402980263944000818d121e12cc053809d02f60624860803d08e63e2a00ec3610159006686a80ac802700047868918800f00bc1fb8020800300147288013004200042ae85651e1a063401481d906c245b40038b23166e298409e84b31d560a7c72d81f7217d001e00980210aca00a41b0818d0aba470400c85631e1a00440a080310c42166c00e80b707f60f347648c67000d00c67868029002600842b2836122da06342ae91c11652299c09e809700c2012c06991af014900a60c680190026008400085630aba3c34008861f0bd2179c2fd803109ee05e40bb80c30c4a102401c80291662299c50085890a0209943488329042e10d401e4039895a006400980210ac615742b28f0d166e29840d88b330fbe103c76e81af124a10d40594031831a157400085631e1a00c407d8dcf0db61bdc0ff803d1f7a0a042008039166e2cac8bc8737042e090c7424039831a00c436d803d0502004c01080011b9e3f54065861f0bf6179c2ae91c10032158c7868011028200a46bc8e1b05162802018c18d007205040184039803a07dc0098021016e187c2fd85e7003200042ae85651e1a2cdc530917903622ccc01c910507963542018c01d03ee004c01080b70c3e17ec2f3818d0aba470400c80010ac61594786801100522cc45338a010bea09940188039220a362a01cc3f903ce08ca018c5b11676188c2cb808d1d9211046dc4029a2f228ac1fe81b1035a2cb41f5822c803b000485f40199e1a159459e8a650c0200444ff82650ac62cbc2ae8b350026008400c801d03b22c9c01484830c1a00f409d821703961f8474a8089095a134c2324029964e0d840ec8b3d166a47040c6916d028212cc74f401d803215942ae8a65166a004c01080011e1a12148e0818d028213dc24c801d00b60c1474e8029016605dc36d401d8aba159459a8011090a06340a080130042470400c89ff0ac62cbc00083cb093201a40338fd503fe0b9c174805f132e00ec0d481811c15006600885651e1a2cf4310855d166a158c59785010bea299430089ff04ca05c414f8019090a3b8c0c685e9028214ec3928745080200f424382e7132d00662b28f0d167a157459a801300420d845938e51238206348b6813d01e9004e728800507ba00042b1855d0aca3c3400984fd004e005c00c8b27164201f452e4019802e009c03d83dd008606340a0813d0966006c00c8a65165e0a7c15085010a761bbc22a401ba20a0584129401981f2401c26e401387ba00042ae856509fa004c0818017966a010c59140138aca0f742b1800109fa3c342ae80050652004c01383151bfa005c00c8e9d03ea028a00ccf0d0aca15742b1800506520f7400084fd062a009c0098dfd002e03246174017802e3b247358ec709c22c8c5908b27027e297200bce8907ba368c59384e104863b1c0b08e9c802702ec0c6400782c60632000c005000215742b28f0d00260ca400385b10e8e0062003c013065200040038c0d1e1a441400d85630aba159400b83c90062047c174801d0106051c750403187ee0f1c04582e90eb9007608f82e901063ab200bc01300023c3400d85630aba159401080191896398c1c880168033006c009856300a5004e0008007181a006c2b28f0d220a158c2ae8011003200741ee8027016a09f40218af500260f3c1eb83d5212a45ac77f87cb1bae1d7c0f58be4802700040038c0d0022159400e855d0ac6006c7868027016a09f40218af507ba0064882817b002607ac01885950b620f4c7358747212a375c1e08eff040201240ac81170212119c03d83e6806318840058031095a0f44273870f212a066417481a080630f6c8b58349062e1e1c07384b100e5009e59480431679007600c8001000e006c2b28f0d02f6158c2ae80211e160f341e383c9003a2c1c59484eb0e1e1b7c4108221084d007605a84eb0e1e1b7c00e818d0f4600f200ec1e521d212c410f8577155e3b5200cc01b016640f40c640078c3e17ec2f584851e1a0004882801b014e158c2ae818d007a02cc01381850032007419487cb0692413409681eb07d6019c3c3892509ea001c34a84ad07b220a48548a871e62041c0a08569151900660c28f0d0ac6006c242818d016600f400091050062085c141801903ee045c4928a5e8033000400d85630aba006412583eb15e500c60c280271e1a15742b1801b090a0634059803d0c3e179c2f58001220a029c74a8031022e034c08780190046092c03683cd078e15dc54340319aee00446d782a1029d009e00885630036009c2428111023a187c2f585e91e1a000488280a70aba15940c280190496048478583c700da0a240668038804f3ef40c28dc6803700042ae85651e1a120c03a801b000a441401380311da617a421b8435023a01940c6846d01363c2c02c4031800a009c7868001220a) (ReplayFast.packedGroup 6 0x454069800708e200442b1800b00260054177801707ba0d8401f91af01aa3ef42f98f2d05ce00648b680db0c4a00b404180b8803306ec01740178042158c0c6801d0002124400b8603091e00f401d8027006200a200ac0090002007401b8491091e046423883f706920052009c5630012000400e80370922123c08c84710026352c6838025021e340488680158042005c0c6803d0056014c0a086031e6213846fb40138ac60024000801d002a12442478119022a003c0098229243a0062012c0010c3a002400e8037001e12442478119022a034c6a58d07235e043c68080d51f7a00842f98f2d043220640198025010a0172012c033015e3d3c00183bf009e04e48a28026803b000400484910aba009400e810e804b15740128001091e00442ab800b0c160024069802301aa035c2f99051003e143c79b83dd150e2b6448c809512290096305800f00121c9c90e80d70be600042ab848f1f7a00940ba8491023204540698c7f060600d42ae853f228a007c78482e90162000c417401f8002124405640158012007c393921d0046035c00a401f80021244004801f0c16157484f801d235d00b60c6804b22121d5c594401f801207a40008491091e046408a800f0ac6007c1148019821e3f341b08018803f008c0f540198042009c03d818d007600f200ac27903d5004e0088563005a0802007c00902360002003c0070012000400786091a8e12248d7810f01aa17cc009850f0aba0cda009c009001e18246a38001002a001c244810f235e03542f9848f1f7a462c79682e7037600bc010821902a2010c774400f8002124400a82ef00120004244848f000e005407d800f05ce004c2c4803d130a02440c64013800e0004238803d165e085c5938b3d00260632007c001091e001c00c803d165e085c0138b270002123c01e8489001203ec2388011001e006c8ee83a4803717fc20084b30a65003e000848908e210b40c686dd0802003a00cc58900862c82003c0090002046c2ab8015000e06fc004800108e2123c2448491022a243c0c6803d003e244c00d891700420404133803f0126246406a8018806f0da41b58025014e043a00cc6091fd9001e00385630002124400c40078aae00540048001006e158c28484b9022a187448b84890922046400383450cee0024114921d021e02f47e680a70b6d00de2ab80370ac607a201bc201122e160448a4015802a158c1c640159176163448b400f81822992004c0090ac60004244818d001e00dc0208039002a0004244807b00770004238802b0076005c5958217002500ee2598079028200ec597402b96462c840158a5c80831594004403b842e3cc201cc03d091e000201bc001006e12240c64037802a00042388011005200dc59b8a0116620994280848f007a100410b842702ca1b8c3708629033900de00a800f000211c4006803716462cd42478143007900de0078001091e00c6006800108e20044005803d080200ac5908b2f13f204040218265004208d4194802f165a188c046402f801a0fdc07180468057100400084710022140410b80550f4627fc37186dd0e3e1944314879a805311c45308a6714be123c006803d018a299200ac55d0011004e6c687a28013003c4878001091e12240048559122e11c42ab818d1222004c01e400980120054007801b800211c448789130912063400d801f122e008403c83611232182402b82e90a7a03f4784401b800212240c6848f007a243c006891905d2023c3324009801e000424787650036157c00480c70042243c13e89068037006c05b80ac8037364c3b2863707ee02b200ac001091e00542af8917001e00f400084710022243c00f84890042063422d84010036246430485571226286c09280df019e3f4428486e30caa07b448a401b8296237200ac00f000211c4487803d1222122410b818d0f46100436e86e900a2245c00685591232244c04f80a080271004028400f8922000600a8f051ca24704002800f002600047868011031a244c0a0801b1dc617a40148149117606340158281007a10dc21a86890db202046e68f6301a200bc69f82250ec23872017c4b502620a2402683f90abe1cba015c087008900a600a800109e2075a00dc18d122605048e0890f027a12cc043801b1d3a391c14f88dc802b3c14010800f1ca20004008818d1176244c0a08015003e243c2af813d039e24440158e1b0352232a00ac0111ca200040c689130282003c45d801300f6008477182050bd2179c00a8237050200f403a80dd0e0201040a980290abe473448b80e5120d00a60e789110352329a00ad12d040a244c0a088bb0052159c0e789110a02005448383b1007a01d402081a91c3500561028deb229e05b40c382f100c6208c00a812a805305042af891701ca43644838769239a1bb48cd803c801f001472880011e1a3c140c6800f122600a412f8141005e00f41408030805f00a430f8f0d0002004c7288f05001e097c01782ef0bd20634240843505ce07540888153060a023c02c8135013500c61738305011e3a72017c913031a0504487813d0966006c017402980023c14489800f1ca206340098f0d122e00a42cd836b02823b242b380bf005f3a74173808e8053003c7288001031a3c1478682e7060a023c1b5813d0502243c0ad803d068603c40ea8fc70135003e1738f0d220a)) (q (ReplayFast.packedGroup 2 0x3c00e85670c3a002401b8491091e046408a80d3000e00441ee8361235e043c01180d50be6149c2848917119e004c36b82e9007a00542ca91451e1202c4001829c802b171482587390c462e2c36f895b129a42e441f4013922e034c63f8919150e01ec03b808f0c65002e000861d001200740078491091e) (ReplayFast.packedGroup 1 0x280030aca0004248848f0912000c2af800d001203ec2388919007a06344878911042e006a001c0010912002c00f800b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26473 : (runProg 6 (evenMask 217) (s26473,get4 s26473 0) p26473).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 33] [60] 0 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h23 h28 h32 h46 h64 h76 h87 h94 h96 h100 h116 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s26473 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4570,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1017 u92 92),(R (R Z5351 u32 32) u96 96),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u57 Z2086 57),Z5804,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3031 57),Z7495,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z286,(R Z4993 u100 100),Z286,Z286⟩,⟨(R u121 Z1280 121),Z5488,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2269,Z6733,Z2269,Z2269⟩,⟨Z3441,Z7705,Z3441,Z3441⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R Z5112 u20 20),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨Z1598,(R (R Z5612 u32 32) u96 96),Z1598,Z1598⟩,⟨(R u57 Z2509 57),Z6896,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3738⟩,⟨⟨(R (R (R (R Z783 u8 8) u12 12) u15 15) u32 32),Z5216,(R (R (R (R Z783 u8 8) u12 12) u15 15) u32 32),(R (R (R (R Z783 u8 8) u12 12) u15 15) u32 32)⟩,⟨Z1836,(R Z5690 u100 100),Z1836,Z1836⟩,⟨(R u62 Z2774 62),Z7184,(R u62 Z2774 62),(R u62 Z2774 62)⟩,(R Z4162 u20 20)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4682,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1082,Z5373,Z1082,Z1082⟩,⟨Z2136,Z5843,Z2136,Z2136⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7563,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),Z5032,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u28 Z1347 28),(R (R Z5518 u32 32) u96 96),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2336,Z6794,Z2336,Z2336⟩,⟨Z3566,Z7781,Z3566,Z3566⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5131 u20 20) u100 100),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1701 65),(R (R Z5632 u32 32) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2584 u52 52),Z6941,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3782⟩,⟨⟨(R u65 Z856 65),(R Z5251 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1921,Z5714,Z1921,Z1921⟩,⟨(R u23 Z2843 23),Z7259,(R u23 Z2843 23),(R u23 Z2843 23)⟩,Z4332⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4918 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 (R u7 Z1135 7) 23),Z5399,(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨Z2193,Z6071,Z2193,Z2193⟩,⟨(R (R Z3258 u125 125) u128 128),Z7609,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z387,(R Z5066 u20 20),Z387,Z387⟩,⟨Z1393,Z5547,Z1393,Z1393⟩,⟨Z2430,Z6832,Z2430,Z2430⟩,⟨Z3644,Z7823,Z3644,Z3644⟩⟩,⟨⟨Z644,(R Z5154 u20 20),Z644,Z644⟩,⟨Z1755,(R Z5654 u100 100),Z1755,Z1755⟩,⟨(R u116 Z2643 116),Z7031,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3831⟩,⟨⟨Z904,Z5273,Z904,Z904⟩,⟨(R (R Z1974 u110 110) u118 118),Z5753,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2888,Z7286,Z2888,Z2888⟩,(R (R (R Z4422 u32 32) u96 96) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),(R Z4967 u100 100),(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z5438 u32 32) u96 96),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2228,Z6633,Z2228,Z2228⟩,⟨Z3359,Z7652,Z3359,Z3359⟩⟩,⟨⟨Z459,(R Z5092 u20 20),Z459,Z459⟩,⟨Z1487,(R (R (R Z5589 u32 32) u96 96) u100 100),Z1487,Z1487⟩,⟨Z2463,Z6866,Z2463,Z2463⟩,Z3710⟩,⟨⟨(R u94 Z692 94),(R Z5178 u20 20),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R (R Z1791 u3 3) u39 39),(R Z5672 u100 100),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R u116 Z2705 116),Z7092,(R u116 Z2705 116),(R u116 Z2705 116)⟩,Z3879⟩,⟨⟨Z958,Z5303,Z958,Z958⟩,⟨Z2042,Z5780,Z2042,Z2042⟩,⟨(R u57 Z2946 57),Z7367,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4474 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4580,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1048 u5 5),(R Z5356 u100 100),(R Z1048 u5 5),(R Z1048 u5 5)⟩,⟨(R u57 Z2095 57),Z5810,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 (R u121 Z3045 121) 124),Z7531,(R u124 (R u121 Z3045 121) 124),(R u124 (R u121 Z3045 121) 124)⟩⟩,⟨⟨Z292,(R Z4999 u100 100),Z292,Z292⟩,⟨(R u28 Z1291 28),Z5496,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u124 (R u76 Z2278 76) 124),Z6758,(R u124 (R u76 Z2278 76) 124),(R u124 (R u76 Z2278 76) 124)⟩,⟨Z3470,Z7714,Z3470,Z3470⟩⟩,⟨⟨(R u76 Z525 76),(R (R (R Z5117 u20 20) u32 32) u96 96),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1604 u87 87) u96 96),(R (R Z5617 u32 32) u96 96),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R u121 Z2538 121),Z6918,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3756⟩,⟨⟨(R Z808 u96 96),(R (R (R Z5235 u32 32) u96 96) u100 100),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1879,(R Z5695 u100 100),Z1879,Z1879⟩,⟨(R u62 Z2783 62),Z7218,(R u62 Z2783 62),(R u62 Z2783 62)⟩,(R Z4176 u20 20)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4905 u20 20),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1098 u30 30),Z5377,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2159 u46 46),Z5851,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u62 Z3181 62),Z7582,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z5038,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1378,(R Z5526 u100 100),Z1378,Z1378⟩,⟨(R (R Z2346 u110 110) u125 125),Z6801,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3585,Z7790,Z3585,Z3585⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z5137 u20 20) u100 100),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1712,(R (R Z5637 u32 32) u96 96),Z1712,Z1712⟩,⟨(R u116 Z2590 116),Z6974,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3789⟩,⟨⟨Z882,(R Z5255 u100 100),Z882,Z882⟩,⟨Z1925,Z5732,Z1925,Z1925⟩,⟨Z2856,Z7264,Z2856,Z2856⟩,Z4344⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4932,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 (R u7 Z1143 7) 23),Z5405,(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨Z2204,Z6375,Z2204,Z2204⟩,⟨(R Z3263 u125 125),Z7615,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u1 Z405 1),(R Z5073 u20 20),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R u28 (R (R Z1420 u12 12) u20 20) 28) u32 32) u60 60),Z5558,(R (R (R u28 (R (R Z1420 u12 12) u20 20) 28) u32 32) u60 60),(R (R (R u28 (R (R Z1420 u12 12) u20 20) 28) u32 32) u60 60)⟩,⟨Z2440,Z6851,Z2440,Z2440⟩,⟨Z3653,Z7829,Z3653,Z3653⟩⟩,⟨⟨Z650,(R Z5159 u20 20),Z650,Z650⟩,⟨(R Z1759 u100 100),(R Z5658 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2648 116),Z7059,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3839⟩,⟨⟨Z909,Z5282,Z909,Z909⟩,⟨(R u71 Z2010 71),Z5757,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u116 Z2910 116),Z7294,(R u116 Z2910 116),(R u116 Z2910 116)⟩,(R (R Z4434 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z4980 u32 32) u96 96),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u57 Z1244 57),(R Z5444 u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2238,Z6673,Z2238,Z2238⟩,⟨Z3376,Z7660,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z470 76),(R Z5097 u20 20),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R (R (R Z5593 u32 32) u96 96) u100 100),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R Z2479 u64 64),Z6878,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3716⟩,⟨⟨(R u71 Z736 71),(R Z5184 u20 20),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1815 u100 100),(R Z5676 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2735,Z7113,Z2735,Z2735⟩,Z3883⟩,⟨⟨(R Z968 u87 87),(R (R Z5314 u32 32) u96 96),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5787,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u121 Z2956 121),Z7417,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4490 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4610,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1070 u87 87),(R Z5360 u100 100),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u121 Z2115 121),Z5825,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3055 121),Z7538,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z296,Z5009,Z296,Z296⟩,⟨(R u94 Z1320 94),(R (R (R Z5509 u32 32) u96 96) u100 100),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u124 (R u76 Z2287 76) 124),Z6763,(R u124 (R u76 Z2287 76) 124),(R u124 (R u76 Z2287 76) 124)⟩,⟨Z3491,Z7769,Z3491,Z3491⟩⟩,⟨⟨(R u76 Z573 76),(R (R (R Z5121 u20 20) u32 32) u96 96),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u1 Z1666 1),(R (R Z5621 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),Z6924,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3760⟩,⟨⟨(R u65 Z840 65),(R (R Z5241 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1900,(R Z5701 u100 100),Z1900,Z1900⟩,⟨(R u62 Z2790 62),Z7223,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4262 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4909 u20 20) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1108,Z5383,Z1108,Z1108⟩,⟨Z2171,Z5857,Z2171,Z2171⟩,⟨(R Z3232 u64 64),Z7600,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z5046,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1385,(R Z5531 u100 100),Z1385,Z1385⟩,⟨Z2404,Z6812,Z2404,Z2404⟩,⟨Z3595,Z7799,Z3595,Z3595⟩⟩,⟨⟨Z609,(R Z5142 u20 20),Z609,Z609⟩,⟨Z1726,(R (R Z5642 u32 32) u96 96),Z1726,Z1726⟩,⟨Z2626,Z6985,Z2626,Z2626⟩,Z3805⟩,⟨⟨(R Z888 u20 20),Z5262,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1949 u46 46),Z5738,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2873 u87 87),Z7269,(R Z2873 u87 87),(R Z2873 u87 87)⟩,Z4352⟩⟩,⟨⟨⟨Z87,Z4944,Z87,Z87⟩,⟨(R u23 (R u7 Z1149 7) 23),Z5414,(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨Z2212,Z6457,Z2212,Z2212⟩,⟨Z3323,Z7620,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z422 65),(R Z5079 u20 20),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1472 u30 30),Z5569,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2449,Z6856,Z2449,Z2449⟩,⟨Z3661,Z7845,Z3661,Z3661⟩⟩,⟨⟨Z654,(R Z5164 u20 20),Z654,Z654⟩,⟨Z1763,(R Z5663 u100 100),Z1763,Z1763⟩,⟨Z2657,Z7068,Z2657,Z2657⟩,Z3866⟩,⟨⟨Z913,Z5292,Z913,Z913⟩,⟨(R u71 Z2018 71),Z5767,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7302,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,(R (R Z4448 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4984 u32 32) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1265 121),Z5458,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2242,Z6705,Z2242,Z2242⟩,⟨Z3415,Z7672,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z480 76),(R (R (R Z5102 u20 20) u32 32) u96 96),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R u94 Z1547 94) u96 96),(R (R Z5598 u32 32) u96 96),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2489,Z6887,Z2489,Z2489⟩,Z3722⟩,⟨⟨(R u71 Z745 71),(R Z5191 u20 20),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1820,(R Z5681 u100 100),Z1820,Z1820⟩,⟨Z2758,Z7142,Z2758,Z2758⟩,(R Z4076 u100 100)⟩,⟨⟨(R u116 Z1000 116),(R (R (R Z5340 u32 32) u96 96) u100 100),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2070,Z5795,Z2070,Z2070⟩,⟨(R u121 Z2963 121),Z7456,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4502 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4654,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1075 u87 87),Z5368,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u121 Z2125 121),Z5838,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3059 121),Z7547,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z319 71),Z5025,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1341,(R (R Z5514 u32 32) u96 96),Z1341,Z1341⟩,⟨(R Z2318 u46 46),Z6776,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3519,Z7775,Z3519,Z3519⟩⟩,⟨⟨(R u76 Z579 76),(R (R (R Z5126 u20 20) u32 32) u96 96),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u65 Z1694 65),(R (R Z5627 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2556,Z6933,Z2556,Z2556⟩,Z3775⟩,⟨⟨(R u65 Z849 65),(R (R Z5246 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1911,Z5710,Z1911,Z1911⟩,⟨Z2827,Z7239,Z2827,Z2827⟩,(R (R Z4320 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4914 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u94 Z1116 94),Z5391,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5999,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3254,Z7605,Z3254,Z3254⟩⟩,⟨⟨(R u71 Z368 71),(R Z5058 u20 20),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1389 u92 92),Z5541,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2425 u15 15) u39 39),Z6823,(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,⟨Z3620,Z7809,Z3620,Z3620⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R Z5149 u20 20),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨Z1735,(R (R Z5647 u32 32) u96 96),Z1735,Z1735⟩,⟨(R Z2635 u52 52),Z7009,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3827⟩,⟨⟨Z897,Z5267,Z897,Z897⟩,⟨Z1957,Z5743,Z1957,Z1957⟩,⟨(R Z2877 u87 87),Z7277,(R Z2877 u87 87),(R Z2877 u87 87)⟩,(R Z4376 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4953 u32 32) u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R Z5434 u32 32) u96 96),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2222,Z6585,Z2222,Z2222⟩,⟨Z3352,Z7626,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z430 65),(R Z5085 u20 20),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u94 Z1478 94),Z5583,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2453,Z6860,Z2453,Z2453⟩,Z3691⟩,⟨⟨Z680,(R Z5173 u20 20),Z680,Z680⟩,⟨Z1773,(R Z5667 u100 100),Z1773,Z1773⟩,⟨(R u124 (R u116 Z2697 116) 124),Z7075,(R u124 (R u116 Z2697 116) 124),(R u124 (R u116 Z2697 116) 124)⟩,Z3875⟩,⟨⟨Z917,Z5298,Z917,Z917⟩,⟨(R u71 Z2023 71),Z5775,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2940 57),Z7350,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4466 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R (R Z4988 u32 32) u96 96),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R u121 Z1274 121),Z5468,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2253,Z6717,Z2253,Z2253⟩,⟨Z3425,Z7697,Z3425,Z3425⟩⟩,⟨⟨Z491,(R Z5106 u20 20),Z491,Z491⟩,⟨(R (R Z1576 u15 15) u32 32),(R (R Z5608 u32 32) u96 96),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6892,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3732⟩,⟨⟨(R u71 Z751 71),Z5205,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1827,(R Z5686 u100 100),Z1827,Z1827⟩,⟨(R (R Z2767 u118 118) u125 125),Z7154,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R (R (R Z4140 u20 20) u32 32) u96 96)⟩,⟨⟨Z1008,(R (R Z5346 u32 32) u96 96),Z1008,Z1008⟩,⟨(R Z2079 u100 100),Z5799,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7463,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4572,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,(R Z5352 u100 100),Z1023,Z1023⟩,⟨(R u57 Z2089 57),Z5806,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3032 57),Z7505,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z288,(R Z4996 u100 100),Z288,Z288⟩,⟨Z1282,Z5491,Z1282,Z1282⟩,⟨(R u124 Z2271 124),Z6752,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3443,Z7707,Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R Z5114 u20 20),(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨(R (R Z1600 u87 87) u96 96),(R (R Z5613 u32 32) u96 96),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨(R u57 Z2512 57),Z6897,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3739⟩,⟨⟨(R u76 Z791 76),Z5218,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1839 u52 52),(R Z5692 u100 100),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u62 Z2777 62),Z7193,(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4166 u20 20)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4698,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1086,Z5374,Z1086,Z1086⟩,⟨Z2145,Z5844,Z2145,Z2145⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7569,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),Z5033,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u28 Z1349 28),(R Z5521 u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6795,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3569,Z7783,Z3569,Z3569⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z5132 u20 20) u100 100),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u65 Z1703 65),(R (R Z5633 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2585,Z6952,Z2585,Z2585⟩,Z3784⟩,⟨⟨Z859,(R Z5252 u100 100),Z859,Z859⟩,⟨Z1922,Z5716,Z1922,Z1922⟩,⟨Z2852,Z7260,Z2852,Z2852⟩,Z4334⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4920 u20 20),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 (R u7 Z1137 7) 23),Z5400,(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨Z2194,Z6139,Z2194,Z2194⟩,⟨(R (R Z3259 u125 125) u128 128),Z7612,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z5067 u20 20),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32),Z5552,(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32),(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32)⟩,⟨Z2431,Z6834,Z2431,Z2431⟩,⟨Z3645,Z7824,Z3645,Z3645⟩⟩,⟨⟨Z646,(R Z5156 u20 20),Z646,Z646⟩,⟨Z1756,(R Z5655 u100 100),Z1756,Z1756⟩,⟨(R u116 Z2644 116),Z7033,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3833⟩,⟨⟨Z905,Z5276,Z905,Z905⟩,⟨(R (R Z1975 u110 110) u118 118),Z5754,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2894,Z7287,Z2894,Z2894⟩,(R (R Z4428 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),Z4976,(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20)⟩,⟨Z1235,(R (R Z5439 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2233,Z6635,Z2233,Z2233⟩,⟨Z3372,Z7654,Z3372,Z3372⟩⟩,⟨⟨(R Z461 u12 12),(R Z5093 u20 20),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1499 u125 125),(R (R (R Z5590 u32 32) u96 96) u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2472,Z6868,Z2472,Z2472⟩,Z3712⟩,⟨⟨(R u94 Z695 94),(R Z5179 u20 20),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1802,(R Z5673 u100 100),Z1802,Z1802⟩,⟨(R u124 (R u116 Z2707 116) 124),Z7101,(R u124 (R u116 Z2707 116) 124),(R u124 (R u116 Z2707 116) 124)⟩,Z3880⟩,⟨⟨(R Z964 u87 87),Z5304,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z2044,Z5782,Z2044,Z2044⟩,⟨(R u57 Z2947 57),Z7379,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4478 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4594,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1056,(R Z5357 u100 100),Z1056,Z1056⟩,⟨(R u57 Z2097 57),Z5815,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u124 (R u121 Z3046 121) 124),Z7532,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨Z293,(R Z5001 u100 100),Z293,Z293⟩,⟨(R u28 Z1302 28),Z5498,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u124 Z2280 124),Z6759,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3471,Z7715,Z3471,Z3471⟩⟩,⟨⟨(R u76 Z529 76),(R (R (R Z5118 u20 20) u32 32) u96 96),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1605 u87 87),(R (R Z5618 u32 32) u96 96),(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨(R u121 Z2541 121),Z6919,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3757⟩,⟨⟨Z811,(R (R Z5237 u32 32) u96 96),Z811,Z811⟩,⟨(R (R Z1893 u5 5) u39 39),(R Z5697 u100 100),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u62 Z2786 62),Z7220,(R u62 Z2786 62),(R u62 Z2786 62)⟩,(R Z4178 u20 20)⟩⟩,⟨⟨⟨Z35,(R Z4906 u20 20),Z35,Z35⟩,⟨Z1103,Z5378,Z1103,Z1103⟩,⟨(R Z2161 u46 46),Z5853,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7597,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z5042,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1379,(R Z5527 u100 100),Z1379,Z1379⟩,⟨(R Z2347 u125 125),Z6806,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3586,Z7791,Z3586,Z3586⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z5138 u20 20),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1720,(R (R Z5638 u32 32) u96 96),Z1720,Z1720⟩,⟨(R u116 Z2602 116),Z6975,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3791⟩,⟨⟨Z884,(R Z5257 u100 100),Z884,Z884⟩,⟨Z1928,Z5733,Z1928,Z1928⟩,⟨Z2859,Z7265,Z2859,Z2859⟩,Z4346⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4933,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 (R u7 Z1145 7) 23),Z5407,(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨Z2207,Z6425,Z2207,Z2207⟩,⟨Z3317,Z7617,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5075 u20 20) u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1447,Z5562,Z1447,Z1447⟩,⟨Z2441,Z6852,Z2441,Z2441⟩,⟨Z3654,Z7831,Z3654,Z3654⟩⟩,⟨⟨Z651,(R Z5160 u20 20),Z651,Z651⟩,⟨(R Z1760 u100 100),(R Z5659 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2649 116),Z7060,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3840⟩,⟨⟨Z910,Z5286,Z910,Z910⟩,⟨(R u71 Z2012 71),Z5760,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u116 Z2911 116),Z7298,(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R (R Z4440 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4981 u32 32) u96 96),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u57 Z1245 57),(R Z5449 u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2239,Z6675,Z2239,Z2239⟩,⟨Z3378,Z7661,Z3378,Z3378⟩⟩,⟨⟨Z476,(R Z5098 u20 20),Z476,Z476⟩,⟨(R u126 (R u94 Z1544 94) 126),(R (R (R Z5594 u32 32) u96 96) u100 100),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6884,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3718⟩,⟨⟨(R u71 Z739 71),(R Z5186 u20 20),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1816 u100 100),(R Z5677 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2740,Z7117,Z2740,Z2740⟩,Z3884⟩,⟨⟨(R Z969 u87 87),Z5321,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2058,Z5790,Z2058,Z2058⟩,⟨(R u121 Z2957 121),Z7428,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4494 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4612,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1072 u87 87),(R Z5362 u100 100),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u121 Z2117 121),Z5827,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3056 121),Z7539,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z297,Z5015,Z297,Z297⟩,⟨Z1322,(R (R Z5511 u32 32) u96 96),Z1322,Z1322⟩,⟨Z2295,Z6764,Z2295,Z2295⟩,⟨Z3495,Z7771,Z3495,Z3495⟩⟩,⟨⟨(R u76 Z574 76),(R (R (R Z5122 u20 20) u32 32) u96 96),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u1 Z1672 1),(R (R Z5622 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),Z6925,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3761⟩,⟨⟨(R u65 Z843 65),(R (R Z5242 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1902,(R Z5702 u100 100),Z1902,Z1902⟩,⟨(R u62 Z2792 62),Z7224,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4304⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4910 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u94 Z1110 94),Z5384,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2177,Z5859,Z2177,Z2177⟩,⟨(R Z3233 u64 64),Z7601,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z365 71),Z5047,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1386,Z5532,Z1386,Z1386⟩,⟨Z2407,Z6813,Z2407,Z2407⟩,⟨Z3596,Z7800,Z3596,Z3596⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z5144 u20 20),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1729,(R (R Z5643 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2629,Z7001,Z2629,Z2629⟩,Z3806⟩,⟨⟨Z891,Z5263,Z891,Z891⟩,⟨(R Z1950 u46 46),Z5739,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2874 u87 87),Z7273,(R Z2874 u87 87),(R Z2874 u87 87)⟩,Z4358⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4945,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1182,Z5416,Z1182,Z1182⟩,⟨Z2213,Z6463,Z2213,Z2213⟩,⟨Z3326,Z7622,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z424 65),(R Z5081 u20 20),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u94 Z1474 94),Z5572,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2450,Z6857,Z2450,Z2450⟩,⟨Z3663,Z7847,Z3663,Z3663⟩⟩,⟨⟨Z657,(R Z5165 u20 20),Z657,Z657⟩,⟨(R Z1764 u100 100),(R Z5664 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2658,Z7069,Z2658,Z2658⟩,Z3868⟩,⟨⟨Z914,Z5293,Z914,Z914⟩,⟨(R u71 Z2019 71),Z5768,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2936 57),Z7326,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4450 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4985 u32 32) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1268 121),Z5461,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2243,Z6713,Z2243,Z2243⟩,⟨Z3418,Z7673,Z3418,Z3418⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5103 u20 20) u100 100),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1553,(R (R Z5602 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2498,Z6888,Z2498,Z2498⟩,Z3725⟩,⟨⟨(R u71 Z746 71),Z5197,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1822,(R Z5682 u100 100),Z1822,Z1822⟩,⟨Z2761,Z7144,Z2761,Z2761⟩,Z4100⟩,⟨⟨Z1002,(R (R Z5342 u32 32) u96 96),Z1002,Z1002⟩,⟨Z2071,Z5796,Z2071,Z2071⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7457,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4504 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4656,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,Z5369,Z1076,Z1076⟩,⟨(R u121 Z2126 121),Z5839,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3060 121),Z7548,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z320 71),Z5026,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 Z1343 28),(R (R Z5515 u32 32) u96 96),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R Z2320 u46 46),Z6785,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3524,Z7777,Z3524,Z3524⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5127 u20 20) u100 100),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u65 Z1695 65),(R (R Z5628 u32 32) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,Z6937,Z2560,Z2560⟩,Z3776⟩,⟨⟨(R u65 Z851 65),(R Z5247 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1914,Z5711,Z1914,Z1914⟩,⟨Z2830,Z7241,Z2830,Z2830⟩,(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4915 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u94 Z1119 94),Z5393,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6029,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3255,Z7606,Z3255,Z3255⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5060 u20 20) u32 32) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1390 u92 92),Z5542,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2426 u15 15) u39 39),Z6824,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3632,Z7812,Z3632,Z3632⟩⟩,⟨⟨Z629,(R Z5150 u20 20),Z629,Z629⟩,⟨Z1743,(R (R Z5649 u32 32) u96 96),Z1743,Z1743⟩,⟨(R Z2637 u52 52),Z7012,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3828⟩,⟨⟨Z899,Z5268,Z899,Z899⟩,⟨Z1963,Z5744,Z1963,Z1963⟩,⟨Z2878,Z7279,Z2878,Z2878⟩,Z4408⟩⟩,⟨⟨⟨Z141,Z4960,Z141,Z141⟩,⟨(R (R Z1230 u87 87) u96 96),(R (R Z5435 u32 32) u96 96),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2223,Z6589,Z2223,Z2223⟩,⟨Z3353,Z7627,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z431 65),(R Z5087 u20 20),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u94 Z1479 94),Z5585,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2454,Z6862,Z2454,Z2454⟩,Z3696⟩,⟨⟨(R u94 Z686 94),(R Z5174 u20 20),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R (R Z1787 u3 3) u39 39),(R Z5668 u100 100),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R u116 Z2699 116),Z7077,(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3876⟩,⟨⟨(R (R Z941 u3 3) u20 20),Z5299,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z2024,Z5776,Z2024,Z2024⟩,⟨(R u57 Z2942 57),Z7362,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4468 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R (R Z4990 u32 32) u96 96),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R u121 Z1276 121),Z5474,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2264 u12 12),Z6719,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3427,Z7701,Z3427,Z3427⟩⟩,⟨⟨Z493,(R Z5108 u20 20),Z493,Z493⟩,⟨Z1591,(R (R Z5609 u32 32) u96 96),Z1591,Z1591⟩,⟨(R Z2505 u128 128),Z6893,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3733⟩,⟨⟨Z758,(R (R Z5209 u32 32) u96 96),Z758,Z758⟩,⟨Z1829,(R Z5687 u100 100),Z1829,Z1829⟩,⟨(R (R Z2769 u118 118) u125 125),Z7166,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R (R Z4142 u20 20) u100 100)⟩,⟨⟨(R u116 Z1009 116),(R (R Z5347 u32 32) u96 96),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R Z2081 u100 100),Z5801,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3018,Z7469,Z3018,Z3018⟩,Z4554⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4574,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u23 Z1025 23),(R Z5353 u100 100),(R u23 Z1025 23),(R u23 Z1025 23)⟩,⟨(R u57 Z2091 57),Z5807,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3033 57),Z7506,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z289,(R Z4997 u100 100),Z289,Z289⟩,⟨Z1288,Z5494,Z1288,Z1288⟩,⟨(R u124 Z2274 124),Z6756,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3445,Z7708,Z3445,Z3445⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R (R (R (R Z5115 u20 20) u32 32) u96 96) u100 100),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R (R Z1601 u87 87) u96 96),(R (R Z5614 u32 32) u96 96),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u57 Z2518 57),Z6898,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3750⟩,⟨⟨(R u76 Z797 76),(R (R Z5222 u32 32) u96 96),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1844 u52 52),(R Z5693 u100 100),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u62 Z2780 62),Z7202,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4168 u20 20)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4700,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,Z5375,Z1088,Z1088⟩,⟨Z2151,Z5846,Z2151,Z2151⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7572,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),Z5036,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u28 Z1351 28),(R Z5522 u100 100),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6798,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3570,Z7787,Z3570,Z3570⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R (R Z5133 u20 20) u100 100),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u65 Z1704 65),(R (R Z5634 u32 32) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2586 u52 52),Z6965,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3786⟩,⟨⟨Z864,(R Z5253 u100 100),Z864,Z864⟩,⟨Z1923,Z5722,Z1923,Z1923⟩,⟨Z2853,Z7261,Z2853,Z2853⟩,Z4336⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4929,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 (R u7 Z1139 7) 23),Z5403,(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨Z2196,Z6319,Z2196,Z2196⟩,⟨(R (R Z3260 u125 125) u128 128),Z7613,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5068 u20 20),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u28 (R (R Z1418 u12 12) u20 20) 28) u60 60),Z5553,(R (R u28 (R (R Z1418 u12 12) u20 20) 28) u60 60),(R (R u28 (R (R Z1418 u12 12) u20 20) 28) u60 60)⟩,⟨Z2437,Z6848,Z2437,Z2437⟩,⟨Z3647,Z7826,Z3647,Z3647⟩⟩,⟨⟨Z647,(R Z5157 u20 20),Z647,Z647⟩,⟨Z1757,(R Z5656 u100 100),Z1757,Z1757⟩,⟨(R u116 Z2645 116),Z7054,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3835⟩,⟨⟨Z906,Z5279,Z906,Z906⟩,⟨(R (R Z1976 u110 110) u118 118),Z5755,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R Z2899 u52 52) u64 64),Z7291,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,(R (R Z4430 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4978,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u57 Z1239 57),(R (R Z5440 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2236,Z6639,Z2236,Z2236⟩,⟨Z3373,Z7656,Z3373,Z3373⟩⟩,⟨⟨(R Z464 u12 12),(R Z5095 u20 20),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R (R Z5591 u32 32) u96 96) u100 100),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6874,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3713⟩,⟨⟨(R Z700 u110 110),(R Z5180 u20 20),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1813 u100 100),(R Z5674 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u124 (R u116 Z2710 116) 124),Z7107,(R u124 (R u116 Z2710 116) 124),(R u124 (R u116 Z2710 116) 124)⟩,Z3881⟩,⟨⟨(R Z966 u87 87),Z5307,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2047,Z5783,Z2047,Z2047⟩,⟨(R u57 Z2948 57),Z7392,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4484 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4596,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1058,(R Z5358 u100 100),Z1058,Z1058⟩,⟨(R u57 Z2099 57),Z5817,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u124 (R u121 Z3047 121) 124),Z7535,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨Z294,Z5005,Z294,Z294⟩,⟨(R Z1313 u30 30),Z5499,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u76 Z2281 76),Z6760,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3472,Z7729,Z3472,Z3472⟩⟩,⟨⟨Z535,(R (R (R Z5119 u20 20) u32 32) u96 96),Z535,Z535⟩,⟨Z1659,(R (R Z5619 u32 32) u96 96),Z1659,Z1659⟩,⟨(R u121 Z2542 121),Z6920,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3758⟩,⟨⟨(R u1 Z814 1),(R (R Z5238 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1894 u5 5) u39 39),(R Z5698 u100 100),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u62 Z2787 62),Z7221,(R u62 Z2787 62),(R u62 Z2787 62)⟩,(R (R Z4204 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4907 u20 20),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u94 Z1104 94),Z5379,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R Z2162 u46 46),Z5854,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3211,Z7598,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z362 71),Z5043,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1381,(R Z5528 u100 100),Z1381,Z1381⟩,⟨Z2401,Z6810,Z2401,Z2401⟩,⟨Z3589,Z7793,Z3589,Z3589⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5139 u20 20),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1723,(R (R Z5639 u32 32) u96 96),Z1723,Z1723⟩,⟨(R (R Z2611 u118 118) u122 122),Z6976,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3801⟩,⟨⟨(R Z885 u20 20),Z5258,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1945 u46 46),Z5735,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2862,Z7267,Z2862,Z2862⟩,Z4348⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4936,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 (R u7 Z1146 7) 23),Z5409,(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨Z2209,Z6427,Z2209,Z2209⟩,⟨Z3319,Z7618,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5076 u20 20) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1469 u30 30),Z5565,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2443,Z6853,Z2443,Z2443⟩,⟨Z3656,Z7837,Z3656,Z3656⟩⟩,⟨⟨Z652,(R Z5161 u20 20),Z652,Z652⟩,⟨(R Z1761 u100 100),(R Z5660 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2651,Z7061,Z2651,Z2651⟩,Z3854⟩,⟨⟨Z911,Z5287,Z911,Z911⟩,⟨(R u71 Z2013 71),Z5761,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2914,Z7299,Z2914,Z2914⟩,(R (R Z4442 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4982 u32 32) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1248 57),(R Z5451 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2240,Z6677,Z2240,Z2240⟩,⟨Z3412,Z7662,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z478 76),(R Z5099 u20 20),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R (R (R Z5595 u32 32) u96 96) u100 100),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2485,Z6885,Z2485,Z2485⟩,Z3719⟩,⟨⟨(R u71 Z740 71),(R Z5187 u20 20),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1817,(R Z5679 u100 100),Z1817,Z1817⟩,⟨Z2741,Z7123,Z2741,Z2741⟩,Z3885⟩,⟨⟨Z997,Z5324,Z997,Z997⟩,⟨Z2059,Z5791,Z2059,Z2059⟩,⟨(R u121 Z2961 121),Z7453,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4498 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4626,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1073 u87 87),Z5363,(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R u121 Z2119 121),Z5831,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3057 121),Z7541,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z298,Z5018,Z298,Z298⟩,⟨(R u94 Z1331 94),(R (R Z5512 u32 32) u96 96),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2310,Z6767,Z2310,Z2310⟩,⟨Z3498,Z7772,Z3498,Z3498⟩⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5123 u20 20) u32 32) u96 96),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u65 Z1689 65),(R (R Z5624 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2550 121),Z6927,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3762⟩,⟨⟨(R u65 Z845 65),(R (R Z5243 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1903,(R Z5704 u100 100),Z1903,Z1903⟩,⟨Z2825,Z7226,Z2825,Z2825⟩,Z4316⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4911 u20 20),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u94 Z1113 94),Z5386,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R (R Z2183 u110 110) u122 122),Z5861,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R Z3234 u64 64),Z7602,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z5050,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1387,Z5536,Z1387,Z1387⟩,⟨Z2413,Z6817,Z2413,Z2413⟩,⟨Z3611,Z7802,Z3611,Z3611⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z5145 u20 20),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨Z1732,(R (R Z5644 u32 32) u96 96),Z1732,Z1732⟩,⟨Z2632,Z7005,Z2632,Z2632⟩,Z3823⟩,⟨⟨Z892,Z5264,Z892,Z892⟩,⟨Z1951,Z5740,Z1951,Z1951⟩,⟨(R Z2875 u87 87),Z7274,(R Z2875 u87 87),(R Z2875 u87 87)⟩,(R (R Z4372 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4947,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1224,(R (R (R Z5431 u32 32) u96 96) u100 100),Z1224,Z1224⟩,⟨Z2214,Z6569,Z2214,Z2214⟩,⟨Z3335,Z7623,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z427 65),(R Z5082 u20 20),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u94 Z1475 94),Z5573,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2451,Z6858,Z2451,Z2451⟩,⟨Z3675,Z7850,Z3675,Z3675⟩⟩,⟨⟨Z663,(R Z5169 u20 20),Z663,Z663⟩,⟨Z1765,(R Z5665 u100 100),Z1765,Z1765⟩,⟨Z2665,Z7073,Z2665,Z2665⟩,Z3873⟩,⟨⟨Z915,Z5294,Z915,Z915⟩,⟨(R u71 Z2021 71),Z5769,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2938 57),Z7337,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4456 u32 32) u96 96)⟩⟩,⟨⟨⟨Z247,(R (R Z4986 u32 32) u96 96),Z247,Z247⟩,⟨(R u121 Z1270 121),Z5464,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2244,Z6715,Z2244,Z2244⟩,⟨Z3422,Z7674,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z482 76),(R Z5104 u20 20),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1566,(R (R Z5605 u32 32) u96 96),Z1566,Z1566⟩,⟨(R (R Z2501 u110 110) u128 128),Z6889,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3726⟩,⟨⟨(R u71 Z748 71),Z5202,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1823,(R Z5683 u100 100),Z1823,Z1823⟩,⟨Z2764,Z7145,Z2764,Z2764⟩,(R Z4130 u20 20)⟩,⟨⟨(R u116 Z1003 116),(R (R Z5343 u32 32) u96 96),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z2072,Z5797,Z2072,Z2072⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7458,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4510 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4664,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1077,Z5370,Z1077,Z1077⟩,⟨(R u121 Z2128 121),Z5840,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u124 (R u116 Z3105 116) 124),Z7549,(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩⟩,⟨⟨(R u71 Z322 71),Z5028,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z1344 28),(R (R Z5516 u32 32) u96 96),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2332,Z6786,Z2332,Z2332⟩,⟨Z3527,Z7778,Z3527,Z3527⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z5128 u20 20) u100 100),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u65 Z1698 65),(R (R Z5629 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2581 u52 52),Z6938,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3778⟩,⟨⟨(R u65 Z853 65),(R Z5248 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1919,Z5712,Z1919,Z1919⟩,⟨(R u23 Z2834 23),Z7245,(R u23 Z2834 23),(R u23 Z2834 23)⟩,Z4328⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4916 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1125 u118 118),Z5397,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2189,Z6031,Z2189,Z2189⟩,⟨Z3256,Z7607,Z3256,Z3256⟩⟩,⟨⟨(R u71 Z370 71),(R Z5063 u20 20),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1391 u92 92),Z5543,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2428,Z6830,Z2428,Z2428⟩,⟨Z3633,Z7814,Z3633,Z3633⟩⟩,⟨⟨Z638,(R Z5151 u20 20),Z638,Z638⟩,⟨Z1744,(R (R Z5651 u32 32) u96 96),Z1744,Z1744⟩,⟨(R Z2638 u52 52),Z7015,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3829⟩,⟨⟨Z902,Z5271,Z902,Z902⟩,⟨(R (R Z1971 u110 110) u118 118),Z5747,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2881,Z7283,Z2881,Z2881⟩,Z4410⟩⟩,⟨⟨⟨(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),Z4963,(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20)⟩,⟨(R Z1231 u87 87),(R (R Z5436 u32 32) u96 96),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2224,Z6603,Z2224,Z2224⟩,⟨Z3355,Z7636,Z3355,Z3355⟩⟩,⟨⟨Z436,(R (R (R Z5089 u20 20) u32 32) u96 96),Z436,Z436⟩,⟨(R u94 Z1481 94),(R (R (R Z5587 u32 32) u96 96) u100 100),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2459,Z6864,Z2459,Z2459⟩,Z3707⟩,⟨⟨Z689,(R Z5175 u20 20),Z689,Z689⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z5669 u100 100),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u124 (R u116 Z2701 116) 124),Z7087,(R u124 (R u116 Z2701 116) 124),(R u124 (R u116 Z2701 116) 124)⟩,Z3877⟩,⟨⟨Z945,Z5300,Z945,Z945⟩,⟨Z2030,Z5778,Z2030,Z2030⟩,⟨(R u57 Z2943 57),Z7363,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4470 u100 100)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R Z4991 u100 100),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R u121 Z1277 121),Z5475,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2265 u12 12) u60 60),Z6720,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨Z3428,Z7702,Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R Z5110 u20 20),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1592,(R (R Z5610 u32 32) u96 96),Z1592,Z1592⟩,⟨(R (R Z2506 u110 110) u128 128),Z6894,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3735⟩,⟨⟨(R (R (R (R Z779 u8 8) u12 12) u15 15) u32 32),Z5212,(R (R (R (R Z779 u8 8) u12 12) u15 15) u32 32),(R (R (R (R Z779 u8 8) u12 12) u15 15) u32 32)⟩,⟨Z1831,(R Z5688 u100 100),Z1831,Z1831⟩,⟨(R (R Z2770 u118 118) u125 125),Z7167,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R Z4150 u20 20)⟩,⟨⟨(R u116 Z1012 116),(R (R Z5348 u32 32) u96 96),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R Z2082 u100 100),Z5802,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z3029 57),Z7470,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4578,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1032,(R Z5354 u100 100),Z1032,Z1032⟩,⟨(R u57 Z2093 57),Z5808,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3034 57),Z7515,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z291,(R Z4998 u100 100),Z291,Z291⟩,⟨(R u28 Z1290 28),Z5495,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u76 Z2275 76),Z6757,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3449,Z7713,Z3449,Z3449⟩⟩,⟨⟨(R u76 Z522 76),(R (R (R Z5116 u20 20) u32 32) u96 96),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1603 u87 87) u96 96),(R (R Z5616 u32 32) u96 96),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨(R u121 Z2535 121),Z6900,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3754⟩,⟨⟨(R u76 Z802 76),Z5234,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1871,(R Z5694 u100 100),Z1871,Z1871⟩,⟨(R u62 Z2781 62),Z7206,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4170 u20 20)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4904 u20 20),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1089,Z5376,Z1089,Z1089⟩,⟨(R Z2157 u46 46),Z5847,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7579,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),Z5037,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1358,(R Z5524 u100 100),Z1358,Z1358⟩,⟨(R (R Z2345 u110 110) u125 125),Z6799,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3581,Z7788,Z3581,Z3581⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R (R Z5135 u20 20) u100 100),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1706,(R (R Z5635 u32 32) u96 96),Z1706,Z1706⟩,⟨(R u116 Z2589 116),Z6967,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3787⟩,⟨⟨Z873,(R Z5254 u100 100),Z873,Z873⟩,⟨Z1924,Z5724,Z1924,Z1924⟩,⟨Z2854,Z7262,Z2854,Z2854⟩,Z4342⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4931,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 (R u7 Z1141 7) 23),Z5404,(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨Z2198,Z6371,Z2198,Z2198⟩,⟨(R (R Z3261 u125 125) u128 128),Z7614,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5070 u20 20),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32) u60 60),Z5556,(R (R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32) u60 60),(R (R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32) u60 60)⟩,⟨Z2439,Z6849,Z2439,Z2439⟩,⟨Z3651,Z7827,Z3651,Z3651⟩⟩,⟨⟨Z649,(R Z5158 u20 20),Z649,Z649⟩,⟨Z1758,(R Z5657 u100 100),Z1758,Z1758⟩,⟨(R u116 Z2646 116),Z7055,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3837⟩,⟨⟨Z908,Z5281,Z908,Z908⟩,⟨(R u71 Z2007 71),Z5756,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2900 u52 52) u64 64),Z7293,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,(R (R Z4432 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R (R Z4979 u32 32) u96 96) u100 100),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u57 Z1242 57),(R (R Z5442 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2237,Z6649,Z2237,Z2237⟩,⟨Z3375,Z7659,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z469 76),(R Z5096 u20 20),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R (R Z5592 u32 32) u96 96) u100 100),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6875,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3715⟩,⟨⟨(R u71 Z733 71),(R Z5183 u20 20),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1814 u100 100),(R Z5675 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 (R Z2715 u100 100) 116),Z7112,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩,Z3882⟩,⟨⟨Z967,Z5309,Z967,Z967⟩,⟨(R (R Z2052 u8 8) u39 39),Z5785,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u121 Z2955 121),Z7414,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4488 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4598,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1067,(R Z5359 u100 100),Z1067,Z1067⟩,⟨(R u121 Z2112 121),Z5823,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u124 (R u121 Z3048 121) 124),Z7536,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨Z295,Z5006,Z295,Z295⟩,⟨(R u94 Z1319 94),Z5507,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u124 (R u76 Z2284 76) 124),Z6761,(R u124 (R u76 Z2284 76) 124),(R u124 (R u76 Z2284 76) 124)⟩,⟨Z3489,Z7731,Z3489,Z3489⟩⟩,⟨⟨Z545,(R (R (R Z5120 u20 20) u32 32) u96 96),Z545,Z545⟩,⟨(R u1 Z1663 1),(R (R Z5620 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2544 121),Z6923,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3759⟩,⟨⟨(R u1 Z817 1),(R (R Z5240 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1899,(R Z5699 u100 100),Z1899,Z1899⟩,⟨(R u62 Z2789 62),Z7222,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4208 u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4908 u20 20) u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u94 Z1107 94),Z5381,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2164,Z5856,Z2164,Z2164⟩,⟨Z3231,Z7599,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z363 71),Z5044,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1384,(R Z5529 u100 100),Z1384,Z1384⟩,⟨Z2402,Z6811,Z2402,Z2402⟩,⟨Z3591,Z7798,Z3591,Z3591⟩⟩,⟨⟨Z599,(R Z5141 u20 20),Z599,Z599⟩,⟨Z1724,(R (R Z5640 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2613,Z6977,Z2613,Z2613⟩,Z3803⟩,⟨⟨(R Z887 u20 20),Z5259,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1948 u46 46),Z5737,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2865,Z7268,Z2865,Z2865⟩,Z4350⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4940 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 (R u7 Z1148 7) 23),Z5411,(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨Z2210,Z6431,Z2210,Z2210⟩,⟨Z3321,Z7619,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z421 65),(R Z5078 u20 20),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1470 u30 30),Z5566,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2448,Z6855,Z2448,Z2448⟩,⟨Z3658,Z7843,Z3658,Z3658⟩⟩,⟨⟨Z653,(R Z5162 u20 20),Z653,Z653⟩,⟨(R Z1762 u100 100),(R Z5662 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2652,Z7063,Z2652,Z2652⟩,Z3861⟩,⟨⟨Z912,Z5288,Z912,Z912⟩,⟨(R u71 Z2016 71),Z5762,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u116 Z2923 116),Z7300,(R u116 Z2923 116),(R u116 Z2923 116)⟩,(R (R Z4446 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4983 u32 32) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1254 57),Z5454,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2241,Z6679,Z2241,Z2241⟩,⟨Z3413,Z7668,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z479 76),(R Z5101 u20 20),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R (R (R Z5597 u32 32) u96 96) u100 100),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2487,Z6886,Z2487,Z2487⟩,Z3721⟩,⟨⟨(R u71 Z742 71),(R Z5189 u20 20),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1819,(R Z5680 u100 100),Z1819,Z1819⟩,⟨Z2757,Z7127,Z2757,Z2757⟩,(R (R Z4072 u32 32) u96 96)⟩,⟨⟨Z999,Z5337,Z999,Z999⟩,⟨Z2064,Z5793,Z2064,Z2064⟩,⟨(R u121 Z2962 121),Z7454,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4500 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4640,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1074,Z5367,Z1074,Z1074⟩,⟨(R u121 Z2121 121),Z5834,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3058 121),Z7542,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z318 71),Z5022,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R Z5513 u32 32) u96 96),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R Z2316 u46 46),Z6771,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3505,Z7773,Z3505,Z3505⟩⟩,⟨⟨(R u76 Z577 76),(R (R (R Z5124 u20 20) u32 32) u96 96),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u65 Z1692 65),(R (R Z5626 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2551 121),Z6932,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3763⟩,⟨⟨(R u65 Z847 65),(R (R Z5244 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1905,(R Z5706 u100 100),Z1905,Z1905⟩,⟨Z2826,Z7232,Z2826,Z2826⟩,(R (R Z4318 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4912 u20 20),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1114,Z5387,Z1114,Z1114⟩,⟨(R (R Z2185 u110 110) u122 122),Z5993,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R Z3235 u64 64),Z7604,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z5053,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1388 u92 92),Z5539,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2423 u15 15) u39 39),Z6818,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3613,Z7808,Z3613,Z3613⟩⟩,⟨⟨(R (R Z623 u5 5) u15 15),(R Z5148 u20 20),(R (R Z623 u5 5) u15 15),(R (R Z623 u5 5) u15 15)⟩,⟨Z1734,(R (R Z5646 u32 32) u96 96),Z1734,Z1734⟩,⟨(R Z2634 u52 52),Z7008,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3826⟩,⟨⟨Z894,Z5265,Z894,Z894⟩,⟨Z1954,Z5742,Z1954,Z1954⟩,⟨(R Z2876 u87 87),Z7275,(R Z2876 u87 87),(R Z2876 u87 87)⟩,(R Z4374 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4951,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1227,(R (R Z5433 u32 32) u96 96),Z1227,Z1227⟩,⟨Z2220,Z6581,Z2220,Z2220⟩,⟨Z3351,Z7624,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z428 65),(R Z5083 u20 20),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u94 Z1476 94),Z5574,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2452,Z6859,Z2452,Z2452⟩,Z3677⟩,⟨⟨Z679,(R Z5171 u20 20),Z679,Z679⟩,⟨Z1768,(R Z5666 u100 100),Z1768,Z1768⟩,⟨(R u124 (R u116 Z2694 116) 124),Z7074,(R u124 (R u116 Z2694 116) 124),(R u124 (R u116 Z2694 116) 124)⟩,Z3874⟩,⟨⟨Z916,Z5295,Z916,Z916⟩,⟨(R u71 Z2022 71),Z5770,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2939 57),Z7346,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4458 u32 32) u96 96)⟩⟩,⟨⟨⟨Z267,(R (R Z4987 u32 32) u96 96),Z267,Z267⟩,⟨(R u121 Z1271 121),Z5467,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2247,Z6716,Z2247,Z2247⟩,⟨Z3424,Z7677,Z3424,Z3424⟩⟩,⟨⟨Z486,(R Z5105 u20 20),Z486,Z486⟩,⟨(R u23 Z1571 23),(R (R Z5607 u32 32) u96 96),(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6890,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3729⟩,⟨⟨(R u71 Z749 71),Z5204,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1825,(R Z5684 u100 100),Z1825,Z1825⟩,⟨(R (R Z2766 u118 118) u125 125),Z7148,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R (R (R Z4138 u20 20) u32 32) u96 96)⟩,⟨⟨(R u116 Z1006 116),(R (R Z5345 u32 32) u96 96),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R Z2077 u100 100),Z5798,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7461,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4674,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1079,Z5372,Z1079,Z1079⟩,⟨Z2131,Z5842,Z2131,Z2131⟩,⟨(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),Z7561,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),Z5030,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u28 Z1346 28),(R (R Z5517 u32 32) u96 96),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2334,Z6788,Z2334,Z2334⟩,⟨Z3564,Z7779,Z3564,Z3564⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z5129 u20 20) u100 100),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u65 Z1700 65),(R (R Z5631 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2582 u52 52),Z6939,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3780⟩,⟨⟨(R u65 Z854 65),(R Z5249 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1920,Z5713,Z1920,Z1920⟩,⟨Z2836,Z7258,Z2836,Z2836⟩,Z4330⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4917 u20 20),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 (R u7 Z1132 7) 23),Z5398,(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨Z2190,Z6067,Z2190,Z2190⟩,⟨Z3257,Z7608,Z3257,Z3257⟩⟩,⟨⟨Z386,(R Z5064 u20 20),Z386,Z386⟩,⟨(R Z1392 u92 92),Z5545,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2429,Z6831,Z2429,Z2429⟩,⟨Z3642,Z7819,Z3642,Z3642⟩⟩,⟨⟨Z641,(R Z5152 u20 20),Z641,Z641⟩,⟨Z1746,(R Z5653 u100 100),Z1746,Z1746⟩,⟨(R u116 Z2640 116),Z7019,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3830⟩,⟨⟨Z903,Z5272,Z903,Z903⟩,⟨(R Z1973 u118 118),Z5751,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2882,Z7284,Z2882,Z2882⟩,Z4412⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R (R Z4966 u32 32) u96 96),(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨(R (R Z1232 u87 87) u96 96),(R (R Z5437 u32 32) u96 96),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2226,Z6611,Z2226,Z2226⟩,⟨Z3357,Z7637,Z3357,Z3357⟩⟩,⟨⟨Z440,(R (R Z5090 u20 20) u100 100),Z440,Z440⟩,⟨Z1485,(R (R (R Z5588 u32 32) u96 96) u100 100),Z1485,Z1485⟩,⟨Z2461,Z6865,Z2461,Z2461⟩,Z3708⟩,⟨⟨(R u94 Z690 94),(R Z5177 u20 20),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R (R Z1790 u3 3) u39 39),(R Z5671 u100 100),(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨(R u124 (R u116 Z2703 116) 124),Z7088,(R u124 (R u116 Z2703 116) 124),(R u124 (R u116 Z2703 116) 124)⟩,Z3878⟩,⟨⟨Z952,Z5302,Z952,Z952⟩,⟨Z2041,Z5779,Z2041,Z2041⟩,⟨(R u57 Z2945 57),Z7366,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4472 u100 100)⟩⟩,⟨⟨⟨Z285,(R Z4992 u100 100),Z285,Z285⟩,⟨(R u121 Z1279 121),Z5478,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2267 u12 12) u60 60),Z6732,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3430,Z7704,Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R Z5111 u20 20),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨Z1595,(R (R Z5611 u32 32) u96 96),Z1595,Z1595⟩,⟨Z2507,Z6895,Z2507,Z2507⟩,Z3737⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u15 15),Z5213,(R (R (R Z780 u8 8) u12 12) u15 15),(R (R (R Z780 u8 8) u12 12) u15 15)⟩,⟨Z1833,(R Z5689 u100 100),Z1833,Z1833⟩,⟨(R Z2771 u125 125),Z7177,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4154 u20 20)⟩,⟨⟨(R u116 Z1015 116),(R (R Z5349 u32 32) u96 96),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z2083,Z5803,Z2083,Z2083⟩,⟨(R u57 Z3030 57),Z7492,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4566⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26473 ok26473)
