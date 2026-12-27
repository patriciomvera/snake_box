import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s32462 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 819754097556504628) (lf 90117) (lf 90117)) (node (lf 33538393350181) (lf 837764095133827116) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040714439) (lf 1103500665089097736) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 8781541974282720559126) (lf 8121147447) (lf 8121147447))) (node (node (lf 1122437) (lf 1117024658312331376) (lf 1122437) (lf 1122437)) (node (lf 3557072917) (lf 7822257256844736544822) (lf 3557072917) (lf 3557072917)) (node (lf 53332287348821) (lf 1130500273828397082) (lf 53332287348821) (lf 53332287348821)) (lf 3326221)) (node (node (lf 117110136283283) (lf 116555346771996) (lf 117110136283283) (lf 117110136283283)) (node (lf 2105535) (lf 8855473085556978401338) (lf 2105535) (lf 2105535)) (node (lf 1876069) (lf 1130507971886301232) (lf 1876069) (lf 1876069)) (lf 3293511)) (node (node (lf 3422904355) (lf 12483117114) (lf 3422904355) (lf 3422904355)) (node (lf 14564335813) (lf 9150666042126304673878) (lf 14564335813) (lf 14564335813)) (node (lf 15906676941) (lf 8781650052977196253192) (lf 15906676941) (lf 15906676941)) (lf 3416479))) (node (node (node (lf 1597573) (lf 918836587893719098) (lf 1597573) (lf 1597573)) (node (lf 3288719399) (lf 963864884700430380) (lf 3288719399) (lf 3288719399)) (node (lf 16174948557) (lf 1130500272888872972) (lf 16174948557) (lf 16174948557)) (node (lf 16712130777) (lf 8781623041275036631066) (lf 16712130777) (lf 16712130777))) (node (node (lf 112711552835717) (lf 819749693805658140) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015642742935) (lf 954863183003811894) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909905995) (lf 1103478676735262756) (lf 52232909905995) (lf 52232909905995)) (lf 3277083)) (node (node (lf 118209782145171) (lf 131948912312348) (lf 118209782145171) (lf 118209782145171)) (node (lf 15235342531) (lf 1117004865827766348) (lf 15235342531) (lf 15235342531)) (node (lf 13208400242012121219110) (lf 1130512370872401982) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359063)) (node (node (lf 10773348923200854310916) (lf 131955623329876) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99740291233317385855918090) (lf 136347495776352) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856946257) (lf 7231799293808627335180) (lf 62129856946257) (lf 62129856946257)) (lf 117657073008668))) (node (node (node (lf 4630585349) (lf 1026937272601968724) (lf 4630585349) (lf 4630585349)) (node (lf 12819226791) (lf 8855256909476329340980) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726246480931749908) (lf 1130500273425743892) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1941725) (lf 8191237171017337569328) (lf 1941725) (lf 1941725))) (node (node (lf 1433735) (lf 98962489376796) (lf 1433735) (lf 1433735)) (node (lf 34638576115755) (lf 1035927976699232310) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241755165) (lf 1103478676869480486) (lf 6241755165) (lf 6241755165)) (lf 3244331)) (node (node (lf 50031738724379) (lf 126455380754476) (lf 50031738724379) (lf 50031738724379)) (node (lf 15369609413) (lf 1117009263874228308) (lf 15369609413) (lf 15369609413)) (node (lf 9076870067985174806694) (lf 1103492972668338246) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424613)) (node (node (lf 10847144907794593103878) (lf 15435874400) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 100344827939109294114897932) (lf 138001460928574) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 811091) (lf 8781442893991406600212) (lf 811091) (lf 811091)) (lf 13691314252))) (node (node (node (lf 7231862348606289805445) (lf 126453166162010) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3959857203) (lf 8412679166894570913844) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 1103486372377247766) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227907) (lf 7969930297422576746566) (lf 3227907) (lf 3227907))) (node (node (lf 10403094675) (lf 954865381221548060) (lf 10403094675) (lf 10403094675)) (node (lf 4094074925) (lf 7896161328929044070458) (lf 4094074925) (lf 4094074925)) (node (lf 53332690018385) (lf 1103512761730449446) (lf 53332690018385) (lf 53332690018385)) (lf 3391803)) (node (node (lf 10478164998020038606868) (lf 112162400469046) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 13893165251) (lf 1035945568885227606) (lf 13893165251) (lf 13893165251)) (node (lf 13355938164705535475786) (lf 1130525566220091472) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3482023)) (node (node (lf 90068884478223274941366282) (lf 7822230229749414133804) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6376005711) (lf 1103473177297993736) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 7010555464011580047382) (lf 1859795) (lf 1859795)) (lf 15436144742)))) (node (node (node (node (lf 286727) (lf 98965375418420) (lf 286727) (lf 286727)) (node (lf 97318390292621) (lf 9150422824656682041388) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843434573) (lf 1130534357481406472) (lf 62127843434573) (lf 62127843434573)) (node (lf 7986798679) (lf 8781587010278994346006) (lf 7986798679) (lf 7986798679))) (node (node (lf 352267) (lf 12482723868) (lf 352267) (lf 352267)) (node (lf 134152566751380) (lf 8486340043499488362550) (lf 134152566751380) (lf 134152566751380)) (node (lf 14564384981) (lf 1103490770692259866) (lf 14564384981) (lf 14564384981)) (lf 3260687)) (node (node (lf 117110136283269) (lf 1035945568885194780) (lf 117110136283269) (lf 117110136283269)) (node (lf 4765294659) (lf 954875277631717452) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076771388835266596) (lf 1130512369932877872) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3293515)) (node (node (lf 12013838499) (lf 117661435084876) (lf 12013838499) (lf 12013838499)) (node (lf 1613961) (lf 136347495694426) (lf 1613961) (lf 1613961)) (node (lf 62129856929895) (lf 6124985642184786214924) (lf 62129856929895) (lf 62129856929895)) (lf 3539325))) (node (node (node (lf 1597575) (lf 102263910383674) (lf 1597575) (lf 1597575)) (node (lf 4228243499) (lf 1116987273641672748) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 1130512367516958732) (lf 6107603027) (lf 6107603027)) (node (lf 893021) (lf 7969849215037097885734) (lf 893021) (lf 893021))) (node (node (lf 112161729912970) (lf 94564040146972) (lf 112161729912970) (lf 112161729912970)) (node (lf 1107989974220161174) (lf 9150539923744552026166) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12765570287955625001034) (lf 1103490771363348516) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3490077)) (node (node (lf 14563860629) (lf 1080990361923141660) (lf 14563860629) (lf 14563860629)) (node (lf 55531042086981) (lf 1035940071595622476) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911047) (lf 1130522266477199422) (lf 16040911047) (lf 16040911047)) (lf 3440987)) (node (node (lf 99517413499013) (lf 125358687682646) (lf 99517413499013) (lf 99517413499013)) (node (lf 927853687049044106) (lf 1117018059967381604) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1657386792662171728) (lf 6272586616372495335436) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 136348770959388))) (node (node (node (lf 2483200005) (lf 117657073041494) (lf 2483200005) (lf 2483200005)) (node (lf 1369121227842879504) (lf 837768493180338228) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 9003002018649834406036) (lf 1130517865612050452) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986733119) (lf 8191327243009885143088) (lf 7986733119) (lf 7986733119))) (node (node (lf 1140957193) (lf 1080962874132037660) (lf 1140957193) (lf 1140957193)) (node (lf 11584834534455804051498) (lf 1026920777712959542) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 53332690034775) (lf 1103489671985922086) (lf 53332690034775) (lf 53332690034775)) (lf 3178801)) (node (node (lf 85231410240267290920763402) (lf 100067638165556) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15369543813) (lf 1117009263874277460) (lf 15369543813) (lf 15369543813)) (node (lf 2040039) (lf 1103500669249847366) (lf 2040039) (lf 2040039)) (lf 3408231)) (node (node (lf 127005875298467) (lf 126459138850916) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724033677) (lf 138003608412254) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023669) (lf 8781587009179482718228) (lf 2023669) (lf 2023669)) (lf 14362001415))) (node (node (node (lf 319495) (lf 126453166162016) (lf 319495) (lf 319495)) (node (lf 12148170915) (lf 98962489688116) (lf 12148170915) (lf 12148170915)) (node (lf 135804250415303) (lf 1130512368188047382) (lf 135804250415303) (lf 135804250415303)) (node (lf 3350935) (lf 8781623065464292442182) (lf 3350935) (lf 3350935))) (node (node (lf 12013756563) (lf 102261695397916) (lf 12013756563) (lf 12013756563)) (node (lf 34638576148527) (lf 963872580879171642) (lf 34638576148527) (lf 34638576148527)) (node (lf 1585320401323098192) (lf 1130507971483648042) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3211583)) (node (node (lf 2080595991) (lf 12214599734) (lf 2080595991) (lf 2080595991)) (node (lf 15503843527) (lf 1026938369496318038) (lf 15503843527) (lf 15503843527)) (node (lf 7315742821) (lf 1130525566756962392) (lf 7315742821) (lf 7315742821)) (lf 3506547)) (node (node (lf 102815948431523) (lf 8412526040109193527340) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731147) (lf 1103478674856214536) (lf 7449731147) (lf 7449731147)) (node (lf 991349) (lf 7969786155846221561878) (lf 991349) (lf 991349)) (lf 1138794)))) (node (node (node (node (lf 286739) (lf 918834388870463542) (lf 286739) (lf 286739)) (node (lf 130304007577765) (lf 8855355984270085161004) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192721) (lf 1130485979237498892) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712130775) (lf 7969741122048971030554) (lf 16712130775) (lf 16712130775))) (node (node (lf 1400971) (lf 737308) (lf 1400971) (lf 1400971)) (node (lf 4228309031) (lf 918834385984782390) (lf 4228309031) (lf 4228309031)) (node (lf 1777879) (lf 1130517866014703642) (lf 1777879) (lf 1777879)) (lf 3195157)) (node (node (lf 10256632915856606773254) (lf 6443188252) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 5570617411) (lf 8412679180088710447180) (lf 5570617411) (lf 5570617411)) (node (lf 15369543845) (lf 1103500667773452336) (lf 15369543845) (lf 15369543845)) (lf 3211601)) (node (node (lf 15235080355) (lf 131955086458956) (lf 15235080355) (lf 15235080355)) (node (lf 972891882010476680) (lf 131948912394330) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 7449960527) (lf 7231790286609372577804) (lf 7449960527) (lf 7449960527)) (lf 3441023))) (node (node (node (lf 1335443) (lf 1035940073810214988) (lf 1335443) (lf 1335443)) (node (lf 7449600047) (lf 9150611975841031946284) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 1130525561656688652) (lf 14295916691) (lf 14295916691)) (node (lf 2105595) (lf 8781623047872106397734) (lf 2105595) (lf 2105595))) (node (node (lf 647185) (lf 94565113888796) (lf 647185) (lf 647185)) (node (lf 8120623157) (lf 963870382929657910) (lf 8120623157) (lf 8120623157)) (node (lf 6241869909) (lf 1103496268921569316) (lf 6241869909) (lf 6241869909)) (lf 3162407)) (node (node (lf 1220745) (lf 100067101294636) (lf 1220745) (lf 1220745)) (node (lf 11953940565910645915652) (lf 9150666036628746534988) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15503777959) (lf 1130512371275055172) (lf 15503777959) (lf 15503777959)) (lf 3318163)) (node (node (lf 810742502000967812) (lf 136353804124246) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1679437) (lf 9150666050922397696102) (lf 1679437) (lf 1679437)) (node (lf 16175194289) (lf 8191327223218675843084) (lf 16175194289) (lf 16175194289)) (lf 12080021515))) (node (node (node (lf 11074084997) (lf 1035945568885194759) (lf 11074084997) (lf 11074084997)) (node (lf 1369155862660481040) (lf 9150422829054728552500) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1761367) (lf 1130534358286712852) (lf 1761367) (lf 1761367)) (node (lf 210014640521278) (lf 7674737351848366751806) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 5435957257) (lf 963870381587218460) (lf 5435957257) (lf 5435957257)) (node (lf 105015911211163) (lf 8855473083357955145782) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376087639) (lf 1103492970520854566) (lf 6376087639) (lf 6376087639)) (lf 3326257)) (node (node (lf 10403070090) (lf 117659824472116) (lf 10403070090) (lf 10403070090)) (node (lf 125908377182341) (lf 9150611997831264501844) (lf 125908377182341) (lf 125908377182341)) (node (lf 136355549855972) (lf 1130534361642156102) (lf 136355549855972) (lf 136355549855972)) (lf 3391851)) (node (node (lf 1035927981061849222) (lf 15435907174) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8117504253868195217548) (lf 1103463281693196296) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007219) (lf 7969687076654419230742) (lf 2007219) (lf 2007219)) (lf 737291))) (node (node (node (lf 1368199) (lf 125353654567012) (lf 1368199) (lf 1368199)) (node (lf 12282388627) (lf 1116991671688183860) (lf 12282388627) (lf 12282388627)) (node (lf 122609976533143) (lf 1103500666028621846) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211529) (lf 8781623070961850581072) (lf 3211529) (lf 3211529))) (node (node (lf 46731190509587) (lf 112156226453532) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228341791) (lf 1035930175722438714) (lf 4228341791) (lf 4228341791)) (node (lf 7181492323) (lf 1130512369530224682) (lf 7181492323) (lf 7181492323)) (lf 3547567)) (node (node (lf 6375596055) (lf 131953610063926) (lf 6375596055) (lf 6375596055)) (node (lf 14027382981) (lf 1117010363385905238) (lf 14027382981) (lf 14027382981)) (node (lf 7584194637) (lf 1130534363252768862) (lf 7584194637) (lf 7584194637)) (lf 3424633)) (node (node (lf 837765199679471754) (lf 7822239236948668891180) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14027448523) (lf 1103489669972656136) (lf 14027448523) (lf 14027448523)) (node (lf 2040053) (lf 7969849206241004863510) (lf 2040053) (lf 2040053)) (lf 16644104312)))) (node (node (node (node (lf 1106053) (lf 963870385144250422) (lf 1106053) (lf 1106053)) (node (lf 1062944631225090188) (lf 8412670155297269645356) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 101553901350691461298487312) (lf 1130494775330652172) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16577650871) (lf 8191210137324945391642) (lf 16577650871) (lf 16577650871))) (node (node (lf 42334217805837) (lf 868380) (lf 42334217805837) (lf 42334217805837)) (node (lf 34638307680295) (lf 8855355989767643299894) (lf 34638307680295) (lf 34638307680295)) (node (lf 2040025) (lf 1103473179177041956) (lf 2040025) (lf 2040025)) (lf 3277079)) (node (node (lf 84023517546408279781031942) (lf 136347495645212) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 13356277955) (lf 1117004865827717196) (lf 13356277955) (lf 13356277955)) (node (lf 65428391780423) (lf 1103512762401538096) (lf 65428391780423) (lf 65428391780423)) (lf 3375445)) (node (node (lf 1351717) (lf 14227865684) (lf 1351717) (lf 1351717)) (node (lf 58829979639883) (lf 1117018059967332448) (lf 58829979639883) (lf 58829979639883)) (node (lf 131957436039342) (lf 7969660049559096819724) (lf 131957436039342) (lf 131957436039342)) (lf 1105931))) (node (node (node (lf 1089541) (lf 963886877550231636) (lf 1089541) (lf 1089541)) (node (lf 16040468655) (lf 6863008549512073887796) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 1130488178797658132) (lf 1744981) (lf 1744981)) (node (lf 2105581) (lf 8781623050071129653290) (lf 2105581) (lf 2105581))) (node (node (lf 647215) (lf 918833285130780700) (lf 647215) (lf 647215)) (node (lf 1531963) (lf 1035927976699183158) (lf 1531963) (lf 1531963)) (node (lf 6510321741) (lf 1103512761596231716) (lf 6510321741) (lf 6510321741)) (lf 3309863)) (node (node (lf 1269787) (lf 117659287601196) (lf 1269787) (lf 1269787)) (node (lf 117111747289283) (lf 963886875604074580) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726941383) (lf 1103500669115629636) (lf 135805726941383) (lf 135805726941383)) (lf 3490145)) (node (node (lf 1026919682631049348) (lf 868442) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 44535388921869) (lf 137999045009434) (lf 44535388921869) (lf 44535388921869)) (node (lf 16174948529) (lf 7674521155976508391444) (lf 16174948529) (lf 16174948529)) (lf 12214255627))) (node (node (node (lf 13221601413) (lf 1117010364661170262) (lf 13221601413) (lf 13221601413)) (node (lf 16174686381) (lf 8855392017465150701620) (lf 16174686381) (lf 16174686381)) (node (lf 48934106488855) (lf 1130494776001740822) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162371) (lf 8781650082664010203198) (lf 3162371) (lf 3162371))) (node (node (lf 1812111379) (lf 1035927976698888220) (lf 1812111379) (lf 1812111379)) (node (lf 1126002723126591642) (lf 918836584605384762) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1827030) (lf 1103500667102363686) (lf 1827030) (lf 1827030)) (lf 3178809)) (node (node (lf 15944730714125) (lf 126455917625396) (lf 15944730714125) (lf 15944730714125)) (node (lf 12027736546106338197510) (lf 1080980466318524500) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61030076801099) (lf 1103512764146368586) (lf 61030076801099) (lf 61030076801099)) (lf 3375473)) (node (node (lf 58827831877675) (lf 16643981418) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854109071898083468) (lf 1103466580228128776) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023603) (lf 8191102048734865047574) (lf 2023603) (lf 2023603)) (lf 786443))) (node (node (node (lf 1188959098322862084) (lf 1080990363735162982) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1482805) (lf 8855473082258443518004) (lf 1482805) (lf 1482805)) (node (lf 9076770979996205891734) (lf 1130493676758532122) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3326217)) (node (node (lf 46732801122309) (lf 1117004865827602460) (lf 46732801122309) (lf 46732801122309)) (node (lf 12819325111) (lf 1116994970223116346) (lf 12819325111) (lf 12819325111)) (node (lf 15369789635) (lf 1103503965905731626) (lf 15369789635) (lf 15369789635)) (lf 3162439)) (node (node (lf 2885984291) (lf 12482986042) (lf 2885984291) (lf 2885984291)) (node (lf 1712327) (lf 8855473100950141190230) (lf 1712327) (lf 1712327)) (node (lf 7315497005) (lf 7969687068957837836296) (lf 7315497005) (lf 7315497005)) (lf 3187075)) (node (node (lf 26941055131661) (lf 819749697295401004) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 1103492968507588616) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 7674728322658879438870) (lf 2023543) (lf 2023543)) (lf 837764098019508268))))) (node (node (node (node (node (lf 155653) (lf 837768496066019380) (lf 155653) (lf 155653)) (node (lf 26941055082509) (lf 8486340038001930223660) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 1103503963624030216) (lf 16040845519) (lf 16040845519)) (node (lf 974951) (lf 7674755344256643710998) (lf 974951) (lf 974951))) (node (node (lf 1138699) (lf 11543085084) (lf 1138699) (lf 1138699)) (node (lf 93091568025196665124454420) (lf 7896044233139708969014) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526426882133) (lf 1130507970409906202) (lf 66526426882133) (lf 66526426882133)) (lf 3162383)) (node (node (lf 12147925125) (lf 1117009263874179100) (lf 12147925125) (lf 12147925125)) (node (lf 2105521) (lf 1080966172667363386) (lf 2105521) (lf 2105521)) (node (lf 59930162520133) (lf 1103489672657010736) (lf 59930162520133) (lf 59930162520133)) (lf 3342663)) (node (node (lf 6644129827) (lf 131953878499386) (lf 6644129827) (lf 6644129827)) (node (lf 1712325) (lf 125351037239386) (lf 1712325) (lf 1712325)) (node (lf 15906676909) (lf 5534689831825006821388) (lf 15906676909) (lf 15906676909)) (lf 3441021))) (node (node (node (lf 1138823) (lf 963872583899070522) (lf 1138823) (lf 1138823)) (node (lf 4228259887) (lf 1035922479141044268) (lf 4228259887) (lf 4228259887)) (node (lf 131955422773452) (lf 1130507969470382092) (lf 131955422773452) (lf 131955422773452)) (node (lf 1153058410315284696) (lf 8781650062872800903194) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 94567463469188) (lf 918828887084204060) (lf 94567463469188) (lf 94567463469188)) (node (lf 135801968320663) (lf 8412670160794827784246) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232909905947) (lf 1130500274499485732) (lf 52232909905947) (lf 52232909905947)) (lf 3293467)) (node (node (lf 963870385950048390) (lf 136347495694364) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8338874188302428700867) (lf 1026932872340865100) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400238163494748198) (lf 1103492972131467326) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3490135)) (node (node (lf 99517413499043) (lf 136353669906516) (lf 99517413499043) (lf 99517413499043)) (node (lf 99740291233317385788735498) (lf 1117024657037197408) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856946225) (lf 7453160222693544607756) (lf 62129856946225) (lf 62129856946225)) (lf 9328918556))) (node (node (node (lf 1409392645) (lf 1117009264881107028) (lf 1409392645) (lf 1409392645)) (node (lf 16040452263) (lf 7527109350565335220276) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400518164) (lf 1130507970007253012) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153058959936815324) (lf 7969885249331675054128) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 1695879) (lf 1026919677798285340) (lf 1695879) (lf 1695879)) (node (lf 34638576115739) (lf 100062672453686) (lf 34638576115739) (lf 34638576115739)) (node (lf 14832804045) (lf 1130500274633703462) (lf 14832804045) (lf 14832804045)) (lf 3260715)) (node (node (lf 50029859659795) (lf 11543593004) (lf 50029859659795) (lf 50029859659795)) (node (lf 13758931077) (lf 1026937269984690260) (lf 13758931077) (lf 13758931077)) (node (lf 16175128805) (lf 1130514570432561222) (lf 16175128805) (lf 16175128805)) (lf 3457381)) (node (node (lf 10847144912192639614982) (lf 868448) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912724082885) (lf 138001997799494) (lf 114912724082885) (lf 114912724082885)) (node (lf 811059) (lf 7674701299961603538964) (lf 811059) (lf 811059)) (lf 14228185172))) (node (node (node (lf 1105927) (lf 9329000538) (lf 1105927) (lf 1105927)) (node (lf 3959873587) (lf 8486466143189543338036) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151126) (lf 1130507970141470742) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3252619) (lf 8191291226307494019142) (lf 3252619) (lf 3252619))) (node (node (lf 10403111059) (lf 102260621656092) (lf 10403111059) (lf 10403111059)) (node (lf 4094074909) (lf 954865382027067450) (lf 4094074909) (lf 4094074909)) (node (lf 12986944728738600517712) (lf 1130534359494672422) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440955)) (node (node (lf 10478164998020038606860) (lf 116560447045686) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 14430036163) (lf 117654858448982) (lf 14430036163) (lf 14430036163)) (node (lf 13355938164705535475754) (lf 1103512764549021776) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3359091)) (node (node (lf 90068884532267570048622602) (lf 7896017206044386557996) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449747535) (lf 1130494775062216712) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 7231916392896497319958) (lf 1859763) (lf 1859763)) (lf 15435874315)))) (node (node (node (node (lf 155659) (lf 1116991672963498036) (lf 155659) (lf 155659)) (node (lf 130304007577771) (lf 7822338316140471222316) (lf 130304007577771) (lf 130304007577771)) (node (lf 62128917192783) (lf 666609718516678668) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986798647) (lf 8191327228716233981974) (lf 7986798647) (lf 7986798647))) (node (node (lf 614411) (lf 13690830876) (lf 614411) (lf 614411)) (node (lf 1098977826827436180) (lf 837769593363054646) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136903762043093) (lf 1130512368456482842) (lf 136903762043093) (lf 136903762043093)) (lf 3293455)) (node (node (lf 954862087049461892) (lf 117654858416156) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 5033730115) (lf 8412670172889455689804) (lf 5033730115) (lf 5033730115)) (node (lf 13134604257418382180388) (lf 1130514568956166192) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3342667)) (node (node (lf 15235063971) (lf 13690994764) (lf 15235063971) (lf 15235063971)) (node (lf 1777873) (lf 1117018059967332442) (lf 1777873) (lf 1777873)) (node (lf 7584211051) (lf 6272559594774731063308) (lf 7584211051) (lf 7584211051)) (lf 3359103))) (node (node (node (lf 1204363) (lf 1116994971498381370) (lf 1204363) (lf 1204363)) (node (lf 7449468971) (lf 1116987273641721900) (lf 7449468971) (lf 7449468971)) (node (lf 6107619411) (lf 1130514566540247052) (lf 6107619411) (lf 6107619411)) (node (lf 892989) (lf 8191210143922015158310) (lf 892989) (lf 892989))) (node (node (lf 918828891447050372) (lf 94564442800156) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1107986125593821334) (lf 963870381855916086) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12765570287955625000986) (lf 1130512369127571492) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3522845)) (node (node (lf 1237129) (lf 136347495776284) (lf 1237129) (lf 1237129)) (node (lf 55531042021381) (lf 8855473095452583051340) (lf 55531042021381) (lf 55531042021381)) (node (lf 16040911015) (lf 1130525565012131902) (lf 16040911015) (lf 16040911015)) (lf 3473755)) (node (node (lf 125906229502117) (lf 126458199326806) (lf 125906229502117) (lf 125906229502117)) (node (lf 113263389532298) (lf 9150666049822886068324) (lf 113263389532298) (lf 113263389532298)) (node (lf 1657386792662171696) (lf 7969687071156861091852) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 11543085063))) (node (node (node (lf 4630683653) (lf 117656804655190) (lf 4630683653) (lf 4630683653)) (node (lf 11216124826914795126800) (lf 8412553066105004310580) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9002984002601856041108) (lf 1103500665894404116) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7449862207) (lf 8781623053369664536624) (lf 7449862207) (lf 7449862207))) (node (node (lf 3288473613) (lf 1116991671687872540) (lf 3288473613) (lf 3288473613)) (node (lf 11584834534455804051482) (lf 8855464076158700388406) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6510338139) (lf 1130511269750145062) (lf 6510338139) (lf 6510338139)) (lf 3211569)) (node (node (lf 85232590831888008332066826) (lf 102266661453876) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125908377247941) (lf 8486529211176512684116) (lf 125908377247941) (lf 125908377247941)) (node (lf 1974501) (lf 1103503967784779846) (lf 1974501) (lf 1974501)) (lf 3424615)) (node (node (lf 127005875364007) (lf 15301689444) (lf 127005875364007) (lf 127005875364007)) (node (lf 121510062301325) (lf 138004682154094) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056437) (lf 8781623037976501747732) (lf 2056437) (lf 2056437)) (lf 14362402902))) (node (node (node (lf 581639) (lf 9329000544) (lf 581639) (lf 581639)) (node (lf 12148170899) (lf 1026919677798596660) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 1130514567211335702) (lf 119311441649815) (lf 119311441649815)) (node (lf 3482023) (lf 8781650087062056714310) (lf 3482023) (lf 3482023))) (node (node (lf 14161240211) (lf 1080966172666970140) (lf 14161240211) (lf 14161240211)) (node (lf 34638576148511) (lf 963872581281824826) (lf 34638576148511) (lf 34638576148511)) (node (lf 6913040483) (lf 1103489672254357546) (lf 6913040483) (lf 6913040483)) (lf 3277119)) (node (node (lf 4228112411) (lf 125356540198966) (lf 4228112411) (lf 4228112411)) (node (lf 15503909063) (lf 1035945568885276758) (lf 15503909063) (lf 15503909063)) (node (lf 7315742797) (lf 1103512765085892696) (lf 7315742797) (lf 7315742797)) (lf 3252619)) (node (node (lf 783720904639398026) (lf 8855247897879028072492) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989319) (lf 1130500272620437512) (lf 6375989319) (lf 6375989319)) (node (lf 958565) (lf 8191147084731138834454) (lf 958565) (lf 958565)) (lf 16107233392)))) (node (node (node (node (lf 548883) (lf 954863185621057590) (lf 548883) (lf 548883)) (node (lf 792728653582860428) (lf 9150503889449974857772) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396716473473078771788) (lf 1130488178260787212) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 16712130743) (lf 8191102050933888303130) (lf 16712130743) (lf 16712130743))) (node (node (lf 1663115) (lf 786460) (lf 1663115) (lf 1663115)) (node (lf 4228309015) (lf 8412634131997808754742) (lf 4228309015) (lf 4228309015)) (node (lf 16711885013) (lf 1130522264061280282) (lf 16711885013) (lf 16711885013)) (lf 3162391)) (node (node (lf 10256777031044682629126) (lf 125351037190172) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 6644359235) (lf 8486466156383682871372) (lf 6644359235) (lf 6644359235)) (node (lf 9003074083391570215076) (lf 1130522265537675312) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244369)) (node (node (lf 12013887651) (lf 136353133035596) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 136347495776346) (lf 1663051) (lf 1663051)) (node (lf 131957436235982) (lf 7305577262904345001996) (lf 131957436235982) (lf 131957436235982)) (lf 3473791))) (node (node (node (lf 1597587) (lf 112159515033676) (lf 1597587) (lf 1597587)) (node (lf 11879702699) (lf 1080958476085968940) (lf 11879702699) (lf 11879702699)) (node (lf 14430134467) (lf 1103512759985618956) (lf 14430134467) (lf 14430134467)) (node (lf 2056429) (lf 8781650069469870669862) (lf 2056429) (lf 2056429))) (node (node (lf 253959) (lf 1080958476085461020) (lf 253959) (lf 253959)) (node (lf 20938407988) (lf 8855401025763917086774) (lf 20938407988) (lf 20938407988)) (node (lf 6241869901) (lf 1103500666968145956) (lf 6241869901) (lf 6241869901)) (lf 3211559)) (node (node (lf 1777813) (lf 102266124582956) (lf 1777813) (lf 1777813)) (node (lf 13758931139) (lf 963886874932985940) (lf 13758931139) (lf 13758931139)) (node (lf 131407143526599) (lf 1103492972534120516) (lf 131407143526599) (lf 131407143526599)) (lf 3375457)) (node (node (lf 1026919682631049378) (lf 786522) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535388921925) (lf 1117024657037197418) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507191877809) (lf 8781650055176219508748) (lf 132507191877809) (lf 132507191877809)) (lf 12080734260))) (node (node (node (lf 13221568645) (lf 1035945571368353878) (lf 13221568645) (lf 13221568645)) (node (lf 11879702701) (lf 7822338320538517733428) (lf 11879702701) (lf 11879702701)) (node (lf 48934106587207) (lf 1130488178931875862) (lf 48934106587207) (lf 48934106587207)) (node (lf 210014103650366) (lf 7969930293024530235454) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 5436219409) (lf 100061598367772) (lf 5436219409) (lf 5436219409)) (node (lf 1126004372998078634) (lf 9150620988537844842550) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6376087631) (lf 1130514568285077542) (lf 6376087631) (lf 6376087631)) (lf 3375413)) (node (node (lf 12483518602) (lf 12080332852) (lf 12483518602) (lf 12483518602)) (node (lf 8412670172895966150788) (lf 1035944469642133588) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030211084363) (lf 1103496271471706186) (lf 61030211084363) (lf 61030211084363)) (lf 3441003)) (node (node (lf 1035927981531652230) (lf 131956831289446) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8707800064226900869260) (lf 1130484879457419272) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056439) (lf 8191048005539336503318) (lf 2056439) (lf 2056439)) (lf 1138778))) (node (node (node (lf 1630343) (lf 1080989264223535204) (lf 1630343) (lf 1630343)) (node (lf 12550824099) (lf 1035926877187604532) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061571270) (lf 1103503964563554326) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227913) (lf 8781650092559614853200) (lf 3227913) (lf 3227913))) (node (node (lf 46732801122323) (lf 1035940071326973980) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228309039) (lf 102261695660090) (lf 4228309039) (lf 4228309039)) (node (lf 6913024067) (lf 1130514568553513002) (lf 6913024067) (lf 6913024067)) (lf 3178821)) (node (node (lf 6375858207) (lf 136351656640566) (lf 6375858207) (lf 6375858207)) (node (lf 1630405) (lf 8486529212276024311894) (lf 1630405) (lf 1630405)) (node (lf 7584194605) (lf 5460866824533992112136) (lf 7584194605) (lf 7584194605)) (lf 3449251)) (node (node (lf 1417261) (lf 819749696221659180) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 1130511267736879112) (lf 14027448519) (lf 14027448519)) (node (lf 2007269) (lf 8191210135125922136086) (lf 2007269) (lf 2007269)) (lf 16643981323)))) (node (node (node (node (lf 1138821) (lf 100064886997046) (lf 1138821) (lf 1138821)) (node (lf 1062946280693858444) (lf 954857686116761644) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12396716473473078771728) (lf 1103475376589717516) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2039929) (lf 7969885237237047148570) (lf 2039929) (lf 2039929))) (node (node (lf 80999653353768227677749252) (lf 16107044892) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34638307581975) (lf 9150503894947532996662) (lf 34638307581975) (lf 34638307581975)) (node (lf 52233044189259) (lf 1130494776941264932) (lf 52233044189259) (lf 52233044189259)) (lf 3293463)) (node (node (lf 12282159251) (lf 125351037239324) (lf 12282159251) (lf 12282159251)) (node (lf 13624713411) (lf 1035940071327137868) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 1130534360165761072) (lf 61029808136231) (lf 61029808136231)) (lf 3391829)) (node (node (lf 55528894275619) (lf 125358553464916) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979607107) (lf 126450951569504) (lf 58829979607107) (lf 58829979607107)) (node (lf 1080995317645164718) (lf 8191020978444014092300) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1105948))) (node (node (node (lf 872488965) (lf 963886877818667092) (lf 872488965) (lf 872488965)) (node (lf 11745452199) (lf 7896026217641687826484) (lf 11745452199) (lf 11745452199)) (node (lf 48933972254741) (lf 1130494775867523092) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105565) (lf 8781650071668893925418) (lf 2105565) (lf 2105565))) (node (node (lf 81605370723245044590002182) (lf 954862082686615580) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638710399019) (lf 100062672404534) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510321693) (lf 1130534359360454692) (lf 6510321693) (lf 6510321693)) (lf 3326247)) (node (node (lf 32437673631771) (lf 11543461932) (lf 32437673631771) (lf 32437673631771)) (node (lf 125907840311491) (lf 8855401042256591503444) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941351) (lf 1130525565414785092) (lf 135805726941351) (lf 135805726941351)) (lf 3514795)) (node (node (lf 1368103) (lf 16107044954) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 137999716098084) (lf 42336231399437) (lf 42336231399437)) (node (lf 9445818464107209818288) (lf 8781325800401094754324) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 12214951990))) (node (node (node (lf 11074183301) (lf 9328918618) (lf 11074183301) (lf 11074183301)) (node (lf 131953275027628) (lf 9150539922645040398388) (lf 131953275027628) (lf 131953275027628)) (node (lf 52232641470535) (lf 1130496975025029142) (lf 52232641470535) (lf 52232641470535)) (node (lf 3187075) (lf 8191291225207982391364) (lf 3187075) (lf 3187075))) (node (node (lf 1812127763) (lf 100062672109596) (lf 1812127763) (lf 1812127763)) (node (lf 4094124085) (lf 8486421110491804434490) (lf 4094124085) (lf 4094124085)) (node (lf 1827022) (lf 1130522264866586662) (lf 1827022) (lf 1827022)) (lf 3211577)) (node (node (lf 33537051025429) (lf 12080463924) (lf 33537051025429) (lf 33537051025429)) (node (lf 12027736550504384708614) (lf 1117009263874359380) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 61030076801067) (lf 1130534361910591562) (lf 61030076801067) (lf 61030076801067)) (lf 3408241)) (node (node (lf 32438747488291) (lf 136355548954736) (lf 32438747488291) (lf 32438747488291)) (node (lf 1695823) (lf 1130488177992351752) (lf 1695823) (lf 1695823)) (node (lf 2056419) (lf 7674611229068567592982) (lf 2056419) (lf 2056419)) (lf 1138784))) (node (node (node (lf 1188959098322862084) (lf 1117019160754192486) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3557187621) (lf 9150620987438333214772) (lf 3557187621) (lf 3557187621)) (node (lf 9076798002144061472918) (lf 1130494776270176282) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3178765)) (node (node (lf 10182836931262867980292) (lf 963886874261880860) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12819292335) (lf 1026922976736215098) (lf 12819292335) (lf 12819292335)) (node (lf 15369789603) (lf 1130525563669954602) (lf 15369789603) (lf 15369789603)) (lf 3211591)) (node (node (lf 2886000675) (lf 12483035194) (lf 2886000675) (lf 2886000675)) (node (lf 14027382921) (lf 9150621006130030886998) (lf 14027382921) (lf 14027382921)) (node (lf 16175177957) (lf 8191246156226359771144) (lf 16175177957) (lf 16175177957)) (lf 3219847)) (node (node (lf 59926672416811) (lf 7527109346167288709164) (lf 59926672416811) (lf 59926672416811)) (node (lf 14966972619) (lf 1130514566271811592) (lf 14966972619) (lf 14966972619)) (node (lf 991351) (lf 8781532967083465801750) (lf 991351) (lf 991351)) (lf 94567328989228))))) (node (node (node (node (node (lf 286725) (lf 954862086377865268) (lf 286725) (lf 286725)) (node (lf 90673421238057828838834188) (lf 837764095804915756) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8781650092566125297862) (lf 1130525561388253192) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974935) (lf 7969930271034297679894) (lf 974935) (lf 974935))) (node (node (lf 106507) (lf 12080021532) (lf 106507) (lf 106507)) (node (lf 99517816152213) (lf 837769592289312822) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769431) (lf 1103489671180615706) (lf 66526963769431) (lf 66526963769431)) (lf 3211535)) (node (node (lf 14295408773) (lf 117653784674332) (lf 14295408773) (lf 14295408773)) (node (lf 17181425840) (lf 1116994970223198266) (lf 17181425840) (lf 17181425840)) (node (lf 13134604257418382426180) (lf 1130511270421233712) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3162443)) (node (node (lf 11208532131) (lf 136351925076026) (lf 11208532131) (lf 11208532131)) (node (lf 1777861) (lf 126450683084890) (lf 1777861) (lf 1777861)) (node (lf 15906480301) (lf 5682263784414951669772) (lf 15906480301) (lf 15906480301)) (lf 3473789))) (node (node (node (lf 1204359) (lf 102263910252602) (lf 1204359) (lf 1204359)) (node (lf 7449485359) (lf 94565114265644) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 1103489670241091596) (lf 1728595) (lf 1728595)) (node (lf 2056379) (lf 7969786164642314584102) (lf 2056379) (lf 2056379))) (node (node (lf 112159649513604) (lf 954857684640038940) (lf 112159649513604) (lf 112159649513604)) (node (lf 855784546461073558) (lf 8486457137089800208438) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 52232909840411) (lf 1130507971080994852) (lf 52232909840411) (lf 52232909840411)) (lf 3326235)) (node (node (lf 1237141) (lf 1117018059967332380) (lf 1237141) (lf 1237141)) (node (lf 1613893) (lf 8855464088253328293964) (lf 1613893) (lf 1613893)) (node (lf 15504007367) (lf 1130514569895690302) (lf 15504007367) (lf 15504007367)) (lf 3359067)) (node (node (lf 125905692565667) (lf 14362034262) (lf 125905692565667) (lf 125905692565667)) (node (lf 113813212455107) (lf 9150621013826612281444) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129856716849) (lf 7674521151578461880332) (lf 62129856716849) (lf 62129856716849)) (lf 125351036682251))) (node (node (node (lf 2483134469) (lf 1117009265149542484) (lf 2483134469) (lf 2483134469)) (node (lf 16040583343) (lf 7822257255745224917044) (lf 16040583343) (lf 16040583343)) (node (lf 121510330671253) (lf 1130512368053829652) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986864223) (lf 8191246178216592326704) (lf 7986864223) (lf 7986864223))) (node (node (lf 1695919) (lf 1035926877187244060) (lf 1695919) (lf 1695919)) (node (lf 34638576050203) (lf 1080963973644025910) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832795852) (lf 1103486373450989606) (lf 14832795852) (lf 14832795852)) (lf 3309867)) (node (node (lf 50031738740763) (lf 131952938975276) (lf 50031738740763) (lf 50031738740763)) (node (lf 15369674949) (lf 116555346870356) (lf 15369674949) (lf 15369674949)) (node (lf 1892581) (lf 1103496271203270726) (lf 1892581) (lf 1892581)) (lf 3506533)) (node (node (lf 10847144912193109417990) (lf 16107044960) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912724082829) (lf 138002266234954) (lf 114912724082829) (lf 114912724082829)) (node (lf 679987) (lf 7674755343157132083220) (lf 679987) (lf 679987)) (lf 14227767307))) (node (node (node (lf 73735) (lf 131950724382810) (lf 73735) (lf 73735)) (node (lf 12282405043) (lf 8855401024664405458996) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748167) (lf 1103489670912180246) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260675) (lf 8781587036667273412678) (lf 3260675) (lf 3260675))) (node (node (lf 12013723795) (lf 102261024309276) (lf 12013723795) (lf 12013723795)) (node (lf 4094009373) (lf 954865382698156090) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401457348696) (lf 1103478677137915946) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3473723)) (node (node (lf 85837127663780156267462668) (lf 117659958689846) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15503777987) (lf 1080981565830021206) (lf 15503777987) (lf 15503777987)) (node (lf 1941613) (lf 1130534362313244752) (lf 1941613) (lf 1941613)) (lf 3391859)) (node (node (lf 90068884532267569981440010) (lf 810742496966901804) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302214727) (lf 1103475376321282056) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 7305703369191469744150) (lf 1728691) (lf 1728691)) (lf 15436177510)))) (node (node (node (node (lf 286731) (lf 837769590141796359) (lf 286731) (lf 286731)) (node (lf 95119232770189) (lf 8412634126500250615852) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192781) (lf 1103463281961631756) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986667575) (lf 8781623039076013375510) (lf 7986667575) (lf 7986667575))) (node (node (lf 1155211) (lf 14227767324) (lf 1155211) (lf 1155211)) (node (lf 134152566636692) (lf 7896125297933001785398) (lf 134152566636692) (lf 134152566636692)) (node (lf 14564384981) (lf 1103492969715548186) (lf 14564384981) (lf 14564384981)) (lf 3326223)) (node (node (lf 1237015) (lf 1080981565829988380) (lf 1237015) (lf 1237015)) (node (lf 6644342851) (lf 9150539935839179931724) (lf 6644342851) (lf 6644342851)) (node (lf 15369789637) (lf 1103496269726875696) (lf 15369789637) (lf 15369789637)) (lf 3490125)) (node (node (lf 11476983971) (lf 125358016593996) (lf 11476983971) (lf 11476983971)) (node (lf 1712265) (lf 126450951569498) (lf 1712265) (lf 1712265)) (node (lf 7584211047) (lf 6493920523659648335884) (lf 7584211047) (lf 7584211047)) (lf 3383707))) (node (node (node (lf 1335435) (lf 112159514902604) (lf 1335435) (lf 1335435)) (node (lf 4228243495) (lf 1026915280154820652) (lf 4228243495) (lf 4228243495)) (node (lf 14430150867) (lf 1103496267310956556) (lf 14430150867) (lf 14430150867)) (node (lf 761917) (lf 8781505954281794551846) (lf 761917) (lf 761917))) (node (node (lf 253969) (lf 1026915279751708700) (lf 253969) (lf 253969)) (node (lf 1107989974220062870) (lf 963870382258569270) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1810525) (lf 1103492970386636836) (lf 1810525) (lf 1810525)) (lf 3195173)) (node (node (lf 1777815) (lf 1117024657037197340) (lf 1777815) (lf 1777815)) (node (lf 11953868503918561476612) (lf 1080976068272013388) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16577781959) (lf 1130534361105285182) (lf 16577781959) (lf 16577781959)) (lf 3490139)) (node (node (lf 125905692565637) (lf 14362165334) (lf 125905692565637) (lf 125905692565637)) (node (lf 112163810721930) (lf 1080990361923174502) (lf 112163810721930) (lf 112163810721930)) (node (lf 1657386792527724592) (lf 7453250294686092181516) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 11543863340))) (node (node (node (lf 4630814725) (lf 117657073090646) (lf 4630814725) (lf 4630814725)) (node (lf 11216124826914795126800) (lf 837768493851426868) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9003002017000365523092) (lf 1103503964429336596) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 210014640652382) (lf 8781650074967428808752) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 5435957261) (lf 837769590141796380) (lf 5435957261) (lf 5435957261)) (node (lf 11584825526706189451290) (lf 9150611981338590085174) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6510338135) (lf 1103490771497566246) (lf 6510338135) (lf 6510338135)) (lf 3244337)) (node (node (lf 85232590957989897477251082) (lf 112162266251316) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 117111747289221) (lf 1026937270387376212) (lf 117111747289221) (lf 117111747289221)) (node (lf 2040037) (lf 1130525565549002822) (lf 2040037) (lf 2040037)) (lf 3457383)) (node (node (lf 819750800901554310) (lf 131956697071716) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793800333) (lf 1103458883646619656) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007267) (lf 8781650059574266019860) (lf 2007267) (lf 2007267)) (lf 14362001419))) (node (node (node (lf 1122439) (lf 136348502524000) (lf 1122439) (lf 1122439)) (node (lf 12550856883) (lf 1035926877187555380) (lf 12550856883) (lf 12550856883)) (node (lf 122609976631495) (lf 1103496267982045206) (lf 122609976631495) (lf 122609976631495)) (node (lf 3514795) (lf 8191327257303536304202) (lf 3514795) (lf 3514795))) (node (node (lf 7748434236364146507923) (lf 1116994970222805020) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228341815) (lf 9150548933142830039098) (lf 4228341815) (lf 4228341815)) (node (lf 7181475939) (lf 1130511270018580522) (lf 7181475939) (lf 7181475939)) (lf 3309887)) (node (node (lf 6375596059) (lf 126456051843126) (lf 6375596059) (lf 6375596059)) (node (lf 127008023044291) (lf 117654858498134) (lf 127008023044291) (lf 127008023044291)) (node (lf 7315742765) (lf 1130534362850115672) (lf 7315742765) (lf 7315742765)) (lf 3375481)) (node (node (lf 837765199746654346) (lf 9150395803058917769260) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7449731143) (lf 1103486371437723656) (lf 7449731143) (lf 7449731143)) (node (lf 958549) (lf 8781442895090918227990) (lf 958549) (lf 958549)) (lf 16107266160)))) (node (node (node (node (lf 548899) (lf 954863185889493046) (lf 548899) (lf 548899)) (node (lf 1062946280693907620) (lf 7896161321232462676012) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12396644407632502292496) (lf 1103472078054785036) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16577781975) (lf 8781415875692177211418) (lf 16577781975) (lf 16577781975))) (node (node (lf 1155085) (lf 15301640220) (lf 1155085) (lf 1155085)) (node (lf 3691307031) (lf 8486421108292781178934) (lf 3691307031) (lf 3691307031)) (node (lf 1777877) (lf 1130525562596212762) (lf 1777877) (lf 1777877)) (lf 3211543)) (node (node (lf 10256777044238822162438) (lf 126450683035676) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 5570650179) (lf 9150548943038434689100) (lf 5570650179) (lf 5570650179)) (node (lf 1892455) (lf 1103503966308384816) (lf 1892455) (lf 1892455)) (lf 3293521)) (node (node (lf 15235113123) (lf 117661971955796) (lf 15235113123) (lf 15235113123)) (node (lf 50032947060803) (lf 1117024657037197402) (lf 50032947060803) (lf 50032947060803)) (node (lf 131957436235950) (lf 7453151215494289850380) (lf 131957436235950) (lf 131957436235950)) (lf 3506559))) (node (node (node (lf 1597603) (lf 1080976070084001868) (lf 1597603) (lf 1597603)) (node (lf 11879702695) (lf 1116987273641803820) (lf 11879702695) (lf 11879702695)) (node (lf 14430134419) (lf 1130534357749841932) (lf 14430134419) (lf 14430134419)) (node (lf 2056413) (lf 7969786166841337839658) (lf 2056413) (lf 2056413))) (node (node (lf 385055) (lf 1116987273641295900) (lf 385055) (lf 385055)) (node (lf 171531867439156) (lf 9150548930943806783542) (lf 171531867439156) (lf 171531867439156)) (node (lf 6241869853) (lf 1103503965503078436) (lf 6241869853) (lf 6241869853)) (lf 3227943)) (node (node (lf 1777801) (lf 112161729380396) (lf 1777801) (lf 1777801)) (node (lf 14295802051) (lf 8412679184486756958292) (lf 14295802051) (lf 14295802051)) (node (lf 131407143526567) (lf 1103496271069052996) (lf 131407143526567) (lf 131407143526567)) (lf 3408225)) (node (node (lf 1026915284114751620) (lf 15301640282) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 51132727140427) (lf 137997837049864) (lf 51132727140427) (lf 51132727140427)) (node (lf 16175177905) (lf 6272568606372032331796) (lf 16175177905) (lf 16175177905)) (lf 12214255623))) (node (node (node (lf 10000375941) (lf 117657073172566) (lf 10000375941) (lf 10000375941)) (node (lf 132503030849709) (lf 8486421107193269551156) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232775721031) (lf 1130493676490096662) (lf 52232775721031) (lf 52232775721031)) (node (lf 2105593) (lf 8191291221909447508030) (lf 2105593) (lf 2105593))) (node (node (lf 1204243) (lf 100062001020956) (lf 1204243) (lf 1204243)) (node (lf 1126004372998078618) (lf 1080963973644107830) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6376087583) (lf 1103496269055787046) (lf 6376087583) (lf 6376087583)) (lf 3424565)) (node (node (lf 102264984453258) (lf 12080382004) (lf 102264984453258) (lf 102264984453258)) (node (lf 1630279) (lf 8855473099850629562452) (lf 1630279) (lf 1630279)) (node (lf 61030211084331) (lf 1130517869235929162) (lf 61030211084331) (lf 61030211084331)) (lf 3457387)) (node (node (lf 8486322024707295297670) (lf 136354877866086) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707854109071898132620) (lf 1103464381204840456) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023651) (lf 8781343815899115896854) (lf 2023651) (lf 2023651)) (lf 786439))) (node (node (node (lf 1122313) (lf 1117018061242564708) (lf 1122313) (lf 1122313)) (node (lf 12550824083) (lf 1080962874132398132) (lf 12550824083) (lf 12550824083)) (node (lf 8191327264458147414166) (lf 1130525562327777302) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260681) (lf 8781650096957661364312) (lf 3260681) (lf 3260681))) (node (node (lf 46731190509573) (lf 112157300195356) (lf 46731190509573) (lf 46731190509573)) (node (lf 4228309023) (lf 1080966172667232314) (lf 4228309023) (lf 4228309023)) (node (lf 6913024035) (lf 1130517867088445482) (lf 6913024035) (lf 6913024035)) (lf 3195205)) (node (node (lf 1335331) (lf 112162668904506) (lf 1335331) (lf 1335331)) (node (lf 13356277897) (lf 9150611998930776129622) (lf 13356277897) (lf 13356277897)) (node (lf 7315693645) (lf 7674476113383164837896) (lf 7315693645) (lf 7315693645)) (lf 3473785)) (node (node (lf 26941055131685) (lf 819749696624312364) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966989007) (lf 1103490769484300296) (lf 14966989007) (lf 14966989007)) (node (lf 2007253) (lf 8781505945485701529622) (lf 2007253) (lf 2007253)) (lf 16644137080)))) (node (node (node (node (lf 1204357) (lf 100064887046198) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 8855392013067104190508) (lf 1433647) (lf 1433647)) (node (lf 14027448525) (lf 1130496974353940492) (lf 14027448525) (lf 14027448525)) (node (lf 8121147481) (lf 7969903251635556663322) (lf 8121147481) (lf 8121147481))) (node (node (lf 81000833945388945089052676) (lf 16643981340) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 65425170161703) (lf 7896161326730020814902) (lf 65425170161703) (lf 65425170161703)) (node (lf 52233044189211) (lf 1103475378200330276) (lf 52233044189211) (lf 52233044189211)) (lf 3326231)) (node (node (lf 14429642899) (lf 126450683084828) (lf 14429642899) (lf 14429642899)) (node (lf 13624729795) (lf 112157300359244) (lf 13624729795) (lf 13624729795)) (node (lf 65427854647335) (lf 1130511271360757822) (lf 65427854647335) (lf 65427854647335)) (lf 3424597)) (node (node (lf 55528894341157) (lf 126458065109076) (lf 55528894341157) (lf 55528894341157)) (node (lf 99739700883462732043010058) (lf 1080990361923141728) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407076245678) (lf 8781316788803793485836) (lf 131407076245678) (lf 131407076245678)) (lf 1138716))) (node (node (node (lf 1409359877) (lf 116557293027412) (lf 1409359877) (lf 1409359877)) (node (lf 12819226795) (lf 819754094268170292) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726248130400632900) (lf 1130496974890811412) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007277) (lf 7969849220534656024624) (lf 2007277) (lf 2007277))) (node (node (lf 1433739) (lf 963869282075574300) (lf 1433739) (lf 1433739)) (node (lf 34638710399003) (lf 1080963973643976758) (lf 34638710399003) (lf 34638710399003)) (node (lf 6241820749) (lf 1103475378334548006) (lf 6241820749) (lf 6241820749)) (lf 3162411)) (node (node (lf 32437539397651) (lf 11543511084) (lf 32437539397651) (lf 32437539397651)) (node (lf 125908377182403) (lf 9150548947436481200212) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143297191) (lf 1103512763743715396) (lf 131407143297191) (lf 131407143297191)) (lf 3375461)) (node (node (lf 56628540203047) (lf 16643981402) (lf 56628540203047) (lf 56628540203047)) (node (lf 59928820162629) (lf 138000118751274) (lf 59928820162629) (lf 59928820162629)) (node (lf 974947) (lf 7969687075554907602964) (lf 974947) (lf 974947)) (lf 12483354682))) (node (node (node (lf 13221666949) (lf 125353654517850) (lf 13221666949) (lf 13221666949)) (node (lf 1466419) (lf 963869282344288308) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 1103478675795738646) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195139) (lf 8781587035567761784900) (lf 3195139) (lf 3195139))) (node (node (lf 3422773267) (lf 1080963973643681820) (lf 3422773267) (lf 3422773267)) (node (lf 4094124077) (lf 918836585679126586) (lf 4094124077) (lf 4094124077)) (node (lf 14967029966) (lf 1103503965637296166) (lf 14967029966) (lf 14967029966)) (lf 3309881)) (node (node (lf 51129237069837) (lf 131953475846196) (lf 51129237069837) (lf 51129237069837)) (node (lf 12027736550504854511622) (lf 9150666041026793046100) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 61030076604459) (lf 1103500669920936016) (lf 61030076604459) (lf 61030076604459)) (lf 3441009)) (node (node (lf 58827831894059) (lf 6862999537914772619308) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465227) (lf 1103472077786349576) (lf 5436465227) (lf 5436465227)) (node (lf 2056403) (lf 7969759134248457289750) (lf 2056403) (lf 2056403)) (lf 15301927012))) (node (node (node (lf 145136138895364) (lf 131950724382826) (lf 145136138895364) (lf 145136138895364)) (node (lf 4094074917) (lf 9150666023434607001652) (lf 4094074917) (lf 4094074917)) (node (lf 9076798001593970114710) (lf 765696606900404250) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195149)) (node (node (lf 12147925139) (lf 116554273030172) (lf 12147925139) (lf 12147925139)) (node (lf 105015844192430) (lf 9150611983537613340730) (lf 105015844192430) (lf 105015844192430)) (node (lf 15504007363) (lf 1103512761998884906) (lf 15504007363) (lf 15504007363)) (lf 3227975)) (node (node (lf 3422871587) (lf 125356808634426) (lf 3422871587) (lf 3422871587)) (node (lf 1777863) (lf 1080981565830152278) (lf 1777863) (lf 1777863)) (node (lf 16175177933) (lf 8781587002582412951560) (lf 16175177933) (lf 16175177933)) (lf 3375485)) (node (node (lf 33538124898341) (lf 7822257251347178405932) (lf 33538124898341) (lf 33538124898341)) (node (lf 16040714443) (lf 1103496267042521096) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 7674737329858134196246) (lf 8121147495) (lf 8121147495)) (lf 1080958477897957420))))) (node (node (node (node (node (lf 548869) (lf 963869285364187188) (lf 548869) (lf 548869)) (node (lf 97318390292645) (lf 8855274919476792344620) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 1103512759717183496) (lf 1712209) (lf 1712209)) (node (lf 974903) (lf 8191291199919214952470) (lf 974903) (lf 974903))) (node (node (lf 221195) (lf 12214255644) (lf 221195) (lf 221195)) (node (lf 134152566751396) (lf 837769592691966006) (lf 134152566751396) (lf 134152566751396)) (node (lf 66526963769429) (lf 1130511268944838682) (lf 66526963769429) (lf 66526963769429)) (lf 3244303)) (node (node (lf 14295670933) (lf 117654187327516) (lf 14295670933) (lf 14295670933)) (node (lf 1597507) (lf 9150666026733141884986) (lf 1597507) (lf 1597507)) (node (lf 13134604257418382426148) (lf 1103490772168654896) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3195211)) (node (node (lf 11476967587) (lf 116561923440716) (lf 11476967587) (lf 11476967587)) (node (lf 14564237449) (lf 131948912312410) (lf 14564237449) (lf 14564237449)) (node (lf 1957999) (lf 6051198665889813790732) (lf 1957999) (lf 1957999)) (lf 3506557))) (node (node (node (lf 1335431) (lf 102263910301754) (lf 1335431) (lf 1335431)) (node (lf 3154468903) (lf 1080958476085837868) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 1103490769752735756) (lf 5839167571) (lf 5839167571)) (node (lf 958525) (lf 7305766428382346068006) (lf 958525) (lf 958525))) (node (node (lf 918828891447050372) (lf 963864884028997660) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1107989974220161190) (lf 954863183674900534) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 50033349713947) (lf 1103489671851704356) (lf 50033349713947) (lf 50033349713947)) (lf 3391773)) (node (node (lf 10134659209) (lf 126450951569436) (lf 10134659209) (lf 10134659209)) (node (lf 55531042021443) (lf 9150611993433217990732) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504007335) (lf 1130517868430622782) (lf 15504007335) (lf 15504007335)) (lf 3391835)) (node (node (lf 125906229436579) (lf 14362083414) (lf 125906229436579) (lf 125906229436579)) (node (lf 927853687049044106) (lf 1080989262411546724) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129722499121) (lf 8781325796003048243212) (lf 62129722499121) (lf 62129722499121)) (lf 125353654517788))) (node (node (node (lf 4630618117) (lf 117656804606038) (lf 4630618117) (lf 4630618117)) (node (lf 1450033) (lf 7896044232040197341236) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406084) (lf 1103496267847827476) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986864191) (lf 8781541988576371720240) (lf 7986864191) (lf 7986864191))) (node (node (lf 113261375733894) (lf 98963160465436) (lf 113261375733894) (lf 113261375733894)) (node (lf 32439015923739) (lf 1116992771199860790) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 1130507971215212582) (lf 1826911) (lf 1826911)) (lf 3457325)) (node (node (lf 50031738707987) (lf 136350985551916) (lf 50031738707987) (lf 50031738707987)) (node (lf 14295801989) (lf 1080980466318442580) (lf 14295801989) (lf 14295801989)) (node (lf 1974503) (lf 1130517868967493702) (lf 1974503) (lf 1974503)) (lf 3359079)) (node (node (lf 88859811120685952352403462) (lf 16643981408) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713566560397) (lf 138002668888144) (lf 112713566560397) (lf 112713566560397)) (node (lf 13651122103079349665842) (lf 8191291198819703324692) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 14228217940))) (node (node (node (lf 188423) (lf 136348770959450) (lf 188423) (lf 188423)) (node (lf 12550840499) (lf 9150548929844295155764) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881991) (lf 1103490770423824406) (lf 122610110881991) (lf 122610110881991)) (node (lf 3318163) (lf 8191327255104513048646) (lf 3318163) (lf 3318163))) (node (node (lf 14161207443) (lf 1035930175722176540) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 9150539925943575281722) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348688) (lf 1130500274902138922) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3522875)) (node (node (lf 10478164998020038557708) (lf 12214550582) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 14430101703) (lf 1117010363385856086) (lf 14430101703) (lf 14430101703)) (node (lf 7584194667) (lf 1103503968992739416) (lf 7584194667) (lf 7584194667)) (lf 3473779)) (node (node (lf 96218878664867) (lf 810742497369554988) (lf 96218878664867) (lf 96218878664867)) (node (lf 6375989323) (lf 1130496974085505032) (lf 6375989323) (lf 6375989323)) (node (lf 9224480056518695862450) (lf 7674638250666331865110) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1106026)))) (node (node (node (node (lf 548875) (lf 837769595577647158) (lf 548875) (lf 548875)) (node (lf 97318390243469) (lf 918828889097732140) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843418129) (lf 1130484879725854732) (lf 62127843418129) (lf 62127843418129)) (node (lf 16712130791) (lf 8781650060673777647638) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269899) (lf 14362001436) (lf 1269899) (lf 1269899)) (node (lf 1499191) (lf 918834385582129206) (lf 1499191) (lf 1499191)) (node (lf 16711885015) (lf 1130514567479771162) (lf 16711885015) (lf 16711885015)) (lf 3178773)) (node (node (lf 47832447049751) (lf 1117010363385823260) (lf 47832447049751) (lf 47832447049751)) (node (lf 5033746499) (lf 963882476483821644) (lf 5033746499) (lf 5033746499)) (node (lf 15369789605) (lf 1130517867491098672) (lf 15369789605) (lf 15369789605)) (lf 3178833)) (node (node (lf 12013854883) (lf 13691076684) (lf 12013854883) (lf 12013854883)) (node (lf 1777801) (lf 1080990361923141722) (lf 1777801) (lf 1777801)) (node (lf 7449960551) (lf 7010429357724455305228) (lf 7449960551) (lf 7449960551)) (lf 3408255))) (node (node (node (lf 1597579) (lf 112159514951756) (lf 1597579) (lf 1597579)) (node (lf 7449468967) (lf 8855464070661142249516) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 1130517865075179532) (lf 14295916739) (lf 14295916739)) (node (lf 1711431637323710524) (lf 8191327237512327004198) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 385041) (lf 1035922479140667420) (lf 385041) (lf 385041)) (node (lf 9076653868811560468630) (lf 8486466144289054965814) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321755) (lf 1130514568150859812) (lf 6510321755) (lf 6510321755)) (lf 3309861)) (node (node (lf 14563860617) (lf 98967589650476) (lf 14563860617) (lf 14563860617)) (node (lf 11953940561512599404548) (lf 1117004865827848268) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577781927) (lf 1103490773510832196) (lf 16577781927) (lf 16577781927)) (lf 3539291)) (node (node (lf 125906229436549) (lf 131955757547606) (lf 125906229436549) (lf 125906229436549)) (node (lf 113263322349706) (lf 1117019159479009382) (lf 113263322349706) (lf 113263322349706)) (node (lf 16175194321) (lf 7674638245168773726220) (lf 16175194321) (lf 16175194321)) (lf 12080701492))) (node (node (node (lf 9463472261) (lf 1026938372113596502) (lf 9463472261) (lf 9463472261)) (node (lf 1369155862660497424) (lf 8855274923874838855732) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 9003002018649834291348) (lf 1103512760522489876) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 210014640652350) (lf 7674728344649111994430) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 3288473609) (lf 954863182198259740) (lf 3288473609) (lf 3288473609)) (node (lf 105015911276715) (lf 1035927976967716918) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690001951) (lf 1130512369261789222) (lf 53332690001951) (lf 53332690001951)) (lf 3309873)) (node (node (lf 85232590957989897410068490) (lf 116560312827956) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125907840311429) (lf 8855464092651374805076) (lf 125907840311429) (lf 125907840311429)) (node (lf 2040049) (lf 1103512763877933126) (lf 2040049) (lf 2040049)) (lf 3359083)) (node (node (lf 1035923583015338118) (lf 136354743648356) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898132676) (lf 1130480481410842632) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007251) (lf 7010456384819777716246) (lf 2007251) (lf 2007251)) (lf 14362435670))) (node (node (node (lf 1237127) (lf 136348770959456) (lf 1237127) (lf 1237127)) (node (lf 12282388643) (lf 1080962874132348980) (lf 12282388643) (lf 12282388643)) (node (lf 135804653068487) (lf 1130517865746268182) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178761) (lf 8191327260602071187536) (lf 3178761) (lf 3178761))) (node (node (lf 1220629) (lf 954875276826345500) (lf 1220629) (lf 1220629)) (node (lf 4228341807) (lf 102261024571450) (lf 4228341807) (lf 4228341807)) (node (lf 6778806307) (lf 1103490771766001706) (lf 6778806307) (lf 6778806307)) (lf 3350935)) (node (node (lf 4228112407) (lf 12214681654) (lf 4228112407) (lf 4228112407)) (node (lf 8486466157489704943750) (lf 1080981565830070358) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584194661) (lf 1071978764957499486) (lf 7584194661) (lf 7584194661)) (lf 3408249)) (node (node (lf 837764100167843978) (lf 7527091331768779194412) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7449862223) (lf 1130507969201946632) (lf 7449862223) (lf 7449862223)) (node (lf 958517) (lf 7674701301061115166742) (lf 958517) (lf 958517)) (lf 16643981319)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963870384875814966) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062946280693907596) (lf 954857685445673004) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12396716465226540220432) (lf 1130493675819008012) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16577781943) (lf 7969786158045244817434) (lf 16577781943) (lf 16577781943))) (node (node (lf 24740152582149) (lf 15435874332) (lf 24740152582149) (lf 24740152582149)) (node (lf 7986405399) (lf 918834386655871030) (lf 7986405399) (lf 7986405399)) (node (lf 16711885013) (lf 1130534358689366042) (lf 16711885013) (lf 16711885013)) (lf 3227927)) (node (node (lf 10256777044239291965446) (lf 7114276892) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 6644392003) (lf 1035940071327088716) (lf 6644392003) (lf 6644392003)) (node (lf 56631493189671) (lf 1130525564072607792) (lf 56631493189671) (lf 56631493189671)) (lf 3342673)) (node (node (lf 8338730055520019054755) (lf 14227816532) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 1035953265466703968) (lf 58829979623499) (lf 58829979623499)) (node (lf 1080995317645164718) (lf 7674512144379207122956) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 3539327))) (node (node (node (lf 7158066364012550996100) (lf 1117004867103031372) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819243183) (lf 9150666019036560490540) (lf 12819243183) (lf 12819243183)) (node (lf 963886882651390098) (lf 1130485979774369812) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2105589) (lf 8191327239711350259754) (lf 2105589) (lf 2105589))) (node (node (lf 647199) (lf 819754091852234780) (lf 647199) (lf 647199)) (node (lf 20938948662) (lf 100062001315894) (lf 20938948662) (lf 20938948662)) (node (lf 6510321749) (lf 1130525563267301412) (lf 6510321749) (lf 6510321749)) (lf 3260711)) (node (node (lf 118757323341960) (lf 116559775957036) (lf 118757323341960) (lf 118757323341960)) (node (lf 15369543875) (lf 8486466160781729382484) (lf 15369543875) (lf 15369543875)) (node (lf 127008828350631) (lf 1130517868833275972) (lf 127008828350631) (lf 127008828350631)) (lf 3440993)) (node (node (lf 1026919682161262724) (lf 15435874394) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 59928820162635) (lf 137998105485324) (lf 59928820162635) (lf 59928820162635)) (node (lf 17248952497) (lf 6493929535256949604372) (lf 17248952497) (lf 17248952497)) (lf 12214919222))) (node (node (node (lf 11074117765) (lf 1117010364392734806) (lf 11074117765) (lf 11074117765)) (node (lf 16174686383) (lf 8855355988668131672116) (lf 16174686383) (lf 16174686383)) (node (lf 52232775720983) (lf 1103473178237517846) (lf 52232775720983) (lf 52232775720983)) (node (lf 2105585) (lf 8781623061066245931070) (lf 2105585) (lf 2105585))) (node (node (lf 1543675923) (lf 1026920777309929500) (lf 1543675923) (lf 1543675923)) (node (lf 1126004372998013082) (lf 1116992771199942710) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14967029966) (lf 1130517866820010022) (lf 14967029966) (lf 14967029966)) (lf 3522869)) (node (node (lf 102264984453258) (lf 125356405981236) (lf 102264984453258) (lf 102264984453258)) (node (lf 12027664488512300269574) (lf 9150621005030519259220) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 59930564976683) (lf 1130525565817438282) (lf 59930564976683) (lf 59930564976683)) (lf 3285391)) (node (node (lf 1400875) (lf 16107044970) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 1130485978969063432) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023635) (lf 7010510428015306260502) (lf 2023635) (lf 2023635)) (lf 1106016))) (node (node (node (lf 1188959098322862084) (lf 126453166194790) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 6863008549520194945170) (lf 9150611980239078457396) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061571222) (lf 1130534358420930582) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3293449)) (node (node (lf 46732801187861) (lf 1080976068271767580) (lf 46732801187861) (lf 46732801187861)) (node (lf 11732412989545260630046) (lf 1116994970223067194) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15504023779) (lf 1130522265135022122) (lf 15504023779) (lf 15504023779)) (lf 3227973)) (node (node (lf 2617548835) (lf 116560715481146) (lf 2617548835) (lf 2617548835)) (node (lf 14564335815) (lf 1035945569153761366) (lf 14564335815) (lf 14564335815)) (node (lf 7315693613) (lf 8191029983444245594120) (lf 7315693613) (lf 7315693613)) (lf 3506553)) (node (node (lf 33538393350187) (lf 8412535047308448284716) (lf 33538393350187) (lf 33538393350187)) (node (lf 16040730831) (lf 1130512367248523272) (lf 16040730831) (lf 16040730831)) (node (lf 2007221) (lf 7453367393773962166294) (lf 2007221) (lf 2007221)) (lf 810742500255236140)))) (node (node (node (node (lf 1335429) (lf 100064887128118) (lf 1335429) (lf 1335429)) (node (lf 3288719403) (lf 9150539918246993887276) (lf 3288719403) (lf 3288719403)) (node (lf 16174948559) (lf 1103478675124649996) (lf 16174948559) (lf 16174948559)) (node (lf 1693419988264583256) (lf 8191327230915257237530) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 81000834017446539126980612) (lf 810742494416699420) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015642841255) (lf 954863182601158710) (lf 105015642841255) (lf 105015642841255)) (node (lf 51133398212635) (lf 1130496975964553252) (lf 51133398212635) (lf 51133398212635)) (lf 3195163)) (node (node (lf 14429905047) (lf 7114326044) (lf 14429905047) (lf 14429905047)) (node (lf 14161600707) (lf 1080976068271931468) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012121219142) (lf 1103490773108179006) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3490133)) (node (node (lf 10773132750418740527108) (lf 14227947604) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 99740291179273090748661770) (lf 1117019159478976608) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974385) (lf 6272568601973985820684) (lf 1974385) (lf 1974385)) (lf 117656804573212))) (node (node (node (lf 2483101701) (lf 116557561462868) (lf 2483101701) (lf 2483101701)) (node (lf 16040452267) (lf 819754094670823476) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400632852) (lf 1103478675661520916) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007261) (lf 8191210149419573297200) (lf 2007261) (lf 2007261))) (node (node (lf 1695883) (lf 98962086723612) (lf 1695883) (lf 1695883)) (node (lf 33539064422427) (lf 1026920777310273590) (lf 33539064422427) (lf 33539064422427)) (node (lf 6241820701) (lf 1130496976098770982) (lf 6241820701) (lf 6241820701)) (lf 3195179)) (node (node (lf 50029725442067) (lf 125355869110316) (lf 50029725442067) (lf 50029725442067)) (node (lf 14295867589) (lf 116554675732564) (lf 14295867589) (lf 14295867589)) (node (lf 135805189808295) (lf 1130534361507938372) (lf 135805189808295) (lf 135805189808295)) (lf 3391845)) (node (node (lf 10846928735012479320070) (lf 15301640288) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388872717) (lf 138000521404464) (lf 44535388872717) (lf 44535388872717)) (node (lf 974931) (lf 7674638249566820237332) (lf 974931) (lf 974931)) (lf 12483387450))) (node (node (node (lf 13221798021) (lf 126452897726554) (lf 13221798021) (lf 13221798021)) (node (lf 3691421747) (lf 963869282746941492) (lf 3691421747) (lf 3691421747)) (node (lf 65427317907527) (lf 1130500273559961622) (lf 65427317907527) (lf 65427317907527)) (node (lf 3219847) (lf 8781650085962545086532) (lf 3219847) (lf 3219847))) (node (node (lf 5570256915) (lf 918836583665713180) (lf 5570256915) (lf 5570256915)) (node (lf 4094124061) (lf 9150503897146556252218) (lf 4094124061) (lf 4094124061)) (node (lf 14967029966) (lf 1130525563401519142) (lf 14967029966) (lf 14967029966)) (lf 3359035)) (node (node (lf 33537050976269) (lf 136351522422836) (lf 33537050976269) (lf 33537050976269)) (node (lf 98531217821735768159698950) (lf 1026938369496268886) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 58830516477995) (lf 1103503968455868496) (lf 58830516477995) (lf 58830516477995)) (lf 3457393)) (node (node (lf 90067113590792198824411146) (lf 7527082324569524437036) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465223) (lf 1130493675550572552) (lf 5436465223) (lf 5436465223)) (node (lf 2056371) (lf 8781415873493153955862) (lf 2056371) (lf 2056371)) (lf 15301959780))) (node (node (node (lf 145136608681990) (lf 136348770959466) (lf 145136608681990) (lf 145136608681990)) (node (lf 4094074901) (lf 7527109351664846848054) (lf 4094074901) (lf 4094074901)) (node (lf 1777753) (lf 1130496975293464602) (lf 1777753) (lf 1777753)) (lf 3244301)) (node (node (lf 14295408787) (lf 116554675683356) (lf 14295408787) (lf 14295408787)) (node (lf 1564849) (lf 1035930175990972474) (lf 1564849) (lf 1564849)) (node (lf 15504007331) (lf 1130534359763107882) (lf 15504007331) (lf 15504007331)) (lf 3260743)) (node (node (lf 6644097059) (lf 126456320278586) (lf 6644097059) (lf 6644097059)) (node (lf 1630345) (lf 1117010363385987158) (lf 1630345) (lf 1630345)) (node (lf 16175177901) (lf 8191327221019652587528) (lf 16175177901) (lf 16175177901)) (lf 3391869)) (node (node (lf 24741897609229) (lf 837764094731173932) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 1130517864806744072) (lf 14966972615) (lf 14966972615)) (node (lf 8121147479) (lf 7969885235038023893014) (lf 8121147479) (lf 8121147479)) (lf 1116987274916986924))))))
set_option maxRecDepth 524288 in
private def p32462 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x172c7af4009844a092478e86c90012019c035865b18b631a435e8ebb03c215746354c49810e022463f4c3981a6033c5ff4bd3830a015c2ef85cb1e260a240d843c98482023477b8071037218cc31285df0b9608547b382fd051e0a8414380c71e823c4c79c8f71125e0a042ef85dd01da310461b8c39044a05a404383db00ce036c78e80d3019e3dcc04685dd0bb62f4c624804f07e20fcc0538eaf07920c8a7b8cf751ee13ce679c8f751eee07d47bccc8102d2317a7bbcc7f02d2316a7bacc5502d231e279cc633042a3c4c7ba8f391ee13dd66408ca318be310406d8f729e2702347894f7380ce0a0415981111ede1b6279cc08d03ea31fc62d806701b6028c01c804f1e722f9a7b8c633042a02346518c5518f2036c05180670072013c79c8bde9edf1de43494f6d80ee3dae05d8f179e2e19ba7b4c46102311a863ab86a09ecf007c3198241011a3bdc10a80a29ec706744e54f579286163c4a04ef78c4a3d8a0dcc6330c4a3bdc7ab808d03723c0412082ff042a3d8e0c681f09ec31d642d54f01837232ec671817700d23bdc0f986330c4a3c0405680b505fe346c10a823d1eba0bf2780cf0105fe346a780c1b91976338c0bb8f57011a3bdc0f986330c4a091c1108215047a07c40188efb192e021c7b08f15019e3c046044f618c4a08f47ab808d03e2009c79ec3db018d3c5611080691e3906e67ab8ef7041e346c1068cff043e02240f986251e82325c78a824105fa0a8463b8f6100ce05a460480cf03713c567ab8ef7041e346c79e8c09041a33fc671817b00d23d8c0f98f149e673ccc3584f15819e3d0464b821f01123d9c32d86bd03be04ec0dccf151e3a359478881b89e7b3d5c77b820d19fe338c0bd8f41192e083c68d821f1e0301a40958c771e020a540b48f3c9ecb05a40884f639eae3d0464b8f65051e3bdc1078d1b1ec630240678065041a33fc10f8089011a07cc17d8f0d1ece031c32d83db0d623c74790816919c60a8463b4f67819e1b241244f659eae3bdc1078d1b1ec630240678065041a33fc10f81f30c4a0bf41208ce302f6092436486cd0cb6198c3588673037e0a5463b8065024a01dc01e8c509ec718942ee85d31ec2338c7b182fd018a04ac09a8c771ada136c14a8d7108ee115c4684f639ec2177c2e9812b05553d867ab805700da177c2e58241030a073c7afc131051215140db4f5d851e3d6e1248eb5037d3d663bc86b09eaf3bdc17f8f529eab1dec34f4f538c66189410b821b012208f47a8c18703e13bde7918cff05fe346c77b81f9186a02340fa8cbb1e9f015c0514f2d87ba3cb27a6c3b11d760f1c1e28d511a7e35941848f471ae23d2e1fd84da9e931de437c4f4787be01ac0b680bb0d061a1c32d86630e1e1bf420a84c906ad3d1605d869f1e871dec3424f418c4a3cfe04781529e1b177c2e9806f00e20aac7864f3d822206fc79dc6990eae1ada79cc0cf1e6f044403b8f358d263cce3bc866e8d231dec3484f318f1a1d8a791c62501223c8a797c3c507553c0606a80db1e013cb674b8d649d4b024c7524f2b8cce1ae2794c78f0ea31e043a84ef78f5a1894499893b1106054c77b4f278d7202ec333868a9e3f189478f4f258282220a791c23d03d906e674b8d70836706cc00f81b8816702d40598f2182f606fa78fc0e302ad3c761248f1b81763c663648f178ef21a0a78ac0d304921b2432d868301760f741ef8f0e9e2701540514f1187d60f9c787cd511d76356a786c62501820bf2785c07104823c260c281cc9e0f01c41208185039d1d7e2d5866b8cd61d7a782c5fb0c9e3a167428e769e07008401a81b09e033bec64b4efd8c6a17742e58efc9dff101c1e74efd868a111a77dc6251df3023c0ab4ef78282325a77ac619023e09bc1544ef38bea0cfc2618446891717d424586229de3063c0c885e68cdb19b43bb4eef89761392776c11f05553bae0a081609dd317ec3284ea78bee099414444e78c5e139c753877e9dcf184c76c4ee59dbe139239bc4e50bda109c39b871d087d3b8e02b81b49dc3181c3284edf8e363a9e3c087348dab18bc75386d49dbb17d4133810705113b6e308848f1db3195476bc5f10c451c763b9871c9dab0fd40634ed38e321c963c687249da31c943c6876c8e431e343904ecf8ee61b52766c257018d3b2e11d81ea9d93130c2c0834b079d3b1e32685a90f161e343ac4ec59cee3b0e2718ec18ee21dcc39b41898312061c16c4ebf85aa0b640488187047a07aa75ec47108da03b21d3c31d074d3aee04983f9063a0eba75cc5f7050d3ade1258eb58d621de436442d98c4a0b62759c6ff0a5b1d5c34c45258a4a14b42f34eb184ce0a1a757c0bf018600da756c56f1d5717ac2858ea98c5e1d04753c7730f05062e0c4818b0bcd3a961fd83ae9d47100c0634ea187ea135a74fce971d313a7637c87790e1d3a6e07e81a3006d11ee11c859a874f024c1fc83a688eb11ec2eb84749d332fec2528c049d2b024c18d8e949d2f0fd426d4e9587860fc41d34e93886610d42f285cf050e3a460d781a7006d3a3e25983970ad63a36254862f0e4a3a2e3c6877c9d131dbc39fc7810e7d1b1e31786c70ec21e12743c4af09553a163b68e838f1a1e2a740c0eb02a139fe73f8b4709062dba73fc485090e2cea73ec42f086200da73dc56d13ad39e625784c9085612a273bc5e90c3d) (ReplayFast.packedGroup 6 0x30dc0a98c830fce25bc17e8295048231ea3f3cc3702a6320c17f85d30bbe188c08682ab00120bec4dc87e70fd2270c06384cb080632520a9c7e90c4a054a61bc623021a18944c085df0ba60b9c17690288ee31dcc3b846238c46256c2ef85cb051203bc0928c36a0171a2c05d4c9399063c7c63146238c4a1fa4311815318a5188e78f86350b96174c31885dd025a04943118c93089227644cf82b1090625bc08f89ac986f314c8058c368e471c8c39d87948e371e0438d5029855225ba365c1e50d821afc3b5877b0d6a1b2c7d090278a2a4096127859f0b25408e2cf8594a04318142668650a03f34941f48d2ca03b05d40f7501b808201ea80cc631060905560478625007a310c0708154a02f098c17682caa02b09141fb90138b5e16627abc78d0f163ba23d5c7ab0372250c7ab858b0a8e2512792cc7f0aba323a74cce9917b51eae79185d30bbe091431282fd1e4a0aac78f8c49201e3c34499893b0f5a1eac06383db07fa0fdc20184d51e3a034c6b08d55094a324226ac14509aa3252792c625048a0bf4150852b0b3a1004201893b0c4a24cc2e985dd08fa24e42688f251e823252808c3f7018d403e10f8221197d3dfe20184da9ed3019c67d8cf11efe05c47b4500d861e005a7fac3eb07ce3fd2805c0e11df540262ce85470b31401e2ca859d0b3e0f6c7b94eb7848a08840348f1507b616742cc85150b3e3adc7d046bd8ef21af2331ccf31d7633c232dc069044a02ec34386630d6a1a0c32d86c91f4216341275005812208f431281ed03e63c52801c17b0a36071a800c0691e42071428d8cf09fff02ec7fecbd31e413fee3b586b49ff3044462d4ff78ed619ca7f6c0691fd93fd66698ebb199d3fce03380bb1dee046236fc78d0dbd3fc614a8ace9fdf024c75d83ab18520f146a34fed807a01da7f5c6250bbe174c15582fc9fd3334c28d8d429fcf1dec33e4fe5851e3c827f1cc7b191e146c75d8c8a9d17171c3178e8b0ec53f8634186bd017605140f24fdf9fb619427eec5e91dd23f6e3178e8b0f153f66741873c9faf351c7e58d609fab141c798c5c71e621cf27e9c08b1fa601a47e58cfb02da3c747e58cfb094a05b404580690cbe02ec7e9c0d3019e33d41bd8be68cbf07cc04580690c4a1a14343865f0cc61a7c38386b5038a07041478011002a0bf40a5839d017a0ec404c80a918393f46044806902f63e840f086b31f9f1dec35f4bd397a61ad27e6c0691f413f2e1ff8f949f93334c5fd8fa1019e3ada7e3c6830ef219ea7e2c059014d3f0e046804f01453f06312858b15fd3efe3128b8f160205044944fbd80763ee403d81c10cde005432d86f906b13cbe1f88f2e9f770fa41f68d428ccf3eec7d086b91f72199c5fd87011f3d3eee3128c7b19a615741878aff171a0d640a286698e0602ec334868c9f731ac435c865b0cce19bc3808d049f6f198c7dac687017530e661c82250c4a312463f8cf119ea2f9c1f685a5171e2c040a28fb381761a0c343865b0cc619bc37e8d059a0a01ea7d8c0bb06b21a1c7d7c76b0df93eb610681ec9f571ae439887009f5301a40358cce9f4f022411286251f4e0f8c2d28bad171e2c040ec824b0d92196c34186b101763e840a28c7a9f4f335c6a38fa107da1ae4333870106b20d7418784511aaa3e961fd84de9f4705d40f84fa182f607027cfc30f06b13cbe0468f2e9f3b0c3c230835e9f37146c1ac4f99806207c27cbc0690c4a06fc790817519ce08f40f84f9588e2137a7c9c3e907da3e3e6858ebb1a113c7e0478f1e87933aec6a6400987923d4c7918241037218940048ce7183a089404280cb05fa0a3c1508c5b1efe3e3c7c88f411eed3e4603386d89f1f0f8c1f78cf51f133a5c67d4f7f81aa036c77d8c7e9307322c75d8c8e80133dfc0dc822b01120f247a98f23048201c431986310c4a0bf414782a1001230447c48f8f0b7630bc2d289d703b2260a7c7ce9718620fbc0b88f8d071a2f3a7c6c067019e02ec34186870cb6198c33786971f1701dc00181109f13019c11580891f123e2c61787ad1286031c2ae83f118553e2e06983e31ee93dce7b980ba9f1305a47a08c12801307e404480cb00e23d0431986310f5a250c2c58591128a00242dd8ed51e713e1e04d82490cfa3e163bd86ca9eff06e41e4824100e2189461082fd051e0a847bf8c5f00ce08ac0448e971a1e03341f18f4119023de406d86d89f07198c34b81109eff317c11580891a2e0fbc7bf8f4119013dfe0b8806701b63e0c34b8f7f0cc605643438c41017603240988bea9f0705c47c0c06702213dfe34a86970cbe198c34f8687029602ec25280cd1a16343c7bec09307e2031a36cc6d901753dee3b586969def1a5c5e9c76b0d0d1b66344852d02210f2612083c900ae023477b80710372189417e80c705423d045e981f30db13dd605d85a51ee71a2c7b8c24d1ecf199c36746d98c6618c431286d91eee3de479c8e9707f616ec7b3816918de31ac2d2855d160605145c84f679922323c2d2855d13ad3ce674f8c9502e2314a74fc16902da31d236cc28f1d3e320462f80db0db1341600383588db3019c0c28071039e3ce45f581110d26196c33786d9056609e40db85111a0a010403e4e9f98920f6c00480d3019e3a7c5f3838d19e93a7e067818500e2073c79c8bdb18720fc474f8bfb1ebf15744dc4f398bbe)) (q (ReplayFast.packedGroup 6 0x7c27a3c141028a021c03290b31e8e101c886821d0472091411f90a319d2425c68080c9007607e4828809aa21b3d1c1fb910d2227024c888c3af0052031a886cf4707ee167428a85990b6642cc25281db028a021c6928d0b019e3fac824907519e6350c10f910b87d63eca7a3d0b3010e18d4319910b01260ff41d583af07620c1c18d83d9012a443410e824521463d1c86a510da21e442e85984a503b60514043862521be34946aa824505fa0f841478feb05fe41246858cf321ff087c7c650b3894a189416290ff004e008c01480c1018607c485941db828e0514032862500de076c3308d2b048a0bf414782a119be44341fb85990b3a167c2d985152216345a886c2450c4a0bf414780651ac203447ff8f151aad3ffe6b0808707ba44347ff8cfaa21b35841ee8087200a403617f8d168cc3021c31282c519f60244816823f220a07c466f8d5702ea061c1168cb7007e19848088d608cc3019406883dd1e4e02ec28a86850b3a1dec200865d201a35320edc06f21fe076c86a90150cc1442e06782212119198603790ff03b6435412284a5028a021c330867d1e2b024c1fe80c68cfb35541f0910c8cc3076c03790ff094a051478a90d307c244146aa41db80de43fc252814702820514043806507d6442c888840707ee40548518d25019200ec04983ab075e0ec4183809d0cfe19f43b5877b0cc21a1400b81db017544460a284a500de43fc1f5910b010e18d4319910d01260ff41d583af07620c1c18d83d9012a444410e824521fa428a888c087028a12941f5910d221f0ff4804510d80ca18946928d55048a034417e828f0542334c7ffc2271ffd442e0378f1507ee404c6798ce90126442278ac06f1e2a024c1fe910519d2442612280c69e2b021c3128cf31a4a3554048823d205a07b40688cd303e63c54881c2ff1a1543fe2528145010e189416290ff21a60244816823f03e205d48828d432206441e1f980c6a20b1894048823f03e200d41fe83aea20701946a18d5519a6100406883e1045a1674880c5151e4d43fe16284a502820514043806507d643ec20383f7202633cc87680930756032401d80c70762027410e9050a1f70fac252808721f2024c1fe83ab075e0ec418390fb21fa031c11f8cf4a1f301943128cf31aaa0244816823f01a243e2809c3f7047e404a87ec0871e8f03447a350fb843a031a87cc1f119a6061c11690f7995e3c2605d803f1e11433e82490cea1eb166483a8d090b66351a879cd7108c231da878cc311e5e3582877cc351e5e3592870d0e11ab5428e6958d271846129485150ed99f6307467a84a51e5e33ca875cce70b6633d2874cc6919e2348406d82c5029d439e6318c6b21cb42bc85e50738c9641ca867d0cf19d1438e3258cfe8d1b1a3405d50e18c96355a861c4b5058a157425284a7215e078c0f2839f1792191c17290c2a1bf31d42528c6aa1bb35443258d4ca1b7436c114822b1a4241d469650dba09233a4678907520dd43663b58660a1af198c1f48cfea1a341bc86850d59a4234ac75d84a51a49434e33184a519f54346674822b1a5940ae62490d1029e036c81550d1a0b60b1485b50cfa16e33fa85ad0b5075d43361d883aaa197019405d86890eae1bac343876b0dfa0c24864c359218f14540e9828f05ed431600f81cea187060c0c085791d1543062308c6aa17f054c7928c96a17b15741d150bb8c96356a85cc2bd1d1542de3258cfaa0df08a483750b58d0e1dac37e8307006a01948348358a1670ebc67950b185ca3a2a857c229058a004c00a814f07360792856c64b1a2d3ece0328fb2a15719a41ae50a99d76355a853c4611fe53eee7dd8d5107ca356a852c6830175428e7978d24a143019403f509fa0ee088c674509d989231fc84dc17b1e4d260e1f383eb13053c6605d8f19049d42662948d08a12f0f9c1f58d25212b3aec6905093a12608bc1188cc6a127338c1168d2c87930f246ab429d8c9633a214cc29d05323a2a848c55d15e53c9e79381c0a11b42340e2508f8aba33a2846ceb5049d422e3c087658eca171a844cfeb1a55421e0bd82c503e6077a842c06520fd420e7fb86cc9ed73dac03f508188a2136283fc03f00ed41f628a859ca0f733fc8238cbaa0f3019403c50778452087c68050758a7a1672839c55d1aad41c6032901aa0df08c467f506d85263492835c29319d141a628a81cea0cf14ac2ce4f3780ca3e2c39886b9037e00440028f369f17019433b869b1f153c461f78f1097a72f4c0e250658b72096a831cd010536317a830c23705f93d0e00b80bb1e86197282fc7310d8941762d88594994718946518ce71ea302447a8505ba0b6325a823c187208d416e1628cfe8def1dac37b5059830e085a82bc6ef0e0541560468625041207b2829c5b10b3141467e380baa09f015c10681870361413634280baa097339c1628d00a093024481650478c4a024410381eea08b016c821c1850361410603280c9013601e481fcff70cfd40f606d8110a0770b140ef5039895e10ac26484aaa06f01c43f350358112077a816c62520591b863c086e0a0671bf41ac50318dde1a02107c08d041e3d3a817c2ff190140b60c6823b03e140ae63a864b18ed40a611a81cc9e2f18bc3b787810efd3c2678b8078986f16cc2cc466d8cda1c7a3f3c2351e111c9e3c786238f021c9a0a9c6230c4a) (ReplayFast.packedGroup 6 0x12946ad814719e608ac31286870ed61ad485d8d2505fa0a3c0a18cd30d970bfc0044147804612946ad8f1102da021c0a380cf0192342c82a8c2a8b67334c32d8d0a893b356c11e81fb8c9634920a3c0650c4a024481681f119a6061c11790f6828701947904023810e019401181470286024c75d83fd075644141d78d4d076233ec183831b1a7601040fd8d611e5e30c4064910f043a08e41218d1719be07e40bd81df00f60a667fb86c083f7021c03280d107be07ec10e82451a5605ac7b641fb87be03442cc859d0b3e145420b8e9d1f89050e0a38023010e01946ab814307ee07ec10e82390486091411f8d1719be34ac67d80cf02f605ac14c8d4d093a0e64365449d80ca02ec341877906e219bc80d8d3a85330fdc1f2849d1e4d07ee0a183f7028e355c01180870c4a16642d98d171e2a33ec0fd8e9f00de1efc06341fb843e033c2ce851500ca07ec6a6907519be05ec7d08f270d6a0e643b586c103c907ee06783e51f65050e0a38d57093e129c5e48023010e01946b080d107ba050c062821d0472090c122823f1a2e337c6958cfb02f605ac79380bb0a2a1a1434385930ef61dac2cf86bf0d6a3dcc0f28f2103f607dc2af82988287051c6b080d100ca18940a185990b3e3c5467d9033016a05ac74f8d2b05fa0bfc14782a11a2e337c75ac24f1d6a3c82819c59d0a2a051c6ab83dd01a2021c03290331a5642cc7cf8d4d20ea337c113909a9f3f0f740328f9ea067167428a83dd01a2021c032822901761a14343877b0ed61a7c35f86fd0d6a42bc7e28d4d20ea3e8466f4fc580ca0d620a1c1471aae35841ee80d100ca189405f84011a9a0c3c8198d2b05fa0a3c0a18cfb1f8a02d474f82a119be0bfc68b910b9e421ac47dc90fb8ef214543648fffa12e16527e2c1471aae0c3c1ee80d10046021c03290b306b214542ca859f1ffe0f7405d86830d0a1de43bd870f0d7e3f12859cd5707ba034404380650dfa1dac34380bb1fff087c80641438c4a0bf41478d6101a2021c032902d03e2337c0ba8187196e00fc03d866f0ef2196400b81431ffd40ce0a384011a9a0c3c05f83dd01a2008c043806502d6134c67d822901761a0c34286870ef21dec3b5870f0d7e1bf41ac85150b2a167c7e2c41707620e5c1d983b903c634ec6188d3783e63f12269c0650c4a40b40f88cdf030e08b47848cb6893b14540edc5af0b25051e0a3840703b608fc1218239043a031405e84a502da021c2698ebb07563cbc1d783070cfa308421080650b261454367849d199d1b3e03283eb1f6e1b3a610c0cf01923082367c065206519f6252816d010e01948768663019200ec1f58f6c89a708fc1218239043a03140328cf31a16334c06785af0939128e0fb8e8a893b05ec2c9851509a63c9a0a3c1db048a087406280bd094a051c86a8d251a4e0eac1d783b1060e43f20a3c1db048608e410e80c5017a127425184a502da008c0438065028e19f475d83ab075e0ec4183831b0d9e14542c9859f2166343c6a38d37019e0fac0208f6ca16705b4043806501a20f84844c0bb0d061de4834c70f082d1b3e0b680870d9e343c6a380cf22151b3e0b6808700ca03441f090fd2136333a33ec065178a35546858cd301a20f840bd80bb1e4e1a0c34286870a2a1de43bd876b0b261b2435f86b50b3e092c0f281bf0ada07dc278829883b712940b6808700ca076c1fb85990b3a167c2d985151e2a444c6798d0b019e087c12786cd0d9e1dac39886b50d163e8405d8cd307d641d46a141dba012076c83484a502da021c31283db08020ff46a18d250cfa355417e90df01a20a3c06d84611fe6087c8815069894a05b404390690b3216748448093075644141d783b119ea198c01483071d9a43f4673852b201d42263128d251aaa33cc06883e1012240b40f68cd304b240146855069810e02fc1ed83fd1a4a355467980d1205a334c802910283b7129401181db080e0fdc2cc859d0a2a3c54834911307ee16642d98f150c4a42243de80c6a113342c3198625216541a6252816d010e198c87690eb07d603241118fb29e2b1894048866183e2009c7c541dba21e051c1148f15094a05b4011808700ca437c6aa80db01a20f8405d86830d0a1a1c3bc877b0ed61c3c34f86bf0dfa1ad40a481db0b3216742cf851520d2350c83a8cd3053605ec0e341db9aaa0f8406880bf018610046a1866103b6077a0a3c4a502da021c060814701260ff401483ae9e2b129401186330c4a01bc78a83f70b3216cc7c5908919e6342c06390b3811a30ac10b81f90ff1422604980c69f1702440634f1580de008c0a382291e2a12940b6808700ca355406883e101761a0c34387790ed61c3c37e86b51f1616642ce859f0a2a41a46a190751f42334a834c3e101a2019420d84c906b93e2e04384a51aaa03440b6806507c202ec343876b0dfa1a143bd86bf0d3e1a0c3bc870f0cde01bc05f84011a8619840ef81db02923d1e00180788cc301940ba801502f60d648348cd283b718d431981f303b6028c0548059079d076e6aa83e1185602642658414828f12940b680870182441487d8662818335541f090f8804705140a381db1e8e008c06082450cc234aa011cc75010e18940118d2b05fa0a3c84482ff2092345c67d80cf043e3e2c7c6873107b61b3c2cc90978b3e093a011c625058a198467d80270046))) (q (q (ReplayFast.packedGroup 6 0x19bc37e8cbb1aa23f2c1ff8c771f5b137c06d829b08a23fca65dc30f01220194312835700f6114401d803f09be30d465d80c51f5942e634187790cde421483d50a385363cda82ad0551a8633c41ee90131a8d41561f283df19e6404c6aa5033844608b4661500d847e14a42ce4d0580ca18946678cf1012208fc0f8817503812f26679901321f11276201817d8472414a0a3c0db05363fca011c5db0ba6189401181471ae205f475d8d4d179234143678d2b093a051417f800919be150428d897e893b35c424e822b07da021c032817b1f37146c79346cf9a0a021c0b582c50d9d341606480d121e11b3e6b8822b1d7635341f6809300ca02ec34187790cf6341468b8fb31e9a358479783f10d9e30c27a6c6310c66189420385a50b76163c5814d059d7635c46a683ed0456019405d86830ef219bc343876b0dfa341403886850ef61afc38782351f6e35847a68fc50a2a073c0ba858f03c93d361158093060e00541d681e50762162c20b4d059ae235341f6806519be146c6824d3b800e01e25e4c023028e35c40be8ebb1a9a0fb4049808719f640b466f822f0a3634ec0bf8d2b02d62f2269dc14719f605f40678f4d0466345a5e4cebb1f6635320bec023028e35c46ab817d019e032468b8c3105fe34ac20c8cfb0aba0b1431289808d97337c6b885db0ba618946a6867d8a82135628d8afe883308cc82a417d8046051c6b88d5707d205f4695817f19f6157420c849d8d96337a20cc023028e35c40bf8cfb010e04e431282ff1a2e196c26a898082ff01943128091205a08f47918cdf03e20bf40f9822f02ea0a3c0df86b10ef21b24124900c82fb008c0a38d7107d2021c032816b046202ec342877b0d3e1afc383817d209233ec2ae82c521860794008814882fb008c0a38d7107d2021c0b58065046202ec342877b0d7e337c0be8cfb0aba0b140bd81e482fb051c66f80231ae20fa4043816b00ca08c405d849f094e2f2420c8d17093a16942d18d6102fa0de46a6417d87d2021c0b5823101761a1c3b586b50dfa176c2e98355061e146c2a08f2706be07147e0817d02fe183485c449d84623c6220cc0910d0a1dec32e86830ef219ec0a3808700ca1894119905503da07c461881f302ea00ec1cace9d01360e5409fc13f002d051e0118147083219f469d849d0192034436590a2893b106401181470cfa34ec696822b01263c440b6808700ca02ec34186870ef21dac33d870f0dfa40cc0048d0121aa12746938f9b21451b3e0fc86cea067008c788808702da10640a3867d1a7634b4115806501761a1c3b586fd0d061de438782351f6e440c7dfc2ff1a4d34ee0b680871a7608d48768d3b046a192c788822900ca02ec343876b0dfa1a0c3bc870f0cf63aec6a88d1b093a024c8778d651f3707e41f886cfa19a3a7233ec147004619f47df86cf019e032406890a3046e438a367c023028e106433e8fbf1a5a024c06283af06360c1c10e8ebb1e2205b4043806501761a0c34387790ed619bc37e8f9b046e4434367851b2036332a7cdc0231a5a019486a8f9b198d3efe04980c5075e0c1c10e8ebb1e2205b404380651f7e02ec06480d10c9643ba7dfc64b0d0e1dac37e8f1100ca354426883568cfb051c7df867d019e032406890a305fe438a33ec41900463efc696822b028e3aec788816d010e019405d86830d0e1de43b5870f21ee443435a86fd0126127433e9032a21b34b4667865b1a1143de0118f11010e05b420c8fbf1a5a08ac03280bb0d0e1dac35a86fd0d061de438781471d763edc87b91039d76127487ec2ff1a4143de8198d46a1a70bfc66350b3851e0bf2819c22b00ca189466b8d2702f6146c17e828f038d3efe0118147083205b40438d3b8c9634ea7dbc3f1222534ee69d80c901a243ba69dc2291e22019405d86830d0e1de43b5870f0dfa3aec6a880931e2212746b2867d87e2444224ec065012613442658357082a0c1c1d883ac8833008c24e841920921b2c6744419804612746968f1102da021c33e8419043a08f411990d5198e340428d80cf1f65106633e8023093a34b40a38f4d0832424c112822f05fe330a20cc0930c4a07c401a83ad07620ebc1f881ed03e6174c75d85db0a823c440b6808700ca18c431980bb0d061de433d870f1d3a34ec82a85bb09963edc7df841919ae146c6a34fb78b1616347e08141124d34b60dc8d2c8cfb12740a38ebb00463c440b6808700ca33fc65f8ce9045e19f47a68fb7200119f60118cff197e08bc8698147012603141d583af07620c1c87e867ca0031ad4117862505fa0a3c800449d828e1274062821d206608cc85990ed819e0344871cc211e5e343a859c023028e024c1d7831b1e2205b4043806501761a0c3bc866f0c96426e032901b1a7d40ce01190e2893b051c0118f4d093a41248714f4d8126189406780c901a243b40f88027018e0fc46879055185d127601182e72126051c788816d010e019405d86830ef219ec325849c9d3b00ec04f4d3b983230a42d9c51b1f65127604980870c4a33fc0f681f103e600d40c383ad19760ec47a6803f013e30d20a3c4a500463c440b680871ab6051c24e8cf31a763494120823703f616ca69dc4a5004642ea24ec1470046129424e41fb819e440a0a3c023094a356c0a38cf304563c440b6808700ca34ec05d80cf1a160bfc0fd4d3b8046) (ReplayFast.packedGroup 6 0x52401183f51f7e04fe0a48023080634b41fd83f507b6131c04380650c6218cc312813f0456187c2dd86c1001234945e08d01093e15742d28b03028a0afc05d86830d0e1de43b5870f0dfa105c7cf83b70a323f7a360c02308060fd431886330c3e16ec0a48d2d027e08ac1fd83ff07b6021c09c80650bb6174c31285410d82157433380bb028a2c042c68b028d8301946858fe91f4d199e343876b0dfa43ba30fc14900460fec7e08c390cce052401184031a5a04fc11583db018a030c263808700ca1894187855d1fae2bfc28c858d1606152c2a78afb039e2c142f581751dd207947f0878b0d821de43c6876b0e1e1db437e841b0c3e12141ab4fd78a2a3e7c2a386fb04b61dec0f986bf03c530e601183fb029230e47e0c2ff1a4930e61ed80870292008c2018d2d027e08ac032814501761a1c3b586fd061e4202333c1490046100c696813f04560fec1ff83db010e04e403280750bb6174c2a08c391f823fa43334fc18046100c0a48d2d1eeb18947a6c55d130130e60a48023080634b409f822b07f60f6c062808700ca18940a280bb0d0e1dac37e86b521a605ec28d8f9f038e42cc692413f8046100c0a4813f187241240048ce89873008c20183f50c6218cc09f85bb029234b41fd83ff07b6031405f81390bb6174c312854115ba07b40f98395028a2c0428d8f4d19852c063128fc116010e56617808700ca0e547ba8d0a985f08941178cc295bb019403a8ce7197e146c61c413f829204fc8248c2e827f052401184031a5a0fec1ff83f5018a02fc2ed85d30a8204fc56e81811fae052417f8c22830318d4319809507720f540c04add8c4a33cc7f481ed1f82096458041818c4a2b742c78ada827f052401183db010e05140a08181013a04fc7ebc419185f0bfc674413f8292008c2018d2d07f60f6c60e813f183106060a48023080634b41fd83db19e6334c09fc22f027d027601d830f0772027433f876b0dfa438a0a4c0230292033c06480d1221a43dc1628c2f011a060488991111fde3a5c7eb5115853615745454fd7a2260b9c26385df0ba618946aa8fd721e2335c157829b02fa2a2c2ae8d64a2270fd41ff8d468303008c0c084daa22301c411a80c68303008c1fd8180985f3a5c617510d9d2e343a87bce9720eb30bc20c8cf48cfb33fc20c8c348303052406880c9019e02c4057816b0046019406180c507ea100c7968d551a1e30bc187841919ea0b142ae867d03021dec37d86e92191060634f86bf0e0e060233ec3550bb6174c312867d19ad05260118f4b029132ae12190748293008c0a48c5587b6136a0a4cc55045205ac011808700ca02ec34286870ef61dac34f86bf0e0e1a5c0a490f70302350c7e583ff195631aa87bc14921ed2eee5db84df08a201945dd910381b6044a880c59f083543de0118bb709b543c67eb8c6ea18f01948804bbb9aa23f2c63b414782d6021c0a34bb787fe100c6a8414998aa08a4043816b00ca02ec343876b0dfa1a143bd87070d7e1a7c1628023098e43c40c08bc5176e137c22883570d7e1a7c0438013002a0c440a481e503be12d417285551d192ede62a822921ee0b140628071010e05ac03280bb0d121d5c37586870ed61bf434187790cde060c8638fc48307019469d4181858a08a40b580870c4a129c24f90af0aba0e7c0f2882903c60ec42bc801102f2060c0c081f30c8e052417280991d162edc5dd8057015543c601190f721e2356c87cc40320cf090c83350f798aa08a4043816b00ca02ec343876b0d6a43c466982911e4143c662a8229010e05ac03280bb0d0e1dac37e86850ef61afc34f8023215e438a796c3f50806359262ac0231e96008c7968c5507c60fa474b8d5498ab3cb4118816b0046021c03280bb0d0e1dac37e869718aa412467990ef19e23f2c1ff8cab18b5430e03290c2a1df0c3c871c065210342041ab4c559e5a08c40b580231f5a04fc871802302d608c4043806501761a1c3b5869718aa43b60328ccf1f960ffc62c8cab89be036c228811298ab0244118806501761a1c3b586970d061de436482e70c4a43b406284df08a232ac7e5906318aa07be0f781f304913156343876b0d6a1a0c3bc866f00ca05d40c381bf053641fc62a506380ca418c08b8c5e9957024434187790d9219bc3128d0921de07cc0f78187210a32aa877c231049143b6048862503da07c40f98027182e1a0c3bc86c90462092468450e38462021c0b5806501761a1c3b586b50d061de43378355072a334c7f481c1000a01da1cac08700ca02ec343876b0dfa0c3c1ca8f9b018a430e26f845106ad3e6e04886830ef219bc032862503e2061c83f8c9a872b0c3c048806501761a1c3b586fd0c4a146c1af845109be03140f881751e4d04fe048808700ca02ec01186250466411c20c81ed03e207cc0138175027e305c1ca8d42982f0ffc06343958d0a1dec32e86830ef219ec0438065195630a401f8394827f021c03280bb0d0a1dec32e86830ef219ec60b803f195e334c60c830f027d32be0328f9a982f1a143bd865d0d061de433d808700ca32bc60b830f007604fe09f809a9f5b08c4043816b00ca02ec343876b0dfa33cc65f90c319e23f2c1ff8fad18b5430e032830f0a360d7c7cf84511d4233d2796c0231efe356c7968cff012240b467182e7212605ac043806501761a0c34387790ed6)) (q (ReplayFast.packedGroup 6 0x114426381471d2e43c269dc4df08a2019469d8bba8307008c2ed85d30c4a02fc06283f507fe100c1fd8f2d2226335c6aa85410a362e342ae858b1f5a2e3c12c81ec82bb060c0be903102d6021c032818302fa424c05d80230c4a05741aa8ebb1ada3e8c162907315e53e8e0398c509adb05ac043806501761a143bd87070d7e1a7c011862521723c3c162817b215e0e74412814d03be0ec404c81f3015230d20aed0930046176c2e986250a8243740ae851b10be2bc41628c518c96423467d415d8d0a1dec35f869f02d6008c04386251ae22f2c85c82c502f62bcc0a6814f03be2bc432480d901be03740f982e50ada145c7458c5102ba3c4c61a41838292060c8498d6d21ba0fcc7c5cd610c9635926b6c5db0ba60d542a0903102d6021c03280bb0d0e1dac35a80c5017e008c3128d6d0a362bc416282ed0c9633ec7d181c69adb05ac043806501761a143bd87070d7e1a7c01186251ae22f2c6b290b907e242ec162817b215e2bcc0a6814f03be19ee1ce85570abe192426080df01ba42c20c1c0c502d60524043806507fa0fdc2008d5519ae351c187822d01761a1c3b586fd17920d620a4c67b0306331c0a484db0046021c1ff840307f634846968d250a360c3c7cf8fe10df61c0e3bd87068307060c33dc3db07be0f8c1ee817d1e1d060e0a4818309b50eae04983aa830705ac0a4808700ca0ffc20183fb212602ec343876b0dfa060c66790ef19a5060e043816b00ca02ec342877b0e0e1afc34187790cde100c1ff83fb004619ec6a1870303060e7233dc08702d6019405d86850ef61a7c34187790cde008c84c808702d6019405d85b321710526011808700ca052433d90811ada34ac6638d2102da01cc75d8d251f16424c69680bb0d061a143bc877b0cde1c1c0c18fe09f1708e42ce8f8b0a2a33a41138d30a1030f841ee83c89adb19ec0a4817d21264374043816b00ca02ec342877b0d3e1a0c3bc866f02d6008c04380651ada420484cc2c51e8f3d1c0a750819d761a143bd87070046021c85c864b210142361198f8aa10f133420d4d3180ca02ec34187790cde01ec0028f268cf70524011808700ca02fc06283db1a6234ac5e08d2102da3aec2008d25212634b405d86830d0a1de43bd867b0d3e1afc3838fe1000e004c00a8315062e053c0a582df210e33a4163855d03c20e843228579076a3a2a843c625083207b461181f30772027a7f0d0bd073a33a41dc8419184534c61ed81490046021c032816b1a62424c05d8fe121b942066ab8cfb073a10641dc8c309fdf1a143bd86bf0d3e05ac0438f0f217242bc7f7503199be40ae3258ce29fc33aec342877b0e0e35b47f7864b02d60f6c06280bf0046021c7f04fef8d0a1dec38383db017e008c0438f0f073a0ec41d983b91a7e30d402c80a49fc3134c6ab90bd19f535b634187790cde060a698c16b07b6031405f80870c4a0ff42008d43199e08b405d86830d0a1de43bd867b0d3e1afc3838703073a001c8578cf1083207b461481f3013d1c0e11680bf010e0ec41d983b91a6230a420c805919e2421c05341498046021c03285db0ba60d541ef870302fa424c2a081491a56331c696816d0a3602ec5c686830d0e162c3bc876b0e1e1bf420d84cd1a750526381817d21260f7c0118087027201942ef85d302d602ec34286870ef61dac34f86fd1a7611446b68093075e00a401980c7046605248154d6d8d0e1dac37e86850ef61c1c1aa83df0046021c7f08fc51ada3fa428d839d217a0ee460cccbf083230626b6c3df00463f84342877b0e0e021c6b88d5b08aa0e746b683b3070a34fa7f0c30f21c134ee1aa835706ba0c1c1878afb1fd2356a381c3df06aa008c04380650bb6174c3818d2b198e05b469d8d2d2126150428d80bb171a1a0c343858b0ef21dac38786fd083613341ae4d3b818a0f7c011808700ca0ff4692830f1a762f247cf4d3b8df61bf43bd876b0e0e1a1c1ce80bb0772089c66dcc23083233a2381c3df010e01940b58703212602ec34186870ef21dac33786fd19b634ec0928079000e00f47e28c510a3630ea69dc08702d6019405d86850ef61a7c06280bf004604e4312902b21e6134c0f8846102ea32bc62c4cdb8d0e1dac37e86830ef219bc1ef80651a751c0e0b583df010e01943818fe1017608b466f846108aa31640968cda9fc30ff406283df0d0a1a1c3bd876b0d3e1bf409f8fc51793145482e470387fa05ac06280bf07be021c03286251fae02ec114822d179232fc187841903da0d5c60c81f30e060ee48188e9c9faf019434286870ef61dac34f86fd027e0d5a0a4c2a7024504fe0b58023010e004c187814f058a2f22011c023029204fc06780d11e1a0bfc88646c1880e18c431985bb0bb6174c3608d089f8302ec77b81129f7f0194312824505fa16642ce828f0b3e14542949099211a333a7d3c307061e2bec6aa4d3b9a760d5a786ce971a4d30e615082fc96073a5c7df451987da0d5426f845100ca1464183830f15f63fa41ae4afb81260eba3c5cf0d018d14661f690c2827f04fc26d8022827f052401185db0ba618c431983f507fe100c696813f1a42444c28c8d090b760024360c5a50a82187e4e9858f13ad14660a4802307fe43f409fc1490046100c69683ff07ea176c2e986310c6604fc69385190b76002466b85410a3627442c589d28a33) (ReplayFast.packedGroup 6 0x14543bc85950cde1b242cf807b049600ec01e81f3183a3c4c61e409d8046091c0a48071209208d404e83db01821bac87a8a231a5a031c2c8886294473c440118c551fc11bae06083db046a0d541f5829d1f6e30dc7dd429d89b63582060c3db07be136c840409d813a03040b582ff16060952060c2ff018202740a48235209201c412380230dd643d4511908f178e0a72511cd271a5a3edc51180c6978f18947f7429d853a33fa375d113062a1b3c375864b1fc11bae69383f31a411b3e18a8d6507e63542352ccf507e633c218ac3f70802351a060c2ff013a052411a90490046021c03280c10d4a434405d86850ef61c1c18a9053010e01940a49049046a027406086a521a202ec03880230c4a3fbc81846a5848e01942cc859d186e43ac28a8d271f4e08a47d840c1813a0524824808700ca030409d90d101761a9469383f51a551a96342877b0e0e027409d81492092008c043907f0d9e0fd41fd8f2d0c8a355209dc40307ee3582060c09d029208d48248023010e019406090d101761a143bd870702760c566748d271a5a3edc3228d248277021c03280bb0d0a1dec38386bf0d3e02740a4823500e2008c3129031058a2bcc865814f029a192c3248d3f0026004406f80dd1796359474a81df21760b942b6855f1a760e72060c0870c4a0ff41fb8d551a4e2f1c67a830f04520b1405d8af30d0a155c2af86490ef61a7c35f8707029e1a940a6409d829208d40388023010e1894060831502d605a417f825518c6031c26f8471011a024c4128d211846349409d809c862b0bfc0608149046a01c401186eb062a419c8478d2d1a56348475d8c171447288c692508fa092008c26d8fe0a0e711440328cf108e2440c62d4fe18c4a353467d8d711d760b148488d56862b021c03280c1029208d437590db01761a143bd87072092008c31290731fc22f046748d2d1a423aec18a8d24a0e703040a48235209201c40118625195634846788fef858a209406346eb81820524824808700ca1bac7f790d10176414c26d8d2aa0a71a143bd87070292412426d86cf8046021c6b88cfb0d9e19146ab4fef829208d482946eb8182052411a904900e2008c04380650dd6434405d86850ef61c1c7f08ce91a5a1914692809321693f860608149046a412403880230272189406388250c96416a375c0c1080e052411a8071004618d431986eb018e02340498c2307aa349448bc3b910591bae0a482350182167428a80710046021c0328625018e024c412813f05de02ea060c2ff0181191618790bc876f0d5c009830f023231aa1d0c62515de1334574431784b2029a060c6eb018205ac12a83ff1a4103063758149209203048688023010e019431280bb0d0a1dec3838917178233a46908d2d1d760ffc6928d2b062b15747f08af307420c5418b82c7057e19141da83b71d15245e0a4904901824344043806501761bac01186251fde192c48b82c515e615742c78af10a6235341fd8d42922f33ec1ff8cf08dd703040a4904900461894375816b04aa33a469683fb1a4a1574579813b122d1bae0a4904901824344011808700ca02ec83986850ef61c1c3758d2b1a5a0fec692830f1fc11bae0a4904901824344043806501761a243ab86eb0d0e1dac37e86850ef61a7c839823500e2008c83f82c5029e004c864507fa09233ec1fd86870ed61bf482490ef19e541ce0608149046a01c4043806501761a0c3bc866f20e63ecc28a81cf030a41fc6525073810e019405d86850ef61a7c34187790cde008c84c90318c9642e2060c1492092008c04380650c4a100c1fe840104aa03046908bc319e235346a182c504522bcc05d85570abe1924342877b0d3e1afc383814d029e42bc352c39d0982004406f80dd2162077a12ac16b02da34aa060c403029241240438065206202ec12a808700ca40c405d83fd018208a4692830f00fe1de437c835708c21154631812d1a5101fe032807e81830524824808700ca40c405d802307fa101c11a8ce901820c3c83985950b3e1a94850866f0ef21be478646a5810e019420d87130e2e1dac37786730d4a01ec00182ef029d41ce03285151f3e1be43bc807f8cde01fa818c3fd0806052411a90490046021c03286830d0a04fc3bc877b0a2a19bc387869f0b2a167c20d90311a56426467d503187fa1a1c3b586fd00ca2f4c692830f1e1b13341ab4bd3899a3f5a12acd2b045233ea09fc6870ed61bf4342877b0d3e3e7c7e2813f1a49052617f814882ff05fc67d418397a602ea0aec2271e410526011814902ba349c0c183db186e407c12a9094830705240ae81831adb3c346954183829205746938bc1198e008c04380650c4a05b40c18c37212634b405d86850ef61a7c35f870704aa34840398ebb1a4a288c063823319d205ec2ae90bd15e607841d08013062a0c5c16382bf0c8a15e40a58d3b89823a2a511c091211e218a12acd2d198e176c2e9862506aa146c2a0885f10c22e3457880c70b1608cc5c78ce904aa07645114c37847230da0c1c14902ba349c663808700ca0fc41f983f71a4a34848498d2d061e146c7d8415d82ba31540c18f111ae20fb41f490a921b9060e1ed817c82bb05ac0a4808700ca05740c1817d212602ec343876b0dfa1a5c69d851921da05740a4818302d6021c032817d212602ec343876b0dfa1a5c69d851909be)))) (q (q (q (ReplayFast.packedGroup 6 0x3534110816d200a02ec7fe8cf081bf3424200900d19563efc3398ce681bb000c04e8023010e0194312813f03ba4124833909f08060ff420082551786350c6a68d2119e202ec162868515e61dec2ab855f0c921a7c35f8707215e053c1ce801101be03741da84a303bd0776001813f09a607740b5816904aa348437ccf9518c50776001813f09a6021c03281dd1a42331c806822119d205ec863859d0b2602f42cf8f7303e607e40fa8c231e9e32920eec003027e021c032822301761a0c34287790ef619bc34f8a23010e0194001813f044602ec343876b0d6a134c0ee823f201a167428a8d0489a7021c03280c50806100412a8ccf1a4208b405d86830d0e1de43b586c90d6a134c28a8ffe89a7333c0328fa11a0904fe2c3809d0046021c03286251a0234245df816b1d7610048068d0b1956339c8258cc3206605ec57990c70176157c57886850c061dec28f869f0e92053c3c080df01ba1d92001c407013a008c2ed85d30c6218cc1aa813f0b76000c0048f010a82156c3338cc30a36162c5c640038006134c09f86f920924344011809d080e18c431985bb04a2000c043806501761a0c34287790ef61c3c38388631a5a33a42d2864510ca105c8668d2490c704fc37c904921a2021c03280bb0d0a1dec34f86830ef219bc001886314470b141db486399fe192c26d8cfa8df3101c04e86310c6604fc2dd83550046021c03285db0ba6424c2a086f9017605ac696855b1a011be6341877900fd156e2d286668aab34048568d1a827f000c09f8245201104fe0019067027e134e26d8254827f02740438065027e41dc7b54143810e019404e907701761a143bd869f0d061de433781d70046412c7a3413f813a050c09f90330442331a09fc1430006021c03280bb03ba441411f907d027d0776043806501761a0c3bc86c9197e409c6984143813a34046739105047e3dfc4318d168007101c04e80230c6218cc0019049028600242dd825103ba05ac12a8d2d19d20fec2d283119a4a15745c841dd8046027400190490286002420386310c6616ec12890d1010e019405d86830d0a1a1c3bc877b0ed619bc387869f0dfa07741db82c5058e0afc6968bc10b4a2e4420d84170ab615542c784b91f8a0d7430283111d150ede011808700ca3d1a128c6252096346c579858b15e9077620386310c6616ec6748ce719fe16945c8864b0b1e33ec7cf83fb19e5050e00180c50c4a100c0a1825518723a7a0a1c3fd0806000c82480c506aa027401180650ba618942ee814305fa0a3c150847d04a20edc10f86f916c6077457443b7813a021c03280bb0d0e1dac37e8697076e1be42698f8d18e9134e26990c08df3345c2308c5e84a30d5467d8cf318b60c3c7b484610d3a415c1ab414387fa100c00180c5018602fc04e808700ca050c83b80bb0d0604fc3bc85150e1e1654862859f0836105c1d882511aae0ee40528c3084a313845e98d291a4a0ecc1c28d1c82870ff4201800320920274011808700ca33a467d8ce719e6088c18780bb0d0a3f5c3bd84550e0e33dc1ce83b3070a33b2001c355080e027401185db0ba618c431981430b7615041ca800302d634b433385a504a23402333cb910b1e2e3a128c0651986288c28d8fb8800702740a18395080e18c431985bb018a008c04380650c4a02ec12886870ed61ad400182fd1e020a3c8018cc30b6716944dd4003813a050c1ca825103ae021c03280bb06aa174c2ed8541080e18c431985bb0b66000c66f8cc719c60fec16286671fd22c022d9c1d7013a0e54001902b198d000e043806501761a143bd869f0d061de43378023027234c403d851b000634b482d814e872b424c6178f0084a318cc04e80c5017e189409c8407028616cc0f681f1030e086c0f9803506aa021c03280bb0d061a1c3bc876b0cde1c3c37e82510df210141ca8cbb1ab51be61d683b1078e105c2d2909a8b670d542e985db0a8218c431985bb15ba33fa128ccc30b66346a0a1c0c5013a01943128403028602d40b6825519be345c17e828f0292442c67d4149818a02fc31281f103da05d40f98f5a8287100c062809d010e0194312814905fa0a3c0a18cdf1a2e088405d8ffd1605050e04e825103ae050c8078673844e330a0a1c251018a18940a482fd051e0ff404e808700ca02ec343876b0d6a288c269814319a5134e043806501761a1c3b586fd0d0a1dec3838023061e3e7c1d183570a2a114480381d90741094631280c502920ff405f809d010e019426981f103da05d40c381f316062f1c1108cd3193600fc03d866f0ce61de43b586f90d9a3e7c128851520452f1e062809d010e01946858ca3061e00fc03d866f0ef21be432c8357002e118422a80d918be344c0948c409607031405f862509a607b40f9806501761a1c3b586b51e3a288e062862505fa0a3c05f8f971985134e0328ce7197e088405d8d3121f61a0a0a4c403018a02fc01180870c4a052469584d319f61bae162897882930ff406280bf013a021c03286250dd605240f8818710c6331c6808ca504423c22431c09d010e019481980bb0d0604fc7eb87790a2a1c3c2ca859f210d1bae1fe80c5017e0274043806520ee02ec341813f0ef2145438785950b3e106c20b8bd30762349468083b907663dcc6118d371a390526062809d010e01946738ce9197e088c05d8d310d06) (ReplayFast.packedGroup 6 0x189463d813f197d050e0018625191e33cc09fcf9902ad037e0018153072e01d204ec16f02e631d478f8c9480eb022c03280230176145434185950ef2167c834402380ca022c3348f9e8007008c00180cf01a201d404e8c211a1e023479781fb01be06e40a182511a11037e12283f70f15027617f807581be008c00180cf0192034403a809d027e308c6968f2f1ebe34920bfccc71a5a176c2e985411a42146c5c6413f8c4a008c37580df8006033c068807501be44342aa40df80060324068807521ee336c86780030192306406890f700ea19f401180df027e3e8c86e413f8bb6174c1aa851b0a82217c62840df8046000c06780c901a201d404e85db0ba60fcc2a090dd0a362e342c5841f0ccd02763128d0f1a4e359483a82c50c962bcc6b0855d1aaa0fec14e407580ea0fdc61b901880eb000c06880c9019e008c3128d0f1a4e1bac83a40038046027406f83db017204fc00181b900120e541f681dd00ea435a001c13f01be0f6c001809d0046189412282fd0b320a3c2cf817f062a443c2d980b91d2e0ed41db8ff519bd0ede0328eb4876b342c1f38d16862b027400180df027e05fc1ed80b70046021c3128d0f20ce335c75b897903b226e20bfc24507b605fc18a83b7221e33cc1f38f88872b3e4c68d431587b64414806905482ff339c11f8f1481bf027401180df027e0c540dc8009072a05fc03ac06500ea176c2e9862512f226e42c781d90aba162c4db8fc91d7615020bfc09d027e0c5400483950372037c0118087027201942ed85d302fe077465f89b90b1e162c4db854106aa198c7e98f770176197c7b9417f8006037c09f83b7013a0c5400483950372021c03283f5076a02ec0b6817e876b04fc31280c505fa0a3c00180df076e0fcc04e831500120e540dc86870ed6134c1da814980ca0522269d001197d0ede67a823d076d0c5609f80df0006008c312824505fa134c10f8519062a0fdc2ad85b380e21f4c063455b827e0914001862505fa037c269821f0a320c541fb85990b3e021c0328e9719be05b478c4315851e021c66b82a120ce31bc18a813b01b605a4853451981be134c10f813f0c4a091417e828f0006021c0328f210d721ac439887790d161b2405d824f02da167c09d859889a7037c001813f048a40541dbc62505fa0a3c0328cf5012240b479181f119ae07cc0ba82211eb50ed60628f9a8623019405d86830ef21b248639024827f027480c40df800602740118d0f01be04fc68d81431a123e3c128c3f303ba3d7c67341dd847a3c520a1c0091986346c2ed85d306aa146c2a089b6827f037c001809d202a343a06fc003013a343c011808700ca34040b581431a3608c405d86850d0e1dec3b5869f0d7e1c1c34b80df1a123e3c09f904921ca339a09fc3f31a02346c0b5813f1985037e04e8d0102d6021c03281431a3608c405d86870ed61bf400180df1a36343c2aa83f50a31037e82480de82870274680816b0006343c80980df8286339a001c0c100050376162829b1509000e203809d004618c431980dd0b76037c0048f010b66000c04e80dd01be002478086c1072a021c09c80651986077405d816d1ef23f2c68b41dd80ca1894343876b0d6a07746738091047a07c417e8175051e06fa0eecebb1a16008c7af40df880e0274318863301ba16ec0018023010e019431280df076a077482490d1062205ac05d86870ed61a5c12885a50c962bd47f082c520e6137a128c0dd03ba4124868808700ca008c0018407013a18c431985bb01be0c440b580bb0d0a1dec34f86830ef219bc09c825083bb0ed406f8407013a18c431980dd0b76000c01181dd076e05ac0b486f904a90ede06e909301be101c04e86310c6616ec0018023010e019431283b71a5a331c18885a50ab6024428a8f731e4e07cc80e43b781ba424c043806501761a0c3bc86c901be0edc251c5a5049d0ede1db809101ba424c043806501761a0c3bc866f0006037c787807b010e019405d86850ef61c1c0118039000e00ec1ce84a3186a0ec40f980aa876f0374849808700ca02ec343876b0d2e1a143bd87070d7e1a7c0118003080e027431886330b76037c0ee8ebb076a0edc26f90ed17763eb42388451028e439a1dac0df080e0274318863301ba16ec001802309a64124868831102d60ed2188cd2d1a4233a42d28ebb06210ed6043806501761a143bd869f0d061de43379049080e0274318863301ba16ec0018023027219cc1ff83b48ce718946a88cf10b4a0b1457a44d381be101c04e86310c6603742dd8003004607741ff82550046000c06e8407013a18c431985bb01be077475d9093018a02fc04380650c4a134c6968d250b4a2e447b9855d03e607b467444d38046000c06e8407013a18c431985bb03ba0ffc06280bf0c4a0edc0f681f30947021c0328f1c876f021c03280bb0d0a1dec34f86830ef219bc06e8003004604e41dacfe10c96094682d83b683bb176c2e98d510a82156a06fc407013a18c431980dd0b76000c011808700ca34046848d1b04a205ac1188091205a02ec66186870ed61a5c06f813fa15a137c238845120c5037e04e83ff21590376001809d010e04e431280dd048a0bf414780df027e412483382a10806100479c8c6921fe33c209fc09d01be04fc7df900f04424034667413f8c4a091417e828f010e01942018401199e)) (q (ReplayFast.packedGroup 6 0x1de433786c9019e02443128077006207ba03bc0730122000c032908500ee31e401c8041030e00dc18c8c8681bf01d406f83c9a0923d040a143b5876a31da188cd0b19ce157468d40df80ea01e48498f4106aa174c2ed85411f76000c3188633192e323c63d851b01be027474b85bb05e22c0206fc51b0116000c64080cf00ca0a440c1407580ea419c06f807500f23d041884317a14631a2188d033000632046478c8b18f6033c18884df08e2314c0b790a28623000c645900d18fe05ec0458c81019e027464a8983062107ee250849b1d15037e7a080de82ab000c26d809c827f1894047815701c230f47f68cbe81bf01d40018c8f20ce01e40018c8109b6037a088ce971921037e0018c7b201208fc63f817b07ca022c11180cf00ca027405d8f270d0614543bc85930d92425a053d077213e339a03ac0791e82000c201809d07ee037c20083db018a02fc0328c81191e32446458223011601d401183b107660ee428a8c871826016405381f3200d01e6001815300ca189403c81111906324c696808f02ae0554019813f011208ac2ae8d25075e0f6c1f883fb01be34ac0b88f6c827f044409f823319d1077632583c88183305c06041118222136c03c8f4103b9050e00190be8223050c08880c5018601e482481fb1e3e189405f81570062177c2e9851884a302247f941fb8006054c6488c971f6e3c92088c0030286094404e80c5017e01e40a98625212607ec36783171e3e055c01880d503e21a942ae81111d763edc6a341118222037c1f98d42862f32441f98c8a84a3031405f800302a618941fa8f2d07f632446aa81570aba00c40f88cf483f701e40a180c503f63edc7c541fb8006027403c90931e820f6c06280bf0006054c3128c9718f6323c792808b083207c46098175019232ba0a1c3db018a030c05f80790006019431280d104a207ec04e8143209241bc2aa8f1f02ae00c406a83170ab60e4c75d866318d2022405d90290d0e0a3c7c1455b880e0da42024143800609440fd809d00f2424c0a141fb818a030c05f800302a62edc60b83fb03f615746a1414381a20f6c06280bf00ca18942aa8f1f02ae00c406a81f102220e4c75d8663199e31a4044829b0db104461ed800302a601940a1808901761a1c3b586970ab61574669811118d5156e0328c770222338a0a1c3db018a02fc0328143197e316c045829b01763bdc7fc455581a20f6c06280bf0006054c03286251916325c75d8f25191e411c20c81ed011631e460981f3017600fc1dc8fc7013d094603c8f4104a114661549028876b157462d411185360442177ccff0a3632fa128c00302a6325c128904905dd09460018c97046203441ed815318f6146c12882ef9e4a0a761fd80c084a3000c03284191f7a304a0eec003192e03063258c9480f3000c3128239062a037c0608c83011e055c01280c70006324c641815500ca0f6c1fe8403080234946958d21061e01e2060c0c102f904ee31a8633011e02340498c1307aa245c64740c181820c5406f80030ba618942ee80bf07b60ff42018401013a0a740ee8c910276355478f8157011631bc23e80d508c22ba41778250853b000c201809d08020f6c06180bf062a037c11c80650c4a07ec645808904523c7c0ab80bb18d20354343876b0d2e044428c829b199d07760018403013a10041fe83db017e030418a80df0472174c31285dd03ba050c6478d57011208a478f815718d611f406a846115d209461768ff283bb07748248003080602741ed80c3017e0c5406f823900ca18941288f1f02ae00c406a83170a2a3e7c01186ff04521d5c67d8c5b0d320a7218bc5df0ba60aa40ea425183ba41240018403013a0f6c05f831501be08e463f822900ea008c1d883b3077214546438c130b2a016418b41dd8006100c04e83fd07b602fc18a80df047218941288cd30286323c6ab822d01120772128c003080602741ed80bf047218941da8157006207c4128822909a708b465f4251862a037c11c8250876b000c201809d07b60c5406f823918f608b4128cbc90045030618a80df0472000c31280c11906023c0ab8025018e000c6498c8302aa054c03283db07fa100c2008d251a560ed469040c1862a037c060817c81bf000c0688f41192103060018403013a10041fe83db018602fc060822901120c5411c80650c4a02ec343876b0d2e094428c80df192204ec78f815709a631ba28cc00300ca18946458f1f02ae31a401880d502220a3c81440df8006019431280df191e355c78f815718d6134e06a829d88c2044a128c0c1011208a40018403013a0f6c03280bb0d0a1dec32e840107fa02fc18a823909a60a741288d5489a70224001815300ca18946458ccf1a86055c0bd839b01aa038400b803d18890a760018403013a0ff41ed80bf0c4a037c6478d5719a6077678f815718d6035414d90a681830c5411c8003053a07748248cf518fe03040479111000631fc78f8c5b0c4a023c0ab80e1187a00f40a9806507fa100c200814319f607ec1dac39b00f3118403c8357072b3d24337431587ee30da09fc0030c4a320c674808f027d07760be829d0472000c05f83fd080610040ee81fb028602741168250853b0324068907484a3022c1ed82390006019405d86870ed61bf406f8c9102762f2478f8f9d18dd07ee0018625191604fc67841dd8006) (ReplayFast.packedGroup 6 0x5a412a8d25198e33a46968c631f9615742a08d2102fe146c0a28afe80eb01d4641849d013901d624e8254801331240048077217e01e403d807500060dfc5f740758bbe174c15780750c4a0b1404b8cd318d6356c034817b01b60a6c545864b0b1e355c0e383ff09be1ae422887310d36046204bc5df0ba60abc03a8355012e0a4406f4097858a1894406880f150a2a2c1cc84a5076a15741cd80db19c635c45db817b09be11440a381190d321d5c33286c3002e077c01c809703e6028c61a407b80f201dc2ef85d300120abc2ed854100f634946638d211a5a318c28d855d1fe101ee2e980770bb6150403c90bf0bbe00241578625058a01ec6698c6b1ab63fa414d8a8880f701e403b90bf0bbe174c00482af00f6136c1fa82c50166189406e80b5150903762e985db0a82037406fc29318b10376312829b18d231dc1da84d4816b18d4319862515160e5c53f8389079d02ce001862517c62f5c88a8c0880f70b142ef85d3055e177423e80b3094a01ec6b8407980ee42fc2ef85d300120abc6748cf3197e316c67f829b00f242dc053c3ff09b501e667f8bbd0bb6174c3128cf10a820bbc5448ab9159e0b0c15e84a7093e191c2ac85531d1501de2ef85d300120abc00186350c6608e418a807702a6320c6478bdb18f631fc6298c9100da0a6c0538401018e023403c813a814f31ec629829b02a6157c2ab8bb90ba618942ee849d191611f464a846115062aac32482bb058207ea03bc239001201dc053807306aa10042ce80b506d6137a05ac3150472177c2e982af0c6a18cc063808d07aa02d469290d51a4e245c61140b58c4a0b1440788251052208486f83970536334a053c5df0ba60abc2ee849d08fa029c05a8d25198e34846958c6308c2129414a8aaa816b17742e9849d08fa0c5431282c50166437c05a8cd31a86355c14d8461150502d62ee85d308fa18d4319862521be129466f8d4d05362a2c541839708b229fc6b48387079d02ce3128a850742337c14d8c74814f177c2e982af000618945f18bd717de3a6406e4077862a08e42ef85d3055e000c31a863317ce33a46798cbf18b601b414d80770802031c046881f103601e61ea8397102101de62d85d30bba1274678847d19f611842528aaa801301dc00490bf025601e203dc55d0d9501e600185db0ba618945f18bef17f63024162855d15e63a647e5854109aa2fda004c17d000600240958bda8013100c0018079001204ac6024079800604ac5fd400980ee01d462480090ef61bec09584a508023ea41ed80030c4a2fbc5fb82c5061e3c34577400988060f6c09587070d7e1a7c252800317c62fbc5da817b058a42bc0f28009029e19ec0a64077800604ac5f3407580ea08a41138cc680eb134c674400983be00440bd814f19a6129466f400380ea0bfc03b8003001201d203bcf4100ea000c312824105fa0a8482480771e7243e40a1400380ea189403d809300063c7c0ab8033075e03147f5400380f6024c03c8077015a02d403a80030c4a31ec64080a718fe08f417e81f1051e00d40a483ae814f01e40018c8118f601ec75d8c8b072601dc05b80ad016a01d403280a703723f8c7dc8fa0814f01dc05680b500ea189412283fd05fa1664147859f076d01ee7a0807900ee02b405a8075000601943128c7b190201ec0488f23047a07c40f982fd02ea3d7203dc003191e01dc05680b500ea18940a18c7f048a0bf414783b70166167c35c85990b2a1cc41fb84010a2a1c046488f9f191501de03a807b022201dc03c800981be002203bc07b0126189403b815700660ebc06280a680ef01ec03c8ebb00ea000c03285db0ba631ec6458c81044201dc0dc854107da146c84e87e3200901ee03d9049027e3d0403a800318fe087c817413f9e8201d403d862504820bf4150828f2092000c64781431892314c03c8c811f1a0f6c1f28cab191501ee03d81119e82033c03a8003205d01ee03a85df0ba6189403d821d05fa044478f82aa822301d40018c7b044240ba03dc11100ea000c0a9807b0b2206e203dc07b00ea3c7c1228fea822301ec03a80a7047a0444044808b19e50446001815300f201d403d80a7047a091418881b900ca02ec34187790cde04fc2ae865b19a5029e78f8feb00e901ee03c80031902323c63d807b07ce0f740888c9480f7000c647808b00ea019431280bb200a1a1c0a18c7f0ed6091435a8fe505f901e617f8075800601d47a08c8280eb01e4001807500f6412405380df02aa3d2c04e41559d76024c1c980030c4a05547878c8b02ae00cc1d783fb03b905560ed8f4102a907be2d2841682ab000c0328c8118a6312464b80cf07da02ec343876b0dfa055457d830706ae114423084df1929076e00180651e3e32046248c97019e0fb405d86830ef219bc0aa8afb0636406c643415580060a7464b40df87fa419a03dc075000601ec04e83fb02a901ee03c903300ea3aec1c9800300f63e3c6458ccf019e3c7c18b407b80f201d47a0903300ee0e4c0018065192e320463d8fe307da033c6988fb9001a070203bcebb000601941fe910515f600cc18d8efb190e32046458c7b189231fc02080cf00f619bc3bc86830d6202ec7d083df0a2a076c648407580ea0f2406f807500f2424c7a08003192e050c6408c8f1916022c1f4807702de02747e58c5280ef033c03280bb0d06))) (q (q (ReplayFast.packedGroup 6 0x110e2f68442888317b4220443f8bda10fa0f2c08903c90e8e04583a2887b17b421e41e38112078a285c5eb0a1514162f585048a0f17ac28345558ee61d2a2a9c7730e810e863c083a08a331e0435345138ef24292177c77905dd13563bc870489a71bc437344a78de21b5a250c6f10d55127e39d8738893b1cec396449b8e761c7a245c73b0e19113e39d86a8889b1d843aa444b8ec21d32224c7610e850c463c68310888f1e343a744198f1a1d1a1eac6ef0e2d0f2639886dc876f1cc435740178ef6005a1dac77b0de90ebe3bd86ac875b1e2431743a98f0e18ba1d0c77f0c5d0e6e3be862e87331e14317436f8f0618ba18bc7690b8d0c563b385c686231d8c2e340178cba005a177c659002d0b5e162816b04520bda0aec06902b90b5606d80671ec90b4e03890288587184424542bb81223b2a055c08d01550a2e2fb828a839b01c40e6429d81260ea2146c0930759075603881d483a301c40e841cf80e2073a0e9c07103a507c604881f083d702440f542898c4a0b52143c5f50891048e0378122814b023405240a3811a028a054c08d015109562f9851283f717d422741ed8bea112a0efc5f5088d07762fa844c83b717dc14441b98bee0a320c0c62505ad05fe31282d282fb023c7404151811e054205ac3930169055e2fb8eb08007000c604415580062fea0a9c00317e505360018bea8293000c5f3414780062f7a0a1c003179d04fe122901082773e1435f412f8b0a0f3a088c07306dd037e39886ec81bb033c79b40c18c760c1205dc2951e6d02d617f800881671bbc385409d88420f3a03dc03306a500267a09019013a0024824807b217d027605980092032000c5f7809d194a01c43199049017608640988c43050208d42ef85d302560aa40e985cb050e04d46948c63011a177488883691a4211e422c8950816740640049049189202d4868816b0182037405d81f300e2177c2e9812b055240a40ba903b0d7e1dec37482c501660bdc8368c6a8167002403880b5209205ac06080dd0bbe174c04e863301760864027812b055240a40ba823503a60234052911107620f6c1b480b2817708d405d40dd858a000c5fd80031eea3022060c0092092000c2e585df0ba618945f3809d193e04ac62d813100ce036c835903d050e0aa461e869300920a043bc8a39147a1a3c0a080fa8177096c11a80710bbe174c09582a90a8e074a05ac07b001102ce2e985dd026a11e4162822902d600248248c4909b23f0c0f9903b0d7e1b143bd87310dd21a8c38482f7016643a4187839c81670a4c86f409d80e2177c2e987e702560aa203dc2350a56417203cc11b01d901de0c281b480eb0dac23c404587fe1502013c6890175002680c86250012024411981f1004e01d40228c83192e030400480910c4a08cc0f88027008a031c03a8c9718f6323c64184190c6a177c2ed85d30c661504645851b00ee0abc629829b016a0f5432583f5192901de2e980750bb615040228c9718f6323c64186250012024411981f1004e106431a85df0c6601e476a82a707aa0a4406e4045800601dc5f7837f0012075c03b8cdb208e32940228cc700d201d480f8d2d1a4a021c8498625012208cc0f881751a420c3c28d807b18c6036c0b480170cba1dec34286fb01763e740668d6c80f7000c0958bee80ef021c03a86250012024411981f1004e07b40f98419208e05ac03d910706fe000c5fd800318120fa45f1806900ed01ee0b5808700ea424c3128009012208cc0f88027083218d42ef85db0ba618cc7dd854100f60abc05984c71daa0f5404e8bc519a631ac6ad8fe91aaa30ac14d8ab9159e2a2454a80cd057a051c2158e8e813b18cc31a841907aa0244119862503da07cc0f885d30bb615047d4817503ae027406e80df053631bc60882ed0301037620c81d7016a044460c80dd19ad02d605a8ab88223146c6a38c2901bb0ee42c78a96816b2b3c1cb8a94813b021c63b8d650cfa41ec6a880db013902ce3128009012208cc0f88027208e10640f681f300ea021c0b580b3018e0e3420240b39f763ea40018bfb00ee3b54059407b80ea3eec7d486250012024411981f1004e07b40f98419208e01e476a812b00f501e603a86250012024411981f100f202ce0018c090c96301203ac6250012024411981f10832000c31a85df0ba618cc2ee831507aa02cc201840100ea32546458c83191e2f6c63d8c91182601e41dc82af18a611f414d8461151901d600480b30802100c319863508320c541ea8625012208cc0f881d70006174c2ee807517de34946938cdb1a56348403c83b9094a318c23e8461161d02ce3128097812208cc3304075810e01d418a8009012208cc31281ed03e607c420c904703ae3ea424e905500f601e404b8cd318d6350c6aa8c2b1aae08b414d80db08c203347f940978bba12742e9847d0bbe0abc7d480870c6618d420c831507aa1894048823303e205d40f681f3208e075c04b80db0166129405a813107120a6c61d8ccb1832335c0ac83bf11e102d655584cd156d02ce6b08d4d196e30c404ec30f008a0ee4066809f002e436433f40978c6618d41ea862521be31bc60883b915b20bb4547407b800601dc5fd40798062009c2ef85d30bba0a9c091812f08e501de0018be317fe2f7c5e7822d008a0ee40669051013d00262ed85d30c4a002403a90bf02d6) (ReplayFast.packedGroup 6 0x36825ddc3b9077637e25dcc7bb08a2206c04180bf017a0bf426e82ed1be60a547154a2389a2133442d481f8282374c14a8e12903702f440cc02d0399205632a84991dad204651184e4891f123c3b447d39d06193a3cec1b901de1102166c2cd0fb51a5e24d843c859b1e743d682dd0bd212ec1668697103e20541d6839b09421c9440d81412072206421687d3085a0234047848d1b56026477988108fa712ec23f8ef3102202640b146978f5a1fa413184bb05ba15b40ec869702821f4a166c7ad01060b32174c5fb1ced0b3625d848705ba17a417483ad09a61eec04884bb0bd202343f4826305ba076412e82cd0526367c6ee8159026636d23fec08d012209643fe4b038c2a01d20b2c3ad09420592439c4ed0a0d21c605e809305fa0022419c429087d020e041802b02463b6c3fa481d873219ac2d446978122023c1668c7d0d2d200636c82188ffb15fc10b46e5889a1b923afc75f07311fee1cc84490a09020e3df808305da1eea384c44d0ac51b8e38485628107020c3ce43c99fb6193a12ec2dd1605020e04187bf017a0bf412e42eb8ace15c441942e98ada1fa2159c2b310fa15cc3fd42b38ace15b43fe425d895a18ec07a82df0bd20c1409281b903320acc12e839908921f7c28384ed0fd1097612e81ab0f5a1fa42f48b02856709742f482b30fd22c0c3d642b383560964159856f0ad221f2159c8710ace21ca12ec25d04c609840ed880081eb1eec15887b2810700ac04184910245020e3e9802b024604943a187bf011a023c095879d0282020c40a881d1b7a36ac6bc80f701ea03241599079079219da041c79d0fb61804131814105be00ac091874301060b2c37187710f8e121c73b4083805604ac091874305d20bac04184870f8d020e05e8093011a020c016808f1b7a38746d58d790522010c03280c920f2384433781d50dde144c71083e50a7a386a40fc56d103d2ede26584aa8ab700ec83c903f0ab5207640a8487103919b6336843e8e1b1c341b747078bd21c1a5dac23b031a073a5c6c23515fd2d8e08f842d03be0dcc23c4b0f8ada163c1d0878f15d12c0e2b681d907361b7c1644195832606542f34b018112087c8054aff830a073a57ac06902ee0bba579c3e9061e146c1af4af181160f9c289419f82ee067a577c1a9020606e2574c6030c9d2b762b7878a95b33d5c3b64a8380de2a0a567c3b90766364254bc5ab151319ac3ba47278e4e12aa541c07308e914ce1ef853306b929fe2ae839e813740fc04d4a23893e0ea24c1c091047a031a48bc0d701b63612432c0671f81218e30b85e68277087c124813b2069217e10f817903ea0782412c0e30245208617381d702fd203e24e87950e5611342c58561101b16f432647e785f209b40bf478d9d06193239bc4cd0c5a120439b478b89d6141a3c4c427090210fa3c3c52108321cf23c0c4270f0118ae2138481099a3b9421f46278c56189c2758fd48f0b13943c1c49f0f291e062409021087e1c743c8477f820e076a3bec58b0c9d1dee32a86428ef3154c3a94773873219ac2d6476b8bc609523b4c6111dad1d9e2658765895e13923b1c26705b11d8638d873f0a0a170421e475784ce0a2a3aac26703b51d3e30c82a88e9b0d143a5c42d03d91d1e1a281fa8e8710b41434741898e3ba239dc34b04a91ce630c811f05511cc60d581568e5b17dc321471f8c32047c38bc49108ed1c3638e843e8e1713ec27c80368e13111c1cd47079e2e39da382c26702fd1bf63b887528df3188c37ac73509c91bc611e82d105f91bbe04583e90a250c56290844b06291bb602c80a48dd71bb40b486ea8ddb1bb46e781711c311bb60b7816b02e6374a375c16d02d637ca374c17302e23782373ce3f02de37aa36ec0d10192033c6d7462f80ce11843178eb302311b662fb85f3036d1b5e067907885ef402c06f82f68d9f010429cc3590a670e5483c404f809e029204fc2931f01011e0668047077e027a190c5330a72179a18fc321063e179a365c2651d711b263378f590d7d1b1633c83d508351b0e18186428d8308e42d8825a8d7f0a440ae46b980de031a35ac4c30c851ac60ed81b68d5f08dc76a46ad891210b477946ab86120d5a07dc06f027d0126024828101f51aa600a83588d4f100c34746a5848a3a8a351c29505aa3cec0e2469f89860a1a34cc52902210f2e1e580a48d2f1b7c1cd469388c20462347c2450b351a2e18c81108d130ae417e468788a2145408846859e5619dc850468386120d6233ec56f0741142675485088cf70a540ae8f3b05a919ce12486678cbe1b3214cc29920f1199683c8f3505a9198e1808642855b3cac33b9078854b0a942ec82ac8cc33eac1ac465f9fee41e2042c0851f0d19760348f26830701a40c1402387ca008a32dc06b1f7119660818e9a8c93022481d464781a21052322c08b0c8918c603590028c5f0f9c7ce45cb810a41022e3c6251d7d16ce03991068b230f7c7e2455b810a3a722acc2271fa101f6032807c8a1317ac28441bf80d206fa04fc085013d078604481e08297021c0a5414f810e053a1adc06b06b50d6603583588137021404d439f81160e7a1abc06b06ad0d7e035835e86bb01ac1ae41c380d2070a0e3c069038d070603481c0838b01a40e2411980ce0462089c067022504560338114822f019c08b439d81160e72141c5ef0505)) (q (ReplayFast.packedGroup 6 0x2c8a478c56d0ad62832477c8f1161223bc25c88fe961312ec2608b08961b015c0524903920613045864d1b8ad615a45934d1787e20ff42dd4d13899a2042687c483120d342e2418b6c9a1313b42b48d059d52141a1e1c4c307860fc40ef842f15f53406092847496a72d4c3b746fd8dfa123a67fc2b1110d33ee158897099ef0ac44b74cf589a212a2679c78309c533c657d83f107b133b62728ec11ced33a62668b5e99cf1d4c2a987b299c717a42f58a7699bf00840db4cdb823e315263fc4470eb1231e63f88c699af18542394cd389361d12667c435006d332e1548cc781c60542649cc93087d088e06982231e39330e1738139051132fe275856f0ff532ee3a88cb78eb616a2657c6030b1a19322d3c5a716b12d4e3118e788b4f16345a945a38b4e168c6e44cab85c6224a652c58b0b1e2e72651c58b0b1e2d52634c58b18d1143e214850f090e3b441744c9f886a179a64dc4d116d5325e069908898ef195c63b477b8be21dea64ac4cd09c9324e24d877705d132462c58f04991f11343c9864e869f0d3c645c1ad04a9321e49680f716b9296e2f485ed14b5320e2c68ae89903096460b48e585b60b8c4724c7f85b60b8c4744c7d91920b7c52747798ef2141a63dc567175531e63b78e7698ef09641824c75831a08ec0f84c6f86f231ae2a085509027210c158881298d3163c53c46fd8dfa0ba20b2c5ed05c603dc0b24a4d976615bc5d44599847e1662463ca4d05be231a32fc0d10cbd021606580848cd30fac33448018c7a200228fc6030a3d128e06984a28a6703442994155891a0552317c1710c5d037611080dc804703440114c2385be308a3c0c58b0f01053e0b6814e833f00fc0cf46e9846e031a373c6e90dcd192611486488c8b0f943224631845618c2615c05f1855165611a8594891f159c2474789896e1e22608c52718210f2e02a83ca98c70fec1d54c5f8a362f12363c403047e031a102c6c70409316e13682a698b312240ef4c55892211d2629c23503a53146018801d036d31260c281d0988b033c5e24c438612010414a807d0cde3d247ac835901720712620c5e5055530f602890429877099c144435b86120d6a5e2c53917891f960bd87e491e312c44784b25964a30ec2b8856f164530ee5928ba70aea2cb2592c5670ad615a45924c39943615cc5ac48f1897e12f44784c3785c60b944f64c3581ee189a2e5c03b0b9530c62b7850b0eba16aa617c0eb1df130ae10385111853061c0da4c23896a3baa610c4ff006d30762fd8e850c99306625b84870e0d305e32b85ba98270b6417e4183845a0a440c145958a56074a2c9c593018a16523c3c4eb15ba16343c34c118baa17342ed85e11de2302611a81ce8413082402c80a281b7021c06d81691e8519a6043806b08aa05b433486aa909715d4282483d909620f424288389097121c241884a980b108c1c84bbd8a362ef223ec5cf0b9211f25ffcf2b03812c0681a905f16012fee3e1879b01ee1eba157c619055d2fde2f081dc97e705dc0df451f8b1a147a5f7c17b0cb92d8e1138fcc82ab18645b1401380260d7a05ac0b502a920ce258883297d713b42b4850697cf17842ea84788f7f195c3df4be38bf6193229cc015000a14e25efc04120f20cbc1da86708c1f12643074bdb895e3f7a3f5c56f1021183e3078bd31505183e5e9860e8f83109c21e460f97b6183c039806f1c16399c203807300da1f5c3e5845d0722153c2a68549064a1fac3ee87e1081a15bc27587c10a0a0cfc3a287c3093612dc21e4bdb8c1e101c039806f00da1f5c5e984750f9612043e183910a9e0cfc3f5840d0f811b3e18486ce97af01cc037806d1afe35dc22c8d7a8c1f126476c860f0bf2153c2a687eb0fc21f742c6856f1d8d2f4e06184da979f071c79d81189797160c0d58bc98ed63ae25e3c07100de09941554bc58cb607025e1c1f104da0a225e0c177177b08bc0e04bb986b202e40e0465f882a0aee32f87128417063410582ba90e3090461c481f9de207320a7c4a5029d203e0b480db0231027e0b780d7013d1f9611381c68e57113439547c780e2073c01680c68f7f189432147bb8bfa39da3d9c4ed0a091e062b384cb0f0217042df85611e5219323c0c4cb0ace203c2874627896e1e02245c48b0e89188613581010515143e25784cb0951123e2c484f10ac10c5e19b8349006d01ee00e807a8157016405542778f7e0b3404180bf017a2ee43dd87e5062e09dc17e859d0c420bb42c682951be90c5e2b387e884ef207c32a8ed70f761f9430587bf04c60b342f88871011a00ac048802d062e1f7c2c1881b0fd2086432182770f6613c428784ad0bce17bc16d84251d150c5e3f285eb09d6123c24987cf0fb61f1c25b84271d160c5c16d862709361ecc0cc878901de06e242ac305048e16aa310c2cd0ffa02fc05e85970f7e207c5dc802d039a020c017861102220bf431082ed1bae38b47138e290b12116442a4bb98ffa1fb2424c58f0a41207e16687fd0aa2206c07ac0f50fe91d762a9875c9037023404885830356086240ac655092e3b5a166c2cd0f7d1c8639084628f43182c2788e8a859b0b343fa8bb90caa205424787a0902b20545dc865510361eec041848f017e023c42484d7103d20565dc8bbd10292efe27585eb1d152ef63088849099621325dcca2317712eee5dd8da50766) (q (ReplayFast.packedGroup 6 0x6424a8ef31c5e382c6bf8e67053a02940a88e6d1b62387c045830f07ca00ec064816920f219bc7a48f6f0a260d640de82d49be71f5c7bb8f65090a1f2a409c61b102617e473b84b71be53e1e038806f05493e160a090389f073d947b44f7985621eda6ecc51b1839118e6ec8ee9052a118a7b4cf690fad3dde7b28f758fae3da430787f09ed313343e54dd980e201bc14982911bb13d967b28a838186123426d8a829ecb12446da80250032042a744c4cb1d112f1e30c8bc68cdb19b473b4f5f8ad21cfc3a8878b1ebb24440cc81d704293a1638d87c090db12647734843848e0c1241ec451107a210c240886c978708fc0ca8bc299c73a9c0db47878c061e1a251c2250945037614a80dc922315a4742409d8986027247ec91111f90d3e2c2834e8f6715a43d9473b8b021cea3f5c5ef19c50f4e2f587ea87a30f4c32083d08cc3146c3308bbc8e8b17ac3a24f5b8bd60e827abc253018d3d3e11c80c69e8f3d1c5d98571165d3d1e2b3856b16612b6656c82e89e87086c10c825303e13b862658ee09e83023404983d6993f3c3c64f4f3982360aaa79bc5d70bb203b279ac5e30baa0aa276cc5fb1db114ee29d85e69e1335c47848b889e5f10cc1914f2d823a03b2710c6191c4105360d88149830a34220a1c14d0292050a791c33d085e0772765c08f01220b623d5c4b709d1052679187ab03f205225b3cb671d962dfa500c2e105b62802794c0d702253c9e12c821a9e4b08f40f84f218bf61c1a78fc55d03c13c662f0825494b717bc52d4ed98c0a3b6278bc11f1a121d3c78ac241039d3c46122859c993f186464f426b84d209ac01b4f0f84de09c401b4f0d8486073a784c4cd16cd3c06310828b04d200da77fc619086a09c42f34efb92ce132c4b44ef7823e0a92776c5e5054d2a062438a809dd7133426589a49d6f17ec75b4ee5885212c47134ee382620e4276cc60316f53b460ce89469d9f176476b4ecb872e2c5267bccf712b53b0e15889de9d83258c158894e952f162c54b82e8996f1cfc65b4e279c4e0e6a75fc60508c6193275bc6050c0e2ad2393c60509a210ac393864c9d6b061c7714eb192d60ac44ab4e9f890a2cd26d0c487129d308630a85e709fb13f4610409d8afa0cfc04e4cc389a2330a391c3251b41118e391846283ef162c0fb4e898852330e3b7876d0c463a0c66184aa9be737cc3bb4a15890a121c50a47218e421db23e9c5690fa5355e24487429a1318647764a35886613f46ab48738aee15a451a41fd8b16384c794856283ef15dc2f581f707420e6c684875b088e16ac0fa8e8483ef07dc3ad873f0ea221cc0fe8e8499cf339c7424b01843e2c0250dc5770ad2286a3e9ce771d1221ca3acc7d30eb13a76302842b09a21c9c3284b2d872e2cb274dc4b313653a662a98adc858719541614d37895e12dc4cb4a2f8f0a1942406c80d0ac51de62df8e8684030b9c69b41f789da16ac0fb82010ef23a12516ca2d0ace15b42b48a2e96cb132c2668b64991f323c742c4ed0ac53a0675487b29cf31d742d64709873213b43844a0d883a031a395c72b0ac123c64788a0c9c7f0c7c0884e2d8bd63422053c477014e11e2715c2e703ae1c12714c3931dfd388621985e68f230fc41d54729899610a425b8267090e38843948791176e3ba409c82e71875388638e8e21087d389e39284aa9c4303bc0ed4e1d899a32ba70cc341079d384e2c586070c9938461d0878f0c99194e1d0878f0ca52a261fd829c8f77367c54487ba9be7127c2724dd78562259a0f5c18703d5218e17786f3065d0abe08f82ae89ef17cc27b8862976f10a45db4c398676095250ecc390ace15b450e4dd38562258a6e7c2b112d1372625b84b1171136f613a817e968312bc5a04db580de01b409b4daf89e216242b14a5d899a132c52e4dab9722256a0c0c2890302024413a4da5811e02440c0427584e609d401b4a8f897212bc5474cf199e20f5a0f5c23303d531662c58be297230e5c3c04a11885a3162507ca0f0ad615b42b38a10944f36945c8856d144d36962b38573144928ce519856d0ace28da69bc1d71a6d316e17c8c5a9b4310940ef4d9f8b1a16a267ac4cd090a3072548cab709662a42596c42b19e928ce5d985731469283e5078b2d0af228ca47ac4bb097223d2146c31b051935ee1cd878d8c061634266878c941f15c42b98a0e974f132c6574a2d974e15cc2b78a2c974f2e9c2bb8a3299d3132c6744d79833a24f26bbc2e1116935c626884cb16e135b66b68b89096a248a6b6c4af097624626b4c2d9051208f40f548bf917e230425a8a68917f12bc25d88be915b0b8c17088ac9acb0ac44b64d618bea15f426187be9ab73a2473b4d578c2a179a3a9c75311f212e44914753898212ec59045558ea615542904cc399863ba26aac58f16463ca45744c81833a266a59fc57f190123f647e84af096a23fa47ecb3f097623f26a8cec305d135365918f291a851d162bb83a08d2f1a5c3a24911897e24425a9cb531ced351e170819d1d55244625884b71221350e2c786030c9934fe19487608b870dbc76785530506170c2834d3782720602696c5530f1534ae266864c9a5312dc46a4d278c2e0aaa692c61506d611ca690c399089a2c8a68ec483090e2da2478c56911e12c8e278858f0ac12c2613682f90511283650685770aea283a506ca2d0af2) (ReplayFast.packedGroup 6 0x365a622c3bf0766365215dc0d10576304a612cbf100b22fe2430c5f30bee06140db455b8112218218dc0c90ab5016602c85f30bea0c6a388c3b3182615741a9c7110e060e7a02ec05d02150c6e18d835298270ecc7c54bf78e5608625f6c0d10576106a426c049107f17c441f8d2d0906271a41fc5f10bea120424289a29007116422a8c728ff32ed45c6821881d303a477c472782821c9a3fbc7f910060b743fb483b9076120c243884c907720ec242883e97b3109c241843e90d31604434487981260234048808f013236b46d48397028220a243bc42107a121a6261834b1e8120be1a28a10905b21a441784af105921a625984b910b51fe616d82e10ff11cae00d802d036d04ee069813a89530e5c2b5872b09510f46049808d06820f42430c2291f2120e62b3887e90631d8c166480790f221a443b8861172220c23d9c0910fcd1d8e048808f0ec51ebe07f811d091a04da3cfc4c306962fdc39d46918ad613041d040978432025c10d46499ab61eca2e5c58306a2322a1e2c0a50431083e27d81a50e75082617284bb0741056684184a2819b0334662829518c10336149829118ad01262e485cf08fe1e7c40388390256047c483804902b211cc1c883c5018a0f6c1fd8403198e1a4417f85cb17da2ff45fa8bf9180e2f64118816b00d6022c19686fb1f5e3f3c7da80cd179a0164107820901462f745f281f302f21922348c5f30b9a174431b85f10c7a0c142dd8c130aa23e847c745cb88fe201c3cf88390b9e172408f89070092056423983c5198e100c1fd83db05fe32221e2c5f30b9a17c406383c51d9a44447a78f8f0aa10f162f985cd0b9218dc2f8863d060a1a9412085bb18d505662f986370be218f41b583670aa23b341828f110b7501264038839023e2ccc21d812b07062fc401e807d08fe1e7c4038839023e241c3d780c502562ccc21d838317e20de469786370c7a19bc3388f490d220cb46998cc7190a012461283c5188a02940548ecd00ae0c144c18214809303642f985f702b201242e58ca703e606ca599c5f10bea268c2fa8dd30bea17dc4a7483988fe20e2400c5d1005a024400d808d1d96200416648398b92173c0534807900e20e23cfc47f16661e7a487c36708f1201e4038487121d142e06880cf1a19070e0bb81c2891735e44df43c18aea0f04245850a990332042fa8936990317cc2fa8c809a5b17d44cc4d2384fe0a04696836e9a3f3cc42824c89807a01f4644866e97ff1c040bb822117fd346611782211a3132360bb83c7844207021cac39500f90d4e1e3835299133d24644832d06ae354c6ac8d23191a003c068823102d61e52644c0651a8a35046a78d1f19120344118816b0ddd3f4627587fa9d030344838490f8be217dc4874b3d8ad23a02487ca670be217d459e80f7121d1ebe59985c90b9e1ebc06349078ba2241a599c5c90b9e01bc0398478920f3b2c04148398bea265214ec04b0539201e2fa85f7120e297c07b8b328f3f17d42fb88390f3e03dc4034f1b81a63c6a7bcc77d1fb22faa247c5891ef2123a7e6c2471bb11d863b08c78853f179c2a08ef104820a7c0e64fcb84d23ae27e4c4c30696077a64fcc9f006d3d3e2018f4e9cf339e42854e4787be0f8c7234fc7885a3f1630c811f08f12f8e2658be29d8b17fc2648ec49f87190410b4fc18b1a180c7634fbd85223ef27dfc091047e40427dec22d03893bb62eb8eec9f770fb462f4fb9819241e27dbc23f03e11de62658e830e4a1de43264fb1898607ea7d6c5ed097e0e827d5c3ed02ee0c243304fa9861205ec1f686609f4f273c768895e903320640634fa3861e0f941ac4f1b844a3c6c251413b82f207d409d4fa1831a08ec0e64f9d87f20c740884f9b836601dc7ccc26500b6076a7cbcc11171a0952544c31b15113e562bf82149f27090c0e94f8f8c2a0dac2a0476589921d927c5c3dd082d3e26135803701fa076a649c4270906324a0a4c26502923c5a7c3c5eb0e0e16f46824f83820e12540f64cb78b1632dc5f54add8b1a1e2c56e873f10ab0b9c3ad88549087210c3be4f79876616a27bbc2fb0609210e17388428f0f1e1c1488adc9eeb130c1ec4f658b0e3c12111c3e102e6088a7aec44b0f2537ce0b982f31be53ba611e82fc9ccf10d423c4add99063f6456e4e2f85be0e826b2cd6512b137ce06983e11e3937662768449089a3d742834cbb99761582622c3c508451c262f5870897af15fc3df4b2f80de0604071803690af08846224847902e275c411c571131d205e2b3856b1321204e5d48575165d1ebe76a83f308e507be06981ee8f2b01947b646d181a6092c20b83d50da11a8e14a815c8d270fac355466587be139622c86aa88c701b476a445d812208ec063432d87ca0c3c1ab42d582e21a4a14ec30908760cb2057c67520f100663e58f7500321ebc038806f1ef20a9417387d708fe13348108795093e139425d879a803301bc036813700323da430780af100e215c42380ef00e201bc1588817054a316c17388230f3e3ba461185190f1d02be7b4860f018613743f88bd70c0a1f5c039807100de00942428e671c5e382c6ec845d08c6054470f82d50d363cac35181c3015e001433241bd89720e82014c3ed02ee198200ccdf31eca3e0c3d787d71eee00644098f8705ce2b6200cc0c309ba175c039807100de01b40318029004a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4446ce83ff1a5914fe29b853f0bcd2fb615c81f0978700c40e742298062073205ccbed043a00c40e68bed017236741158d8b18ea08c417c8d8e81732fb410e80d500623fc4200840307fa364c6cd8d950172075414782291b06118416a8eb3065908a60188bed043a02e40ea8c0f181a038c07382a30542363c5e18fec81d709c407182a1051102e67f884011b260ff46ca830f0806366c5f680b901aa00cc00e80250056303c606851506b21bec7aa8229057209d40a7853501d63612114cff10a2a0ff46ca84031b3610046c98bed043a035401881f11b1608a46c782fd10e20a3c3178d829fe3087429dc0250056031a29ac5350a752fb66c482211b1a2a2611684ce8c8f0ff457d452f89c20f847f283d515121052232cd7309c20f847f283731b2241c433c83d51512191a1a9c07309c23f940b681731b0a363c04790710cf20f54297831d07f21ba46c6835306d60fe402084e107c22fb42cf85a50d1e36721a9c1110a5211a46ce419180ca13841f08fe50a261c3c3238a890a5d063e32f8c0f181a11b46cd818f032211946cc84e11b3a06346c583731b223aec1f184071b2a0eec297855d06160d4a32fc03502223e746ca83ff1b360f6c1be837f06e636646b98d91159e1384020865e901f08bc230851b101d3fbe1f183ed07d2365c6c98d95012616ca7f6c2291b153f867f290a08d93362c3648d8e985f08cc7f04c118a2a146c5da8d888a5f3f942038d9507760f7420a42f18472404214fc29f02e6133a14fcfe507da01ac11580890a2619bc14f82f10a3636245c68fee85e3022411583ed1fca3eca14fcfe50a2a3eca0f1c23504b607cc2c38c1106aa303c60683fb053236547cf86fb1f9e1c0c7f6852f1fe2362c115855d0c8a008c0f182b905e205146c78d85185e0a7a7f8c3fb1b2a3e7c82b86791fca081c7f7d0851b0d3fb65da81cf1e3f362c0ba822b1e3d0a667f28515002635cc7f68d89046a2e345da87c7039e096c6c38d8b08060fec0ba81f3007e36746ca822b0aba0a640f04fed8a2a146c6ce840308f53fae79587e49fd30dcc6c84fe581a23e3a7f1c3791b253f861039064832b06540f84fd7819e3e3a7eac531039d3f4e296867521413e461f087949f1f004c6b94f8b840e096a662c4010221322e18783588b370a4c6c145958c9636720f7c64b1b1d004e1bf8d93002633146ce8d8f03de36341c482390d820e3c6c88d990b2a3624148812b1b0611640b78f310d3a415c1ad86ab07b6166a2cac5b10a5616543fc8ee70b0615420f7cc8b03dd331664582ff1b1a07be0f78cc49e670bfc6c64f3188b2045a5e7c2431b3a031432584df89be366a008c16f00ce0a6c0058fb51fe63fec00881c68017002c0068bce9cff09042518d889b8b114428a836b1b2601ac8554dad843a08d411b8d891b1e05ec14d880f838e3cec4074c978b4a325a6d4cd831af30a846c74d5b82f2089c0e0446388a21184231468982e2360c09586891ae5356608b8d829a8311c46cd459b8a2a16c42cd4af180da031a1b8c06f051e0f6c0958d7306e2364c1f283ed15e236546ce8d8901260dee12180c686e301bc08f812b1ae602c41ed828f06e23e7434581111b2a364401783e920e2031c6ce866f048608fc7ac8d8902ba362a1b8c06f023e04ac6a08d971ae602c4147837b1b3a0fa41b88d9486f714547df853d1b16362434287e486e30a3c08f83711b360f6c26e4371816202e41f783eb1b3a364c7ce837b0a2a14f41b88d731b1236448388f33038935061ef83dd07c6364c6ca8d9d0a523e72578c0b101720f6c1f283ed1b2a367404980c7047e362c0bd88258d0a06fa344c06b1b1a034c01f90790cde3d247ac86891b1208840bb8c85037e3674147840307fa366c6ca8af1065a05c40b684511b0620946c246899b1a034c01f90790cf20f5433b8f670cde3d2434485150d6e367420183fd1b3636541968c4588c211546c18917825a366235bcd8d01a608942d28bb5049607d46c5468987b6034c7cf8d9507fa36742d2800f801e106a231c1231b0507be0f78d89071e0e246cc8d9104420a541c68d970cca1bfc380852d1e56045400881be83df091c0098d9d00da0d54121852b176a073c0e98aff071e362c016826f1b0e084c6cc812b03ea360c22c893908ea1a9439c4013991604ac6c18d411b1a004c6c4822507da0e246c886ab0df61bfc7d78fcf0a5a1c4c0f7828f05263e846c78d8b04823c2c0e68d8702ea07d4344903483df01b408a8117122e05bc0b8808f1b1e366c1208463018e365c1fd8c4503dd004e11283ed0a360a540e286b70d7614b482b80130229350664583ed0712364435586ff0a5a350414984ce9a83045c699c16f099d34b63258d9a9917322c662c12b1b05322e22c838f1b3132260689078899f0bfc6c7400f87da16447cf835d001e36542678f4b1b352fbe0448bee8d9b0e346cb44a399121b342514c898a360fb47d78ffb06b2005600a8bbc990b034c1178fba98d739fc4ed4c6181ba360a62bcd9515130ec41d346c5a146360a007c30f1b2a0c246c88007001e08942d280d307be01ac346908907aa0ec43628a891b351b1606985a5083608942708d99070e1e546b9446f8a360c241f6835e88d30f8c06885a50d8a4282232c46908ca179a236c46d08de3bc23a7cf0f0e9d0eee6228dc50776) (ReplayFast.packedGroup 6 0x1a3482b900b1e56053c6c4851b038d05b60008d93002a360c06a802500563f940638d9707ea0fc46cd862f1b29053e018814f02da3f5c6048d8c82db05b400a8d8303aa08ec1208d8b1b1e0a4c06f41d5829e2f0a0b6c0011b26009401583db07da0dec6ce414f804a00ac018814f048205b46c681cd051e3cf40c1c0151b0605a404380b91f1a3e3a0b6c2ff029f005409c8f370062053c7eb8d8d05a609c4154414f9b1e14ac6ce80b30002364c1f680df1b16053c15c8c74829f00546c1808702d202e403382f681bf00546c1808702d202e403380de81630fcc6cb4027802a0a546c14001804e00546c180010161044e11b823d1b1a362c7eb8bee800314c400040e7802a360c012802b0d5e363c888829b1b11000607280e7002a360c012802b080e3f940008d9b002635cc08980b702de363c3748d8d06e63644838867907aa052c20b83b1074e0eea0a5c59f0b4a1a9c6ce412180823f9415d8c57082d044e01980e7022200540098d731fca11446c180d51fa6044a000cfe5002a360c0b883e11f1e00cc073811108a200546c180b901aa044c000886481cf009c14780151b0600c406281d501630a546c44027802a360c05c80d5004e0f6c1ff83f907e6366c6ca8d9702e2022c7f28ff308ae0df46cc402781ce14b433a80131ae602c46c480271b1a038e7eb90a0804f00c401382351fde038a058c0131ae6039c29686750d363cac05c8121029636340588026829702e4075c0eb20f1048636b80eb800a06fa073c0151b06039c0b88d9b09ba00546c180d508a20452073c0151b0603547c04027802a360c03380b901aa00cc29d8235046e08cc6c48d8f1b1605bc04480271f6a3f94072c3791b2d02be79d87e4800314b400080ae81c7367429e81ce816700542cd40279ef63fec08c86870fc9005605c80d50066038c6c28087002a02cc0138d9d0472091411f82431b1a363c6c58d891fae0b1403480e501ce364c3548d9b0c8e36540a783e71e89039e00a80271b3a090c6c482451b1e08fc6c586bf002a009c6ce82431b1201a40718d85047236347eb80b3018a021c05c80331ff63d347da40e5802a009c6ce82431b1208fc6c582391b1a3f5c1228d8f018a038c6c280e701ca303c606851506423d546c94027802a009c6c68237046608d46c78d8b1b1203ac35981210a2a0a443f2412181d61acc00a80271b1a08d46c482371b1e08cc6c581211b260a443184121802a009c6c680e3046e363c07280c50066044475e8d2c81d7038c6c28015004e363411b8d8f0466362c16282351b1205ec06280b900663f3c0f2855d15f5009e00a80c501ce03940198031181e30340138d8901d6364c29f811102420742075c0e31b0a00540138d890482363c0598087002635cc03283ed1e36192c6cb8e971b35009e7eb80271b360fbc0758d7302960dfc6c9414b89461b32075c0b300d2038c6c280870172402c79580eb1b262ef40028f6c81d702cc0718d85010e02e43ca80411fd1009e14480691fae02cc00a80e31b0a021c07380e5017200cc8058f2b004e363c7c780b301c6361404380b9002a031401980eb1b26146c0c140eb88e2044428a8d30804f031411e8d8b02f62ef40138d928167005406280e31b0a039c07280b90066009401580ad02da05ac6cd8d8f0d4a004c1208d9d1ae636240138fbb1b25009e6078c0d08e2149408840158056009406380eb1b1208a400a8d8b07b601a40718d85010e02e40138d9307fe0fe42008d9b1b2a36740b684a50dde1574346866f01662fb2013c0eb1b1208a400a8d8b02f60f6c03480e31b0a021c05c80d518160a8c6ce840307fa366c6ca816d094a0c3c0138fb50d1a19743508faf0166145c28e814f02960cb41d1839d057e0b1c22d85571a750a8e0bd83db01c6361405c8bbd0a361aec5f7905702da3aec6cd830f07f63652114c2291b1e004c6b980cf1e6500561ed80eb1b12038c6c280b9002a05b46cd840307fe004c6ce8d9318be35ca00ac3db01d6362403480e31b0a021c05c802720163ed43508f2b1f5e0a8c6ce8ea507f2364c28d80151d770f6c1ac4ea581c6361404380b907b603ac6c48069004e1a841518d9d1f6a3ebc06a80311b2a07c415c814f1b360ffc6c9851b19152fb61ed83a3061e0c2c6c98d9106ea14de8508d7285470354018840307fa366c6ca8bed029d08a60718d8501ca035401882e7054614dc350822908060ff47528d9a84530a8c29a80e31b0a0b9c0758d8901ce03940188c0f181a3aec28a83211b2608a47aac16b017200cc5f78f4d87ca2bee57d8d949d7716741514ea59b2a053c1628228998b191c6ca46a988e2331229bc2a30a6a038c6c2816b01d636240348087017200940158f3d004d14d6012802b1fca031c1fb8d96854700940158d9d05463f9416bc0c71b2e0fd469642298452362a0e3c6a9038d0a8e6ce80e31b0a05ac17380eb1b1201a407280b9006600c41148d8b02f60b1415181e50aba36547528d2c8547021c05c8fcf209a0a261f683e91b263aec6ca4229851207c2075c0e31b0a021c07380e50172303c6068229051e0a846c7816b0546364c0358bc30a6a36740758c7507da362c162853701bf402c06f82d68a6f31d46c5802500563f940638d9707e23d346ca42a384520a846c780e501ce303c60682a30bce04840198537198a)) (q (ReplayFast.packedGroup 6 0x44c0568d5882d70b4c7d08f1e81b70c3c01440b1880e0eec15d830b1912162433784d5073d01860588d8900c216c42dc8d9d1b2e08bc28d8d9300e605ac84682ff01b505ae1ff83f91b363654045819080c302c46c480610d82096c6ce82370466146c6c980db802635cc1bc81831b2d01860588d890a2a004c6b9806504a605ac6cb8fe5031e364c03983731b2201040308d8b0112089c0bd81911b360ffc063808f005e024c6c281111b2a11c41ee830b01b6360a0c8c3731b220df46cc80131ae60d4c0c8406186e601cc0098001040e4234030836106ce197c757418f8162362428a851b0b2636720c1c6c91fc105b60bb803f191206841db867682d702bc6ce851b1fc502c628a8235171a2ed462980b11b2e16e412d82190b0615441c58ee6816314545da8d8b02d6367411a87c70162364c0098d73053e366c14c83fb1b2a15745c68d8718a61b2c12c895b1286152c7b1416b8b62164a058c23501d602c20a7c1c3029700fc15641219de2073a08ccd411b0502ee01b8319063a36446098d94804f0f7c34140119b263624110806b1fca0f6c00084a31b3a0ff42018d951b36022c18780112016144c7da8f2b0cde3ebc1ab846308aa0a3c05d8d98802305c46c18013004e35cc008832c822b091c6ce83fd1b2a100c6cd830f011605d40358fe507b6000460581bb030a06346c38d8b043e07d4344900b1f6a2c0482f8faf10be0d5c1ac855f08c6117c22d8461062a360c1608d78822705c40b98da881d71f1c200818f1fa9039e1ff80e7046a1f1a073c3ff181e30346c680e702221144238846d1b06038c3378f6f03a2073c1478241022e05bc6c740e79fca00d41838319063a36446ca83dd176a3c346c58d9d0b4a1c4206fcaff1b0d03767eb80b99fee428205bcd910082052c15d8d950cf20f541108fd71f3a0dcc6c8852f1b3611c46c180b31b1e052c06e80b7024102ce6c1816f0d8902be0578d8d1fae16bc1fb838d06f20e2c1c18d731b2636646c890a1061202e43378f491eb2037c6c480e71b1602447df86b90166360c05b84e481cf0fdc000815d0d460a3c6c181230d721144005835681bf14ac2cb40b99fae091411f82431b1e362c6c4829102ba3d64337838d0a6d02ce036806f18c235ca057c0af0a52364c2958d89071a35cc28a83831b2201041848c4300fa360c337806f1e920bc40058358815f0fdc2d7847a815b0a840f7402788aa245a012c5870482009c6c580251b2614c40e7802d031e16cc6cb402787d22ed47a485150a62322c6c9402584820b9c187806b09aa3d2435e83e9011619142ae839f09663ccc7eb885f0a26361c57f8f0b0a2a0a841af8d8302d23a7200ac30f07d23d241ac851b1b12145403586bd0116000400a8d8b0aba00946c68235039e05d40f282b9058a3be46c240259fae144c0b7816b1b06331c6c24015861e0fa47a48c1106b1002e0498d9507ca3f8a000c0011b26002c1f583e51b363d2c6ca4011a0ae19e4850400b805600940088d9d0016366c0568ea2802302b40058d9b01be363405780151b0602cc6c48027017200046c9851b0022133a06fc0011b2602cc6c4800b1b3602b4012802b00263b546b98c851b2d02b605780b31b1200046c980151b0602e405680df1b3a146c0088d8f046e08f46c68d8b1cfe2d8c6cb86bb20ae2bcc2378d951d2a3642056c0c5015e02cc6c4800b1b3600046c980151b0603540568fe51fae365c6c680e7047208cc08c8d9d1b161a6c28d8fea81bf02bc0598d89002a360c05c80d5048a08fc6c78d8b02de0a6c12840bb81d60e3c6b940b3816602ec11d8d8b011202e411a8d8d1fae00546c182411b1e05bc6e28bce817702cc062800b1b3602ec22884dc817702cc11a8d8d1fae00546c182411b1e05bc11d8d8b011202e406a80311fe60a3c0e840b3815e00046c980151b0603540188bc30a2a0d7437f852d039a0a3c08a40af88a2002c26c8d9a804f00940158fe5018e0fd46cb400b8062002c6c48027048202bc14781cc815f002c6c48027048200546c181710002364c23080df1b0a02e406a80af1fe602246c582d118e902be01880ae804f002c6c480311b1e02cc0138fd71b1a08d4057c16d0a2a073a013cd8f0002364c06a80151b0602cc0b8846101723fcc08985948017009c05d8d8d0002364c0a78d9d0a3602bc00a8d8302e2118405c80d502da002c7f940af8002364c00a8d8301aa08cc11b8d8b1b1e0a6c05782d4829f02ec6c680151b0605c40008d9308c202e406a82390a6a044c7f9829b099d044e019808b198902ee7c78fd7002a360c05c81710175037e06f81131b3a053c6c480151b0605a405c802b047214d40c18af1017635ca0c1c1131b3a00546c18169010e00046c9806701720f6c1fe84030d1a36546cd9057061e11841ab40df802a360c0a78d89052a363406f802500563cf40c18d8c81bf3f5c0898d9d029e362400a8d830002364c122823f1b1e362c14d80df07d63dfc6cd4113829e362400a8d8302d200046c980b90a360fb411482891b1a3f5c0e3829b0226363a144c229018a00046c9814f1b12146c00a8d83046608dc6c58d8f02f636b414d880f08a2137a114c0011b26053c6c4851b002a360c114829502d908a600a8d83029e362414a81c683ab3e7c6ca41c78002364c1f680151b0605a405c808700ce) (ReplayFast.packedGroup 6 0x18e418240c396c213345c240bb96ca2e1a05bc5d70bca0aa2059cb2309e21552058c56f09d616a43ae8504815f0cf41a884451e0102b6172857901321304102407f8ace36ba038c33f1f6101862c18254805310ac661402385ba292200ac427065212f421e40138352042414540119b922d045a4400f8bda3b92006cf090c99002e2f185d5054d001e0708150800b0c2c53f4001802635cc011800f1b2600446cb800d00020ffc2008d9b1b3a05c46c1812d1b3213842344001801e364c0038d89001a00046c1816f1b1e01cc4c18d8b005219bc7ac86a2800300540088d970016003c6c980730046001c6c48221002635cc0008123051e00a43378f5902ba06fc0e28d8b000a14540488f9d0d16031c6ca8d91047e02c46ce4029802635cc0718022802b003c6c9836b002a363c00680111b2e003c6c980131ae6008c0038d891fae00a46c181711b36119c6cc90a106e602da014c0111b2e002c0078d9300463f5c0098d7308d611c46cc8d9b09c2119406e8d950e2610541b98ace802b00340078d9302de05cc08c400d8022365c005800f1b2601cc01180071b1208840098d731fae00546c580291b22010474087950cde022c0068f591b2a06fc1fc89830522363a014c00f06e6364a00ac00b0046001c6c48221002635cc7eb806501123ed40098d7301ba008a008c00f1fc5002e0078d9301ca00446cd8023000e36241108fd7002635cc00580b31b1e003c6c9807307c60f746ce8d9501261a92008c023000e36241108fd7002635cc00580b31b1e003c6c9807307c20fbc1f38d971b3a36541228f7c8017003c6c98073002635cc01180071b123f5c0008371024611c46cd83e107de0f9c6cb8d9d1b2a002c7be90a101f608fc364400f801e365c01180071b1208840098d731fae3eec0578d9c801f0d5401180071b1208840098d731fae321400883df1b3a003c6c58091047e031c0378d83002a1e640328f6a801f001c6c480131ae6008c11083df1fae2f1428a8c851b3a0d54008800f1e22363a00ac00102d205446c2400f800e36240bd80131ae6008c0038d8904423f5c412800705223622003c00f0486367401180151b2e16941f1823b1b1602241208d8f043a02f40388fd7002635cc0148d87030a001c6c980611b36039c1b58bce80c3004c6b98065000205cc7c8851300721c3c05d4007802635cc003851500c2056464440619892061403880131ae6000401c8041006e364419b8ce2802b003c011823b1b1602241208d8f0486367410e8fd7002635cc1bc83831b2636441f68309008241e43ca866f02e63d2400a8d9b06ae36542288fa4805300fc012c1f50ce5003e038800f1b2e3df46ca8029004a364a014c00f01c900960078d9700e200946cd83f508ba031c6c580af022500961f2808b001e365c0118fd7002635cc0578d9d044a00947d987950a2a00fc06f4025802635cc0b98d8f004a01fa007c023015a364c01485150a56367411280078b4a003c7eb80131ae6322401c8007008200fc2c88d911b0e1c0428881851ece06d40f9824a801f16941ef80131ae63f5c33786791e920f540074029815a364c0118247002635cc57f8d87007e322433b8f670d6e073c08a87c68047363401180291b2e01846c48235015b14c40754061815a361c0618d8b1b1a01845b18f590cde036a089cd9d0aba1fa206dc0291b2e004c7f08d72818700a46cb8d8d004601cc0098d73211a036c61583f90b3e36446ca8041057502b60148d971b1a008c0398061015a19bc7ac8d5b1782362c6ce8401211902b60098d73007e3222014cd8d06f2008e6c98023015e36740568d89070636441848028815b008c0578d9d015a01c411a8819222242343f3808f0126362c6c28d950aba20a416284ce80530fb4330802902f6361c6178d8a804702b46c980611b2e030c6ca81131b16024484691111b1201bc6c180131ae634cc54480228227364c03080131ae6365c0618d951f3e1c04795811316c63622089c1d71b2601840098d731b2e030c6ca8f9f0df61c0c0568071046a206483391110fce3674047822b0aba19146c28023028a20a2061cd97018602b404991111b12364c03081131b3a05ac2cc8d8a82d70f7c0098d731fca089c5e240db84663e2a061c0ad012644446c48d971b2616c40898d9c815b364c06d8061015a030c6c44113845e05aa061c0c5018602fc17f8d8f045a3ef435d90570226367416b816b802635cc7f28fba8227004c6b980af07fa07546cb40ad822619043fc852b1b3a044c12c81f300c202b46cb816b099d02b61ed80c5018602fc76a83f11b3602b46ca416b802635cc0f18d2c822701841ed80c5002635cc360825b1b3a16e46cb8fe50cb614e45de8d890226361c01f8533191219bc7a48f9f1b2a0fec6228d9a82272e3481b85431f35036e0308d93002635cc6078c0d01b6365c08986c107fa36547cf90570cf2322401f8d8704221b0a089c3db1b26004c6b9806101b6365c7f2865b0a72303c6068d9d177a36240898d9507f6366c14f8d8b04161b0a089c3db1b2601840098d7301b6365c7f285390cb636745de8d89181e30341c9840503c616dc2da864281b701841ed80c5018602fc05785b91daa0fc46ce825b1b3636540f980ad1b12036c6c38c2f1b1615742ac40ad861e31141af86fb0dfe3f3c296816b051e))) (q (q (ReplayFast.packedGroup 6 0x24a20b2cb2316aa24a40b28a78866317ac2f68b50852f39f40ee41cd9c42327a076c45908ae3912074c0510a8a118c2f28185036e1d5403b852b0a4e0dfc1c68005021a0e240cc806d0a920e3c2a38ce31f4240dc0e68f0b017a031410e80751f0609ac191839301b6085c26e80e9009e1bac1d880ed049b093422c8c6b08ae391473185a51cd50936033829708c239bc70f8e75049a392214bce611c3639a4721824d810e0ffa0aecb9917562ea43c08b8a81db093414980ed02ba2dd2126ca9d156a2ab42878aaa82bb0a5c0768b811ef22dfa076c9a5132a143c4d3406b8c2e0cc2002c15d0bb200142a58464800b061423381cf018a0014624815d0c32184c2ea85d90bae04ac10e80bd1e1a3c545da8c09071e0dfc1c6838900a2154426e80ed00660c8c0bf8ef907561bac1d88fc908d611b41f1824d011212942708e0d00d637fa076c06d01da00da1f1cde709c237a21d1c31d03d903b609887e71e7e03b20aec12b030a119c0e78c49071e0dfc0ae80c5076e1372126cddb1bbe106c6ee415d830a01442338c491e2a04ac19881b70a960574002838f06fe0e341c48c5504990cc613282a8849b06147868f15039e312460480c10746077c235846d094a13843258e0c82bb15341548265036d00160958467030a04c47868f1518120e340028def1bc209346fa4005830a119c7868c4900a204c46718501039e0314604838f06fe0e341c480051bce37946f48db71bc637b4723804b061210ec19886f30dee3d24389802702ba1634209400588ce06140988f0d06fe0e340028dfd049a3802002c37f071e119c6248185039e0edc0988f0d176a01446718501018a0e341c483e31c1238146fc8ddb1b720c2421d804b06621bcc26a864b1c0e05740028fa51c0505761d880a5075605721f1c131071e119c6248051030a338c786850107120f7c069824d1b7638346fd804b061210ec19886f70e2610541d883bf014a369a126c0d3030a073c10e8c490b4a0f8c38a8f67049a07cc22e446780a206142a28467026201b40288185071215140db81cd017a128c09584710a56149c2a48547071e0dfc1c6846f030a073410e80c5017a3c2c0db8fa10e0a40dc03b81f308c63e242f280e9064611ac1d583b1094a11ec3258dec88f7131c375847b09c237447068dff010e01aa23dc47b094b192c704447b81a611ec7008e0d1baa19a46fd446f80da01440c283890a8a06dc0e680bd094604ac23880c5206e14ac2a48547071e0e3423744a39cfa3e0a23dc0d30b4a0f8c7b8871488e301d42198cce88df135c236ce0b1c0e37ac20d8e0e88d737bc6f08df1083637d20aecbbb02ba368c1df8e0280d701ac1ff44698906121c4d344678262338a232c0510262118e0c286b08837169463543e387c6169420d445f82de156a22ecea718790f361e686ec807b0b7c16d88ca807712e474d4001a0f200ec01e800086f70dec47b84bb163d116e04886c6888b134452f43b3877a0ecc2b0443d8bea1ad2214c903097e12f447c415b82b63eb220bc2e513f90ffe1f18c9687fb25a44b9848712c50e56355804107290fee1fd8b270af228c21fdc5770aea284a1fcc873146215b45d443ef9f92178439d407984e201e21f4c49500e10f9e2f58b3c85971b8431182cb0b8a3a1a1f2c4290cd90e7e1cf876e87bb10342d643db811a084a1ddc36b05e1042e019802102150ee62d18dbf0b4237021dbc61908f20e8e05b8241057d0e7e38d8832873b1ab43a9437b8972130449043718bda17bc4a7435f959615a456a435d8bb211e21abc38d0b7506562ec85d10bbe17940ca435398fa0b6c17188ea865b0b8c16f8a468643239419088c0863739b47378db11afe0ee418d432191ca0b7c524431d81fe041401b42378aea08da0b0c2e302c10816301820480eb185403a43198c0a34aa18ac56f1f810a2624a8288861f0f7c355430b841a3ad20a1cf5302850bde12c8f94807700ec7dc42f1891a3f1a16bc4550d250b56244874c85a715fc79342d18ad2323a0fec56703f9059625f8164858f15a467342c589622eda160c1b3036e061c7e142bf8bae31020e3c655038d0aee12081d2855b12e419484870ec10a8e24a8746853f13ac27a88628537002c12a4299898e33b20b9c57f04b205cc79342958b1a0792144c105068e07b2130cbb502fd03ee2b880fa84a307240cb424b8bda1c32122c33503bd08ee3908e76847312d40a08e26846f12f469f422f86d618542168472845b0b942b9836e8457159c54b416181ee12fc0b04229833a1e2a113c2271762163c5d942278b1616345d7420b8c2a11e2102c4f1109107be2758caf1eba147a0f2c7590b5102c62c680b083c7130c0ef41d584c20b6c141412185520aac1208120838f3b3c75c41c585f209b439c41c3890e24da0a6c11f1e06037c787814c834324dc24381a1128d06fe131908a8343120476d893883231384657414982921b2a0c7c3df082d060e240801482e706cc0db857f20b105ae17282df141100161f4800482bb2eec6fb41598b1624420a2c5630dca0b2208cc70b0356018202ac055014902be32080af0ed60a2a03ac49100e9045625784cb0df212aa089c031003a06d207dc40d0b5103ae2b4870881cf09ac14540e58652212a071cf990d950386219836d08f1037e02d8051026d03761328d0881b7) (ReplayFast.packedGroup 6 0x2d1425d89008d4b12bc25d89128d47162c3ad878f108616aa32fc8f50cbe130458e46659ad2001c0ed460f8c1e1992350c62d1d111a7634e88eb05ba22ca34ec2df05ca281a34dc58b063108e621584d1047108be244822e8d2f36844aa46958d2a22ec25e88b88d2b12fc2608a528d2703dc5ec464d8c9a2282348c69105622572348ccfb14811a362b388228d170b7c281468985c62372343ca75090a2992341c4890e9519d61a3805b03f5091624a8287092a091418e4673890e121459c42af8afe0abc17b41a98352040c3ab452584ce14943aa45579a3a155a300c5fd0c01030e06184cb193519b633688af05be280a336c2e505ba239a32dc2e305c2220a327c64f0cb513ce0ab826709e519a6307897c8ccb222417289328cc30d1c19a826a8c6318c455084bb119d00ee01d898b0976222a2b6c56d13ee15a44fc456d8ada15dc564465f91ea247a32eca1b143215b45a6465b91060b8c4974659872e254a327c2e105ca2212326c2e105ca22da300c5ff0c022aba325c4b309722e12323c2af042919162c38be2887b161421e44df8bea137a321c5fb0c9d18c625f8d288c5f279c4f289dd0596227a309c9c31302226416589b88c1f0b7c16e88828b672ed42d94605902e275a2eec5e3024116e62dc8bad0ad62caa2e2c2e30d2116fe25c8fdb063116e62b3857116510aae0028127055516de09382be8b6b256416d897e8b67073c11a82148b5f39ec4a245ad818a108a2d1c491121d1686570848515c5166e68788fe855f2c3410b405380a604da130c56b072e34820dec575037901ee136826080bb01ec02e426184c20aba2cccce9137d008601a80210369165e66382a48b2b2dcc5cb87891695158e09282a48abf157c17082db1265158613286cb1f360a9a2afc94b05ba24ba2adc5f50bce18d414340b5816a050a2acc41f018d1556742878e88d311a42aa45579d3e2d0a2aac995090a266229ec1090a79150e2618339869a0a1c0ef833906390d36261842f05320c741a681fa8a7f085427e82168a7b040401b453b84e23ce229cc6170a6f09b417c8ccb161114d62668a2e8a5f3bfc02e452784ca3a9c292c3b31d71133e21984ce8a3f162c07d42cb85be0bb477084cb02820b2c3c7451d85ca1d12289c5691bb114462658bda8a07050425a850280df162c037450387361b7c80b44fd80ae06da27ac5eb0ff513ce08985c689cb1cf4223891089bf10b4267443183ba104c218842f0352068c01b44c98992139a26bc4af1d890a5e2c2806e8227054400381130ead006600c829688b7006422d4051803201421d1c019074511c600c8470863b006418e414d8032053209fc019027d039e00c80e68233006408c44d5803213f2267c019184102be00c80ae894b006488444a380321d3a245c0190e1511ee00c8dbc88df00647ab446d80323e22235c0191e9d09ae00c826a88cf0064780446580323c3a231c019141909d600c8274830300640c0431780320c5a222c01913050ffe00c8ed4877b006435243b580323b321d9c0190cb10c3600c8e90853f006474940c78032031a01bc019006d0a6600c8e7c837f01b4419416f897a0ca415685bd0b7e1a5c4254073846e31e2037c66b0ade3f342d5406d81de1d5200ac0e519a60052031c33903c5006600c8edb1ed2183a00cc7f10fae01cc3e584850bfe39dc3b7871b00c603bc1d981070031018e3f887d700e61f2c24285ff1cee1dbc38d806d0766018c5fd406d80de01b40b7407395061f0c3eb87f100e601bc24384b7076a06fc14c8c54837f2f1c23140f1884e092a031c7d70bd2018c3cc87c30f961e6c69b85ff084e39dc3b787770e36127c3c4844501de012c0788ea70eaa1edc3de84e91c5e06fc1de8503061a0a7c1ff87dc88c718043db435d8bca0d72209c4130515117616f82388897160470c4445907a1f0220dc58f05a110567ac866f0dad104e2f281dc87ff15143f043e38ace3a2a1dac07300de00645e98c54855b15d415643b38f961e6c3e184bf17b10e3e2b385890b510dfe279829e853b13ac282424d8bd632fa0e6c8ad13d20b9446141b185ba0b7c45a41698bfa18044b64165892a1dfc2f281071d4e3b740f68db502ca020c1c4813682cb1dfc2f2816502d1065611e819482df125409b416985123e2419a84a282cb09a43bf4117876616a2076ca151442120c50b40e98916255206bca5d088a29a2044c089010e385204fcb9916ea189c5a8400582620012028c61908f22f9c2ee85e5039900160c280e91e1a2ed46248051039e338c10e80c5051e3c546048005021a0e240dd8ea70fce06c405b8c7701b603041c781ed071a0dfc2a68217076e025402784dd07620f3c1c9809f18d605941f1813902d209344eb858f16f1027e1ff809f01ae39cc7328e5d02e20b5c7598f3081af03b471d8e4d1b9a3964735808901a6035c0b7845907be2192076c45709c2269a04fc10d013e169437380ed022e1a7482b829d09c232945b6429d9c821994722409f882639547318e5b1b8e027c14e83b50d29104e0b88457022e1a541da864b1b86393c14e8e5087ff0f8c1ff85a51ca6192c73743ff9c7a192c72443e39ce2392c72b8dcb1c7239d406980d707c2117a0b2cc6b06a605941138a7d16ba24b407b8dca82cb17ec73b876f0eea14643a8844b13ae05943148163040a)) (q (ReplayFast.packedGroup 6 0x47c77a87391e6a073c1388255017a0c5a41ec59709ad16ce12a85b3001520ee463822b06a520ae03084fb1e491fa62c5875e8f57157c790479d84aa1e567cb800a8d8f23bc790425184de0942053c42d091a186408f80a68d7b0be4792437b98ea3c94153428b8bd217ec1e4420f8bf617a41e4820f05163f72107c37b0b1a083a331c663054d165e3f38b09176a165a330c6ed043515e64aa894f0abe306225cc4b90ee5008e01189e6885310a44f5857914ad1966243849a865b0cb445e4621917638bc522450385c60b6c46644d78306152c2a2849b0c42140c67d8961110e25b44b784d7081a1eaa281c503093518861588503929a25744ad8959081a162427886590d79131e15889648937373c4aa44298ae215cc4ef43e3824604da0c1c26b0d96055c0c1428b8186163405d41839062186c039858106822f22039c07303063ae40dc85e50bb209a40b2828a855b15d42bb89ee8517183c1f188ef085203bc2f485fb06de0ab42a9871d067a258c1458960867b3c8423f82ed1fba131c19e8472855b059415644298aea15dc49a43e38c1e17a44be86c712d6225428189b4830701cc0c185fb11de183c75c81b9053e1764134854b141e1c1c23f812508f20cf61b18102830710b431082d5068a1224084848b0e4101ce039833d02ca0b3c21483fb1d6e05ac1d4849b0cc206e407787c107c62ad454d8aa903062b1a330c42915fa2b9c5768adf0652109c3ce43e385da3c247ef433d80e60cf4214816b0a8a152c1f143e585da0f2219eceb90bc6179419e82550c82041c0ee40738bf60f9433081b901de23bc3f0860f0e0e1e5464987e900e51b1e49f85791319198675c85e50cc10f960b285450a960f9211dc5ff0475104e20986c6886f00ac0178436905310841c84099913a264c04c8946904b2c9c5c583971751040e07e8103006d13962728bea82fb05f46b442d992722f6449b411384ce044c16c482392ee25f44bd816f12e901ce49f8935126e01cc49c42ad92ee25ec15689749027346c409481985be205e44a8893111a05bc445480f91260b7c4bd46c193a6271436089a08ff7265c60c89b28ebf17a43af47dd937e22543ee89a88c1713b427889c887c7182c4ec89d512e626144d889a313b613c413184270bda0f8a0e8c1d118923f2a3f8c96312d205bc4b046618cc23e0a305c60b156a1824569460b8c1618345bd43e5837203bc1f246019a162d121f2c60111fa1f843f88a2707ca28723fccb7f174212045ad47f18c1e1c1a3f4c5770af22c423f2c4af11211f8623489c7136212044d147b7927a24ec49c8f8512651a963db8a130ae228da1a4c6a506911f7625d86ea8faf29342b48c7a8f973a641b745098bd614223e1c4d11c211f065ba8b510f122e623decb7b16ae12045cf47b78af215cc59847ab8eb60e3a3d3c5ff0bfa2dca370c38f1c521bf2290c4eb0a410f3e37083ce8f3f2a0454345a18b42120c2438aea8f37350c2c78f5f0f1d1e662f58fd08afb15f42108405867e3dd21a8c13b0b550a2e194828b01c90cf61a8833c863f0c7c7578e3e874b0e9420245a79946169a3cac7950aea15dc5054795943215e458547818ffe0764415476b89d61d723b0cb9f099a2dea3aec5eb1a091d665d084cd16fd1d3e76c800c8e9b20ec422886f0902216214ac40d0c060a523a3c2271ce91cee2508c228e6f17642f287168cbf197c1bd822b0ea506c64cc84cb132d05ae0d8816b11d91c3e38787068e071c0c56b469d86f61a74383425b818a096a209c5690ace2732057c0af08251c8e44e8973138e26f416589848e43077c32082548e2b04fc1824711851a00245868f528e1f1ac43e986688e072ea44958b050e062e4a386cf07171a0c12385c1e310d20a62384c0db00aa065410947038bd61a2a1ebc4c307ad199e49c8c93126d184e309896e849f033c333824e84730b7c11c4701a06e3c2c1824417882e0dba0f5c20703d51bee1f883228df3162c0f240bb96ca2dbc26880ba8de7031417e464b884e1cdc125401980321e7a107c64b162e12bc58d401990d20d2c26185811e4633c402b8019041e028a25ac7a7096a2172377c893096a26ca375c5ff090a1c1a374c8d5096a2ada354ca8f1521141635484b7097e247a1a7c495068a09542f081ec86771414145c5c10881086624387aa80e7120c03941198122023410c40e7903606ac073810301fa046419d86c481cf06ac2c2828b01ce178c61c40e78356206c14580e70bc60d3a373c48d085a078a233c57f012202345fb44139e46104c1a8846686932e0c25a891a84d706ac40d8bcb1d720cdc1a4826a8dcb21a4107834d1f911b867ce8390862313b42828723062109ce13981e90dbf001c16c46cd85da3242364c31700c1004e0d5834500251b1e4e5856f13ad1b161358eb8867b0cf413546c398a63e4c2dd46c18bfa30622e2c5670b1608ac6488c59044616a2009c621023201842f1801289af17bc2e2416f890e05ba198c48509ad0a762b7829c859f17a41984195859e065235fc5ef1a4502ce2c780b28d7b159c65d44a9896612a235bc56f196d1ad61328f168d67369459741199036046223dcda508f50d7e1af856f0ace2b222cdc59b090e121447d44178d660b7c20b46b391c20b7445246b18d620b9416e88e88d63281416f88b08d5f24045ec890a8d53) (q (ReplayFast.packedGroup 6 0x1cfc38d8441164a141c60c85c102e601b421f42f58a0208140b788f1111605942fd898b130e3064172893485e70bcc4fd82e511bd0bce16e82df114505be1028165102e0814039819907760b9420d81a305e605bc220831f1342103435b42f3840a01cc1dd881705ca106c0d185fb033211044b4831f0faa27143ec89990b161adc7bc83290812103c17a82f31e3a30c2220c5f718ee15fc12c86471e4a13145eb441b927a05bc49b43e7899a24121ddc1650aea01cc0cc88ef1c5a3aac194899e805f00cc017439f93e20b944674205840a088a1cbc3250d05081619e84c100e6066410282e3056238b44b7420580e606642ba895b17d61cf439f8e830832111c3ad820512b2126c28f85470d2108162c7820516462ba41cb829114790cf667f8884855b1344254426181ee08de1cf82e8822f0ca4220407b890a28ea039c00b00f601cc36581170453255c1718894822f01ec005807304522c9408b4229801601ec039822911e2045e3ee89bf0bf63064053899a80e701ec0058eb102ae05940b9800b00f63ac40398b25055a26fa03dc07b022e1b2c11b894d05c6222a11bc261022e1b2c03d8237067a0b8c13e889b081a1adc44c433d8d9608dc442895d05be252c3f381d712b6056463f851e84c3045c365807b0452193a11bccab12a9045e03d800b022e088c0ab823682d3235416f8a86822f045c0ab807b101e05bc0b4423782ca05ce40b82df104505a60ab800b02ca20644bb41178936045c348807b0bc6256c5c88952822f045c039c4d700e5045e03d85e30a8e05a403d8959110a0b9449782f718ee256c0eb82e7083501ee1308237007601ec08b833d1315045e03d8237007609840b9811702de17a41d086eb0eb60f9c297851f077626b2297c3bb135d0f9e4d0851f133d045e0b98261007617a44e283a107361d6c22389c309da045c1f3433d9e42121c242898707762622130c5690aea263a11bc261001608dc03984d7164a0ab603984d7007617a42fd83a118321d6c156833d02ca261a19eceb904d2055c0dc83dd048e1c2415142ad82ca2682130c00b046e01cc26b8b251d7209a42ec85e502ae06e401d81650c3625a43ed897b1e420cf43f0423782e6088c01d8691093610342ba85e9103a162c67b41738a8e01ee005807b02e61b2c1148b25007608dc37585e9074217ec7908c1904c206444d580a7133906463c7875b0322367a130c9af014e1b0211bc03b12aa224c4c589c1046e2712114c7fd05ee0b4c63b823d0a1a15640528b3f003e3eda111c94d056225820b9c00b00f605cc26b800b0c3615420b9c03b03e617a424d8229056225843dc896d0f6a1fc42ba8fd107421bac192875b0f1e25943418223020a1a4402a81728453126c01d85e9129a15d40b783a10dd6253c3ad8951085a08a41448691014a05ca114c94d081a367c4ac407b801617a413086cb007601ec4788f21055a121c2428ea90a5e029c49c8229135514be4ce8229126d0ab62f48ea90a5d01ee01d85fd055a1874310848512a215e417c807a8af30ab42428579014e25422bcc5fd0af11886074876b14e50ab62fe8f2084c301cc01d82ad0bd20dbc2a98261056225b4114893084c317a44a6895b12a609844ac452f81d21e2c4e0444f94720b7c45b42238b1a367c6418caf04461d7a11bc5e907421d6c1d4844f1b3e093435f83bf02cd036e2fd82e9046e1dd417c80db00de256a11bc6950bd239dc3b78621046e14ba027c04f0dda0e422fec5770aea277a2f1c2e319fd01ce30d883102ae01ca156c5770aea3b0c15640239402008a2eec34b0e1514963b1852484a313fc1284063885e018a2eac5eb1a3d133e2b78adc805f00bc26742af84b20aba2dac3df10ad02ce30180b285370a6c52b452f917238bc521451385c60b6c44444a9885612a2286c2f918ed135e169805503710e8e59f85870a250d3e02a821a863f270c4c7816f133d0a8e02a8f42853729d40b78a58822f162c08b41218bea10b430c811f05e20a24090827186c61192104c5e905620824497420f85e214c468441438bfe17f4429407f85d620d2030c42d091a0e8a005c54500c2152c26b800b05f20b9c0c180a700fe160c507855f0076083a03fc4951dfa152c1a285f3069e095408280ff0bc6175427d84f901563abc18f81271809018600582ff09ae002c17c807f00c2160c415821480c3135c005806105f6152c47782f905ce060c2f484690e72047c3c781430f8e0d9c3a08c548287047c30c8d09057e1cdc2d184da815717842ed85dc80ff01fc2c1866080ff135c005806108fe060c23480ab023e17cc1c4850d028614bc09b406189ae002c2a588ef05f2060c2f482e90ede1d4439c8583042a075c42386c706a6231c03f85b48017135c005806108fe0d142a282710f3a190415181df0467049405b406180160d142a2854b09ae060c30d849504e2091c2cb80610cbe08ca030c5830f2a0182138c0c101b63c640ef400b8a8a135c005827108d23bdc77a8c0884e3135c00580db04e211a212dc38904a9002e2a284d70a9623bc0c185e90536091c00585fb1cee1dbc423883b074108ce50787aa80171ecc3f38bb500160a9408d823303d21b22119c23304b61ae214dc4d70a9623bc0c185e901b620f42fd8e770ede1ce410d86470dda31d414d4739941e157c1d042719dee) (ReplayFast.packedGroup 6 0x85a040c89b12ba26bc34989a080f7078c2db81fa80df031c2378f76807700ec3fe806f0a4e3a9c01d807b08420ccc63b82fb167e04c409980c708020e42037c03b0a0201bc03d85470ffa047c248842101020bdc59f845b176a1cdc6844081823e01c406f84a308ca3c1c6844053823e12341788081041e0db4137846500c20c740294081824218d40aa406f80de01ec234803b084231dc59f82e71ec901ee01d850d18ee0bec0398f51055d01be01d8547092a00ec03783e9067e108404e8f9d1dc501be039803b00de007c14485d70bca14341bd82ae80df14040db8187055d00ee280861b0aa200ec1b58491023e336c7e283b7086a10cc15f81c900de01cc2c2811908e2118c0408343072101be06f8eaf09b500ee01d86cb0a02186c01d807b00de154430b8537037e23f423485eb01b63c8413e832d01ae17fc0b740db88d2036a037c5850aa212541f484c3067e3bcc7a085e5069a09440c681e71a4e049c037407b80e600ee01d8ea701fa03bc0b2819911fa04fc03d85690ade2df46498b5880f723f40b985fb05d21f4c3b7873f0e36141c35785c1087e103a01dc03b0a02186c03d850118a2066409f81bf91fa11a42c28501082606fa06dc56f0bf639dc3bb849f057901ee39580710aa2185c24a83e9067e3bcc18e85e50392349c153812705f601be063846300f500ee2808b250a02066401d80db1d4e03f409f806e82e716842cd82df1c5a056a06dc8ef0332140459281730fce07ac2348f870396036c14d41cb85c6205a0b9c501164a01be477846902e63e1a01dc50102ca1cac30d8551164a01c46288495033200ec09f806f0c7219041088205060a07ec17383251d5607dc1a988c70c3a3de209fc151161101be0b2803b0a022c940cc81bf0a02186c2a8816500762c9403884950332185c2f5861d027e18ec33a81b708ca072415382e700de072c2c5827a8397231c7ef89ad099a270a09fc5010c3615440b2803b164a01c424a81990bd6081409f81c903963f5400281b7026e017c4388391060a101c12382090d6e09ee1a98e2c8413231c3b989d6827f140430d84950aa2185c104808100be0a242f08eed05f6031c1b4807b027e1502104c5010c3615440b2803b164a01c4628861708ca135415382e705f601bc2c3854106d2031a037c64305161e4c1a9806f118d0816082831d08ca07240928d2683ef0d4c64888c6837f3e1c22388c6836320242438804835302441ed416f9cee1dc4676832106dd05a614c824482b719cc300413b9c6a385c712867b1bd101ee2a88369072101c601a8cde805f00bc0b2802f02de01ec158895b09da04ec23f815b1ac21ab4779807101ae179436f81d703fa1a1a0adc07b0562256c45f81bf005e05bc2f586ad01ae056c0b4858b03ee384c31782970f25056e4ad809d0726151c6a68958827701ec158895b117e06fc01785fb02de0ba479087d30c92056c3bb8199064a127c09d8d6114ea29bc373876514c904ee1a9855f18ee3ba417b407b837e00bc0b782f503620ae46b0813b03521ab403d8209090a2ac410288d084130bd446a8ac3040b0b8c254407b80f628fa09dc02f02de06c46b082b905ea06fc79083bb027625ba0d8c2f5037e05bc01784c30bf617ac204836f07520e6c3838553093a11fc0d882051576236c5618a8b1f0a1ab455842058bd638b413d8310837f15a467b41b1947e1bac3568a3a83532b1424286ad156505a653788c90d16293a0adc6cd027500be0b7861b0a02056c3f084c10bee05a40df8205090e265c44681b1059625dc312826702ae1d5427981a90a4a1b7c2c2802f03d61e6c4ce42058ad217dc2f58501112626cc345897b0c4a099c0ab875509e606a429281990dbe00bc0eb8209138105a60ad84c10bee186c3f0816f040a15a40b48487153e233c265844f05be0e7c3cf85850c4a099c0ab87550352149436f802f03d61e6c552416982b608142b484c10bee186c3f08501089e05a4312826702ae1d5427981a90a4a066436f802f03ae2b04104c58f09c9081655384871585056e47e85fb02de0ba43ba8777093e056c0df85690fa61c1c0cc81570c1e16141d1806f057906fe4cf89b913861ca4309415b82b60ac417487750ede05bc24d84d712b622142b483a30411056e174876d1d0623f42fd816f040a0b14383896305d21dbc38d85fb037e056c0ab872903321f4c55d42c58a0215a42b6835f08362b0a102c2e90eea05bc26b896f0746081215ec9bb0ece27120adc2e90ede188c38d82bd05be056c54242bd85d21dbc31188cd11a6132c16282bd15b106fe55b81bf02d1135e174876f0c461c6c47e85fb1d82126c348856f0e0e135c158888512a6056e419815b0589135e2f189488983196476042058eee127c3b788fd040a1d1428e864c84570504162413b85d21dd4335876f0ea215bc2fd87d30b1608ac0ac813b0b5112a62c585eb1c5a1fa4075813b1039113e31885fb0c360ff438344478bf60ba4383877500de0d4a19cc4c3092a0ce2134ceb9037209a408143a38b0a096421083a2881f103c16f8ae48837108459f86451575103e2f585050cfa2d62204c503089d0eee3448a4085eb1ba425d82f4863f1bbc25d87e485eb12bc469420593ea27c44f984870ecd05be280820500e60bd40d1819902de00ec4c581650bf6261c2438e770ede))))) (q (q (q (ReplayFast.packedGroup 6 0x75407e85fb1cee1dbc3b6871b1d0615141028573010103f60de81eb08d208c411982e904a20b744a5894f04da03f2128c16f13c508ce170827f0ccd08c62348f2083d706f40ea807b0a8a08dc507855f03c31bac4d781911355075600689cd001a06f449f8573001a07343ee41c381ee24920dec1bd038607520dec86d138e12b40de886d001a12dc4e7882f1345075643689c710da257c43681d50d4a17bc0e4827b0a8a0e6c74189db13aa2e9c4de41d590da06f40e480ab868215142c085f30c32047c24880ab029a095203dc495068a16041f783e90986151433a904501d201ec1e183ce83970e843c7874e839300344e741bd837a070e436800d0a96273a0dec1bd10da35b20dec86d001a273c2a2886d046e07240de8a7d14ce29ec53888cb14a2163439341918bd206420dfce770eea19ac37041919e420e840c841bd946617bc1d0878f044e1d3a0cdc999134e1a4c449416185d21dbc311800d02c2292c461822b14d505864be8895027a26d20a4c4f10dc5015e02b80a2827b03dc1158ed3106504a63018a2e81fb1a844a9406b899a138c3c18cae807717bc6bd401b8b5e15cc2b38942801b0034436801b0fe9003600680770076151c006803b0cae3a9c365870d0ac60bec2ac806b05f2149c12c857f03462cfc09981310b3a3edc2008647066620a2035c86d003614041fc800d003621b436580e31d4e0594077819a80770034436801b00ee00ec035407781c6070c0a4406b80360a3c0068279056a1b6c7e78ea701fa21b407181610c2e135403b85270a6e04f40b28f0909b20d940f9861700221b2c0cc8ea70bd61d7471685bd09de38447ef858705ce08c42a0806b03c231d43fc81291c6d01de30b816500221b2c0cc80e30bd6140403b856118b60b9c0b5875d1c5a16f43ac8fde82c321b4006801b02ca004475380ef0d9606640b0813d0fce0be45da856282c317ac0b0419b802206642f5850118521f9c0b581618eba0dbc2e084eb0e3a2d5c3de843e82b314042a8413d90da006c056c89d05be2612006c86d00361fd400640178bd606f2006c86d0036257c006886d003602b4286813d10da006c44e89d90ad2005a09ec50d00a617ac44e8985136227644de8569047102b62f58ed104f604f4515892302c205643f38d6103ae02b459041618aee248c0088b4901ee07aa0acca2b0aee09ec7688161073a05620b0ca2b12462be42bb85eb16e208e45c4413d827a08dc008827b1da205842bb88b51412287c12881d50da61c941158a2882c338b40df892b01ee2d6a09ec23700a604f20acc1bf1d5603bc1cb413d9ada09ec7688e2d0a0217ac1fc8b0512562dfc11c8b92801b006c436895f10da006c01d823710da006c006889d002f21b400d80110bd600f41d684a1051e0adc3f787f31346261436d81cb01ee0cac19381bf0336005c09e8160801b006c436803b1ada003201dc56f13b50036436801b02b20034171803d125a1f9c0eb8209125500362f58e2d1eb606fc3ae8eab0eb61e3c07785bd0b820c9449582370d063c2411986831e120ea424e8297001a0f741f4803a852f2be422e8b88801b00342d284e682b321b400d85eb04fa276c44e8399089a0a5c4c287e703ae05644ec42978bd60ea424e89c7137a029c7c289b084f730dc6bb426181ee268a128ca1f01ee22d211bc2f90a72165a119cb07125a11745ca421185c215dc0f5420f87263a32104c58b09c9081649c89451c3a25020fdc2170436061c35e41f7874220443c78ba3195e2e7a0f3c5930e8d078e2758508839717ac755836f0502154c38e833a807b00f452882e311d907260e489ed05ba29420e4c2e105b628220dac92916f230d453c41b196aa2cec5a386090a6906762aa831882e7163440e41559fb20a72074c0a307ad037e79f807880772c545908adf11f23e1458c401b8a0200ec06f801b005a06d40478b090d96055447e87ad0aee1fdc79080e90361055605385010076037c00d802d036a1b2c18f87ad0aee023c58487cf0fee17ac790813f890a209c42d82390f4500a6136802881db1cec39740df8076140406f86cb1f36037475380ef02ca04fc2b4857701da286c11b8a24827f037c01d85010d963e6c06e816501c630a43f388fd033205cc0cc85010bf61f4c282870e81bf00ec28081b300e6037c09f8565039205542348619023e10840ce83670b46336c05b8f7f05fe305a0cec3b5018e305c17d82431ded05562bb803b05d21dbc3118155038a06744f289e1113e279c11589dc833b24dc49d826111050556174876f0e3617ec2bb88fd033a278c0aa89e6833b067416c413f81be23f401d813f08d207142af869701d303a41408e2d1d5610ec4cf419d926e03dc441413f81be23f401d81e281bf00ec05380df0aee067401d8501036601cc06f81c91ac215dc31480a705d2072c3b786230f6d037e280803b014e06cc03981e70c3a0c7c09f80df033b24f42428938827f11fc2a1803101ae0fa4779813f0abe3f74173823281bf196c0ce80df01de06fa0f5c19d037d079e01d831f03c7193c79041cb915605bc45341c98aee15bc4a241c3823e01d423881c9057d03a6280855f037e03a40ce81c2837f17ac2e1418d8c5a1fec25784b1133105be2fd8155899a33b2090c5771a8d037e3838eab08fe0c947d840db898a1cb204ec091011a) (ReplayFast.packedGroup 6 0x1c1c19088c70a2631a467a4029805221ea01ac0bf09ba024c0488869105a008c40380fd092a00a42f487cf028604fc3838e6d183a38dc2ae88c6805300f44058859110200ec437402385d601fc2b5887c800b00343ef8003800a01dc0014005800a15140068003000a152475380ef02ca008a00fc82502b9001600f854b00de000c02580290bf6015c01a8053003e069c077805111de00143f08078800b09940024079941e3c8473b87750cd61dbc3a8871b0ee217a403c869d0cda0bcc358848f088501be01a8107000500a60378057009600a2002c2f9000a158a014c227005101be2a5801e805327544ec84f10051015e001801f0096014402b806f0a9608dc3f0806991fa17ec0344079943a105a037c057003e000c02580510a96004426c8f09046e05ac2c98a33044e35bc0e54057803e0d042c0800300a606bc0d380510bba130c1c5805707b101a673b87710bd2183c00d836e80a71b2c001405183561b2a025c54d003d00d67538002804726a444a89cf133612fc649401f800605944368ea701de1b2c0068349003e068c1d9802318ee195c099813105f601bc2ac836108820ccc1c8402380461e9c2ab8e770ede1db438d8e830b2a1c6c01a8bd9135100d65a18b351c3a2d3a011cb99174a1f045ba8bab0f1a1c6200fc00d10da0d24753816501de1b2c0718f9b18521f9c334856305ce027c3d385571cee1c1c3b7871b0cba2f644198b5e8017089c1e44005976a3c540bf400380a6152c0298545015600d400286190046014c2c185f30a9a012c00f84fb034a09bc00583c504b613141138bb50b26000c331404b806a001430c802300a6160c040811f057e04f42d1806e806b001402985f3004615141a080ed006a047c2488f1704e2014201ac1ad01420be40c6400580a6151401180530b0601e401a8005010213e419b804b0d7a008c03c8053066e160c01a8005010213e4025823704aa081c58683070a9a02ac0f9800d054a04b4095859303e203142d684d901fa0eac18d8469044e025472f8e73077e36ca025c1110c8e0a94776846f025a04ac1b086fb072100161d8802300a6160c03c833709f2095401a80ab02160c1c2a6800d000a012c35e8207041a0a94060812d02560f6426c8095080e17ec23480b68097014c01185830156153403c8035060e0cdc08584f904aa00142c984d900960a9417d8463018e0d841d2404b8156003401180530a9a01e4183833702160ec42c184f904aa00d401980050fce3be402584690bf61364096812b016e037c203863b07220d84037404b89b2164c1138f090112397c6e68e231c7638cc02580d900d205ec4314005876223f40068bb5039e3c540028f970fce031406084dd012a17ec23480df071604a47758cec8253164c0b089c481bf0f3c20380b6812b164c1138f091c9a397c6c080cf17bd01e6011805300f202ac47e80df012a160c35e8110823715c42df411185fe191a06fc54d14b6160c00f81a501da002c1e281e90dda00f41138f4704360e84123875b0b562cc45c085bf174502562c18081054a046c01b8317035a0632040cbb5039e094c32340798156014c2a68023068203b403c82f91e2a028401b86bd0a76046c15f82f901be17e417c8f3f05ce0bfc09987e109b223f404080b7025204ec2d28f0480f3008c029834101da02ac2a688fd14b6160c0f9818d035a119401b811b05520a942fc870d176a2bfc5c68f0d000a18ec3f380c5042e044426e809500f20e4420380b708d231ac3fc8227007a159c40e40b791fa020473b876f0eea1ddc38d866b093e13a44e0819b12b60e3c4e240819e12079a03cc11b054a2ed40dd80b701aa0d042a6828f08fe0e2c099844b00f20e4c09c808106a6271447e81b1036a39dc3b784cd0a32058c48641b5899a2e020d8cced044e29f46438dcc810323f404081b10b4e089c73b8777093e08640b0c32102c23c820d8ce731cba38246be8e6508c20fac1ca408194b6020419081610e0e07dc3b080b30eb10206208840b0362020467682271cb106c60d88081899a26c404081bf135906c667682271c1e117c71d418d81da160c2d94129817606c44e28129036905862b383b9123e256c07b8b44829b132c1f340a18b06007c0d680a11e8504f61808303054a2ed432340ab80a61514011823700a612541a280ed015503f618f8f0901ae02ec2f485130d1a078407e40ed8b0613ec0d2825481570d143728583015609140f6863b00aa0a8c386856305fe07ea055c5e10b960a6203dcd6f1c21014e006807b137e014c11b800d1db6266c055848717162bf453b8925038603b411540ab801a266c0b08a7717162bf409e892480a7014c03dc00d015626fc4d48485069201ea055c86d0391029e3b38edf10650206174876d1d061dd43358b770fc621442e240299362264c4de82ad13b1008e0de80230102029c24381c500520582053c0a7037a0034014899a810306f400689bf00531244055814d0015008e0de80230052020431485fb03190206011800d010205be2a589be810306f4011802908d200342a5807b82de26a2014c54b036601cc1f48f130af9008e18f81bd0102271403d846903aa279c52f82e90ae63c84011802914d10756119893d0ae63c8203dc1bd010207542f4807b141e08dc07ec9a712f626cc11c889281030c7c0de81eb08d2)) (q (ReplayFast.packedGroup 6 0x3b5c2eb869f0bb2076c019895514da29546d58a788067195476b85d701de1a7c006854900662474479891512522e44493403385c617bc07786551dae175c00685490ed2030c34f803b00662cac5c7842b1d1e2eb2019c6551dae175c077869f001a15242dc800d0a9203bc32a8ed70bae1da40618287095a07b434f80bb0bf23b9c7ef82e705da0c1412383890ee60f8c09b8031003a00cc3598adb081a25ea01dc00d0caa3b5c2ec80ef03b6175c2a4876914c617bc01d8b37050e1a7c4848b6b095a2c4c06182e30a9e2de4035c40d0ae2139a01dc6551dae176407781db0ed215240068a6301ee2422006c03b00d619543b489950caa15342a7803b01763b5c2ec80ef03b617e42eb8769050e1a7c0f684ad064a035c4d7809b16d2003458840d794ca298406b8034807701ac32a8ed70bb203bc0ed80f306e2253c13f828111fa153c2a689a10076266a079c0f301de195476b85d703da0c9414384ad0d3e17640ed85f90a9e050c2c680f912aa262c4d985ef05c615c43e140f98b1a133470e80350f26153433580fb131903ce03586551dae176407781db0bf2175c3b4888d050e1a7c2568893110a222c006814480d719543b4806b01e63b5c2ec80ef03b62542079c0f700d619543b4888e813704843e487cd013501ae0a2843911fa195476b85d901de076c0358955090213343c28e1c80d702ec32a8ed70bf203dc07980f904be10e447e88930b1a109c2f68481099a38740ce806b1d7e1e3c2068067211613ac1bf854d0f4902ee32a87691dce153c0d28173017603dc46888dd0336235205dc0bb1dce258a0b9c0bb034a15247738aa501ee236205dc1a50bde153c07786551dae175c2a487691dce1a7c35480bb155e236454a8ad115822ae41718571081a132205dc6551dae175c0778ee70d3e07b40d2854f0bf21da44b483250d5217bc0b98ab311ba2a6405d8abd05c610ac7478ad482e7003454684cd006a1534549400d8b1a17bc2b8840d02e6003476341a59dce195476b85d901de076c4a4419b8b1a00b20c7c18f0006066c242849a8033130c03180190696160408280a28337000c0c784c712a1063e0b28468800b02fc26a8004831b1b7406980cb1ae905ee2f5867c82c312bc2658652828b153c0a1c17d002e251403b895d1136271425d814501de08440a1401780ee257444d82e3138a12ec2f7816113b6195476d89af02f620542e9843d002e18146894017932201dc4ae816113b6000c4b8854913a6271476d89af099a183412f889b05c612ec2f7854d139a2c9400b8bbf09d63f7c3a484530522148a0bec17d13b5051603b8145113606340018971058601dc4ae825f05c6271425d818d0bde26bc24b88150a92175c4e989bb0d3e10ac30287a113ad063603b817b028905f603b80f082f723f44d0807712ba17bc4e2800312e2097c3038edb0a9215344d789d3139a109c24084cd09d6422c37a407780ee276c4e286551db626bc0bd8165093223f44d08ed7090217640ed80ef0826192a0bdc0770a9a276a03bc00302ca01dc4d789a1084e25c44e2848502c713340644077938a1fb40b28077134200bc4e68183034e0a7c0d7846d09f20d8c19b83230726143c4dd4117897a045a0b0c00319f505760788a7c82b7000c59941598fae1c0a0aac5670d4505362f2817c828b03c44ed41438a9a273209fc0031ba501be01f841500dd04f620684b88277000c24d40c984760a4c56c409b853a1cfc3ad873d1d0615bc2c68c83016232bc6f985aa8003032404d80008123162c048412980063e82088c4f904a902ae2c580aa8217000c4b240b583b202d412e40fd89a226f2078c0030d21028e0518cf0808b17fc1988045080e0e4c76440db81b6187a071c15b0ff1037e05b8fa681b716342c589d0801727644af897313b626142b382db001500ae019802b006211b206cc4031e21030681f8046817b17ac2b7839a816f000c0178eb0816b162c314862d0592051426985bd0f2e1df2055c77d0f2619ac168856f1ef20d4437c40a18c0e0bb4288400b8c0e0bb4005409f937e26a426689cd112a028404f8eee814327344df89a9090a273c0508e1d0a922722050c9bf135212044cd889509761e3c0b2841312ae08a42f783a0813f1ccc741869b13950256295824315fd02462668cf30631023e4d882b112a1023613d8c3711950226040873d053902062c686071d06106464182910a4101fe0d5818280f306b40d2803680df08845f94069877e015e34083d50cfe1bdc7d78309004e063c19785150b3e0562029c003005d0146784802f0b31012e28d8856808b12145a9403b8ade1f2a01ac155195d00b624084cd096e1e1418c4011853207b2006c2e30299001620180448007000c00680930012023405a800d000a1b2c2e985df0556076a006c003017e0044006811f09220dac26d8474801b00440028ea701de0594436800304ca003401a843709ed00460028ea701de059443680030ec600b400686b5006a206c00886570af621dc06d40118e9a0acc034874d10b22114008816b01e100d6427884110ea12d464940298f0221fa002c0050a8a000c05f80bd0f8e00a408f82bf09b61c7a014c0290a960012014c003000a023c584886d006a1d3447e802900460f44203803b0f9e288c60e8d51194a21aa01dc839110100a601487cf0286) (ReplayFast.packedGroup 6 0x35ac2958cd900eb05dc5dc404d80ea2fc40268bdc8197014431b8304810317cc2fb872b0b9a172431b85f100061c0463780510c6e1c5203ac041007e329a028c2ff00a2000c2fa88fd00ea17cc2f885f70026018405b89c70fc2033444e895f139e133411a81d305c60f4c2a3814280a3000c03a85f10bea04b426c8051010102ae2f885f50fc102063f08d6680a317cc2f8805080eb000c04085f30b9a17242e885f10bee173c1b580750922241c69282ff08d6150405b8fa102fe022a040c0af0be202fc4ea80ab048e000c2f985f10bee050c030856f010216347b040af8be202fc2f989ce815717cc2fb8259036602bc4008257015617c42d880bf13aa3e9c64c8cb90a3632a41b380c6817f17cc2fb80b6817b2f845fa851b180d02be05585d11a1102ae11a800303a5029606582030491028611f8d170b3900de01b8af4813f00dc177409d806e3ed204bc0371ee5023e20184dc8117000c391408995de1b140d1846c810f096425284450afe2cfc21086468057000c09d8ac6803b007401540838006375a03cc96705da25e2039c07303fe080c6724073993a07e4650406985223c12030c0b712e50156635858901c5013e130895e807b000c6b24029827e253a009c08f0215004600980110ec621a43ff87a910ce20dc0148878802300440848101007a10bc18686c480230d1405781af034e1254008403d868a3e0a01bc0370006022c01e87d102ca1f1428787d8807b00dc3dc82b10f6100de3ec87f3001a11fc76d87cd0fa2021c2158114806712640064031988e30fc2d28c4e8047124c006401f8b1a02f2005c4890d5a10b4144801f14221a0c7c186410062002c04e802300c203b4320834f161a0b02011c64106c601a4038821b0796013a005c03306d60d8c21686ad0912007c34180ff1f06026c001800d04b2002c01b82770046369440382e701e2088c14a813a806f01cc03c80b68017000c3fa806101da09cc3f5800a8067007c34181250d5a00cc244847507ea096421140338912007c771868280631e441d38c630722049c62a401f868a10b4144805509121ab4001803700e600340b288130fd6007c01e8753012e00cc01880830c820f140c984df01121bb416940838106355a044c1d70111020e356842d006e007c001834500e61224006816510260c940414089813e056411380ea810701cc006803d0ea61fac0928b0313aa1e6404f4033810605a200fc489001a1ab401b807300660cd41a28325085a0a240c0847b198e075c58180a505a6007c11382c713b1020e32083cd1e8500de0198335068a10b4144803708f6061c0b281b6806f000c02a803301060cd42168289091217d4050818b006e0c7408e8089026d0286050811d01fe3cfc79b40a18c221ab400180330106066419a8345085a0a2401b81a30fd602dc409803d0c2a18444ea86ad0ea60d14192800303c6027e5668b991716028457e4083891210b46d28083160609da04bc7eb0352119c41b888110de091c09e40338d5a000c019809f0de6025a04fc33509120dcc019809f0d5a01cc055800d0fe902ae07f8489066a10b4144805500060c7413a81e909be04945f382bb032d027e21682890d5a000c6ab864102320f143788195047a0bf40f48f2d006d00ce19a842d0512000c1c4809f09b602fc37987af0065027e2448373085a315423985d91a02047419a8345085a0a2435680031aae027c83086ed02ca0b0204fcecb006700cc01b4097a0c21bb4222821280ab12243568003085a189431985d30bb6177c31a855b14220a3400486f3013e015404b409f851a002431290610e2102261ba83871ccd01a627c8f2e807701a40234035830a13f2019c151031100b607285c1022d00362a7802d038e066401986550286133c2a68769135200b40e38199006619540a184cf0a9a00340b289bf0076266a016c6550a9a00b40a1876912a2255c0198089195e1e4c335858d005a003432a8ed70bae15bc18a81ef006a16ac2038355064a091c1c8830512aa04c4173862703da253a044c02d099a2552016c54f028615340168089064a00cc32a87691dce259404f80ab05c6221a055c8fd00663b9c126896a813f163419285ef067e25a4266803511ae2a4c171811a811315340168325006619543b4859f0112027a016c0ab0caa1da477389651dce195476b8033015615342f7802d01ae0b8c13e84cf11ad035e019858d0caa3b5c2fc80d7095a02f2016c58d0bae15bc2b88a931de62a8c0168abe81af00cc2c686551dae17e42e985d70ef6159404d80bd87920e8442a40ab8caa15342cf8769013e195476b85d7013600cc055827d099d02ee3c3827d0157020405e40338a9a00ca04dc4ad03be23f2019c0330bde152477389c112da27242a78143013615bc16d80a1136d026e32a8ed70bf215244e087691356153c0a184cd1dce25b42ec897f13a2182c04d882103f9026e0a189d101562722019c54912b200cc2a4899d0caa3b5c2ec877e806700cc32a87690a9226aa019c00d0a9200cc2a7803b173a152404d854d1391026e32a8549001a071c0cc8ed70076026c5f58b9a813717e432a873f02aa2e6a01dc7890e361cd425b8481192900ce0068549118a12fc3158954801b195476b85d901de076c006854912b200cc0068549133a03dc44b40338a9e00342a480ef0caa))) (q (q (ReplayFast.packedGroup 6 0x9e0138015000217cc2fa85f7007600fc23f813706f2319c40183eb072a3194210805c807f00ec00a838b18e100ee00a803908ae11841c583791a91009e2e485cf1806009c5ea803b180211dc22b80388077300c0138bd502e200541bb838117ea2fc423083eb0d561bfc2968f2902662f4201ac37708f9009e00a8c03007604b4600804908aa0de45fa4015802a009c00080510b3e00d4285803f18da31cc63883e106fa0e146338c651d0219bc33c8f4907aa421c187403f825a009c2f985f10bee02dc0ad812512be227407b8c4a806b00540138bd5025a300200ac10d0b92173c38b85f10bee004c02880010c6e18f42dd85f70be600fc0388047036607cc04a80270b3e17c42fa80351abe300c68a8d4b19ba08841ef85b50da202fc28b80af002a268a01ac06702e2118401a404788021a6201ac0010b3e01446a28d07199a00d41f08221012d00fe0138001007217c42fa8547015e02fc4d189d509d600544c985f10a8e01442f986370c7a16ec31f85f7007e359c65a83851f4e04bc0508214807f17c407e40398be217dc00940278b9217c42fa85cf08fe009c08684770fc100d60288038804f014401a80270073142c0698be8806b31b4092884d188d009e23f80351806009c5ea8039007704945e84039809210ec22a8bf106e62fd201ac039006a02e4389403998e617cc2f885f7016e056c09289c7004a313201ac4e107c24404000402798022ff42fa8c0309c22662012c4810091000601a802500a2031c28a8001004e2fa46728cc10a161a145b140278002031c01a8025009a009c028850b0bee18f42f981b30a7e05d40f98515214219bc33b8f591ece0f1c124821f1979009e2fb80010c7a01442f9804d036614fc0ba82170be205f40638515006a00945fe8be10b4a0f1c60386bb0a52415c02c40018bee00ec8278025030e1b6402f805b007217cc0d981f3018e00d402885f102fa00fc0c6800117fa2f345f885a5008e0efc60380570a522fd2000c5f30be217d42fb8027185a311c00080b7009d009e28a85a5004e332469e85b50a5234ba013c5151d0219bc3388f491fce009c0238c330a52309a01fc0511a1a2fa460f8d0301823a0201dc051009a328401a8cc102ee2fa401f80250a1634342f8817d018e14542fa803b03e642140a7816d0cde19c42b78f491eb20ebc0e0819f1a320ac412f85291346341c29980270b22183421383130ba901362f8803502fa031c28a802500a218f4026805517fa2f842d28c8d180e1aec01d852920ae086c02ccbf51f46009c6124055818e17c401a817d009a145401280510c7a142c02a8cd50b4a338401d852904363334842866f1e923e7c0138cd100b2332202ac0c70be205f4026803f0a2a1054646404d8a2a00d40128bdd193232c42da85a5195214a465c403b818e14542f985f100aa00d402885f702fa013428a85a500762f7464c8cb90b6a14a46544055806a00940288bfd19aa3434658850b02963232026c0df194100d62f985f10aa200d401280730a62015401a8025009a14ac2f885f30bee06cc28a838500ca050c2d28cb91ad600fc7d380751a9e120c29940758bea17dc640894e80cb358c6a28cb1044a00fc36b866f0cee3d247b38fa3014a354c02c8c2c809b17cc2fb853100aa06cc01a8515004a14ac02680651a890136026851500de353c03a8d3c80ab00d4012805500e72ff4295806f180d015601a802500aa3514295806f1a9d015629580350a2a009402a806500e634f40208075804e415c33c86d680e700d4037c5a502850196028850b1ac634d41f686ce80ab014431e805500dd00d601280510c7a34345f4853101a2341c01a806500df04a410a406580a200945f485311a0e34340688035194200ee2f985f10bee037a01ac0510be617c42fb805510c200d40d98d030072307c0f9803a80ab017c430403780a201cc60f8c1503ea306a012c38b0b92173c01283f307ea11cc055802507ea17242e783f308e60fdc2f885f3010232cc0668d6b1ace089c0298598804b015406580810c7e18f40128cb307060de469c80cd006e33642118f41017900de01f80511a221b5c3378f491a920c247fb80cf00ca17242e7822100de3eac01b828f1ad603543538d6708e60fac091809d0d56043c638402580aa032c04080e306f20e0c0268025088a01f4028863d042a3d247ac809300ea17c42fa8c8d01ae332465e835b03ea11440d0818f1455024e64c8b63193901d66838cc11a060c2403a40258102032c02a80e306f20e0c0268445004a01f6337807c804b09041c18f49012600946758cef06b60b5c184845119f20d641f6808f19f9024e6548ca71f460b5c6568cb501260ffa012cf4900ca01440bc80251a0e340c184835b013e114422c80d518ba0a840914025819e087c01240e38a2a031e2f985f10aa102f612080c680ab032c1bc80e501c6145434785f106f2039407183831802032c31f85c90bea18f42e78c07017a09042118f4107fe11cc02a40e597ea30042e485f10b9e0fc41fa841d17f2300c239818f08aa2d9a071c37917ea0e0c5f8808117ba30040288be901c62f845ff883f06b5038e06582410be217cc2a88c010b9e02ac581811f120e118c21140d780a2341c6468ccc819b14540288c011a2235241c1803f019e34e483c83090cde3d247ac835907da) (ReplayFast.packedGroup 6 0xb5400183730aa2335c1058615023a136c002c0c5003e0012020c763008101d62a2806280e7099c0ab875501ce066436f8007002e075c10440718b1a050a027c04f007100ee25784b300750186001806080df185407040118a9a0042035c4b70c9501a62b78e78808b23f400a804480cf005c00680670a8e018a033c0370a96001c12c857f09961e6a032c01d002a00aa003c007139d00460038010809f001c0274063800e275202fc0070131017600380ac80b7001c0464059800e1a9202bc0071e11015600383f880a7001c0b54051800e0fea026c007044d012e0038f468093001c5194047800e35c2022c0070ea50106003880a807f001c5c0403d800e2cc201dc007164100e6003889c806f001c4e34035800e1fd2018c007158d00be00389848057001c4c94029800e26c2013c007128d008e003895e8043001c4b9401d800e268a00dc0071026152c7a34017800e2762009c54b0041001e01380130306069c0d78003003a01dc00d8007002e20c430d8165006226643f089a7127a324c2b980ef1e421d5416e897a803b006c029816e8037006c00e854b028500760098165003a12ec0118003000e17ec00b85e91cee1dc41168931126e24e42138162803b004c00d854b003a01da011c007031d0076003888f003633d42c68545112d006e0298013000625ac00389a9099a12140b2899b084e0322003c0030046004c0018183034e15140e881af000e005c4188165003a152c248846d062e122c03b801b0b26036c1b18f2f072600ac0178487133e00a44ce402f80d238c2015c0030c360ff44b686fd12dd001e0098003002e20c40138183035e069c2a2803112d224f44e0854b00ee15cc2c6800705160b94449400785ce0bb44bd8755000e30ea014cd55052202ca013c0030045005e009800300fe008a009c0170562255401781f30056005c158861b0052057400180b7044615c420680350026151400580270d2e1eea01ac0170562186c014815d0056000c111840d006a12ec242809119ed00be05b8017056225540178017056215144ac402f806a12ec00b82b1005200ac214861b02ba193c0c8402b802e0ac44aa80150c3600a40ae80b70d2e151401e858d004a3072014c54b016d005e05b854b000600d44a482e30bf6005c30d802b00523eb43b783fd1ced00ae0a18003006a2524171861b0bd2005411186a91df601ac0154017800600bc2a580170ace25ba017c003126215cc017403580060cf2018c4ad02d223f2017c54b01e1009e4ac807f1281008e0118165016d008e05b802f0046266c4df8487004e03bc053800c804f00bc44a875512fa0b2c006402589960032011c02f12d500263128c630012000c8304001800228d200fc001103d006600085e6802b008c1f48107002a04ec00a83e9020e02dc00a800d07d2041c35680450025005604586ad002a15942c085850032014c0c783491e4205940e640198d5a3c246b680031d6e00542c285810aca003419f84c3092a0fa4082810703be018c3f5808d084a0ea41cd849d1d0612ac09c818105ce194200ac001002a1ab400c8f091ada130c3df80250fd6007a012c4c3002a0cfc7a0802503ba10c43ab8113030e0532012c267002a0cfc36f802500c6009c1c58404804f0c2c0ab40258212130c7a0853d04e6028a00fc4c3067e3d04006849507d2041419c81df04e61094519808d041e03a200ccd610d5a17ec02985e909860cfc7a0818f1cee1dc400a834902ca0fa419c8273145a07341b74015892a1b9400c400d806626f4006808312a500360128549004e009400a8edb001a19542a7807708fe124c47e817b0e6a007c48a8b8501863bba00fc56f0bd6180c00f4025804a26f2013c9b5004a15344de4025804a000c017854b1369009601380250c3617a4001807912ce25e40be893b04c602d44dc402780fe000c01789b4804b014c4da82670049005600a89b50066014c4de4015802a009c018807f006a0b7c2a68918806b153457b4031806222a416f89fe80630b7417288e2804f224401387310029009e172893a804b060c03f81a70cc9005644882e312a50006000838d004e005400080510be618dc2f8863d0bee16ec05b815b0286271c09880250061009e00a800100a218dc31e8357002a009c6b580511a2200041c6806f1ab9009e09a8000802b000402885f30b9218dc2f885f50bee173c05b815b0fea257c18283bd026a04c4095889d0e2e03dc3f08c4a800301042e48039004e173c00080510c6e18f42dd838b08f20e0c00a803b006a340a00ac0150196000402886370c7a16ec1fa8445070600dc0138bf517c22f945f88fa9180d00ee2e48039004e173c00080510c6e18f42dd838b08f20e0c01b803b008e00fc01a8cc8808f014431b863d0b7600d469e40419efe005201cc039002a000402886370c7a023c2dd403f87da012a01dc027000200d46974037806e3a5c00a40399d42005201bc0010c6e18f42a380030d85009e00080510c6e18f41bc85bb0a8e005406c80ca802b009c00a80010006241c0288637060a17cc2f885f70842107c0438445016e251c05481b3006d00d60208003120e167c092812d006a093c10e841f0d7100d60288d11187e10ec0ad4027802a17242e78027006a11da013c015004e00e41c58d668073009c00a803906f2352a01cc8030071)) (q (ReplayFast.packedGroup 5 0x243aa80ef11fa0064213824b000201da004c013004500060098023000209ac0034001806e010c00e800f00560ca4008840d0162018c01c80350062004c01180190922022403784331a4a007c093800102ae01740164001850a0004004871102a5007e0098023003a003c01583290022007c3aa81b900ba06647564043803a003c01583290022103400180210c0e007c009802303e60064077806d005e0bb40dc8199078201a475581e502be010c11280848073003c015801f002200a401b87e1081a024400b402d897a0e641b784490e3a00b2018c5ed0039003e0068031003200bc01c801d02820b7c01b84cb001d00c6009802300e60042009c013005e00c4020c2e3007100c601b800d008a17bc00c83a10f1e0e64226839b0996005c008858b003205843bc82011019004e16d80450bde0064009800307421e3c0088031004b181c176877d002d004e01c85ef00320b6c022839b0e4a0074115800c8023050c2a5814300ce004c011802705c2006406f88fd009e0042009c1430032009400981b901de007401b87e100d600a2009c14300ce000c41880130082069c0d7846c8083050c020802511fa019c00c82cf003a009c01b802900d6344c07782dd0eaa00ba020c7e1004b152c248806700160094166804103723ae41348363024a0d72020c0670016014c00388fd003206642a3876b00c500963658f9b01b9007e00e84bd0055006600c814300ce01542a581430033159c00b40118bde0eb4253800300f1002e008800500060064012801f04f2016c2f780450a96037c00540258032152c02a40198286000c00b858b0031007e13c804e8033159c00c860700410066008827900b617bc0228e11004a00da008c0050046004400c8027008a007403b85ed00c6005c024804d161e38ac0a440198c4a008c13380010c2a010400f801909fe040c3aa401f886a055c13381510b8d00460118017000a152c16780550a8e018c301858f008a0044173870503ae01dc0a44011808a01dc1e4400b8daa01e2002c0050a9600142a382c3001601dc1618045000e018c27585eb002a002c02883ad094213d4161848900160054192874b01de011401c805f02cd00160088545085a000c0088615003e122408280ff045e041c5818127001606cc16180df028e001400884db045d0046161800b002a01640318011008a01c403bc02705ca00e2038c603000e17ac00680711c22132c01b40118586007c07784890016000c2168011068a20bc04d805b0c82008c2f7807700f20664390811109f603d418e40798506097c01040778586002c00a80590da9007e24487430c6a0b0c216874b068e) (q (ReplayFast.packedGroup 3 0xc0038001000a0e6c392800b007e0034596803c801717bc0228001000a3adc2c580571c21001e2a3800700ce164c003806700020054031804d001a180c033804b0012008c020800a800f001c2a5804d0b26018c0048001002a0164301805b001a002e0008005008e136401d807a800f002c00480630046001c0a18061008a02ea005c067001e002402d87eb0016005a007c06700a9002e0318001000a10e40328029006e163c2df400982ca000600180210022002415c800100a623f4005800702f61e3c012400b80ea00442c68603001223f40008019004e007401082dd0bda0f92004c01d005e000400587e10052) (ReplayFast.packedGroup 0 0x330002005400180090082008a001c01b002e002401185ef008a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32462 : (runProg 6 (evenMask 217) (s32462,get4 s32462 0) p32462).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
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
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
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
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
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
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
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
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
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
  intro h20 h28 h63 h64 h76 h80 h84 h94 h96 h100 h109 h116 h117 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u79 := (R u96 (R u80 (R u76 Z790 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z796 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z801 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z803 76) 80) 96)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s32462 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4256,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1087,(R Z5228 u112 112),Z1087,Z1087⟩,⟨(R u71 Z2022 71),Z6014,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3022 57),Z7277,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z4724,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u28 Z1302 28),Z5421,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2243,Z6252,Z2243,Z2243⟩,Z3380⟩,⟨⟨Z476,(R (R Z5017 u78 78) u117 117),Z476,Z476⟩,⟨(R u96 (R u80 Z1642 80) 96),Z5578,(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨Z2560,Z6500,Z2560,Z2560⟩,Z3649⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5111 u20 20) u84 84) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1855 100),Z5814,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u126 Z2815 126),Z6882,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4380,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1135 7),(R Z5278 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2068 100),Z6060,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u116 Z3105 116),Z7394,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z292,(R Z4922 u78 78),Z292,Z292⟩,⟨Z1384,(R Z5466 u112 112),Z1384,Z1384⟩,⟨Z2306,Z6358,Z2306,Z2306⟩,Z3446⟩,⟨⟨Z535,(R (R Z5039 u78 78) u112 112),Z535,Z535⟩,⟨(R u65 Z1701 65),(R Z5736 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2635 u52 52),Z6576,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3716⟩,⟨⟨(R Z887 u20 20),(R (R Z5154 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1895,(R (R Z5848 u112 112) u117 117),Z1895,Z1895⟩,⟨Z2881,Z6909,Z2881,Z2881⟩,(R Z4088 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4568,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1172 71),Z5324,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2161,Z6128,Z2161,Z2161⟩,⟨(R u126 Z3207 126),Z7709,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4945 u78 78) u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1458,(R Z5489 u112 112),Z1458,Z1458⟩,⟨(R u62 Z2368 62),Z6406,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3521⟩,⟨⟨Z609,(R (R Z5068 u20 20) u84 84),Z609,Z609⟩,⟨(R u100 Z1750 100),(R Z5766 u109 109),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2665,Z6630,Z2665,Z2665⟩,Z3778⟩,⟨⟨(R Z940 u20 20),(R (R (R Z5173 u20 20) u84 84) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1950,Z5918,Z1950,Z1950⟩,⟨(R u57 Z2945 57),Z7127,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4146 u20 20) u84 84)⟩⟩,⟨⟨⟨Z87,(R Z4632 u109 109),Z87,Z87⟩,⟨(R u57 Z1242 57),Z5384,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,Z6198,Z2207,Z2207⟩,⟨Z3321,Z7823,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z418 65),(R Z4969 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 Z1518 62),Z5542,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2459,Z6446,Z2459,Z2459⟩,Z3591⟩,⟨⟨(R Z675 u16 16),(R (R Z5091 u20 20) u84 84),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R u100 Z1792 100),(R Z5791 u109 109),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R Z2740 u61 61),Z6680,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3830⟩,⟨⟨Z1046,Z5198,Z1046,Z1046⟩,⟨(R u7 Z1986 7),Z5978,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),Z7239,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4170 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4288 u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1105,Z5233,Z1105,Z1105⟩,⟨Z2033,Z6028,Z2033,Z2033⟩,⟨(R u57 Z3032 57),Z7286,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4907 u20 20) u78 78) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5426,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u100 Z2270 100),Z6266,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3386⟩,⟨⟨Z486,(R Z5024 u78 78),Z486,Z486⟩,⟨(R u1 Z1663 1),(R Z5710 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2585,Z6508,Z2585,Z2585⟩,Z3668⟩,⟨⟨(R u65 Z845 65),(R (R Z5139 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R (R Z5821 u109 109) u112 112),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨Z2826,Z6888,Z2826,Z2826⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4408 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1143 7),(R Z5290 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),Z6076,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z3191 62),Z7601,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z4929 u78 78) u109 109),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R Z1390 u92 92),Z5471,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2316 u61 61),Z6374,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3456⟩,⟨⟨(R u76 Z576 76),(R Z5048 u78 78),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1729,(R Z5743 u117 117),Z1729,Z1729⟩,⟨(R u116 Z2645 116),Z6588,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3737⟩,⟨⟨Z907,(R (R Z5159 u20 20) u84 84),Z907,Z907⟩,⟨(R Z1920 u117 117),(R Z5858 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2899 u52 52) u64 64),Z6920,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,(R Z4116 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4592 u109 109),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5333 u112 112),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2185,Z6152,Z2185,Z2185⟩,⟨(R u63 Z3230 63),Z7727,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4949 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1469 u61 61),(R Z5495 u117 117),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2402,Z6418,Z2402,Z2402⟩,Z3545⟩,⟨⟨Z620,(R (R Z5073 u20 20) u84 84),Z620,Z620⟩,⟨(R u100 Z1754 100),(R Z5772 u112 112),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6638,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,Z3786⟩,⟨⟨Z958,(R (R Z5178 u20 20) u84 84),Z958,Z958⟩,⟨Z1963,Z5942,Z1963,Z1963⟩,⟨(R u121 Z2949 121),Z7166,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4153 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4656 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1270 121),(R (R Z5390 u109 109) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2223,Z6208,Z2223,Z2223⟩,⟨Z3328,Z7829,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4975 u78 78) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1564,(R Z5551 u109 109),Z1564,Z1564⟩,⟨(R (R Z2480 u16 16) u64 64),Z6460,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3608⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5095 u20 20) u84 84) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1797 100),(R Z5796 u112 112),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u62 Z2777 62),Z6692,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3840⟩,⟨⟨Z1054,Z5202,Z1054,Z1054⟩,⟨(R u7 Z1993 7),Z5986,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7244,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R (R Z4176 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4328,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1115,Z5265,Z1115,Z1115⟩,⟨Z2050,Z6036,Z2050,Z2050⟩,⟨(R u121 Z3047 121),Z7328,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R (R Z4913 u20 20) u78 78) u84 84) u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z1346 28),(R Z5457 u112 112),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6276,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,Z3413⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5029 u78 78) u109 109) u112 112),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u1 Z1674 1),Z5719,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2602 116),Z6518,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3690⟩,⟨⟨(R u65 Z853 65),(R (R Z5145 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1866 100),(R (R Z5832 u109 109) u117 117),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u63 Z2839 63),Z6893,(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4536,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1149 7),Z5301,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),Z6092,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3195 126),Z7629,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4933 u78 78) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 Z1398 28),(R Z5477 u117 117),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u62 Z2354 62),Z6382,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3498⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R (R Z5058 u20 20) u84 84),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R Z1736 u36 36),Z5750,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u116 Z2649 116),Z6604,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3756⟩,⟨⟨(R Z911 u84 84),(R (R Z5163 u20 20) u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1924,Z5866,Z1924,Z1924⟩,⟨(R u116 Z2911 116),Z7031,(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R (R Z4127 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4601,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1208 u20 20) u32 32),Z5338,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2189,Z6168,Z2189,Z2189⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7777,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4957 u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1487,Z5500,Z1487,Z1487⟩,⟨(R u63 Z2413 63),Z6426,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3551⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z5079 u20 20) u84 84),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1758,Z5777,Z1758,Z1758⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6652,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3803⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5183 u20 20) u84 84) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1972,Z5958,Z1972,Z1972⟩,⟨(R u121 Z2953 121),Z7184,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R (R Z4159 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4680 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1277 121),(R Z5395 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2233,Z6218,Z2233,Z2233⟩,⟨Z3352,Z7845,Z3352,Z3352⟩⟩,⟨⟨Z447,(R (R Z5004 u78 78) u109 109),Z447,Z447⟩,⟨(R u63 Z1569 63),(R Z5561 u109 109),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u57 Z2518 57),Z6468,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3620⟩,⟨⟨(R u7 Z723 7),(R (R Z5099 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1845 100),(R Z5800 u112 112),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u62 Z2786 62),Z6708,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3860⟩,⟨⟨(R Z1075 u117 117),Z5212,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2007 71),Z5998,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7261,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4182 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4336,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1127 u94 94),Z5271,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2054,Z6052,Z2054,Z2054⟩,⟨(R u121 Z3060 121),Z7367,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z267,(R (R (R (R Z4917 u20 20) u78 78) u84 84) u117 117),Z267,Z267⟩,⟨Z1352,Z5461,Z1352,Z1352⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6350,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3427⟩,⟨⟨Z519,(R (R Z5034 u78 78) u109 109),Z519,Z519⟩,⟨(R u65 Z1689 65),(R Z5730 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2630,Z6530,Z2630,Z2630⟩,Z3707⟩,⟨⟨Z864,(R (R (R Z5150 u20 20) u84 84) u112 112),Z864,Z864⟩,⟨Z1885,(R Z5841 u112 112),Z1885,Z1885⟩,⟨(R (R Z2875 u117 117) u127 127),Z6897,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R (R Z3903 u20 20) u84 84)⟩⟩,⟨⟨⟨Z35,Z4554,Z35,Z35⟩,⟨(R u71 Z1165 71),Z5313,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,Z6108,Z2136,Z2136⟩,⟨(R u126 Z3201 126),Z7684,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4941 u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1447,(R Z5483 u109 109),Z1447,Z1447⟩,⟨(R u62 Z2362 62),Z6398,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3505⟩,⟨⟨Z599,(R (R Z5064 u20 20) u84 84),Z599,Z599⟩,⟨Z1743,(R Z5757 u117 117),Z1743,Z1743⟩,⟨Z2656,Z6614,Z2656,Z2656⟩,Z3762⟩,⟨⟨(R Z916 u84 84),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1928,Z5890,Z1928,Z1928⟩,⟨(R u116 Z2923 116),Z7048,(R u116 Z2923 116),(R u116 Z2923 116)⟩,(R (R Z4131 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4616,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1223 96),Z5379,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2198,Z6184,Z2198,Z2198⟩,⟨Z3317,Z7795,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z392 1),(R Z4961 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1498 u94 94),(R Z5534 u109 109),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R (R (R Z2450 u79 79) u109 109) u112 112) u127 127),Z6434,(R (R (R (R Z2450 u79 79) u109 109) u112 112) u127 127),(R (R (R (R Z2450 u79 79) u109 109) u112 112) u127 127)⟩,Z3581⟩,⟨⟨Z657,(R (R Z5083 u20 20) u84 84),Z657,Z657⟩,⟨(R Z1788 u36 36),(R Z5783 u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2731,Z6670,Z2731,Z2731⟩,Z3826⟩,⟨⟨Z1032,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1032,Z1032⟩,⟨Z1976,Z5966,Z1976,Z1976⟩,⟨(R u121 Z2957 121),Z7224,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4163 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4700,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1288,Z5409,Z1288,Z1288⟩,⟨Z2239,Z6240,Z2239,Z2239⟩,Z3359⟩,⟨⟨Z460,(R Z5010 u78 78),Z460,Z460⟩,⟨(R u96 Z1580 96),(R Z5570 u112 112),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u121 Z2541 121),Z6482,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3642⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5107 u20 20) u84 84) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5808,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u62 Z2792 62),Z6775,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3866⟩,⟨⟨Z1079,(R Z5218 u117 117),Z1079,Z1079⟩,⟨(R u71 Z2016 71),Z6006,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3018,Z7267,Z3018,Z3018⟩,Z4200⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4260,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1088,Z5230,Z1088,Z1088⟩,⟨(R u71 Z2023 71),Z6018,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7278,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z194,(R (R (R Z4904 u20 20) u78 78) u84 84),Z194,Z194⟩,⟨Z1313,Z5422,Z1313,Z1313⟩,⟨Z2245,Z6260,Z2245,Z2245⟩,Z3382⟩,⟨⟨(R u76 Z480 76),(R Z5019 u78 78),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u96 (R u80 Z1652 80) 96),(R Z5581 u117 117),(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,⟨Z2566,Z6502,Z2566,Z2566⟩,Z3651⟩,⟨⟨(R u1 Z830 1),(R (R Z5112 u20 20) u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R (R Z5817 u109 109) u112 112),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u126 Z2816 126),Z6884,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4386,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z1137 7),(R Z5287 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2080 u72 72) u112 112),Z6068,(R (R Z2080 u72 72) u112 112),(R (R Z2080 u72 72) u112 112)⟩,⟨(R Z3120 u92 92),Z7396,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4926 u78 78),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1387,Z5467,Z1387,Z1387⟩,⟨Z2308,Z6360,Z2308,Z2308⟩,Z3447⟩,⟨⟨(R Z545 u79 79),(R (R Z5040 u78 78) u112 112),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1706,(R Z5739 u117 117),Z1706,Z1706⟩,⟨(R Z2637 u52 52),Z6578,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3722⟩,⟨⟨Z895,(R (R Z5155 u20 20) u84 84),Z895,Z895⟩,⟨Z1897,(R Z5850 u112 112),Z1897,Z1897⟩,⟨Z2882,Z6911,Z2882,Z2882⟩,(R (R Z4096 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4582,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1174 71),Z5329,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2162,Z6136,Z2162,Z2162⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7714,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4946 u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1459,(R (R Z5490 u112 112) u117 117),Z1459,Z1459⟩,⟨(R u126 Z2391 126),Z6408,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3522⟩,⟨⟨Z612,(R (R (R Z5069 u20 20) u84 84) u117 117),Z612,Z612⟩,⟨(R u100 Z1751 100),(R Z5768 u112 112),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u116 Z2693 116),Z6632,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3780⟩,⟨⟨(R Z941 u20 20),(R (R (R (R Z5174 u20 20) u84 84) u112 112) u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1951,Z5926,Z1951,Z1951⟩,⟨(R u57 Z2946 57),Z7140,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4150 u20 20) u84 84)⟩⟩,⟨⟨⟨Z88,(R (R Z4636 u109 109) u117 117),Z88,Z88⟩,⟨(R u57 Z1248 57),Z5385,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2212,Z6200,Z2212,Z2212⟩,⟨Z3322,Z7824,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4971 u78 78) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 Z1519 62),(R Z5544 u112 112),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2475 u64 64),Z6448,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3593⟩,⟨⟨(R Z676 u16 16),(R (R Z5092 u20 20) u84 84),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R u100 Z1793 100),(R (R Z5792 u109 109) u117 117),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2741 u61 61),Z6686,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3833⟩,⟨⟨Z1047,Z5199,Z1047,Z1047⟩,⟨(R u7 Z1987 7),Z5980,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),Z7240,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4171 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4308,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1106,Z5258,Z1106,Z1106⟩,⟨Z2038,Z6029,Z2038,Z2038⟩,⟨(R u57 Z3033 57),Z7287,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4910 u20 20) u78 78) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1339 u94 94),(R Z5427 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2271,Z6268,Z2271,Z2271⟩,Z3388⟩,⟨⟨(R Z491 u78 78),(R (R Z5025 u78 78) u117 117),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u1 Z1666 1),Z5711,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2586 u52 52),Z6512,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3670⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5141 u20 20) u84 84) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z5826 u109 109),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u63 Z2827 63),Z6889,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4416,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1145 7),(R Z5296 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2095 57),Z6080,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z3192 62),Z7602,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4930 u78 78) u112 112),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1391 u92 92),(R Z5473 u109 109),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2318 u61 61),Z6376,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3458⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R (R Z5052 u78 78) u117 117),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1732,Z5744,Z1732,Z1732⟩,⟨(R u116 Z2646 116),Z6592,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3738⟩,⟨⟨Z908,(R (R Z5160 u20 20) u84 84),Z908,Z908⟩,⟨(R (R Z1921 u109 109) u117 117),Z5860,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R Z2900 u52 52) u64 64),Z6928,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,(R (R Z4121 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4594 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1205 u20 20),Z5334,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2186,Z6154,Z2186,Z2186⟩,⟨(R u63 Z3231 63),Z7729,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4950 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1470 u61 61),Z5496,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u63 Z2404 63),Z6420,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3546⟩,⟨⟨Z621,(R (R Z5074 u20 20) u84 84),Z621,Z621⟩,⟨Z1755,Z5774,Z1755,Z1755⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6642,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,Z3787⟩,⟨⟨Z961,(R (R (R Z5179 u20 20) u84 84) u117 117),Z961,Z961⟩,⟨Z1965,Z5950,Z1965,Z1965⟩,⟨(R u121 Z2950 121),Z7169,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4154 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4660 u112 112) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1271 121),(R Z5391 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2224,Z6212,Z2224,Z2224⟩,⟨Z3335,Z7831,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z431 65),(R Z4976 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1565,(R Z5552 u112 112),Z1565,Z1565⟩,⟨(R u57 Z2509 57),Z6462,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3610⟩,⟨⟨(R u7 Z719 7),(R (R Z5096 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1799 100),(R Z5797 u112 112),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u62 Z2780 62),Z6698,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3854⟩,⟨⟨(R Z1072 u117 117),Z5205,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1995 7),Z5988,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7245,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4178 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4330,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1123 u94 94),Z5266,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2051 u36 36),Z6040,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u121 Z3048 121),Z7329,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R (R Z4914 u20 20) u78 78) u84 84) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z1347 28),Z5458,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u100 Z2282 100),Z6280,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3422⟩,⟨⟨(R Z515 u12 12),(R (R Z5030 u78 78) u109 109),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u1 Z1675 1),Z5720,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2611,Z6520,Z2611,Z2611⟩,Z3691⟩,⟨⟨(R u65 Z854 65),(R (R Z5146 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,(R (R Z5833 u109 109) u117 117),Z1871,Z1871⟩,⟨(R (R Z2872 u117 117) u127 127),Z6894,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4540 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1158 71),(R Z5307 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2123 121),Z6098,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3197 126),Z7631,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4934 u78 78),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32),Z5478,(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32),(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32)⟩,⟨(R u62 Z2356 62),Z6386,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3500⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R (R Z5059 u20 20) u84 84),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u100 Z1739 100),(R Z5754 u112 112),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2651,Z6606,Z2651,Z2651⟩,Z3758⟩,⟨⟨(R Z912 u84 84),(R (R (R (R Z5165 u20 20) u84 84) u109 109) u112 112),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1925,(R Z5869 u117 117),Z1925,Z1925⟩,⟨Z2914,Z7035,Z2914,Z2914⟩,(R (R Z4128 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4604,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z1210 96),Z5363,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2191,Z6172,Z2191,Z2191⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7787,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4958 u78 78) u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1495 u94 94),Z5501,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u63 Z2415 63),Z6428,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3563⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z5080 u20 20) u84 84) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1763,(R Z5779 u117 117),Z1763,Z1763⟩,⟨Z2722,Z6654,Z2722,Z2722⟩,Z3805⟩,⟨⟨(R Z968 u84 84),(R (R Z5184 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1973,Z5960,Z1973,Z1973⟩,⟨(R u121 Z2954 121),Z7185,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R Z4160 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4684,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1279 121),(R Z5398 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2236,Z6222,Z2236,Z2236⟩,⟨Z3353,Z7847,Z3353,Z3353⟩⟩,⟨⟨Z450,(R Z5007 u78 78),Z450,Z450⟩,⟨(R u63 Z1571 63),(R (R Z5562 u109 109) u117 117),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u57 Z2521 57),Z6472,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3632⟩,⟨⟨(R u7 Z725 7),(R (R Z5100 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5802,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u62 Z2787 62),Z6713,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3861⟩,⟨⟨Z1076,(R Z5214 u109 109),Z1076,Z1076⟩,⟨(R u71 Z2010 71),Z6000,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7262,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4183 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4340 u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1128 u94 94),(R Z5273 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2055 u36 36),Z6054,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3071,Z7379,Z3071,Z3071⟩⟩,⟨⟨Z268,(R (R (R Z4918 u20 20) u78 78) u84 84),Z268,Z268⟩,⟨Z1358,Z5462,Z1358,Z1358⟩,⟨Z2297,Z6352,Z2297,Z2297⟩,Z3428⟩,⟨⟨(R u76 Z522 76),(R (R Z5036 u78 78) u112 112),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u65 Z1692 65),(R Z5733 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,Z6532,Z2632,Z2632⟩,Z3708⟩,⟨⟨Z873,(R (R Z5151 u20 20) u84 84),Z873,Z873⟩,⟨Z1888,(R (R Z5843 u112 112) u117 117),Z1888,Z1888⟩,⟨(R Z2876 u127 127),Z6898,(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R (R (R Z4050 u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4556,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1167 71),Z5318,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2151,Z6120,Z2151,Z2151⟩,⟨(R u126 Z3202 126),Z7686,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4942 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1449,(R (R Z5484 u109 109) u117 117),Z1449,Z1449⟩,⟨(R u62 Z2364 62),Z6400,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3506⟩,⟨⟨Z602,(R (R (R Z5065 u20 20) u84 84) u109 109),Z602,Z602⟩,⟨Z1744,Z5758,Z1744,Z1744⟩,⟨Z2657,Z6620,Z2657,Z2657⟩,Z3763⟩,⟨⟨Z917,(R (R (R Z5169 u20 20) u84 84) u109 109),Z917,Z917⟩,⟨Z1931,Z5898,Z1931,Z1931⟩,⟨Z2928,Z7052,Z2928,Z2928⟩,(R (R Z4132 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4624 u109 109) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1231 u72 72) u84 84),Z5380,(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨Z2200,Z6188,Z2200,Z2200⟩,⟨Z3318,Z7809,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4962 u78 78) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 Z1507 62),Z5537,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R (R (R Z2451 u79 79) u109 109) u112 112) u127 127),Z6436,(R (R (R (R Z2451 u79 79) u109 109) u112 112) u127 127),(R (R (R (R Z2451 u79 79) u109 109) u112 112) u127 127)⟩,Z3582⟩,⟨⟨Z658,(R (R (R Z5084 u20 20) u84 84) u117 117),Z658,Z658⟩,⟨(R Z1789 u36 36),(R Z5784 u117 117),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2732,Z6672,Z2732,Z2732⟩,Z3827⟩,⟨⟨Z1034,(R (R Z5190 u20 20) u84 84),Z1034,Z1034⟩,⟨Z1977,Z5968,Z1977,Z1977⟩,⟨(R u121 Z2958 121),Z7233,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R (R Z4164 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4704,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u28 Z1290 28),Z5410,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2240,Z6244,Z2240,Z2240⟩,Z3372⟩,⟨⟨(R Z461 u12 12),(R Z5012 u78 78),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u96 Z1584 96),(R Z5573 u117 117),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u121 Z2542 121),Z6484,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3644⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5108 u20 20) u84 84) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1851 100),Z5809,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u126 Z2809 126),Z6866,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3868⟩,⟨⟨Z1080,Z5224,Z1080,Z1080⟩,⟨(R u71 Z2018 71),Z6008,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7271,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4240 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4276,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1101,(R Z5231 u117 117),Z1101,Z1101⟩,⟨Z2024,Z6020,Z2024,Z2024⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7283,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4905 u20 20) u78 78) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1322,(R Z5423 u109 109),Z1322,Z1322⟩,⟨Z2248,Z6262,Z2248,Z2248⟩,Z3384⟩,⟨⟨(R u76 Z481 76),(R (R Z5021 u78 78) u109 109),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),(R Z5582 u117 117),(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R Z2581 u52 52),Z6504,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3661⟩,⟨⟨(R u65 Z840 65),(R (R Z5113 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R (R Z5818 u109 109) u112 112),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u126 Z2818 126),Z6885,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4392 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1139 7),(R (R Z5288 u109 109) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,Z6070,Z2083,Z2083⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7584,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4927 u78 78),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R Z1388 u92 92),Z5468,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2310,Z6368,Z2310,Z2310⟩,Z3449⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z5045 u78 78),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1712,Z5740,Z1712,Z1712⟩,⟨(R u116 Z2642 116),Z6580,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3733⟩,⟨⟨Z897,(R (R (R Z5157 u20 20) u84 84) u109 109),Z897,Z897⟩,⟨Z1898,Z5855,Z1898,Z1898⟩,⟨Z2888,Z6912,Z2888,Z2888⟩,(R Z4099 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4584,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1175 71),Z5330,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2180,Z6144,Z2180,Z2180⟩,⟨(R u63 Z3228 63),Z7715,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4947 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1461,(R Z5491 u112 112),Z1461,Z1461⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),Z6414,(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,Z3524⟩,⟨⟨Z615,(R (R Z5070 u20 20) u84 84),Z615,Z615⟩,⟨(R u100 Z1752 100),(R (R Z5770 u112 112) u117 117),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6634,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,Z3782⟩,⟨⟨(R Z942 u20 20),(R (R (R Z5175 u20 20) u84 84) u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1954,Z5930,Z1954,Z1954⟩,⟨(R u57 Z2947 57),Z7158,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4151 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4640 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1265 121),Z5387,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2217,Z6202,Z2217,Z2217⟩,⟨Z3323,Z7826,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4972 u78 78) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 Z1520 62),(R Z5547 u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6450,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3594⟩,⟨⟨Z677,(R (R Z5093 u20 20) u84 84),Z677,Z677⟩,⟨(R u100 Z1794 100),(R Z5793 u109 109),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2772,Z6688,Z2772,Z2772⟩,Z3835⟩,⟨⟨Z1049,(R Z5200 u109 109),Z1049,Z1049⟩,⟨(R u7 Z1990 7),Z5982,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),Z7241,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4172 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4313,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1108,Z5262,Z1108,Z1108⟩,⟨Z2044,Z6030,Z2044,Z2044⟩,⟨(R u57 Z3034 57),Z7289,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4911 u20 20) u78 78) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5455,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u76 Z2272 76),Z6270,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3390⟩,⟨⟨Z493,(R Z5026 u78 78),Z493,Z493⟩,⟨(R u1 Z1669 1),Z5715,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u116 Z2589 116),Z6514,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3677⟩,⟨⟨(R u65 Z849 65),(R (R Z5142 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R (R Z5828 u109 109) u117 117),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u63 Z2830 63),Z6890,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4524 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1146 7),(R Z5299 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2112 121),Z6082,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 Z3193 62),Z7604,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4931 u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1392 u92 92),(R Z5474 u112 112),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2348,Z6378,Z2348,Z2348⟩,Z3489⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z5054 u78 78),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R Z1734 u36 36),(R Z5747 u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u116 Z2647 116),Z6600,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3739⟩,⟨⟨Z909,(R (R (R Z5161 u20 20) u84 84) u117 117),Z909,Z909⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5863 u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R (R Z2904 u52 52) u64 64),Z6976,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,(R (R Z4124 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4596 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1206 u32 32),(R Z5336 u117 117),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2187,Z6158,Z2187,Z2187⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7731,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4952 u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1472 u61 61),Z5497,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u63 Z2407 63),Z6422,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3547⟩,⟨⟨Z623,(R (R Z5077 u20 20) u84 84),Z623,Z623⟩,⟨Z1756,(R Z5775 u117 117),Z1756,Z1756⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6644,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,Z3789⟩,⟨⟨(R Z964 u84 84),(R (R Z5180 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1968,Z5954,Z1968,Z1968⟩,⟨(R u121 Z2951 121),Z7171,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4155 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4666 u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1274 121),(R Z5392 u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2226,Z6214,Z2226,Z2226⟩,⟨Z3337,Z7837,Z3337,Z3337⟩⟩,⟨⟨Z436,(R Z4977 u78 78),Z436,Z436⟩,⟨(R u63 Z1566 63),Z5557,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u57 Z2512 57),Z6464,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3611⟩,⟨⟨(R u7 Z720 7),(R (R Z5097 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1805,(R (R Z5798 u112 112) u117 117),Z1805,Z1805⟩,⟨(R u62 Z2781 62),Z6700,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3858⟩,⟨⟨(R Z1073 u117 117),Z5206,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1996 7),Z5994,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7247,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4180 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4332,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1124 u94 94),Z5268,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2052 u36 36),Z6046,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z3058 121),Z7342,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z247,(R (R (R Z4915 u20 20) u78 78) u84 84),Z247,Z247⟩,⟨(R u28 Z1349 28),Z5459,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6284,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3424⟩,⟨⟨(R Z517 u12 12),(R (R Z5031 u78 78) u109 109),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u1 Z1677 1),Z5723,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2613,Z6522,Z2613,Z2613⟩,Z3694⟩,⟨⟨(R u65 Z856 65),(R (R Z5148 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1876,(R Z5835 u109 109),Z1876,Z1876⟩,⟨(R (R Z2873 u117 117) u127 127),Z6895,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4544,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1161 71),(R Z5308 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2125 121),Z6100,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3198 126),Z7639,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4935 u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R u28 (R Z1417 u12 12) 28) u32 32),Z5479,(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R u28 (R Z1417 u12 12) 28) u32 32)⟩,⟨(R u62 Z2358 62),Z6390,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3501⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R Z5062 u20 20) u84 84),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u100 Z1740 100),Z5755,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2652,Z6610,Z2652,Z2652⟩,Z3759⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5166 u20 20) u84 84) u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1926,Z5874,Z1926,Z1926⟩,⟨(R u116 Z2917 116),Z7041,(R u116 Z2917 116),(R u116 Z2917 116)⟩,(R (R Z4129 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4608 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1212,Z5368,Z1212,Z1212⟩,⟨Z2194,Z6180,Z2194,Z2194⟩,⟨(R u126 (R u96 Z3303 96) 126),Z7788,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨Z387,(R (R Z4959 u78 78) u112 112),Z387,Z387⟩,⟨(R Z1496 u94 94),(R Z5503 u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u63 Z2417 63),Z6430,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3566⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z5081 u20 20) u84 84) u112 112),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1765,Z5780,Z1765,Z1765⟩,⟨Z2723,Z6656,Z2723,Z2723⟩,Z3806⟩,⟨⟨Z969,(R (R Z5185 u20 20) u84 84),Z969,Z969⟩,⟨Z1974,Z5962,Z1974,Z1974⟩,⟨(R u121 Z2955 121),Z7187,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4161 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨Z141,Z4688,Z141,Z141⟩,⟨(R u121 Z1280 121),(R Z5400 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2237,Z6224,Z2237,Z2237⟩,⟨Z3355,Z7850,Z3355,Z3355⟩⟩,⟨⟨Z458,(R (R Z5008 u78 78) u117 117),Z458,Z458⟩,⟨(R u63 Z1572 63),(R Z5563 u109 109),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u57 Z2522 57),Z6476,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3633⟩,⟨⟨Z811,(R (R Z5104 u20 20) u84 84),Z811,Z811⟩,⟨(R u100 Z1848 100),Z5805,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u62 Z2789 62),Z6726,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3862⟩,⟨⟨Z1077,(R Z5215 u112 112),Z1077,Z1077⟩,⟨(R u71 Z2012 71),Z6002,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7264,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4184 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4344 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1129,Z5274,Z1129,Z1129⟩,⟨(R u100 Z2057 100),Z6056,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u28 Z3081 28),Z7384,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z269,(R (R (R Z4919 u20 20) u78 78) u84 84),Z269,Z269⟩,⟨Z1359,Z5464,Z1359,Z1359⟩,⟨Z2299,Z6354,Z2299,Z2299⟩,Z3430⟩,⟨⟨(R u76 Z523 76),(R (R Z5037 u78 78) u112 112),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u65 Z1698 65),(R (R Z5734 u112 112) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2633,Z6572,Z2633,Z2633⟩,Z3710⟩,⟨⟨Z882,(R (R Z5152 u20 20) u84 84),Z882,Z882⟩,⟨Z1893,(R Z5844 u112 112),Z1893,Z1893⟩,⟨(R (R Z2877 u117 117) u127 127),Z6900,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R (R Z4052 u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4562 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1169 71),(R Z5319 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2157,Z6124,Z2157,Z2157⟩,⟨(R u126 Z3204 126),Z7701,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4943 u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1450,(R Z5485 u109 109),Z1450,Z1450⟩,⟨(R u62 Z2365 62),Z6402,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3517⟩,⟨⟨Z605,(R (R (R Z5066 u20 20) u84 84) u112 112),Z605,Z605⟩,⟨Z1746,Z5759,Z1746,Z1746⟩,⟨Z2658,Z6626,Z2658,Z2658⟩,Z3775⟩,⟨⟨Z935,(R (R (R Z5170 u20 20) u84 84) u109 109),Z935,Z935⟩,⟨Z1936,Z5906,Z1936,Z1936⟩,⟨(R u57 Z2939 57),Z7064,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4134 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4628 u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1235,(R Z5382 u109 109),Z1235,Z1235⟩,⟨Z2204,Z6190,Z2204,Z2204⟩,⟨Z3319,Z7811,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z404 1),(R Z4963 u78 78),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u62 Z1509 62),(R Z5538 u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R (R Z2452 u79 79) u112 112) u127 127),Z6438,(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R (R Z2452 u79 79) u112 112) u127 127)⟩,Z3586⟩,⟨⟨Z661,(R (R Z5085 u20 20) u84 84),Z661,Z661⟩,⟨(R Z1790 u36 36),Z5786,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2735,Z6674,Z2735,Z2735⟩,Z3828⟩,⟨⟨Z1038,Z5194,Z1038,Z1038⟩,⟨(R u7 Z1981 7),Z5974,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2959 121),Z7234,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4166 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R Z4712 u117 117),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u28 Z1299 28),Z5415,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2241,Z6245,Z2241,Z2241⟩,Z3373⟩,⟨⟨(R u76 Z469 76),(R (R Z5013 u78 78) u109 109),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R Z1605 u79 79) u127 127),Z5575,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u121 Z2547 121),Z6490,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3645⟩,⟨⟨(R u1 Z825 1),(R (R Z5109 u20 20) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5811 u117 117),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u126 Z2812 126),Z6877,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3873⟩,⟨⟨Z1081,Z5225,Z1081,Z1081⟩,⟨(R u71 Z2019 71),Z6010,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),Z7273,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4244⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4278,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1103,Z5232,Z1103,Z1103⟩,⟨Z2030,Z6026,Z2030,Z2030⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7284,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4906 u20 20) u78 78) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5424 u112 112),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2254,Z6264,Z2254,Z2254⟩,Z3385⟩,⟨⟨(R u76 Z482 76),(R (R Z5022 u78 78) u112 112),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1659,Z5584,Z1659,Z1659⟩,⟨(R Z2582 u52 52),Z6506,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3663⟩,⟨⟨(R u65 Z843 65),(R (R Z5138 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1859 100),(R (R Z5820 u109 109) u112 112),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2825,Z6887,Z2825,Z2825⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4396 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1141 7),(R Z5289 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),Z6074,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 Z3190 62),Z7598,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4928 u78 78),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1389 u92 92),(R Z5469 u117 117),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2313,Z6370,Z2313,Z2313⟩,Z3452⟩,⟨⟨(R u76 Z574 76),(R (R Z5047 u78 78) u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1720,Z5741,Z1720,Z1720⟩,⟨(R u116 Z2643 116),Z6584,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3735⟩,⟨⟨Z899,(R (R (R Z5158 u20 20) u84 84) u112 112),Z899,Z899⟩,⟨(R Z1919 u109 109),(R Z5857 u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2894,Z6916,Z2894,Z2894⟩,(R Z4100 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4590 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1182,Z5331,Z1182,Z1182⟩,⟨Z2183,Z6150,Z2183,Z2183⟩,⟨(R u63 Z3229 63),Z7717,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),(R (R Z4948 u78 78) u117 117),(R (R (R u71 Z333 71) u72 72) u79 79),(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨Z1464,(R Z5492 u112 112),Z1464,Z1464⟩,⟨Z2401,Z6416,Z2401,Z2401⟩,Z3531⟩,⟨⟨Z618,(R (R Z5071 u20 20) u84 84),Z618,Z618⟩,⟨(R u100 Z1753 100),(R Z5771 u112 112),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6636,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,Z3784⟩,⟨⟨Z943,(R (R (R Z5176 u20 20) u84 84) u112 112),Z943,Z943⟩,⟨Z1957,Z5934,Z1957,Z1957⟩,⟨(R (R u57 Z2948 57) u61 61),Z7164,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R (R Z4152 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4644 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1268 121),Z5388,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2220,Z6206,Z2220,Z2220⟩,⟨Z3326,Z7827,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z428 65),(R Z4974 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1553,Z5549,Z1553,Z1553⟩,⟨(R (R Z2478 u16 16) u64 64),Z6452,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3596⟩,⟨⟨(R Z678 u16 16),(R (R (R Z5094 u20 20) u84 84) u109 109),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨(R u100 Z1796 100),(R Z5794 u109 109),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u62 Z2774 62),Z6690,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3839⟩,⟨⟨Z1050,(R Z5201 u112 112),Z1050,Z1050⟩,⟨(R u7 Z1992 7),Z5984,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2964 121),Z7243,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R (R Z4174 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4316,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1114,(R Z5264 u117 117),Z1114,Z1114⟩,⟨Z2046,Z6032,Z2046,Z2046⟩,⟨(R u121 Z3046 121),Z7291,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4912 u20 20) u78 78) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1341,(R Z5456 u109 109),Z1341,Z1341⟩,⟨(R u100 Z2276 100),Z6272,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3412⟩,⟨⟨Z512,(R Z5027 u78 78),Z512,Z512⟩,⟨(R u1 Z1672 1),(R Z5717 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2590 116),Z6516,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3689⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5829 u109 109),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u63 Z2836 63),Z6892,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4528 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1148 7),Z5300,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),Z6084,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7627,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4932 u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1393,Z5476,Z1393,Z1393⟩,⟨(R u62 Z2351 62),Z6380,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3495⟩,⟨⟨(R u76 Z581 76),(R (R Z5057 u20 20) u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1735 u36 36),(R Z5748 u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u116 Z2648 116),Z6602,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3741⟩,⟨⟨Z910,(R (R Z5162 u20 20) u84 84),Z910,Z910⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5864 u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u116 Z2910 116),Z6987,(R u116 Z2910 116),(R u116 Z2910 116)⟩,(R (R Z4126 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4600,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5337,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2188,Z6166,Z2188,Z2188⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7771,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4956 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1484,(R Z5499 u117 117),Z1484,Z1484⟩,⟨Z2408,Z6424,Z2408,Z2408⟩,Z3550⟩,⟨⟨Z625,(R (R Z5078 u20 20) u84 84),Z625,Z625⟩,⟨Z1757,Z5776,Z1757,Z1757⟩,⟨(R u116 (R u100 Z2709 100) 116),Z6650,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩,Z3801⟩,⟨⟨(R Z966 u84 84),(R (R Z5181 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1971,Z5956,Z1971,Z1971⟩,⟨(R u121 Z2952 121),Z7179,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4156 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4668 u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1276 121),(R Z5394 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2232,Z6216,Z2232,Z2232⟩,⟨Z3351,Z7843,Z3351,Z3351⟩⟩,⟨⟨Z440,(R Z5002 u78 78),Z440,Z440⟩,⟨(R u63 Z1568 63),(R (R Z5559 u109 109) u112 112),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u57 Z2516 57),Z6466,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3613⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1817,(R Z5799 u112 112),Z1817,Z1817⟩,⟨(R u62 Z2783 62),Z6705,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3859⟩,⟨⟨(R Z1074 u117 117),Z5211,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1997 7),Z5996,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7260,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4181 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4334,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1126 u94 94),(R Z5270 u112 112),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2053 u36 36),Z6048,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z3059 121),Z7349,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z259,(R (R (R Z4916 u20 20) u78 78) u84 84),Z259,Z259⟩,⟨(R u28 Z1351 28),(R Z5460 u117 117),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R u76 Z2284 76),Z6292,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3425⟩,⟨⟨(R Z518 u12 12),(R (R (R Z5032 u78 78) u109 109) u117 117),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u1 Z1678 1),(R Z5727 u109 109),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2629,Z6524,Z2629,Z2629⟩,Z3696⟩,⟨⟨Z859,(R (R (R Z5149 u20 20) u84 84) u109 109),Z859,Z859⟩,⟨Z1879,(R Z5838 u112 112),Z1879,Z1879⟩,⟨(R Z2874 u117 117),Z6896,(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4548,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1163 71),Z5310,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2131 u109 109),Z6104,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u126 Z3200 126),Z7682,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4937 u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32),(R (R Z5481 u109 109) u112 112),(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32),(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32)⟩,⟨(R u62 Z2360 62),Z6392,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3503⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z5063 u20 20) u84 84),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u100 Z1741 100),Z5756,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2655,Z6612,Z2655,Z2655⟩,Z3760⟩,⟨⟨(R Z914 u84 84),(R (R (R Z5167 u20 20) u84 84) u109 109),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1927,Z5878,Z1927,Z1927⟩,⟨(R u116 Z2922 116),Z7042,(R u116 Z2922 116),(R u116 Z2922 116)⟩,(R (R Z4130 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4614,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1217 96),Z5370,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2196,Z6182,Z2196,Z2196⟩,⟨(R u126 (R u96 Z3305 96) 126),Z7793,(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4960 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1497 u94 94),(R Z5504 u117 117),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R (R Z2449 u79 79) u109 109) u112 112),Z6432,(R (R (R Z2449 u79 79) u109 109) u112 112),(R (R (R Z2449 u79 79) u109 109) u112 112)⟩,Z3570⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z5082 u20 20) u84 84),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R Z1787 u36 36),Z5781,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2729,Z6664,Z2729,Z2729⟩,Z3823⟩,⟨⟨Z1023,(R (R (R Z5187 u20 20) u84 84) u117 117),Z1023,Z1023⟩,⟨Z1975,Z5964,Z1975,Z1975⟩,⟨(R u121 Z2956 121),Z7218,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4162 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4696 u117 117),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1282,Z5406,Z1282,Z1282⟩,⟨Z2238,Z6232,Z2238,Z2238⟩,Z3357⟩,⟨⟨Z459,(R Z5009 u78 78),Z459,Z459⟩,⟨(R Z1574 u32 32),(R Z5564 u109 109),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 Z2535 121),Z6480,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3635⟩,⟨⟨(R u1 Z814 1),(R (R Z5105 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1849 100),(R Z5807 u117 117),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u62 Z2790 62),Z6761,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3863⟩,⟨⟨Z1078,Z5216,Z1078,Z1078⟩,⟨(R u71 Z2013 71),Z6004,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7266,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4356 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1132 7),Z5275,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2062 100),Z6058,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7392,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z270,(R Z4921 u78 78),Z270,Z270⟩,⟨Z1378,(R Z5465 u109 109),Z1378,Z1378⟩,⟨Z2304,Z6356,Z2304,Z2304⟩,Z3443⟩,⟨⟨(R u76 Z529 76),(R (R (R Z5038 u78 78) u112 112) u117 117),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u65 Z1700 65),(R Z5735 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2634 u52 52),Z6574,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3713⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5153 u20 20) u84 84) u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1894,(R Z5845 u112 112),Z1894,Z1894⟩,⟨Z2878,Z6905,Z2878,Z2878⟩,(R Z4086 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4564 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1171 71),(R Z5320 u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2159,Z6126,Z2159,Z2159⟩,⟨(R u126 Z3205 126),Z7702,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4944 u78 78) u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1455,(R Z5488 u112 112),Z1455,Z1455⟩,⟨(R u62 Z2367 62),Z6404,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3519⟩,⟨⟨Z606,(R (R Z5067 u20 20) u84 84),Z606,Z606⟩,⟨(R u100 Z1749 100),(R (R Z5761 u109 109) u112 112),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2659,Z6628,Z2659,Z2659⟩,Z3776⟩,⟨⟨(R Z938 u20 20),(R (R (R Z5172 u20 20) u84 84) u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1937,Z5910,Z1937,Z1937⟩,⟨(R u57 Z2940 57),Z7123,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4136 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4630 u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1239 57),(R Z5383 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2206,Z6192,Z2206,Z2206⟩,⟨Z3320,Z7816,Z3320,Z3320⟩⟩,⟨⟨(R u1 Z405 1),(R Z4968 u78 78),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u62 Z1510 62),Z5540,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z6440,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3589⟩,⟨⟨Z669,(R (R Z5086 u20 20) u84 84),Z669,Z669⟩,⟨Z1791,(R Z5790 u109 109),Z1791,Z1791⟩,⟨Z2738,Z6678,Z2738,Z2738⟩,Z3829⟩,⟨⟨Z1044,Z5197,Z1044,Z1044⟩,⟨(R u7 Z1984 7),Z5976,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2960 121),Z7237,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4168 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R Z4716 u117 117),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u28 Z1300 28),Z5420,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2242,Z6248,Z2242,Z2242⟩,Z3375⟩,⟨⟨(R u76 Z470 76),(R (R Z5014 u78 78) u112 112),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u96 (R u80 Z1640 80) 96),(R Z5577 u117 117),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u121 Z2548 121),Z6492,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3647⟩,⟨⟨(R u1 Z827 1),(R (R Z5110 u20 20) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5812 u117 117),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u126 Z2813 126),Z6878,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3874⟩,⟨⟨Z1082,(R Z5227 u109 109),Z1082,Z1082⟩,⟨(R u71 Z2021 71),Z6012,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3021 57),Z7274,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4248⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32462 ok32462)
