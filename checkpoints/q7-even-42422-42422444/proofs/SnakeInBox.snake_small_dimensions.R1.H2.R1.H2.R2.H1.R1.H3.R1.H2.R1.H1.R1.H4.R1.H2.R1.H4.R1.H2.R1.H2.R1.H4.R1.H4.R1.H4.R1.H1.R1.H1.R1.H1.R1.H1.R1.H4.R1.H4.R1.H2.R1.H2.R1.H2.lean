import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def s22093 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 900819985864507432) (lf 90117) (lf 90117)) (node (lf 88859811120685952419553286) (lf 128650914381888) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564262040) (lf 87967910199328) (lf 14564262040) (lf 14564262040)) (lf 100066028216374)) (node (node (lf 647215) (lf 8633895976193365557292) (lf 647215) (lf 647215)) (node (lf 1433767) (lf 8191020976244990836744) (lf 1433767) (lf 1433767)) (node (lf 57731139051561) (lf 909831590682116158) (lf 57731139051561) (lf 57731139051561)) (lf 9060401216)) (node (node (lf 100615985488019) (lf 116561654906932) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564735) (lf 6272559594774731063308) (lf 1564735) (lf 1564735)) (lf 3260681) (lf 918836588765986840)) (node (node (lf 6375612447) (lf 119858982223926) (lf 6375612447) (lf 6375612447)) (node (lf 57729796874311) (lf 7010456384819777716246) (lf 57729796874311) (lf 57729796874311)) (lf 3309887) (lf 1026922980091658298))) (node (node (node (lf 1597603) (lf 1053944574500093992) (lf 1597603) (lf 1597603)) (node (lf 57727649128485) (lf 14228750456) (lf 57727649128485) (lf 57727649128485)) (node (lf 14967062686) (lf 855775192826642470) (lf 14967062686) (lf 14967062686)) (lf 9060220968)) (node (node (lf 3288473613) (lf 918844286689673260) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 7305631303900850290696) (lf 12550824099) (lf 12550824099)) (node (lf 1892559) (lf 891817185193279550) (lf 1892559) (lf 1892559)) (lf 13691314262)) (node (node (lf 119307817394327) (lf 128649974693940) (lf 119307817394327) (lf 119307817394327)) (node (lf 35738356162593) (lf 720652913172807692) (lf 35738356162593) (lf 35738356162593)) (lf 3227925) (lf 10469408808)) (node (node (lf 14966841503) (lf 116561924276282) (lf 14966841503) (lf 14966841503)) (node (lf 129206375243971) (lf 999900282413105174) (lf 129206375243971) (lf 129206375243971)) (lf 3178833) (lf 14228750492))) (node (node (node (lf 1630343) (lf 109959216431144) (lf 1630343) (lf 1630343)) (node (lf 129205167022243) (lf 14631469176) (lf 129205167022243) (lf 129205167022243)) (node (lf 15504007331) (lf 118758396526630) (lf 15504007331) (lf 15504007331)) (lf 109960223064116)) (node (node (lf 5570224147) (lf 119858310856748) (lf 5570224147) (lf 5570224147)) (node (lf 135802102669479) (lf 855758700152225800) (lf 135802102669479) (lf 135802102669479)) (node (lf 135255098540210) (lf 122060286967888) (lf 135255098540210) (lf 135255098540210)) (lf 128657491050507)) (node (node (lf 7969822186296669536392) (lf 837769594302578742) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 13758963907) (lf 118759604977676) (lf 13758963907) (lf 13758963907)) (lf 3211559) (lf 900814493943660588)) (node (node (lf 3422871587) (lf 119859250659386) (lf 3422871587) (lf 3422871587)) (node (lf 5302214727) (lf 828753601236353050) (lf 5302214727) (lf 5302214727)) (lf 3441003) (lf 126458468204646))) (node (node (node (lf 614411) (lf 125358956118056) (lf 614411) (lf 614411)) (node (lf 11611226276) (lf 126458467909734) (lf 11611226276) (lf 11611226276)) (node (lf 15504007367) (lf 111063023042608) (lf 15504007367) (lf 15504007367)) (lf 1035927978913873974)) (node (node (lf 117108525703317) (lf 112162668757044) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515702) (lf 972886380290555912) (lf 1515702) (lf 1515702)) (lf 25233924214) (lf 900803493189976088)) (node (node (lf 981871590655615122) (lf 119860459126838) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 47834058006599) (lf 7453250299084138692628) (lf 47834058006599) (lf 47834058006599)) (lf 3211569) (lf 125354795368500)) (node (node (lf 55528357437477) (lf 14631469120) (lf 55528357437477) (lf 55528357437477)) (node (lf 14698569923) (lf 7453250305681208459296) (lf 14698569923) (lf 14698569923)) (lf 3359103) (lf 119858310512680)))) (node (node (node (node (lf 155659) (lf 1026920777309929512) (lf 155659) (lf 155659)) (node (lf 819750800901554310) (lf 116561655300168) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 122610245001371) (lf 828753601907441700) (lf 122610245001371) (lf 122610245001371)) (lf 10470088790)) (node (node (lf 1433745) (lf 837764094462738476) (lf 1433745) (lf 1433745)) (node (lf 91880723694654925561987088) (lf 675614714117668872) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 199018786078762) (lf 104465953521726) (lf 199018786078762) (lf 199018786078762)) (lf 128649974513675)) (node (node (lf 819742003801809030) (lf 14228750388) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 4362592311) (lf 7305577262904345001996) (lf 4362592311) (lf 4362592311)) (lf 3195149) (lf 1026904284635594776)) (node (node (lf 4228112407) (lf 900822184887844922) (lf 4228112407) (lf 4228112407)) (node (lf 14564270279) (lf 828750302432985110) (lf 14564270279) (lf 14564270279)) (lf 3440961) (lf 14228357184))) (node (node (node (lf 2483101701) (lf 5771886632) (lf 2483101701) (lf 2483101701)) (node (lf 10920940892388331913224) (lf 13691191382) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 778273) (lf 91266444820518) (lf 778273) (lf 778273)) (lf 8053391371)) (node (node (lf 5435957257) (lf 900814491527741484) (lf 5435957257) (lf 5435957257)) (node (lf 169328347856916) (lf 720650714149552136) (lf 169328347856916) (lf 169328347856916)) (node (lf 974947) (lf 999903577860980798) (lf 974947) (lf 974947)) (lf 126457528238091)) (node (node (lf 101715631349909) (lf 128657491050548) (lf 101715631349909) (lf 101715631349909)) (node (lf 1597507) (lf 747674510937079820) (lf 1597507) (lf 1597507)) (lf 3277079) (lf 109961632350248)) (node (node (lf 4362346521) (lf 1035940076964331578) (lf 4362346521) (lf 4362346521)) (node (lf 129207314768067) (lf 891795194960723990) (lf 129207314768067) (lf 129207314768067)) (lf 3359063) (lf 126457528680550))) (node (node (node (lf 79791760533807327459983364) (lf 126457528238120) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1053944578930204834) (lf 128657088512106) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 195720049893474) (lf 999890383721447462) (lf 195720049893474) (lf 195720049893474)) (lf 14630158347)) (node (node (lf 14161191059) (lf 1053962171115716652) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 999873890375565320) (lf 100617327796375) (lf 100617327796375)) (lf 8121147479) (lf 1053967664244621323)) (node (node (lf 10404224882845061103626) (lf 119858981765174) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 15369609411) (lf 999917873928060940) (lf 15369609411) (lf 15369609411)) (lf 3326247) (lf 1026915283510263852)) (node (node (lf 12013838499) (lf 1035930176930496570) (lf 12013838499) (lf 12013838499)) (node (lf 14966972619) (lf 909828290133966874) (lf 14966972619) (lf 14966972619)) (lf 3359091) (lf 1053967667600113764))) (node (node (node (lf 9887652990688889487364) (lf 1053967664244621352) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11611177100) (lf 5903588682303826657288) (lf 11611177100) (lf 11611177100)) (node (lf 16577781927) (lf 12348882992) (lf 16577781927) (lf 16577781927)) (lf 102258876825611)) (node (node (lf 116558702747794) (lf 1035930175722176564) (lf 116558702747794) (lf 116558702747794)) (node (lf 1531963) (lf 909801898499457032) (lf 1531963) (lf 1531963)) (lf 25636356158) (lf 83570937102360)) (node (node (lf 88521223397517) (lf 112162400829494) (lf 88521223397517) (lf 88521223397517)) (node (lf 98531217785703672605851654) (lf 118759605043220) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3391797) (lf 100066027634742)) (node (node (lf 55528894341157) (lf 14630436928) (lf 55528894341157) (lf 55528894341157)) (node (lf 119311307530389) (lf 891813892027105312) (lf 119311307530389) (lf 119311307530389)) (lf 3473791) (lf 94566053412904)))) (node (node (node (node (lf 548883) (lf 102258876825640) (lf 548883) (lf 548883)) (node (lf 8486322024707295297670) (lf 1026940575230492744) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 122060489179290) (lf 118759605174308) (lf 122060489179290) (lf 122060489179290)) (lf 10470088824)) (node (node (lf 1695879) (lf 837764096744439852) (lf 1695879) (lf 1695879)) (node (lf 3691421747) (lf 972859992011096072) (lf 3691421747) (lf 3691421747)) (node (lf 15772442827) (lf 108864000032838) (lf 15772442827) (lf 15772442827)) (lf 116561655423048)) (node (node (lf 13745439023113) (lf 14227783732) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911309487) (lf 8191020978444014092300) (lf 105015911309487) (lf 105015911309487)) (lf 3162383) (lf 900803496411463704)) (node (node (lf 10805829783) (lf 1026922976333267002) (lf 10805829783) (lf 10805829783)) (node (lf 118760746303624) (lf 972865490508840982) (lf 118760746303624) (lf 118760746303624)) (lf 3211591) (lf 128653330300992))) (node (node (node (lf 1105927) (lf 128649974513704) (lf 1105927) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 14631403640) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7181475939) (lf 101166210482214) (lf 7181475939) (lf 7181475939)) (lf 112161729118219)) (node (node (lf 9731940489) (lf 1026932876770050092) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578662) (lf 7305658325498614562824) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 679987) (lf 118760544010310) (lf 679987) (lf 679987)) (lf 14631469067)) (node (node (lf 119309428007061) (lf 126451891093556) (lf 119309428007061) (lf 119309428007061)) (node (lf 1663171) (lf 7305676342096147333132) (lf 1663171) (lf 1663171)) (lf 3195163) (lf 125354795368488)) (node (node (lf 88521290514584) (lf 1026937275756085306) (lf 88521290514584) (lf 88521290514584)) (node (lf 1053962173263995074) (lf 82470352060438) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 3375461) (lf 14631469212))) (node (node (node (lf 110511187435657) (lf 125358553464872) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055131661) (lf 14630715478) (lf 26941055131661) (lf 26941055131661)) (node (lf 195720049893412) (lf 999900283755282474) (lf 195720049893412) (lf 195720049893412)) (lf 8053489675)) (node (node (lf 12013756563) (lf 1035922480349102124) (lf 12013756563) (lf 12013756563)) (node (lf 135801968320663) (lf 101164197216264) (lf 135801968320663) (lf 135801968320663)) (lf 974903) (lf 128650914381835)) (node (node (lf 102814874558611) (lf 954873084379725878) (lf 102814874558611) (lf 102814874558611)) (node (lf 15369674953) (lf 7453178241490100633620) (lf 15369674953) (lf 15369674953)) (lf 3195179) (lf 100066027552820)) (node (node (lf 15235080355) (lf 109959216431168) (lf 15235080355) (lf 15235080355)) (node (lf 1827023) (lf 8191210137324945391642) (lf 1827023) (lf 1827023)) (lf 3408249) (lf 128653330415722))) (node (node (node (lf 112711552868493) (lf 819749693805723692) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228259887) (lf 630578719991365640) (lf 4228259887) (lf 4228259887)) (node (lf 66527500755045) (lf 108858631045168) (lf 66527500755045) (lf 66527500755045)) (lf 102263641784378)) (node (node (lf 47832447000599) (lf 13690732596) (lf 47832447000599) (lf 47832447000599)) (node (lf 1414164371814563866) (lf 999917873659625480) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 3260675) (lf 112160387006488)) (node (node (lf 87971467575444) (lf 116560447340598) (lf 87971467575444) (lf 87971467575444)) (node (lf 127007083520195) (lf 972886381095862292) (lf 127007083520195) (lf 127007083520195)) (lf 3359031) (lf 1026920781068402742)) (node (node (lf 15302172834) (lf 125358956118080) (lf 15302172834) (lf 15302172834)) (node (lf 47834326425623) (lf 101165808025632) (lf 47834326425623) (lf 47834326425623)) (lf 837753102634795032) (lf 109955995041832)))) (node (node (node (node (lf 1335431) (lf 102260353220648) (lf 1335431) (lf 1335431)) (node (lf 26940786663433) (lf 1035937873511891016) (lf 26940786663433) (lf 26940786663433)) (node (lf 778327) (lf 999889284209819684) (lf 778327) (lf 778327)) (lf 100064618266664)) (node (node (lf 927837191354318982) (lf 119858310676524) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3959873587) (lf 693629114774667272) (lf 3959873587) (lf 3959873587)) (node (lf 129207784521898) (lf 12348883024) (lf 129207784521898) (lf 129207784521898)) (lf 1035937872303685643)) (node (node (lf 84122774184073) (lf 128657088397364) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015844192414) (lf 972859992279531532) (lf 105015844192414) (lf 105015844192414)) (lf 3293455) (lf 112160387563544)) (node (node (lf 12819095707) (lf 981894682412384314) (lf 12819095707) (lf 12819095707)) (node (lf 113813212455107) (lf 101165136478230) (lf 113813212455107) (lf 113813212455107)) (lf 3342663) (lf 1026930676673052744))) (node (node (node (lf 581639) (lf 109956934729768) (lf 581639) (lf 581639)) (node (lf 102815948431523) (lf 125358553464918) (lf 102815948431523) (lf 102815948431523)) (node (lf 15369789635) (lf 972881984257245222) (lf 15369789635) (lf 15369789635)) (lf 102263641554996)) (node (node (lf 1204243) (lf 119860995915820) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 747672311913824264) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023603) (lf 999907975907491910) (lf 2023603) (lf 2023603)) (lf 9060679766)) (node (node (lf 119309428007049) (lf 954865387798216758) (lf 119309428007049) (lf 119309428007049)) (node (lf 14161600707) (lf 76972793659404) (lf 14161600707) (lf 14161600707)) (lf 3326235) (lf 94568469397548)) (node (node (lf 1335331) (lf 102262635151418) (lf 1335331) (lf 1335331)) (node (lf 1695823) (lf 7453205266386399789082) (lf 1695823) (lf 1695823)) (lf 3359079) (lf 14228357240))) (node (node (node (lf 900803498022609030) (lf 14630436904) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1351106279510458380) (lf 1035953273251348580) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 57731273252903) (lf 909820590197129258) (lf 57731273252903) (lf 57731273252903)) (lf 900819990092513334)) (node (node (lf 1243006692703223812) (lf 116560446799924) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9076626847213796245654) (lf 855758701360300040) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16577781943) (lf 85772108038168)) (node (node (lf 120407194820755) (lf 8486403093894271664182) (lf 120407194820755) (lf 120407194820755)) (node (lf 125358554284226) (lf 8191075026037589147668) (lf 125358554284226) (lf 125358554284226)) (lf 3391789) (lf 13691486260)) (node (node (lf 1351717) (lf 125358016593984) (lf 1351717) (lf 1351717)) (node (lf 5839151123) (lf 747685502295261216) (lf 5839151123) (lf 5839151123)) (lf 3539321) (lf 94562295316520))) (node (node (node (lf 112161729937549) (lf 918834391084875820) (lf 112161729937549) (lf 112161729937549)) (node (lf 11745452199) (lf 666607514862911496) (lf 11745452199) (lf 11745452199)) (node (lf 66527500754985) (lf 122060286967856) (lf 66527500754985) (lf 66527500754985)) (lf 1053944574500093963)) (node (node (lf 84023517546408279781031942) (lf 125351036977204) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 104466155454618) (lf 5682263784414951669772) (lf 104466155454618) (lf 104466155454618)) (lf 3383707) (lf 1035911484024455192)) (node (node (lf 1302559) (lf 100063611895862) (lf 1302559) (lf 1302559)) (node (lf 1035937878814244998) (lf 999917874464931860) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 3391803) (lf 900822190525055034)) (node (node (lf 56628540153895) (lf 1035953265466703936) (lf 56628540153895) (lf 56628540153895)) (node (lf 12618104419007622332438) (lf 891800694129475616) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 83571944390680) (lf 126450682724392))))) (node (node (node (node (node (lf 155653) (lf 112162400288808) (lf 155653) (lf 155653)) (node (lf 88859811120685952352403462) (lf 1026932878649098312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119311240331416) (lf 999917875270238240) (lf 119311240331416) (lf 119311240331416)) (lf 10469507083)) (node (node (lf 81605370723245044590002182) (lf 837764092986343468) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1564847) (lf 666607518621007880) (lf 1564847) (lf 1564847)) (node (lf 66527500509225) (lf 104465953325118) (lf 66527500509225) (lf 66527500509225)) (lf 14630256651)) (node (node (lf 6715326495144419672198) (lf 109956934729780) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738356244535) (lf 666609713886167052) (lf 35738356244535) (lf 35738356244535)) (lf 3293449) (lf 837753099346460696)) (node (node (lf 2080595991) (lf 8486529194683838267446) (lf 2080595991) (lf 2080595991)) (node (lf 44535120453641) (lf 7453178242589612261398) (lf 44535120453641) (lf 44535120453641)) (lf 3350935) (lf 102265051349050))) (node (node (node (lf 106663500726406) (lf 102262634922024) (lf 106663500726406) (lf 106663500726406)) (node (lf 57727112224777) (lf 14631403606) (lf 57727112224777) (lf 57727112224777)) (node (lf 122610177917086) (lf 891803990382477350) (lf 122610177917086) (lf 122610177917086)) (lf 4295294987)) (node (node (lf 5435957261) (lf 954873083708637228) (lf 5435957261) (lf 5435957261)) (node (lf 12550824083) (lf 720650712538939400) (lf 12550824083) (lf 12550824083)) (node (lf 1892527) (lf 891817186803892286) (lf 1892527) (lf 1892527)) (lf 14631403655)) (node (node (lf 101715094462601) (lf 8053768244) (lf 101715094462601) (lf 101715094462601)) (node (lf 175926223028272) (lf 6272631652368769122316) (lf 175926223028272) (lf 175926223028272)) (lf 3162391) (lf 100066027552808)) (node (node (lf 8191210140627843104918) (lf 112162668986426) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 129207314784459) (lf 101165136936982) (lf 129207314784459) (lf 129207314784459)) (lf 3211601) (lf 13691486294))) (node (node (node (lf 1122313) (lf 14228750376) (lf 1122313) (lf 1122313)) (node (lf 837765199746654370) (lf 1053967671358210148) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 15772442819) (lf 91266445082662) (lf 15772442819) (lf 15772442819)) (lf 14227505163)) (node (node (lf 10134659219) (lf 94566053756972) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 891787497708060680) (lf 135802102669463) (lf 135802102669463)) (node (lf 2023543) (lf 14496366672) (lf 2023543) (lf 2023543)) (lf 14630838392)) (node (node (lf 1269787) (lf 900819985864589366) (lf 1269787) (lf 1269787)) (node (lf 14295834819) (lf 101164465848332) (lf 14295834819) (lf 14295834819)) (lf 3227943) (lf 112161730035756)) (node (node (lf 6644097059) (lf 8486529196882861523002) (lf 6644097059) (lf 6644097059)) (node (lf 6375989323) (lf 7453250302382673575962) (lf 6375989323) (lf 6375989323)) (lf 3457387) (lf 128657491460202))) (node (node (node (lf 1155085) (lf 126458467762216) (lf 1155085) (lf 1155085)) (node (lf 95119165653132) (lf 128657491165290) (lf 95119165653132) (lf 95119165653132)) (node (lf 15504007335) (lf 12348686384) (lf 15504007335) (lf 15504007335)) (lf 100064618807350)) (node (node (lf 85772108734610) (lf 116560715268148) (lf 85772108734610) (lf 85772108734610)) (node (lf 12416630936) (lf 8191246156226359771144) (lf 12416630936) (lf 12416630936)) (lf 25636552798) (lf 116558433419288)) (node (node (lf 981886983952629915) (lf 1026932877441138742) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 56630151028807) (lf 81370840170516) (lf 56630151028807) (lf 56630151028807)) (lf 3244337) (lf 128653330300980)) (node (node (lf 29139809902597) (lf 125358553464896) (lf 29139809902597) (lf 29139809902597)) (node (lf 14698569875) (lf 101165807566880) (lf 14698569875) (lf 14698569875)) (lf 3383707) (lf 1026915279751708712)))) (node (node (node (node (lf 286731) (lf 1035927976698888232) (lf 286731) (lf 286731)) (node (lf 1035923583015338118) (lf 119860189904968) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410684874907) (lf 7453250307880231714852) (lf 120410684874907) (lf 120410684874907)) (lf 125354795368459)) (node (node (lf 1695889) (lf 981886984891351084) (lf 1695889) (lf 1695889)) (node (lf 11215841098488869093392) (lf 828744803935240200) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 199018785882154) (lf 108863999836230) (lf 199018785882154) (lf 199018785882154)) (lf 9060679744)) (node (node (lf 819742003734659206) (lf 13690912820) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362592303) (lf 7453151215494289850380) (lf 4362592303) (lf 4362592303)) (lf 3244301) (lf 83570937298968)) (node (node (lf 6375596055) (lf 112162668806202) (lf 6375596055) (lf 6375596055)) (node (lf 13490512009) (lf 7010483406417541988374) (lf 13490512009) (lf 13490512009)) (lf 3522881) (lf 10469687360))) (node (node (node (lf 1409392645) (lf 14630256680) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 125358956970084) (lf 1400875) (lf 1400875)) (node (lf 6376005665) (lf 855785095410728998) (lf 6376005665) (lf 6376005665)) (lf 94561490010123)) (node (node (lf 3288604689) (lf 116561924161580) (lf 3288604689) (lf 3288604689)) (node (lf 169328347742228) (lf 6272640657369000624136) (lf 169328347742228) (lf 169328347742228)) (node (lf 974899) (lf 909835981749305414) (lf 974899) (lf 974899)) (lf 128656551526411)) (node (node (lf 119307817394325) (lf 14630715444) (lf 119307817394325) (lf 119307817394325)) (node (lf 5033746499) (lf 765688905688498188) (lf 5033746499) (lf 5033746499)) (lf 3293463) (lf 13691486248)) (node (node (lf 10625612834976808763408) (lf 112162669264954) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 981897982156300482) (lf 972888580253368342) (lf 981897982156300482) (lf 981897982156300482)) (lf 3408215) (lf 128656551936106))) (node (node (node (lf 79791760605864921497911300) (lf 128656551526440) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1053944579064422562) (lf 125358956118102) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1603338648727339044) (lf 93465468076074) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 125351036878859)) (node (node (lf 10403111059) (lf 119858311135276) (lf 10403111059) (lf 10403111059)) (node (lf 105015642742935) (lf 74773770403848) (lf 105015642742935) (lf 105015642742935)) (lf 8121147447) (lf 125352379449355)) (node (node (lf 87421711769747) (lf 1026920777310011446) (lf 87421711769747) (lf 87421711769747)) (node (lf 15369674947) (lf 118756651892748) (lf 15369674947) (lf 15369674947)) (lf 3457321) (lf 1035922482765021228)) (node (node (lf 15235063971) (lf 1053944575440011322) (lf 15235063971) (lf 15235063971)) (node (lf 1695947) (lf 118759605092378) (lf 1695947) (lf 1695947)) (lf 3424627) (lf 125354795532388))) (node (node (node (lf 1206988890464952330) (lf 125352379449384) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 1433647) (lf 6124949611188743929864) (lf 1433647) (lf 1433647)) (node (lf 15503777959) (lf 118760006991920) (lf 15503777959) (lf 15503777959)) (lf 900822189115768890)) (node (node (lf 1237015) (lf 1053944574500094004) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 118756383260680) (lf 34638576050203) (lf 34638576050203)) (lf 3187075) (lf 774702706844860440)) (node (node (lf 86322065875085) (lf 119860995997750) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821732469624815622) (lf 999900282278887444) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 3424565) (lf 112162401124406)) (node (node (lf 55528894275589) (lf 125351037157440) (lf 55528894275589) (lf 55528894275589)) (node (lf 14295916693) (lf 909828290536620064) (lf 14295916693) (lf 14295916693)) (lf 3539327) (lf 100059182432296)))) (node (node (node (node (lf 548899) (lf 900822184887795752) (lf 548899) (lf 548899)) (node (lf 26940786663461) (lf 119860190183496) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410617757850) (lf 101166076461092) (lf 120410617757850) (lf 120410617757850)) (lf 10469965835)) (node (node (lf 1433759) (lf 112161729282092) (lf 1433759) (lf 1433759)) (node (lf 3959857203) (lf 8191029983444245594120) (lf 3959857203) (lf 3959857203)) (node (lf 15772442795) (lf 118760813297738) (lf 15772442795) (lf 15772442795)) (lf 109960223178824)) (node (node (lf 18143619768329) (lf 14631469108) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911309471) (lf 666609717644263436) (lf 105015911309471) (lf 105015911309471)) (lf 3211535) (lf 112160387285016)) (node (node (lf 12819112095) (lf 1035930175722225722) (lf 12819112095) (lf 12819112095)) (node (lf 1663051) (lf 8191075027137100775446) (lf 1663051) (lf 1663051)) (lf 3227975) (lf 10469965888))) (node (node (node (lf 73735) (lf 8053588008) (lf 73735) (lf 73735)) (node (lf 90068884532267569981440010) (lf 1035953272311824484) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7181492323) (lf 118759605190694) (lf 7181492323) (lf 7181492323)) (lf 116559775629323)) (node (node (lf 10805715085) (lf 1035940076024807468) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544503578646) (lf 7453232278088559411208) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1666396739890462770) (lf 999907975236288582) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 126458065109003)) (node (node (lf 101715631349897) (lf 128650914381876) (lf 101715631349897) (lf 101715631349897)) (node (lf 1728707) (lf 7453250294686092181516) (lf 1728707) (lf 1728707)) (lf 3244315) (lf 126454307012648)) (node (node (lf 88521290514576) (lf 116560715776058) (lf 88521290514576) (lf 88521290514576)) (node (lf 1053962173398212802) (lf 999917874599149590) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 3391845) (lf 125358553923684))) (node (node (node (lf 83572548509830) (lf 126458065109032) (lf 83572548509830) (lf 83572548509830)) (node (lf 26941055082509) (lf 1035953265466703958) (lf 26941055082509) (lf 26941055082509)) (node (lf 15369789605) (lf 101166479114282) (lf 15369789605) (lf 15369789605)) (lf 837769595309211702)) (node (node (lf 14161240211) (lf 1053936878858616876) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 118759604944904) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7986798679) (lf 85772107841560)) (node (node (lf 120407060603027) (lf 900819986804178998) (lf 120407060603027) (lf 120407060603027)) (node (lf 15369674957) (lf 828750302298767380) (lf 15369674957) (lf 15369674957)) (lf 3244331) (lf 102265050841140)) (node (node (lf 12013887651) (lf 14228750400) (lf 12013887651) (lf 12013887651)) (node (lf 1513254010252492816) (lf 999917874867585050) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3424633) (lf 94561490010152))) (node (node (node (lf 112711552966797) (lf 94562295382060) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154468903) (lf 630578721601978376) (lf 3154468903) (lf 3154468903)) (node (lf 57731273498697) (lf 111057654333488) (lf 57731273498697) (lf 57731273498697)) (lf 1026922976333217803)) (node (node (lf 84022336846697872777953286) (lf 14227603508) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1414162721943142426) (lf 118756383457288) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 3318163) (lf 116558433517592)) (node (node (lf 87971467575436) (lf 119858981945398) (lf 87971467575436) (lf 87971467575436)) (node (lf 127007486189767) (lf 8191246162823429537812) (lf 127007486189767) (lf 127007486189767)) (lf 3424567) (lf 1053942378832674870)) (node (node (lf 125355869642914) (lf 126458467762240) (lf 125355869642914) (lf 125355869642914)) (node (lf 52232641372183) (lf 972881983854592032) (lf 52232641372183) (lf 52232641372183)) (lf 900803497418096664) (lf 14227505192)))) (node (node (node (node (lf 1597575) (lf 119859250151464) (lf 1597575) (lf 1597575)) (node (lf 57727649128487) (lf 14631469260) (lf 57727649128487) (lf 57727649128487)) (node (lf 6376054863) (lf 828755801064947750) (lf 6376054863) (lf 6376054863)) (lf 100059182333963)) (node (node (lf 1187857) (lf 1026915279751872556) (lf 1187857) (lf 1187857)) (node (lf 12550856883) (lf 6125039683181291503624) (lf 12550856883) (lf 12550856883)) (node (lf 1925351) (lf 122060287705182) (lf 1925351) (lf 1925351)) (lf 1053952273028038728)) (node (node (lf 101715094462613) (lf 14228062260) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015844126878) (lf 6272586616372495335436) (lf 105015844126878) (lf 105015844126878)) (lf 3326223) (lf 119856968679448)) (node (node (lf 14966579355) (lf 8412616119798322495546) (lf 14966579355) (lf 14966579355)) (node (lf 120410416455883) (lf 82470351798294) (lf 120410416455883) (lf 120410416455883)) (lf 3162443) (lf 1035937875927810120))) (node (node (node (lf 1122439) (lf 1026930672914726952) (lf 1122439) (lf 1122439)) (node (lf 129204227498147) (lf 128657088397398) (lf 129204227498147) (lf 129204227498147)) (node (lf 15369789603) (lf 855775195645329446) (lf 15369789603) (lf 15369789603)) (lf 102258474123275)) (node (node (lf 1543675923) (lf 1026937274816561196) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091735) (lf 7453250292487068925960) (lf 105015777091735) (lf 105015777091735)) (node (lf 1859795) (lf 999910174259544138) (lf 1859795) (lf 1859795)) (lf 125358956404836)) (node (node (lf 6789122479188201341064) (lf 981886985562439734) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 15235342531) (lf 855785093665898508) (lf 15235342531) (lf 15235342531)) (lf 3244321) (lf 819749700650844204)) (node (node (lf 2617548835) (lf 1026940574290968634) (lf 2617548835) (lf 2617548835)) (node (lf 5436465227) (lf 972865490777276442) (lf 5436465227) (lf 5436465227)) (lf 3424615) (lf 14631010390))) (node (node (node (lf 106507) (lf 125351037157416) (lf 106507) (lf 106507)) (node (lf 1351104630041640972) (lf 1053967671760863332) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 13208400238713586335814) (lf 118758665158698) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 100064618528822)) (node (node (lf 86321931657363) (lf 119858981683252) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651826838) (lf 972881982243979272) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16577773750) (lf 900805697582202904)) (node (node (lf 120409073901723) (lf 900819989085880374) (lf 120409073901723) (lf 120409073901723)) (node (lf 125358554316994) (lf 747678905225494548) (lf 125358554316994) (lf 125358554316994)) (lf 3440941) (lf 14228357172)) (node (node (lf 29139809902627) (lf 126457528238144) (lf 29139809902627) (lf 29139809902627)) (node (lf 14698586323) (lf 828753601639006240) (lf 14698586323) (lf 14698586323)) (lf 3187075) (lf 900814488306286632))) (node (node (node (lf 112161730035853) (lf 954863188103839788) (lf 112161730035853) (lf 112161730035853)) (node (lf 12819226795) (lf 828743704423596040) (lf 12819226795) (lf 12819226795)) (node (lf 57731273269289) (lf 14496366640) (lf 57731273269289) (lf 57731273269289)) (lf 102263642062906)) (node (node (lf 87421443301523) (lf 126450682822708) (lf 87421443301523) (lf 87421443301523)) (node (lf 104466155389082) (lf 5903624713299868942348) (lf 104466155389082) (lf 104466155389082)) (lf 3178761) (lf 83570937200664)) (node (node (lf 2214846491) (lf 1026940574022533174) (lf 2214846491) (lf 2214846491)) (node (lf 1035941177416278150) (lf 999880488116797460) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 3440955) (lf 112162669559866)) (node (node (lf 56628540203047) (lf 1053967664244621376) (lf 56628540203047) (lf 56628540203047)) (node (lf 119311307448473) (lf 972888580924456992) (lf 119311307448473) (lf 119311307448473)) (lf 83570936971275) (lf 8053489704))))) (node (node (node (node (node (lf 286725) (lf 116560446799912) (lf 286725) (lf 286725)) (node (lf 127005875298467) (lf 112163608789064) (lf 127005875298467) (lf 127005875298467)) (node (lf 122610245066955) (lf 118757994070048) (lf 122610245066955) (lf 122610245066955)) (lf 109961632866376)) (node (node (lf 1187975) (lf 918836590108164140) (lf 1187975) (lf 1187975)) (node (lf 35737416622125) (lf 5903633718300100444168) (lf 35737416622125) (lf 35737416622125)) (node (lf 1925227) (lf 118760007991358) (lf 1925227) (lf 1925227)) (lf 125351036977163)) (node (node (lf 711652314142883974) (lf 1026930672914726964) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 35738356244511) (lf 828743704692031500) (lf 35738356244511) (lf 35738356244511)) (lf 3326217) (lf 837753101628162072)) (node (node (lf 4228112411) (lf 8634103147273783115830) (lf 4228112411) (lf 4228112411)) (node (lf 57729259986953) (lf 972862191973908502) (lf 57729259986953) (lf 57729259986953)) (lf 3375425) (lf 109961632350272))) (node (node (node (lf 872488965) (lf 109955995140136) (lf 872488965) (lf 872488965)) (node (lf 57727649128457) (lf 126457528238166) (lf 57727649128457) (lf 57727649128457)) (node (lf 14966964382) (lf 91264834207782) (lf 14966964382) (lf 14966964382)) (lf 109960223064104)) (node (node (lf 2214731785) (lf 8412616112101741101100) (lf 2214731785) (lf 2214731785)) (node (lf 29140480991253) (lf 972865489569316872) (lf 29140480991253) (lf 29140480991253)) (node (lf 15772475599) (lf 118760007139390) (lf 15772475599) (lf 15772475599)) (lf 14631403531)) (node (node (lf 119307280507017) (lf 125358956118068) (lf 119307280507017) (lf 119307280507017)) (node (lf 175926223028256) (lf 747674507178983436) (lf 175926223028256) (lf 175926223028256)) (lf 3211543) (lf 102265050841128)) (node (node (lf 1318945) (lf 119860459159610) (lf 1318945) (lf 1318945)) (node (lf 120410416439491) (lf 972881983183503382) (lf 120410416439491) (lf 120410416439491)) (lf 3244369) (lf 14631403676))) (node (node (node (lf 40133852209157) (lf 14631403560) (lf 40133852209157) (lf 40133852209157)) (node (lf 1053937981860438178) (lf 125358553628772) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 15772442787) (lf 999917875672891430) (lf 15772442787) (lf 15772442787)) (lf 9060401204)) (node (node (lf 10403094675) (lf 1026940573351444524) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841255) (lf 909801896485978120) (lf 105015642841255) (lf 105015642841255)) (node (lf 991351) (lf 122052770775120) (lf 991351) (lf 991351)) (lf 14630715403)) (node (node (lf 10404224882845061103626) (lf 112162400370742) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 15369576643) (lf 972888579582279692) (lf 15369576643) (lf 15369576643)) (lf 3260711) (lf 116559776546860)) (node (node (lf 11208532131) (lf 8634103149472806371386) (lf 11208532131) (lf 11208532131)) (node (lf 6375989319) (lf 765696606027989018) (lf 6375989319) (lf 6375989319)) (lf 3285391) (lf 14631010424))) (node (node (node (lf 9887652990688889487364) (lf 14630715432) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11611226252) (lf 1035953266674679908) (lf 11611226252) (lf 11611226252)) (node (lf 127008828350631) (lf 14497022000) (lf 127008828350631) (lf 127008828350631)) (lf 100063611633675)) (node (node (lf 954848893111279762) (lf 119859250151476) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12416630936) (lf 891787499989942280) (lf 12416630936) (lf 12416630936)) (lf 25636552766) (lf 1026904284635398168)) (node (node (lf 981886983952621714) (lf 1035940076695896118) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 56630687899719) (lf 891813891221798932) (lf 56630687899719) (lf 56630687899719)) (lf 3309873) (lf 10469965876)) (node (node (lf 55528894308389) (lf 128657088397376) (lf 55528894308389) (lf 55528894308389)) (node (lf 981901281160872082) (lf 891800691847594016) (lf 981901281160872082) (lf 981901281160872082)) (lf 3408255) (lf 1035922479140667432)))) (node (node (node (node (lf 548875) (lf 1053942375476805672) (lf 548875) (lf 548875)) (node (lf 1035927981061849222) (lf 1026930672914841672) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 122060489244874) (lf 101166076002340) (lf 122060489244874) (lf 122060489244874)) (lf 126454307012619)) (node (node (lf 1302663) (lf 8412553061706957799468) (lf 1302663) (lf 1302663)) (node (lf 11215908654132681310224) (lf 7305586267904576503816) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1630361895557480490) (lf 118760544862278) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 8053587979)) (node (node (lf 1253401) (lf 14631403572) (lf 1253401) (lf 1253401)) (node (lf 4228341815) (lf 666609716033650700) (lf 4228341815) (lf 4228341815)) (lf 3260685) (lf 8412616101106624823320)) (node (node (lf 6375858207) (lf 116560715317306) (lf 6375858207) (lf 6375858207)) (node (lf 119310502125705) (lf 7305631311597431685142) (lf 119310502125705) (lf 119310502125705)) (lf 3547567) (lf 125354795368512))) (node (node (node (lf 2483134469) (lf 125351036977192) (lf 2483134469) (lf 2483134469)) (node (lf 58827831877675) (lf 126458468597862) (lf 58827831877675) (lf 58827831877675)) (node (lf 1859683) (lf 891813892429758502) (lf 1859683) (lf 1859683)) (lf 94562295316491)) (node (node (lf 5436088337) (lf 112161729462316) (lf 5436088337) (lf 5436088337)) (node (lf 1499191) (lf 828753600028393480) (lf 1499191) (lf 1499191)) (node (lf 811091) (lf 8191264204709729747014) (lf 811091) (lf 811091)) (lf 13691191307)) (node (node (lf 101715094446217) (lf 1035953265466703924) (lf 101715094446217) (lf 101715094446217)) (node (lf 5570617411) (lf 828755799320117260) (lf 5570617411) (lf 5570617411)) (lf 3326231) (lf 14228357160)) (node (node (lf 88521357631641) (lf 116560715497530) (lf 88521357631641) (lf 88521357631641)) (node (lf 1053955576194228418) (lf 909809595080851478) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 3424599) (lf 13691486328))) (node (node (node (lf 79791760605869319544422404) (lf 13691191336) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1417261) (lf 126458467762262) (lf 1417261) (lf 1417261)) (node (lf 1603338648727339044) (lf 891813892698193962) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 126452897726516)) (node (node (lf 12013723795) (lf 8486529189186280128556) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322663) (lf 855785093397463048) (lf 135802505322663) (lf 135802505322663)) (lf 974951) (lf 1053968763756265483)) (node (node (lf 102815008792731) (lf 1035927976698970166) (lf 102815008792731) (lf 102815008792731)) (node (lf 14295867593) (lf 828744804740546580) (lf 14295867593) (lf 14295867593)) (lf 3522857) (lf 1053936881274535980)) (node (node (lf 11476983971) (lf 109956934729792) (lf 11476983971) (lf 11476983971)) (node (lf 14966972615) (lf 999900282681540634) (lf 14966972615) (lf 14966972615)) (lf 3252619) (lf 1053968767111741542))) (node (node (node (lf 95118293082253) (lf 126451891093544) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719403) (lf 6272523563778688778248) (lf 3288719403) (lf 3288719403)) (node (lf 135805189808295) (lf 104460584468528) (lf 135805189808295) (lf 135805189808295)) (lf 112162668757003)) (node (node (lf 30238650343447) (lf 102262634922036) (lf 30238650343447) (lf 30238650343447)) (node (lf 1414164371814629418) (lf 999873890375827464) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 3195139) (lf 837753097467363352)) (node (node (lf 88521223348365) (lf 1026937275487649846) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217821735768226848774) (lf 101165002719252) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 3473717) (lf 116560447635510)) (node (node (lf 125905692565667) (lf 128649974693952) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564368533) (lf 118759605141536) (lf 14564368533) (lf 14564368533)) (lf 9060401163) (lf 102258474123304)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112162668757032) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 8486529204579442917448) (lf 22542605918217) (lf 22542605918217)) (node (lf 999919527894007962) (lf 891802893152731172) (lf 999919527894007962) (lf 999919527894007962)) (lf 94560953106443)) (node (node (lf 1695903) (lf 116559775793196) (lf 1695903) (lf 1695903)) (node (lf 3557187619) (lf 675614717875765256) (lf 3557187619) (lf 3557187619)) (node (lf 15772246187) (lf 111063023288394) (lf 15772246187) (lf 15772246187)) (lf 119860190306376)) (node (node (lf 18143619751945) (lf 125358553464884) (lf 18143619751945) (lf 18143619751945)) (node (lf 860289795624386718) (lf 6272568601973985820684) (lf 860289795624386718) (lf 860289795624386718)) (lf 3244303) (lf 1026932875427872792)) (node (node (lf 14966595743) (lf 102262634971194) (lf 14966595743) (lf 14966595743)) (node (lf 1486230763019452426) (lf 828753600967917590) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 3260743) (lf 112163609083976))) (node (node (node (lf 188423) (lf 112163608395816) (lf 188423) (lf 188423)) (node (lf 102816082665643) (lf 126457528385638) (lf 102816082665643) (lf 102816082665643)) (node (lf 15504023779) (lf 999900283486847014) (lf 15504023779) (lf 15504023779)) (lf 94566053412871)) (node (node (lf 10805715081) (lf 112161729740844) (lf 10805715081) (lf 10805715081)) (node (lf 11437512780695877238806) (lf 747672310303211528) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2023651) (lf 999917877820375110) (lf 2023651) (lf 2023651)) (lf 14228185208)) (node (node (lf 119307817394313) (lf 7379535399074901999670) (lf 119307817394313) (lf 119307817394313)) (node (lf 1859779) (lf 765688907835981836) (lf 1859779) (lf 1859779)) (lf 3277083) (lf 128653330300968)) (node (node (lf 88521290481808) (lf 1026922976333447226) (lf 88521290481808) (lf 88521290481808)) (node (lf 13758980237) (lf 999881587628425238) (lf 13758980237) (lf 13758980237)) (lf 3424613) (lf 126458065551462))) (node (node (node (lf 109960827576454) (lf 128657088397352) (lf 109960827576454) (lf 109960827576454)) (node (lf 11068262641749675245580) (lf 125352379449430) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 15369781412) (lf 7453376411968333201450) (lf 15369781412) (lf 15369781412)) (lf 837769590141796363)) (node (node (lf 7748434236364146507923) (lf 100059853537332) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 101164197412872) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7986798647) (lf 85772107939864)) (node (node (lf 120409073885339) (lf 981894682143948854) (lf 120409073885339) (lf 120409073885339)) (node (lf 116561924391106) (lf 7305631310497920057364) (lf 116561924391106) (lf 116561924391106)) (lf 3260715) (lf 10469507124)) (node (node (lf 15235113123) (lf 13690912832) (lf 15235113123) (lf 15235113123)) (node (lf 1728595) (lf 972867690203217952) (lf 1728595) (lf 1728595)) (lf 3449251) (lf 819749693805658152))) (node (node (node (lf 94568470151309) (lf 119858310578220) (lf 94568470151309) (lf 94568470151309)) (node (lf 4228243499) (lf 5903624711100845686792) (lf 4228243499) (lf 4228243499)) (node (lf 57731273498665) (lf 14496170032) (lf 57731273498665) (lf 57731273498665)) (lf 1035930177937129530)) (node (node (lf 84023517438318590189256710) (lf 5771886644) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015911211163) (lf 999873891047030792) (lf 105015911211163) (lf 105015911211163)) (lf 3449251) (lf 119856968400920)) (node (node (lf 86321998758028) (lf 1026920777310191670) (lf 86321998758028) (lf 86321998758028)) (node (lf 927851487757353094) (lf 118757188567060) (lf 927851487757353094) (lf 927851487757353094)) (lf 3522871) (lf 100066028093494)) (node (node (lf 15302230181) (lf 128657491050560) (lf 15302230181) (lf 15302230181)) (node (lf 12618104422856248672326) (lf 891800692518862880) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 83568655269899) (lf 14630158376)))) (node (node (node (node (lf 1335443) (lf 1026922976333217832) (lf 1335443) (lf 1335443)) (node (lf 57727112241161) (lf 125358554316900) (lf 57727112241161) (lf 57727112241161)) (node (lf 14967062734) (lf 765703203097755686) (lf 14967062734) (lf 14967062734)) (lf 102263641554984)) (node (node (lf 1140957193) (lf 1053936877918748716) (lf 1140957193) (lf 1140957193)) (node (lf 12282388643) (lf 720650710391455752) (lf 12282388643) (lf 12282388643)) (node (lf 1925327) (lf 14497022056) (lf 1925327) (lf 1925327)) (lf 109960223457352)) (node (node (lf 88520954929289) (lf 14630436916) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015575691422) (lf 7453178237092054122508) (lf 105015575691422) (lf 105015575691422)) (lf 3178773) (lf 119856968957976)) (node (node (lf 12819095703) (lf 8486403096093294919738) (lf 12819095703) (lf 12819095703)) (node (lf 129206509478091) (lf 909828289865531414) (lf 129206509478091) (lf 129206509478091)) (lf 3195211) (lf 1053952274437324872))) (node (node (node (lf 1237127) (lf 1035937872303685672) (lf 1237127) (lf 1237127)) (node (lf 129205167038635) (lf 125358957035620) (lf 129205167038635) (lf 129205167038635)) (node (lf 15772475619) (lf 891803991053746214) (lf 15772475619) (lf 15772475619)) (lf 9060220980)) (node (node (lf 1812111379) (lf 1053958872580833324) (lf 1812111379) (lf 1812111379)) (node (lf 135802505339063) (lf 765686710423339016) (lf 135802505339063) (lf 135802505339063)) (node (lf 1859763) (lf 111057654382666) (lf 1859763) (lf 1859763)) (lf 125358956118027)) (node (node (lf 7969714099905612644488) (lf 8412553067204515938358) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 14161633475) (lf 891813890684928012) (lf 14161633475) (lf 14161633475)) (lf 3277089) (lf 837764099160358956)) (node (node (lf 2885984291) (lf 1035947773545726010) (lf 2885984291) (lf 2885984291)) (node (lf 5436465223) (lf 8191075029336124031002) (lf 5436465223) (lf 5436465223)) (lf 3457383) (lf 125354795368534))) (node (node (node (lf 221195) (lf 126450683002920) (lf 221195) (lf 221195)) (node (lf 1351106279510409228) (lf 125358956281956) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 13208400238713586335782) (lf 104465953177648) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 100061329932299)) (node (node (lf 117108257235091) (lf 1026920777309929524) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653868811560468630) (lf 855758702970912776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 206716307161192) (lf 1035913686403563544)) (node (node (lf 120409073868947) (lf 116561924243510) (lf 120409073868947) (lf 120409073868947)) (node (lf 1630279) (lf 828753600833699860) (lf 1630279) (lf 1630279)) (lf 3457325) (lf 10469687348)) (node (node (lf 55528894275619) (lf 128656551526464) (lf 55528894275619) (lf 55528894275619)) (node (lf 14295916739) (lf 7305658338692754096160) (lf 14295916739) (lf 14295916739)) (lf 3219847) (lf 112161729118248))) (node (node (node (lf 253969) (lf 981884785868062764) (lf 253969) (lf 253969)) (node (lf 1433771) (lf 666607517010395144) (lf 1433771) (lf 1433771)) (node (lf 66527500738633) (lf 122052770775088) (lf 66527500738633) (lf 66527500738633)) (lf 102262634921995)) (node (node (lf 100615582834835) (lf 128649974513716) (lf 100615582834835) (lf 100615582834835)) (node (lf 102816283967642) (lf 6051198665889813790732) (lf 102816283967642) (lf 102816283967642)) (lf 3211529) (lf 918834389742698520)) (node (node (lf 2214846487) (lf 1035947773277290550) (lf 2214846487) (lf 2214846487)) (node (lf 1035941177349128326) (lf 5903651740395191353366) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3522875) (lf 116560716070970)) (node (node (lf 88858040197222780681601030) (lf 125352379449408) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564360392) (lf 909815092638990368) (lf 14564360392) (lf 14564360392)) (lf 10470088756) (lf 837769590141796392))))) (node (node (node (node (node (lf 548869) (lf 119858981683240) (lf 548869) (lf 548869)) (node (lf 127005875364007) (lf 1035944475950366792) (lf 127005875364007) (lf 127005875364007)) (node (lf 122610245066907) (lf 999887085186564128) (lf 122610245066907) (lf 122610245066907)) (lf 14228357255)) (node (node (lf 1302673) (lf 954865387127128108) (lf 1302673) (lf 1302673)) (node (lf 35737416605737) (lf 6124994647185017716744) (lf 35737416605737) (lf 35737416605737)) (node (lf 199018786078794) (lf 999903583229689918) (lf 199018786078794) (lf 199018786078794)) (lf 126452897726528)) (node (node (lf 819738705199775878) (lf 109959216431156) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4362592315) (lf 7010429357724455305228) (lf 4362592315) (lf 4362592315)) (lf 3178765) (lf 112160387104792)) (node (node (lf 6375596059) (lf 1026920778652483638) (lf 6375596059) (lf 6375596059)) (node (lf 57729796874249) (lf 8191048005539336503318) (lf 57729796874249) (lf 57729796874249)) (lf 3408193) (lf 13691486272))) (node (node (node (lf 1409359877) (lf 14227603496) (lf 1409359877) (lf 1409359877)) (node (lf 10920940892388331929636) (lf 128656551526486) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 122610177917086) (lf 999890383049981990) (lf 122610177917086) (lf 122610177917086)) (lf 14227406859)) (node (node (lf 3288473609) (lf 8486403088396713525292) (lf 3288473609) (lf 3288473609)) (node (lf 169328347856932) (lf 8191075019440519381000) (lf 169328347856932) (lf 169328347856932)) (node (lf 128658297176238) (lf 104460584615998) (lf 128658297176238) (lf 128658297176238)) (lf 125358016593931)) (node (node (lf 119309428007063) (lf 126458467762228) (lf 119309428007063) (lf 119309428007063)) (node (lf 175926222913568) (lf 828753600296828940) (lf 175926222913568) (lf 175926222913568)) (lf 3227927) (lf 10469507112)) (node (node (lf 4362346527) (lf 1026932877709574202) (lf 4362346527) (lf 4362346527)) (node (lf 129207314800843) (lf 8191210135125922136086) (lf 129207314800843) (lf 129207314800843)) (lf 3342673) (lf 125358017052772))) (node (node (node (lf 79790579942186610048679940) (lf 125358016593960) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1053944579064430763) (lf 126458065256550) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1876069) (lf 118758396723238) (lf 1876069) (lf 1876069)) (lf 14630838324)) (node (node (lf 12013707411) (lf 1035947772606201900) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841239) (lf 74772159791112) (lf 105015642841239) (lf 105015642841239)) (node (lf 8121147495) (lf 122060287049822) (lf 8121147495) (lf 8121147495)) (lf 1035953265466703883)) (node (node (lf 1270031589404983306) (lf 116560446881846) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 14295867587) (lf 909804097522712588) (lf 14295867587) (lf 14295867587)) (lf 3309863) (lf 119858311430188)) (node (node (lf 11476967587) (lf 1026922977675739194) (lf 11476967587) (lf 11476967587)) (node (lf 13893198023) (lf 909811792090628122) (lf 13893198023) (lf 13893198023)) (lf 3482023) (lf 1035953269090599012))) (node (node (node (lf 1206973497100812292) (lf 1035953265466703912) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 95119165653132) (lf 5460866824533992112136) (lf 95119165653132) (lf 95119165653132)) (node (lf 16577781959) (lf 122058139484208) (lf 16577781959) (lf 16577781959)) (lf 102263641604154)) (node (node (lf 116558434312338) (lf 1026922976333217844) (lf 116558434312338) (lf 116558434312338)) (node (lf 1515672) (lf 909801896888844296) (lf 1515672) (lf 1515672)) (lf 210014640521278) (lf 1035911484024356888)) (node (node (lf 88521223397525) (lf 1053954475205410870) (lf 88521223397525) (lf 88521223397525)) (node (lf 98530627489893313900199942) (lf 101165002522644) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3375413) (lf 837769596718497846)) (node (node (lf 29140078338053) (lf 14228062272) (lf 29140078338053) (lf 29140078338053)) (node (lf 14564368595) (lf 87967909937184) (lf 14564368595) (lf 14564368595)) (lf 3441023) (lf 1053936877918584872)))) (node (node (node (node (lf 286739) (lf 100063611633704) (lf 286739) (lf 286739)) (node (lf 1035927981531652230) (lf 109959216545864) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 122060489244826) (lf 118758262046756) (lf 122060489244826) (lf 122060489244826)) (lf 128653330300939)) (node (node (lf 1433735) (lf 8633913990591875072044) (lf 1433735) (lf 1433735)) (node (lf 1466419) (lf 675614716265152520) (lf 1466419) (lf 1466419)) (node (lf 1630361895557480490) (lf 999907981276201030) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 112163608911944)) (node (node (lf 18143619768341) (lf 13691191348) (lf 18143619768341) (lf 18143619768341)) (node (lf 96111964126363120197550110) (lf 972858892767887372) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 3326221) (lf 8486403077401597247512)) (node (node (lf 10805829787) (lf 102260353269818) (lf 10805829787) (lf 10805829787)) (node (lf 14564270217) (lf 720658409120333846) (lf 14564270217) (lf 14564270217)) (lf 3162439) (lf 126454307012672))) (node (node (node (lf 2483200005) (lf 126450682822696) (lf 2483200005) (lf 2483200005)) (node (lf 90067113590792198824411146) (lf 128657491853418) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6913040483) (lf 909828290939273254) (lf 6913040483) (lf 6913040483)) (lf 900814492534374444)) (node (node (lf 5436219409) (lf 119860459044908) (lf 5436219409) (lf 5436219409)) (node (lf 34638307581975) (lf 7010510420318724866056) (lf 34638307581975) (lf 34638307581975)) (node (lf 811059) (lf 909835983359918150) (lf 811059) (lf 811059)) (lf 14228185174)) (node (node (lf 119307280490633) (lf 125352379449396) (lf 119307280490633) (lf 119307280490633)) (node (lf 1630403) (lf 7010528436916257636364) (lf 1630403) (lf 1630403)) (lf 3162395) (lf 14631010344)) (node (node (lf 88521223381137) (lf 119860996030522) (lf 88521223381137) (lf 88521223381137)) (node (lf 1053962173398221003) (lf 118757322784790) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 3318163) (lf 14228357206))) (node (node (node (lf 79791760605869320014209030) (lf 14631469096) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26941055131685) (lf 128657491050582) (lf 26941055131685) (lf 26941055131685)) (node (lf 195719848542244) (lf 118759605223466) (lf 195719848542244) (lf 195719848542244)) (lf 9060679732)) (node (node (lf 14161207443) (lf 8634112148975479734316) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322647) (lf 891813890416492552) (lf 135802505322647) (lf 135802505322647)) (lf 974935) (lf 126451891093515)) (node (node (lf 120407194837147) (lf 100063611715638) (lf 120407194837147) (lf 120407194837147)) (node (lf 15369609417) (lf 972859992816402452) (lf 15369609417) (lf 15369609417)) (lf 3162411) (lf 94568469954604)) (node (node (lf 12013854883) (lf 1026930672914726976) (lf 12013854883) (lf 12013854883)) (node (lf 1695943) (lf 101165405372442) (lf 1695943) (lf 1695943)) (lf 3375481) (lf 126454307160166))) (node (node (node (lf 112710479126669) (lf 128650914381864) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719399) (lf 630578717843881992) (lf 3288719399) (lf 3288719399)) (node (lf 1108012517094375590) (lf 108857020432432) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 116560715268107)) (node (node (lf 47830836387863) (lf 109955995140148) (lf 47830836387863) (lf 47830836387863)) (node (lf 1414164371814629402) (lf 74773770665992) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 3252619) (lf 83567179104280)) (node (node (lf 720662262378037388) (lf 1053958873251921974) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98531217821735768159698950) (lf 891794095449096212) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3522869) (lf 119858982518838)) (node (node (lf 11544076450) (lf 8053768256) (lf 11544076450) (lf 11544076450)) (node (lf 118761551708308) (lf 999900283084193824) (lf 118761551708308) (lf 118761551708308)) (lf 83571943833624) (lf 4295393320)))) (node (node (node (node (lf 1204359) (lf 116560715268136) (lf 1204359) (lf 1204359)) (node (lf 57727112241189) (lf 1026930674257133640) (lf 57727112241189) (lf 57727112241189)) (node (lf 1826911) (lf 118758262505508) (lf 1826911) (lf 1826911)) (lf 9060122664)) (node (node (lf 1695919) (lf 94563771875372) (lf 1695919) (lf 1695919)) (node (lf 3557187603) (lf 7453178234893030866952) (lf 3557187603) (lf 3557187603)) (node (lf 129207851638955) (lf 14497022032) (lf 129207851638955) (lf 129207851638955)) (lf 1035937874518523976)) (node (node (lf 88520954929301) (lf 126458065109044) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015844192430) (lf 828744804203675660) (lf 105015844192430) (lf 105015844192430)) (lf 3260687) (lf 1035940074682630168)) (node (node (lf 10671579287) (lf 954873084648161338) (lf 10671579287) (lf 10671579287)) (node (lf 12175328513094792527882) (lf 7453250300183650320406) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 3293511) (lf 109961632464968))) (node (node (node (lf 319495) (lf 116561654906920) (lf 319495) (lf 319495)) (node (lf 129204361732267) (lf 128656551641194) (lf 129204361732267) (lf 129204361732267)) (node (lf 15772459235) (lf 101166210678822) (lf 15772459235) (lf 15772459235)) (lf 94566053412875)) (node (node (lf 87970662154376) (lf 116559775973420) (lf 87970662154376) (lf 87970662154376)) (node (lf 101717107957927) (lf 8191102041038283653128) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023635) (lf 118760544206918) (lf 2023635) (lf 2023635)) (lf 14630838358)) (node (node (lf 119309428072601) (lf 918836590779252790) (lf 119309428072601) (lf 119309428072601)) (node (lf 13624729795) (lf 8191120057635816423436) (lf 13624729795) (lf 13624729795)) (lf 3293467) (lf 10469965864)) (node (node (lf 88521156264080) (lf 1035930175722405946) (lf 88521156264080) (lf 88521156264080)) (node (lf 13758972044) (lf 7010483408616565243930) (lf 13758972044) (lf 13758972044)) (lf 3457381) (lf 128657088807018))) (node (node (node (lf 109961364447366) (lf 14228062248) (lf 109961364447366) (lf 109961364447366)) (node (lf 1351106279510458404) (lf 126451891093590) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1892455) (lf 909820588586516522) (lf 1892455) (lf 1892455)) (lf 100064618348598)) (node (node (lf 1220629) (lf 112162400288820) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 7305766411889671651336) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7986667575) (lf 819740904289386520)) (node (node (lf 102815008776339) (lf 8412616117599299239990) (lf 102815008776339) (lf 102815008776339)) (node (lf 125358017413314) (lf 972865490374623252) (lf 125358017413314) (lf 125358017413314)) (lf 3309867) (lf 109961632350260)) (node (node (lf 8338730055520019054755) (lf 14631403584) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5839151171) (lf 8191093047033168429088) (lf 5839151171) (lf 5839151171)) (lf 3473785) (lf 837764092583575592))) (node (node (node (lf 112160656195725) (lf 94566053478444) (lf 112160656195725) (lf 112160656195725)) (node (lf 4228243495) (lf 6124985639985762959368) (lf 4228243495) (lf 4228243495)) (node (lf 66527500755017) (lf 6979977264) (lf 66527500755017) (lf 66527500755017)) (lf 1035930175722176523)) (node (node (lf 84023517546408279848181766) (lf 14630256692) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 104466155454634) (lf 5534689831825006821388) (lf 104466155454634) (lf 104466155454634)) (lf 3547567) (lf 1026904284635496472)) (node (node (lf 87971467526284) (lf 1053942375477067830) (lf 87971467526284) (lf 87971467526284)) (node (lf 8486430125394151096454) (lf 81370840432660) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 3359035) (lf 102265050890298)) (node (node (lf 1368103) (lf 14630715456) (lf 1368103) (lf 1368103)) (node (lf 12618104422856248672278) (lf 972886381901168672) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 119856969080856) (lf 125351036878888)))) (node (node (node (node (lf 1597587) (lf 1035930175722176552) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 126458065944678) (lf 26940786647049) (lf 26940786647049)) (node (lf 122610177917086) (lf 101166210220070) (lf 122610177917086) (lf 122610177917086)) (lf 102258474024971)) (node (node (lf 2214731789) (lf 94566053576748) (lf 2214731789) (lf 2214731789)) (node (lf 12282388627) (lf 828750301493461000) (lf 12282388627) (lf 12282388627)) (node (lf 1925295) (lf 122058139566174) (lf 1925295) (lf 1925295)) (lf 14228750347)) (node (node (lf 101715631349911) (lf 125351037157428) (lf 101715631349911) (lf 101715631349911)) (node (lf 860289795624386718) (lf 6272613637970259607564) (lf 860289795624386718) (lf 860289795624386718)) (lf 3195157) (lf 94568469332008)) (node (node (lf 14966579351) (lf 900822188109135930) (lf 14966579351) (lf 14966579351)) (node (lf 120410282221763) (lf 118759605059606) (lf 120410282221763) (lf 120410282221763)) (lf 3342667) (lf 109961632743496))) (node (node (node (lf 1368199) (lf 1053952271081603112) (lf 1368199) (lf 1368199)) (node (lf 129205167055019) (lf 128657491918954) (lf 129205167055019) (lf 129205167055019)) (node (lf 15504007363) (lf 891803992664358950) (lf 15504007363) (lf 15504007363)) (lf 4295393291)) (node (node (lf 1812127763) (lf 116559776251948) (lf 1812127763) (lf 1812127763)) (node (lf 101717107859607) (lf 101164196954120) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728691) (lf 118760812642378) (lf 1728691) (lf 1728691)) (lf 126458467762187)) (node (node (lf 7969822190145161576596) (lf 8486340043499488362550) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 15235375299) (lf 909828289194442764) (lf 15235375299) (lf 15235375299)) (lf 3162407) (lf 94568469495852)) (node (node (lf 2886000675) (lf 1053962172055240762) (lf 2886000675) (lf 2886000675)) (node (lf 6376005711) (lf 7453223280784909303834) (lf 6376005711) (lf 6376005711)) (lf 3391851) (lf 125358956576868))) (node (node (node (lf 352267) (lf 8053768232) (lf 352267) (lf 352267)) (node (lf 95119232770189) (lf 1053968771272491110) (lf 95119232770189) (lf 95119232770189)) (node (lf 108203214755541699262988326) (lf 108863999754288) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 1026920777309929483)) (node (node (lf 117108525670547) (lf 1053942375476805684) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416630936) (lf 891787498379329544) (lf 12416630936) (lf 12416630936)) (lf 206716307161192) (lf 85772108496920)) (node (node (lf 837756402579759250) (lf 112162400550966) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 47833655337027) (lf 747678908983590932) (lf 47833655337027) (lf 47833655337027)) (lf 3178801) (lf 14631010356)) (node (node (lf 29140078370853) (lf 13691191360) (lf 29140078370853) (lf 29140078370853)) (node (lf 14295916691) (lf 747685506053357600) (lf 14295916691) (lf 14295916691)) (lf 3416479) (lf 94563771711528))) (node (node (node (lf 253963) (lf 8412535047308448284716) (lf 253963) (lf 253963)) (node (lf 12819226791) (lf 972858892499451912) (lf 12819226791) (lf 12819226791)) (node (lf 66527500738601) (lf 891817192172601406) (lf 66527500738601) (lf 66527500738601)) (lf 109960223064128)) (node (node (lf 100615985504407) (lf 8053588020) (lf 100615985504407) (lf 100615985504407)) (node (lf 855786745484361882) (lf 6124985642184786214924) (lf 855786745484361882) (lf 855786745484361882)) (lf 3227913) (lf 8412535036313332006936)) (node (node (lf 4228128799) (lf 1053962171786805302) (lf 4228128799) (lf 4228128799)) (node (lf 1646665) (lf 828747003898052630) (lf 1646665) (lf 1646665)) (lf 3244351) (lf 119859250954298)) (node (node (lf 88859811084653856798556166) (lf 126451891093568) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564360344) (lf 118757993873440) (lf 14564360344) (lf 14564360344)) (lf 10469408779) (lf 100059853537320))))))
set_option maxRecDepth 524288 in
private def p22093 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a2025c0330095011e0198046809b00cc026404980660122027c033009d07f601b81fc8463017c118414780ba051a0a4c05d02910dae01c836a86d300e41b4406580b601921b3c03906cd0db601c836c840700dc10141ff806e07fa07cc03501f103d601a80f481ef00d407b40f3806a03ca1cac0610729019e02d806680d7016c035423380be08ca1cbc061072d16f62ea85ca8b7717542dd45ad8baa16b22dac5d50b6915662ef85588a431734290459b8bb6356a2c6c5db0b35162e2c6858a8afb16342be456f8b1a15ba2a6c58d0a9916e62e385c28b6f171c2de45a78b8e16da259c5e30965160e2f185b88a7b160c2d344f18b8a14f2276c5dd09d912ce2e484b2802b13c400a44ed89da00526d7c2eb030a09d41874d2f806e34ba6a3c0bf006a351a0a2c17b028936b60588d4299bf00fc66f4209807e0822108c03f0421083601f820c841700fc105420f807e083a1bbc04106ed040e01e8102821700f4085405980760162082c03d02090de6020837886f701041bd4ceb866e33aa664c03f1991051602e80bd028936ae22180229b5315b42aec5c70ab9165e0538596821300f4084411d807a064408e81029b4f09c40558321051116be05880538076014a1bec04106f915560ca84248a6b155429a45818b5e16026d2cc2f055e2e72460c4191181167e2c1859e8a5f176c297402d80b60284129802d00c9368e05d810f01e536860f28ce29b3f07140f84d8181fa03526aec3811ab915462a882328a2f09f4253405580760152041c51701051dde01b8d808ecf1d9c18487769b3b0c840d545a18b1e13ea288c0830b4214426aac5310b21080610080829a5f09cc697459d8bba16722c9c0831aaa03d228ac0830a2214542ed85cd09f6164c024800706cd366e165831e9b2f061402e8d969b330abc2954d97817e0abc6b04069804a01a2277c0a7078213ba6cac3bb00660cac1c183689b27029c1e2845909dd3646041851509fe012a28dc51b0105363e019811301e9169627f85a489df08941c2803309dd356e288808291070bac4414d319a6207fa69dc3070ff9085601982150052011a2b1c4ff0ac5151e08980a5043209bc295c03309e616bc2a381fd001e001469d44f38066140c2958d5a840313cc1004d81817e060c02f82eb055e05146c085270a65155e2d78556820f00f40834d8d838e09922ccc5830b31362e12f8d89838e07ba289c513010534fe17580831a7e05126a5c1c51a95361e09482e69b0b00cc04e80650092360e27f850a9b0302fc079422f85d608ba6bfc05f045d35f614383269af70c1c1914d798bca15e62ef85788aab17142aa4d778ba616222a5c5c70a95346e01e80c3020d137e26284de8aef346c2bb45d38baa174a28cc519010535d608782a89ae70a4c1544d71864613e627c85769adf133c20c84e69adb0a4c1534d6b83320c7a6b4c299061a0bba6a6c0b31a9917862f185e11a4d359e05880749acb07140f74d598526356269ec2310aa3020c69e85508a9f176c2a745438b9a150a6b1c53b09ff173427f4597806e08642cb4d61806a020c6aa80f89ab30a9c68882ee9aa7178c2bb4d4f8aa235641454597804e011a284c5dd0a11157e2af828a8a7f17742a844f39aa6150a275c53f0a8e13ac27984fb0b2e353a6afc515010513be04185110a2a13ac27784fb0b26353e6a7804a9abb020c1b485150b9a164a1b7c32b07e60dba6adc047000603ca6acc5dd0ac1355e6aa80829aa3354404145278b9a149a6aac5271aa7173428a4d518a2e33c4079456589e615926a7c00706d135360b680748a47176c2914053821a014a696c047010634b427d4d4b84fe00fc15c82089a93171429a4d379a6e14fa6a3c18301e535162ed853e9a8700ec02945318bba14c26a0c1c70495163e2ed858e9a7f14c469ec5dd0a2514a629485c50a8934ee07980471a73148c69bc5db09f5147e2ee851e9a6b13cc2a34d338bca16fe2ef85be9a63151c04184f30a3134be0df81fc8abf020c2af8d2d8bb61442695c03f04fe071410440578076015a694ccd909b93376020832f06f115d601081ee8633131466e43178632024c18b44f789ee15d2688cd110aed07460e781d10981349e26284e69a1b34342bb4d258ba215a62ef856889eb174c27a85890645168627585a107a5348e0d0831b012e1092690cced004513e627c85849a3f13442734d1d83520c9268dc4f90b0a0c9268cc5850ae3178c2b84d17835e345607081709a271784688c5e30acd343e07882b28b97172c2594d0d8bc6173a2b9c4f50ae60aca2d4c5e30b51342e17c82fb054209122b5c5d50ad534260ea827d0489341e13d82429a0b09e41224d03803e0d52680c1c9038e0bf267fc2f905fa071c67ec27b048933ee1e38337076533e6575838115c133de145853f0bb6157a67ac0870116107a1bac04106e933ce2ca8cf18b8a14a2677c091004533b60e481cb098133ae02083c706e933a61e483b299cf0f4404c4ce581920f920dbc01f01d104ce05a803b0266014a0d8c1b7010e06c2210c0930365107621080950839091e13e824699c7137c2258ce18ba216ce2ef85b299bf11ac6644cdd89be336e2728cd98b9e335e2f185e099ab13242704cd381a60582668c4cb09c1333e1ee83df0045333627084ab054d332e14c830305d933260e682790421) (q (ReplayFast.packedGroup 6 0x39046b94c5f87da317a746c3ed0262039a62fc1311d192dce046808509612bc62b48e3c838732c41c38cb68383070c0e084b2950300ec5b98af11d262a02578cc5f05ce317c5b9803b02623a4c5784c5f86fe00ec5b98c5f15a53a9e21784489b3309dc6cc4b7b807a2ebc0468085021a044c0da8bfe96e72dcc75c8e9716f60dfc753804119613a46284806696f70dfc75c8b731d4e0e140488e91198d2dce5b983851d262dea75fc56905552dce048808d00822dca75ec08d010a3aaa75cce971d722d9a553c12b154d3aee646838519393ae674b8c9706fe317e1f683fc989b31341288c5e96e710945b944b1825206d21fac4b109560fd275bc041007a2e340888b549d6b396c26f4eb3898a138a758c2af04ee355a757c03b00823a4c5714ead8812108a74bce931d2d3aae09b81b49d530c1c6934ea782621002752c5d11d4715a41534e459c8a137a750c1e908a13a7e033850b8a16036274ec5ed0b2516ae2d985aa9d37010401d8acf07022b522d0c013000a168274cc04100762aa41c08aa09d2f010401d821519720e1c571421587060e0457a41fb842a13ec0fd859a9b2f0a446cb4e959c7e0a9a749c0911d2302342124e8f80762bc2545c10f15152d367478113022a2d32747cb5302222e22294c2030a5203e2746c01701cd2a9e046808503692a4e01e803b15262a9c0878a809d170c8c744c58b0bd52a760aa817095372a6c10d8a9c9d0f08741128bd89d0b2d8c53c821d16b53a0e020803f1d0310d423745958a0216541c18367000e0122275c4eb03fd346668c83249cff034406381709cfb092c73dc29b05f139e605880589cef2f9c10c8bde9ceb025404581210369366e13f8d9a9ce7022c04484a69ce30ed4737c331075539b60e882088a3300d40c585189cd702cc0b48074867f0cfc2604117822e0412734c2730405399e0c480f89ccb02c402a4e63835239866f484de89230f2c248833f0759397e0a183930821397608282dc9cb717442d984489cb3131c26e4e578862112272ac1931c39394e1ce83b69ca301cc1324e4f868a008a726c28704b9392e18483249c9307e461b4b999732307c1578c5c9c8f314c5a1825118d10fde2d483f69c8b17442b48d729c870aa4720c56f0bb2138271fc5a70ad938f614882a89a1f10c422544d789ae343a71dc3db082537361e08dcc85670acc71b84dc9c73132c71c45738ae6179a71cc2b309c238de27b85d88b7b16f42f34e3584f2073410544ad895212b41fa4e3383a607542604e3180be09b428c4e2f838a082a716c0610786166a715c225186d38a626684e49c4f064c04c4e25832a0262711c0b51a85333619285870b1215a42e98ccc8bc317842e74ce199c21372710c431089d370e6e183669c3f02cc58645a58b4a0f4a70ec27b0131386e13f82089c3302ec05f8af88b2700d42c94e17887e385626c84c09c2701c41324e11832e032c08546c7878e1b1a6abc17d1aae03da683c2f51a0d383e24483011c1b08ac17b4e0b8ad61622704c30d19a233642734e0780e605da2d8c5830b61380623f84dc8d9f0c046b746cd84f60c72306c60d0d9d1b1e19b83768d7f16d42e046b3876a1aa619883548d330f6c1f7460d8c1a19de2e88df08c1b380436385bf0c1a3764366460d8af216cc70086c700ba017c35f86a90c1a1acc1d18e07082605541a686770d320bcc23e84af0891381e1ed86be9c0b0c1c1784e019c021aca701c07302aa05d26ffc4c5074637fc2064e0186a61aa26ffc41709c537f619983549bf70e8c2094df9847a0bf26fbc3a3081937d60aa840e9be710ec0114df1898a13826f7c5d109c137b621d8439004537ae1ed840c9bd335dc1924de78ba633426f2c0e107dd378e18083249bc304c40b84ddf847a0bda6eec29305e5376e0e382449bb3018402f8dd29baf174c2e04dd58ba613826e9c431091935ae13d82f51ad537466af800b03fd2f460598098974f0cbc1c48374970f2e1c0c18ba6970f2e1c5c0818b17a12e1e0c48185031a2e1a5d3c187030a2e9a6e7c2251b9b0cac1c285a186d216840254dcb806a0fcc1b78cf301f137260158035013e01942e28dc78a46141a6e2c271064214642c0830e9b871684024411d81960472669c1970196057a203c40719a536ae2608ced004610e40f94cbb82be058c069840c995b11146d54cab995a0efc1e28caa995b32ec1de8cac8677118423384c086730cec19c84c08aa3017c13a82eb0aa136966d28c809b830cd41aa4d379a6e07f26dfcd8300cd36ee6dd831a9b7b0bac13a852f0a9e36f400782329b7b0bac0c281489b770c7414d82fc99cf06846734db9893a0262163c2cf058e1302673c28319cd36de21b84988a1714842854db58a3e03626d9c52f028d36c614982ec9b470e3c02b4315855a0c526cbc2a70ad2161c1914d938a52080a00accf10029363e01083569b0b166c28d84fb0b32012c6adc00706cd33de67b81fe9a9f0fcc07c4d31865e0df22f1c5650519177e22b837c839707bc0e584988bbb0a0c18d45db85d20c5219ac335066613022eac28306390b6e136824f037a353c11842d385a612e416d45cd806e34c2100c037040113be03084ee8b9709bc6c944eb807213aa117c05f045d172613b8d9686df0f0c1b745c780b636122e2c17d1b45170e0be8d8e8a8f05f42a3406980b6) (ReplayFast.packedGroup 6 0x379c3b64ef39de61e8272cc4711cb13c0610983229dff10d422a4efd87c605742074efb8536385a77cc40f1def12fc17c4ef59c521fe2779c155081e31041f1833d047233bc1d64e1387960a0c7094ef185fa0bdc0cc81609ddf137c776c2911d49384e70980989dd735cc15482911279219e241847710cd2b9e57384e0891b12bc2464ee9999e0fbc19880df00453b9e19883ed004605440ba4ee5812a0c72771c41914953b862bd8dd5898a375276fc3031d193b76018869c9db700c433f4ed986123a3234dc0310d353b5e0ae823900453b560cc831a9bbb050c6ee4d799b6235e42734ecb80363b2a769c4d106121392768c1ad013138062e98e010fe93b3e0d780e69d9b035c0a181749d9702441d94d119a2236c2764c30709be34346d84d259a4a137a0eac1d5038e1152763cd1309c93b160cb80cb02c13afe18488de98cf3a9426f4c6383b209a25f1cc6317c610ac6334ebd83f20ad2573cebf0ba1070e0e18ae69d73335c6b74da188fe368275bc09303693abe6ee8d111ad93ab6039823502aa08e47018173081e032408b84b7097e3a1c17c8e55032606d401f8eab863a04a416c45e18bc2138274fc36508b53a76219848e9d370c1c4e34e999b6215f42f58d6e896312c46b74e978bd235ba746cde919a1379e6b78de70bcd3a1e04280229cef063c04c4e6988b22a3a5b5c3071ab11906018864096cf13146714b5396ce2d4c2158b6a8d2300c43484e5b83521b52074c0c501d1392611a815b013138266bc84e49baf375c26f4dd189a238226e7c3c11b9d15460c285509b9711c42cb4595815216526dace871ced369e23c8e489b37062c6e54d83830e0522694c02b00c908be13a822e86df00e41b745c7804a171a538c19b14e1045e0c881169a1306746cd4d058612347a67cc1a10ba9171601a85c4880f066c2034493892634225fbcbf700f1336619883ac875f0ebc1d68021067a37d41244cb1848a025c1d64c6f82aa104262fc1551883103c25f82fc987b017402f8ddc97ef0224045824500420eb25f4c3d104fa02625f2c3cd174d2f760f4825a976305545634ba9838a08225c7c29b05a918560f286148a2b00740f8400d8a2a00040068dc2971b375c2704b73897a11ba5b7c43708a916861278da689d7168427544238342108a5aac1bf1cd12bae5a68ad28387070c67c4ae795e6070e76281c294eb009453a4adf816201da563c3db081d2a9e2608335153311040114a8f898a34a42714a85839a341253ac09d1b0529c61e48eac8e7329c453a873903ca1d2253ac1df03c21d82538c71f0e6207a43904a69847a09822cbc4c7085e396c26e4031807a29d4018859714d20e0c5d74a69807a00ec5484597807a00ec0188b5514ea165c5348ebd150929a61c1803d1d7a2e3a2cbc03d006229d42cb8383070a2ec22cbc03b006200f456f8a8e8a5f05a403b451389c612c666c84e080632d541738a7509622d545b785970a2600c409b8e99096229d45aa8b6f0b2e144c56f8031826e043401d8a6915ce2a8c01880ab158d00c605d803b158e05f419583c100c200c42974a69807e00ec55a452f84de2a9a289c59716de2d5409b810d096202ec53a80d70122021401f803b0036144c1d58a69156a2a8c0be8ac70a5e09bc0558a7100ee05c42048aed078a0fcc74e4a6994ea1a841f98e968a5f00ac05d8aa302fa036428e85230a5e2bac0a38aed08122a62289c3b516de165c5aa81370076144c02d8a7115be29a2289cb6f0b2e2d5409b803b0a263a645514513876a165c01d851315be29c2289c17d0b2e043425880bb14ea00fc01d8031013e2a042848adf0a262ad41378ac6954f2a9c289c52516e6144a5bdcd7f0aae38c25bbc2ad1ad52dce1b080f48b2f29d41c2838309622dbc5aa8137021a00fc5b98c430062165c1c1838518ed165e0be80a50176165c10c826f09f613fc2918d450b860d941b08dd096e70e0c1c28c0096df3b1c53a4b5580762d5474d8ad096ab29d41c2838319312bae0c583f301e929d653a804115d632441c38c8a95d72bac53a804103852bae75e804116aa2f942588b5514ea010401e8b8d0176035c75b803f17ba2bac2cb4b5594ea12c408a8041007e00f456f8c3d175231bc2cb80bb022a2bae0138db509f92b8608a80a5004e3a7a56fc42b1d2d2a06015809f00cd29d601d804115be2b3c53a8ae1026e2a842158eae94eb00ec020837f08022b822f6c2af0a8d12c62f684b1002e3a3453a4a7d8b160c8a53aca7515d629f41c28b7694fb00ec53e4a75896217b4575803b07062a04046808508563aac53a4aeb8bda12c4540808d010a01045758b6f08563aac5aa4b7183fa2d9608682ad05c52bae2f68c5f09612a9e2ce83948bdb00ec2f68aa715a20e1464c4aa7950217b401d84b1070629ec553842b153d17b62588a8100822d946458aa708562fa2258ca811d722dc42f6808d010a12c457545ed9d7217b40208cb116e610ac5fb45ed807e00f41c18c41175e31d45bd83c50062062c1f985ed1d77029c10c826f0b36164c27d8003008d2dc60208ebb16e20e0c5ba4ebb807629fa75cc0411d763ae2763cec51d8d2bae01d8aa508562baa763c041007633e45794ec587060e146614ec3837e173271fce3f08a1360e0348d83008d3b062f084de9d7300ec5694e9382aa39ea2f8c5f11c83))) (q (ReplayFast.packedGroup 6 0x45e16786a31e3a0554607811719fa12fc20983311e3f0f241d64c0f981e0d1425f82a1054633bc1d68412822f055408b84109e3b0b3c3518a1a9e370a041044cfd9d9e33f278cc17102ea02cc03c4ecf80420d52607cc0f19fe115270ac4351c29281e503847708f220da503ca070906214a73cc2a105ed336e14884cb0561303e25e843b19f930162628aeb99b61382370c28706450b3e16786a30dc2055452784250736104c1f180910692008c25f81d505f91b867678c6e8be7330c602842b198d0b8e78182f6859f1a8c1a783fd059e1b841718c0f002e00ec01e8085011a00c407381b515d617ca607c6a306923c0c783801d01ce3c340ea870f829a175417b46e1859e107435181d3069e0ff4348834f06921b8478380db06920a8478c46e19e063c1c00e843b07ca130426d8eff19fe38441708c0e859f1a8c1a78691059e107435181d306923c1c00e80e705ce0d3c14d8f0d029a1c3c0bb8e79003a04141a483e5154e0de40ea82f706021b82387c169076d1b861fe81c315d61b84387871108f20c62167c41d0d46074c1a783fd0d220b3c14d834901b63c666f98cff02d60eda167c29b069e0d24783801d08760f9426082cf057a075417b42cf8536075417b82cf181f050460780549e2f2e7c6198ad318ca2fb42f68c849e2b04141694d1781c2345c03c81749e270f242124f1188322472787c2e705a6136a786cef905f23c2e0c981709e133c0c17c4f079e06008c782c15119f93c0e15082a30045303e0d78177016204f25eacbd50642303a77cc17102ea02cc0da46a38d463ba61ed8bb102aa3b9620983c9149e1092721c35319b1378e2628e428d470d4c518835106960d4c51784c513ae1a8c76c84e112c217442e7829b1bc616fc66b8a2d1c1f10cc7078e2893d310644f44ed79d161392765c1df054d383614d8e0c9bc70a6c21a84d90982333c1028d0b88de297e1e78374949f024c0d08d0a8b131064547455b99da07ba193c55b0b120c8c1938301034a0bdc0bb822b00c60962467c0d7034a05c23cec1df0f5d045e62f8ecf022d1e466e588ce8d37137c67185d1095e3a8a243c4ab1d290f761ee84870d3628ba1eec69b07ba121c3e146cf8bb233421eec3dd00e6074c34d8ecb1bc608e413243dd8f22121c0e9869b0f86298c1ee8a5b13ea3b644bf829b1dca3b9c6e58a5e87bb298c26283dd076602541ef84bf096e27d45278ed909c225fc2e78ee919ae1b3a3c8c35303a51a6e0e9848717621eac24381d307b62ec4207834d0d360e7c77e8353076a008c1508ed70ec60f6c3ce8ee70fa21e4476c87729daf3b5c132479d8f9a1f243a687d10f3a10bc26681e91bcd3bce1848d6e9dd30bdc54282dd171e041408f80e1076a05da773c4d908821302772cecb053633f40a88e978662008a67ec2fd19fa0be2724c0971dc9209623e88249bcf11f46714487890e0cc41e583b29bc73b9c7744803897a0bda3aec5b5089d1d3e23f88028e830cc41ab4487890e074c302c35306620f2c1d645c188321d72243c1d31762378c30287650e822ec41c9874f03d210c424386770b811d065d887ca8cef16d471046059bc6379c0e98bb11d2e0d3430286770b6622f40f4874108fa395a303c4330c0d18166f88bb10c0a174439c85bf0ad23bf45d883db07261ebc1538771051e0e9455387c69bcf074c5d88759069a1d843ab847d0ec210c472484de9bc7378c0e983db081e3bf45d8839f02b6181476b8de68c0b00c41a686049d7317646f84de383a62ec43d68de31d72074a776c3fb07dd3b661848cd11db2173c2148cd71a3d3ae65d88e97898a1e9c2188da10e552a9e26c8aa69bc7074c5d8875883a7074c6f18a3e9bdf12e423744f589ea13726f1c1d31bc6286c1e583490765378e0e98de31bde2902709c3091b2d37be2628def19c3338472b4def88fe213a6f1c1d314791f660f481e50fb12e3626684e294770fcc58849158832138a303c36508ee181c27045838b06173a303c5d70b6e116a26ac1a51bc5123614884d50965074e0e98607091a3b3c3db875b0f720e4c26284e10ba215a42df83a50f6a3bfc0ec82a7095e121a246c393122a181c24689e51476317c11589e313ce374c2628b8c947737bc3a2448d891a1edc5248155098a103c51d84bf11770be427083011d72173a246c3930c0e074c48a88bb1dfa0e6c6f7815518be103c11584bf05f20c0413d8245003232c404c8e55062605c406b848d0bca139476984c512e112362b485bf091a0aa26f7c7b30f7213146f781e9117b16cc71048bb917622f445f8745098a384c62f491592321d6c48a815518be103c488822b097e374c17c85b906023a5a74fc4331d3d37ce6f984549d9f3bf41cd815518be103c25f82f904f60ed412281731962006472a48ef91de120c3f74ead9ade248a755c1e91d4b3bb46684e8783d20a4475284e09c9317442d987390895384e1158b8d1ba532c603781731d9e05d20e9c1d318be1e825fbc1e90f5f0a44153433f867a0cfa1d7c1d91dfd0e96219848683a7181c3d081178f5e2fdc54283af02aa05cc04b8095074a33bc20781751a16074c25b80e7022e3aaa3d7c01d003e32c2303cef3073e3bf43d78c4102b605543038de780460a8470982f68f5f3bcc1cd839f1dfa08d411c8ead1d0e1ee430380991c923be418083130f5e) (q (ReplayFast.packedGroup 6 0xd442e3816f05ce0ffc5a08c65192630cc6468ad3014211640128dce8c2f185c31086190cf619d423c861c99530e3c2838c9306560e2c646469d8432157a0b7c16f0132014473641318b8e04c2329cad518d2086461b416f8296036c0d6816e8263194c09882e70076014409681331c9e02640a5816e8b8f0d141be413186fe194c173810d026204dc2e3413186fe04342e38653026205da31ecc7d19520c8460341af893a126c1678495047608dc4c08437049a286c22a834b03b2097c1bc820b069608ac24281af0c7a1ff401d81c30c4a1a5c23c869c8ffb333c01180df07dd18f665b8cbf065618f20d7c437090a0fb41f3817702ea1a1c0c781431daa059400b80d10196026426081af09860b9c16986530cc238246d088230fda3a943fe4e098fde3abc4084507968231946498c9701420eec283463d969631ec65b863d197d380620b8a8e9bcf38a453041a3835a068a6eac073076d29d65698a751681369e25f82d49b430c1c70482f09a673214632832117d9344e18382ec9a230c2418389408cd70c1c33540c7818e03242604abf957e05ca0f9c4c503e52afe0458095036928fe1f7813702ed194e64a865306563242343c055035e015a333c1af1da1198e0c9831a8cc328fc60f821d157d195e1fe8c8d1866319464b8381043620d2329cc95192231a45a1863d87820284283c3970a0e01aa2e3caf30b8e2d2a30ccd6d060e3442167c981086e12641e58455066207640f6849b093e082c72883ab04ca0b3c03680230132054c1f1840f19ce067c0ca8e7f02e2130406d8f0e859f00ec020808d0636185c30c8ae705ce18f43108653059e11e432b42cf8062010401d8625059e1872329c031008200ec34b82cf0ce91886345862108f21a1a31ec041007618f432986579dba19ec167c391060e0b3c0a18d588ca72a3c18c8307083219c231ec68b17ae199a30cc2e10c7218f430c864d9a263b4a30cc6610c3211e4331463d8d16188432b8da70d0d18e601e8c89186e2e8c1578653060e195a30bc6390c2e18f432683071c52179c2e9864f1a4b11e426f4ccd89b61302658c425081d323e1838e288aa306fc2a84c4186ca323a5ebcd251ad92b9e01e808d06360b4a54cc3e3081d29f61738f14949f0c1c18c4a438606365a51fc21b044a2ab24c0c23d1302055462082fb050606846dd4981930228e611e8e508e1f1c3c17e4981886e08f44bfc499079639ba4b9ce3f054d16e60aa85b8923b350c1c848c983d21a6a317c0310c5d22f60aa841291770b9c169487d8112021c18e47e191a207a449845b9897e3c8c209458d81e22e7a193c28714f907ce26784d112f1045e0f98117064e296c7748a42864f07cc08b8327196216e451e43278b1a07cc08b887d11763ba44f888c51496131427085d10b9e174c2df8cd71c1e35bc52c830109b21f840708327050e218245dc1f3022e28f451c8155098a22ea43ec58d03e6045c43e8ee9116f25ec76c89f090fb16340f9811713c61aee76c896c8b7328ac35d83471e0516360f981170b1a3ba452e41f3916e07cc14d887d117a23244b985b8919321f445b81f30536293a45ec87d116e07cc14d8e1c916f16340f982a3054221f43618a31068e008a43eccb103e5121e243844a904f10fc54c47e19e0a0bdc17c8a85029a39722f0c15505f112c626285e087d335bc6ea85e683e707cc43e84c509623ba41f488c908621f821f4c87d03d207cc26284e10ba216cc2b483e8896307cc262887d096222e40f48a3f09c222f42e844b183e6055417c8301104e131425888b6904f055426281e9119e27942188da1104d233e66688cf15cd1f866d087e090fb21f40f9897f1dd2191c788891d13022f5c2e78cd7171a249c70b8ee71e0d2f5e66a891c930313141ea84b71c02179c6b7830105ee2a1416e84e101d60fde1fb85ce92ff244c0aa82fd04560be41808919122210646994955861206a4746487d930207cc262897f1dd216e62dc88991db221f22dcc1e90b7210c46f38eab12c20d344aa497f83e625fc70e498183e626047748a4f91ee3b6446d4981922625fe0aa86a3149e3c9233bce951c4116e64b98e8712fd16d62da856b07d30a9c257844e83e7045c2c689811dca055453189f7083a24ac46581e90cee055452884191256035c070816705561c742b685670352300c2dc8cd717ae0fa470781f31dce2982772c58d05f23ba4180892b1196298c5288d6f03d222f42f249819dca055449588cb13ee260452881e908323ca2772c2f91dca3c2c3514ee58b1a038406b82f906023ba449589f70e3a3c744c049738992132c4b9467794c6232c4fb8865050e19dc1934e1d92d63b644f0458d822e16345224cb1897e3b925fbc5590b0d1636520891b13ce292421886b5117e0554510858d12e20a6c78282f905fa0c4c6588e1d0736339c637458d83d22fdc14884d11e52159c259841707aa37d2283c58d0a0d3cbe23f880496f709b45bd4f2d8456095a782c01d1e093cae0a181709a673c9c69984e89d170a1c7454f299a0a344e68987ae8e37106438d4f278862122278ec2911e393c960e984109dcb05547728df49e470e7c7814f2183d23a546874f1d9a3a382c1544e6d835e02da71dc3cb067e0eca6f0c1551c7533f61408e6c981f15d41aa46cd9e26104a351c2fd0d9a0be2167c1371bc1) (ReplayFast.packedGroup 6 0x33bc33fc7fd0b8f037c0a880d502e2048478643eb80621a3a037c00d00de3bfc1f5825f09df126c08b43eb886a3bfc3598db7022e01cc0f683551bfa0cbc77d84a30e1e08246f7416b8fca1f6a085c479114d01be006806f022e1acc543406f801a01cc1aa843908aa097c0378021049a314c1aa86b3065e39941fe81c30216198441b410b95aa326461b8c9118d21a7410c8383082e2a3c420406f85c20a6c19a82bd05ed00360068eff1cca171c126816b00de0d4c1a58079010a021c04580b3158a1ff400e81c9038a126c7218ca902ca3c6468b83eb05ce3b9c0858f1680df19fc1aa806f0d6605ac2e3824d001a3bfc21a84571cca07bc00c81c50946128404c817906ea342c26c82e118ca324c64e8ad3191a30cc13784ee8fa7279c4d98a4912361a4611686188cff171c126800d0aea3bfa2e3c00d1dfe05ac33f869106a60d2c03c8085010e022c0598ac50ffa00740e3849b1c8632a42e3469182d619fc00684351dfe07bc01081c50d221a5625b8d0a8d2307bc0e281c9003a00646c586b303b239946d58ee708ce38843e9467f801a3bfc73281ed04be0b3c250867f06961ff472180411952070c34a467f80e61acc6fe8e21156d05ae0068eff07fa0d4c1f6816b00f2021c045849b1c863c640f7801d02ca190642e8dea82d70ff41f6834b001a3bfc12f82cf0942390c0b5462189b20c9e3bb84c082d73bfc0f6806d094612840b58edd0c42100212ccd11129d05ae77f806d0942128c0f681d910ba10046f58621002e02347418641006219fc0b284c30a2626644674169860e24d2006c00d049a05a41a9834b00f2021c0458e73090a10dc54384551ce207640f783db037233b412c869902d632c212cc24d07da3c640a184c304b226ac4ef830709ca35642f583270ff5124e20c89b884b3130c27085130ba2173c2b48cd709ca096424983071ada23ba249c8150617120c23c899c84b317442b483ed049a01e4045837701363994031825911e235b465b42598bb2162c12c83070616205411982871afa154c5658c7718e22d8c08a84ff0706009c0244169801a09343598a871ce601e41a4869102d209340f781c51ce601e41a483790d6639941fe81c314123994262851309c2173c66b84e5031a281c249499993d20c1c4cc4493997e2bcc6618c4718f601841dd8033014e09dc2884169849a399422a8df3097612f424983fd15720b9c17080db01fa04f40b480d484b317442bc82591c0a205212cc5d10ab20a1c12c4811902234ec3ff425583be0a1c12a422783be089a577c1df1ad92b9e4f3830713652b3e16c8ac9819e1302562c089010e0c6a55ccc651822093c6274ab7881a286a54ac8ed045a24ca3f2ca9509061f9255accb9042a3312441c381070e2b3a006c00d11061acc1da83cb092239c422a83db03b201e40448087063607bc0e28ced09862ad23f2c4770fc92ad67328ab7113e22a446887e9112211ec55a4ab789c217442e7856919ae144c2728cb71ada0c1c4394ab5860e06b2559c8c11ba12aae4548a9591a211ec3f44a898932127c1214883801a2a1c739807906a6220a3e9c2e10d3a19843e987d51d4a1fa2543c4370932228e6c4845491073994451845503de00844414a798832144a451ce650872220e1bc83fd0386228a3bbc29d0eed023e01f808f15cd171e0b28d1705ce2f2c6998c4f1106321209ec0fd027900362e3825f001a1acc167860490bb10741ed8e208eef0a7c011400d8b8e097c6db81ed1b9e0d2c00683df199e187667785cb811e129a006c00d08021ff40478091094d0036070800d07dd06b66368add043230ea006c10d1c4210341bc8e6518a6003434e86610c4a008c30e8171035a04842ee8b8705a61ddc4038811173236946158acd18fe01842e5477798a230d45d08bcd0eee321a34ecad5192231a464f8c99186e1a741c1821906020c64420400d98a6043420683791cca0b840938137055a2adc006841914f2217c41c847710b929e653c822504362ad45598a87155629dc1df80af00c2062c05d826d1ac129e653c8c2508562f6253cc21d158a2b0c5448a7908b202ec6cd400d855a314c1bc8e65001a106442f8819149e20a2006c419152a310c61f8bdf18522ae460e83bf01520e0c01c818104da003254ac037159209bc10c8abd15d22a545778aa900be0f0c0578d56959300dc6398b9b17ce2b2c6388c7718960f0c0c580ad070609cc0064ab795ea2adc2898864956f2b246138225156d2b2610d821d15912bd657a8bb5180e31f42a38c4890230c2418688108c4b00c43124c538502082a34ecad5192a314c6348c89186e00cc0538061078609b40c6869c9b9f171c0398dfd06aa0cbc0ec8e651c4210341fe81c31b9e26644f48307180a284a710c41d1c3b104c0a78e1787a210926e7c5131b9e138c27484cd13920c1c4ff4dcf8bca15a46e74513898a144a704c0371d75373e4d58d6d121d368621d8454996f10644d14ca987b6104c0b58698929f2654186894e8d2f1064528467588f21a5a310c023013206b40a581708c2f107430b84248c3b05a4065813a8c2f053c0d681708b8f2dbc130827d035f07541254131893a126c1678495047608dc1158981086e121412681af08aa097c098416f88b23112098c13108aa076430b8e4f02de0b9c654845503b2082c09886171c9e)))) (q (q (ReplayFast.packedGroup 6 0x23c77f81ed00360d2c34783eb0c5d023e283801b001a172c0988017011a023c173899901c205941ed86248263042c00d800d0696171c2838ccf0046037c0ba81530196189431c809704ca04c428b46399daa082c1694625947e0b9a2e5c10b0036171c28382e1062e08342e58edd0062189433a86388b97042c006834b0b8e008c06f817502a6099409886408a0f042c2e385070536260400d834b0c5e005c2e5462f999e19fc01145c7887607b422a45078216141c00d800d0696099411a82390b8e16ea283cedd0062189433a86588037042c00685071dfe07b400d860584ca074e24d84a30495006e283801b0692042c00689810d1e0edc1a481d307960ecc538840505f2385467c401b8a0e126c0858eff03da00343358eff06aa0cbc00d84351bfa340c0f68efb0c0a099411a820907fa195c64e460585c2136455382b708dd141e085800d0c5e1814085800d0d2209a40f6869504ca141c12580891d6d141e085800d0c0a0b9c201824d090a1aa41aa83290a0d1ace0c781648d231814085800d130209a40f6805704ca38d4348815502ea039c00f84ee8d2b05dc0b980c501cd1a4620182e7133a2112302c10b0c0a0034317c2651baa0f2c24a85168c0b042c006860504d207b4317866b84ca190613e824a8c5f37f435481311c421032302c10d02160934006898107fa18141328c651c6a30cc64e821b14ea39cc02a4605801a18bc4cc45c79ad60c740c981728b77008c0a88f088b0b036c6c0451183261a8a274c3071d8e35b2161c2c309811336116825688cf2d3454f8a8b14f50c2e1498b56848708ac0a182f08393077c359416b849e0c8a085c16b02163bfc1a981d909361814320811703921a444ef41c9822e37c42e885d90ad2162c4eb81c9134a0c1c6b686e10fe907266f885d10ad222146b68874821705ac1a98243022e05ac08581c913be28c41ed89ab060e0c2c2c385850af2335c3028deb0826105c0a182ef0956139a185c3070a21042e0b5824308ce042c4448dea821737c42ec858b0b9e335c2e885790ad2045c4eb810b099a0c2c18386e106463bd46b6824f1b610c2e185881a899b37c42ec858b0b9e335c2e88569134a0c1c4a786e11ada3bd2085c10b16c5119e121860502d5090e0b5835308ce3b740b5800d099a277c1218db7045616ec45a42439dba13344ef824307b622d44d5890f09d2077c42644e9860e2dac6b681430ace103c66b841709d116ee4d583070a22161c2c2857919ae36c475645118dc22132233c16b06a62a1c6f885d90b1600340b584670a2216ec21b8243074e11546c4849f0b8e1a6433580e105cd171e1f681770cce1002121c24312fd119e2668a870122119c73781a502aa05ca121ce6f012e0254121801d02ca345c55f44cd86962a1c2668f0312fe055417e45bb886e224c22a8d891572144c602841718be0c1c44244cd84823c0c66787fd0b8e3a5a0e4caab1122227c43b87e911a2234c18384cd086613942f285e70bd615a42dd858b1ada3c0422e416b82d6072408b88bf0fa6215c0ef891a8d0f0c1c37041c982d610dc54384550d520e8c0ec81c91b12126c343869513ee1c3c18389c08e1f2b6c4fb46959122227c55583070e1d1a1e17b83011bce22fc42b8e8b13cd19ae6278c6504a22d02317c1551435144676d80310cd627a2233cedb0c5e35f4312424983420be20b5c687022e00340b58eff04923bfc57a81ef038a00640e48a91069210d434a8b4f1c2a13042898c0505c2119c1fe818d189e30cc6468c651682325c02f8275006e0ef41c080a10a2105ae503816b1113105c289416b8d0e045c00683fd198e05ac44a88890fcb0c1c602416b98f62d2c1298251182e092462d410b8fca042c0b5494f89be17642c586e1129e206a5b1c4df0b9e335c4458c8f118d2d5e18382ee933305cc6c381748d0f003421b8a8708aa0cc43548a9103920e8c6c4849b06f2301418082f70a260ff45ab817313321a1c0e14b5782ca021c02a81c3133104b609682e6969f2a9c17083fd19392a660a98a9895eb303c77f4af38352300a56dcde70bd6162c3708856832f065c08246599db63b7401883190612196255ccd8912fd09260e38248839307240f74aa5832e032c0814a91803a07ba53fca9116ae29fc0898b4e92ff10dc4bf4a91954a2a4408a8b90954b043c0888aa487870f0c6554ab784f6092a54aca9510ed298e19e83aa8d2324ac46589c10d22298a4f4c62f0c4a1b8476d499d95a6319410c8c32929f137c2ec858b0646173c66b86e1049e3b2477a493585aa049c16e48ef84fe082a467c283094d222620c88888fa71f4c45f48a789be17642c5832508523b0242ec30706491c3e18c8de70bca17ac2b4858b0e1e35b44e0470f90ee1b843fd46b38dc2382c6b6469d886e12640e38a888a8f30e46358adb17e6151c5d245cb99de172c01144ef87c6054c277861d9e3e104a277c40d081e0eb40a98cee80df053c207400d801a01bc1a5861d0d1e13bc77f806d04be128c25082fd0e1e053404c84d91d051a3e25c8e831e051876037834b06a6003430e811700f2021c045868f07562a1a347c15507b632c230ec00d130201bc1a5868f03da097c30e82fd05ee1c3c0a8831119de129a30ec2a30c3a3c0a347c00d130201bc1a58455097612f421d868f04c208d4253468f8122) (q (ReplayFast.packedGroup 6 0x2c145c8c127161d2e1e7088af89703350c5bcc12316092d7e3708e0b1d952d6674d89fc96af278c18389b0927f24fc4a5830d132124fe1848307127922864508309060e24fa59cc2710ae50b6e05582da964b0f3c317846b00420df254dc13905cd29ce02f8b5894df0f3c1be4a6b81f6035235bc2fd03320bda330c6610d6e29bc10d8a6a8d6f08741128b248cc32ce435b8a728ca719843294a839b6a2a6c55447278da606a43934a779d0a29dc541821916bd29de5ab821b14ed05a618481688fdf1fbc3ec882c95db2bb41c28cb296e707645b1cd6d0ade3ae25adccd11a1a332a36ec6dd1a092d6613a85c296af08741128b5a969f35b42b485871af52cf66268b3c969b12e45b94b4b8072028c6ae436f86de35546c14681803e0f842098681081929d623f8a7496532c6c11c82e29637008c0ae8f0895eb007c11e82a31b6e0bf41e5815d07552bce20b8df695e316cc75184af08992b6e0e38e9688d3132c2344abf820600741084aab89b20b72179c293045a0bca54fc1e517ad2a4e1158260880b01b4134433d867a10141d94a8d818e008a545c2d505b206745678104950308e417e4a7583ca121a503c3a318dd27a618684cb0e1f11e43878e3709bd09260cd82488e1f07e4387499d830605ec0c38b92933300cc01a803915190a2634a821f0511232626288c885db0c3414c82ec93270314064840e929b31fc22c8c2a91bf12dc6d348b180be01745e248a193260c344a64871813a012a3eecccb060635c23c7c78f182631a41098c368f1f1e3c1108217183d1e3e606821b18111b767448e4a8d87077c0f0892e8d731ae446e81df10fd1ae60f281e110e11ade10c8b288d2b00a434a46b5844a013a357cad302262e7a350c19905ea32ea2b1c17d02261ada144c56305111a6e0bf8b808d2b087c0234693843a11642754691804a01221c9c39308191a2e14c82ee8d03066c0af467b80be017458d4671803e0d5a146c26d0519196e36e81a90f1d193e0c881b48c8f073413c82088c8b2ea40448d428c2f3be40c88170832f032c0cb4611816a06d2304c109066f021c02c42b1878e0cdc1be4015856a0ac401a8014890f1a6c25484868c0322d43ee847f090622c44508351115517f61dd83d28bf308140f744e3898e138a158c2b1056a062407a45bd8b7a139a2f4c5b70bd117de1d4840c83cf079c6b645f181c2185a01ec03d1e12032c01145ef847e08d408b45ed831e057a2b9c0331b210fde0e8820c86cf0f0419583668253062c6a740919502371c2e24041814e012a018c09114f201040188693025200c44f4869282530ffc1a686a081231ae41fb8129012202342128691021a0234042803d036a1a2c54981a916b204445c943f7802e04a408680e701c6035c048808d084a193c1fb867b1ae6159c66b8d6f060e1a2a1fbcbb10d85070626785731add04a62fc804114ea1ad2020c129012202342128041007e00f41fb84c51be2173c66b85ed083235bc7478cb5188a2ecc5bc899904ee0fc473480bb0312044407981c11b2517b61fb81290a261a5434c86ae87ef04a435a86990d85059e0aa8ef6825302440468425007e00f400b816701ce0fdc20c8e8f188a2ecc64d8129180617bc2f68c788bdf106425886b487ef1abc0b3ca0702ce1a541fb86450d7217bc32d85f101ae349c57885e48be326742f7c03f007a12c418082dd053619c4183868087ef059c34a8091011a10941fb8091011a10947478085007a17c42fc8bb3022617ba2f8c0e10c210fde267803f188a00f45d98041196a0fc41fb864701ae023400b85f101c605840868bd3030602fc6a385250a6239040a445f1807a2ecc74780e10be2044c2fb45f1811a02142f7c1b51805059e048808d084a0f6c2078a8b0c123a3c2f885fd007a2ecc6f281670c0217ba2f8ce8f07b6103c503803d0be218446f28167176617e4300c113180517c674784cf008200fc01e8cb5188a2ecc1f883f7007e0f6c207808d007a005c2f88de502be180414d88df05b917c601e8bb301ae005c0718df502ce300c08985f08c130f6c06b86450d7218241498de295170244046842501ae106432283db083218241498de30d2129ee744885c94eb0fec76e4a07940e1ad45038a751dba29ec1fd8a0714ea024404684250d1602142fc81b503520b9c5f74a7b81220234212868b096e021435a86111bca17e40da8af294eb281c3484a3f993a323422c8c32940f281c28984190d01281e28986950a26281c25b8417081e050c20b84c309c217442bc8419096e28fc3e98608947f12dc18386098c1237d43384a078a26106432249e987f61aba4cec6810612196a4ccc03f007a31141578bb2929f12541d648df860212c243ac0e11dd91f4e14982ee8e1f0a6415843f789620abc1fb8cd48d6f02940d58d6300911a5620c86b68d23106435c467f852612ca33ac3f3002119ae14c83030561196614d8dde8caf136404784bd05b918e613e8e331cf918be2358c528787105c1e14625813e34a20fdc03703f5172e01b8eb08b8700d46a8459582fe3712008c1130b2a0e0c67885c30022000c6e145079d42237a234cde909b90fae5b48ad302222e7a193c2bd098104c623484c08217068418d408f89b211ba00dcf030c5d003600d83530262042c0478eff03da0034302416589b2333c19341318216) (ReplayFast.packedGroup 6 0x32c57c8185060206d457f805d019e0334083801d001e098c22b833b16122c4c1618203160208842128485092a2c4458583c50025080e0c280b904050b0e10d8b0284c70a246a4827701962be40c28301036a2bfc06680b9003e007413182d116160b0c110820316010b4600f8a6f161209dc0658af900ba041c0c281b515fe00dc131851b0b3e0cac2538485072d0b2e20783b2858700dc24284950aa22c02131c26316220f145378b08851309dc0658af9030a06d457f803700ba033c066810701062c341de83bb16122c2c19d82b084ef0064586426b890a08845804263801e1092110c2f9049506d65e981b48343119423684c0820f09ac00e81a10412088458481070342020405c800f055a0a7c1318457094a04c458980cf07c62bdc2138b11025214b42cc828907022c32131c1a104d6091600e820a844306840e7c01f188506d600e820881f3091407c4107834209ac05c801d036a0f3c1e883cb161a2c245888b0b039e08441568221020e2bdc1f98129048b33cc1b34107803a068413581cf0422032c06782d105962c1c31c810684430e0c55f8a66839f06d41e78b0907962c2c19583d116222c340d080810172007c00b845716260e041b485910a62073c1748f031b0604c40698af8839f06d422b83cb16160f4458883cf1612068413580b9003a003c1258b0104ea2c1c18f8d09055a366c57b41b5834209ac00b801d001e02640da824b160209d4583820b0442309a0dac26b002e068400f801d1e0606d4105813188c604c20dac01f05d2068413580b9001e033c1f180d315ee0ecc57c8b0b094e115c2358b0906de109c58841a195fe09bc581417987c6109a083c2751601010610c8040820304340da4093853e033c161408d801e0c72026c05f049e157a007c00f011a2c2200cc0a9015a0132007cb0d001e2bdc0c88afb033e2e1a007cb0d077a006457f8179161e024c57d80ad001e0fcc58881a103362c1c57c8e1904ee0abc02e85c3021a044c533838f066d003e586809315f6003c58381a1170d003e586809315f60ef4056801915fe09dc00780f588b22c4a049cb0d077a006457f8bcb031e06540c98a6715f22c4458380a907e61722046c0950bb5014e05580a7009b2f6457d401980320db453340198032024c026810d020e2c12026c04d0032064457d80a5033a2c1c1228093008e140c2b280530412191c0e28b0101ea2bf2029cbd30031013600c8093011a00a457e81c50416082426c82c90202303a00ccaf7048a021c04980190412013431782ad1612014c533811315f6063c0ca819315f238645888b0709e604a200cc08706d6073c00c8af6839f07140e68b01039e091457d818f03262be417f8b0705d62c0457e8b0304c6093c3eb44f38a4a14b429f859909e606e40e281cd15fa2c04117824f160513ce105862f08ae2c2458983c5070a0a2200cca67048a0294089804d038a073457e8b010052011c27d85030a46159400c8b0701eb1684581401982f2066400c8e1901e90916043836b04890db6043836b96f22c12122cb1314ce089458140f78a620522026c09304162c4c3178b0904120ab422b8179161e01346d18a67070a091458883c517a62bdc1f9828919e603da122c19f0342065457b824515f501365898093041203fc57b804d07e62c440d0819515f62f14122404d8126082407f8af716260ab4105845702f203dc2968cf10b3214045e28a67070a0134003836a857f2bf410f8b02820f0afc083428987e60db2122ca67014a2c1c0bc8093160609c41908225048a0ab42f184f2848b299c1128b07064209c40528ba915fa00a4144824d049e2c040e68cdf199209145848457092a37345854c458c8e017c5804a3b855a082200cc1cd1602071457e8019188a11ac1108a3b16113116010801914de2c241f98b1107a2339c2aa80b6988711ac5374c3b8b4a01225bccd4302722c3a083c209003a041a294c03f0592130419a80cf199e0f92101c2eb0291003e0c48035055e14a46af8d610a86003c10145298012002c294422395ee0b2c583422180be11ac58480391626026c1118a67016a2c3457d8b03077a09b4127822116f2157a111c46b16122c4c04d8029070a088c02585030aca2c0c145c26d049e0a2a564c0cd1591176e5d38b0e83030434089810382062bda090c26d049e176c6bf411d8316061c0c08af715f22bec08e812114cd163e2c785cd19be3324584845706da0e145894c3983421092613cb051a962bf21c6c38d161d30960bf82710b35305e02f82751abd2e6670f83bd077e2c245cc8b10981f0cd40114c0d960a0afc57b4b8788562c425bcc17d02f62bdc57c8b79032d2ce65878bc51b452afe587837f178a015a090cbdf00722c0c057821f0052012c27d8d4502422bfc13781bb03fa0ab41e883cb16222c2c716818b030e2e1c57b412197be2c0c057821f0052012c27d858f0772303422b83d107962c44585806106ce0fcc57b8b0f02422afc0cb82cb15f22c1c0c28b38981b36541e58b0a980f02d470f8a6717be087c0148bee97e70dd404580549477339c51d4bef8152012a5efc38317b32f2c5334bd3857e2c1219ec23d07ba0f2419e45cd85722c12009c0370a3617342cf8013072d2f3602f8ec2979704cc5824bc582722c125dac3bd16192e962048cfa973306541e684249727))) (q (ReplayFast.packedGroup 6 0x1601b801901de2bdc59c8a670106044c57d8e1f01ea13ec0028b711609001659c8a670032021400981b9000a008c07b832f161103d60208b3914ce03bc57b8083006e006404d80331a8a002c2cd80ed030634bc57c8b0105ea2b12005c05f00ba002c5808af916ee07f2041c037008203bc57b80190112003c02580830306062c57c8b11011a13ec6a28cf9055a0c6c6978220811b00640778af702fa2bec70f818b1622026c59c8a67009e2f7c0468b0881072c0c01b80ef15ee006404d808b1672299c019859b1abe34b470484fb0a86001402781ff06fe0d9422b837b1611012e0778af70032026c59c8a6700be017403f8b0115f22ddc2954045974e2c22020cb0300822ce45338045043e086407a8afd038a2bfa022c01901362ce4533803301de2bdc58381890106357c2a1859b09f6022c0258aff055e366410081a1161a115c02280f71a622c22025c0411672299c025802915fa041e0e2801902070224104404b808203bc57b8b0703122ce453380330032026c041859b09f60224009800f1a5a060457d8e1f1752012c57e408380320214009805f00c22c04585808315b62bf207ac01901122ce4533821904122bfa041c04101de2bdc5838b3914ce087c0418aff055e186a041cc4500832c1c0208aff01ea004c02f8b01039a01845858019010a3a5a025cb3914ce087c00c809b0106012a080c0f31a721a5207acb0d01de2bdc0c48b3914ce006404d808500262c0c58282b70582014c57e8029043e15cc041c3871625014e0e28c0e808303bc57b8b070312006404d8b3914ce01040418d9880830ab40778af7160e062400c809b01162ce45338b0f02262bec70f8b0304322e9c584838300a600040058d370081006600c8b09065e006458480f506ea00641e78b0881eb00640da8b0881df004c0078b93020903b61568013001e0434076810280fb0434009800f01de01f200cc0191619014e019859b1abe15cc6c284fb0a86001402780f103f9006600c8aff1672299c581821904de0ef4029838301ea13aa00cc28100310336011834503e10066586803f16062ce4533800f162608941c3809902020f3c584801907a20f2c1088b1116160ab40668c0d07e603e41b380030b32141407b4101962604042358b088203115c59c8a67070e2c0c029800f07a20f2c5888b0b1b2a1664282842b0d6a040457d40f787062fba026c1d1041500661e88b11007200641dc81c5039a2bf4580826d009a025c007811d019b062c0c68222811b2f94587407d820a2bda00bc2691a0d004e03e8b09002e2be400983c507822c445388b0a81070864581403785862c4a009c0131622003c70b403587a21552009cb0300a6005c57c801f003a004c02f806116022c2c13e83cb092a092c0ae83b28027004c57b810703162c1403e8b0907e602e42c98b651ac1005e0098af7002e2bfc01b82af160e0ab45818035011900de03e8b09176a2c0c029801315ee060c02e807d1612041c05c800f1ac20fcc70b8b10806b005c57f801315ee060c08380b9050609f45838b0105d600dc0a4401784ee050c0418017019a09e413f8b01006a2c1a066c0830489005e03e8b090026005c00e800f07720f1458882810422026414f80d507c633d201ac01315ee01740c180b9020e00d469f408380fa2c245da801300fa0a0413b846315ee060c02e8b09006a041c05c801f002e0074007808319e2061c0948b1107a2109c1f18621041101f61198a67045e115c10182ad00262bdc083801f01ee2bfc1578b07039e01f40c5818301da2c4457c83cd1ad62c0458181bf043207fc6a284fb0199073e0098af7040603dc57f82af160e08cc53381cf045e115c1568107001e0c7413d8b031602014c10c8bcc81ef08cc53381cf04060ab40098af7006a0074323820916262c0c580827f00a60894583818901ee38c41818565051908ce1c6801f17e5073e10182ad00262bdc58683bf1622073c57f82af19f22c1a117c01f14dd088617a8b008407004c57b8035020e007c10183b9079a0f1c5888b0b161a062c03080190a3614f4110837906fe17f2110c203079a2c440098af70772062c58680190172041c1e38b0b00c22c3c2e1810d06e61002101c01f06ea06d61c48b0e83430864020800503f903de07b8b02830f007451d40f780262bdc0c4805f006a041c00f8187161603dc57f82af079e080c6af83bb161903de1e780f715f2034406981a10369061e07b8af901a6034400f83c70442061c57f4221878e03dc57c801315ee062402f8035020e02e400f81bf055e080c2a9857f1abe08cc6bf830f090a0a1c5d28d2f1622151420d8cf11ccd080e2a185df16a903de05c801315ee06240a4801315ee062402f8035020e3524041803715fe0ee400f846b06f900de29b85810aae14cc2a181bf055e08bc0fe82871b5d004e5828b9100260a0457f803704fa2c040448b0301ee34bc156800f021103de10c8b8114cd00de00980cb15f20a0c583827d16020bac01b80b901ee15020dac01f06f9061e0d0837c819b013c1bf8374806f004c04480cb15f2005c0c381851622339c583401380262c1c007831d05762c12009c1b515fe00dc0658af900ba033408380b9003a0c040c282770512352400983b9079e0f441e5851b16122c44585859f1b060cac175826b072d004e1448d4904ee) (q (ReplayFast.packedGroup 6 0x38bc26c803b038a032402980b9066a36b4711810f06f604cc6cf8453072e00fc1408cf517122dfc5ce8b17174205ec00241338166350c0448e2f06f6043c066864509b200ec0e280c900a6022c0438dad1c460e3c140813302f204c2099cd4b017204c40698183170a2c645d58005176503360598d43011238bc0e281ab0166350c0448e2f0076071432280c909b20aec08780eb00a602e41568e2309820a0406983e3019a0b5c67a813301d605f44ce818b177904ce6a18cf5071e36b422b8d43010e0e2c24d85dd19fe09345a981331919033605986451a86022401d81c5019238bc26c80530982034c3228d43011238bc6a58dad038a126c73e80cc857719146a180891c5e13640e2803b00a6081e06381ab886a07c2099c133168a366c5a441339b922eec5fd8005180503361328d6481930a7c06640b3838a314c0d5838f038a00ec1608d9f068a0d3c727877703de032412f8adf01b604cc05982ba8267036c10384d907760b5c09981708777352c09f81931b7503261608d9f007601440d584d9068a1ddc064813305ae128400340c9838a00ec1608d9f08c60e5c01d81c50582367c1a287771c9e06ac1c783bb019204fa1ddc1c50076367c16083450eee07bc1c6cd4b05f21812160c1c51e3506ae0e2803b1e3607c407e8e4e821f0b041c78e230c8a350c156809b16ea0dec5d7838d03062ffc2e2810f0a4e14ec0d58ca5064231d21c6c38f1a96325a1bdc64509b2071401d82c900a6033c1c642c1838a00ec0f88453068a393c06982c10c8a350c04486211c5d0b060e2803b03e2393c06880d308a60dec1c782c10266325a160c1c5027e13041608f1a857707140f8813f08a60aec72782c101a613021bdc1c50076032c0664281866200ec0e28e9705022ea43bb837b069e367a1d9c18914e50e5e1a28e4f01a61882064c0c9071b38540f8437d8796005a118c1bf04e608c2105c08b010e10920c2c3890d8d060e0c2818302fa06245db4185841605ec0c28b8a84171a6c5be403f807e008c105820907c638521bdc3cb18a639bc1f1813086e70f2c4a7436f87c603521b6c3dd1bd5040e081805486d700ec54643698d86208a1b3c3171e061a8a193c777064d09b602f826d1abd0ce602f805b16610cde03a83b6863f0a7c6c042f184560bc218dc3030aee0b0a18ac0b500a90c3e1838e6085ff1e6c23c872885d70f2c1d542df85be11fc24189ce85bf209441642d18b8e393a166c767060e0c343b442c386061a2a15fc789060e1df215dc29f1c9d0a36770830a85131b6c0d4878484ff07645b541d3897212fc71981d284fb037401141ff835207fa13dc4cf122909e61cf868084ef11fc54f4271803a13ba135c2191c55098e04e869084a30094438424b80b619ea122c1c70c8108ce14f8ace845f02ac2ca4223853a3b9a110c47d10cd087e20c8a0a816702cc297406984a201a2108c331076a0d5a107c40919d1080e06f8826840309fc10741ff90ba35dc6f8403792421d8c01b892883fb34c41c8412987b621d201bc93319aa173c66b83e912320f6c47e8129006e3afa0ebc20503ad07ee14c84d683a3133c1838d7b1d12139a0e7c0d71e5507361a7800c837b017c69e41bb8482075a0dac317190906865ed8b9502262ab20c3c4291cc1060600784bb1bf505260cf84248253248447e88eb02430c1c6b7411d83ea36340f84107995a1262008c3bd002103de14f829d1c9d03d6149897281df0ce41ba40ed847a2bd44c08ef0811b145c46782f6810b03140b040838932099c1e58e7081031114007407d893e36e2033c3c91c49012e20c8a4c808f065c16b4045807e014a020c6af17d900de14d8018806b09047274033845a0bb2014c3090dc100666fa88bd04923c4a00bc23d0931004e01184450482003e1d18498801712f425a82d4800f0a0c7134005877e028c0a385391a92167c2868395000e019a001c0a50ce900060018001160609c4583826d160209bc57f808101de2bdc59c8a67000a2c2400584fb0b1e0fcc01a8b10801700645818005161200041388b0704de2bfc6038c26800b00041388b0704da2c041378aff0b9a337a000c01900022e64001cb39016e0062000c041000a2bfc00085cd1672299c69582be8003001457f80410002043458282b905bd0006000808d0a0615940778af703062be4020800515fe2c0c00182c5059a002c57e800f1602073400b400f8032026c145400b80320214009805280070064000808d09f6153c0778af703062be4020800515fe2c0c044800f1ad62c0461381bd02410006020800515fe00040778af70032026c59c8a67006634b400180290b862bf41568106800303bc57b80190136022459c8a67001e017c02e807f000200245808af9008e0bd427d8523062a03ca002cb3914ce003c0028afd0376006404d8089008200dc02284fb1a8a07f4156800b0a9e2c0c0908b0103fe03bc57b804b1ad607ec0c18af88017001457e81bb006e011427d8d4503fa010400c809b1672299c01980ed0016166a022c00515fa2ce45338029006e03bc57b80190136022c0238b0f02262bec70f80f70089001601b8019010a004c04180f509f600142a485431a6a166403e805f00c22c0456d8b0a80fb2ce4533801901de2bdc0898afb1c3e2c3c04d80331abe146403e8b1117ca2c241c18d5b01ed) (ReplayFast.packedGroup 6 0x2c13a82bb08f21f1a15dc00b04ea157c07f427580160624005847108fe03fc1a6885283a7002c13a8a7903a509d6262800b08e211fc40f882f060e2baa110c1891439085e4fc84791059074e42d847914a506765198479108d0626238847f109103fe11083c30442150c41d40ef8afe204a047c13b027e0fec02a40518832216a023c3db0981002e08d808f0016011c2508425033e03ba023c08f0016011c02880ff01df062432b8343040a118c08f4051811e002c02384a10936128c1fd809900a20e441b8834d075a37ac53c80ee83130dc4592846f1555011e08d84d905ce011c04841498e36326a08fc3c90a09002e44480910016081408f849b0b2503be0778a4a823f1ec450d849b07ba375408b40ef88fe2162048ca790121002e08d800b011e1364077811f02470b5409182dc81df002c04784d901de2d3449a839081df023c1b884c509c2173c2d480ef08c202440758504823f06245a640ef81de046e1808c0481df136414d808f001613145c782dd126a048c08f811b01fa13841c885cf06e216a419d83e501d62a740778c050a2e07d439c8bd480171284005808f07fe05242128087123a06261b8846e8293052400584631872136415d4149801630e4212819f1175041626c814905b9002e250800a812303bc6028307136a11fc40c400b89360ffc1738c9b192e0efc04784570016024414d81d305920b146278b9f190a017c13a8189164a0e446468dad08de2d041948b4a8123118c10284d9055a2c941c88dad1a860cd40298529168202d41b58b9f17da02445b4400b87fe0b9c64b8c9b09b2002c11984a315160a6c2158bed0cc60b4c0c88a7c801730cc26c84bb097a10fc00582d9032e06741658105082a14546088217109d0c466728a7f0e3504c61888130878f0c4c17c42d7860e26b2098c313013103be414847f13d5023e444808f053a0a7c1fc85130b2213ac6f5408f911212841fc84d905ae03bc0478513180a164418083db026224d2047c3f9078e023c102852f07920fbc1a3827c8a5f14bc2c88512878f11041e344d5883a10940cd8412878f12ec21f84d485af0fe4173840105ae0f1c2c88a9907b610ea26ac27d07dd0b5e173840119350aee17382d7033e0aea1fcc5770a26164424d8c0509aa0b7c183841707f208142c9877d1532163c1cf80228b270f742c74591843e11f4771458f807e10321fcc3f907fa0b7c60283070602144c20b849b0942136416a82dd0246163c67583dd0386204c23f899a8b1f105c26c80ef011e070c25d840d043d0fe6602830105be136417383f9008f0a6c02382f88b0307c4130457f88fa20721e3c1b117da0b7c393847f09060f1a2bbc29b05be30141fcc30707f11356421847f0906280a1fccb5708fa265a1aec4d5153903ae26c83d5097612fc04782dd06ba03ac1fc436f82a60dba2b9c3db04460d341a180230a0a10f4138456586020fa22afc847069a21422abc3e913d5154e0ec8266863715c466d40f98a9e1e7c2a789d1133e256c50b8a09120e284c18d8a0508523ca40ec81ab01f1153e0b4854f1db20fa44e6455180e605ca2a7c16907d2254a2a4c30d19ae354c2a48d1e838303c40e04549882e1524345431b8dba0c6c20b854982862b1a0b4c169128605a418689888a8b3b1416e454388f2285229fc40117d9038e4c980e28a7708b46e9453981aa008a210c0890841040608081748a6f1ebc298c1d9035507ee18181a91a3207ea297c7411bd503e607c89068a5b065c30b418b954a185a07cc1e9115102ce0c580bb016500c601880f88a5700c45f44527806239da029c03100a500fe018803e8a4b00c4690427d806209f2193c031064d0d9e018836685a300c416842038062080a083c031020d00d6018803481ef00c407b40678062019a28cc031104d01f6018807c800f00c4003451780622ca2282c0310c41140e0188b1a8a0300c46f642e380620b8a279c0310b7513be0188666803700c400d44eb80623a5a26bc0310ff911be018877688db00c42dc446b80623c0a232c0311e1110ee0188aa6884f00c472a441b80622f421e6c03119cd02660188098804700c401143c98062333a1e3c1a90e19099e0398266878711fc238883c877700c421b83a30932090401f8031074610dc24c824107660d2458d43b3806237ec0ae83a305ea041a1cbc23d1006005a0b3c16711790e361d1800f0d4210421abc031007e17dc011401380620d5c6fd815d00250dee26082c1806232b2080c6b302ed029e053810082c70bd40b142bb95920412140c1d91d49081e030805d170505ae181816b199506ae039826883070fb4073417d84820bf20bcc23d1bf20bec14d8cf882cb05940bc8a65090228620bcc47b08ea285a0b2c84110d611cc4364133897a12e425f8cfd08dd040e21d81c508a900ee181870e80070f0c5748cbd195e2ff40018bac800b00ec0e28005020601540448e2f08c607c409984d903de39940b28dc1053618120b2c03b038a00140818055011238bc23181f10266015c26c80f903de0c5473283490eee008c1b5862101a60e341fe813e82670d2c0b2410f996a33041c08cc681f30b240298528819b016c0308b1c819302ec1d940b387e603e2029c4c1007f0f8c1f08022800b071401d80b30c8a350c0448e2f09b203240298207019a02cc3228d430112))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc439d88c90ea1042608486090b1904262c681091a36064409f40fb81f61da207fc0ff02c900ee263803a80d302740344011814a00420b1c19902c5062e00f8270819b01740664189870a1a4a0a6c0ab1849052e68d818a82470c0c44740fb83521b5a077c4df0ba202462d98e5680d70c24644404587fe3272019c06b00660d34035803306a2048c022806b00660d4422b800505c2128c04882cb062e03ba048c06b008a00cc1a88091000a07c407d8d01023706642ea40fb823a07c412f8e78812301ac07d8045000a0b84019835108ae024416583170235024613082390121046e25180ef9906093462e8329062202bc61581b904de03ba07dc06b00660d441a682fe81df086c67b40918686006a035c091006603bc0228341069e3754039800501f6001418b82cb049a0dfc1708c831676028c035850f0a7a0f4c1de8c7f0712062207dc46b07ba083c0ce4091808a024407d80ef00660b4400f80050236025c04a831d0b8e13cc262814a8237024407d80450066001426280ef05a2046c2e3814b841a0b8416a8005062e11e44508c2b0436317208dc15105460bf42f784a681f70884048c04501de00cc04882d1003e09c477f8033008a0b442e384a1000a0b8407784a3041207cc20e811b062e06bc036809901f6350c32982d481f7052c07d81a28237007c279887d0325024625184a1008a03bc019814d023602420a6c09900da0474134411b800a053408d82f902660dc423543298c8e08240e2826085ab13842e78cd705a9064e00f81b502a20a8c1b382fd0326097c0b943118c821602122cd6d0f5e24f20adc15b048a104425f8248848b056c20941b5803e0b8c232823502ae02620d7c4a3035e09920cec2490d45062600282cb0369048e0c4819c808b00cc1948351048a048c022424586520d3c0194217842e07be238847f105d03be3d08033069e03ba091c123022e00cc19d8351068a09140f784cb09c217442bc85cf0a920bb4517822d062109160f78245134e3aac23f87ec868b0cec1a6803286770ca477f81d900660d3c002895d1d4a2422194c123022e0242188cab3048903be3c48ed901dd0bfe3d3847f0e550b7e18483e885970014408847f127d09163eb847f111907be002874f12c5048e01982cb02461c7c23f87488247048c23f81ef19a217442b4879d0ec107be002877082470c443988eab0e4103be0028f2f12d903960a884f302ea0bf40b880d500da39d42134033806603bc072803305fd039601980ef00660392077c00d01fd00ce01980ef03de0914194833b05be3b64091433b8b8e0d2c00d4329806600142a741ef806603bc0f782d786a61e520f7c03303dd091601980ef048a0d4c0068794848b00cc002854f022e07be3cc847f0e51048e002895708fe048a019c033090603bc00281ef001a3bfc2e3834b05c20914347833b000a07cc01183c903b209f416b86a302ba13842e885cf0ad2335c7598f110f5e201a122c03303de03bc1a58eff048a297c194433b8e4e10040d88bec8653001417082651cca07fe4418ad1070a322a0f7c47d03dd00ce01980ef1dfe07641a9800d03fe00cc00684830623001439142d782ae29aa0ffcea50eb100ce01982d68293252c37f81ff127900ce08b847d090600cc0a442d7800a11f43b8847d040900ce6688d0d00650b2626284e481df03bc77f81d9000a0b5c6f884830ba215a416442d78fe63a9440242d590221392164c9510f5e2402144c03f02b2104a077c0ef03df07bc0a440ef88fe11f441b40338fc621a401980ee840b3b643c641ef9db20b7a0a4c0051012120c4ab413d8ad21e72091c005100211f4404411f88a60a22038c071076d0416277817681ef10d4740832f1a1503ae091893503f9002e1a5800a81b708b41798e5f0915033e14d8e0e818f0e94018c4170725002e21a811e800b00c40058351000a002c018834f008b287c23c8842800b036c005803109b23bfc002843506a203dc1738e1515160ffc102804500a6031c067841d07d6052206dc0310016128c26c8eff000a128416482d509de036c168800b006203dc0758e1481b7036c09e40eb8062002c1a284a11dfe0d441a780f703de2a4408183e50936128c1d68117062204142088143098a37c460285d10b9e15e42d480eb05ae27b447a898f05e6225a188cc391daa1042002c38b000a3a0216ac00b00620b2e1a8834f0f410b26018800b06a210d426c834f01ee0e24740820500a6286a144c3e7098100c6018800b001a039417f421f9e3e0f720a0c07704c904fe5698b69022a2fb2072c48308ee1cca059c141062a04fa018c00b09b210d4144800b001a3bfc10f80310802136415686a906aa37f46818057065e03947408e15056e0b246468c9315a62da45cf8513070a02ca018c43509b200c4144c34b1a16081408f4031886a136476783551bfa0ff41978e81000a38540db8031056e050210fc00b1dfe10d426c800d06a60d241fe8d0b08de08140028053083a3854294821f03620c44601872709060a2210fc4d900160d4c1fe8eff086a0d246858005040a008c063800d027a087c162c08b012a06ca10fc00b1dfe0d2426c84351a160814237835307fa001402983750386087c28942bb86ba3a4a13ac20b066d074e01f84148017074c0058275057611e41628a5307d20c047498a58858b) (q (ReplayFast.packedGroup 6 0x392443e8423193e10ac0038bf086d703bc1a681ef002a056c1b540ef81de0f4e24d801481df0b8407785d10b660c5c6448ea711410b362b4857905990dd611b8e5086d722e44648912866f2a641ab415b8746281c0ad8e1682030dac080825f09320f2c53142cd9ae6073c3e9428d87ca13ca0f7c01509360f4c1668471002a0dd40f787c107460ecc1a08337011221f42358311051907be16681ef08e211f476c895887a70b3423e854f002a0f4c1ba4393872606021e9c47109360d343da43938afa0e4a1d2c34707b6004a166c3d3002a0e943af82cd14d20764777876e859b0e9416683e90f750e9600a837507a60ecc16683a51d8212ec57943eb847a0a321e9c37507a600541f58747075600521f5c8c907561d7a1f2c24105c50f4e3c48ed90ed90f0e464875a874b003c1d2823b007d0ece1d18017072e12ec1d943ab87b60e967008df686eb0e440ec83751d4a1daa1bac8d711e20c241ba439186760e443d341bb854206ea1d0c7bd02421e021c9c5eb1da50e463ac8a750e550e2e21e850486eb0fa448541bb888a06ea0ebc44103ad08fe221823e83e7110c0f94371868e14e2071c0e30d310dae00b837d07550d9e43f89e911190d7650e8a7512110d161ed850486773bfc14e432d89d6163a14ec32d06a20a7422a8b6f1b4212f425a8a1b03160bca196c00d053b0bfc5b787a106a2131426e85d70b6e1e543d587a91d3e1e8a0ebc29d03ad0ca60cf8ac68623090428140e588d6135c1e4802307da0392182c54505f10bfe5b78032810708ec04142f38a02014a159c25717ee1b8214cc4cb05320aca16ac1f913790b2e081820c821712dc141810a848b0d94122410b9daa042c2074231885e11720c0c2c3056a332a0bdc22b0301051e14c83031c7102fe0bd80bf028e14d411842b58456050c0c042af83521e4a146c2f70d6e0c7213cc279061a0c244c54279926e0c1c4a2427182aa0f841d48412848b10bc22d85b1089508565768387042a2b8a11fc23f03e5084e56e8ca70706328a0ffc41914ad07ce1d0849883cf1b3420741e398020e0c5fc41db9896086460e41a3957a2b9456583c516f506460c88aac83271fa453c87de832330b41c18c3082d7321c5d082af186905960ff8ad519320e0c648413f8b061372091c29b04f211ba018c3a500622e32048c153004501162648606802b011400a8773008a00540198977099213742e885b312de259c1a9898508a207640d58507110100560228123002a0d4c0b2876c802b064c02280150066137c2e8813f022e04340c885790ad2024446e887f127a3bac17981e7045a02f46d880d9060a05aa0c9c123008a005401981930346137c2e8856901c213140d58ce103b223744bd8e030489068e26f85d10b66395c4b641918b66395c4a54123808a06444ae876b12c20d2c091814302aa251446b828d126d0646022803312be1324670896281df07cc26e4045834603bc0c88037099600cc26e85d10ad217642c585cf0ae215e4022889d0f3a20c20d1c0ef0322068c08b81e30f55068e0778191034600dc0ed81170f9200cc464874c83b7132c01984dd0ba215a42bc85cf0ae217642c58044834703bc4fd80ef0322227401988c9006d064607781910346076c0f1c3530f6d076e0778191006e00cc26584dd0ba215a43e480fb0e69068e0c880ef0f55064607784cb006613742e88569032214dc01b419181de0644265803309ba173c66b8ef3144d064607789dd03560a0401b4099880a02620a4c2d100190216070808504f903be76c80ef0f12068c1a98786810b0a8411c82fd0d6e0212077c149001a03ba0b5cdb30a390526077834f029103be07780330322278a0a4c9d301df0824077412387b6187456340ef8066005407080ef0322155c49f81171c0627c2077c0ef13b1005600a81230ee60054091803712de082400a8123101a29d44c241238246005401984cb09ba17442b480370f5e1cd40f287b70f920d4c3d5412383b6052401984cb09ba17642c585cf0ae217442bc8569002a00dc0f180458f5e00cc0b580450f3a048a0b5c7e702d620820f1c11703b7005401b8149002a00cc26584dd0ba215a429b85cf0ae2212c1848044829300540a489fb041227920a4c015106200cc26584dd0ba215a401b80fb83ca1eba00ac015029200cc17281b101f62fc20c9c7510ee2064c3914149829200541048165839a25720a4c033002a076c0f18149006603bc46e414994ea0524453897b060205944b141e389be17442d98e571011076e00a803303b6252c104894683b71ffc46a8193886207945b3404589961ebc27a821319b500560228193006609c400a40c199d20f7200ac1b105ca00540ec81db1dde03020edc01503b2132c26e85d10ad21ebc3aa40159dfe06c417282cb05aa0054060ce5b0a7d00560d882e50a7e132c26e85d10ad21ebc0ed81e30522173c2b885d70b6e196c17f843303f2123422f82b501820cb41f885f500290bfe148865b1aea3af216ac1b105ca1c9c29f42cb85ca10043c581090db109c60c9803305ca3274110c35107fd01160c9803304120b94022420986a200320dcc403193906be2758dd483273b640c981a38f1a00cc077419d8fb21fbc0f08872832700cc17281930e1227ac0a580f0832700cc0c8c4cb19c103c60788ba282cb11b42f0413f8066) (ReplayFast.packedGroup 6 0xbb415a8d68835b076417f41a381b61db43d087b10f121ee400a839307761df206dc7b9000a137c26285cf19ae036c20b84e7057e1ee400281a30e8a06b41e187b2835b036c14d87b9098a001426f85cf19ae105c273830105f2101c70a8b8d0f69036e0d687b70f621ee400284df0ba216fc2bc81a30e8a06f43be80db0eb506f63d087b908460c043db800509be173c66b85d10b7e068c14d82f71c1e08ac54287b51e4e13643d9834f01ed06b63d887a10f720e8c6fb84bb07c212641c6842306220afa063c0c709c5068e0d687b30f72068c3ad41ad8f621e843dc800509be173c66b81bd0f6e06b43da84350692171c01f8504837b10dc007823b007e37fa0d6c7b9000a137c2e885bf0866108c24483011c1a0afa0d1ca750e59067676582ab052e0a1c2c5854d1afa2b841144185830a1f3a0c6c17918bd06260e6897e830b06140b489c9146a056c5304185946a05a44e48117148e29840bbc15508da0d1c17e8239003505a649881771ada15bc0b4417793fe0c1c0bb8db10afa05a20bbc1d902ee08ac127826111a105de4ff830706462d3c2c385791b6208ac0ec87cf146a099c3f08a6506a6291a0b4c9ff0bd6048452b415f860e04b6039812d0b0e15a42bc8d731d9a1f4a096c85d034a15440d5814304fd04ae19e8c5e8203078c080838507022a8a080cbf5070e2a82075c221080103a653d812081c7038c48140b1850e02c2071c0e3141a00343cb40e7860e11c418c40e3941e29d441c40c9800a232205bc4d900160a6c6e040b183be13346d48aee815f29b45988383166901be53883dc80c70cc41758331079612441d68455093607140578351001a0cc41b983cb075a126c031806f05c62b1c20b8351016230143d640b182d2228412c8477151d02be198837307960eb424d82e300de0d5417080af016e327461980b118c902de1c78653102102c610d8810815f321462e8c2b190632240c2838f04de02bc63f8acd077a0622037c06309220cc41e583ad09360dcc05b80b1075a01bc17388de81630f2c248833106e60eb424d8063016e0ac41718ac706a20ca41058555001a100402c80b0816f1154198846f05c607641d680b7158e011c20b85f10986144c3b2878309d21e4a05bc35500de12dc075406f881e082c2aa87a102e60b3c03c406386620dcc031826507960eb424d849108aa102c22582b114e2050c17181d900de0d4400680e319a62a440af85ed010e015405880b7042a1cac0d68999055a198410c8a8307ce016c1e2809f019208bc5b181bc816f068c16c40b1855a070c0d1854680df0d5424f806f01621e840828176816304b44c9810101cd01be24f849b03fa0ffc058812b01d202dc037807c81630ffc08287a080c70cc41e583ad0922115420580d10896130c538837305c607640318343013602c40c68351033a10120decc05060e29e447a419d833a0b3c3d0419d833a2d8c510419d944213842e88559102a067472688aa831b124422a833107960eb424d82b114e2050c1b982e303b21214006807b19a609344cc818d035a108c10e418d831a068e0d189cd14f227420d1c3070ef1063610a818d07ce17040ff800509c22d8c2e885d70ad216dc1538815095e0a5410c845d03460d8c0de81da83ff07fc0028b630b1226da225c33107960eb424884550816034424d84da888707b401143e78f261e0c5b5876483c7078c554436f883207421a1c07900ee07b419b40e38802038a064c10d055a0fb453b8343189603245cd4343800a07fc23d879e844b2a0c53b86610056142c312421d8ff620cc5b588228433087410c8ae504362ac210cc225043230fa10ecc711586087461142d98eae35643bc40d1898233b406884ea835b06b416c8225043a308216ccac104362aba08cc1190fde23e40ef889a837f06e424d80328373126c00a84d9093600540dc82d903160f6c11184eb037d0b660dc8442848f0b9c123849b002a14b41b783ef08020d0c237850508c60b621b7c3e71939091e07082e707da32720dcc49b048e0f6c00a844b048e126c00a836f097a146410181b90ae61002123c247085a3ad2123c247068e1414003444b868e1412123c49b088e12fc0038e3b0792375408b824703ea075a221c90d14ea2112220cdf9097a005a1f5c23d03e60b8c235828307d510fe0f482930ced0ace14382b2885f0e1c1c08ad6884f144417c4425813a3a442a0417782ee05d40c78610853b0d4c14e4423800a0c62139c23903ad06fe70e832c837b06fc13981bc882b38d447782f687f310641fc441187462a1a202c34f06a22422201c4d91dfe17e407b43f9899e2e342f48e9e842b085455a43df86a60cea1d8c3db0ab507160e28c5286df0f6c111835c86d70d34041433f867e0ec2122c1e904890ca60cb8329042d0916239824486bb0d1c26b41b5826206d211fcdf7001e37ec105819b0a55085e1ed81e6837303f41b7419d93c2003c4e9412982b6045a08cc4470339040608c82d2810703840948875068612ec1ef83c90202020a08ec35d1085001e0f78007088e03be039811d0355001e003847f08e2111c00a849b042e3b64405400786d608fc17081ef002a03bc0ad800703720f961a3828c847f111c17081ef002a03bc0ad849b000e322414681f51826008411f820d093a13bc634878f17e20c843f740079932))) (q (ReplayFast.packedGroup 6 0x2ee04d80c0809f00a437886fb009e0d4c37b404f81761bec02786f90de606fc36a404f806e10c437d80150dde39642e885cf0b7e335c02740bb817611c424d86f881771bec26f85d90b16173c66b86ef01761bb4754842910b902ee378809b0de902b61ed8dfc81530a6c18240a3837e0e42050c891060e227a04dc029068e026c1ed8353069a004c094836d04ea0f741d1839b073e083c61c8464813f1ae43f587d503d2202204dc09f076e026c05180730142101c26a40a387a2026a050c413097e2a0401f409f813e0e7c04d84090142340427540a184c208e4011409f81360e7c1cd801d1872140a04dc3b307ba37ac0144089842610bc650838515b1021e04f80a117cd01e621b801703da2bd41d4802280cf07e4012404f859200b424483011c1a1bb2024c07302ea099a021c4c7027e1172016c307084500ae0c28259129a3222012cc3300560e24012402b804a0cbc52f402580562f6c0128c33026a026a013c2f5156d0096556819100862d74013802d185e30b41e08025186202a461d402b811230cc61a8be50092013c01581911cca2c9a027cc35005a30bc5f28c2d07820cac02785a3186202b42fe404f8b3a00b41ca8c2e80930dfc0168c2f17ca30b41e0803900c2010c5ae8025010e0e3c6188aad015a009c024804f09f614cc29183cd185605fc0a68c17183614ac0cd819f17822e5405e81450ac61f74079402d805a00ac593402d866230cc0218b5d004a0ed40168aad004e028c1bf8c310152012427e851f00ce0d6c1fd80d9017602f406d40678796028c04383b500f2171c275802500862d740168aad004e0dfc61880a9009213ec03b83311ce20eb454c815300cd028e04383b500ee0cc41aa8209042100b6043802d1865019e2428bc10086021c0b88067046e306c6de83cd185501a623582fc805730cc0158087005b0e3c02a402b80862d740158025155a01a4618802d155902760558d9c80d3098c04e8dbe8087010c014404f955a009427f8653009d0166097805880cb1c5438c84710e2d010e1f68c32804b30c40218bdb021a06c4012804317b60434043816d16ba019455681110c9e2e52032c5af004900b61c38c36804b2c9c043810d1a862ab40128c1f014630dc329838717de13f4284802d00d201946048c1b049a362206dc11d1729010e0218aad021a026e0438d428087010c0d28c33022a2d740d080c3021a060a044c42b1861021e1058c310116021c0448c35077e10ac5ed80b508362ab45938c1f01b630c404d85a504d6094208ec1971781036e61980db01162e9a06dcc31185a0e0461b40b182063c6a014c16901b602c408e812b045a1f741438028816302c4479402982d20ab4014801510ad04ae0588029006d02c606d8169055a00a400a811d0162279a06dc0db023a0934014811702d20ab400a89b2805304ac0b482ad023a093406d8029025205ec51e8007148105ee06d81cd025500a60958169005205a408e89e1135e0c0c268884f050e3b5a014c1bd02d204744c6881700523a24769416982d2036c095811d049a25ac094893902f60c1c40281c911b105ee4a381698302036c095811d049a04a40bd800515ce26cc0e68857148a067423a822d02d2126c524417b8256036c0e680db02560474126812903c2036c095811d049a04a40ff89b313ce2b9c48d829303d235647908619028605ec52441ff81b604ac08e824d0252137c46485cf11c623cc66b830f08523aa20f0c9e31362293c522419d823a279c52281e105650606427819d1482278408e8181122506760028a408163292405888568303077c143816709ba34942558ecb0ada152c2ae82270452095c12e8b55004a10920b3c28703be17442ec85590ad2067412e412b823a210c510890903be059c4ae80050255059e08e89d310860a1c50d80db0f3a290c6cb856d13420c042ae81551e5a0bea095c9d31436047406d88c904de28742e885d9067615a42c581d9055635b406b82bb1341047606d818102ce07fc5108a1b0442047474983011d82105c6fa812b18dd04760ff89a10302059c0ff826f023a1742137c4df144105d60ba822b1bb904762b48a21121235b40ec833b023908860ff8a1b13a628840c0816701b600544ae8485099613742e885cf0af215c40c689a106060a6466582c30cd602fc234418d82aa08f40c641ff83fe060210ec4df061e0c1c2e881a50af215440a182f11ca10866149853118cd07fe06d8187839a03ba0b3c0db030e28840e68a45030e279c0b380db1442246c0ff815f136507fe5108a4101b605547018e930aa2035c18081a5064a161c2b482ab03ca215a0b3c187148228844f380db12e207fc0aa8e030aa2035c0d2891b1c7a15a42c38325060217840b381ab097e12e4151839f0a4907fe0c3897101b628844f389b3123607f6181812c830f036c019818713c2274c0f1c07307460eda0c3c033000a036c0c3895d03c6287419d8981121207644d087af1486210c181856704360c6a0f1c18708fe210a0c3c00501b6073400386ba830322fc06d88b9115604a44438895060e06040f1887b000a061a0f1c2ad072600520c0c8bf098a036c45c88ab0252221c44a830709ce17942bc81db10f6060400a41db800a3b020e1c5e5034a0b320d1c1ed05e5036e06d81a30f6607bc3dc41bd89a20c3427285e50af2) (q (ReplayFast.packedGroup 6 0xc31e40a381f601740308bc91cd60bd4060409382b6018402d8093092a2cfa049c15b0482008c2b482a901ae0fbc08a80a306e20334093849701260b92051c15b0482008c0a880a3015f036c003860a8147036c2b482a70af200140bb88c90c2900460a3834d022a03b42e7815b00b6017c0c58b2d049600440a88181051a0af41bd401182b6016c030805f16660e742b480fb0552035c1f78ba706a60d34009824b002205840cc818f165e2c7c1908b2a8023017c02d824b1d8a2c5419c8b35165a15a4154815700222c7c0d980b5026e02bc53681110145004602f805b165a00441f9841f166d004602d805f00222a6c536418b82b6036c02e806100be0ed45e1849918ae39ac216843d05822f84306837902a2032c2638c551ace2e5c2598abb07e2004208ac34708d503b60a385d90b1615a40ad818b14d2056c1d980fb01da08f40ec82ab054e035c1478df91bbe1adc1808325034a381c08a418b82b615a406d85cf19ae1a940c6839103b20a9c1478ddf06020b22076ca6903b20a9c147835301e603b20a3c57902b6062c34f81470cde0ecc358417b8af203ec02e805f02f5062e319855901f6016c02f864304aa189a0bdce050c75056e0c586ab02b6036c019817a8317056c06d8033031605ee6eb8dd882b705ec0ad818b80ba017c07d80db002a04742e885791c0a19e404d86c082f7036c07d801502b6017402f811d0ba215e4702867905361b24019833b0d82183c0aa8e930316045c5e782bd0345056e06d80331bae056c306817b0d4e036c00a84d90066018402d805f1dfe128c0d4829b032a0cfc62c8b4704be376a0d4c0db0066018402f8d4118b222c476a8062832b10d477f80db002a1364019806100be0a6c19a8053043e071c62c417b81b600540ca84a9095e05ec2e8857902ee06861a9802882ef03ec02f8d1302ed0656030805f091d05de339809b0d79056e030805f1d39052e06d84cb099219720a3cc3d0c8504a63258c3d0ce5046e33683530cdd03ee08d81290d0a03ec31f412983b2180c06d81cd0675046e06d81290d1200cc0a3811b0d09051e68786bf1bb104a630180db00ba017c08d8685006218b431f8eaf0cd20634341411b82ea180a07dc1e50c4503c627c8d7a81b7184c36280f10c6e03ec33e818d0da2036c2c385bf1bb200a410486ca81b7036c33280fb0cfa3a4c180868d057634742fd80e1005103ee32880f10c6e017402f8eaf03b206ac35640f18d8a017402f865101e219f475781df0c5103c612681290d59036e32880db0c6e03c433e80290d5a05dc36240f18d1a07f435640db8d1a036c33e8303039218a206dc24d022e1ab40ad86c4818332045f5832118c102fe0b98ac7032a085a041c03103de00540418485000e030443c8601099613742e885cf0af215c405f80db082e2ec445740db8062001c06088790c02132c26e85cf19ae341444940bf8996224c4428b5b0cd60b0c76f80bf028d03060328007002a111c3388d8f018213ac1cb811b088103060328007088e00546c7867109d60b0424c822b14f227544d18b5b12bd020e003895d19a217444ae890901b6210a032ca7900ca001c4ea4065800e00540f7802900ca06744b081ef002a00a4003803105be22b404189550e2501960f78029000e0054018806508e203ec0608937110a020c172814b01e21c02060ce590b9e335c09040658052001c00a81ef0062019406080fb92be22b44d180830606398c38940c180ca132426e85cf19ae00a4003801503de00c40df88b31352259404181fb018101960148007002a07bc01884470c02020c07d81bf135225940fd806481f706fc51240c7888e07d2018c029034200c407d8005019204742e885cf0b7e335c0d488f707560f6c01b80c7037e23ea0d4c0fb019200c447840fb806203ec003898b0062001c47881e916c500c607d8031000a001c6f887e50b9e268c66b82791add00c626284dd0b9e335c2e885bf1192068407d8029037e1f9447088e511d20eac1ed8031006d068607d81ef0192067e3aa87e50ea503ee0cf81ef019203ea0cfc029049a045c0ce819f000a11c401481bf000e28b20cfc24d0052232408b819d1e223b0418083e5121906761ed827108d600620cdc19103e1065e6c6826883230084222823b0321029605280ab15950646175849883070abc36f418183e6046c171417f8e0629e4382417b800a13720bcc4cb0ad6174c3d781ad09b905d6104802882e30f7c01440a3809e1b6c006871101f229d4051416d874613546fb40a38dd205b437280a31b961b9a051c6e902da1b9437180a3000a06fc0f740a38dc61ba4027816d0dca121c0ec80a302da1b9437486e3000e136412386d282db1b8c10486d282d30f6c6f08df502aa05a41988f1f02f23c620b4ce03025105360d480e8817702ec10f409d82fe02720a2c29f0b0904fe00e8288826b04d441a4079853601e4076412b8996384c18481d9025504d63f88841106e0d4c09a872901f223243ed84c50432204c51c8ce1107d04d60028801000e03e414082fe82570bfc27a411d800a137a08ac51502c103e607c899b1406026c50840f9920a0ba44e78307142e03e4262800517ae3b2427a81d90456093c13088a4802f10dc00b84eb07d62bd207dc75901361d7a079c07914d1036e2b480fa81831c4c3838ef30df9) (ReplayFast.packedGroup 6 0x45c6ea8341017502162ec858b0ba215e442e8d7b05b6344a03bc5650cb101b63e2806d00520d4c3d2406d8ebe1efc53a872e80d30ab40f7820480bb15244c840598612336c27b86ce80330f6c00c405780da196414d81311bf20df40a882c08013015c07c800900b2020a02dc0e102090166004811d0b9e335c13d80e280af003416b8028802f171c00b80028013284c483800901362812004c0571152016407c81e9133e35b42b48587001204d202cc00d0f3d015e50289d10136267c3cf815f120d0156150817c80a7016c0b240419146062201ec31700c61a72015c10b00c5009e0008015023a0cec2e881d900d1002e2b48d6d0eb1000e058800b03b2000400a831704b20b84644802500063172005c00105c200542e38eff08aa083421c831714de00aa001c21b00790006000841d00060b4415183e302ba09240f340038002107404d83d1083a02b466c84d48003000422a80670016000c07b84d9001a0b84012801503b2009c01e865304360c545f1403d901e1fec3268832804f327c02d86970ca6026c39540038002019c0058cdd00060054013803d06960b841fe8a3f030900f622a846508d6110c0698ccc804f000c72488ce8007019c00083dd0536014c001834b06660cd416382bd001a0ff40db80b30081000e189829b08aa171c221803d004e0bf40a880d3019603141938e7300aa01740018033027603ac64e402788aa110c14d85c704be009c00683b71a060f24163832701aa02141f6804180ae06c402040538536019c000845507ba171c17b800d04be0edc02787a48017171c005820d05361052005c5c70016386c32382f705c60cbc099400b8b8e014c00580b7039a1ee2027cefd065900f60ae81d2800312d421c800100b210d425d84bd05ee08d401e804d009e0be4168815d0152032c34b82e102d61dd201ec059097a000417b8235086a10e425a84bb009a00f4027c0150a2e02a201ec5c7030a0de401e851705ba1a5c170804f18821e7a02cc4bd0002024c17c40018112392404a808b060212ec1ee840d079e01dc00681b3011a000434b879f042a043c1fe8059024a04e40474001811a00142f983fd07be0d4c000408d8802108c34b8183180501de1e784bb081a392404584350b8e0d3c168808d030a1a5c229826104d2009c03b814506a20ffc64d8cb5198e0ae40b7408d88a60cea044c4bd086a0232034c56900d21d62043c5d10ad201a66b6877a80bb01540d98068808b026c05d83dd0732092420f400388420b1429381b3078e109a000c34b03da00040a083c908de110c13e8e1501fa0354629816305a5000615681ed049a0174174829b00520d2c1e4841d0886385417380b901fa03740da8c5314de04341a8835301aa0ee424e82c500aa050403b81631332089409a884d0202022410a80050e6a021c0258003008a2e6c0008c2880bb07643e28005098a017447b802d11c9024e0a88148809f0b84027405380a610d426c829b098200a404e83c903da09ca029c175075e027477f81ed086a024c08e85d10ad235b426c82a7051e014c3bf409d80ce100a049c02906a210d401483df09b200141a580f7068a3c4420e8cc7193e0adc08f40018002172a043c001045d01fe00084ec80eb000428d406988ce04ec008406786a200a2030c05b0ca501060208011000a3272027c04f0309017e269824480bb13742e885691ada1dfa02dc05700b604bc64e405b80aa015c08680b517e231a47328b4316da016c312850d09e20274644805d17463724156887c80bb049464e405b98d22d0c12682531c8e3624609404f92f2019c42f40118e16004438e404381ae0122008c01102fe026c38c401382aa045c1388437114601a2008c6e9009e0c1c1498b5f0dd61c6409686de8013267c34389d0800702940438b208003036c00085d1023a036c00085d10005000600080db023a000406d800382961382000c0030002051c31580db006217fc104864a8007000c000815b0bfe0634324400382f600060048001028e15e400183530251000e00080110af230f400140118af230f406d8569054e1ebc25784ab0caa046c0028ce3025100260008579187a19b2001c1e50c3d00062ac805b00be03b4000800303b2096c3184003800203b406d855900b6017c19d86a717ba18c2000c0ed028e00041a981f48003051c1a38569028e036c07685b302b6016c00884af0522010c12083c900120d4c049834d000a004c0018001054a113435e400382b6010c1208353079201740308003076a2d441528bbe8013056c021824100460a44004807f00ba018406b80df018a030c15580751a9a359c1da8bb9040e2a5c5e38113014d01d60ad82410046031424a80cc80870a4425780db00ea028c1da824b018a008c1ef80430125028e0ad805d00c2017c5e18499018a0b02049c0a301b501d603a83b50125028e003865e8127018402f8c0b054a2d8203ac05b00be2c8c15280008087036c002815b0376075c0fb80430c19004606d81470b9e335c2eb85b70af2056c1a98011079209040dd81f700ea00140eb860d098e08c40bb407581f6036c0038ed30cbd00460a385690552035c1a9811501da056c1f780110482024c1da80a300060dc409382e68007056c1208023076a0d3406d8e6b05ea054406580751ace02bc045800507160ddc07d80610416)))) (q (q (ReplayFast.packedGroup 6 0x23c2020c041000e1f9453c89a28083010401f801509be173c66b85d10b7e001c014805b00de076c0268417019e37ac3d281b9009501be0038029002a016c26f85d10b660c0473d806f1a1e07641c8808182aa007a037c01f1bc21eaa02dc05b060201bc73d405b83b6105c1ee404d87d2289a020c03f0062020c32c8301063100fe0028082800f001c0208031007e0134002848703b2016c0d5809b0f8501c61a380e480b7022c0034041800e04742e885b3000a395c0268a75007e2154003811d0ba215a40268031000a16cc2bc803f090e016c00f8dcb008213643e6405b805601c201fc007009a00fc08e85d1000a0764578403f8062098401880070052016c534823b093600fc00f407b8746007a038c1e51041013603d8071000e00c4042809b0102126c01fc123007e37ec6fb823f02da334c69184b5012e013416e408580f61d7a040c23b010101ee038802900b7016c0184071800e04742e885b3006e001472b4047881a007a021cac7003d01061a3846f008e1122018c043008200c43f2873e8083010c01880410e79010e0148031037e01c40418005008616cc72b879080e301ec018804100e2221203dc031010600140208071110e0eac00f40718062020c0028071149e21ca038c447090a020c08e80430ad20a4c6b68277010a0462020c44700620104014801f033a01c43a14041822e0102038c34d074901060638391013600c43a3403d96de00f4009c0130081018600f87cb14aa27f4497807b00e235bc20c89870bca0a4436e85690af2069471e80d7153a271c03082ee80fb098411b809880e301ec52a8d6f0bd6162c2f28579125e0c940d28071138e01841854071803e01c41898155042e291203dc30116b20c244c380719d26007a035c09b003d011e216804680cb03c41854061938e15a40e78d7280af047400140438ba20474041402b9ada35cc0ec8042803b00ac00e89ea805700a4104878a803b23d44f7878b0062020c44b811d0ba215a401589ed003a35b44c7823d00ae0992015c9ef010604742e885b3000a343c47a801d83ca20a2006c85f00ca216a001c02907a601a4001829d002a0d4c6c4897f05c2003a001c06900060034170849b002e0b2c00e802b00c101a6041805d80d627ac035894b099613842e78069005201c438480e1003e05a402e4071821a0b94200810880d73b6453c897480b3063400f404f80d21dc2015c009001a00ac23b847b0e6d00ae5b781d900120614002848310163a943fc401d9022301439b400f80ce003c00e85c7150e018c00780ad0056103c00e81d50b8e040c66e800903320a0c006831d00f600940298005030a116423d8b3d032500ae00e8b6f0b8e2a1c00780ad19da1024680802a803b003c056801d09d60d5c024c3d109a9007600780ad086e01242068b6f081e034426d800f003a02b4024840d086e013c5b7840f01a20164065810b05a501660e28b6e80932dbc548800f015a012400e8c53007610dc031810b04660c5a024c41302b2082c03e400f886e2dbc1a483a3001e071c01f80231bf637dc09f815d0a5601c4544403b876603ca010c1730486099200fc04900da007c01080150076093402088b68077012400f8021116e00ec035801f004200540368981059e0754170849b1276206c62982d5004900ee035808900b2022400f8021002a1fd424d88db0076249a044c01f004200544a4882b093627a44f9406b8092007c010801500da01044624059803e01645eb8ec900bf0764549405980420ba418b805f00b2007c23c880700420ba418b805f00b2007c23c8049002a01b44308293059e05e4115857b1a250166024801f004229644be812b05c2218c02c821b00d5017e00f802107a5012600f80830043007c024803100da05d4024802100be08b400f800513e23b24492405f80420124126848500da045c02f404980da0224046804900bf26ec0e689a480930234036805f0042121400f811d0ba215a40478d6d03b206ac19d8048811f02340368925039a2432046c021003e022e262800519c1022602f8021090a00040444045808a3752044c29b003e04742e78cd70ba216fc0108e0f000a13140448ce114b102260368021090a022420e8a2b00e60f741db4089803e01b40df802880bf0084242806d00be045c445405f9132007c08e85cf19ae230475440218052008402f80890116007c03680311132001445788a706020f92045c11700d9022602f8021003e022444c80c911ed022600f806d00be06fc01080891116039c4634089803e00c402fc08b0042007c08e805f0111022e104806c811317442b488c513e226ec4928aef1ada0a4c042405f80da082452d806d0412007c52583e906020f94515402180da00a402f80890042016c04589f480b701cc1a683751ca6016c2008073032e0d72045c06d137e057c01b4021869a0d1c010408980be022c0448a2e8117275c00f811d0b9e335c4d28121144502260c8823d0b01017e0ba806c8093007c036803309be39145eb85d101ae07642bc80491455010621b8040803f28c400f89c113ee0c1c036805f119604b4495405f9256007c4e089f7060e0724432401f948201b40e68a5d003e28e4465892b09360614528805f069a002200fc06d0112045c0e6801f004301cc0cb808a803f045c010801f035d022e07283588113) (q (ReplayFast.packedGroup 6 0xfe20c8012804f14ec002401f808e007c013804b00f90096012800a8057011401582a68037009408b80290102000c0268055007e006a012c059004900261af800880bf0d84004405d8902002202dc3650011007e207801e809b104c00f404b829e007a01fc3a9003d00c600f8031000a01140f1800a80631214126800b00520084006400b8016068402d400b80b601b404d800100b600a4033806900160d34004848103ca03d2015c04503d20122013c3a7003d00960148021804e01cc010819700e100860138073004a0014000802b006e0084018403b82a6007a018c06300a600c40194037800a008402980370bca09ea01bc34d001201cc2d9801f07b60d1c05f846f02a610ec72b847300ed00c66b785e718c616d2010c0730062014418380e9024206942f28579004100c614981ab03b219da015c431006a013c00e84cf083200c4031802b0bca2e3403b80370a6235b201bc0730ace19fc1ea801f068e02fc1118090805715a42bc802a806335bc74c85e70456154c3ae4027804e00c40318045007a0064020804d08323ca402f8e988063009c01e80450082013420c830905221b740e0805d034a00440aa8d14804f0114020804b007a00641838121038603a2012c3530412016a002c03f00d600ec0188025060e018401d80270062045c0128307006200dc0e4800480c304b401b400180020182042c00106d1020e00084928023000400840798002028203bc001030901be0008a9480d3000439b406780021e0a031c00104b101760008a3080b700043d64057800218d2029c001137101460008922809f00044ca404d800225a2024c00111690116000890e80830004514403f800228da01ec00113bd00ee00087d0806b000447f4033800223b2018c001140100b6000889e804f000446940258002272a00cc0011355005e0008890802b00044a040138002230a007c00110bd00360008876801700043b24007800220ca002c00110dd000e1ed801e8003003c000800311c6009c08e85cf19ae23cc09089108007001c10480028003001c00182090002001c00181cd067607645eb800f14f226b2000c001000a11e400380150006073419d81c505c2009400783170002228462e821b1911001e001800701de004a003c017001a003c00a8001000e002c00c89c3125a0a4c1868b5f13f100660058017001a003c00080071a4a27a42e8813d11cd002e006800b001e0054000800711ba24f404f898308f22f5a00bc00d0016003c00a8001000e0d9c466400d801600c4001400b8006002c0068437039a228c24c801900c5003608e85d10ad20004006802d0065003608e8005001e00340004013807e003e005800f00062604009400f802e003c00a800103ea0b8401a8e350f1d00d600b800f05c207d400a8001006a12fc25c83f70f1d00d617b82010f1d005e001800b047a3944534818d0335003e001829b0016003c120801f0bc20c040ed8417066d003e14d800301020bf2001c00b001e00ec01e8391000601e400b4003806a00f41c881d90006019c01d403d834200ee01d800700821e3408e85cf19ae001c1d0403b800e013a01ac0070ec2002c007819f00761d7a013c0150002236447189e9122d003e013800f000e1d82013c171004e01ac005807b0d39009e007875880330c04211400f8052003c0038749001e07d41c8834d00ae17442b4801501fe001c00081df15de006404d8ee3083a306200cc347069a00241bc89c3182a0d944da400f8016003c208801e801f003c000802703be00a41a880038006021c08e400f805201ac1c88575001e0014005801506a200241bc80350762362400c81ca806b01ac3d2400f85c2002c00a803d00060e445488035001e25fa013c1a1002a000401384790e95009e1c88745002a002c548857506a20024001837915720ec46c481070033018c15e8052802b126c005c01902ea005408e85d10032009c024833b03b215d4014800b0ef601143d24049809200a2013c1a1004d01261a98018808b0f6c10f804906d90066003801900821e0400387e50f19010600387a701361efa019c00711362bbc47c4019802a01040198045000e0a6c00c4045802a0a6c0224019805200645154033809a01a40048041000e00cc02d803f0052007c02889b507b627141fc81f10446270a02dc03f03560102028c069023a173c66b85d10af215a4003802b11f2048448f404d8082001c019803f069a278c10e89b08083005408b811d000e00cc000800d0fca23e408c8bd6801b001c446800d11cd00fe00389a70fca2762006c5d10ad2001c0b38aef13210006020800d007e007c01d8000807f00340358041001a00fc3954041800e1cc40038051105a007c6f885cf19ae003400384b11a0a0c047498808801b001c020881d001a173c66b885b024220b2006c007023a3354006805c808301040ba804d00b6000c08e85d10ad21c946b681d907bd016e0ba872c809b01040ba8725009a2dcc17f404d89be17442b48d6d03b20d3c19d40418fe6010410487208083001c3fb403f8026045a01ec34f000500c600a8003069e00f2003c0070062010401f804d03de0e44002811d03b217442d98d0f13aa01dc4ee404d805200fc041804b8536006400f403f808200a4003804b037e00fc2cb89da809707bc003804107220764002898b17ae) (ReplayFast.packedGroup 4 0xf5c03f85610515002600d804f0526007400380010832061c01681e9054e15b42b385a70b5212b4227400780160024003800d001e057c014834d003a016c03b804d0041003e00580070052008424d80290016001c0108041001e0dac008803d029a0032007c07700b60102006c00b00360054006802900a601dc007805a802b002c00d804f000e002400a80831e5207640d58018801b002c00d804f000e00a40008019006e002c00d8029009a0062003c0010016006c004800d03d2001c02780390052014c02d807701063ca400a80190006088c1a3804b06ba008c101840100760c7a01cc029001f0d3400c40078012000400681e91ada159c66b82930052003c0068039001200040f480f500ba001a01cc009000207a4014834d007a00be0148d6d0ace335c149800f860e2dac5af8143001e00ae26784e7082e010a006c00b003600240008079005a005c0068012804f074403284170286010a006c293007200a4074836f02423a640a681a7015617942b485791ada35cc3e9802b005e02f41a680d900be14841364009801200c400640098016006c0198035060e00a4028800100720114074836f1ade0d3405581a7050a179402d805f001201d42df80770b3e01341ca8026809b1294023404b80061412023c00300f6135403d8003008d))) (q (ReplayFast.packedGroup 2 0xf4002c00b003600140188009000e00d4028803300de048420c85e50bce15e42d683f51a2500160028009805212740234005801200a40028021000210c400d8007001a014c00b8085010619dc22785ab07e900361838293086200a421f8057002600fc33b84cf004e03a474c85bd03ca07740f580ab07b2) (q (ReplayFast.packedGroup 1 0xc1c00184cf00120764130801f0456105c6bc400d800a0124005800d000a0112006c01b000e001400081e9005e0062004cd590b6a050c2f3802a800f) (ReplayFast.packedGroup 0 0xb005208240058029001a00840188025000e001400080190082))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22093 : (runProg 6 (evenMask 217) (s22093,get4 s22093 0) p22093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h48 h63 h64 h66 h69 h84 h90 h98 h107 h119 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u34 := (R u98 Z1712 98)
  have u110 := (R u46 Z2348 46)
  have u112 := (R u48 Z2454 48)
  have u55 := (R u119 Z2825 119)
  have u56 := (R u120 Z2878 120)
  have u116 := (R u128 (R u120 (R u119 Z2909 119) 120) 128)
  have u104 := (R u128 (R u120 (R u119 Z2912 119) 120) 128)
  have u88 := (R u128 (R u120 (R u119 Z2913 119) 120) 128)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u45 := (R u62 (R u48 (R u46 Z2351 46) 48) 62)
  have u42 := (R u62 (R u48 (R u46 Z2360 46) 48) 62)
  have u38 := (R u62 (R u48 (R u46 Z2362 46) 48) 62)
  have u14 := (R u62 (R u48 (R u46 Z2364 46) 48) 62)
  have good : Claims4 f s22093 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5090 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z942,(R (R Z5648 u96 96) u124 124),Z942,Z942⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R Z7481 u104 104) u116 116),(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,(R Z4062 u14 14)⟩,⟨⟨(R u7 Z316 7),Z5218,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z6745,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z2682,(R Z7735 u28 28),Z2682,Z2682⟩,(R (R Z4434 u96 96) u107 107)⟩,⟨⟨Z531,(R (R Z5353 u42 42) u90 90),Z531,Z531⟩,⟨Z1553,Z6889,Z1553,Z1553⟩,Z3355,(R Z4815 u38 38)⟩,⟨⟨(R u7 Z714 7),(R (R Z5486 u45 45) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1824,Z7179,Z1824,Z1824⟩,Z3611,(R Z4973 u14 14)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5111 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z983,(R (R (R Z5715 u38 38) u42 42) u124 124),Z983,Z983⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z7579 u88 88),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,(R (R Z4138 u84 84) u96 96)⟩,⟨⟨(R u7 Z337 7),(R Z5247 u38 38),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1279 121),Z6786,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u120 (R u119 Z2857 119) 120),(R Z7777 u104 104),(R u120 (R u119 Z2857 119) 120),(R u120 (R u119 Z2857 119) 120)⟩,(R (R Z4518 u38 38) u107 107)⟩,⟨⟨Z579,(R (R Z5386 u90 90) u107 107),Z579,Z579⟩,⟨Z1614,(R Z6944 u116 116),Z1614,Z1614⟩,Z3415,(R (R (R Z4905 u14 14) u84 84) u90 90)⟩,⟨⟨(R u71 Z751 71),(R (R Z5532 u38 38) u42 42),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1903,(R Z7254 u28 28),Z1903,Z1903⟩,Z3689,(R (R (R Z5002 u14 14) u38 38) u42 42)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5136 u84 84) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1067,(R (R (R Z5766 u42 42) u45 45) u124 124),Z1067,Z1067⟩,⟨(R u121 Z2548 121),(R (R Z7623 u44 44) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4266 u90 90)⟩,⟨⟨(R u1 Z402 1),(R (R Z5277 u45 45) u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1376,(R Z6830 u88 88),Z1376,Z1376⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7843 u44 44) u104 104),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4635 u45 45)⟩,⟨⟨Z596,(R Z5429 u124 124),Z596,Z596⟩,⟨(R u98 Z1739 98),(R (R Z6997 u28 28) u44 44),(R u98 Z1739 98),(R u98 Z1739 98)⟩,Z3500,(R Z4925 u14 14)⟩,⟨⟨(R u1 Z825 1),(R (R Z5564 u45 45) u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1990 7),(R Z7322 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3805,(R (R Z5031 u14 14) u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5166 u45 45) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R Z5830 u45 45) u124 124),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨(R u119 Z2651 119),(R (R Z7691 u28 28) u88 88),(R u119 Z2651 119),(R u119 Z2651 119)⟩,Z4350⟩,⟨⟨Z479,(R (R Z5329 u38 38) u90 90),Z479,Z479⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R Z6865 u44 44),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4756 u84 84)⟩,⟨⟨(R Z647 u69 69),(R (R Z5456 u38 38) u45 45),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1770,Z7112,Z1770,Z1770⟩,Z3546,(R (R Z4946 u14 14) u90 90)⟩,⟨⟨Z877,(R (R (R Z5609 u42 42) u45 45) u96 96),Z877,Z877⟩,⟨(R u121 Z2126 121),Z7428,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3880,(R (R Z5065 u45 45) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5096 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z964 u84 84),(R (R Z5670 u42 42) u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2336,(R Z7491 u28 28),Z2336,Z2336⟩,(R (R Z4086 u14 14) u107 107)⟩,⟨⟨(R u71 Z321 71),(R Z5226 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1203,(R Z6753 u88 88),Z1203,Z1203⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R Z7739 u28 28) u116 116),(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,(R Z4455 u96 96)⟩,⟨⟨(R Z544 u107 107),(R (R (R Z5363 u38 38) u42 42) u90 90),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u63 Z1560 63),Z6894,(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z3373,(R Z4832 u96 96)⟩,⟨⟨(R u7 Z722 7),(R Z5509 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u98 Z1846 98),(R Z7192 u28 28),(R u98 Z1846 98),(R u98 Z1846 98)⟩,Z3616,(R (R (R Z4981 u14 14) u42 42) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5118 u84 84) u96 96) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z996 u28 28),(R (R (R Z5723 u38 38) u107 107) u124 124),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u48 (R u46 Z2458 46) 48),(R (R Z7586 u88 88) u116 116),(R u48 (R u46 Z2458 46) 48),(R u48 (R u46 Z2458 46) 48)⟩,(R (R Z4183 u84 84) u124 124)⟩,⟨⟨(R u7 Z341 7),(R Z5256 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z6791 u116 116),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2939 57),(R Z7794 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4535 u38 38)⟩,⟨⟨Z584,(R (R Z5393 u45 45) u90 90),Z584,Z584⟩,⟨Z1659,(R Z6969 u116 116),Z1659,Z1659⟩,Z3427,(R (R Z4909 u14 14) u84 84)⟩,⟨⟨(R u48 Z777 48),(R Z5537 u38 38),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1914,(R Z7273 u104 104),Z1914,Z1914⟩,Z3716,(R (R Z5007 u14 14) u38 38)⟩⟩,⟨⟨⟨Z163,(R (R Z5143 u38 38) u84 84),Z163,Z163⟩,⟨(R Z1074 u69 69),(R (R Z5784 u42 42) u124 124),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R (R (R Z2581 u34 34) u54 54) u58 58),(R Z7630 u116 116),(R (R (R Z2581 u34 34) u54 54) u58 58),(R (R (R Z2581 u34 34) u54 54) u58 58)⟩,(R (R Z4283 u45 45) u90 90)⟩,⟨⟨(R u65 Z422 65),(R Z5288 u45 45),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1381,(R Z6836 u88 88),Z1381,Z1381⟩,(R u57 Z3021 57),Z4679⟩,⟨⟨(R Z625 u45 45),(R (R Z5435 u45 45) u96 96),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u98 Z1744 98),(R Z7031 u44 44),(R u98 Z1744 98),(R u98 Z1744 98)⟩,Z3506,(R Z4931 u14 14)⟩,⟨⟨(R u65 Z845 65),(R Z5579 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2018 71),(R Z7356 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3833,(R Z5043 u14 14)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z5179 u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),Z6716,(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨(R u119 Z2657 119),(R (R (R Z7695 u28 28) u88 88) u116 116),(R u119 Z2657 119),(R u119 Z2657 119)⟩,(R Z4371 u96 96)⟩,⟨⟨(R (R Z491 u66 66) u90 90),(R Z5335 u90 90),(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,⟨Z1447,(R Z6872 u116 116),Z1447,Z1447⟩,(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R Z4766 u84 84) u124 124)⟩,⟨⟨Z680,(R (R Z5462 u38 38) u124 124),Z680,Z680⟩,⟨Z1788,(R (R Z7133 u28 28) u44 44),Z1788,Z1788⟩,Z3564,(R (R Z4953 u14 14) u96 96)⟩,⟨⟨Z882,(R (R (R Z5617 u45 45) u96 96) u107 107),Z882,Z882⟩,⟨Z2166,(R Z7446 u28 28),Z2166,Z2166⟩,Z3884,(R (R Z5071 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5102 u84 84) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z969,(R Z5681 u45 45),Z969,Z969⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z7527 u28 28) u44 44),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,(R (R Z4114 u14 14) u124 124)⟩,⟨⟨(R u71 Z329 71),(R Z5233 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1239 57),(R Z6760 u44 44),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u119 Z2757 119),(R (R Z7752 u28 28) u116 116),(R u119 Z2757 119),(R u119 Z2757 119)⟩,(R Z4474 u42 42)⟩,⟨⟨Z548,(R (R (R Z5373 u42 42) u90 90) u107 107),Z548,Z548⟩,⟨Z1590,Z6898,Z1590,Z1590⟩,Z3382,(R Z4847 u124 124)⟩,⟨⟨(R u71 Z736 71),(R Z5515 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z7198 u44 44),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,Z3644,(R (R Z4987 u14 14) u96 96)⟩⟩,⟨⟨⟨Z88,(R (R Z5123 u84 84) u96 96),Z88,Z88⟩,⟨Z1046,(R (R (R Z5730 u38 38) u45 45) u124 124),Z1046,Z1046⟩,⟨(R u57 Z2512 57),(R (R Z7592 u28 28) u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4211 u38 38)⟩,⟨⟨(R u71 Z361 71),(R Z5262 u38 38),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1363 u28 28),Z6811,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2947 57),(R (R Z7823 u44 44) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4559 u42 42) u45 45)⟩,⟨⟨Z588,(R (R Z5410 u90 90) u124 124),Z588,Z588⟩,⟨(R u98 (R u65 Z1692 65) 98),Z6975,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,Z3443,(R (R Z4915 u14 14) u84 84)⟩,⟨⟨(R (R Z807 u96 96) u112 112),(R Z5545 u42 42),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨(R Z1922 u69 69),(R (R Z7285 u104 104) u116 116),(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z3775,(R (R (R Z5013 u14 14) u42 42) u45 45)⟩⟩,⟨⟨⟨Z185,(R (R Z5151 u42 42) u84 84),Z185,Z185⟩,⟨Z1079,(R (R (R Z5794 u45 45) u107 107) u124 124),Z1079,Z1079⟩,⟨(R (R (R Z2586 u34 34) u54 54) u58 58),(R Z7649 u28 28),(R (R (R Z2586 u34 34) u54 54) u58 58),(R (R (R Z2586 u34 34) u54 54) u58 58)⟩,(R (R Z4307 u90 90) u124 124)⟩,⟨⟨(R u65 Z430 65),(R Z5305 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1387,(R (R Z6843 u28 28) u104 104),Z1387,Z1387⟩,(R u63 (R u57 Z3031 57) 63),(R Z4715 u124 124)⟩,⟨⟨Z631,(R Z5444 u42 42),Z631,Z631⟩,⟨(R u98 Z1752 98),Z7062,(R u98 Z1752 98),(R u98 Z1752 98)⟩,Z3519,(R (R Z4937 u14 14) u90 90)⟩,⟨⟨(R u65 Z853 65),(R (R Z5596 u96 96) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u119 (R u71 Z2023 71) 119),Z7367,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,Z3859,(R (R Z5052 u14 14) u124 124)⟩⟩,⟨⟨⟨Z289,(R Z5193 u90 90),Z289,Z289⟩,⟨(R u7 Z1137 7),(R Z6726 u104 104),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2668,(R (R Z7716 u88 88) u116 116),Z2668,Z2668⟩,(R Z4386 u107 107)⟩,⟨⟨Z503,(R (R (R Z5341 u38 38) u90 90) u96 96),Z503,Z503⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6878 u44 44),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z3323,(R (R Z4788 u38 38) u90 90)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5471 u42 42) u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1794,(R Z7154 u44 44),Z1794,Z1794⟩,Z3572,(R Z4960 u14 14)⟩,⟨⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R (R Z5626 u45 45) u96 96),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨Z2204,(R (R Z7451 u28 28) u116 116),Z2204,Z2204⟩,Z3994,(R (R Z5076 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5106 u84 84) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z976,(R Z5700 u124 124),Z976,Z976⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z7564 u116 116),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,(R Z4130 u84 84)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z5239 u45 45) u96 96),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u57 Z1248 57),(R Z6774 u104 104),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R (R Z7761 u28 28) u104 104) u116 116),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4495⟩,⟨⟨Z574,(R (R Z5378 u42 42) u90 90),Z574,Z574⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z6913 u44 44),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,Z3388,(R (R Z4857 u38 38) u124 124)⟩,⟨⟨(R u71 Z745 71),(R Z5524 u45 45),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1898,(R (R Z7238 u28 28) u88 88),Z1898,Z1898⟩,Z3651,(R Z4996 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5129 u84 84) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1054,(R (R Z5755 u42 42) u107 107),Z1054,Z1054⟩,⟨(R u121 Z2541 121),(R Z7601 u44 44),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4258 u90 90)⟩,⟨⟨Z387,(R (R Z5269 u42 42) u45 45),Z387,Z387⟩,⟨Z1372,(R Z6816 u116 116),Z1372,Z1372⟩,⟨(R u121 Z2957 121),(R Z7830 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4614 u107 107) u124 124)⟩,⟨⟨Z592,(R Z5421 u42 42),Z592,Z592⟩,⟨(R u65 Z1700 65),(R (R Z6990 u88 88) u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z3449,(R (R Z4921 u14 14) u90 90)⟩,⟨⟨Z811,(R (R Z5557 u107 107) u124 124),Z811,Z811⟩,⟨Z1977,Z7301,Z1977,Z1977⟩,Z3784,(R (R (R Z5019 u14 14) u42 42) u124 124)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R (R Z5157 u45 45) u84 84) u107 107),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5823 u45 45),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2623,(R Z7676 u116 116),Z2623,Z2623⟩,Z4322⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z5317 u42 42) u90 90),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1391,(R Z6851 u104 104),Z1391,Z1391⟩,(R u121 Z3059 121),(R (R Z4738 u14 14) u96 96)⟩,⟨⟨Z638,Z5449,Z638,Z638⟩,⟨(R u98 (R Z1762 u66 66) 98),Z7079,(R u98 (R Z1762 u66 66) 98),(R u98 (R Z1762 u66 66) 98)⟩,Z3528,(R (R (R Z4941 u14 14) u38 38) u90 90)⟩,⟨⟨Z864,(R (R Z5602 u38 38) u96 96),Z864,Z864⟩,⟨(R u57 Z2099 57),(R Z7412 u88 88),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3864,(R (R Z5060 u84 84) u96 96)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z5211 u38 38),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u71 Z1167 71),(R Z6737 u88 88),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2675,(R (R Z7727 u44 44) u88 88),Z2675,Z2675⟩,Z4407⟩,⟨⟨Z519,(R (R Z5346 u90 90) u96 96),Z519,Z519⟩,⟨(R (R Z1496 u94 94) u125 125),Z6885,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z3341,(R Z4794 u90 90)⟩,⟨⟨Z705,(R (R Z5479 u107 107) u124 124),Z705,Z705⟩,⟨(R Z1815 u107 107),(R Z7167 u44 44),(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z3591,(R Z4967 u14 14)⟩,⟨⟨Z926,(R Z5638 u96 96),Z926,Z926⟩,⟨(R Z2213 u44 44),(R Z7472 u116 116),(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R Z4042 u124 124),(R (R Z5083 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5091 u38 38) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z943,(R Z5657 u38 38),Z943,Z943⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z7483 u44 44),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,(R (R Z4071 u14 14) u96 96)⟩,⟨⟨(R u7 Z317 7),(R Z5222 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R Z6746 u116 116),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z2686,(R (R Z7736 u28 28) u104 104),Z2686,Z2686⟩,(R (R Z4439 u45 45) u96 96)⟩,⟨⟨Z540,(R (R Z5354 u90 90) u107 107),Z540,Z540⟩,⟨Z1554,(R Z6890 u88 88),Z1554,Z1554⟩,Z3357,(R Z4817 u107 107)⟩,⟨⟨(R u7 Z716 7),Z5494,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1825,Z7182,Z1825,Z1825⟩,Z3613,(R (R Z4977 u14 14) u124 124)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R (R Z5113 u84 84) u124 124),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z986,(R (R (R Z5717 u38 38) u45 45) u107 107),Z986,Z986⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7581 u88 88),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,(R (R Z4139 u84 84) u96 96)⟩,⟨⟨(R u7 Z338 7),(R Z5248 u42 42),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1280 121),(R Z6788 u104 104),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u120 (R u119 Z2858 119) 120),(R Z7780 u116 116),(R u120 (R u119 Z2858 119) 120),(R u120 (R u119 Z2858 119) 120)⟩,(R (R Z4522 u38 38) u45 45)⟩,⟨⟨Z580,(R (R (R Z5388 u90 90) u107 107) u124 124),Z580,Z580⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6947,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z3422,(R (R Z4906 u14 14) u84 84)⟩,⟨⟨Z754,(R (R Z5533 u38 38) u107 107),Z754,Z754⟩,⟨Z1905,(R (R Z7255 u28 28) u116 116),Z1905,Z1905⟩,Z3690,(R (R (R Z5003 u14 14) u38 38) u107 107)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5138 u38 38) u42 42) u84 84),Z141,Z141⟩,⟨(R Z1070 u69 69),(R Z5775 u42 42),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u121 Z2550 121),(R (R Z7625 u104 104) u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R (R Z4275 u42 42) u90 90)⟩,⟨⟨(R u65 Z415 65),(R (R Z5283 u107 107) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1377,(R Z6832 u88 88),Z1377,Z1377⟩,⟨Z3018,(R (R (R Z7844 u44 44) u104 104) u116 116),Z3018,Z3018⟩,(R (R Z4642 u45 45) u124 124)⟩,⟨⟨Z599,(R Z5431 u96 96),Z599,Z599⟩,⟨(R u98 Z1740 98),(R (R Z6999 u28 28) u116 116),(R u98 Z1740 98),(R u98 Z1740 98)⟩,Z3501,(R (R Z4926 u14 14) u38 38)⟩,⟨⟨(R u1 Z827 1),Z5572,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1992 7),Z7337,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3806,(R (R Z5032 u14 14) u45 45)⟩⟩,⟨⟨⟨Z247,(R (R Z5167 u45 45) u84 84),Z247,Z247⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R Z5833 u45 45) u124 124),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u119 Z2652 119),(R (R (R Z7692 u28 28) u88 88) u104 104),(R u119 Z2652 119),(R u119 Z2652 119)⟩,(R Z4362 u124 124)⟩,⟨⟨(R (R Z487 u66 66) u90 90),(R (R Z5330 u42 42) u90 90),(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),Z6866,(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R Z4758 u42 42) u84 84)⟩,⟨⟨(R Z649 u69 69),(R Z5458 u38 38),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1771,(R (R Z7126 u88 88) u116 116),Z1771,Z1771⟩,Z3547,(R (R Z4948 u14 14) u90 90)⟩,⟨⟨Z878,(R (R Z5611 u42 42) u96 96),Z878,Z878⟩,⟨(R u121 Z2128 121),(R (R Z7434 u28 28) u88 88),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3881,(R Z5067 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5097 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z966 u84 84),(R (R Z5672 u45 45) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2339,Z7506,Z2339,Z2339⟩,(R Z4099 u14 14)⟩,⟨⟨(R u71 Z322 71),(R Z5227 u45 45),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1205 u56 56),(R Z6754 u28 28),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R Z7749 u28 28) u104 104),(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩,(R (R Z4462 u96 96) u124 124)⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5364 u38 38) u90 90) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u63 Z1562 63),Z6895,(R u63 Z1562 63),(R u63 Z1562 63)⟩,Z3375,(R (R Z4836 u96 96) u124 124)⟩,⟨⟨(R u7 Z723 7),(R (R Z5510 u38 38) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u98 Z1848 98),Z7193,(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z3619,(R (R (R Z4982 u14 14) u96 96) u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5119 u45 45) u84 84) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,(R (R Z5726 u38 38) u45 45),Z1023,Z1023⟩,⟨(R u48 Z2463 48),(R Z7588 u28 28),(R u48 Z2463 48),(R u48 Z2463 48)⟩,(R Z4191 u90 90)⟩,⟨⟨(R u7 Z342 7),(R (R Z5258 u38 38) u42 42),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6806,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2941 57),(R Z7818 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4539 u38 38)⟩,⟨⟨Z585,(R (R (R Z5395 u45 45) u90 90) u124 124),Z585,Z585⟩,⟨(R u1 Z1672 1),(R Z6971 u88 88),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z3428,(R (R (R Z4910 u14 14) u38 38) u84 84)⟩,⟨⟨(R Z779 u14 14),(R (R Z5540 u38 38) u124 124),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1919 u69 69),(R Z7279 u44 44),(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z3718,(R (R Z5008 u14 14) u38 38)⟩⟩,⟨⟨⟨Z164,(R (R Z5144 u38 38) u84 84),Z164,Z164⟩,⟨(R Z1075 u69 69),(R (R Z5790 u45 45) u107 107),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z7641 u88 88) u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,(R Z4291 u90 90)⟩,⟨⟨(R u65 Z424 65),(R (R Z5290 u45 45) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1384,(R (R Z6837 u88 88) u116 116),Z1384,Z1384⟩,(R u57 Z3022 57),(R Z4687 u124 124)⟩,⟨⟨Z626,(R Z5437 u96 96),Z626,Z626⟩,⟨(R u98 Z1746 98),(R (R Z7032 u44 44) u116 116),(R u98 Z1746 98),(R u98 Z1746 98)⟩,Z3512,(R Z4932 u14 14)⟩,⟨⟨(R u65 Z847 65),(R Z5582 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u119 (R u71 Z2019 71) 119),(R (R Z7358 u28 28) u44 44),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,Z3837,(R (R Z5045 u14 14) u124 124)⟩⟩,⟨⟨⟨(R (R Z271 u14 14) u38 38),(R (R Z5181 u84 84) u124 124),(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨Z1129,Z6718,Z1129,Z1129⟩,⟨(R u119 Z2658 119),(R (R Z7701 u44 44) u88 88),(R u119 Z2658 119),(R u119 Z2658 119)⟩,Z4374⟩,⟨⟨Z493,(R Z5336 u90 90),Z493,Z493⟩,⟨Z1461,(R (R Z6874 u44 44) u104 104),Z1461,Z1461⟩,Z3318,(R Z4782 u124 124)⟩,⟨⟨Z683,(R (R Z5465 u42 42) u45 45),Z683,Z683⟩,⟨Z1789,(R Z7134 u28 28),Z1789,Z1789⟩,Z3566,(R (R Z4955 u14 14) u38 38)⟩,⟨⟨Z884,(R (R Z5619 u96 96) u107 107),Z884,Z884⟩,⟨(R u98 Z2171 98),(R Z7447 u28 28),(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3886,(R (R Z5073 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5103 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z971,(R (R Z5685 u45 45) u124 124),Z971,Z971⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z7529 u28 28) u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,(R (R Z4115 u14 14) u124 124)⟩,⟨⟨(R u71 Z330 71),(R (R Z5236 u38 38) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1242 57),Z6761,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u119 Z2758 119),(R (R Z7755 u28 28) u44 44),(R u119 Z2758 119),(R u119 Z2758 119)⟩,(R Z4478 u107 107)⟩,⟨⟨Z551,(R (R (R Z5374 u42 42) u45 45) u90 90),Z551,Z551⟩,⟨Z1591,(R Z6899 u116 116),Z1591,Z1591⟩,Z3384,(R (R Z4850 u38 38) u107 107)⟩,⟨⟨(R u71 Z739 71),(R Z5516 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1871,Z7199,Z1871,Z1871⟩,Z3645,(R (R (R Z4989 u14 14) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5125 u84 84) u96 96) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,(R Z5738 u38 38),Z1049,Z1049⟩,⟨(R u57 Z2518 57),(R (R Z7593 u28 28) u44 44),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4215 u42 42)⟩,⟨⟨(R u71 Z362 71),(R Z5263 u38 38),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1364 u28 28),Z6812,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7824 u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4571 u42 42)⟩,⟨⟨Z589,(R (R Z5413 u90 90) u124 124),Z589,Z589⟩,⟨(R u98 (R u65 Z1694 65) 98),Z6976,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,Z3445,(R (R Z4916 u14 14) u84 84)⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R (R Z5549 u42 42) u124 124),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R Z1923 u69 69),(R Z7287 u44 44),(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z3776,(R (R Z5015 u14 14) u42 42)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R (R Z5152 u42 42) u84 84),(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨Z1088,(R Z5802 u107 107),Z1088,Z1088⟩,⟨(R u98 Z2596 98),(R (R Z7650 u28 28) u116 116),(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z4314⟩,⟨⟨(R u65 Z431 65),(R Z5308 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1388,(R (R Z6844 u28 28) u44 44),Z1388,Z1388⟩,(R u57 Z3032 57),(R (R Z4733 u14 14) u84 84)⟩,⟨⟨Z632,(R Z5445 u107 107),Z632,Z632⟩,⟨(R u98 Z1755 98),(R Z7072 u28 28),(R u98 Z1755 98),(R u98 Z1755 98)⟩,Z3521,(R (R Z4938 u14 14) u90 90)⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5598 u38 38) u42 42) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z7392 u44 44),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,Z3860,(R (R Z5057 u84 84) u90 90)⟩⟩,⟨⟨⟨Z293,(R (R Z5195 u90 90) u96 96),Z293,Z293⟩,⟨(R u7 Z1141 7),(R Z6729 u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2669,(R (R Z7721 u88 88) u116 116),Z2669,Z2669⟩,Z4399⟩,⟨⟨Z514,(R (R (R Z5342 u42 42) u90 90) u96 96),Z514,Z514⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z6879 u44 44) u116 116),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z3326,(R (R Z4789 u42 42) u90 90)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5473 u45 45) u107 107),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1797,Z7155,Z1797,Z1797⟩,Z3575,(R Z4962 u14 14)⟩,⟨⟨(R (R Z915 u66 66) u90 90),(R (R Z5627 u45 45) u96 96),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨Z2207,(R Z7457 u44 44),Z2207,Z2207⟩,Z4002,(R (R (R Z5078 u42 42) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5107 u45 45) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z977,(R (R (R Z5709 u38 38) u42 42) u45 45),Z977,Z977⟩,⟨(R u63 Z2418 63),(R Z7568 u28 28),(R u63 Z2418 63),(R u63 Z2418 63)⟩,(R Z4131 u84 84)⟩,⟨⟨Z334,(R Z5241 u96 96),Z334,Z334⟩,⟨(R u121 Z1274 121),Z6780,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u120 (R u119 Z2852 119) 120),(R (R Z7763 u28 28) u44 44),(R u120 (R u119 Z2852 119) 120),(R u120 (R u119 Z2852 119) 120)⟩,Z4498⟩,⟨⟨Z575,(R (R (R Z5380 u42 42) u90 90) u124 124),Z575,Z575⟩,⟨(R (R Z1603 u96 96) u127 127),Z6920,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,Z3390,(R (R Z4868 u45 45) u107 107)⟩,⟨⟨(R u71 Z746 71),Z5526,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1899,(R (R Z7246 u88 88) u116 116),Z1899,Z1899⟩,Z3661,(R Z4997 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5132 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1056,(R (R Z5757 u42 42) u107 107),Z1056,Z1056⟩,⟨(R u121 Z2542 121),(R Z7603 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4259 u90 90)⟩,⟨⟨(R u1 Z389 1),(R Z5271 u42 42),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1373,Z6823,Z1373,Z1373⟩,⟨(R u121 Z2961 121),(R Z7834 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4626 u45 45)⟩,⟨⟨Z593,(R Z5423 u45 45),Z593,Z593⟩,⟨(R u65 Z1701 65),(R Z6992 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z3471,(R Z4922 u14 14)⟩,⟨⟨(R u1 Z814 1),(R Z5560 u45 45),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1981 7),(R Z7303 u44 44),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3787,(R (R (R Z5021 u14 14) u45 45) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5159 u84 84) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5824 u45 45),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2634 u55 55),(R (R Z7683 u44 44) u116 116),(R Z2634 u55 55),(R Z2634 u55 55)⟩,(R Z4334 u107 107)⟩,⟨⟨Z467,(R (R Z5319 u45 45) u90 90),Z467,Z467⟩,⟨Z1392,(R Z6852 u44 44),Z1392,Z1392⟩,(R (R (R Z3069 u107 107) u124 124) u127 127),(R Z4739 u14 14)⟩,⟨⟨Z641,(R Z5452 u124 124),Z641,Z641⟩,⟨(R u98 (R Z1763 u66 66) 98),(R Z7096 u88 88),(R u98 (R Z1763 u66 66) 98),(R u98 (R Z1763 u66 66) 98)⟩,Z3530,(R (R (R Z4942 u14 14) u42 42) u90 90)⟩,⟨⟨Z866,(R (R Z5603 u38 38) u96 96),Z866,Z866⟩,⟨(R u121 Z2115 121),(R Z7413 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3866,(R Z5061 u84 84)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z5212 u42 42),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u71 Z1169 71),(R Z6738 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2676,(R (R (R Z7728 u44 44) u88 88) u116 116),Z2676,Z2676⟩,(R Z4414 u124 124)⟩,⟨⟨Z520,(R (R Z5347 u90 90) u96 96),Z520,Z520⟩,⟨(R (R Z1497 u94 94) u125 125),Z6886,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z3351,(R (R Z4797 u90 90) u124 124)⟩,⟨⟨(R u7 Z707 7),(R Z5482 u45 45),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1816 u107 107),(R Z7170 u116 116),(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z3593,(R (R Z4968 u14 14) u38 38)⟩,⟨⟨Z935,(R Z5639 u96 96),Z935,Z935⟩,⟨Z2283,(R Z7475 u44 44),Z2283,Z2283⟩,(R Z4043 u124 124),(R (R (R Z5086 u84 84) u90 90) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5092 u42 42) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z958,(R (R Z5661 u38 38) u124 124),Z958,Z958⟩,⟨Z2332,(R (R Z7484 u44 44) u116 116),Z2332,Z2332⟩,(R Z4074 u14 14)⟩,⟨⟨(R u71 Z319 71),(R Z5224 u38 38),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1184,Z6749,Z1184,Z1184⟩,⟨Z2719,(R (R Z7737 u28 28) u44 44),Z2719,Z2719⟩,(R Z4447 u96 96)⟩,⟨⟨(R Z541 u107 107),(R Z5357 u90 90),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1556,(R Z6891 u28 28),Z1556,Z1556⟩,Z3359,(R Z4824 u124 124)⟩,⟨⟨(R u7 Z719 7),Z5495,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1828,(R Z7184 u44 44),Z1828,Z1828⟩,Z3614,(R (R Z4979 u14 14) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5115 u84 84) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z989,(R (R Z5720 u38 38) u107 107),Z989,Z989⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R Z7583 u88 88) u104 104),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,(R Z4142 u84 84)⟩,⟨⟨(R u7 Z339 7),Z5252,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1296,(R Z6789 u44 44),Z1296,Z1296⟩,⟨(R u119 Z2863 119),(R (R Z7787 u44 44) u104 104),(R u119 Z2863 119),(R u119 Z2863 119)⟩,(R (R Z4523 u38 38) u45 45)⟩,⟨⟨Z581,(R (R Z5391 u45 45) u90 90),Z581,Z581⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6960 u88 88),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z3424,(R (R Z4907 u14 14) u84 84)⟩,⟨⟨Z758,(R (R Z5534 u38 38) u45 45),Z758,Z758⟩,⟨Z1908,(R Z7261 u44 44),Z1908,Z1908⟩,Z3691,(R (R (R Z5004 u14 14) u38 38) u45 45)⟩⟩,⟨⟨⟨Z156,(R (R (R Z5140 u38 38) u45 45) u84 84),Z156,Z156⟩,⟨(R Z1072 u69 69),(R (R Z5777 u42 42) u124 124),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u121 Z2551 121),(R Z7627 u44 44),(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨(R u65 Z418 65),(R Z5286 u45 45),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1378,(R Z6833 u88 88),Z1378,Z1378⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7846 u104 104) u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R (R Z4643 u45 45) u124 124)⟩,⟨⟨(R Z620 u14 14),(R (R Z5432 u38 38) u96 96),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u98 Z1741 98),(R Z7023 u44 44),(R u98 Z1741 98),(R u98 Z1741 98)⟩,Z3503,(R (R Z4927 u14 14) u42 42)⟩,⟨⟨(R u65 Z840 65),Z5573,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1995 7),(R Z7341 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3823,(R (R (R Z5034 u14 14) u45 45) u124 124)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R (R Z5170 u45 45) u84 84) u124 124),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R Z5855 u124 124),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨Z2655,(R (R (R Z7693 u28 28) u44 44) u88 88),Z2655,Z2655⟩,(R Z4363 u124 124)⟩,⟨⟨(R Z488 u66 66),(R (R Z5332 u45 45) u90 90),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R Z6867 u116 116),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R Z4762 u84 84)⟩,⟨⟨(R Z651 u69 69),(R Z5459 u38 38),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1773,(R Z7130 u28 28),Z1773,Z1773⟩,Z3550,(R (R (R Z4950 u14 14) u90 90) u124 124)⟩,⟨⟨Z879,(R (R Z5613 u42 42) u96 96),Z879,Z879⟩,⟨(R Z2131 u107 107),(R Z7437 u88 88),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3882,(R Z5068 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5098 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z967 u84 84),(R Z5674 u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z7512 u28 28) u88 88),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,(R Z4103 u14 14)⟩,⟨⟨(R u71 Z327 71),Z5229,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1207 u56 56),Z6757,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7750 u28 28) u44 44),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4463 u96 96) u124 124)⟩,⟨⟨Z546,(R (R (R Z5365 u38 38) u45 45) u90 90),Z546,Z546⟩,⟨(R u63 Z1566 63),(R Z6896 u104 104),(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z3376,Z4843⟩,⟨⟨(R u7 Z725 7),(R (R Z5511 u42 42) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1853,Z7195,Z1853,Z1853⟩,Z3620,(R (R Z4985 u14 14) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5121 u84 84) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1032,(R (R Z5727 u38 38) u45 45),Z1032,Z1032⟩,⟨Z2507,(R Z7590 u28 28),Z2507,Z2507⟩,(R Z4203 u96 96)⟩,⟨⟨(R u7 Z343 7),(R (R Z5259 u38 38) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1341,(R Z6808 u28 28),Z1341,Z1341⟩,⟨(R u57 Z2945 57),Z7820,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4547 u38 38) u124 124)⟩,⟨⟨Z586,(R Z5403 u90 90),Z586,Z586⟩,⟨(R u1 Z1674 1),(R Z6972 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z3430,(R (R (R Z4911 u14 14) u42 42) u84 84)⟩,⟨⟨Z785,(R (R Z5542 u42 42) u107 107),Z785,Z785⟩,⟨(R Z1920 u69 69),(R Z7281 u116 116),(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z3719,(R (R (R Z5010 u14 14) u38 38) u124 124)⟩⟩,⟨⟨⟨Z165,(R (R (R Z5146 u38 38) u84 84) u124 124),Z165,Z165⟩,⟨Z1076,(R (R Z5791 u45 45) u107 107),Z1076,Z1076⟩,⟨(R (R Z2584 u34 34) u58 58),(R Z7645 u28 28),(R (R Z2584 u34 34) u58 58),(R (R Z2584 u34 34) u58 58)⟩,(R Z4294 u90 90)⟩,⟨⟨(R u65 Z427 65),Z5298,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1385,(R Z6839 u28 28),Z1385,Z1385⟩,(R u63 (R u57 Z3029 57) 63),Z4695⟩,⟨⟨Z628,(R Z5438 u96 96),Z628,Z628⟩,⟨(R u98 Z1749 98),(R Z7043 u28 28),(R u98 Z1749 98),(R u98 Z1749 98)⟩,Z3515,(R Z4933 u14 14)⟩,⟨⟨(R u65 Z849 65),(R (R Z5589 u96 96) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2021 71),(R Z7359 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3854,(R Z5047 u14 14)⟩⟩,⟨⟨⟨Z287,(R (R Z5185 u84 84) u124 124),Z287,Z287⟩,⟨(R u7 Z1132 7),Z6719,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2659,(R (R Z7703 u88 88) u116 116),Z2659,Z2659⟩,(R Z4379 u38 38)⟩,⟨⟨Z499,(R (R Z5338 u90 90) u124 124),Z499,Z499⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6875 u104 104),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z3319,(R Z4785 u90 90)⟩,⟨⟨Z689,(R Z5467 u42 42),Z689,Z689⟩,⟨Z1790,(R (R Z7135 u28 28) u116 116),Z1790,Z1790⟩,Z3568,(R (R Z4956 u14 14) u42 42)⟩,⟨⟨Z897,(R (R Z5621 u96 96) u107 107),Z897,Z897⟩,⟨(R u98 Z2177 98),(R (R Z7449 u28 28) u44 44),(R u98 Z2177 98),(R u98 Z2177 98)⟩,(R Z3939 u107 107),(R (R Z5074 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5104 u38 38) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z973,Z5693,Z973,Z973⟩,⟨(R Z2347 u125 125),(R Z7550 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,(R Z4123 u84 84)⟩,⟨⟨(R u71 Z331 71),(R (R Z5237 u42 42) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1244 57),(R Z6762 u116 116),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u119 Z2761 119),(R (R Z7757 u28 28) u116 116),(R u119 Z2761 119),(R u119 Z2761 119)⟩,(R Z4482 u45 45)⟩,⟨⟨Z557,(R (R Z5376 u42 42) u90 90),Z557,Z557⟩,⟨(R Z1600 u96 96),Z6905,(R Z1600 u96 96),(R Z1600 u96 96)⟩,Z3385,(R Z4853 u38 38)⟩,⟨⟨(R u71 Z740 71),(R (R Z5519 u96 96) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1893 u38 38) u45 45),(R Z7217 u28 28),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,Z3647,(R (R Z4991 u14 14) u38 38)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5127 u38 38) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1051,(R (R Z5745 u38 38) u124 124),Z1051,Z1051⟩,⟨(R u121 Z2535 121),(R Z7594 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4245 u124 124)⟩,⟨⟨(R u71 Z365 71),(R (R Z5266 u38 38) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1365 u28 28),(R Z6813 u104 104),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2955 121),(R Z7827 u44 44),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4582 u42 42) u124 124)⟩,⟨⟨Z590,Z5419,Z590,Z590⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z6977 u104 104),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,Z3446,(R (R Z4917 u14 14) u84 84)⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z5553 u107 107),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u98 Z1957 98),(R Z7290 u116 116),(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z3778,(R (R Z5016 u14 14) u42 42)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z5153 u42 42) u84 84),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R Z1097 u30 30),(R (R Z5805 u107 107) u124 124),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7667,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z4315⟩,⟨⟨Z436,(R (R Z5314 u90 90) u96 96),Z436,Z436⟩,⟨Z1389,(R (R Z6846 u28 28) u116 116),Z1389,Z1389⟩,(R u57 Z3033 57),(R (R Z4735 u14 14) u90 90)⟩,⟨⟨Z635,(R Z5446 u45 45),Z635,Z635⟩,⟨(R u98 (R Z1760 u66 66) 98),Z7075,(R u98 (R Z1760 u66 66) 98),(R u98 (R Z1760 u66 66) 98)⟩,Z3522,(R (R (R Z4939 u14 14) u90 90) u96 96)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5599 u38 38) u96 96) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2083,(R Z7407 u44 44),Z2083,Z2083⟩,Z3861,(R Z5058 u84 84)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z5200 u45 45) u90 90),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u7 Z1143 7),Z6733,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2670,(R (R (R Z7723 u44 44) u88 88) u104 104),Z2670,Z2670⟩,Z4402⟩,⟨⟨Z515,(R (R (R Z5343 u90 90) u96 96) u107 107),Z515,Z515⟩,⟨Z1487,(R Z6881 u116 116),Z1487,Z1487⟩,Z3333,(R (R Z4791 u45 45) u90 90)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5475 u107 107),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1813 u107 107),(R (R Z7163 u44 44) u104 104),(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z3579,(R (R Z4964 u14 14) u124 124)⟩,⟨⟨(R (R (R Z916 u66 66) u84 84) u90 90),(R (R Z5628 u45 45) u96 96),(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨(R Z2210 u44 44),(R Z7469 u104 104),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R Z4015 u107 107),(R (R (R Z5080 u45 45) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5109 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z980,(R (R Z5711 u38 38) u42 42),Z980,Z980⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R Z7576 u116 116),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,(R Z4134 u84 84)⟩,⟨⟨(R u7 Z335 7),(R Z5243 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),(R Z6782 u88 88),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u120 (R u119 Z2854 119) 120),(R (R (R Z7764 u28 28) u44 44) u116 116),(R u120 (R u119 Z2854 119) 120),(R u120 (R u119 Z2854 119) 120)⟩,(R Z4506 u124 124)⟩,⟨⟨Z577,(R (R (R Z5382 u45 45) u90 90) u107 107),Z577,Z577⟩,⟨(R (R Z1604 u96 96) u127 127),Z6926,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,Z3412,(R (R Z4881 u45 45) u124 124)⟩,⟨⟨(R u71 Z748 71),Z5527,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1900,(R Z7251 u28 28),Z1900,Z1900⟩,Z3663,(R Z4998 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5133 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1058,(R (R Z5762 u42 42) u45 45),Z1058,Z1058⟩,⟨(R u121 Z2544 121),(R Z7613 u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R (R Z4262 u90 90) u96 96)⟩,⟨⟨(R u1 Z392 1),(R Z5273 u42 42),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1374,(R Z6827 u116 116),Z1374,Z1374⟩,⟨(R u121 Z2962 121),(R (R Z7835 u104 104) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4627 u45 45)⟩,⟨⟨Z594,Z5425,Z594,Z594⟩,⟨(R u65 Z1703 65),(R Z6994 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z3472,(R Z4923 u14 14)⟩,⟨⟨(R u1 Z817 1),(R Z5561 u45 45),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1984 7),Z7304,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3789,(R (R Z5023 u14 14) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5160 u84 84) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5826 u45 45) u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2635 u55 55),(R (R Z7688 u28 28) u88 88),(R Z2635 u55 55),(R Z2635 u55 55)⟩,(R Z4335 u107 107)⟩,⟨⟨Z470,(R Z5321 u90 90),Z470,Z470⟩,⟨Z1393,(R Z6854 u116 116),Z1393,Z1393⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z4746 u14 14)⟩,⟨⟨Z644,(R (R Z5454 u38 38) u42 42),Z644,Z644⟩,⟨Z1765,(R Z7097 u28 28),Z1765,Z1765⟩,Z3531,(R (R (R Z4943 u14 14) u90 90) u107 107)⟩,⟨⟨Z873,(R (R Z5604 u38 38) u96 96),Z873,Z873⟩,⟨(R u121 Z2117 121),Z7416,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3868,(R (R Z5062 u38 38) u84 84)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5214 u45 45),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z6743 u104 104),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z2680,(R (R Z7730 u88 88) u116 116),Z2680,Z2680⟩,(R Z4415 u124 124)⟩,⟨⟨Z522,(R (R Z5348 u90 90) u96 96),Z522,Z522⟩,⟨(R (R Z1498 u94 94) u125 125),Z6887,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z3352,(R Z4802 u38 38)⟩,⟨⟨(R u7 Z710 7),(R Z5483 u45 45),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1817 u107 107),Z7173,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z3596,(R (R Z4969 u14 14) u42 42)⟩,⟨⟨Z938,(R (R Z5641 u96 96) u124 124),Z938,Z938⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),(R Z7477 u116 116),(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,(R (R Z4058 u14 14) u90 90),(R Z5088 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5094 u45 45) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z961,(R Z5667 u42 42),Z961,Z961⟩,⟨Z2334,(R Z7486 u116 116),Z2334,Z2334⟩,(R (R Z4082 u14 14) u42 42)⟩,⟨⟨(R u71 Z320 71),(R Z5225 u42 42),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1193,Z6751,Z1193,Z1193⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),(R Z7738 u28 28),(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,(R Z4450 u96 96)⟩,⟨⟨(R Z543 u107 107),(R (R Z5361 u90 90) u124 124),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u63 Z1557 63),Z6892,(R u63 Z1557 63),(R u63 Z1557 63)⟩,Z3372,(R (R Z4827 u38 38) u96 96)⟩,⟨⟨(R u7 Z720 7),(R Z5497 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1837,Z7185,Z1837,Z1837⟩,Z3615,(R (R (R Z4980 u14 14) u38 38) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5117 u42 42) u84 84) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z992 u28 28),(R (R Z5721 u38 38) u107 107),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7585 u88 88),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,(R (R Z4151 u42 42) u84 84)⟩,⟨⟨(R u7 Z340 7),Z5253,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6790,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R u119 Z2877 119) u127 127),(R (R Z7789 u104 104) u116 116),(R (R u119 Z2877 119) u127 127),(R (R u119 Z2877 119) u127 127)⟩,(R Z4531 u38 38)⟩,⟨⟨Z582,(R (R Z5392 u45 45) u90 90),Z582,Z582⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6961 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z3425,(R (R (R Z4908 u14 14) u84 84) u96 96)⟩,⟨⟨(R u48 Z768 48),(R Z5536 u38 38),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1911,Z7262,Z1911,Z1911⟩,Z3696,(R (R Z5006 u14 14) u38 38)⟩⟩,⟨⟨⟨Z162,(R (R Z5142 u38 38) u84 84),Z162,Z162⟩,⟨(R Z1073 u69 69),(R (R Z5781 u42 42) u124 124),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2560,(R (R Z7628 u44 44) u116 116),Z2560,Z2560⟩,(R (R Z4282 u45 45) u90 90)⟩,⟨⟨(R u65 Z421 65),(R Z5287 u45 45),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1379,(R (R Z6834 u88 88) u104 104),Z1379,Z1379⟩,⟨(R u57 Z3020 57),(R (R Z7849 u44 44) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4675⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R Z5433 u42 42) u96 96),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R u98 Z1743 98),(R Z7025 u116 116),(R u98 Z1743 98),(R u98 Z1743 98)⟩,Z3505,(R (R Z4929 u14 14) u45 45)⟩,⟨⟨(R u65 Z843 65),(R Z5575 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2016 71),(R Z7347 u88 88),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3830,(R Z5042 u14 14)⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),(R Z5178 u84 84),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R (R Z1127 u94 94) u118 118),Z6713,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u119 Z2656 119),(R (R Z7694 u28 28) u88 88),(R u119 Z2656 119),(R u119 Z2656 119)⟩,(R Z4370 u96 96)⟩,⟨⟨(R (R Z490 u66 66) u90 90),(R Z5334 u90 90),(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R Z6869 u104 104),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4763 u84 84)⟩,⟨⟨Z679,(R Z5460 u38 38),Z679,Z679⟩,⟨Z1787,(R (R Z7132 u28 28) u104 104),Z1787,Z1787⟩,Z3563,(R Z4952 u14 14)⟩,⟨⟨Z881,(R (R (R Z5615 u42 42) u96 96) u124 124),Z881,Z881⟩,⟨(R u98 Z2164 98),(R (R Z7442 u88 88) u116 116),(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3883,(R Z5069 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5100 u84 84) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z968 u84 84),(R (R Z5678 u107 107) u124 124),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7518 u44 44) u88 88),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,(R Z4107 u14 14)⟩,⟨⟨(R u71 Z328 71),Z5231,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1235,(R Z6759 u104 104),Z1235,Z1235⟩,⟨(R (R Z2745 u55 55) u61 61),(R Z7751 u28 28),(R (R Z2745 u55 55) u61 61),(R (R Z2745 u55 55) u61 61)⟩,(R Z4470 u38 38)⟩,⟨⟨Z547,(R (R (R Z5371 u38 38) u90 90) u124 124),Z547,Z547⟩,⟨Z1574,(R Z6897 u44 44),Z1574,Z1574⟩,Z3380,Z4844⟩,⟨⟨(R u71 Z733 71),(R (R Z5512 u96 96) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u98 Z1859 98),(R Z7197 u104 104),(R u98 Z1859 98),(R u98 Z1859 98)⟩,Z3642,(R (R Z4986 u14 14) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5122 u84 84) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1044,(R (R Z5728 u38 38) u45 45),Z1044,Z1044⟩,⟨(R u57 Z2509 57),(R Z7591 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4206⟩,⟨⟨(R u7 Z344 7),(R (R Z5260 u38 38) u45 45),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1358,Z6809,Z1358,Z1358⟩,⟨(R u57 Z2946 57),(R Z7821 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4554 u42 42) u107 107)⟩,⟨⟨Z587,(R (R Z5406 u90 90) u124 124),Z587,Z587⟩,⟨(R u98 (R u65 Z1689 65) 98),Z6973,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,Z3441,(R (R (R Z4913 u14 14) u45 45) u84 84)⟩,⟨⟨Z795,(R (R Z5543 u42 42) u45 45),Z795,Z795⟩,⟨(R Z1921 u69 69),(R (R Z7283 u44 44) u104 104),(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z3756,(R (R (R Z5012 u14 14) u42 42) u107 107)⟩⟩,⟨⟨⟨Z166,(R (R (R Z5149 u42 42) u45 45) u84 84),Z166,Z166⟩,⟨Z1077,(R (R Z5792 u45 45) u107 107),Z1077,Z1077⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R Z7648 u28 28) u44 44),(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,(R (R Z4306 u90 90) u124 124)⟩,⟨⟨(R u65 Z428 65),Z5303,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1386,(R Z6841 u28 28),Z1386,Z1386⟩,(R u63 (R u57 Z3030 57) 63),(R Z4703 u124 124)⟩,⟨⟨Z629,(R (R Z5441 u96 96) u124 124),Z629,Z629⟩,⟨(R u98 Z1750 98),(R Z7049 u44 44),(R u98 Z1750 98),(R u98 Z1750 98)⟩,Z3517,(R (R Z4935 u14 14) u124 124)⟩,⟨⟨(R u65 Z851 65),(R Z5592 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u119 (R u71 Z2022 71) 119),(R (R Z7360 u28 28) u116 116),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,Z3858,(R (R Z5049 u14 14) u124 124)⟩⟩,⟨⟨⟨Z288,(R (R Z5188 u84 84) u124 124),Z288,Z288⟩,⟨(R u7 Z1135 7),(R Z6720 u88 88),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2663 u116 116),(R (R Z7713 u88 88) u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4383 u42 42)⟩,⟨⟨Z500,(R (R Z5340 u90 90) u96 96),Z500,Z500⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z6876 u104 104) u116 116),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z3322,(R (R Z4786 u90 90) u96 96)⟩,⟨⟨(R Z700 u110 110),(R Z5469 u42 42),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1791,(R Z7153 u104 104),Z1791,Z1791⟩,Z3570,(R (R Z4958 u14 14) u45 45)⟩,⟨⟨(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z5623 u96 96) u107 107) u124 124),(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7450 u28 28),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R Z3986 u90 90),(R (R (R Z5075 u84 84) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5105 u42 42) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z974,(R Z5696 u124 124),Z974,Z974⟩,⟨Z2401,(R (R Z7562 u44 44) u116 116),Z2401,Z2401⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R u71 Z332 71),(R (R Z5238 u96 96) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1245 57),Z6773,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2764,(R (R (R Z7759 u28 28) u44 44) u104 104),Z2764,Z2764⟩,Z4494⟩,⟨⟨Z573,(R (R Z5377 u42 42) u90 90),Z573,Z573⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z6907 u28 28),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,Z3386,(R Z4854 u38 38)⟩,⟨⟨(R u71 Z742 71),(R Z5522 u42 42),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1897 u45 45),Z7232,(R Z1897 u45 45),(R Z1897 u45 45)⟩,Z3649,(R (R Z4993 u14 14) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5128 u42 42) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1053,(R (R Z5748 u38 38) u124 124),Z1053,Z1053⟩,⟨(R u121 Z2538 121),(R (R Z7595 u28 28) u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R Z4247 u124 124)⟩,⟨⟨(R (R Z386 u88 88) u104 104),(R (R Z5268 u42 42) u107 107),(R (R Z386 u88 88) u104 104),(R (R Z386 u88 88) u104 104)⟩,⟨Z1369,Z6815,Z1369,Z1369⟩,⟨(R u121 Z2956 121),(R (R Z7828 u44 44) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4590 u45 45) u107 107)⟩,⟨⟨Z591,(R Z5420 u38 38),Z591,Z591⟩,⟨(R u65 Z1698 65),Z6979,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z3447,(R (R (R Z4919 u14 14) u84 84) u124 124)⟩,⟨⟨(R (R Z810 u96 96) u112 112),(R Z5554 u107 107),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z7298,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,Z3780,(R (R Z5017 u14 14) u42 42)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R (R (R Z5155 u42 42) u84 84) u124 124),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5809 u107 107) u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2613,(R Z7673 u104 104),Z2613,Z2613⟩,(R Z4318 u96 96)⟩,⟨⟨Z440,(R (R Z5316 u38 38) u90 90),Z440,Z440⟩,⟨Z1390,Z6849,Z1390,Z1390⟩,(R u57 Z3034 57),(R Z4736 u14 14)⟩,⟨⟨Z637,Z5448,Z637,Z637⟩,⟨(R u98 (R Z1761 u66 66) 98),(R Z7078 u44 44),(R u98 (R Z1761 u66 66) 98),(R u98 (R Z1761 u66 66) 98)⟩,Z3524,(R (R Z4940 u14 14) u90 90)⟩,⟨⟨Z859,(R (R (R Z5600 u38 38) u45 45) u96 96),Z859,Z859⟩,⟨(R u57 Z2097 57),Z7408,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3862,(R Z5059 u84 84)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z5206 u90 90) u124 124),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u7 Z1146 7),Z6735,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2674,(R (R (R Z7725 u88 88) u104 104) u116 116),Z2674,Z2674⟩,Z4403⟩,⟨⟨Z518,(R (R (R Z5344 u45 45) u90 90) u96 96),Z518,Z518⟩,⟨(R (R Z1495 u94 94) u125 125),Z6884,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z3339,(R Z4793 u90 90)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5477 u107 107),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1814,(R (R Z7165 u104 104) u116 116),Z1814,Z1814⟩,Z3589,(R (R Z4966 u14 14) u96 96)⟩,⟨⟨Z917,(R (R (R Z5630 u45 45) u96 96) u124 124),Z917,Z917⟩,⟨(R Z2212 u44 44),(R Z7470 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R Z4018 u45 45),(R (R Z5082 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5110 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,(R (R Z5712 u38 38) u42 42),Z982,Z982⟩,⟨(R (R Z2449 u107 107) u112 112),(R (R Z7578 u28 28) u88 88),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,(R Z4135 u84 84)⟩,⟨⟨(R u7 Z336 7),(R (R Z5245 u96 96) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1277 121),(R Z6783 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u120 (R u119 Z2855 119) 120),(R (R Z7766 u28 28) u116 116),(R u120 (R u119 Z2855 119) 120),(R u120 (R u119 Z2855 119) 120)⟩,(R (R Z4515 u38 38) u42 42)⟩,⟨⟨Z578,(R (R Z5384 u90 90) u107 107),Z578,Z578⟩,⟨(R Z1605 u127 127),Z6934,(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z3413,(R (R Z4904 u14 14) u84 84)⟩,⟨⟨(R u71 Z749 71),(R Z5530 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1902,(R (R Z7253 u28 28) u44 44),Z1902,Z1902⟩,Z3670,(R (R Z5000 u14 14) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5134 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1064,(R (R Z5764 u42 42) u45 45),Z1064,Z1064⟩,⟨(R u121 Z2547 121),(R Z7616 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R Z4263 u90 90) u96 96)⟩,⟨⟨(R u1 Z398 1),(R (R Z5275 u42 42) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1375,(R (R Z6829 u28 28) u88 88),Z1375,Z1375⟩,⟨(R u121 Z2963 121),(R (R Z7838 u44 44) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4631 u45 45)⟩,⟨⟨Z595,Z5426,Z595,Z595⟩,⟨(R u65 Z1704 65),(R Z6995 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z3498,(R (R Z4924 u14 14) u96 96)⟩,⟨⟨(R u1 Z823 1),(R Z5562 u45 45),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1986 7),Z7314,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3803,(R (R Z5030 u14 14) u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5163 u84 84) u107 107) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,(R Z5828 u45 45),Z1108,Z1108⟩,⟨Z2637,(R (R Z7690 u28 28) u88 88),Z2637,Z2637⟩,Z4347⟩,⟨⟨Z473,(R Z5323 u90 90),Z473,Z473⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z6864 u104 104),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z4749 u14 14) u124 124)⟩,⟨⟨(R Z646 u69 69),(R (R Z5455 u38 38) u107 107),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1767,(R Z7105 u116 116),Z1767,Z1767⟩,Z3545,(R (R (R Z4944 u14 14) u45 45) u90 90)⟩,⟨⟨Z875,(R (R (R Z5606 u38 38) u96 96) u124 124),Z875,Z875⟩,⟨(R u121 Z2119 121),(R Z7421 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3875,(R (R Z5064 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 Z308 7),Z5216,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1172 71),(R Z6744 u44 44),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2681,(R Z7734 u28 28),Z2681,Z2681⟩,(R Z4422 u96 96)⟩,⟨⟨Z525,(R (R (R Z5350 u90 90) u96 96) u124 124),Z525,Z525⟩,⟨(R Z1499 u125 125),Z6888,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z3353,Z4807⟩,⟨⟨(R u7 Z713 7),(R Z5484 u45 45),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1818,(R Z7178 u28 28),Z1818,Z1818⟩,Z3609,(R (R Z4971 u14 14) u45 45)⟩,⟨⟨Z940,(R (R Z5645 u96 96) u124 124),Z940,Z940⟩,⟨(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R Z7479 u44 44) u104 104),(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124)⟩,(R (R Z4059 u14 14) u90 90),(R (R Z5089 u84 84) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22093 ok22093)
