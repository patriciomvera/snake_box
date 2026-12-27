import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1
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
private def s30989 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375485) (lf 90117) (lf 90117)) (node (lf 125905692565637) (lf 1026906483658653724) (lf 125905692565637) (lf 125905692565637)) (node (lf 15906414733) (lf 1116998268757737530) (lf 15906414733) (lf 15906414733)) (node (lf 9224444023324234301610) (lf 138003608223814) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1155211) (lf 131950455947304) (lf 1155211) (lf 1155211)) (node (lf 3288719399) (lf 9150548916650155622428) (lf 3288719399) (lf 3288719399)) (node (lf 1761367) (lf 8855446067257749012544) (lf 1761367) (lf 1761367)) (node (lf 2056403) (lf 1044909887320539144) (lf 2056403) (lf 2056403))) (node (node (lf 10182981046450943836164) (lf 116553870163979) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 100617327796375) (lf 1080981565829988392) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321755) (lf 9150593984532266614870) (lf 6510321755) (lf 6510321755)) (node (lf 3350935) (lf 8560262110191096102934) (lf 3350935) (lf 3350935))) (node (node (lf 15944730714125) (lf 1008922874092453972) (lf 15944730714125) (lf 15944730714125)) (node (lf 14295802051) (lf 8855491092258906521644) (lf 14295802051) (lf 14295802051)) (node (lf 59930430971973) (lf 1130493676490096662) (lf 59930430971973) (lf 59930430971973)) (node (lf 3547567) (lf 127555697705030) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335431) (lf 109960223064075) (lf 1335431) (lf 1335431)) (node (lf 57727112241161) (lf 7084369465202851627036) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449731143) (lf 981902372551442490) (lf 7449731143) (lf 7449731143)) (node (lf 1941733) (lf 7231790284410349322248) (lf 1941733) (lf 1941733))) (node (node (lf 6346382602072256233604) (lf 981879282806915083) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62125695688745) (lf 819749693805658152) (lf 62125695688745) (lf 62125695688745)) (node (lf 48934106603593) (lf 8265105225299742343240) (lf 48934106603593) (lf 48934106603593)) (node (lf 16712130775) (lf 6272640659568023879692) (lf 16712130775) (lf 16712130775))) (node (node (lf 10256632915856606773254) (lf 131948912001035) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711688377) (lf 7822239236948668891180) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 9150666044325327929434) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 909828290133966874) (lf 3293455) (lf 3293455))) (node (node (lf 6375596059) (lf 1080981567373705302) (lf 6375596059) (lf 6375596059)) (node (lf 12027664488512367419398) (lf 8043645207327418089526) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16577798311) (lf 137999044624410) (lf 16577798311) (lf 16577798311)) (lf 3211601))) (node (node (node (lf 2483200005) (lf 963856091224653852) (lf 2483200005) (lf 2483200005)) (node (lf 783720904639398026) (lf 1026906483658801180) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5704933395) (lf 1080989262411497530) (lf 5704933395) (lf 5704933395)) (node (lf 7584211053) (lf 8191047997842755108872) (lf 7584211053) (lf 7584211053))) (node (node (lf 1695903) (lf 864791193073483830) (lf 1695903) (lf 1695903)) (node (lf 132503030833297) (lf 1080963973643681832) (lf 132503030833297) (lf 132503030833297)) (node (lf 136903762043081) (lf 8855491107652069310536) (lf 136903762043081) (lf 136903762043081)) (node (lf 1153058410315055288) (lf 1044936278015803404) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14564139159) (lf 1008911878707740736) (lf 14564139159) (lf 14564139159)) (node (lf 483383) (lf 1080958476085575724) (lf 483383) (lf 483383)) (node (lf 122610245099727) (lf 1130493675550572552) (lf 122610245099727) (lf 122610245099727)) (node (lf 3473693) (lf 1044936279626416164) (lf 3473693) (lf 3473693))) (node (node (lf 1286289) (lf 1026943867054456843) (lf 1286289) (lf 1286289)) (node (lf 7047159881) (lf 8265096208204882935862) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642313) (lf 1130500274633703462) (lf 66528037642313) (lf 66528037642313)) (lf 3318163))) (node (node (node (lf 581639) (lf 105562176487464) (lf 581639) (lf 581639)) (node (lf 90673421184014633310388236) (lf 8412616103305648078876) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 51132995510293) (lf 8412670166292385923136) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153054011731837104) (lf 7969786148149640167432) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1204243) (lf 1053942375476805639) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 1116998268757737512) (lf 12282388643) (lf 12282388643)) (node (lf 52232909840411) (lf 8855446078252865290324) (lf 52232909840411) (lf 52232909840411)) (node (lf 974943) (lf 8191048005539336503318) (lf 974943) (lf 974943))) (node (node (lf 50029725442067) (lf 981894678989979720) (lf 50029725442067) (lf 50029725442067)) (node (lf 5033746499) (lf 8412670155297269645356) (lf 5033746499) (lf 5033746499)) (node (lf 15101305049) (lf 1130496974353940492) (lf 15101305049) (lf 15101305049)) (node (lf 3522861) (lf 972878685991010346) (lf 3522861) (lf 3522861))) (node (node (lf 15235063971) (lf 1080992562489983082) (lf 15235063971) (lf 15235063971)) (node (lf 12175256455500754599946) (lf 8855446061760190873654) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 61030211084363) (lf 138001058758704) (lf 61030211084363) (lf 61030211084363)) (lf 3408241)))) (node (node (node (node (lf 155659) (lf 3473789) (lf 155659) (lf 155659)) (node (lf 30239321546787) (lf 774704901707366428) (lf 30239321546787) (lf 30239321546787)) (node (lf 129757137682572) (lf 1008916274136809530) (lf 129757137682572) (lf 129757137682572)) (node (lf 7315742821) (lf 1130534361910591562) (lf 7315742821) (lf 7315742821))) (node (node (lf 1155085) (lf 819749693805658119) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 8855419025868775440412) (lf 7449468971) (lf 7449468971)) (node (lf 52232641372183) (lf 9150611986836148224064) (lf 52232641372183) (lf 52232641372183)) (node (lf 1728691) (lf 8191327221019652587528) (lf 1728691) (lf 1728691))) (node (node (lf 10537312403) (lf 119852807700491) (lf 10537312403) (lf 10537312403)) (node (lf 9076626847213796245654) (lf 1080983764853276712) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321693) (lf 8855491115348650704982) (lf 6510321693) (lf 6510321693)) (node (lf 3211529) (lf 828753601236353050) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663780156267462668) (lf 1080980467862077524) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15369576645) (lf 900819985864540214) (lf 15369576645) (lf 15369576645)) (node (lf 107598678076771388835266596) (lf 137998776188950) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211591) (lf 1044946176573243466) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597579) (lf 85771235426332) (lf 1597579) (lf 1597579)) (node (lf 10920940892388331929636) (lf 8043600157037493141532) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 16040845519) (lf 1080981565829988410) (lf 16040845519) (lf 16040845519)) (node (lf 7584211051) (lf 8191020976244990836744) (lf 7584211051) (lf 7584211051))) (node (node (lf 1187979) (lf 1026915279751708683) (lf 1187979) (lf 1187979)) (node (lf 35737416572945) (lf 1008900880973791272) (lf 35737416572945) (lf 35737416572945)) (node (lf 66526426882121) (lf 9150548940839411433544) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577650871) (lf 828755799320117260) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159251) (lf 136347495383051) (lf 12282159251) (lf 12282159251)) (node (lf 3959775259) (lf 8412535047308448284716) (lf 3959775259) (lf 3959775259)) (node (lf 6510338135) (lf 8855491120846208843872) (lf 6510338135) (lf 6510338135)) (node (lf 3162391) (lf 1071957876719599642) (lf 3162391) (lf 3162391))) (node (node (lf 1302683) (lf 1117010364661170262) (lf 1302683) (lf 1302683)) (node (lf 48933166964805) (lf 8855301946572114755638) (lf 48933166964805) (lf 48933166964805)) (node (lf 1108016365787955366) (lf 1130525562596212762) (lf 1108016365787955366) (lf 1108016365787955366)) (lf 3391829))) (node (node (node (lf 11074084997) (lf 1080949679992307723) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 7379562406379015110684) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 1117024657037197370) (lf 14295916739) (lf 14295916739)) (node (lf 7584210993) (lf 8191093033839028895752) (lf 7584210993) (lf 7584210993))) (node (node (lf 1140957193) (lf 900819990360948790) (lf 1140957193) (lf 1140957193)) (node (lf 1080961229026328720) (lf 119852807700520) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 136904298930389) (lf 8265105231896812109908) (lf 136904298930389) (lf 136904298930389)) (node (lf 2056411) (lf 8781695091172493295628) (lf 2056411) (lf 2056411))) (node (node (lf 12416360585) (lf 1026926277485690944) (lf 12416360585) (lf 12416360585)) (node (lf 11732417493144888000542) (lf 7896071249239915102252) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 1008928926708973726) (lf 138001058430984) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3162407) (lf 7969786164642314584102) (lf 3162407) (lf 3162407))) (node (node (lf 1581201) (lf 1080987063388209163) (lf 1581201) (lf 1581201)) (node (lf 119310502109321) (lf 8043744286519220420662) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175145189) (lf 1130525563401519142) (lf 16175145189) (lf 16175145189)) (lf 3514795))) (node (node (node (lf 1122313) (lf 116557292929064) (lf 1122313) (lf 1122313)) (node (lf 97318390292645) (lf 7896161312436369653788) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974726246480931749908) (lf 8043744292016778559552) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958515) (lf 972878683709308936) (lf 958515) (lf 958515))) (node (node (lf 10134659219) (lf 1080963973643681803) (lf 10134659219) (lf 10134659219)) (node (lf 12416491669) (lf 1026930672914726952) (lf 12416491669) (lf 12416491669)) (node (lf 12765561280206010400794) (lf 9150611997831264501844) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 17249018081) (lf 828759098526138390) (lf 17249018081) (lf 17249018081))) (node (node (lf 85232590831888008332066826) (lf 1026930675263766600) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161633475) (lf 8265105209906579554348) (lf 14161633475) (lf 14161633475)) (node (lf 6778806339) (lf 1130514566540247052) (lf 6778806339) (lf 6778806339)) (node (lf 3359035) (lf 999900284157935664) (lf 3359035) (lf 3359035))) (node (node (lf 12013887651) (lf 1117021359777448042) (lf 12013887651) (lf 12013887651)) (node (lf 14698537163) (lf 9150611981338590085174) (lf 14698537163) (lf 14698537163)) (node (lf 58830516477995) (lf 1130531061630828592) (lf 58830516477995) (lf 58830516477995)) (lf 3359091)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10846928735012479320070) (lf 7895981168451274506268) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 647243) (lf 1117002666804314170) (lf 647243) (lf 647243)) (node (lf 7315693613) (lf 5534653800828964536328) (lf 7315693613) (lf 7315693613))) (node (node (lf 9887580933094851559428) (lf 94561892663307) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11879702699) (lf 8855446047466539712540) (lf 11879702699) (lf 11879702699)) (node (lf 1108007568621101266) (lf 7896161336625625464904) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 958549) (lf 6125012663782550487052) (lf 958549) (lf 958549))) (node (node (lf 14295474325) (lf 123151745237003) (lf 14295474325) (lf 14295474325)) (node (lf 1515703) (lf 1053967664244621352) (lf 1515703) (lf 1515703)) (node (lf 1810651) (lf 8634085152666482901082) (lf 1810651) (lf 1810651)) (node (lf 3195149) (lf 7453250302382673575962) (lf 3195149) (lf 3195149))) (node (node (lf 14832345243) (lf 1117009265149542484) (lf 14832345243) (lf 14832345243)) (node (lf 125907571875973) (lf 1008906378532044854) (lf 125907571875973) (lf 125907571875973)) (node (lf 1062977070778040516) (lf 1130534358420930582) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3342663) (lf 1071978769453793374) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7158066364012550996100) (lf 85765799510027) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 58827831877675) (lf 8855256896282189807644) (lf 58827831877675) (lf 58827831877675)) (node (lf 7584096273) (lf 1053962166686400570) (lf 7584096273) (lf 7584096273)) (node (lf 132507192090831) (lf 675614715594063880) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1695889) (lf 1080958477629521964) (lf 1695889) (lf 1695889)) (node (lf 91882494582086001678942224) (lf 100059450884136) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526963769417) (lf 9150566955237920948296) (lf 66526963769417) (lf 66526963769417)) (node (lf 1693419988264583256) (lf 8560054939110678544396) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7896026205551422750854) (lf 900825487919087680) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094124061) (lf 864785690750566444) (lf 4094124061) (lf 4094124061)) (node (lf 6376087639) (lf 9150639028225121796196) (lf 6376087639) (lf 6376087639)) (node (lf 3293463) (lf 747687702794911780) (lf 3293463) (lf 3293463))) (node (node (lf 14966579355) (lf 1026940571136852058) (lf 14966579355) (lf 14966579355)) (node (lf 7047028807) (lf 8043681236124437119030) (lf 7047028807) (lf 7047028807)) (node (lf 135255903977638) (lf 1130500274499485732) (lf 135255903977638) (lf 135255903977638)) (lf 3359063))) (node (node (node (lf 13221601413) (lf 94567328481320) (lf 13221601413) (lf 13221601413)) (node (lf 33538124898341) (lf 8265006121918684200988) (lf 33538124898341) (lf 33538124898341)) (node (lf 14430134419) (lf 8265042170506912530496) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363561) (lf 6494019600652427411464) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 139273) (lf 963870381587218443) (lf 139273) (lf 139273)) (node (lf 1466419) (lf 131948912001064) (lf 1466419) (lf 1466419)) (node (lf 136904298930377) (lf 9150548947436481200212) (lf 136904298930377) (lf 136904298930377)) (node (lf 1711431637323710524) (lf 6494019607249497178132) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1777801) (lf 1080969472745799744) (lf 1777801) (lf 1777801)) (node (lf 141300197695665) (lf 8633941012189639344172) (lf 141300197695665) (lf 141300197695665)) (node (lf 1843297) (lf 1130522262853320712) (lf 1843297) (lf 1843297)) (node (lf 3457321) (lf 999900283486847014) (lf 3457321) (lf 3457321))) (node (node (lf 1335331) (lf 1053967664244621323) (lf 1335331) (lf 1335331)) (node (lf 118760746287240) (lf 9150548930943806783542) (lf 118760746287240) (lf 118760746287240)) (node (lf 16175145161) (lf 138001058709546) (lf 16175145161) (lf 16175145161)) (lf 3457381))) (node (node (node (lf 9740205152083120300038) (lf 119856096297000) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 130304007577765) (lf 8634031075386093895708) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510599237829) (lf 8855401031261475225664) (lf 121510599237829) (lf 121510599237829)) (node (lf 811059) (lf 882780298453483528) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 1116992772475125814) (lf 10403111059) (lf 10403111059)) (node (lf 11946721428) (lf 963886874261880872) (lf 11946721428) (lf 11946721428)) (node (lf 122610245001371) (lf 8265123247394833252438) (lf 122610245001371) (lf 122610245001371)) (node (lf 17248821441) (lf 972878684648833046) (lf 17248821441) (lf 17248821441))) (node (node (lf 120407060603027) (lf 1080973871060746312) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042021443) (lf 8634058105779951190060) (lf 55531042021443) (lf 55531042021443)) (node (lf 15369789603) (lf 1130488178797658132) (lf 15369789603) (lf 15369789603)) (node (lf 3277119) (lf 7969876242132420296752) (lf 3277119) (lf 3277119))) (node (node (lf 55528088969251) (lf 774704900767809564) (lf 55528088969251) (lf 55528088969251)) (node (lf 15772377291) (lf 900825483422728250) (lf 15772377291) (lf 15772377291)) (node (lf 13355929156955920744490) (lf 138003608961118) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3408249)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 8633850931400998748188) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302214727) (lf 1026937269984591930) (lf 5302214727) (lf 5302214727)) (node (lf 15906726061) (lf 7453115184498247565320) (lf 15906726061) (lf 15906726061))) (node (node (lf 11611021453) (lf 900814492534374444) (lf 11611021453) (lf 11611021453)) (node (lf 16040452267) (lf 9150611967044938924060) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568621101206) (lf 8634031099575349706824) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 974935) (lf 7969687071156861091852) (lf 974935) (lf 974935))) (node (node (lf 10537312389) (lf 125353654517818) (lf 10537312389) (lf 10537312389)) (node (lf 16711622839) (lf 1117024657037197352) (lf 16711622839) (lf 16711622839)) (node (lf 15101304989) (lf 8855464095949909688410) (lf 15101304989) (lf 15101304989)) (node (lf 3162383) (lf 8781415875692177211418) (lf 3162383) (lf 3162383))) (node (node (lf 990878240020267148) (lf 1008923973604081750) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377182341) (lf 1116992771199549494) (lf 125908377182341) (lf 125908377182341)) (node (lf 1062977070777794724) (lf 1130496975293464602) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3260747) (lf 999917870841004102) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630585349) (lf 900805696441352220) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532267570048622602) (lf 954848888547131420) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12396716473472877395984) (lf 1053965465221333050) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 16040943823) (lf 6272586614173472079880) (lf 16040943823) (lf 16040943823))) (node (node (lf 1302663) (lf 1116987274916986924) (lf 1302663) (lf 1302663)) (node (lf 132503030849709) (lf 963870381587218472) (lf 132503030849709) (lf 132503030849709)) (node (lf 14564384981) (lf 9150593976835685220424) (lf 14564384981) (lf 14564384981)) (node (lf 141303956185305) (lf 8560081960708442816524) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1237129) (lf 963875882433953856) (lf 1237129) (lf 1237129)) (node (lf 4362559543) (lf 981879282807029804) (lf 4362559543) (lf 4362559543)) (node (lf 123710025195735) (lf 1130480481410842632) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293467) (lf 828759099465662500) (lf 3293467) (lf 3293467))) (node (node (lf 15100797085) (lf 1117012563415990362) (lf 15100797085) (lf 15100797085)) (node (lf 5973286981) (lf 8855337975369133785142) (lf 5973286981) (lf 5973286981)) (node (lf 62129454227497) (lf 1130514568150859812) (lf 62129454227497) (lf 62129454227497)) (lf 3440987))) (node (node (node (lf 1105927) (lf 9060171816) (lf 1105927) (lf 1105927)) (node (lf 33538393350181) (lf 7822320292945868685340) (lf 33538393350181) (lf 33538393350181)) (node (lf 1744981) (lf 9150485886046581620800) (lf 1744981) (lf 1744981)) (node (lf 141303419314353) (lf 8191120055436793167880) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 11879456909) (lf 1008906378532012043) (lf 11879456909) (lf 11879456909)) (node (lf 3959840787) (lf 981890277923356712) (lf 3959840787) (lf 3959840787)) (node (lf 9150593986187843240136) (lf 8855419056655101018196) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 2105581) (lf 882786895523250196) (lf 2105581) (lf 2105581))) (node (node (lf 1269787) (lf 1116998268757737483) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 8855337969871575646252) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348696) (lf 1130485979237498892) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3391789) (lf 8191327237512327004198) (lf 3391789) (lf 3391789))) (node (node (lf 6644129827) (lf 1080989262411497483) (lf 6644129827) (lf 6644129827)) (node (lf 1044953874296242312) (lf 8855419040162426601526) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 136904835899593) (lf 1130522265135022122) (lf 136904835899593) (lf 136904835899593)) (lf 3391851))) (node (node (node (lf 106507) (lf 125353654517800) (lf 106507) (lf 106507)) (node (lf 1062944631225090188) (lf 8265105201110486532124) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 990910679573217428) (lf 8855419045659984740416) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2023651) (lf 8560172030501967134728) (lf 2023651) (lf 2023651))) (node (node (lf 7748434236364146507923) (lf 105562444922938) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691307031) (lf 1117009263874179112) (lf 3691307031) (lf 3691307031)) (node (lf 9224371956933029609626) (lf 9150566962934502342742) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227907) (lf 8781532967083465801750) (lf 3227907) (lf 3227907))) (node (node (lf 981871590655615114) (lf 963886877550231636) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 11953940559313576148996) (lf 9150593961442522431532) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15772442819) (lf 1130514567077117972) (lf 15772442819) (lf 15772442819)) (node (lf 3440961) (lf 972885284000301124) (lf 3440961) (lf 3440961))) (node (node (lf 125905692565667) (lf 954848888546983964) (lf 125905692565667) (lf 125905692565667)) (node (lf 14832722117) (lf 1008911876090232890) (lf 14832722117) (lf 14832722117)) (node (lf 131407411765419) (lf 1130525565414785092) (lf 131407411765419) (lf 131407411765419)) (lf 3506553))))) (node (node (node (node (node (lf 155653) (lf 3391869) (lf 155653) (lf 155653)) (node (lf 15369281669) (lf 1080949679992406044) (lf 15369281669) (lf 15369281669)) (node (lf 129757137682628) (lf 954873077803057210) (lf 129757137682628) (lf 129757137682628)) (node (lf 9224435015574619766954) (lf 138004279394374) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1269899) (lf 131950724382760) (lf 1269899) (lf 1269899)) (node (lf 401455) (lf 8265123215508996046876) (lf 401455) (lf 401455)) (node (lf 52232775721031) (lf 9150593972437638709312) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056371) (lf 1071931485487415304) (lf 2056371) (lf 2056371))) (node (node (lf 1243039678052057092) (lf 116557561364538) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 828762948696850582) (lf 1117010363385823272) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6241869909) (lf 8634103164865969160278) (lf 6241869909) (lf 6241869909)) (node (lf 3482023) (lf 8781623039076013375510) (lf 3482023) (lf 3482023))) (node (node (lf 33537051025429) (lf 1026937269984591879) (lf 33537051025429) (lf 33537051025429)) (node (lf 15369543875) (lf 9150638997438796218412) (lf 15369543875) (lf 15369543875)) (node (lf 107598678076773038304280644) (lf 1130494776001740822) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178821) (lf 130854232637510) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597575) (lf 117656804573195) (lf 1597575) (lf 1597575)) (node (lf 26940786647049) (lf 7379517370382741323804) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449862223) (lf 1008923970718318650) (lf 7449862223) (lf 7449862223)) (node (lf 15906676909) (lf 666607516339306504) (lf 15906676909) (lf 15906676909))) (node (node (lf 253969) (lf 1008900883591462956) (lf 253969) (lf 253969)) (node (lf 35737416605737) (lf 94561892663336) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426882133) (lf 8412679177889687191624) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130743) (lf 828753600296828940) (lf 16712130743) (lf 16712130743))) (node (node (lf 10256777031044682629126) (lf 131950724382778) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4094124075) (lf 7896026213243641315372) (lf 4094124075) (lf 4094124075)) (node (lf 53332690034775) (lf 8634103170363527299168) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326223) (lf 972878684917268506) (lf 3326223) (lf 3326223))) (node (node (lf 253975) (lf 1080981565829988363) (lf 253975) (lf 253975)) (node (lf 12027664488512300269574) (lf 8265006136212335362102) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040878247) (lf 1130514567479771162) (lf 16040878247) (lf 16040878247)) (lf 3244369))) (node (node (node (lf 4630683653) (lf 981870490002604060) (lf 4630683653) (lf 4630683653)) (node (lf 1053937981860438154) (lf 1053928081825677340) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 6107619411) (lf 1117018059967332410) (lf 6107619411) (lf 6107619411)) (node (lf 62129856946225) (lf 828752500516749320) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1695919) (lf 864791188308672523) (lf 1695919) (lf 1695919)) (node (lf 132504104607889) (lf 1116992771199516712) (lf 132504104607889) (lf 132504104607889)) (node (lf 14564384969) (lf 9150639012831959007304) (lf 14564384969) (lf 14564384969)) (node (lf 1121531562716496056) (lf 8781559983183671934988) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1220745) (lf 1008911876090232843) (lf 1220745) (lf 1220745)) (node (lf 483375) (lf 1116987273641410604) (lf 483375) (lf 483375)) (node (lf 122610245099679) (lf 1130494775062216712) (lf 122610245099679) (lf 122610245099679)) (node (lf 3490077) (lf 972867685371658276) (lf 3490077) (lf 3490077))) (node (node (lf 1581213) (lf 1026943869671735392) (lf 1581213) (lf 1581213)) (node (lf 5973286921) (lf 8412670160794827784246) (lf 5973286921) (lf 5973286921)) (node (lf 66528037642281) (lf 138001058676774) (lf 66528037642281) (lf 66528037642281)) (lf 3408225))) (node (node (node (lf 1122439) (lf 105557411561483) (lf 1122439) (lf 1122439)) (node (lf 90673421238059478307651596) (lf 8633977032190565351452) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 102762974726248130400632900) (lf 8634031095177303195712) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153054011731804336) (lf 882806691161735176) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1543675923) (lf 1053942375476805643) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 954873077803057192) (lf 12282388627) (lf 12282388627)) (node (lf 12765570287955625001034) (lf 9150593983432754987092) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 909407) (lf 8781343815899115896854) (lf 909407) (lf 909407))) (node (node (lf 50031738724379) (lf 981894679258415176) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624713411) (lf 8634031084182186917932) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214564942040) (lf 1130500272888872972) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178801) (lf 1044936280029069354) (lf 3178801) (lf 3178801))) (node (node (lf 11476983971) (lf 1080992560946429963) (lf 11476983971) (lf 11476983971)) (node (lf 12175328513094792527882) (lf 9150593966940080570422) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 61030211084331) (lf 138000521019440) (lf 61030211084331) (lf 61030211084331)) (lf 3441009)))) (node (node (node (node (lf 286739) (lf 3506557) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 7084324429206577840156) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1062970471896088716) (lf 1026930672914726970) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7315742765) (lf 1130525566756962392) (lf 7315742765) (lf 7315742765))) (node (node (lf 24740957921293) (lf 819749693805658123) (lf 24740957921293) (lf 24740957921293)) (node (lf 385063) (lf 9150566931048665137180) (lf 385063) (lf 385063)) (node (lf 103367511432038939215151174) (lf 8855491103254022799424) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1126035161941164210) (lf 8560262102494514708488) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 117108525670547) (lf 119856096297018) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107986675685179542) (lf 1026943867054456872) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 6241820701) (lf 9150639020528540401750) (lf 6241820701) (lf 6241820701)) (node (lf 3227913) (lf 747682205236772890) (lf 3227913) (lf 3227913))) (node (node (lf 10478164998020038557708) (lf 1080980466318344203) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 13490495621) (lf 954863182198292534) (lf 13490495621) (lf 13490495621)) (node (lf 107598678076773038304034852) (lf 1130514567211335702) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3227975) (lf 999917876880851032) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335443) (lf 819740903148535836) (lf 1335443) (lf 1335443)) (node (lf 10920940892388331929608) (lf 8264961085922410414108) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 6510207049) (lf 1117010363385823290) (lf 6510207049) (lf 6510207049)) (node (lf 62129856929839) (lf 5682272789415183171592) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1187975) (lf 1026915282369413164) (lf 1187975) (lf 1187975)) (node (lf 62126769446953) (lf 1026915279751708712) (lf 62126769446953) (lf 62126769446953)) (node (lf 53332287332425) (lf 8265123239698251857992) (lf 53332287332425) (lf 53332287332425)) (node (lf 2039929) (lf 7453250294686092181516) (lf 2039929) (lf 2039929))) (node (node (lf 14429905047) (lf 136348770959418) (lf 14429905047) (lf 14429905047)) (node (lf 11584825526706189451290) (lf 8633895976193365557292) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 53332690001951) (lf 9150639026026098540640) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211543) (lf 8781650062872800903194) (lf 3211543) (lf 3211543))) (node (node (lf 1302679) (lf 1008926169741606919) (lf 1302679) (lf 1302679)) (node (lf 57729259987013) (lf 9150449851752004452406) (lf 57729259987013) (lf 57729259987013)) (node (lf 130857454813350) (lf 1130531060154433562) (lf 130857454813350) (lf 130857454813350)) (lf 3424597))) (node (node (node (lf 13221568645) (lf 1116978477548142603) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131685) (lf 7822284264148849655836) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 7822320312737077985344) (lf 14295916691) (lf 14295916691)) (node (lf 7584194665) (lf 828753600028393480) (lf 7584194665) (lf 7584194665))) (node (node (lf 3288473613) (lf 954863185621057590) (lf 3288473613) (lf 3288473613)) (node (lf 8855301943827497320592) (lf 123151745237032) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101272277) (lf 8412679184486756958292) (lf 15101272277) (lf 15101272277)) (node (lf 893021) (lf 6272640663966070390804) (lf 893021) (lf 893021))) (node (node (lf 14563844233) (lf 1053947874981527616) (lf 14563844233) (lf 14563844233)) (node (lf 1581121) (lf 8043645201829859950636) (lf 1581121) (lf 1581121)) (node (lf 1008928926708908190) (lf 1130511267736879112) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227943) (lf 101166210400294) (lf 3227943) (lf 3227943))) (node (node (lf 1843345) (lf 1117015861950873696) (lf 1843345) (lf 1843345)) (node (lf 128106595131529) (lf 8265105215404137693238) (lf 128106595131529) (lf 128106595131529)) (node (lf 16712016101) (lf 1130534359494672422) (lf 16712016101) (lf 16712016101)) (lf 3375461))) (node (node (node (lf 9740061023700435124228) (lf 116553870016523) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 97318390292621) (lf 8043735265026314502172) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974726248130400518164) (lf 8265105220901695832128) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974947) (lf 999900281473581064) (lf 974947) (lf 974947))) (node (node (lf 10403094675) (lf 1080963975456096310) (lf 10403094675) (lf 10403094675)) (node (lf 12349489316) (lf 1053952271081603112) (lf 12349489316) (lf 12349489316)) (node (lf 12765570287405265141786) (lf 8855491114249139077204) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 17249018049) (lf 8191147084731138834454) (lf 17249018049) (lf 17249018049))) (node (node (lf 85232590957989897477251082) (lf 1053952273028038728) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15235375299) (lf 8412679162496524402732) (lf 15235375299) (lf 15235375299)) (node (lf 1876195) (lf 1130525561656688652) (lf 1876195) (lf 1876195)) (node (lf 3391803) (lf 1044936280431722544) (lf 3391803) (lf 3391803))) (node (node (lf 15235113123) (lf 1117024658043895920) (lf 15235113123) (lf 15235113123)) (node (lf 15772278987) (lf 8855491097756464660534) (lf 15772278987) (lf 15772278987)) (node (lf 13355938164705535475786) (lf 1130534360165761072) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3391859)))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 12282290339) (lf 8043555121041219354652) (lf 12282290339) (lf 12282290339)) (node (lf 647239) (lf 963886874261880890) (lf 647239) (lf 647239)) (node (lf 16175177963) (lf 5682227753418909384712) (lf 16175177963) (lf 16175177963))) (node (node (lf 9887652990688889487364) (lf 94567328596012) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879702695) (lf 9150593952646429409308) (lf 11879702695) (lf 11879702695)) (node (lf 999917878962176150) (lf 8043735289215570313288) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 991351) (lf 6272586616372495335436) (lf 991351) (lf 991351))) (node (node (lf 1220741) (lf 123154631229498) (lf 1220741) (lf 1220741)) (node (lf 16711622839) (lf 1080989262411497512) (lf 16711622839) (lf 16711622839)) (node (lf 14832853149) (lf 8855446081551400173658) (lf 14832853149) (lf 14832853149)) (node (lf 3244301) (lf 7969759136447480545306) (lf 3244301) (lf 3244301))) (node (node (lf 86322065875085) (lf 981902375571374166) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369674949) (lf 1026920777309962294) (lf 15369674949) (lf 15369674949)) (node (lf 1062977070778040484) (lf 1130493676758532122) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3162443) (lf 972885277557702724) (lf 3162443) (lf 3162443)))) (node (node (node (lf 872488965) (lf 85771235573788) (lf 872488965) (lf 872488965)) (node (lf 58827831894059) (lf 9150404801462079504412) (lf 58827831894059) (lf 58827831894059)) (node (lf 1513262256589701136) (lf 1080983764853276730) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 132507192090799) (lf 7453160220494521352200) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1302667) (lf 1080958476085461003) (lf 1302667) (lf 1302667)) (node (lf 91882494649641645491191824) (lf 864791188308672552) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 123709622509781) (lf 8412724213885960978504) (lf 123709622509781) (lf 123709622509781)) (node (lf 1693419988130267224) (lf 8781415867995595816972) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1237141) (lf 954868683179196480) (lf 1237141) (lf 1237141)) (node (lf 4362575917) (lf 900814488306401324) (lf 4362575917) (lf 4362575917)) (node (lf 6376087631) (lf 9150666049822886068324) (lf 6376087631) (lf 6376087631)) (node (lf 3326231) (lf 7969741127546529169444) (lf 3326231) (lf 3326231))) (node (node (lf 14966579351) (lf 1053962168901124186) (lf 14966579351) (lf 14966579351)) (node (lf 4899528713) (lf 8265042165009354391606) (lf 4899528713) (lf 4899528713)) (node (lf 1908841) (lf 138001058660388) (lf 1908841) (lf 1908841)) (lf 3490135))) (node (node (node (lf 11074183301) (lf 100064618266664) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 8412580074508629049372) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569923) (lf 8412616123096857378880) (lf 14698569923) (lf 14698569923)) (node (lf 132507192074417) (lf 828755799051681800) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 401425) (lf 963870385144250422) (lf 401425) (lf 401425)) (node (lf 3959873587) (lf 136347495383080) (lf 3959873587) (lf 3959873587)) (node (lf 15101272265) (lf 8265123246295321624660) (lf 15101272265) (lf 15101272265)) (node (lf 2105595) (lf 7969759133148945661972) (lf 2105595) (lf 2105595))) (node (node (lf 1777849) (lf 1080969471201902603) (lf 1777849) (lf 1777849)) (node (lf 17248559289) (lf 8855301941074556616748) (lf 17248559289) (lf 17248559289)) (node (lf 53332690051161) (lf 1130525561388253192) (lf 53332690051161) (lf 53332690051161)) (node (lf 3195179) (lf 1044936279760633894) (lf 3195179) (lf 3195179))) (node (node (lf 2617548835) (lf 1053967666459263076) (lf 2617548835) (lf 2617548835)) (node (lf 127556839309448) (lf 8265123229802647207990) (lf 127556839309448) (lf 127556839309448)) (node (lf 16712016073) (lf 1130511270018580522) (lf 16712016073) (lf 16712016073)) (lf 3506533))) (node (node (node (lf 13490069641) (lf 123154362794024) (lf 13490069641) (lf 13490069641)) (node (lf 130303739076749) (lf 8855392004271011168284) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311307415701) (lf 8265123235300205346880) (lf 119311307415701) (lf 119311307415701)) (node (lf 679987) (lf 7453367386077380771848) (lf 679987) (lf 679987))) (node (node (lf 14161207443) (lf 105557411708935) (lf 14161207443) (lf 14161207443)) (node (lf 12349374612) (lf 1008922871206674472) (lf 12349374612) (lf 12349374612)) (node (lf 120410684874907) (lf 8412697199984778100822) (lf 120410684874907) (lf 120410684874907)) (node (lf 1157561459784024256) (lf 999900282413105174) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 120407194820755) (lf 1117002667811340360) (lf 120407194820755) (lf 120407194820755)) (node (lf 55531042054213) (lf 8855419034664868462636) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925347) (lf 1130496974890811412) (lf 1925347) (lf 1925347)) (node (lf 3309887) (lf 972874282441424944) (lf 3309887) (lf 3309887))) (node (node (lf 55528357437477) (lf 819740897712603164) (lf 55528357437477) (lf 55528357437477)) (node (lf 129206509461699) (lf 954868679756480570) (lf 129206509461699) (lf 129206509461699)) (node (lf 13355938164155175485482) (lf 138004682702958) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3424633)))) (node (node (node (node (lf 1597573) (lf 100064886702087) (lf 1597573) (lf 1597573)) (node (lf 57727112241189) (lf 8855211860285916020764) (lf 57727112241189) (lf 57727112241189)) (node (lf 6375989323) (lf 1053958868151468090) (lf 6375989323) (lf 6375989323)) (node (lf 16175177957) (lf 7969624018563054534664) (lf 16175177957) (lf 16175177957))) (node (node (lf 10537246853) (lf 900814492802809900) (lf 10537246853) (lf 10537246853)) (node (lf 16040452263) (lf 8855491083462813499420) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568553951382) (lf 8855392028460266979400) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 974903) (lf 8191048000041778364428) (lf 974903) (lf 974903))) (node (node (lf 14295474325) (lf 128649974464523) (lf 14295474325) (lf 14295474325)) (node (lf 1581241) (lf 819749694074175532) (lf 1581241) (lf 1581241)) (node (lf 1810645) (lf 9150612001129799385178) (lf 1810645) (lf 1810645)) (node (lf 3211535) (lf 828759098794573850) (lf 3211535) (lf 3211535))) (node (node (lf 1302559) (lf 1026938369496236043) (lf 1302559) (lf 1302559)) (node (lf 8412670170696942895236) (lf 7379562420672666271798) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040927459) (lf 1130500273828397082) (lf 16040927459) (lf 16040927459)) (node (lf 3293515) (lf 1044953867785797702) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1409392645) (lf 900805696709787676) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 963856087936090140) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728595) (lf 1080987063388209210) (lf 1728595) (lf 1728595)) (node (lf 16040943791) (lf 693629114103578632) (lf 16040943791) (lf 16040943791))) (node (node (lf 1433735) (lf 100064618299446) (lf 1433735) (lf 1433735)) (node (lf 132504104607919) (lf 981884780365135912) (lf 132504104607919) (lf 132504104607919)) (node (lf 123709622509769) (lf 8634103157169387765832) (lf 123709622509769) (lf 123709622509769)) (node (lf 136904835801273) (lf 8781442889593360089100) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1515671) (lf 963875879145439243) (lf 1515671) (lf 1515671)) (node (lf 532539) (lf 1008900880973905964) (lf 532539) (lf 532539)) (node (lf 123710025195727) (lf 1130484879457419272) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375389) (lf 7969786163542802956324) (lf 3375389) (lf 3375389))) (node (node (lf 1581215) (lf 1117012562409111563) (lf 1581215) (lf 1581215)) (node (lf 7047028805) (lf 9150485880549023481910) (lf 7047028805) (lf 7047028805)) (node (lf 66527500738633) (lf 1130525563267301412) (lf 66527500738633) (lf 66527500738633)) (lf 3473755))) (node (node (node (lf 73735) (lf 3892641803) (lf 73735) (lf 73735)) (node (lf 26941055082509) (lf 7896107269240841109532) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132995625029) (lf 7896161332227578953792) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153054011731837160) (lf 828759097586614280) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1187977) (lf 1008906381418037302) (lf 1187977) (lf 1187977)) (node (lf 1499315) (lf 1008911876090232872) (lf 1499315) (lf 1499315)) (node (lf 1794139) (lf 9150566961834990714964) (lf 1794139) (lf 1794139)) (node (lf 2105565) (lf 972858889278636052) (lf 2105565) (lf 2105565))) (node (node (lf 32437673631771) (lf 1116998270033264704) (lf 32437673631771) (lf 32437673631771)) (node (lf 4765294659) (lf 7896161321232462676012) (lf 4765294659) (lf 4765294659)) (node (lf 15101321437) (lf 1130488178260787212) (lf 15101321437) (lf 15101321437)) (node (lf 3440941) (lf 8781623047872106397734) (lf 3440941) (lf 3440941))) (node (node (lf 11208532131) (lf 1080989264223535204) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 9150566945342316298294) (lf 1663051) (lf 1663051)) (node (lf 136905372803273) (lf 1130525563669954602) (lf 136905372803273) (lf 136905372803273)) (lf 3441003))) (node (node (node (lf 221195) (lf 128651921014824) (lf 221195) (lf 221195)) (node (lf 1062946280693858444) (lf 8412679153700431380508) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 972894631594852500) (lf 9150566950839874437184) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2023635) (lf 909801896486158344) (lf 2023635) (lf 2023635))) (node (node (lf 1220629) (lf 109960223064122) (lf 1220629) (lf 1220629)) (node (lf 7986405415) (lf 981902372551442472) (lf 7986405415) (lf 7986405415)) (node (lf 9224362949183415074970) (lf 8412724221582542372950) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3252619) (lf 972859988790263830) (lf 3252619) (lf 3252619))) (node (node (lf 981870491076804746) (lf 963886874261880843) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 13490495683) (lf 8634103141776224976940) (lf 13490495683) (lf 13490495683)) (node (lf 15772442787) (lf 1130525562193559572) (lf 15772442787) (lf 15772442787)) (node (lf 3473729) (lf 1044942878038360132) (lf 3473729) (lf 3473729))) (node (node (lf 15369281699) (lf 963856087935942684) (lf 15369281699) (lf 15369281699)) (node (lf 13624713357) (lf 1026926274868150330) (lf 13624713357) (lf 13624713357)) (node (lf 129207851638955) (lf 1130534361507938372) (lf 129207851638955) (lf 129207851638955)) (lf 3539321))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 1026915284114751620) (lf 1116978477548240924) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120959836651660) (lf 963880277192015930) (lf 120959836651660) (lf 120959836651660)) (node (lf 1941613) (lf 138004682096710) (lf 1941613) (lf 1941613))) (node (node (lf 1400971) (lf 136348502523944) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 8412697168098940895260) (lf 3154468903) (lf 3154468903)) (node (lf 52232775720983) (lf 8634103152771341254720) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859795) (lf 7969903241739952013320) (lf 1859795) (lf 1859795))) (node (node (lf 1220755) (lf 117656804573242) (lf 1220755) (lf 1220755)) (node (lf 1107986675685277862) (lf 1008926169741606952) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 6241869853) (lf 8855464093750886432854) (lf 6241869853) (lf 6241869853)) (node (lf 3514795) (lf 8781650060673777647638) (lf 3514795) (lf 3514795))) (node (node (lf 10478164998020038606868) (lf 1026937269984591883) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 125908377182403) (lf 9150666019036560490540) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678076773038304280612) (lf 1130496975025029142) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3342661) (lf 972888582535184458) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1204363) (lf 123154362793995) (lf 1204363) (lf 1204363)) (node (lf 57727112224777) (lf 7822239228152575868956) (lf 57727112224777) (lf 57727112224777)) (node (lf 14966972619) (lf 1026938369496236090) (lf 14966972619) (lf 14966972619)) (node (lf 1941677) (lf 7453151213295266594824) (lf 1941677) (lf 1941677))) (node (node (lf 647199) (lf 1008900880973791243) (lf 647199) (lf 647199)) (node (lf 62125695672361) (lf 864785690750451752) (lf 62125695672361) (lf 62125695672361)) (node (lf 53332287348809) (lf 8634040106774604464200) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023639) (lf 747674508655378444) (lf 2023639) (lf 2023639))) (node (node (lf 10256777044238822162438) (lf 136347495383047) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4094124059) (lf 8043600165833586163756) (lf 4094124059) (lf 4094124059)) (node (lf 6510338139) (lf 8855464099248444571744) (lf 6510338139) (lf 6510338139)) (node (lf 3178773) (lf 999900282681540634) (lf 3178773) (lf 3178773))) (node (node (lf 6375596055) (lf 1117010364392734806) (lf 6375596055) (lf 6375596055)) (node (lf 1646665) (lf 8412580088802280210486) (lf 1646665) (lf 1646665)) (node (lf 16577847463) (lf 1130522264061280282) (lf 16577847463) (lf 16577847463)) (lf 3342673))) (node (node (node (lf 4630814725) (lf 1008892087766876188) (lf 4630814725) (lf 4630814725)) (node (lf 1053936882281627786) (lf 1080949679992553500) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14430150867) (lf 1080992560946430010) (lf 14430150867) (lf 14430150867)) (node (lf 7584211049) (lf 7453223270889304653832) (lf 7584211049) (lf 7584211049))) (node (node (lf 7600842271574581133446) (lf 864791193341919286) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 864788446912544912) (lf 105557411708968) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16711885015) (lf 9150666034429723279432) (lf 16711885015) (lf 16711885015)) (node (lf 1153058409375531192) (lf 8781623033578455236620) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1515669) (lf 1026926277217255488) (lf 1515669) (lf 1515669)) (node (lf 483359) (lf 7379562415175108132908) (lf 483359) (lf 483359)) (node (lf 1008928926708973774) (lf 1130496974085505032) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3522845) (lf 828755801064947750) (lf 3522845) (lf 3522845))) (node (node (lf 1843357) (lf 1053965467167572064) (lf 1843357) (lf 1843357)) (node (lf 7047028745) (lf 8855392018564662329398) (lf 7047028745) (lf 7047028745)) (node (lf 62129453998121) (lf 137999849930790) (lf 62129453998121) (lf 62129453998121)) (lf 3440993))) (node (node (node (lf 1237127) (lf 105562444922920) (lf 1237127) (lf 1237127)) (node (lf 90673421238057828838834188) (lf 8855337961075482624028) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 102762974726248130400632852) (lf 8855392024062220468288) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153054011597586608) (lf 101164197134344) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1812111379) (lf 1053942377691824182) (lf 1812111379) (lf 1812111379)) (node (lf 12416606373) (lf 963880277192015912) (lf 12416606373) (lf 12416606373)) (node (lf 12765570287955625000986) (lf 8634103163766457532500) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 210014640652382) (lf 828752501456273430) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 50031738740763) (lf 1008916276754251848) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161584323) (lf 8855392013067104190508) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 1130511268005314572) (lf 1859683) (lf 1859683)) (node (lf 3309873) (lf 101166881488944) (lf 3309873) (lf 3309873))) (node (node (lf 12013854883) (lf 1080992562758418538) (lf 12013854883) (lf 12013854883)) (node (lf 12175328519692063694858) (lf 8634103147273783115830) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 59930564976683) (lf 1130514568956166192) (lf 59930564976683) (lf 59930564976683)) (lf 3457393)))) (node (node (node (node (lf 548883) (lf 3539325) (lf 548883) (lf 548883)) (node (lf 10846892702916925472774) (lf 7379472334386467536924) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 129757137633420) (lf 1053952271081603130) (lf 129757137633420) (lf 129757137633420)) (node (lf 7584194661) (lf 1130531064717836382) (lf 7584194661) (lf 7584194661))) (node (node (lf 24740957888517) (lf 819749699509993516) (lf 24740957888517) (lf 24740957888517)) (node (lf 7449468967) (lf 8412724189696705167388) (lf 7449468967) (lf 7449468967)) (node (lf 103367511405016791359471638) (lf 9150639008433912496192) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 991349) (lf 8781623031379431981064) (lf 991349) (lf 991349))) (node (node (lf 14295408787) (lf 123151745236999) (lf 14295408787) (lf 14295408787)) (node (lf 1107986125593821334) (lf 1080987063388209192) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101305051) (lf 9150666042126304673878) (lf 15101305051) (lf 15101305051)) (node (lf 3293449) (lf 6494019610548032061466) (lf 3293449) (lf 3293449))) (node (node (lf 10537361557) (lf 1117009264881107028) (lf 10537361557) (lf 10537361557)) (node (lf 125908377215173) (lf 963870381587251254) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307766132901) (lf 1130525562327777302) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260743) (lf 1044953873154637912) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597587) (lf 819740903416971292) (lf 1597587) (lf 1597587)) (node (lf 10920940892388331913224) (lf 8412535038512355262492) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 7584096329) (lf 1008926169741606970) (lf 7584096329) (lf 7584096329)) (node (lf 7584211023) (lf 6272568599774962565128) (lf 7584211023) (lf 7584211023))) (node (node (lf 1302673) (lf 1053936877918584843) (lf 1302673) (lf 1302673)) (node (lf 62125695639569) (lf 1080958476085461032) (lf 62125695639569) (lf 62125695639569)) (node (lf 66526963769429) (lf 8412697192288196706376) (lf 66526963769429) (lf 66526963769429)) (node (lf 13872496543863466164312) (lf 7969759128750899150860) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 118209782145171) (lf 900825487650652224) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575931) (lf 8855256905078282829868) (lf 4362575931) (lf 4362575931)) (node (lf 6510338127) (lf 9150666047623862812768) (lf 6510338127) (lf 6510338127)) (node (lf 3227927) (lf 6272640672762163413028) (lf 3227927) (lf 3227927))) (node (node (lf 1826975) (lf 1008926169741606923) (lf 1826975) (lf 1826975)) (node (lf 40136939708425) (lf 7822320307239519846454) (lf 40136939708425) (lf 40136939708425)) (node (lf 135255501324454) (lf 1130534358689366042) (lf 135255501324454) (lf 135255501324454)) (lf 3473749))) (node (node (node (lf 10000375941) (lf 1116978478823964700) (lf 10000375941) (lf 10000375941)) (node (lf 33538393350187) (lf 7896071240443822080028) (lf 33538393350187) (lf 33538393350187)) (node (lf 14698602707) (lf 7896107289032050409536) (lf 14698602707) (lf 14698602707)) (node (lf 7584161841) (lf 747672309632122888) (lf 7584161841) (lf 7584161841))) (node (node (lf 139277) (lf 954863185889493046) (lf 139277) (lf 139277)) (node (lf 1080969475564880016) (lf 125351036928040) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14564368585) (lf 8634040113371674230868) (lf 14564368585) (lf 14564368585)) (node (lf 892989) (lf 828753600833699860) (lf 892989) (lf 892989))) (node (node (lf 14564139157) (lf 1053947873035026443) (lf 14564139157) (lf 14564139157)) (node (lf 175926223011888) (lf 8265006130714777223212) (lf 175926223011888) (lf 175926223011888)) (node (lf 1008928926440472734) (lf 137997836664840) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3260711) (lf 909828290939273254) (lf 3260711) (lf 3260711))) (node (node (lf 1843393) (lf 1117015860944044043) (lf 1843393) (lf 1843393)) (node (lf 128107668906121) (lf 8412679167994082541622) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241481) (lf 1130500274902138922) (lf 15638241481) (lf 15638241481)) (lf 3391845))) (node (node (node (lf 9740205138888510980100) (lf 117656804573224) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 95119232770189) (lf 8265096193911231774748) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307530437) (lf 8412679173491640680512) (lf 119311307530437) (lf 119311307530437)) (node (lf 974931) (lf 1044936277747367944) (lf 974931) (lf 974931))) (node (node (lf 12013707411) (lf 1116992772206690358) (lf 12013707411) (lf 12013707411)) (node (lf 12349489300) (lf 1080973869248479272) (lf 12349489300) (lf 12349489300)) (node (lf 122610245066955) (lf 9150639019429028773972) (lf 122610245066955) (lf 122610245066955)) (node (lf 17248952545) (lf 8781442895090918227990) (lf 17248952545) (lf 17248952545))) (node (node (lf 85232590957989897410068490) (lf 1053952273296474184) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1017928978064244931) (lf 8634040091381441675308) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15772459235) (lf 1130534357749841932) (lf 15772459235) (lf 15772459235)) (node (lf 3522875) (lf 1071957878195994672) (lf 3522875) (lf 3522875))) (node (node (lf 8338730055520019054755) (lf 1117024657037197323) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698504387) (lf 9150639002936354357302) (lf 14698504387) (lf 14698504387)) (node (lf 13355938164705535475754) (lf 138002266783818) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 1138821) (lf 1138821)) (node (lf 819750800901554310) (lf 8264916049926136627228) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 778319) (lf 981901273039798330) (lf 778319) (lf 778319)) (node (lf 15906726117) (lf 828739306377019400) (lf 15906726117) (lf 15906726117))) (node (node (lf 95118293082253) (lf 864785690750451723) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040468655) (lf 8634103132980131954716) (lf 16040468655) (lf 16040468655)) (node (lf 9076798002144061571222) (lf 8265096218100487585864) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147479) (lf 828747003226963980) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295408773) (lf 125351036928007) (lf 14295408773) (lf 14295408773)) (node (lf 12953526455) (lf 1117018059967332392) (lf 12953526455) (lf 12953526455)) (node (lf 15101305045) (lf 9150593986731289870426) (lf 15101305045) (lf 15101305045)) (node (lf 3293453) (lf 8191120065332397817882) (lf 3293453) (lf 3293453))) (node (node (lf 10537312397) (lf 981902375839809622) (lf 10537312397) (lf 10537312397)) (node (lf 14295801989) (lf 1053942375476838454) (lf 14295801989) (lf 14295801989)) (node (lf 1044961022799544484) (lf 1130494776270176282) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3195211) (lf 999906875724578884) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409359877) (lf 864776899422322716) (lf 1409359877) (lf 1409359877)) (node (lf 58827831861283) (lf 864776894657544220) (lf 58827831861283) (lf 58827831861283)) (node (lf 1513271052682723344) (lf 1117012562409111610) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 16175194319) (lf 7969669054559328321544) (lf 16175194319) (lf 16175194319))) (node (node (lf 1433739) (lf 1080958477897957420) (lf 1433739) (lf 1433739)) (node (lf 91882494649641645491159056) (lf 900819985864507432) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 119311441764553) (lf 8634085142770878251080) (lf 119311441764553) (lf 119311441764553)) (node (lf 141303956299993) (lf 828759097855049740) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10134659209) (lf 954868679756480523) (lf 10134659209) (lf 10134659209)) (node (lf 4362575901) (lf 954857684640153644) (lf 4362575901) (lf 4362575901)) (node (lf 6376054863) (lf 9150666053121420951658) (lf 6376054863) (lf 6376054863)) (node (lf 3195163) (lf 6494019616045590200356) (lf 3195163) (lf 3195163))) (node (node (lf 1302685) (lf 1080983764853276683) (lf 1302685) (lf 1302685)) (node (lf 48933166964745) (lf 8412616117599299239990) (lf 48933166964745) (lf 48933166964745)) (node (lf 66528037642341) (lf 1130511269615927332) (lf 66528037642341) (lf 66528037642341)) (lf 3359067))) (node (node (node (lf 13221666949) (lf 100059182333963) (lf 13221666949) (lf 13221666949)) (node (lf 33538124898317) (lf 8855301932278463594524) (lf 33538124898317) (lf 33538124898317)) (node (lf 14698569875) (lf 8633977051981774651456) (lf 14698569875) (lf 14698569875)) (node (lf 141303419363505) (lf 765686708141637640) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 9731940489) (lf 981884783653765174) (lf 9731940489) (lf 9731940489)) (node (lf 3691405331) (lf 900825483422728232) (lf 3691405331) (lf 3691405331)) (node (lf 16711950553) (lf 8412697198885266473044) (lf 16711950553) (lf 16711950553)) (node (lf 2056429) (lf 101165002440724) (lf 2056429) (lf 2056429))) (node (node (lf 14564139145) (lf 1080969473014235200) (lf 14564139145) (lf 14564139145)) (node (lf 17248559281) (lf 9150449846254446313516) (lf 17248559281) (lf 17248559281)) (node (lf 6510338141) (lf 1130531058946473992) (lf 6510338141) (lf 6510338141)) (node (lf 3244331) (lf 882796791127900198) (lf 3244331) (lf 3244331))) (node (node (lf 2885984291) (lf 1080989262411497479) (lf 2885984291) (lf 2885984291)) (node (lf 1044953874296242312) (lf 8412697182392592056374) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 136905372803301) (lf 138000118366250) (lf 136905372803301) (lf 136905372803301)) (lf 3539301))) (node (node (node (lf 900799099506311300) (lf 125353386082344) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1062946280693907620) (lf 9150539909450900865052) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510330671253) (lf 8412697187890150195264) (lf 121510330671253) (lf 121510330671253)) (node (lf 13651122103079349665842) (lf 7969876220142187741192) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 12013756563) (lf 105562176487482) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 1026937269984591912) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 8634058128869695373398) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3187075) (lf 1071957876451164182) (lf 3187075) (lf 3187075))) (node (node (lf 711654513434574986) (lf 1117002668079775816) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55531042021381) (lf 8412724198492798189612) (lf 55531042021381) (lf 55531042021381)) (node (lf 1859779) (lf 1130500273425743892) (lf 1859779) (lf 1859779)) (node (lf 3350935) (lf 8191327243009885143088) (lf 3350935) (lf 3350935))) (node (node (lf 10773348921001831055364) (lf 85765799608348) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 129207314768067) (lf 963875879145439290) (lf 129207314768067) (lf 129207314768067)) (node (lf 130307900137643) (lf 138001863196740) (lf 130307900137643) (lf 130307900137643)) (lf 3449251)))) (node (node (node (node (lf 1138823) (lf 100064618266635) (lf 1138823) (lf 1138823)) (node (lf 26940786663433) (lf 9150359765465805717532) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731147) (lf 1080980466318344250) (lf 7449731147) (lf 7449731147)) (node (lf 1974509) (lf 8190984947447971807240) (lf 1974509) (lf 1974509))) (node (node (lf 11610988677) (lf 954857684640038923) (lf 11610988677) (lf 11610988677)) (node (lf 1450033) (lf 9150638988642703196188) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 9150539933640156676168) (lf 1777753) (lf 1777753)) (node (lf 7986667575) (lf 8781343810401557757964) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295408773) (lf 128652189450298) (lf 14295408773) (lf 14295408773)) (node (lf 16711688377) (lf 7084369473998944649260) (lf 16711688377) (lf 16711688377)) (node (lf 14832803997) (lf 8855491117547673960538) (lf 14832803997) (lf 14832803997)) (node (lf 3244303) (lf 7969786158045244817434) (lf 3244303) (lf 3244303))) (node (node (lf 2080595991) (lf 1026938372113596502) (lf 2080595991) (lf 2080595991)) (node (lf 98530627489893313900199942) (lf 7822284278442500816950) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577847529) (lf 138001058578458) (lf 16577847529) (lf 16577847529)) (node (lf 3342667) (lf 1044957166320730182) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483134469) (lf 954848891969896476) (lf 2483134469) (lf 2483134469)) (node (lf 129204361732267) (lf 981870486714007580) (lf 129204361732267) (lf 129204361732267)) (node (lf 5839167571) (lf 1117015860944044090) (lf 5839167571) (lf 5839167571)) (node (lf 1080995317913600174) (lf 7453178234893030866952) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1695879) (lf 100059450884107) (lf 1695879) (lf 1695879)) (node (lf 106114751766673) (lf 1008906378532012072) (lf 106114751766673) (lf 106114751766673)) (node (lf 136904298930391) (lf 8855464086054305038408) (lf 136904298930391) (lf 136904298930391)) (node (lf 1153058410315186392) (lf 909828289194442764) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1777815) (lf 981890280943468608) (lf 1777815) (lf 1777815)) (node (lf 4362526767) (lf 1026915279751823404) (lf 4362526767) (lf 4362526767)) (node (lf 123710025195679) (lf 1130485978969063432) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391773) (lf 8560081973902582349860) (lf 3391773) (lf 3391773))) (node (node (lf 1843359) (lf 1026943867054456839) (lf 1843359) (lf 1843359)) (node (lf 4899512329) (lf 7896161326730020814902) (lf 4899512329) (lf 4899512329)) (node (lf 66527500738601) (lf 1130534359360454692) (lf 66527500738601) (lf 66527500738601)) (lf 3490139))) (node (node (node (lf 188423) (lf 9328607272) (lf 188423) (lf 188423)) (node (lf 90671650296583557193433100) (lf 8043681221830785957916) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 51133264076869) (lf 8043735284817523802176) (lf 51133264076869) (lf 51133264076869)) (node (lf 9445818464107210014896) (lf 7231916385199915925512) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 11879456905) (lf 1026920777309929483) (lf 11879456905) (lf 11879456905)) (node (lf 1466531) (lf 1026926274868150312) (lf 1466531) (lf 1466531)) (node (lf 52233044189259) (lf 8412724220483030745172) (lf 52233044189259) (lf 52233044189259)) (node (lf 1941725) (lf 6272586621870053474326) (lf 1941725) (lf 1941725))) (node (node (lf 50029859676187) (lf 954873081225707592) (lf 50029859676187) (lf 50029859676187)) (node (lf 5033730115) (lf 8043735273822407524396) (lf 5033730115) (lf 5033730115)) (node (lf 15101321433) (lf 1130493675819008012) (lf 15101321433) (lf 15101321433)) (node (lf 3457325) (lf 828759099868315690) (lf 3457325) (lf 3457325))) (node (node (lf 11476967587) (lf 1117018059967332363) (lf 11476967587) (lf 11476967587)) (node (lf 58829979639883) (lf 8412724203990356328502) (lf 58829979639883) (lf 58829979639883)) (node (lf 1117024664621449416) (lf 1130531061228175402) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3457387))) (node (node (node (lf 352267) (lf 128649974317067) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 8634040082585348653084) (lf 1433647) (lf 1433647)) (node (lf 990909030104334484) (lf 8412724209487914467392) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023603) (lf 972852292208869384) (lf 2023603) (lf 2023603))) (node (node (lf 46731190509587) (lf 109960491499578) (lf 46731190509587) (lf 46731190509587)) (node (lf 11437512780695877238806) (lf 1008923970718318632) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9224371956382669815962) (lf 8634085150467459645526) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3285391) (lf 1071939182068809750) (lf 3285391) (lf 3285391))) (node (node (lf 981871590588432522) (lf 963886877818667092) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111478853827) (lf 8855464070661142249516) (lf 117111478853827) (lf 117111478853827)) (node (lf 1876069) (lf 1130534358286712852) (lf 1876069) (lf 1876069)) (node (lf 3506497) (lf 118759604551750) (lf 3506497) (lf 3506497))) (node (node (lf 11611185285) (lf 981870486713860124) (lf 11611185285) (lf 11611185285)) (node (lf 15906463885) (lf 1053947873035026490) (lf 15906463885) (lf 15906463885)) (node (lf 9224444023324234498250) (lf 138002265882694) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3187075))))) (node (node (node (node (node (lf 548869) (lf 3441021) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 6715389547731715719196) (lf 1368103) (lf 1368103)) (node (lf 129755929673868) (lf 981894675969933370) (lf 129755929673868) (lf 129755929673868)) (node (lf 7584194667) (lf 1130525565817438282) (lf 7584194667) (lf 7584194667))) (node (node (lf 1663115) (lf 136348770959400) (lf 1663115) (lf 1663115)) (node (lf 385067) (lf 8634058096983858167836) (lf 385067) (lf 385067)) (node (lf 48934106488855) (lf 8855464081656258527296) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859763) (lf 8191264170624869285896) (lf 1859763) (lf 1859763))) (node (node (lf 14295408787) (lf 117657073008698) (lf 14295408787) (lf 14295408787)) (node (lf 1107986675685277846) (lf 1026940568519524392) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 6510321749) (lf 9150611998930776129622) (lf 6510321749) (lf 6510321749)) (node (lf 3178761) (lf 6272640667264605274138) (lf 3178761) (lf 3178761))) (node (node (lf 10478164998020038606860) (lf 1053958870366240852) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 14295834821) (lf 864791188308705334) (lf 14295834821) (lf 14295834821)) (node (lf 107598678058756990325784612) (lf 1130500273559961622) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3162439) (lf 999910180299456586) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335435) (lf 85770966990876) (lf 1335435) (lf 1335435)) (node (lf 57727649128457) (lf 7896026204447548293148) (lf 57727649128457) (lf 57727649128457)) (node (lf 16040714443) (lf 1053959967663112250) (lf 16040714443) (lf 16040714443)) (node (lf 1957999) (lf 7969660047360073564168) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044590002182) (lf 1026915279751708679) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62126769446957) (lf 981879282806915112) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526963769431) (lf 8855401035659521736776) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023607) (lf 6494019602851450667020) (lf 2023607) (lf 2023607))) (node (node (lf 84023517546408279781031942) (lf 136348502523962) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3959840811) (lf 8264961094718503436332) (lf 3959840811) (lf 3959840811)) (node (lf 53332690001999) (lf 9150612004428334268512) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195157) (lf 1044936278955327514) (lf 3195157) (lf 3195157))) (node (node (lf 778271) (lf 1117010363385823243) (lf 778271) (lf 778271)) (node (lf 4899528773) (lf 8633941017687197483062) (lf 4899528773) (lf 4899528773)) (node (lf 135255904026850) (lf 999883787524096026) (lf 135255904026850) (lf 135255904026850)) (lf 3375445))) (node (node (node (lf 9463472261) (lf 1053928084040663068) (lf 9463472261) (lf 9463472261)) (node (lf 1053937981793255562) (lf 1116978477548388380) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14698586323) (lf 1117021358502264890) (lf 14698586323) (lf 14698586323)) (node (lf 62129856913457) (lf 7969732104954111623176) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1187857) (lf 900819990092513334) (lf 1187857) (lf 1187857)) (node (lf 1080969475564880044) (lf 109955995090984) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 123709622493385) (lf 8043744303011894837332) (lf 123709622493385) (lf 123709622493385)) (node (lf 2056427) (lf 8781650055176219508748) (lf 2056427) (lf 2056427))) (node (node (lf 1777813) (lf 1026926274868150283) (lf 1777813) (lf 1777813)) (node (lf 450607) (lf 7822284272944942678060) (lf 450607) (lf 450607)) (node (lf 8265145767599913156766) (lf 1130500272620437512) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3195173) (lf 828759099599880230) (lf 3195173) (lf 3195173))) (node (node (lf 15101075613) (lf 1080987064931844192) (lf 15101075613) (lf 15101075613)) (node (lf 128107668906181) (lf 9150539923744552026166) (lf 128107668906181) (lf 128107668906181)) (node (lf 66527500509225) (lf 1130514568285077542) (lf 66527500509225) (lf 66527500509225)) (lf 3490145))) (node (node (node (lf 1368199) (lf 109960223064104) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307602444) (lf 9150485866255372320796) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 102762974708232082422267924) (lf 9150539929242110165056) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 958563) (lf 909828288926007304) (lf 958563) (lf 958563))) (node (node (lf 1812127763) (lf 1080963975187660854) (lf 1812127763) (lf 1812127763)) (node (lf 12013838485) (lf 1008916274136809512) (lf 12013838485) (lf 12013838485)) (node (lf 12765570287955624935450) (lf 8855464092651374805076) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 17249018097) (lf 828753600967917590) (lf 17249018097) (lf 17249018097))) (node (node (lf 85231410240267290920763402) (lf 1008916277022687304) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235326147) (lf 9150539918246993887276) (lf 15235326147) (lf 15235326147)) (node (lf 7181475939) (lf 137998105100300) (lf 7181475939) (lf 7181475939)) (node (lf 3359031) (lf 972878686393663536) (lf 3359031) (lf 3359031))) (node (node (lf 15235080355) (lf 1117021358502264843) (lf 15235080355) (lf 15235080355)) (node (lf 13893198019) (lf 8855464076158700388406) (lf 13893198019) (lf 13893198019)) (node (lf 61030076604459) (lf 1130525564072607792) (lf 61030076604459) (lf 61030076604459)) (lf 3482023)))) (node (node (node (node (lf 548899) (lf 3359103) (lf 548899) (lf 548899)) (node (lf 10846928735012546469894) (lf 7822194192156302082076) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1695823) (lf 1080973869248479290) (lf 1695823) (lf 1695823)) (node (lf 7584194605) (lf 1130534363252768862) (lf 7584194605) (lf 7584194605))) (node (node (lf 80999653353768227677749252) (lf 94561892663303) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 909359) (lf 8634085118581622439964) (lf 909359) (lf 909359)) (node (lf 122610110881943) (lf 9150666030031676768320) (lf 122610110881943) (lf 122610110881943)) (node (lf 958565) (lf 8560289124092278980616) (lf 958565) (lf 958565))) (node (node (lf 1286293) (lf 123154362794042) (lf 1286293) (lf 1286293)) (node (lf 12953526455) (lf 1117015860944044072) (lf 12953526455) (lf 12953526455)) (node (lf 14832853205) (lf 8412724223781565628506) (lf 14832853205) (lf 14832853205)) (node (lf 3178765) (lf 828755800259641370) (lf 3178765) (lf 3178765))) (node (node (lf 10537361549) (lf 1117009263874179083) (lf 10537361549) (lf 10537361549)) (node (lf 117111478853765) (lf 981884780365168694) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108474179749) (lf 1130531059885998102) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293511) (lf 1071975470918910040) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597603) (lf 85770967138332) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 8633895967397272535068) (lf 1400875) (lf 1400875)) (node (lf 6510157841) (lf 1026940568519524410) (lf 6510157841) (lf 6510157841)) (node (lf 16175194347) (lf 828744803935240200) (lf 16175194347) (lf 16175194347))) (node (node (lf 1433745) (lf 1053936880133685292) (lf 1433745) (lf 1433745)) (node (lf 91880723694654925561987088) (lf 1116987273641295912) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526426865737) (lf 8634058121173113978952) (lf 66526426865737) (lf 66526426865737)) (node (lf 1693419988264583272) (lf 8191120057635816423436) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 118209782210711) (lf 900825483422728203) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094124077) (lf 9150404810258172526636) (lf 4094124077) (lf 4094124077)) (node (lf 6510338079) (lf 8855491123045232099428) (lf 6510338079) (lf 6510338079)) (node (lf 3277079) (lf 828753601907441700) (lf 3277079) (lf 3277079))) (node (node (lf 10671579287) (lf 1026940568519524363) (lf 10671579287) (lf 10671579287)) (node (lf 5973286983) (lf 7896107283534492270646) (lf 5973286983) (lf 5973286983)) (node (lf 135255904026790) (lf 1130494776941264932) (lf 135255904026790) (lf 135255904026790)) (lf 3490133))) (node (node (node (lf 11074117765) (lf 94567060045864) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 8043645193033766928412) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134467) (lf 8043681241621995257920) (lf 14430134467) (lf 14430134467)) (node (lf 13577312605488510992432) (lf 7969741112153366380552) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288473609) (lf 963870384875814966) (lf 3288473609) (lf 3288473609)) (node (lf 1080969475564863632) (lf 128649974464552) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16711885013) (lf 8855401042256591503444) (lf 16711885013) (lf 16711885013)) (node (lf 761917) (lf 747678906701889556) (lf 761917) (lf 761917))) (node (node (lf 1515657) (lf 1053947875249963072) (lf 1515657) (lf 1515657)) (node (lf 12953526449) (lf 8412580083304722071596) (lf 12953526449) (lf 12953526449)) (node (lf 1004422578034032798) (lf 1130514566271811592) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3309863) (lf 972878685722574886) (lf 3309863) (lf 3309863))) (node (node (lf 1008911880251736208) (lf 1117015862219309152) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 127557845983428) (lf 8855401025763917086774) (lf 127557845983428) (lf 127557845983428)) (node (lf 16712081641) (lf 101166479220778) (lf 16712081641) (lf 16712081641)) (lf 3424613))) (node (node (node (lf 79791760605864921497911300) (lf 117653515862027) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318390243469) (lf 8412670146501176623132) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510330785941) (lf 8634040102376557953088) (lf 121510330785941) (lf 121510330785941)) (node (lf 811091) (lf 1071957875511640072) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 1116992771199516683) (lf 14161191059) (lf 14161191059)) (node (lf 101167016476820) (lf 1117002666804314152) (lf 101167016476820) (lf 101167016476820)) (node (lf 122610245066907) (lf 9150666041026793046100) (lf 122610245066907) (lf 122610245066907)) (node (lf 17248952513) (lf 101165136658454) (lf 17248952513) (lf 17248952513))) (node (node (lf 87421711769747) (lf 1080973870792310856) (lf 87421711769747) (lf 87421711769747)) (node (lf 1613893) (lf 8412697176895033917484) (lf 1613893) (lf 1613893)) (node (lf 15369789635) (lf 1130485979774369812) (lf 15369789635) (lf 15369789635)) (node (lf 3244351) (lf 882802288686039088) (lf 3244351) (lf 3244351))) (node (node (lf 1351717) (lf 1117024658312331376) (lf 1351717) (lf 1351717)) (node (lf 15772246211) (lf 9150666024534118629430) (lf 15772246211) (lf 15772246211)) (node (lf 13355938164705535279146) (lf 118759604789336) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (node (lf 26940786663461) (lf 8412490002516081475612) (lf 26940786663461) (lf 26940786663461)) (node (lf 909391) (lf 1008922871206674490) (lf 909391) (lf 909391)) (node (lf 1941739) (lf 630578719320277000) (lf 1941739) (lf 1941739))) (node (node (lf 10537279629) (lf 864785695783780396) (lf 10537279629) (lf 10537279629)) (node (lf 11745452199) (lf 8855464061865049227292) (lf 11745452199) (lf 11745452199)) (node (lf 1108004270019068054) (lf 8412670170690432434248) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8121147447) (lf 7453178237092054122508) (lf 8121147447) (lf 8121147447))) (node (node (lf 1745045) (lf 125351036928011) (lf 1745045) (lf 1745045)) (node (lf 136902151184567) (lf 1080992560946429992) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843421) (lf 8634103167064992415834) (lf 1843421) (lf 1843421)) (node (lf 3326221) (lf 8560054946807259938842) (lf 3326221) (lf 3326221))) (node (node (lf 14832345229) (lf 1008923973335646294) (lf 14832345229) (lf 14832345229)) (node (lf 15369543813) (lf 1080963973643714614) (lf 15369543813) (lf 15369543813)) (node (lf 1062975421309026468) (lf 765696606900404250) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3244363) (lf 1044942872669372484) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483101701) (lf 864776894657298443) (lf 2483101701) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 900805692213379100) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1513271053890732048) (lf 1026943867054456890) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 16175194287) (lf 8191029983444245594120) (lf 16175194287) (lf 16175194287))) (node (node (lf 1695883) (lf 1116987273641295883) (lf 1695883) (lf 1695883)) (node (lf 106114751783085) (lf 954863182198259752) (lf 106114751783085) (lf 106114751783085)) (node (lf 136903762043093) (lf 8855446071655795523656) (lf 136903762043093) (lf 136903762043093)) (node (lf 141303956299961) (lf 8191147079233580695564) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 14563860629) (lf 954868683447631936) (lf 14563860629) (lf 14563860629)) (node (lf 4094009373) (lf 963864884029112364) (lf 4094009373) (lf 4094009373)) (node (lf 6376054815) (lf 137999045009434) (lf 6376054815) (lf 6376054815)) (node (lf 3277083) (lf 8560054952304818077732) (lf 3277083) (lf 3277083))) (node (node (lf 12953313437) (lf 1080983766665396314) (lf 12953313437) (lf 12953313437)) (node (lf 57729259986953) (lf 8633977046484216512566) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454227529) (lf 137999715713060) (lf 62129454227529) (lf 62129454227529)) (lf 3391835))) (node (node (node (lf 13221798021) (lf 100064886702120) (lf 13221798021) (lf 13221798021)) (node (lf 59926403964941) (lf 9150449837458353291292) (lf 59926403964941) (lf 59926403964941)) (node (lf 8043744303020015894674) (lf 8855337980866691924032) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507057856689) (lf 7453250292487068925960) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1187981) (lf 1008906381149601846) (lf 1187981) (lf 1187981)) (node (lf 3959840803) (lf 954868679756480552) (lf 3959840803) (lf 3959840803)) (node (lf 16711885001) (lf 8634058127770183745620) (lf 16711885001) (lf 16711885001)) (node (lf 2056413) (lf 972878684514615316) (lf 2056413) (lf 2056413))) (node (node (lf 972878684649324680) (lf 1116998269764829248) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 140750441873584) (lf 8633977040986658373676) (lf 140750441873584) (lf 140750441873584)) (node (lf 6510338137) (lf 1130534357481406472) (lf 6510338137) (lf 6510338137)) (node (lf 3309867) (lf 972868784883286054) (lf 3309867) (lf 3309867))) (node (node (lf 2886000675) (lf 1080989263955099748) (lf 2886000675) (lf 2886000675)) (node (lf 127557845983368) (lf 8634058111277509328950) (lf 127557845983368) (lf 127557845983368)) (node (lf 132506789388489) (lf 1130514568553513002) (lf 132506789388489) (lf 132506789388489)) (lf 3359083))) (node (node (node (lf 1138699) (lf 125351036780555) (lf 1138699) (lf 1138699)) (node (lf 1062946280693907596) (lf 8043744272225569259548) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 990910679573217476) (lf 8634058116775067467840) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2056439) (lf 8191237149027105013768) (lf 2056439) (lf 2056439))) (node (node (lf 14161240211) (lf 105557411708939) (lf 14161240211) (lf 14161240211)) (node (lf 3691405351) (lf 1080980466318344232) (lf 3691405351) (lf 3691405351)) (node (lf 9224371956933029675162) (lf 8855419057754612645974) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195139) (lf 882787995034877974) (lf 3195139) (lf 3195139))) (node (node (lf 8043492070650799079562) (lf 963886874261880839) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11953868501719538221060) (lf 8855446056262632734764) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1859747) (lf 137998641971220) (lf 1859747) (lf 1859747)) (node (lf 3408193) (lf 107764488126532) (lf 3408193) (lf 3408193))) (node (node (lf 11611185315) (lf 864776894657396764) (lf 11611185315) (lf 11611185315)) (node (lf 8634058124478159274122) (lf 981890277923356730) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411962059) (lf 1130522266879852612) (lf 131407411962059) (lf 131407411962059)) (lf 3473785)))) (node (node (node (node (lf 1204359) (lf 105562176487435) (lf 1204359) (lf 1204359)) (node (lf 57727649128487) (lf 819740897981153308) (lf 57727649128487) (lf 57727649128487)) (node (lf 6375989319) (lf 1117009263874179130) (lf 6375989319) (lf 6375989319)) (node (lf 16175177901) (lf 828743704423596040) (lf 16175177901) (lf 16175177901))) (node (node (lf 11611119757) (lf 963864884028997643) (lf 11611119757) (lf 11611119757)) (node (lf 35737416622121) (lf 9150666010240467468316) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332287348821) (lf 8043744296414825070664) (lf 53332287348821) (lf 53332287348821)) (node (lf 2040055) (lf 8560027917512914272268) (lf 2040055) (lf 2040055))) (node (node (lf 1237015) (lf 131948912001031) (lf 1237015) (lf 1237015)) (node (lf 2039993) (lf 7379517379178834346028) (lf 2039993) (lf 2039993)) (node (lf 1810589) (lf 9150639022727563657306) (lf 1810589) (lf 1810589)) (node (lf 3260687) (lf 8191147086930162090010) (lf 3260687) (lf 3260687))) (node (node (lf 253979) (lf 1053959969877868630) (lf 253979) (lf 253979)) (node (lf 12027628456416746422278) (lf 7896071254737473241142) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16040927399) (lf 1130511268944838682) (lf 16040927399) (lf 16040927399)) (node (lf 3178833) (lf 8560289168072744091736) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630618117) (lf 954848892238331932) (lf 4630618117) (lf 4630618117)) (node (lf 129204227498147) (lf 1008892084880883740) (lf 129204227498147) (lf 129204227498147)) (node (lf 6107603027) (lf 1053967664244621370) (lf 6107603027) (lf 6107603027)) (node (lf 1974385) (lf 7969687068957837836296) (lf 1974385) (lf 1974385))) (node (node (lf 1433759) (lf 100064886734902) (lf 1433759) (lf 1433759)) (node (lf 132504104607917) (lf 1026920777309929512) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101272279) (lf 9150611991234194735176) (lf 15101272279) (lf 15101272279)) (node (lf 1153058410315186360) (lf 972878683977744396) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12416376969) (lf 981890277923356683) (lf 12416376969) (lf 12416376969)) (node (lf 532535) (lf 1053936877918699564) (lf 532535) (lf 532535)) (node (lf 123710025162959) (lf 1130488177992351752) (lf 123710025162959) (lf 123710025162959)) (node (lf 3440925) (lf 101166076182564) (lf 3440925) (lf 3440925))) (node (node (lf 15101075615) (lf 1026943869403299936) (lf 15101075615) (lf 15101075615)) (node (lf 48933166948361) (lf 8043735279319965663286) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731139051561) (lf 1130496976098770982) (lf 57731139051561) (lf 57731139051561)) (lf 3539291))) (node (node (node (lf 319495) (lf 105557411561479) (lf 319495) (lf 319495)) (node (lf 90673421238059478307651620) (lf 8265042150715703230492) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933972254741) (lf 8265096213702441074752) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085498367919587504) (lf 792708305905909768) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1450129) (lf 1026920779927552054) (lf 1450129) (lf 1450129)) (node (lf 1466515) (lf 1080969471201902632) (lf 1466515) (lf 1466515)) (node (lf 52232909905995) (lf 8634085149367948017748) (lf 52232909905995) (lf 52232909905995)) (node (lf 140754267504860) (lf 7969687076654419230742) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 32437539397651) (lf 963880280480464968) (lf 32437539397651) (lf 32437539397651)) (node (lf 6644342851) (lf 8265096202707324796972) (lf 6644342851) (lf 6644342851)) (node (lf 17248821471) (lf 1130494775330652172) (lf 17248821471) (lf 17248821471)) (node (lf 3506477) (lf 8560081977201117233194) (lf 3506477) (lf 3506477))) (node (node (lf 12013838499) (lf 1117018061242564708) (lf 12013838499) (lf 12013838499)) (node (lf 58829979607107) (lf 8634085132875273601078) (lf 58829979607107) (lf 58829979607107)) (node (lf 1925227) (lf 1130534359763107882) (lf 1925227) (lf 1925227)) (lf 3285391))) (node (node (node (lf 614411) (lf 128652189450280) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 8855401011470265925660) (lf 3288719403) (lf 3288719403)) (node (lf 990910679573102740) (lf 8634085138372831739968) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2056419) (lf 999873890375745544) (lf 2056419) (lf 2056419))) (node (node (lf 46731190509573) (lf 116557292929082) (lf 46731190509573) (lf 46731190509573)) (node (lf 101717107859607) (lf 1026938369496236072) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 8855446079352376918102) (lf 1810525) (lf 1810525)) (node (lf 3318163) (lf 8191327228716233981974) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 1008922873824018516) (lf 1286173) (lf 1286173)) (node (lf 125907571876035) (lf 9150611975841031946284) (lf 125907571876035) (lf 125907571876035)) (node (lf 59930162520133) (lf 1130488178931875862) (lf 59930162520133) (lf 59930162520133)) (node (lf 3522881) (lf 122058139484230) (lf 3522881) (lf 3522881))) (node (node (lf 15369347237) (lf 1008892084880736284) (lf 15369347237) (lf 15369347237)) (node (lf 14832672909) (lf 1080969471201902650) (lf 14832672909) (lf 14832672909)) (node (lf 9224444023324234498218) (lf 138003205521478) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p30989 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43b61948236a1d71404221852309c943a603390cca1cf01f411b50e5a19208a40c687f6a1931a3486450e38c6a1b4c36a865aa1c30ccc151834ca1bf0c4417650dd85260b1286dc291048d35c63638d70a1b3032c869831120a61a0c33b83068ed720143b550d78f160e7a38ac7c10e29435606c826f0589434e06583111b39430e04080d904de426a3bcc7f30ef142f60f782f09ae3078c14b824691c736343718d9091c30a4c10a47518d5e0d1636887f1100a200a0c6c7e70ea1032e0658341218505e624d813d0921032e0c690c3217242f436486c711c2238c5eb88e506860d1406581c3037607340bc8bdf1ae2149401a8da90a96103c6d080d121a30ecc826c0a7209a01b2065d0d121861b1c1a2834311ca1b245eb88e3217242f469f9053035241148388d3d02f2038469c81c717be14946a48d53069e152c2a28d47081e120406590a6a1a30634341814f05d9063636490d1010603ac0c6817aa1a342e485e831b1b39433e18d82eca1871b1c48e90b9217a0c6c36490c31b391c1638287aea19b0a4c3f250cba01a1562864c6930d5d431e18d82eaa18b204c3dbc8050f6d430e0d481c302f11fce3fa87f2a1831c8405347a9900a1ea285dc10f05d942e61a586c7217642e285ec6c7217942fe3248c44a17b42ec5fe508780be1b1c82a820b210e366285dc3410d8e0cec5d350b9867e2e5285bc6d30daa198285ac0830d8e0914121802b017e4112829c1af20a5065606b8194a16736642f38da28a93152469f50b18da61b5436384290cca18f2857c4290a9542b620f8dc4809b02b4059804c8e9b1d3410850ab814e418c3a950a983ae0842850c217043a3502385c7ed0e1541f602f821d21411bee37d907ca14f01740539077024d429636484810912153c6e450a381a6029a3b4c8110ed1428601a806aa13f1ffc388504fa09e0ac27e9c6750da23f4c3f4509d8b0a416e33a905b0f95426e02780a0a1331ffc3a947658eca1d2a84bc7190ffa1c3a37fc081008e028237ac0330dfe01bc1068707001e1bd43c3839ea0eb10742108dfc8e031e4405387010e451bfe3a4874f0dea1bfc383878f20e9425638e80a6a127029c38c871d0dea1bec383878b20eb41d40375091814e0e7c38e908f8fda1e2a846c26d0485422e02f80611b894226212854ea10f0744123508583ae0832841c36109120e8a840c02b048d41fe2108de2a0a7020c829507d8e5a048283dc06b00060482159c2b3014d1bf637e80a6a0f31fb439650778e5a1d963f6871c8dfb1bf438f42b38e420acc37f8764a0eb001c1cf507380f601f46cc41958102065402647298ffa1ca2826d04d0e0d1cde3ef87369b6b36d46a083ad1b6d1bf637e872f024141c60c79060a0df050c176506d8ffa1d22835c7ff0e6941a60ee82469fcb1b241fd8e051bf60184209835b074e419470784250a96153c2a884811fc9419e3fe8786a0cb104c03081a1014e1c6438e86f50df61e7c3c584330a460e72831c7ff0e354186364905f810605e282ec12100d61ca43fe87068e4f1ffc393505b90221fa27fdc0871ff5416640287d8a0af1d3c05386ff0e41414e3649052a0ab075c105505381e205f2828c2af209f029c3b1904d8ffa1c62825c0d3055e1d8c37a8719014e104c702404d809a0282824c41f1c09411e6de87e583b60852381c7030fc941163649043810605f2820c38703cf146c23b41e583ca079c345503f8ba61af2382c7050ff140f60958308a0770b6c176503986261b0281bc6a30dd60c5c36050358256125a819c1df006140c62ac8691087a1f143d58464a05f0aac5be502d83ba013c102476790221d9a815c31f05d940a622284b9204f14740888478a04b0c6c08b82ec8d631a3435850238a221b7a810c6a1098a407e375901d863a1b023d5c7f50f55406e3d387b590221ed280cc7b510221fba80bc0df058940562ed86bc8f63122c3d382c390221ec215dc2c305760312809c67f1fad404628d86210726100a264c4c90dd21af2807c6170a220fc4201500d8fe61fd43e2500b8d22128421e8462a0130f041d88e7ca00f1d243fe876287830f041d78e80a00b1f7c3975003835a152a800c68f0b163ffe36887cf0fea201a0efc1df03c21a2a7fec0870d8e354c7fdc42507ed3fe635085449fef10a40624ff58a2e10227f9c1ad0a8d3fc634f86c2886f104421b4fef8a2e10327f6c0ab0172073a7f5c6250dbd3fa603183cb00e93f9e06f834f05993f961ce8fe388663f863c38fdf8ffa1e7a24cc10503ee00c2249c4990cf6124a2a4cd4f09c2354a2a2c549018215127eec44f08a21a241758fdb840607ec0184fd98c4a1a047ebc51f0dbd3f5636887b51fa720444004fd18532090a7e7c1e304813f3634686af0b0a3f2e3f887cd900a1f327e4c25f1f8f1b443ae87e710113f163128fc38a2e1b7a7e0c6890cf606bc1834fbf8a0213927dec7ef101f20444074fbb8dd20c647dcc4d50d813ede342867b0b5a169c14d82149f6b3ed467084a319fd3ed625384ad199d3ece34685c709621aca7d8c68d0d2e1ac27d7cfaf065a0cd45224faf94aa0cc45ff4fad8892112c0184fab9f56182c58b4fab83fe2ab27d4c5010a463e9e22184e29f4b3e9425384a918a13e9662684b118d53e8e7d18baf09622f2a7d1c4a709522eca7d0c2a70c1e097a356c68d0d59) (ReplayFast.packedGroup 6 0x16c6d8900721a141fe1d9806ca0f736146ac8d81009a0754895507586c60fda82bc7ed21ad414602d80a70e3a1fb43c583ad06b60e7a825cd8d1af635ac073818102cd412600090f70352411e86c90b31b59401e14391189c1b1c743f6878b06b2016c83d4de9a23a367a6d9c2f5042936c620980c10d8e02fc31e863f000206a487b9073033602cc02d83b3086a1b2436387a30f4a1fb43ba878b0e460e7c053835906c20a1c3f2c3f71bad06e600081b9018202fc36986d50d8e1f9483f82b51bd51f960dc87e51bc52b3e2f383e295630a1c194800d001e05b41ef823a8fcb06a400090f720e606e46e682870336016c053871d0fda1e2c06080b30d921b1c3f28de9076e0e7c1ac836122091f960dc80010b3e37ac0d687718dc6379a0dcc001018202fc36986d50d8e06e415ac2b50c79108e02d9092837306e41418acf084606b400090f7050606e456781a920e6066c02d80a70e321c7c3fe87df0ec61dc437191291bb60ca41a482f50fca2ac46dd4acf8352000487b90730336016c6ef9107035a383c82480a70e321c7c3fe87df0ec61dc41a490471563088c12582ae8373000487b8283035241cc0cd80c10166016c36486c7037236b488381ab035a364470780e72092029c38d871d0ffe1fb439a878b02da138470483f71c0a0d641b18489073a0eb46fd41b980b606a400090f7050641cc0cd8ab11b1e179c21180a70e3a1fb43c584230dc606b406080b300b61b2436381b88847108c5674dab8706165a558d07321a62ac46c7c1ad1b0f1b8c6ed4ab183360ca43718ab10ea61ffc38d80a7159f10840d68e0095631b1c11c82a3159d1dbe24490a68e2b41d470284191c111c3638c80a6856b167c332400183560002105c28f0516372a0dcce0707ee38041ac836320f637e2000c001035235fc0d68d8d01661b1c05f820b1b0a091c6c181dd1b02086488081b900f6066c02d80d105160a1682b820c841700040d68d8d2202360c0dc81a91afe01ec0cd805b050a0ad46c8820b041a1d3c3e08721222d082e10e82211b0e082c6c742b5800206b43718d8c856719fc33b85b08417030405f86c721fd06e605f80b30d8e07440eb82471b0900063418677023e0acc38a82f9061a06e400082b5035a0be410580e705f20a2c02d820f037f066c364874f0f821cc409385290a62449c0df8bd2841737c46f3834f224e082c5c342b585661c5417c811f0d0619dc18681b900020a2c02d80cf056a1c340d68e0f00f60a2c3b78ddb06522ac23b7c19b018202fc05986c90d8e091c121802f04920fdc828841d1c0d1c3602d828b05f206e406782b5000201ec0d4819b017e02cc88886e30d8e412c883824904850ad606080bf0d8e18f431f9007041d000614581a9018202fc05986c72252421c3a787490f821ff4390870d0ec61b8c6d6863d0c7e00046cd80cf0569000606086c7017e18f40d4819b00b6194c6d580d1082a0f14053800100dd06e617c828b0352066c060805b043a086411081b92252366c6c990f30ede36620dcc219043a0be40d681b91c1a37c41a78de6837302fc88883291b6236cc1a7912702c6149451081b9174536ce6e890f31b6544463649125171d401e80382b48fd720143f586748e2b0d2c159811f03521a0c33b82f9061a444489481ad1c1a42aa105c07b051602fc059805b0d8e0ca40b18ddb048e090c13581d1049235ac10580c90066023c38a874ea1570cec5584e0d80f60a2c0cd80ad017e016c10e82190442379c6dd8e0d058a0b3487990d50ca609246ed8d6b1c1e075c19480c9082e42ac11b512b849208da894c1ad1b51444617c91110676449629281bd17210ace08f81a9018202fc05986c90d0619dc36386811b2a06b41868dc9056636bc2708dc707ee371424d802f0912091c6df8329215b0cfc5c64daf867e4442159c1ad1b9242b405f811f0d0619dc18681a91b2a01ec0cd80c10166016c36486c7224a372c31e863f1b5e36fc1238243005e09241fb8dc709c2449c15f8dc1019e0a0c15951278d92426e5d0834117ed36be0d68dc9023e06a46ca86c90cee1a041948daf17ee14c424d8bf49b5f02fc14380c10d8e44946e5863d0c7e06b46e490ad036e36bc6e0834f1b8536be0d48d9500f6066c05680b300b6033c1598249049e092c6af909b1b5d44960d686e31b91448e02d8219006e01aa890c4810aa2151288fcddf21e636f288ec3b3007201b288dc5e71c0d44661478ddea22f03440534db5818202cc02d80690d921b1c6dc83f71b6e0d641b184891b6a0e723f2c0bf01721f92823c2f5017e02e4823507b875a0e7a82ec05b20f61f043a7820b0016001482e507b80b61c34398907aa22b108c82447658eca083a889c63d0ca616b2888c6c9221f0cec5c7510d8dc6377a885c34111ed440620f8d88a17342e45fe50638022029c83186f6a0d31f043ab4db18d8e36c46e6808520d11dbe36381d70ede0d2419486e31b5644046d6476f8ede1fb43a58210a20f441c6d650f383ba43ca884c78b0739441e1948ddea20b0fdc6f251038ca63f9a3c8c7750f2109ae04086c704d6090a880c29521ff194c31e5097a12e029a87ec71b014d3f7e05384331fbe1c6287dc2950cb543e61948dcca1ef02146b847798ef20d3287ac0d9058943ce363808504d20912878ca5306762902877c70b0e25)) (q (ReplayFast.packedGroup 6 0x441487f510d843a417617c905ca20b104c2088dfc9b830a0c1458dc0a1ff37e40cf807b00b6029c38e87ed0f161d2c827908780b61b1c6e28dd51bc6021414c8247043a0744106504f8d920004214854f0902016c825836120930ecc1ce4df98852361e33f86770d8e0a5488947e581ce025617c90a6801f02543f2800f1ad7034403d819f1ad6383c70084210512016c05387190ffa1c1c38e87ed0f16383c700842104d7016c6c3839e801f02543f28e0f001e3804210808700f6376c6b88dc9051a03440cf80871ae237246b58e0104d6108c10e8de69ad70ecc700426b9c02021c14883b32091003e068800e84770a44135400f8fca381c04a87e51c1e107403d805b033e0a3c053871b0ffe1cd43a98795001e43dc5678dda801f02543f28e0f083a01ec0cf805b051e029c38d87ff0ea637240078ddb0bce0ca40eb823a801f1f946e480951c1e107403d819f00b60a3c0538d6b1bce08746fc841d014e1c6c3ff87950c520f8c00782849bf3021414786c7209e092412281d1050935ae04287190ffa1c3c3f2807b0d8e0a4413582431ad609247f2416182c200423f2c0950fca068403d86e31bf141961b180d9081937e60688287222a016c05387190ffa1e7c70291150766421a3f2c7e5010e1b243638df9018609f41fb835921fe43dc8328dd4a1ff37e4061827d21fe0a4406880950d8e1b243f2808707ee0d8c88a81a100f6016c05387190ffa1c1c3718dfb80b6372c7028deb1bf6087401c83ad00dd43fe04a910c9bf302540688df921ee44326fcc09504161f9488a81a100f6016c05387190ffa1c3c3718df89fcb00cc0494df9810e01ec00086c71bbe090c123824903ba36f47f28037012635b23f2c09509c21b8c704470b827637b204ac6c90d8e1f9404a8087084e0fdc700835906c637e401c83ad00f6016c068841320a209f414a829b1bce372410e819f0e15414620980d10d8e18f431f84351fc236ea04ac7e51c0e01ec02d80d10822025413e829505360a646f38dc91bb608740eb819f050902563f28e070822414404a8ddb033e1f948488e0682cb104402d836102c9424620880d100f6016c14380a70e361c743ff87ed0e6a1d4c3c58ab11c0236ee02d816587660e7a04ac6c70c7a18fc3f280d102ca01ec000805b0daa02146b88243048e3724124802103ba03146dd82c10432379c13d8281209e02540ae89f4a0a31f948288e06a0eb029c8828718a0a31f9470083b306c202dc20880d100f6016c0cf90491bb60a1c848504980b61b1c6b882471b92077414590491b75358e06780c91ac51f963f2829b052a09f406180b509c2068403d86c90d8e414487f83f706b241d2385c70b014d44163fe879f086941d60d0807b00b6034420a90651b8a41d46f150ff80b637946e380d1082a41d60eb821d050941463f282990176068482847e580021b5c36486d50d8e1f94043842707ee008c1b180c501ae10323f2c7e5050e43fa3f2c4e1034201ec36486c70fca41d4043842700460fda87fc07b09c203440d0805b082a029c38c87fd0f3e37f41d990fea203000c03650ff882a421e2928432a0eb13840d0807b0fca435c828d0511ba91f963638dd7010a35c412381d103ba421a0b2c16521fe138436486c7065241d4010801d004602ec05e82470fc943fe03d86c70652376c0428d710532435c1238dc91c0e07440ee828b1b76086402d80d108220a1283ac4e102ca01ec363832920ea37540428d710532091c0e881dd210e435e04286c70532091c01786c9084e0fda843c05b1b8e36e40688415051641ee10c8284a0eb0ca40b29051883e138403d80010dae1b2436a86c720a2412e02d86c71bae02146b8829901a2412a828c087084e0fdc017835906c61034828906580f603441d99064a0a31b1c13e8283018a091c06c8dcca097091c1d98dc703ba0a2c6dc9049814e086401b870b8e3a1c2c037400181a20002706ce0f091236426dac489184136c66c48dd501ce363e194816c9b0f001c03647238dc6446a0dcc723014d00060dc81ad0002238a6c0cd8d09c2362a0cdc6e31c0100060d4800121ee41cc05f80c1037236040cd805b035a356405387190ffa1e7c363863d0b3e18fc70183c50869360614390f71ba9359620b8e04959f2ac45674d59882a3802471ce010dc638120dcc4131b6206e40d4800121ee41cc0cd80b900b6401c053871b0ffe1cd43a98e0d035606b44718d651b0e059c849800b01ca039c11b8d6f049241240ca8d8104a635626c3c00121ee06a488383291b1d238e8398d8702da039c4714d87a20e0ca46c34d6582fe06a400090f720e6104c0cd805b1b62401c0538e0d035a06ac38e87ed0f161c6c3ff87530e6a06e40b190931aca414483a904b20f6092411b8db503aa360283dc0c1015a02cc36b86c90daa1b1c050801b00a20fdc2015075a186412e82586e31ad94146044818120961b8c6be4d658172066c00081a921ee41cc0dc84131b62401c02d80a7035606b484990510e3a1fb43c5871b0ffe1d4c06080b30dae1b2436a86c72092421c83d8db5049201346b29075081136d60d4800121ee41cc11b823903aa36f46dd85e71b69421e0199086a127361c6ef50498d0619dc86682e9060d38362098db10352030405986c90d8e41241fb8e0d06c6367a843c1a9000243dc83984130336) (ReplayFast.packedGroup 6 0x194c6dc87118766000402d86c90a9e152c24085510e2136e600780690d921b1c6ed9091065236e470343438686238c003829321ee019c007815900021b2406f80c512161b8c8834dbb8102021c2044343800e0a4c4718067001e01ec000805b0d92037c0628087121637d41a180a69b73242c60383f706f60f4a6dbc6c9185a14a46104acf8912048a471c00721ee238c567800f0d921b1c70286e31baa0ca461885e71c0210946fe4acf833e2b3a6b8c36107c12b3e00390f711c6401c03d805b014e1c743f6878b0e361ffc39a8acf001e35c4194816d001a36ea6b8d0f71bb610946b3c71d0fda1e2c87b81651bad2b3e471807b00b6029c38d87ff0e6a1c643fe87070766003c82486e321fd238e00390f7001e01ec02d8427033e238c6ea8dfd050e2ac6053871b0ffe1cd43a987950845238e03d805b1562029c143800721ee238c6e84ab1884e37d2471c0b1000e0a4c1a7863505991d963b280a688472ac41f0408f8f121ffc3ca4007800e103c20984171b0e3812003c8e3000e361c105808e87cb021414880c4811f1b24000854f090201ec0cf805b014e1c743f6878b011e1c643fe879f0a9615446e287e51b12123c567408f80b60ecc1d04007833e238c03d805b0852109410580a70e321c743fe87ed0f3e1e2c0038dc51b8e0d84047400780f6067c02d80a70e361ffc3ca87190ffa1c3c21280c3016e003c3638423076637ec6fe83e507c2179c0038d66884701ec0cf805b014e1c6c3ff87950ea61cd438c87fd0e0e10a4212800f084637f46db83e0884701ec0cf805b014e1c6c3ff87350e321ff4383800f209201ec0cf805b014e1c743f6878b21fe413c879842302ca08646dc48e39bfe35c46c388e2a097037c062504986523f86880816c800b016c05387190ffa1c1c03780050509380e16080c49bff35c4007805b11c6067c20780c3016e01ec36384271bfa371414580a70e321c6c3fe87ff0e1e1cd43a9879507c2001c5588d679baa08ec1218d670492024a6dbc19f00f6016c0038ab100de375410c90f31b6d35c66ff8d870416104c6b84dff8766104c03d805b033e37fc105826a9bff109c0cf841300f6016c36b86d51bfe029c143828b1b7e08ec2044dff884e104c6fac71b0e3a1ffc3f687350f1636ec0cf800f00f600341b0816d0652412a3d0c0a720ee048a388c29b08261b1c31e863f0e211d2636486c70e27021c1fb471187423f8421c443780660d8404887130e221fb43ff878b0f42023a007c0d1001d01ae03382930189003e00780010d9201ac1438437084a152c6ff8e030e92374c6b2c6d30daa1b1c20b82b51c091d2604386c90d8e003c21283f706c637d46e28d651b0e378c10e81d70072016c1de806f0e0e1ff43a4820c9c07104c6ff4df7876a0eb46fb4dff8d92003c0008437084a152c2a880870d8e0fdc1b1835900d60a1c0cf807b00b6029c38c871d0ffa1fb43cf878b011e37d41de84329ba7021c36486c707ee0d8c01186d50526031406c8fee959f37fc1e18432886f10dc2098dfd082210de0358287033e01ec02d80a70e361ffc39a87530f2a374c21b8acf1bf910de6e9806b050e01ec0cf805b014e1c643fe879f001e37ec7028e03086e37f2701c6c90002152c2a8829b1c06167c8584e0385261b1c31e863f0ca610e41e28e02886f003c035828700f6067c6e281d71c0a10dc7f1c05b050a08746f14437852a10da3f2c19f00f61f9221bc05b014e1c643fe879f086d382617c88be886f1b240008dfb0a96154436384370c7e18f47024dfb885238126e9c06b050e35c26dec649086935c61d9807b033e016c135c0a70e3a1fb43c587190ffa1c1c1354acf833e01ec56742b585360ad23ecc7d9100a357e40986e4811f016c36483b3073a4484219406b833e003c03d806b011e0ac486b84131ac90ac62098dd4811f1b2400084250a9e120404386c707ee0d8c1ac802f00b6023c6b890d7048e082c14880a70e321c743fe87ed0e0e1e2c6fd8d5f056237126afc05b0745023e3648001084a152c2a880870d8e0fdc1b183591baa374c04783ad1fc535763cf843280d736f420b8dbd051e067c03d805b014e1c743f6878b00d643dc704408f8002016c3648d5e80d736f4147819f209e023c035819f00f63714147805b014e0ac604287190ffa1d8c38386c71bc608741588249048a07748918db685630a3c32482b080d70a3c03d819f00b6029c38e87ed0e961c643fe87071aba371c6f2821d041a00140354d5d80f635726afc54f090241226aec05b02c3029c38e87ed0f160592047c08500f6016c05386c7052243cc11d8243048e09240e8808f0e321ff4387807b1fca359a047c07b00b6029c38d87ff0dee1c643fe870f02c200dc6ae8dc71abe0d840474d5d80b641ea0b0c71b0ffe1bdc38c87fd0e1e01ec02d8db91aba0d84019808f82c2023a827c28f00f6067c02d80a70e3a1fb43c58e099bae05946ea4dbd801e413c70484111bbe02146b88dcb0416067c03d805b014e1c6438e87fd0fda1c1c3c590ff1bd60874702836107660214000805b0d921b1c1ce806f090200cc01b854f1ada36f4061908ca1ff1c643fe87071bbe02146b88dcb2246447a827c19f00f6000436486c70852152c2a890ff21ee0a6c31e8dd5220a18fc2cf904f1bba1e1c1db87fd0f3e10e287fcdf91b82))) (q (q (ReplayFast.packedGroup 6 0x4272471c26b0d920004391854f0902152c0b2820b0cee1a044719053156312fc24b48e38e2a000c02d8d951b460d0c1b090f30746364c3c781d304321f043a7820c8e470594135800300021b243638723010e0fdc016904515611c8e0b2820b04d6000c86c80010e2a359437d8291212601f439186c9010600040be80e120a6000c1588d911c1a372c17c90a70ec7032437a46fb8d92238a1a1c003208d09ae20780bd016e0594001800100b61b24068826b06860ac43b190f7200e0a3c829817d005603846ea8d8900fa029c470871d05ea1bea3b1c00304d60d0c1588165041635aa1a1c0c3016e000c86c8dfb084a0d0c3b14d6b81a2103c06180b70002016c36486c7051e414c0be802b01c2091c6ea8dc51b1201f417c86fc8e23016c6c887111b950a3e0018da084d7030c05b81650006436400086c90d8e0a3c829817d005603ac123900704d610946b387658766034420780c3016e016c0b087651af201f401a904c84d7059414786c9016e00040be802b01861b1c123900707660344207800300b60ac4849807d04d5359e0d18d911b16356e2f38d848e230be409046f5a0e235b2147c00321b236b414790f70e210a3e0018dad051e0ecc068840f21b2365437a8711a166109438846f58006016c879823b1b26356c10c86f49acb000c558cdad0e231b8c6d4416582ca1dbc3888d868edf1b5c36a8dba8e2300046b3416582ca000c21482b1081e02f405b80d1052a000402d86c90ec6368403e828720a605f40538d8901c21c743f6872d024235ac17c8dc482cb000c21482b1084e103c05b871101a20a5400086c90cee1a040b287651b46381c03e828720a605f46c5849b01c212246108341214d05963b790f7000610a4158840f016e0344000805b0d922ac4829817d01c205940b0878d050e1f7c6ed8d850e5e2b3a558c76f21ee000c21482b1081e03446cc828702c11dbe00184290562109c20780b701a20a5400086c91562371c3b28da31c0e0a2c03e876e9563000c21482b1081e02dc14a80010d921b1c558817d0056091c6b28d8f850e0a2c6df4d6581a20582558c00308520ac420780d11b2a0a2c0b048e3810605f400f904a8e230344558800300021c444718da10106359a471c0d11562361a388c6c7052a0344558863d0c7e238c143807d0006016c20983b31b0e1c4415890749563000c21482b1084e103c05e80b711c60a1c03e805b014e1c743f6872d156235946b5c0030002016c3648da120a605f46c4802b01c2048417a88e09acb000c000805b0d9205846d18e0720a605f46c580e1159d2ac6471807d050e000c21482b1081e016c053871b0ffe1bdc21380b7156201f400190d90002016c3648da11b8a37f40be81d707be03840758011006a35da558c00308520ac4213840f016e000436481611b46381c6e3876fa0a605f46c580e105f21dba471c295000600040688ab121ee366447180831aca359e06f806a9acb000c6cc90531b0a1b24041800102fa03ac6b9803521b2016c21384290eca376c3b183df076612240368d59873a419c3834ab19b0e034414a8003016e109c2148ab10ec61d94158828b081e05823b1c00300021b243638da10ec63752558c00300021b243638d950ec636fa3b2c00300021b243638da31bae1d8e840817c8563068c0d38d8d20a636a20b0c05b00fe0582001c0d100050abe8358788801f36bc893400da1ae4412003c085014e1c643fe87630d8e1d9414282f503a236bc1228249055d000e0038003081e104c6b28de3082e104c2088e05001e1b246e28dfd043a435c6c782b0800b0ca417c8b8e8007003455890f7000e1b4c36a80050cc2000c00786c91c0a3754324832918652ac600282b2801b001c0018de2800b000c003800f00f6016c002800d21ee0ad41418427033e37f45588dd4801b067c03d805b0006001414180a70e361ffc39a8007001e0034194816d00163f8c6e2400d800601ec02d80a70e3a1fb43a58007210d00160038de28007067c0028d5921ee401c03d805b014e1c6c3ff87530e6a1c643fe879f0e0e003c00386d30daa19846dc800d0766000400186c91bbe192421c86e30aa2152c6ed4d59800a0aca3b8c7711bd50016003800d056a067c00242b58da61b5436382b4800b0ecc03d805b000a0a1c05387190e361ff43ff87070e6a0ca4007807b00b63f82002c0071b8235641d9807b00b6029c00290d71be9001603d8dbf043a00126acc0071b9a435c6b3400d833e003c0038d6b21ee003436986d50cc236e480383b300f6016c05387190e361c743fe87ff0fda1c1c39a87530f163564001c329001e01ec02d86c902da30cc001800b00de0a9411b4db98d921b1c87c8deb186218a46194d599bbe1b8c6ed8165084a375a006c19f084e01ec02d8d59084e35ac87b800700f6016c6e68283001935ae159819f1ad5363e1948ac89ad7109c6b3c00700f6016c6e0800c9ab30a1c006cdf5014d001e0008007001a238e20786c9082610446ac854b1ba637f2006c19f00190d0e2f38dfc801b00344718007052643dc033800f00021b246ea83291216412a006c8e3000e43dc03d805b07660d0c6dc9007014e1c743f6878b0e361ffc39a800721ee003c03d800100b61b246b5854f0a9612046e9839d1ace00346c74d6b9ad6376a6dcc3b3000e0a4c87b86c70c7a) (ReplayFast.packedGroup 6 0x379c06980a70e361ffc39a8753046e092437f819502fe35ec07281668423376c105c4e1029e066e34186770da60c141ab800e82fb37040cf807b0002350c6a28d4700be034c208832903ae029c38d87ff0e6a1d4c11b8249049e092c69c8d410102013c0ca80d71a760284072817f02cd05962f390b8824b42ac55940a585f2039c145805f0d920ca40eb8b8f042214c4052874e80e301c411d80e18daa1b5c20440c7a12e024a038c071018e067c82340c7833e37e415840a58f821cc409340a3943e0cfc51a407185661a0c33b8071061a028c6d18d991b2a35fc17c90d30bd2179469b86c90cee1a046fc8da1093636a42448b8d17921b841918327018d028e03880a30d0619dc1868df9000a1a0433b8df909360ca40528d8101c2371c6fe8e0705f212245c640a5801e073405240e18d0219dc24d8d8109c2372470082f9171a121c0a88e0a814b1b245c78db71b920be46c640058d0619dc18680010d92350c69e85490009028e3418677061a375c6df8d8505f2361436486770d0237e46ea849b1bb612242708bc880e30acc6c3800100e204e469f40718852000438580710272354a038d08b081e01c46c79073014a1ffc38d8789014e04e4270908b0852103c00086d70d921b4c6a6832906c2028c616813d0ac5028e29480a2814b103c3ca87530e6a138421140a3885e0e72038c00102723512037cded007313846f8400388520ad2000c1250006000402d86c900e200e487b826b00de038405180a5056210942a7874905f612041ac836320a6123c6cd8da11b5a37dc1ce828f0f0d038636386c9010e000c00080e11c0a36840be802d07ee10940cd40e18d8e1b24043800100b603840b2817d0df600b407583f7081e10943b8820b0686029c03e807906f10d0e38c828f8ffa1e7c1d98dbc8417016c6ef828f1af90596001800100b61b246cd8d7f20e636b40678421014e1c743f6878b02ca1d241ac83631b3e0eb41ce84810912153c6d440e18006016c8298d9b20e636b40678421014e1c643fe870702ca1d241b18de880df109c15a40398d9201c409280030002016c07080a3014a0ac4212854f0e920bec240835906c6414c2478d9f1b3636846ca8df7007208746ac806e81c304940388dc101c20aca0b2c4251ac90386001800100b6109c86b8749005a0d8c8228d9f1b3636846ca907300720eb4067821d00de1c1c3fe87190826029a038c0e11bfa01c40b280e10006436487b8e050bce3752070c071024a000c86c816521ee0d0c82986fb1ace0d0c3648083000205f407590070e2a016c070820b1bae35e4147c07d006a4342105d00700b601fc05387190ffa1c1c00190d90d92020c000817d01d641840bf820b086e179c37a40e186861b24041800102fa038482987150006436402d828f00fe029c38e87ed0e5a137426f85e71c1a048a26fc05b159e376a26ecd5b1b210a3e02d8dd71b16381c03e84890f4105961598071824a059415a812502ca01c414790530df637046f18dc505f644346c442f783464172063c4df09ba3f4a038c165024a0ad40b2807120a60bec09286fb0d0619dc6e0830d018e0a6417b8de51b8e44346c542fb8006000436486770d020bec15846fb800241c46b142f786c2106403f8dc10d92020c000817d01c2414c02d80a70e321c6c38e87fd0ffe1fb438386f70e5a1d2c17b86fb1b06429409146fb8d92020c000817d01d60384829805b03ae004401a8d751ade087417c905485ef1b24041800102fa03ac6e68d7320fa36fa063c6c9010600040be801f20a619dc34080c5018e0bdc17dc54f1562152a17bcdc1000619dc34082b1093605846f28dc71b16381c10e848905f22ae20b0c41902c101c60b281250006368c15a8361083204940018d9b019e00043648d95043a0bdc2a580710aba3692038c6c90002153c240805b076a0e743c387fd0e0e01c217bc0031b2a087417b82991b32075c20c807f0506033c02d82b105090bde1b083b320a1059609280030002016c36486c7016e02f4061840f08520344158816520a605f401580e101d6091c13582f71bc637f46c48d7700fe029c38c871d0ffa1fb4383872d20fa04846d98dc485ef049406186c7016e1b24000816502fa00ac123826b01d6000c21482b10ec909ae14382831b99082e068805b1ae600d483f4165800610a415880d1081e366c6d18da105060582092c16500021b5c36486d50d8e09ac09290f705261bec1a1808707ee4194035412584d6000c00086c90d8e0bdc092808707ee3684016817c824b0bdc0b2820b04d6000c86c800100b61b24147808320a605f437d80e105220bec2a784810e221c7c2f38dc71b16075c17c872302491c7e8298dd71b0a068c38f471180b636446ef8dcb03460be40eb87110e471cbc3ef874c85f70a440cd82fa8e3f1b24041800102fa0384829800321b2016c03f841d0bce36fc6c282f902421cbc3ef871f014e03241bcd0711ac10bee00182b10d92020c000817d01c2414c02d8ddf1c1e1c4403e91150e5e1f7c38f8763014d0bde0b2820b04d6000c000805b0d921b1c391854f0902238c04383f7005e00b41ac8363208a367c6d68d9500720eb421083a30f0e1e243c787fd0ffe1f043c186f70e9e0de41bb90db0006436430485671a6e016c8398d9903ae421485480110442086417d82f70882)) (q (ReplayFast.packedGroup 6 0x1d8e185839a8ec315b426e475d8a3611e2139c2730dbd1d663b485fc8eaf077c102475382461ca4392474f8c1a17fa3a6c6170dbd1d2e1c48621202616423a3c58f07350d9e28b81ce86170d9c1b2868a84230ba41084303860619f418540c780f2031a142c05f0509125635284948933044c24c474580fa43b23a1c28b0fc91cf620d90828e7316cc804420b80c6082a39ac0791fc90f061e183c08e631b247fe406d80b601b22c3c68f0b0d1626347858882cf01ec0b3409380f2024a0b4c07b02d105b603d816c873f01841cf439d80c20e721d1c06107450e8603083a082d701ec0b5420d80be0832093c05d024d048e02e81228243017409043e180fe0f82048c0790121119e348846688d71a4423544698d2211a2232c69108c91abe34686ae8d671a3435944638d22118a397c3331f41162e347858a8b071a3c2c145858d1e1612396c7f50f9d17fe40285fe8e4720143ac4721900a1cf2008c7ed00211c363fe870c8e3f1ff43c9471d8f021dfa38dc7810ed91c663c087608e2b1e043a247118f921f1a385c7c90f791bfe3e487b28df71f243d746f98f921d0a37bc7e70fb91bd63f387d08a9320442a446e190221f5a368c7750f491af63ba878489fb1ffc27e46758ffe1d1a301c80d0da1180640586d08bff200c36845fd90021b422f4c8090da1179640386d08a931fa433a40118df2004227ec6f700210d26194819f050e0d2227dc06711c113e63739014842b019c10a44f78d8e17fa123c085048d0906042824089eb02147e74245810a091226fc6c909ed13763638602886f1b2427c44238d9213ea210c6c909e904c6032813081430204050440f8d8e18021fbc6c70bf901d6031807482ef020c0bb4175810605d20bdc08302f50f8e36484fc86f30f6c00143438002355a193c0011aa50bfe0008d5085f700046a742b580023532158c0011a950a3e0008d4484d700046a142438002350211dc0011a7108e60008d3e846f00046aa42119c4a060470c420f8af200c20ebc7e70eb90746067907c837f1bc47e141b78c4a09d20bec4c10d421af20b2c6f11f890546312840281c306b42a7406f8a96153422684fa80d7186413b40398f821dca007c6db06ad00365c7833b1741001e3ba879c8007000c0d4907101c100160008d48800705940df8039000a1a0c33b8003000e053c09c8307001e00346f9400f85361a0c33b8307001e167c858806e800f000c01c817c800706fc1948039000a43dc00086c90daa351c003815100062b245fb82a31672352413a81db00d5000e00080030a91054600286d306ae01ac00c8150800f00046a38d4f0da61b546ab8661000d054687b80e101ae02040008d4700ce1b2436a829b00d6076c6a082750496028459c81b71fee1522035c0011a9a0a6c03386c90cee1a0410a859f05fe42c469e85491aa6126c6da4039800a43dc34186770072401c0df820f0272053c1838df300d600360068dec80d7001487b8039200e06fc107814f1bda0014033803921ee401c0df820f0d0619dc10886d503ae09e409c80df029e0c1c47081d1010206ec035840f02a1075e06f829300ce1a0c33b82c9058a075c1a78019046e2382107c32921ee41cc0008d4f1a9a0d840008d570bce107406f8293041e0b1412482390eae1f043cd83e28423053c11d41d7869e037c03386830cee04e418381bb11c2009c10590e300d500e600081d7000a167c06f829300ce1a0c33b8411037e084407080810272053c18388e103a20544166800f21c603140d6803882a319dc3408151092e053c143819f000a43dc83986c9039a070c2a286ff049243b43ab87c10e721e6c01c8d711b6108ee03386830cee433411bc139060d084620880011a9a03841b080011a9a167c6aa83b100c20a1c06f829321ee41cc10782c521aa09246a081d521da415c3aa420f80020d3c6a441bf800a000487b8d45029e37420cdc1db0409001600281659b3a00040a78d3e81cb02147e840a780c6012403a40a597fe0d045d4407186762e5a006c6c706520592003c0010d8e351419485e7217d00161598001000a001c0eb40058daa01c43638005010a0a64121824703ba09ec06b81d10042370434186770da603040d5863d061a029411b81ad035600046a185491aa6428469e805f1b5e083407382f9037d001e36a80710d8e001404282990486091c0ee827b01ae00846e0819f00f60034062842921160394003814f0072066a003c2990d8e021412381dd0002350c2a480d32142001a052c0210032000436986d50422351a002c19f0d0619dc05380051b8e375c0d581ad061a362c0528e06800b1b1c05380c1017e18f405680b900e21a0c33b86d30daa06ac0d6830d01c2083c11b8004841f06b40d580ad017237040008d451b9a36fc6ed8d850476017c27080e705f237746d781bf043e083a11dc047041508de02382118cca082e2e88074814f000405381d79a9e053c6f6417d8da6053c1ab40e58002351c1058de6814f01c40be80a7029e370a053c07102fa37040cf807b0d92017c07284290a96157407080a70652075c11d8249042208dc3ab87c10e421044851423b81b6071437f4211829e3782053c4290d92153c2408dc1033e01ec6e68dd901a61044053871d1baa1fb41b083af2211039602f8dc1033e0384108832903ae082c20880db00f6) (q (ReplayFast.packedGroup 6 0x22ba7b8c509095a0cbc3468f710bfe1fc47d888569ee3021c04287610c1621fa7b0c34111193c4630e8dba9d5b020404286231d593b8626384769daf352c42e483f8102021415f883e9da302040418ea78a3a046c0cc4e0f9f62127425384ad120e240c2228e078d4a125a6fdc087010a182c308891d0ec224626fcc5150966350a6fac34111bd211e28888468fd31fa42f24df18102021475381811da1365e05b80b3010e020c700854d086d0d1634683449ae3159c2c24345868a352e2e186ae908f381c42348118a0e1a3425686010bca1bec40848c5887e11922f1c0870106143c22384228b37166c345413d9a96211409e8d4b004a02cc09888c50bc613142f048c58dd617822f1cd4b01660094098813d0bc51d6604280830656365c3ac483f8c3e09da2f1cd710bc30d04478448f8bd21bd42c1413d8bc2352c6fa813d107e0cc427f86dd0bc604cc6f8848f06822312247c0b3004a04c4043808302c6123a462c68d010e02144468dfd0c061c6c19582310eca37ea2f1c8451a95178609e8d4b0bc2383c42245e1827a1b740428d4b1bea20fc19884ff0d1a02dc05a808701061db420788c50a2237e46fd8ed70bc23c442f186010e161b8c27345e18bc2179c30086030e161c6c19586730dc6139276bc08302763ca26fdc34111c9231605980250262352c6fa813d107e021c04181630266123e6fc8dfb118a113424783e29bf7021c3d9850f068237ea769c277016a02a41664ead83fe09e2712c76d081d383e36e8081010a0afc13b4e0d82c608c47874e0782c626ca6f8c31b1be122d634382f0915f22d44f2860f115d22d6303860b116938162de85b5110520fe1a0882c827b04f441f4df986822352462c081010a0ca475681811da520fe6a5883f108b0d04462483f839a02cc01281310266350c6fa8d4b0102020c09d883f068237ec6f0483f908a20fc2568df89bfb021c042860b0c2237f447248c586762312701c52509c9380604380831bff11342114735806601b487787349bfb1d8446f4dfb919a12b446d4df9810a020c79183291ec137d60408083026637d26fbc70508c9352e6a58833021e352c4198081010637d628f81989be71a843604d4b827a352a6f8c2d105d937b605b80b50166021c04280830db21b4c36d86ef0de2248c037876d122610dc207890b123a14943148f909bd702d405482c89bcf1c0c2f44ab3956617926f2cd7308c5200634688009a9702cc01281311bce37946f4892b0102020c0e681331226352c6f04de98d42131437586c09bcf22fc18d833f11f1352e25884ad11fa240c1c38d4a9bcb23e46f1c33f117d378676b8f2303023afa6efc1db09f61a9c16d82ed02660c1a245c66b0cde122a6eec6d31bb707a40f5868a9bb301f413f90c09baf15742a6441d883a0d841d14dd581ce1e826e9c5111b1537460d390949b9b044c1794dcb81be06b40624dc9852209a46e3c1dd048137162da858b1b873f2c3574dc180ca124a2c4c5670b1136fe32787030fed36f686284e482cf067407381669b731c443004db78c2e13da6dac0f520851e8602e87a09b67015c0184db183aa094c8734daf8aea36b6353868a8f7718842cb42cf8e1620643dd86f70c5217ac33586e4858f0b3c05782c69b53203c3724da58a52367a6d0ca39066a2fca6cfc6cf093e40c26cec43d093e11926cdc5590e2220626cac6eb0dbd364e28a86de9b23145423b4d8f8d4617546c6c6e70d7d362e22684de9b1303ac0ba4d87871216426c2c3a70915360e22390409b03111c23b4d7f8dce1dd26bec6130dbd35ee2c18d798e5a1f6a6bbc6e70dbd359e3738d669aeb1a1c2cb4d738df618026b8c6a1203935be2928d6d8a0215626b5c50f088e11e23ffc6090ffd359e36386de9acb1ea43e685830cde118a275c53109d5358e1b7900e9a77181c69d4d5b888e11f26acc1ff05e1355e2eb85909aab027c2064d5386360bca6a3c5110d2615b41f884211a8e0fda6a8c1ff0b25353e09586a90935353635483069a97111423d4d498b8643226a3c6270a421b926a2c5e90dee17c26a1c44508f135061c9847e85df0b6c1774d3f8726165a69ec6a902560c1a69dc6290bdd34e637686de9a6f15b41fb4b8d8a220fc42104acf8ae200c255cc52509cd2ace3d5846495631a4c35848e38dde1b7a470c7c30f8a1ea4408c7f308ca19b4358480d8ae215bc01847f58a121fd2405c4ad08c60dbc2064809888e1082403c2b91c051f7e28187de900b046c1784803854e098a400c3450d591ffe03f807d0fcd1ff63f987da8feb01ec03c8335030d1fb687587b90fd31fcc35847e78ace17c23f2c6f10dbd1f7e21f84e88fbb144421147d78e260d8c7f747d18346067c0d38ee0876b15cc1fb43ad875a3dcc1df8f6e875b0eb41da8f70835f1504226842081e306bc07881748f9f189420547c98ae618f23e3c0f502e91f0606e804b1fd11ef60d182f902411ece226850d0a7210823d7c20505ba0bb23b0c6150ec10f3602483cd00e9083e2bd820e8f4b02040cc479d8a2e100a3cac3550dbd0d461a886de8f2710fc271478f85b60baa3c5c6590dbd1e1e14a82cb0f0b187432a86de8f07185c26e47818ada16423bfc2950ca60b223bac61d0dbd1dce28d86de8ee309c426e868705d91db631e87658ae6137225ac4b5088a4102318c6310189) (ReplayFast.packedGroup 6 0x141c818895e80db3b6401a81c31fa2135c06885b3093a016401180131dca173c2e5839b1eee20844b2895d00da20e4433896f12d2141c38480fd0c1a15647e787c3118e3594104837109f93f9605e80b90a993b967e884c5017a02e4033854d1ea13b667e880bd0172018c2628ee49c4338841d983bd1db138860318e23074e38827cec5cf1fc9239e21688e69eef0ecc1de8f76862f1a8c18b874a9d1f018c7478f9d078a39fa747c3b307623a3a7fec6230dbd3fde0318e8907663e627f4c5d90baa3f96433842d11013f8e21e84629fa33f447f0c31d0dd63f4e34f86c09fa30194031831f02ae043c7f64fcf8d460c4c7044fc380ce018c1d783c31c993e467c8849f0956257a7c8c9650942265a7b8c2170432398278ec0bd017201942a68f1d0a953d860328445092d3c7622684969dcb15347354edd867e24b276bc06700ca0c0a75ace43042e396a753c21d04323ce274cc62303fe383e6ba82ea9c13019c03282db061137f60338ded8ad616b26f4c0631cca086479f4dd780c6399410e8f649b7317e42fd85a6850b0a0414243a98d0a1a240f6439d86b60ea41ce44ef89de410a0f2c1e5042905b6270816c824f0674073812681af035c0c780a08cc70dac345465f8cbe1b643314da7832636220d7c51107d206ba06ac0d500e935ee2f486f70bd535ce3f887cd0b052656354868a923b0dcc485c5670b05241e188903a859f181c29282cf0cde19b43ecc7d90bd50b3e2928607059e2332481c3f108151c2e2b5870a91cb1aa424848d58c1a18a42b38d7b0bd5234e16f810d05e12336280852509c522fe312809f04ed224e1bf83910061099e308833303e60a8c133488d899635aa3b2c087010a1d923f1c357053a193a396c72d0fc5215e12a808d107e223434f88930bc2170c1a0885691270d04475488d8b66023441f831b0e9622344f788830b7a3ab44ed488d811a22342da85c31d5a21e2446c31b0b661d2c0468887106716e475689de90371a7c3a5c6eb0d7d0956046883f1246206c45f831b0e9603ec08b890310ba3ab448c860d04aa16e449586eb039a37a448989071b3a1eb437a883303de162c1b988fd0d3e174c35f48338102021441942559d5a2464040808504aa07bc419c62504f109562da860d0d2e09542b28fcc8e97023418d82ed05e619f434381ef03fe1d2c42e476f8dd6133c360474b811a20fc4918919117e0c6c12a892b0dd60734360891309ae10b447e42558b72183404380850d2e3f342b3891d0c4a1372046c08d0ede24ac3a58923063622fc34b8ed710361a344498dfb0fe217fc4918893016a02a4040808510ba0b241528eb504aa3d7240dc88d1226071c41985050a16206a3d9cee905f23d1a3a5c31b011a1dbc495868d117e37b44498dfb027a1ecc42e8f111226383c44687f10bfe0cdc41988cd0b8e16f447e874b1231233604080851ec60954760488d8a0e140440dc9030bc6242a3d9c31b011a224c09e80b5002a009c10a885d0f66172448c820503e6382477247b39126021c0408015010a009c7a28ea3049e094c7a38f2f0cae08142c784068edf023418d86eb039a1a7c35f89130ba6173c47e842d12451d66310839a8e9b145c378874c8e1717342c8462b8b261a1c17544bd83e6162a1efc9950a4a266216cc69f0d7d02361a0808c84af009c10a408d811a0c6c043808311e222341978dfd04ae236c16c88d50bc6233434885070c021bec81088d307be367429080fb07c61a2417643df9bfa0cbc2838691093e106a16cc08101060b644168ea707bd106e6dc855887bf0b6441688db0a0222346fe832f0102020c46686911bd2234c28f819901f635cc6ce42d982c637a446d850109b622346fe832f016e02cc041854711a643ac291870b1b4e180212bc08d11e20c6c3b782570a2e1bac0e3882d02c63a6444642d7897a37ca12bc6eb063602dc05980870106235428687b3086e108c33d8dd70d81023618d876f027a021c041868d1ec20cbc12b81c3068237f441688db1e3a2334285808d11aa14343d984370846234c290867b0d0a1a5425185fd0bfe203c3f886e50d5a189c2d985a6811b23342858dfd065e1a340b1843f0bfa1ed437087df09ca106c0b188cd0a1637f440d832f010201dc04280831e22145c4758df511ca08c41ef8e931dba1d64045808d034a19c416c82d70bda13f431590fc9e23145c7884f1d8de2178c28a88d502c63a6604280831e1e08c43a688e49beb021c04086170811378633782f301f611a26c3c687040a0baa46fc6fb08c5211e30d86de84af095c42348c98a3e1022423c341038620b212bcf61065e1a343b780850106142412b83411bfa23342fe85e30f6a23540b190eb11a6111442384b911923c4c11888e491930204042808309723a64789824f1e3a146c30b8794908f127425890411191095e2848f61065e1a3418d876f095a095c42386970d621fc42ff86111be9211e25685090d1a02040418dfd11be17fc40887f101f61ac43598de10d2a16ec46984c31191095e04380850ec212b4284817f065e1a3404080831ee23e446c38fb10fe217fc302860b115e1bbc36f88471e1e095c74a4d87810e02143b088e504623d8c2e185c711d6232430d856b1b0d3e46197868d0b663e446fe8fa18bfe1fc43594f91810e02143b0832f0d1a3ec43f885ff0b92))))) (q (q (q (ReplayFast.packedGroup 6 0x3d2a0b4c5110811010e03185ab1cca1214031804308d90406354830c8087018c1d280b90156127402184590956117c2578e71020205a428b81cf0642272a0b4c75900c60ad436f83531fda157c3748dc1134904061d2804308b2018c22f8e710eb212bc255851f093a018c15a86df020214846e081c51f2104060318e7f0abe3f444e5404380c603ec05c801f0b5e1c9470b80431c76063c0bb404380c6019471880fb0b5e1c9470b849d01c60ad405e80ab00260674091872b20d6010c0508625020205a41ff8979132611fc0b183fb1cf605b436f8e7f0abe3fca1ffc62500ca124c36f83530abe3fb20b4c06307fe0ee4738410190820c9c41e404380c6019471880e3033a048c395872720d61c9470b817f020205a40218e7107f639ec2708e7f0802018c15a80bd0172065c36f855f0a951c9603180651c62038c3928e3b033a1d4c75a47258076018c0328e3101c6019c72680b9003e05dc0bf81010e521c922d7c49d00ca35ac4bc84930a4214e4036897f09622632242c5ab00c6019471883a5090239bc7478e7d090a0ee473f8e710abe16ba75ac03b030204022d7c51700c60ad407d80bd01721b7c2d787589d1f018c0a98e648eeb1bb428b87749cf31a1423e4e6f80c639940328e3108da121425284a900da272a713c3a71cf1388e32b8fe69c3f019c35285ac8f17147c23e43798ad616421a8c3510f160de22d5ce1f02a616aa382c7050d65387e71180630b560ecc0a38e1e9c4716ac0a38ed489371a2433e849a9c431a5435845ab9aaa05142d583b307863b6a2d5c0630b56388a6aacd5507660f0c7be4dd587660ebc6ea4de98c3a0de26eac0630e723a2a6d4c3c31ee535ce03283c31df535560318e65075e39a24f5c61f0dbd0a1610b828486f302ec05582cc804702f403180230e920bee1bc82fa918b140c46247598046004c3ac49e1874e398a4ebc6ad1b521fba4c4ce7d077a3e4a4b7c0671f863d5a3a3c3c31e8519d61e183c51f3516be6b5854e8b570ebc71344f18ace18242c2448b8ad6164a239c6850cf2125a238c5dd0ad6165a217c5af0cf216aa193c51b1a8507d601180130e8d00de1d2806700c6008c009842f011e13c47328f4b07860f147bb8f7d1f020c9c76a8473073615f42c78de91e7e00dc89181d303e90c9e278808f00c639941e18f77077a0f140328eef00ce3d2c217842d074a0c9c03680e312de018c7328f811efa019c7a580230026448c0e88f3f1eca163c1cd848b0bba11c43c5426f8b1e09bc10244f18cea13c40a983c3017a02e42a68ff68917181430e848b13d6275c2b38d730d6519d627883bd0786023c21783a50046004c0a289e10cea0e6c4c449e1817a12e47fb8d6b200519d633a83bd078626260a98f928ceb0f141e1867502a63e6a33ac58f02a626220fac7090cea07d24c4c06700ca3bec7ab8edb1e86038c891896f8e0e1ca639487bc91cf1a4c372474387e20fda35dc6a51ec113c603684f1093a12c425584a5134a263428d81451a8513c6047806308db054c73e442b89e2152a0a6c6251aa9023e216806d075e0ec404789eb0d661fe4388814d1312141c2ac414d87660ebc031814d0d7639a20a6c08f0a3610ac03683af074e0ecc1d287430972053423680bd0172018c73b847d088e151a3a1c3a500c639d4236c3930bb910ae1d883b300c610aa047c3b30762018c047842b9cda0ec41d98063075e054c745408f87660ebc05e80b900c6023c2a6896e811f10ac1d783b311ce19441d289e108da1d0c226848109b6018c4b484f11baa3a340478e8492d3019420ec6a50935023e1b0841d011e0f823a1c3a70766018c4b4446d874a10bc21583af07660e9c47386db13c201b405e80b900c611b42a687431baa25a23a1c0b9017a1534240806700ca018c71a8e4f0e8638fa6eac4b90046004c2e4839a88db3a2473b84df1b1611b426c49e1817a02e4031854b12df25bc74449699cc6018c1d383b3075e054c73a48e78766239c4b449a1833a3752473c06311ce25be0a98e6a91cf187419380bd0172239a4b4c61d075e0c9c05e80b91fee239e811854a864f02f405c80630d92152c19346bb8766018c73584b91fc90ac6031807900fe38541fd8e6684130a341408e6f0ca6396a036cfd100da0ac435d820911ce133c1d280bb0156019c0318023002625a47328f4b1eee0e6c2ea8fe9059a375a4b4c3a5017602ac03380630046004c1d983a71c96398c1cd85d51fd2163c1668eb491cf1aec2e78873128202ec0558063138e0b341558e5b07663d92458cf771cc920e647388d69043018c73283b11cd9122e30e861713c10ac61048e8f1fa202f405c84c50a9908260368fd1063e3b5c1588edd04110ac626b8fd080db0c747e884cf0dd601b416c420989ae231a036c5cb00da03ec7e886eb09ae0824245802300260e6c2d9849d017a02e403184c50b9e3e744b7898913ae26842838373087a119415887ad0dea12f445886250dbe14442a38e7707663e5225ec6110979122e2e789c68413008c0098fd100da135c1cd80fb0b661274031820912ca25fc4df84c506e618344cb843d08ce1eb43d386f50586160c24583b31cc5082626b80fb085a25744b484c50d22141c306895f1b3a1eac6d285e480db3f4426b806d0046004c1048e210b960e6a104c06d1fa212744b2895d098a) (ReplayFast.packedGroup 6 0x3ffc2c24d7b8ace18246bd4ebb9d7619347644f978d3e16c27cac0b10e253e4e35285b09f2314c42714f7f8ab240343564f73805a1c4a7b0c52919e53d5e2da85b719853d5625884a919f925ce01a8972925b00d4496496b806a25aa3b7c6950edd3d0e14882469e7f00ac016824701861c4a747c0bf01823a3a77bc4ad10161aca772c44f00611de63bc86b08fcf18243f34ee18d2e1aba76ec1b50189202e28f87f10f52202a248c6a509213b6e35084909db31bec3e94ed5884e0a647474eb59faa1f7a747c247005e1c4a021c04310293a2e22880309d0b0e243854e7d89461fa2737c5b50c9d399e213863c9cc7172c2b58e4c86f3172c1bc4e61842a10ba726c69f0b4d324625384b1192138fe21f88cc9c4710fc46686931c4536166c2846288b3114434543c188b20f0271ac43f0fbe406c2314e3181a641d2717c60918f9388e80c86ae9c3712b42354e17867630a270ac33b188537d61b9900a9bd30e242cb4dd780ae10326eac4ab093e32926d4c38b0819368e1cb8da18402165a6cec5d707120f4a6ccc1a9018935ce15f83509aab0e5c2064d478bfe1fc48644d45862a0c0a69bc60d0c0532fe6bc8584957312ac2568a6693af181c6994997895612b465f497f895612b466149798d263f324b7c291059925763fe8d3a923b00d44ae481d8d1e2072481c4a5199921060f18297048d20e625584ad093e32a2411c6070c122a5a410c6070c12349240ec6090ace35123dec6930fd11e8669a860d1a611dbe25387e882c3185c6a34041883e0102068c0d102c116ae06f85aa890b1a5424242cf8c520b3a0b6c1a102d91d66304891c8ea7144448144eb888613aa3a3c50115711d1637686648e7b18743324739850e1d12398c0610e79104628a8ee085631044158428583620a120a6c51f02991cb628b8df48b1318242c4432186421dba395c5071b3900060008730856701ec03f8da300fa366487b90d705651ca6364817b005a1b1c82f80c10e26000a393c6151a6d03de0d880f685af1ba416b40d5821e241a023c04701a913d614b84f48e4b10a414c80c48e131c24454861511591c26311861913a11c1e26385628e03076c10a46758fc2193a2d7c4c3092516ae1a781ce8abb15b430a859289fb1a2418444ef9b420cb41988a4a891b0cb41988a4c890b128c21e848c8907145423c44018b6e1002236c3b30789117e353856b0b4d116622c8738878311641e08e8a88b30ecc33a442b880232fc2e18ae8880317142e08b1487f318342c583bf8e5a193a07bc0f709dd0eb60ee8204873b06c46c440c7819a105c06343678aee00c21aec69313ad0d46377866085630d741f0428b81ee13cc8214285884a10aa140c6e704df0c7c35f420d8c2e15e41f783f684131bb44f541f580a202820cec07b01ce0674831404180f6018424181a10e020e7201dc03b12fe129c4bc403b895a128c4cb4035806a010401d83b300ca018c1d78e3483a7146c23e41d18a0610fc23141038dca3ef435840cf83a60a12020c0410077054c01d4095a1ce41a46ec4041806a0ecc01a83af0081010e3f990c8808300ec01a85ab00c637541d384131cea033c04a85170206010c02080e300c6016437e807900fe386c1fd8e848087018c17f80bb01a63984711835080830e940318035074e39d404a85170b5603ec05e80b9034a3fdc02180408207018c03382f91c9d025603185ab01f600ec07180351baa104c1d380951ce9033e03380631c9e02ec140828d1cc2440c746409580c602e405580cf039e040c0338e4f05fe016414582f90346025437e80d31cc20d9c1a8410380f201ec70d818f1c7d033e03380631c9e01641a78e610502034c17c81a30dfa0c5440e4095874a019c03286dd0eb2187423c8839011f19ec344830c80871d646b58d430a9d010601a8063082637540338e4f05fe16ac071803b0dbe0d442af8e611b823a2414080d3034a12244118094807700d42d5806500c6004c01080431c5e038c1d384131042398c04781a50912040c72d80cf0076010470a826f1c85033e0e8806300860e942d580651c5e038c6aa803508260e9c731808f034a12240818e5b019e1cac84f882100ce392c00280bb01560164106875903ea390c0e984fd06c2399c1fc83fb0f2a385406680930f42092410482ca841b018c0328e2f00ce392c25c830305f2233a0e8c04300c600d41d382b11cc5040e03180651c5e019c725828101a60ac43d0408f8086018c01a8d5500ce0194735855d011e040c03180651c5e019c17c8e4a819f010c03185ab00ca38bc07180670f7a392a021c3b3006900de0328156806b00d402185ab00ca3bbc07180cf01a200dc2ae81d0806f00d402185ab00ca3bbc07180d1006e07467bf81a5082a019477780671e960164181828b05f2207437e4037806a019477780671e96148401b82f902070c0c46b40cf8b56019401a806301f6055a01ac0430802054c6d48153074a033c2d58043006a35cc071867512de087414081d10e0e1c24836872702061d1c0e9820c820707d422c8102819f033c02142f7854e0ccc1a640cf8802019c0328153075a033c22f83bf1dee0bdc7aa445f819e019c0328efb1eae0bde10e828105ed1006200834f1bd10f161de83c51f2d10061a78063056a0d9c1a881530ce90d9e05c80ab0a3e0d9a1ffc0671bae)) (q (ReplayFast.packedGroup 6 0x45be633833b183d45b63548458a2d713743198240a2d304240185167a1ee3e1616e82df00611ef634687bc85c70b841714e5b8b1e43da10bc2171cb50b8e17180309e470cfc1a08ac4980300d443341038d26040a42fcc0106822eaa068cf851e9e3df47348f8f1e460a340cf80d08457017c02d822b10bd45961c2811122c7234c17882dd0061458621e8cf0842f088c10b8e4aa2bf39b47b5821d1ea5456e8ad86e4821714747d68031021611e269cc5191a7145760cc81b5208506ce29080428203152c2a281b30201456e19f833b172214945c75101987a30d42929100a07b1aa481e5159813e23228abc10f05e542b634483049a9f353c26c50a3867642b2664d0a3178d320e2568b8a98a3314462c8c670956320a628ccc9095e12b4628500b895e30127a3c7a92015396e7a38ea71cb545563798197832e1b7a8a9c33f06762e628a8cb9d229f0d045f9514d867623ea076c0ed01de1a2a8a5c5cb0d3e16b28a4c1c11db9087e10f8f470442396a3e7c51f0f9d451e2898420843f087c1138e4a8087010c47351458d2611763478dc308ba351a3ebc7d71fe9450e20487d78fae0f9c7fd51418b7a2ab289fd13f095e128c652513f993212a4666513d989612a462d513b887e140c81f4899806a226289bc22f226d44e60a183d0a26f0f6c2f851358ace17aa576c5bb0b7a16d45764cf7887e10f467b51338d4e16a2898c5bd15bd44be21f843d18d1434e3148dbf0d6516262c481d0a07f434c2fe446781f6119a268c69f09a11f4e1b985b70fa5134637484d1207d36f634c8531088636f4372512da25a40a467d512d89524414659512b867e31d2894c4a719951dbe346876ea24f1a9434583678aea0d9a892c61d070e100a891c697209944861c0847ca23f00bc102511d8b6a010c84e4d718c5235c2826c5670c124132801d0030b092d6e25384ad16b53f2e3048fca8fdb129c3f6504d8b7a413288dc3db09c54466313842e9f3b187420647778e461dda126c6290b72093276cc44f1b5d35c62da824c84a337dc359424d8c221a3c12685ff0bfa3e743f086e10c9e092c884424d849a1f843e690591ae20944884427f83e63b64359409584fe025288bc6110c122d8a7e5c6ad1db33f2c6b844f98f9a1ea46b884f908c9162676c8588877f18242dc82ab077e35c23cbc79707c105f62e9817c9aff147c6bf501b8dce1a8c189901a89f303ec85e44c18d42130427c511580a6066a7dfc66d1f7d444e1559112997f07bc175425989821b0a126c5670c9e093412c8cbf2211444e2dc864e96f72dec303860b0c122df2888c5250a5233da886c111099e11e2884c5670bd9441e2838501192544161c39090a20700bc22b5101a1a242a2828c4ab20a143fe3478f9ca1fb3b642c550fb8536079287cc0b10a9943de08782f08fdb1a543f650f3889e3f6a877c44f06d943b615382a515b1439e18d90baa1c70a9432750db889e1a2a86cc6292115433e07d90cea1af0f6c1b78402a1ab0c4c81d50d38f6a1392868c7b90f560742866c2ab154d4316153864ea183076c2d650bf8c521a6c3724d5f8bfe357a85cc56b1fcd355e30d8d568eab0a6c10a41d583aa00443aa90e6a16715ac2ca4e7d8d2a39f2858c61b1fed42ae30d8598a15310fc7df50a7825604026d6c56b1b59380e21f8e029aab147c310809b1aa94296152825ea1472f8c2558bba9993317c2588c4a993b2f042578bb299230fa42014839999220e46488c9c9c37141c70d4e358a0638d2664ccc9214a428a664ccc919c612a464a50a5894612bc65050a3997212846804c9d99a2129464e47e98d1a1fa23d2c0830f49428634b8695173d427e06180b10591427631488e6a12f425c68e860b16e5425e303860f16e12e0e5c1860b0c0e2e12849c60b0c0e2cb2848c51d0222133423f508d8a62239a845cdbf21913a163108e8486bb14a4253835ca10f14c43724f9188863e427f8c4d71fe142162ff877706992e0e69a860f170512de22284b6a107420c2da85c11975420e69785bb19812dee841860f0c1a2dea841cd2f0c222e02840c5090a022a1a0c2c50903093d8625384b119493b6e2928f60896f12dc76d507f97b60cfc63d507d8d4e15dc345507ba0f634542828a92a0f714042848a8aa0ef16ec56a5073949e140452850718a6233ea836d0cb0d61419e1b7847ca0cb3f2c35650619906142452b505f8c3615ac2e48590a0bb1a9434550498c12412282bc4270cbd4156287844700ae014c23e4d738c3e35ca669ccd30a0214145364cd399a614245354dc38c12370c48550538c2217fa828c3730fa71f4c48548df887a1d661b987590fa7237c3e9504f8a16140c2838a82a09b07cc7e6504b895a2f72824c60b169d411e28b8562a06314a4372501d8a0e28aa567c5990b260e5c5674de5a1f6199237fc6ff0df61a646c2c43d0a5236120c5c6911bc9022620680890315406e2e786bea03311346a750158ba21cf2809c5bb0eb140362e8865a8cc70da433150098b923fdc217865f08be43a2803c4a3095a33ea7f9c0c301620b147f94fc79f8e0992801cfcb0d653ffe2e8842e9fef15ac2e485929fe7109c3304fed8b9e39327f4cd27093e341a7f3c6a50b4d106e294841a80970f3c02583d69fcb10fc21e8cf29fa3128c53c4fc3894633f27dec03512c93e762b386091d93) (ReplayFast.packedGroup 6 0x233a46bc507095a41b2451c0671e9612247a8430980ce01943438679061121ce168854880b3016443948259bee1ab213ad04f03de08bc13a47c98c3e1bbc15f865c857b018c6ce4059857a01621ffc7f106bf1ea47f142bd806a25942e8915300ce01943538cc90d0e0c3202cc35f121e02f405d806700b2272c34f87c90b59016615e88d700b2271a15ec35f138e228c4df890f0c4e019c0328fcf05b61a9c66489cb06120c3c4a0904105790d7e487859d06be235c1888e0886bf271c01a89650ba6272c02cc8a3137e16e4306890f0c4e1a5c6a587f70e06193c15589410636271c48786270c1a16e46a587f70e06193c15082ad053a1fc43e6803512ca2094033806300b2085c1ff81ef082637142c2836f06be0f441cf849d211e374408148a3914617347de48a3938a272c2b5890f0c4e271c05e80bb0c7a459430a8d51114527162b580672295243e4e2806700ca243c1a08d4511ad45962e182a50c1e422a8a9c8d70682243a4e2c9c712820aac033842f006a25942e689bf0c1a174c4e585b3211618a44e291530ae6235c35385b0a08300d44b2868500ca127423990410075454e19f8940857b18342e182bd055636fa89ac61b071a1c2a892c4810076263424f89caa21b376c1234185866a06120b8c51302e1116630984588f9f027c3e751098c1244d2868c51d2219413e30491089f77146c8924cd3a09e334a6d1c6251b453b562fc8ed4921718244854d3f8c4234fa3a9c6170ea5226628688989b03188c86847718a1e360237ec6a31f75101e02e86fc84d309a43b84405880e1b7420249a180f626828a6c0492065414e3479052857b16f435942b7857a0adc0625143822e450a8a3c13105be0bb28a1c4cb0905372e14a8dcaa27b14242ac40c1817e030431e4f9f8102021c2054f998106021c2114e899f3e3e641db8e88a2030b8c8b64d4d825623943448d4ca1b71aa424b45a58b4a1a2a664c6a70b5903e607c8cc8812f186c8a98096a1a315c40fc85929fe706a48214e5b8d52436a69cc27904f60ae4123416fa1a238fa085c2db1b5d025e0b7849d0a3e186c04b811b1a8611e43408d39021625cc01a8965094e257a04bc16f093a147c0e180970c36440472d8ff2a2031bb469c86c70d92450c2b14e5b82de070c72d8c50a0af247401a84ad12c93fce62880d5067e332272dc33b21e538d631991850cc1097e118825e993b44f425184af1899226629c8d8a8e933d0476082531ec505be30d816f0dda070c04b8fef1fea0e0c7f987491fad05be0b781c3193a042e30d851f02361e9444c8d550215226623e86851c69042e1cc916503f622640a9810a9c6b355423e859708963f6a6aac385089211f222cc62f09ed1146352845882df147c04b861b081a11440b789730386147c04b861b1c6a102430d8d5522e6464a71ac3970706147c04b861b0b1e1024043916692c32d0c19d8b5488a305bc4b9851f012e186c206851f012e114482b839706de186c2b681c3012e0f6c04383f11f0a396c2c98fdb021206640ac896122de0cec880496198ce38d463d416f812e147c8c5816f0b92070c4b08d5520af186c2044dfd97e20d045cd4d558c36415c8c94961925a00d48a64651810e451a0b7c56d2316147c04b861b15621fc43d486510b2637f4043896107d6007c084865f033218cc0b781c1018925862b6859106de164c043836307e225847ed465195621fc43d4851f0c361b1c36f856d012e194427b8727010a10346aa820d07e20dbc2c7896122cd463e19f833b1635258648e803503a225828c5c51f0386025c30d918b22e646448c78408a32b02a405a82c4a31f186c8c79193a32615bc1c18590a327021c38981711fb62b3a8c8c0ab01760b120b8c10902e206628c7c61b0cb21b7c3a483830819463633d85ac932b11344ca5173818645ca6a7cd4f11c9462e0e1861b0ada405c8c2c291052a13da8c1c291048145ee02b8590a2e702c4162517183ba09128b5c2311f913dd67448f59043a3dd28a3c3630061441e18d9156a1e743cc60484af182d43ce2569170812f025c377861b0a3e1b7c86ec68321cd40263a48002993b035401a892d067e231a07ccc9d096203e27d0cfa112d53fde19991729f4345b48794edd9cd23d9c10e8f4e812f025c82f4141860a05041864ea78d1a3e826fec56d0c361c9c26e81dd22d525ae16d89948f0f0fb420144518ade00bc1f78ea70f0504ee7c586e31f1d03e65d68bb3095a2eea04bc61b1fee172404b86ed03fe461204bc39307f61e1c124856b0b92186c7fb805106de02041c181fb1d4e1d842288839012e02e405e8dfd123a25ac01a895f0a9a19ec305917b12ca10f48a391070315025e04080510f0e09241c1856b0c363fdc04b85c91fb63e1407c867b0b5a3b7486e865e81f30424176818f027603e2228c56b0b92186c7fb8e1f0d4a3f6c7c2845100061a2a44ccfdb1f0a460a3c3c3fb230e186c04b88990a3e000c3c390089133461c44c80810b92025c32f8edd8c6e18d476e51898d4e0b8c34551878c36454e0ff8ff690bf454c42f51858cca379487a518382120bb28c0cbbb068230428bfc33f22fb0cec5c4517b865e0ccc5f8517986762e528bbcc3d0a5230aa8bacc5906763042092cf2302493a9e30d824522d61c9a10bc2171c863a9c7975173854609728b8c4b11805))) (q (q (ReplayFast.packedGroup 6 0x89c4ef868f0b7218244f78f11139e059c2f3895a82cf1424198908482bf02148e789df0b7211644f74127909a002c093816702be020404280831e0e3a84796818105d23b2a0b3c08101063a947858f3103020ba4767415f8016020404183b702be0ca4748415f8462056e0648734824f016c043808100ee02140418f4d1d463c247a58f45019200cc0ad815f08320d84119823520c503363108dba8017049c00580b5015216cc22f816d02d6002c09385b308be05b414e80cd239e02d405480850c36417c858865506de07bc0b382c5062e0c3c16d89e9117224ac176860b046208b407d828f0eb61b7c6d687ab09fe11bc21d8469132105b6066816d1d5a473c04284ed13d2221c49588b904623944151895b061e394a0b6d1cf016e02d431e416b9d5a0b22093c00b0b66049c8e780b7016a02cc00e80a902d6023441f82570c7a10ba0b5cead2329059e756800a824f002c0938167001616cc8e780b7016a398c0b5861b0c7905ae2b5869f0b5a1c04245416781ce256a093c081010a0234311827681cf23c419c892a8017002c0738e3b0152005403a84d7063e021c04085b30d8a1b6436d840881cf002c066c6a7120e0c4416d8135060d022e1028fce80df0cec4a4400b80de0184043808100ee021404185e11b0e04f472a87d1019a38ac7088e2d1c6e38cc270841f06c20f8414384e106521e6c3cc800720d21cdc0dc816d02d6022c0058738819b16cc6c38e4d027a02040428083019a38747208e5906520a1c0738789213241ac6d881671c9206041748e2881cf021c7438361083200a400a85b307460e7c24383a507563a2473b84cf0735033634f8087005200540428083083e12240668e3d1cae0ca414380e707460e841ad83a51ce60e6c2f184c9096e0f7a073c083010e38f40428e57010238643c4909920d636c40b382111c89033604080830e621e248358127019a384c19480e702d9049e398878d200a122404280831c72039c0938341055d0336398908f083e068c0308077050e033484a4e55810e020434f8029002a16cc72a84d109920e6c2024e55810e02dc01490090166020c8f74e4d8d3e02dc05a8087010a009c2d986bf0db21b9c3b68e609b0f1a7c05b80b50152021c0408015010a009c2d9831706261afc36c86e70eda0b3472682771b0d17862f083111c77277c47888870b7227bc8e1833f12b5178649585e11256277c35382db060a221c2dc89ef0bce0cec4ad45e7802a3f3c41f819a856b1b6413b42af810a020c71c8e2d1cb21cc4157816c80df01bc0418e3b010a3954194892a80df020c71d80851caa021c73d82b5016e02d405985b30d3e0c7c35f86d90db61ba437387650eda01bc7418e7f086e179a8f7c06f136714442a545e78bce26ca567c621159d47b63149164a3d719f417551e98c4216428f3c61f1aed39e628d83931cf234fa8f2c5bb0d2a41928f1d1e3147e141c51c51e38a12142c60b51e1805a114c8efc7dd0e2e10828eecc5f0a12292a4a0c9410a1220d2832d065121546b62dd91aca3b718a42da86930d961ab486982750fed476653a85071525475e284850714dd47568ea8c2d0a1228f28eac5050a0228fa46ac40d08120dbc1ed88d4a0e741cc284850518e5474e1c3840ca3a30e043c3453b87d214ec21051cf810a021c3b04da18c460e646d050818ae207e469f4d11a1022a3c2828d10a39b181c3f451cb866e14242ff51c98ac61b7432d4e6f8c1a39ba8e3c4bb0a72158a8e2c60d1001470e41f808ca0b7073426c4dc58c1a3712659d05b0b0500ee01d89a4932f32cc4cb8c969b97372c32d430d8d4e0c328e0c6190ae613da276c3131b1d09d614e8274873b0da4276871284bf1f741ce8420845b0cbc12f406980d208b28dfc2c7237b188c0ff848aa377188c2c951b98a360e4c23b5101a20200c26e5c4291b9546de2148425076946d622290358d5240d28d9c52511cd46c6265847ea35f40241b18002a35b404c2579064a35737e428a84b32353015423b47b19fc610f43d851a78d2e352a22cc57308b1469631783b4a15b19ec8564f1780fa01ec78b51a38532091a7dfc525101e1ed47df86e4a343146c23f519f8d22142c2ff4e179c2e31c28cec5bf1a65095e12b80c4a33716f450151999bb6090273fce7f09c239ea8cbc6ab0bb908e639482389d270d8420c839e8e2f06c40ba46bd80fa01ec74942978d7a1c5a0f1c1e3052e08528c9c19b23230b6c187805305d93bce30a8ef285630ac4884518b87e21f72316c62d0a5a1b926b6c11705e51a862918d6c84b31a8412c51739f0a00c408282ec9b1b0c4c6c64251887a128c1284d3d85b634f223dc117099a11ea8b6c11b2075459e36485131aed454e08d8d6aa2971b1c30b8d948fc71f843f150eb986e0d045ee506d861e40ea4cdc1ff133541062829023866217fa7e7c30f0f1d09d62b386f50dee09d42c24fbd8d92408a7acc0570ca134f61888d3c8c8b204c32286e487ff128c1ff8ab09ea306a40ba4ef38ada13da704c2f91e9d26fe0338529137e3d426fbc05912ae01b43508dd18a5224e245dc33b117536761ed83f692bf00d44af4d5180ce01947ac82f91dfd351603380651a8920f628385091079272e0b190ea938f13346b549c58c4e040a4dfc06505f23bca4c9c0590a5214944c94965806a14a44af490f8a52) (ReplayFast.packedGroup 6 0x130c24b4b9fa1462e7a641c4dd07f609e23a1c6170e852b9e0178241048a0a641064a5d895a2002506c57b110d27e60158017040927be19887e893cb1b1c6be46c389ae1a8c36149df8dde187c15f86648c6318cc31848b59f0a0bc22cac8b50b29276e1ca81d2936f185c317825713631b6c2064999a3223f3a4bec11905e125b609584bf12c6084c4ba896d089e125a4bac3110f1d25b6188896d12cd25c62ba85a692db014c024815692cf00c4082890692c70b6c853495b85b615ac7d090b092ab0cd41968a3c929f142c52e424f849e3ae474f824b1d6124de8888d1292570afc1ab478980ce1e2223ac4b91a850e161c2839908ea458a491c38723412466311859691fb189c77948f98bba10ba3e4c5d10f9122be1b7814c91370ccc829488787e21e0a43fc1fd023a0bc2438d1d90a16142467148658d2244ea42ec62522b1096e34386790609094e20a81a70e19093e1278f5f04a63cf2127c25b049e3cda42bc3eb10a3185c1da4845815e08523c4c1db0f1120ee25384ad18b520ce87485c9232520a62b685968bef17dc389851109bd16962d185a48f231b7433247338e661e441d0479b920e1c023cccc530676302a3c6c6491c61037603180dd01890a1e03e828721291e261858db28edb10a431e439d884a0e723b4c64901a6104c03090748b3716742cd4739874e0ecc73a47379c2a322239acc610e630cec60c46c58c8e2e9432ac34117f5191e19f833b172517868c784ed963a13861a08b308993217c264833b07460cfc64144c9a2a212b4237cba307c30d045fc43c5895a2c2a112cae3095a2b9a10cc21b1e823d4c10c8e6c84370894110821b1c85089679782251c950ede10f915e87470cec1adc33f17210b16283850913f10abe2a58d970189096619a832d146d049e1998335141901be288806e81cf184c317865a81530ec41d98e2681170064017839a80df184c6b3400b86b60abc03783a30492022c47c8333015202d416285b30016186c12c84db20be37ec42e85c7076e23f43de8745071a039c093408b815202d41d1835b04920b142d9800b055e01bc30d91cf04b2136c197833b129e2194305905f0b8e0dbc1db8931078a022c3a2838d087e062c073c31101cd0d6e03784e10016171c0378ead06b50f164989135126d0e8e157806f001620fc1d188510b8e0d6a1d1c2af107e01bc04680d5062a15f412c808501060e8c1f088291c1a21721d1c06f0016171c1e283a30c8d0f1603791cf07890e8e00585c704620abc41f806f011a035418a8259010a020c7878163074511a6222905c81cf127405b80b30a9635342f3408b908a23e2037c0e7001601bc2de808b10c90ede04385030a0211a47dd846e81cf01bc00585bd01cd01be48c806f01170054013808a855f002c15791cf00160edc4f285c1078b3a144b643b7876e3a141e2800a876f473c75688af0016170426484ed076e1784323ce8511f917862d9800b0b8217840f782590d1a0cbc11885fd0bd21da437081d7045a191c2f685650ce247a4195838902c6070c41d43b7801617042768ead0992170c8e788af0d1a16cc1db82a7066617a442e81d7045a07bc2f0c621091513b627f80cc8993002c2e0835a876f3a1449843a39d0a20ea1adce8511350ca608787a485df07bc15ac31105dd022e42b82b50115096612c83a3076e17841ad833b06510e8e276800a84b30ad41d1825909910e8e00583a30a2207346cb45e1810e0204310816889db178427642598bc2096400545e78bce128c25689988bcf25f425389808bc314447888d9689db13b44d8825984b2258c2e3887089db002c2de887089cb10f4251846489c33ab442843df8c420f7a264c015004e022c42b44b78dda364a237cf11130111a62808f1112cd0f8643f91cf10f10f7e28d83931f3d0f164b885c711050ede00583a3936e170c4384361898e120a1adc00b129216d44aa4329801624642da8922856b002c41f8ead055f0abc43c85c313b50abe702800a851f12e408b832684b3021c04083890809095e30e900c846b021c042878284670c7c12c42118d92067628686de82db18643b2416b8d1e35ea0b3c6251fad057e33e86870b4d04f6306860713be473c4f441278676378a019c5b3076e0f12005c5b3001600cc093813d0d4602d40548081010a363418982cd056a1afa09ec1270d4602dc05a8087002a021401385b305b6363418982eb0d7e081436c876d08bd049e18f8e4c81cf0cec42e40338b66007618d881a801724ac0738887001620fc41989ee801700cc00588870442057c4f480e7003a049c0e389cf044a089c00a80851172182c118832f1f9e0c3c836819b1b9e046c4c8850702d500ce00588870442057c4f480e7003a0214019883f117208c41878f448067221c2d989ef0d4e16e46f689de803b016c05b80b5016600740548087010202140418257027a0c6c7a68ea31e123d2c7a28ee7019200cc20c8361046a08cc0ce40e792b6039c06a812792562134443815f13d2002c1128227044202d404280270b66049c10a816708be05b410888b904623f3c1878ddf1eb9084605b80b5107e18f20b6cead02d9060622184e482db02d4054808501060b1445c82311e6a3d7478682e91be105ae0af89e902d627bc2e28e8512e905ae41f916b1171059e05a8027042a221c0af89e90016)) (q (ReplayFast.packedGroup 6 0x19447d84cd02ad10e673e8030886b0b74812442b8d46395a209c57103b6164a200cb5b16d2128c5af43cd9af244221acca830a6229e214dd0831a623d5c69a427d8106366213bc4d9042b20e47c6420b8e3208b203ac07515da10ac65e85c7162501d603a8cc5233a2c6203ac401085616e457740498682281a004c1db0092002403a839f009200240ed835900e900260a18008834701e403f8e9682ef020c7e081cf02ed048e399812283371aa424b84730d021a24020415585460aac5c2414b8d1e1a44674413b866a028a090c4c700e7145423f405d9f5a11f2020ce5b220100260a7804902961734176868903b6066c2cf85b30082047c3cd83a503de081c0398e37079a082c48381e321d2085405f80c304fa350c23d862504ee00240e681c30a9a1f1c02e813b1eba19243718f68801309f405f8683086a1f1c004805d9f063db47c78f290826034c24389a08013068c08f805d082e055414d864901a61e34004812112a510d60e2915485373d947b341559c2e2e7c324885f21ca3c8a0a5c1db053501063cd8041079e076c020814b02aa0a6a1cfc6a705c90d6609a89068273110c62e40418b4204e402082e586220b6c1834273810e042c7164041828601020e7c6c91d150106031804903b61e6c10a80b5087204e413e80bf0b3e43a42e98073079a0e94139839f086a01cc1e683a50092018c7c282e506b201040e284c91de101060e787c70aa201042a3439f83b6085413e80bf016a43a418d82ed22e6070c3e38359073e151e3718eec873f14843e880410aae3b7c7818efb00f61da2020c0d3073e3bf47818ee300823be2139c0630092076c3cd8215016a10e409c8dbf018602fc874859f0ba601cc10583cd04e60c6c1ab82ed001e1bc40e1854d0d121f1c26f854688733eb423d427380c6012409c85cd0b3e1e6c774814f0aa2076c10a80b521d2066c1d282ed22e61a0c1ac8fbb0a2e09cc2af8eeb1e0a0e7e069841708721e8c847839f1ddd3ba60ed8215017e01cc77481ce9d171a2c22ac4551fe136fe6a1844f1d15151e2a38eff1dd636fc7824ee9809243a409c859f0ba601cc10583cd029e10d40e286891a863ba477a8dbf1de13fc622980309fdf12b457b410b86d2042a7ddc6251fdd3e8625184ad15f91e6e1e5879a886b053c8374121886a1e8c83c805d024241d419c89209ecb3d942438ee8955f2c6455782a715c13d7e6439131191d0a6e81d82ed042a0a6c0af479b82861e6c0a1814f02be0bb26dfc6491eb91e6e14d879a8873105c32484388bdb06b42b1424b8d5e1fc482c8dbf049617b27aecfb51a5a343424f8cee908b34942948d048af718642bd823f09ed1d4634687508e4b02143924075908a01d27a9c33716691e3620b878c9e9b1f1c75080b90a223a247c2478786f61e1a7a2cabd158612b455b42018c46175c1008d81112516a633e86870b5107d620481f5080507b611f81ec9e830fc44284f37899a248a79ac4cd1b053cc6347860d20453cbe31782569957297c2828caa81b712b446240a781b6029a2c8c5cd0915080610085909e5b08f42074f0b8c12351a784cf090b7a171c6294f09a0ee2b72783ca350a0a2fda2ccc63b0769080640682010b313b961eb892c8147028c19d8341144136462228d909d9f3b2c19d91e29d974774285850714a13ae666e860919bd38be7178c7e9d6314e47304beb97ce18245f54ea5990e18246454d8b8bf61a2a24ac44d1b1603c424a4ea38b6a1704605833114c13a8607a817a820f041c08a80309d3f183c86246ff89421bfa6a1c6a51a853a4634c90309d130fb48f0422d8c1608b2743c68523191b0e18c86c29d0718947de4d7b8c3635ea4b8c6a512e139fe136902c9cfb146c890453b8a1a14ea3cec61d0f3939ee25c91b49013143c40447818c2a1e0273bc61323491af603c86bc9ceb11148d54e738c12451271ac0632299380e3488e7c9a73187c69c47d38c121f4a080c4290201327e28390508f0f14443c349958d922652648c6131c6926262888c908e73140c70142e185c241f227ecc9f0a5232aa1e1c05320650ee633d84fc875f0ee41d78738877326241dc83c31ce1398637690469c271bac7094e59822e11d272bc4cf2071395630d85d70cc9394e2908f7e9c43432c7104e5183ba468a380c48b05361c02726c69511ad392e2e9881a8dff141c37f4e498c4e010a722c2d10fd5390e3488ab29c8314140b1903e9b7f36fc3574e3d8c1e351e3468d469c770cd42f24e398726417a71bc5d31fe11d5e364844720aa1d5a495c6ef125538ce30790a49c63181c8694b518c1218445a84e2d862245cc089903a9c571a3c3488c96848f15cc2bb82469c5315b404b8e278712355a6e5cdcb0cc938762ea861b0b253866189878e9c270c74175867d0d8138463db87c30ab1383616d8fa09c0b142450748298c2a20a26fdc2d30fd537c60f790c686ef11345c6429783de1e3a048d03b222a1e3a01fc03f06ee0a5c0484de3898a37ca12dc25b0b51373e2538e209b671bbc4f24db1887a1a544124d93871242ca6c6cd8d14160cb45044d8d86660cbc51a4d87866e0cd45a64d7d866e0cc45a1405180a21d8a6bdc5d70b2503be0778ee49aeb20340ff891882ef03ac0bb46dd81d605ea1c2c1ff0dba0e146ba82f09acf11542298fda9a9b3e14804868a9a87) (q (ReplayFast.packedGroup 6 0x1fe43568389019e05d443a4219893a02e401b83a500c60f4c26684c3042f033c43085b300b21a3400f886910da209c1628695087a1ab43f887a90e56207c07d906d10a621648118dfb0afe1e6c43a41a58d2e214a01dc0cf061e00ea0bac5b511021bbc39e40b9803e221201dc30911e900de600801f803e25cc41a8037003e033c032806300b200ec240912509b2373c48e87f10a0e10f43d4846501f60c6c0ab403b803e257c01b801f019e00d401d805920ae033c18d8fb10fe21ea434b891d0a0e02e4232843b12d202f629088d68173247407d88d70a42126c176406789721aea01bc01f019e00d401b803b9a8a231a01bc0cf0682095200fc0cf1a8a00dc261883500b200ec00f8904807700dc261883500b200ec00fc529003d00ee1a088ce803f00dc01d849d003e13fc41a8e2100b100ee01b84c3019e0c6c41a875d11da016405e80b90a9a26fa01bc835019e0c6c2a38037007601942d7801f017a02e44d94037803e20d405e80b9006e1c1c2a6830d0a22264a01bc0cf063600dc07d8547003e20d402c8067131a05d44d2872b0f521f0c3508511137105d6067831b0a8e019c4c6803701f6019400f84ff106a01642d785210ab21f0c3d484650876350a033c0cf063600dc07d80650a8e007c27f883500b2019c2d785210ab21f143f98fb111c2232a033c43900ce01940318f7d1e9e39a477882211efe0be424488ce803f22342a3801e82471e8c17840e382362014344878a803f20d405c806710c220bc01d8847003e089c11080e30b56054c7a440e380ce018c10d821f1e9e051c3d7401f80c6019c067821706a60d540328303105e20d405c80bd0a9a211c01d8059074a007c48787b31dba08740a38ee71d9a3d2c07181a51146107c091401f80c6019c067821706a60d541db8065060620bc41a80b9017a153436c88610076016400f830d028e0f1c176840302ea20ac34483db0a12137c2ac87c30f8a1edc3f98219134a3ea44dc421988721ab210bc0cf0636008c03380630026008410b86df04320edc2c686250409086605d80ab04e2187416442178046019c031821704323fac0678023017602ac16486570f29211e41788351182218405e80b900c6007c0a3815305da05d4344854d09be264c73547af819e008c05d80ab00261e541aa82710592211c3d748c1906a20bc01d8063019e0c6c734403ba24a00ea24dc065093520be4178707819e019c032831507721c1a417c8fb105e033c0118794905f20d402c80cf00ce018c261831b1dba20bc25688ff0682232a417c8c111d920ae4158341105d23ee06780bb01561b6430e862505920c6c1ab48f5819e008c0338065061e0ee44b5430d819e0c341a78f8a91830d0449348bb8c3a238a446c31b019d21860e180ce906b0734067481fa24a3f8a3e8c50f1ab51e8e344847c899301946e084730a4213223cdc5cd10cd14de30c86de819f14dc18880ce8f1b1a5c3a84769813e189413d475d89ae130c4d2417d8a1605f2383c0650986436a2a3c4cd022e00da29bced7019f033c19f88ba89f3382477844d18a160ffa260c86d104e21a428584e4819f033c76b88c1068223d210bc06700c6085a1eac5150e0d0f4630484f8861b019c0318f7482fb128c7f140cf925a1304067817d061a130c49c430d82fa127402c852900da255c346875d1b9e040c41a89410fe2190481188f482fb016405e80b900ce01940be89390a9a14a40368957094e354418688c082fb01946e084730a423c742648df6819f24b40678939097605f2067c92d09a6033a186c2db0619033e1ea84c10a8e255c26883d10a6a14dc34980cf0c4e1da21e8c0630b663b92067c065019e3c042448f9a819f1ac43fb8703125a207c03380630b9a25144308e6f055a0f441b78dc5019e088e1118e4e8ed324b40338063085e21842d985cd128a1834371908b1d1a08747ad44d189020f54260854712ae1a4c35887ef101e02f405c80670dca4274313894b0ae616c435388c11aa21d0c2a743d5925a0f54268895687ab130424e817d127224b403184a312661da42d985b507aa0e344a24769893a05f449c84a312661a6435787ef101e1da4298893d028a22323b4c4c100ce010c84e8627129615cc2d8867b2285168608b888c8a8f1344496417d925a01946e084730a4213244ab86e902f913260338e1f1f2616cc72444c192a2151c2648951125a13044ab875d0b4224e23aec059125a14a4726893302361ccc28089c712791cce25385291c41130602c84c11ba201b2264c951099224e449685a1898624b426089570a8e1a4c05e80b900ca018c77283d11b8211cc2d985d706de14842a589450086370c3138743129513264a884c90a8f008c3ba44c980b22504294806d12ae129c71044398d2a1a5c4674435865e0cc450e432188720c8481282df0d1210d408b8d530636146c23e8057006235543d744398642409416f8689086a045c6a981fd0871057e343867d0d061a242d690fb02bd0c8623d84cd204a19f419086870d061a2408b831b207602d404681e51d5a20fc243c5dd0b5911ee8128689022e1d7201bc063006d11b61fb84dd0532466212ad0250d12045c12a81d2815311b40548e8084ab045c6a98057063640ec12a90250cfa0b7c3418689086a121c018803508f5121e08b90250d1239f223dc0311c6a) (ReplayFast.packedGroup 6 0x34942e18b0a91032a5c2e18a0090f7339c2e18af490eb2e6c5118bad10db0cd48cf486781de417240fc44f0b5509d613a881f14b121661b781ef01c512ce0fe803084ab46040bac835064205d2110c4b31b2105d612a883502ea0d04110484f8d9214343f24221839a08820bac255068205d240fc2750a1232520bac175109e20d412a881f15621fe438887f10dde302c601850b10a62ccc30f81cd18123ef46b78c0690a70cdc829481f868228da12ac175106a213c5da83210d26288c5c486ef175a142c0e680f9103e27bc3088254903f2ecc55887ef101e1fc45d8881f2366211c3138d73163d211e197905289fb13f429285311941089e05c8226907b1b243ba451d8de63f5a107c1e3085d060e04f851c82eb05d4190883482eb460403a884f041e060c0ba883d10ea060c427820f02ea20f42518341093a03e45d7850d092920f624e8c0321e6128c2868c05092b14e424a4175908e20f443a86b30fe20d045dc81751445211e6058c03181e28dc306850b1d4d083e423820f18220cc4533420f908e083c423886d03060d0412c86cf0d9a302c6018c0f146e216419b86b316661fc43fb86251aca0dbc8078c0d03cf18a40f34847908e304419681c318b1211e03a8183108e0cb4429887b0682219a43dc1c518a1214e41e885310eb0d045d648538d661fc43e6832f0d9e1b346b2836f06822c7c04f875305822eda423cc0b1806211c0e290f2908f303c36786cd0d661fc43e68d6506de403c6068d7105822cca0c1d18100ea060c427821910ea0d0441a884f0306214c42348759816303c3068d46908f086442386970682302c8e28c0e8307213c0c1820f841e3a8c1988a648307213c41a818310b20cc452c8ab9039a297a0c1c84f10da0d04427886d0d2e1ab43f887a9106a300c51b8c07118a03ec0c1831b05da3a842ee8f2690db2e241988a2290d3189c1178db6909f070c41a484797722ed4423884e90cf071c07c486183de03ec6a94859839a43ca429c1cd01f120f61a08bb48433086441e8a58909f18347534847975a140c5d8479b8f36296241ec50b0a0a324a31dc6390c76031241ad17f1bf920be6ed8244891f1a3c247482b8a121d423f6c1630fd9209e1888806903f2ecc2808bb08dc31f2c370904e85df045c177480d822e0ad2403c11720751f5651b850918111f164ed80308f67288c2828bb084fb11f4091844b089207f40fb803084b3096413e8bf08f5f35b417681fd03ee1a2473e84c08a3b14746b58479089645723d1c0d9059902e605c8bf106662cca107c20f18211e6e53384a314b5017634a87508027004c02e472580261c920cdc013033505de0098176839f004c0e7445580261152020c013008109ce00982728ebb004c6df432180260c821e1c0130785041e00981068403004c100473d802638b2383c0131b950e1600983848d77004c4b646578026256a328c013116918c60098d668c57004c6ba45af8026259a077c01301dd0d9e00983668b57004c893457f802635322a3c0130c61148e0098f58899b004c8c444c980262032157c013055d0ade00982b68983004c8b944b98026452224dc0130ca112660098e0c8913004c7c242e380260b8a21cc013159d107e009889287cb004c1f243e98026201a15dc01305750d560098498861b004c7ed430980263f72062c013018900c6009803085f3004c7d642cb80263eda160c8af1215049e0938a49066e2d12116c2a304590af619787e884fb0cb41988a4884eb142c2838a5e84e308c471942559d062c7a113d053166508868798c10843f07d4050801b1ff50866281894e842f148c6cf81831c2242a2067c0cf09e1083e60585b5181d082e312809f04f1079e381860d04ea193a0d2c2310e5d033e10587d4817700ac88140b9865e0cb45a240aba30a0364165406d8026083a033c22f11f9019630b8fbc80c7045c6b540598702079a01dc013023245a201bc013013e1da415c82c10a3e066413e885d07d60fa469c802b1fe500d606f896e80471bb432d401f842644ca009c013106a007c26b80cf2042004c036896500b1007e0678fe10027033c0e180b9002616cc41a80590046007c43684a70d2a1ab43f887a9006a03ec08b84c0806b02e4009883500b2008c00f886d094e033c0328063006a0c6c10b8157074a136201ac0cf063601940318157006a133443340238172008c25f84c88047019c00f886900b202e400985b3003e01942568507004600dc72985ae804700ec0d24013803e2214009806300460f0410c402380c60f5a009c023003e033c05d80ab093a0c6c4308037106a151c2618059107a21a4436843d0d2a004c15e82c9004307fc311862a8027033c430801f104e1a340118013004221d410f8881057e213c10283370c22354c07d8ab2843f16d435687f11e62216210cc01f10cd05d6306919e8047018c01b81750046134c1eb402382ea007c10c8875019e008c10dc621037d086600f8037017205d42d980cf0de2008c00980210afa1744440860d0a2e086436f887b0c4a159c42782051f9e06947e686290495086606780230e9905d6031803702ea0f5c2d9805901720e9400f8065043221a42568507042e16bc3838521034a3dfa10cc47b019d05d601b84c3003e21b405c8695006e08641e3836f093a016400f8861099a0b14434881f0df6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x265e5a890491909264e4c9801f024a16f43624993863604bc37782570c6a002c4a0498da1820b2a4c4c6ef06ad25b6089848892d7445c5b0860b19c925463528dec9147475c4518cdc929f131c6c142c592d60b14579494b870e0f3a4a2cbb70c162c7a496c5070fd1243e31391b291f7145472c45bb83f60be21d8c44b06190af65ac833714c904be09785b311f60ec415e8951003e2ed42de8944877718943b943b18b660ec447d812e876316ec15e894a806700cc1d883bb1ce111d6083847491f715ac4964339866e2d3a15ec321025f16cc09791bd12da0af419c8c9b0b862b8a19cc2bd0b8e25b42e08af6857b25b415e8339003e23ec487833f1771243e2e1801f129e23ea19cc12f0672080c0fd831b0ad6002c2d9893d09810ce600f831b13110af64b6801f0b8e170415e8adf15820ce4568448b89160cb41998b4089172d4c1978bfe857b17042e3896d025e0af43788aad15a20cbc2458503161218847de448b92da007c2e085c7025e2b0434b85b3091612bc3f442bd8b82171c4b6890f0b6604bc4b685c70b82122c257801f155a2b045688697057926262d9897382be0baa245c6051f56122a4b8cc8117c20ce461d496f92de33043058b5892df181c3078b5692db007c4b4c969024a171c41a496b8a16141c4ff4969825e002c30d85b30dde196c31a831b1281259e18d84c092cb142c80e47dd88aa05cc3ee495f86620cbc4f8495b895212bc6654957865a0ccc59e494b9296254619f8f08929f0cfc55a494b803e2afc2e38bb492831bbc4a08356928b007c55a85bb157d04be00f86ab02ea171c2dd812f06822afa4a0c1bb057524f61c191e892730264204493381e60c1a496c39323d116be28485ae88ef0be423b47b187621ec23f2c6230fc9249e7f78b0c8fab15bc3ea491d817e02b4164490f961a141c57b42279f42089a47dcad50b86315a00fc01f0ad6002c2d9862123d2122c1c188fa88fb041c23e4905871a424247fc0091bd920ee41d8c6b0946317a47ecfd114d903a607482f091f707ec39e48f58a5244f2460c9890a991f562b881068f230ccc19a8a168f132d3c1978bfa8d770d8c08345a59b1a040419883371661006e017801b040915de8388d0e8aeb3f3c83691930ac704cc18143058d4e0c12097c12f158d036e7b08cb4803f1a9c00f85b301b6277c182c2db061e3f3c8c9830487a70c3c4954135815a43e2094c3351475007e00f831105b61a9c17283050252002409a82b482530c44002812905b6002c2d983d307ae1e2409b82b486bf0d7c409450f82920f5a217c36f1fc50eae1c5809d08090c068948cdc844f2bc42538af2844b0ccc59d401f85b6007c08b90de803f007c112857505b610bc2b185a50c4e10ec18880d50d5613641808f0900162ac40818f7d0fe2143c19d88c11d9e1ea4229846311260eac1134563801616cc66485770ac515d636485450d56136418086c90a1e382a112c225085e148431380db02061274476442f8d4e16cc21785750b4d089616d86a7044a0c441768137060d15d6109800b0ac715d439e422581b6002c2d98563044a18d431b81bd0189089611280da8b47146c2c0847908ee0e0408345818a36112417c8107072a11fa113c7d5044e302a287c4fd0b8e16ec76d8b0a889f14a45b5405188060144204430191ea0c042de83279946128c64b430195ca128c57142258dda16cc8e4401f9cf6007a097c5bb1599040619a8d8c803f007c0978521138a0402097c3010d56002c09782131a9e113c39e412f8d5616cc2c08d4e820316cc4b8800b12c6084c39e401f801612741808225003e111416d8327025e04042878d6b132a1e440868366864f1114472401f8602089424e85b312e2002c2d18327021a0d9c00f80308b47047419343018d4e002c35d412f8b46381c0978301132a42ba3c8d1a908f1089635588f5132e16f411245638dda037c3c8856291eb171c2dd84af15e923b6376800b0b6618743838e6091c3187432d48c18e6a16ec60145818d0a332206dcd3d0b02073435580db111b16d44608f5e8b031aac03a888d01b616f42da8b0d1602160457b88cb822e3cda2c0c58101b523062de85b5116b0cec5684581894e1a5428485bd0b6a1a3435884d10fe216048118ad0911b036c2de85b501aa280a442c30f22d9219e2948e4c833704b40cd476f86f6100a06dc0db0ede2302408c0fb120d1dbe46580db839a036a325c6a70609191628585031509096e353829504b5036e06a80da8b5f14a434686450c9617fa06dc88501b61dbc4088b7b11823f3c0fb800b13321a9c2d9832110ce16bc6738575095a27142d3481181b622043b78c410662142445a906d01f61ef4408849d08f6339a3b7c8810a12170c4468acd06621dbc69e8afe919f04a401848678a42149442290191a311fb629484a70205036e06d8885064243c416d86c70d4e15cc234868b088e1fb206dc8cf10ce221406d85c320da03ec5558af5159a0cbc307881081b7339c2568ab120da1fc407d87a901b6386c6b18d1890cf233c44286c700160b6c7e7899920da22040fb86a70ae6219c0e787ec919f2304465c5c3118f2b74462c33b1599230662088b58676321a3f6c8b50b862b3457f87ed160d22d66208d050fda3462451d1d70a162a32449c2db120e0c441aa82ea911b170c3038b10910b) (ReplayFast.packedGroup 6 0x3a1442cc0e310b2047c34b883b0d5a1fc43468c5f18d631f421e85671bf62fe242cc11f0d2e038c41d8859169231846368a5d087a18148248bb1813e2cd25a4c11f0d5a1fc482c8609176a29745a3827f12e1216608f883b0d5a1fbc3f8868d0d9e21643c48acf10e62fd41978b4890b31b3435687f120b22ec404f862518c231b421e8b3481c7038c8828fa481c7038c08f86c50d2e2162071c39301c521667e588591b85331e2268490997b29e42828cf09947175c6c942098d9214341044ca19622183458b427f8c1609fa64fc9650dda2fea64bcc95146121b655b886d13e5300655e8c0113e532561558e30992712241754c59a3da282a628c9c90fea21224b8cadb15ae2a94562832f14b9122e632848b12e100d63b4803504151f3e35687f10f9a242c1b784f103de159c30490590f9e2d4a5dfc2791e8609ea52fca5f177d30460a6849b10b9301e50581f313ed30062848ea697f73a0c43d4bf18c16181c5a94beb8de63a0a4b8c11f16a625c43058a5c84632fcc1188b46977f047c3c48750976b18245d8cfcb0ace41945c4c1ef06de1f3a529ca53071d2da619a832d143d2d6e19a8333140d2d665a48a4d18d6182c8e547d59a7e0f7c3ea8e788ecf234c31589190d0e21fa149c6890ecd096e149825a82eb1aac0ba4833857e20ca1b5c68506d52cce2868b32887324f421c40e39da2038a4a8c5cd12a104061a581008e9b1b1c3a64b518a223a2249ec56f1279068e03d81a282971a340a54b45889239f259ac5071ded29762838a5c8bef146c8e9436b86d617da599c6d923a12cc625491e495df144412f4ad58c12327a1c2cead070918ae756862a94732fac306860717c91f3e10591370f9d23f647e84ad094e29a250cca1906623d4a50cca39065e283a246c48d066e0cbc521448d967e0cc450c4129891a04a44ed4acf959e2d1c1978bf2959f0ccc1968b349547288419b8b1c94a3361c5284a5396920cdc52648738ace21ca524cb8706622882520ca5106622fe24edc48d17e921ce21e887307a127165a383371495264e400878d1f450d861b084108a9311146fc8e75021a16aa22dc68d0ace370c22d854892bf2f842838bc4925b337c2848a708b1707bc17490670b15249e5348505198d236e2828750910314042848a8490f721ec2858503145121ee5df8505144920b6529850918f9202e516850517a91fa6529850518e91f8e5e1850717b91e2e5038509164d1d9e16e810713b612223aac6290fc50e3e62d919f14990df6590919f140d04e609c8c5a86c30e3c1be810705f20d822ddc82d0a12236a19ec95f13ea0cdc551411f938a264c08f8ab3067a047e00f85bb0eaa1d9c3c585bb0eaa16f408f89930d563d7c1968ad08ecf16f408f899315aa0cc456847558b76264c08f801f18820cb41988c870f162a5a2ddc5c30b6a047c4c9801f0b761e2c49345bb8b8616d444083311599149e546833716e90f161e28a41066e2cf21e2c32f0662285a165cb61066e29ba097c12f14820cd45fd412f865a0cc4529411f825e3a14165811f067b170c2da801f157d0bf63148e9085970b2c465812e8597271408f899305fa0f1417e89c5023e16d44c982cb10f6170c2da850716150bf64e2811f0b8616d40e689268597271434b811f0b8616d48e68b10855325443aa90b8823f264c2dd89c505521a5c1658993025e16cc19e87e90c0a1b2c5bd8aef220a027c67385271f621fbc4058767087619cc21e8a490986350c248811f0a420bf4081820722311fa634b9105067a149c49687e88f1716cc0af90e685530b2c09789c511960aa2165c2cb132616ee4e28ab285971aac4e282cb13260cfc7af42cb825e134c23d81c70595038e08d80e30f16080c2dd4ab993c61ffc4ec4a49960216f4682452b888614c472042cb825e3a1400f82cb039a14ac2e185b513ab2afc493c33f15b914ae16581cd0a551fa667385bd15ed14ae4c986ab1ebe0cfc55942cb825e3a145678993003e0aa42e185b516162c4443d8abf095a2ae2154cacf13262acc34b85270fd20b2c4c982a91045149e19e8927095a16f4673433d94923492165c9931a5e16f458b42a993262acc097801f0b662dec577887b1a4a0aa42568fb109861fe416587110922148489e42a993262acc5778b131a4a21ec09783a5003e16cc7da8d051f621fc43fc87fb0f521c4438e872b01f60aa4752831b02be0bb2154c9d513b2349489e834d0a56149c19e82a920e92bbe4c985bd0c122c5a576c44d15592b568cd8a96959f264c0978a831d0a16d44514ac7944a128c5134ab98d2e473255acbdd0a1228b2559c01f17ce16f456043c58b8616d41e2887a955b130c2484a83950629cc2848ce09507141c2858a9094cf339c2518d04949316f458645a9803e2f142da8bc283cb1a2433e81e50b5115de76d857692af12b42538ccc8a1f0c6c4954201840207fc524810505e10b2e0af82cb03ee0bc428782ea8f13255c3c44a5f98fa141c6304301a00e0c02524c68705ba0b7c3c8c41f1aad0ce63c8833914a527c65ba860b1a45277e6c482ec938f0cbc5fc49c59d0a04ba08cc2eb05e6046424449bf80760bc24dcc03b09120bb24d9c9b306660cb458d49b3970e0cbc58e49a59442142c5ce496592ca2f042848a24932704bc742899293432684594860916552686305861117c9)) (q (ReplayFast.packedGroup 6 0x7bc1478697023e25c435787f10e4608c405c8a5d169a2fe41388c808173038c147812f0d5608ac12c8697044a3a1405c4231968e319456782311c6509667428096845704bc071828f045616944cb8697023e1abc3a887ef0caa453c285845b05a628d210fc517097e187410f422b838a04bc4cb80e3051e1a5c08f822b12e2448c2f0422b932e297a097c12f028b3ab40ff81cb022604143158383091205120e5c1ff0c4a0bc40e586871b55072e0ff8ead05e219443438da2837b142c23341b78f8e277a097c0e3025e047c0e586c50d2e1abc3fb818d0fe241643e6828f0c4a0e3c28b82490d1a159c2c091ad1b8613c40ba836f06ea0dc40f78403037a0f6c3f3822f036e0a7412c87eb1bf60b5411581d484b307bc04e80810c4a10fc22e88990f0e369c32841cb897e3c447308775037a072c29f83e9018a18dc85b412f823e038c312828f04b20f64160828f1d9612dc6438607025d12de34b86ab0d5e1fdc160828f1d9618943798e8308ba10fc1e884ad03ce320222ec1e718f10f6608f838f8d2e1abc1c787f684b3047c07182c104b10f4634686ad07a21fc212cc28f1d961a5c08f868d0d5e1fc422e82590ca904be34b86af0fe21a3409785fe84b31a5c35787f1051e3b2c34686091b8646b42ff836f04b212b45204259851e3b2c30485ff04b20f4421f83d887a3159c72283d087b3293c8118bf684b31f3427881ef20b218942888e831c022d4412c84c3081a100c04e83db0ca212243f382eb045e05240db865907b111761478c610c1213bc2ff42c18a3e043c3d282c103fe0a22160c1c52052043c16086970d56071481482490f361f0430384b717d6117225bc6af0fe241643e684b68f83320464384ad0f9d1e6e6308767915e370a160c697006e07fc0fb81fd013e0b040b88c108b03370c1b78fba871f0e3c63044b78ace370c5c484f088bb189463e845d18e9087e7588e610396087c3eb42c18c3a1abc3f882c118fa31d4630845d887e2ec2160c7cd05810aa62e682a8844b271c1968224864f182422e42898c4243dc34382df05ba165c1c18397006109ee3a8860b0bc107563ff91090fce0a240ea40e3867e038a0c1cd0f0a0a2a320a9ced1022e2d1414990bb02a6060a0becc030952304a09cc6ab14d212a43cd4129999e12a464d4047808e1f0413d412792b60c9a071c69701c6049c09c817d096e047c35787f102522fc42c087670b4a467a3b3cc65168e47b456b458194aa31644fb44678a06293a094ce85193a1a5c0ff862308ce15ac2cb836f22a2142c2688c7102524732233c62303fe3ab464e86970d5e1fc43d48a4d149610f42b585971b460e0c1b784670ca112de2658515022e35021f0c3df210216048dc417d8d2e12dc09381390402327408f86ad0fe2038c82f836f229e0f843d4817d0e8b0d0451a420184021d1225bc1390c36049c265811709061a0425b47458c361bb42eb87451bca405a245c5670f9a1fac27882d1197d04e609c86c488c3145c26984031cc20e5621280e08273159c304839501c61a5c08f86af1b863f343f881390916294c3b3846118951d9e3d484e50a16301a1c7c1e718c904e634b8567023e18247e681ef0d5e1fc41ca812701c61a343b382f105a21fac09c82090fd20e3a3b3c697023e182435787f1072a038c3b3838f93b60e3a3b3c697024e0e5408f86af0fe2159c3048fcd03de1f4434687670fd3047c35787f7087a2ed463247d18ace1a3410481390ecf1fac1688145828a0baa09cd12f02710e5609380e30996045c28a847908fe168434b836f0892045c08f8dc312921fa41ca85810732265c19c8750873307dc32843858ace32ca093c83b1f4a038c34b811f0d1a1ab43f887f9105a0e14765839916b2049c3a8860b17e2282c5a3842f89a20dbc82f4127938a294437f81268733038c34b883b1f4a20b41c28ecb073204a48c391cd18e10e6641681ff01c61a5c41d811f1f4a0e1476586ab073210bc8e68a5518ca13441b78470885f07fc7658fa50d5a1fc43d487671ab21a1c277842f12311d9e7658fa50d5a1fc43d480fb09ca13ba1ccd18710590e1608b8767070a047c1cc89928ecf41cc1d8c3930fa10e161c2860b112e074e1c987d5168a0ec40e943998b4a0e161c28ead03fe1d9c6ac8d5507321222416c11f0d2e20ec7d2882d0d5a1fc43e68873189a31b48098c5a90e7038c4168ecb023e1a5c41d8fa50d5a1fbc16187f10f5221cc4c986091c5e314c6c28c6090e71a5c7d28ecb166a3b2c439482d8d2e20ec0718123823e045c4168fa502463322416d0730fa20dbc6e1882c9993047c4c986090d89048e08b812f0d9a159c6e1900306de07bc28d812290773a1441d42019d5a0802625c5a50ea12ed631281e69077038c34b811f0d1a1abc3f888cb1d9620ec2ff86091c5e31b46308b498a52235a41dc12911963b2c41d8b358e6631f241dcecb10761a5c439c6af0fe21fbc346887309dd038e0e280e290b30e0c2444439927a0c3421c448b968e448c56b44718c4211c485943e186822fd2071c3e11692216408f869701c620ec355848b176a141c52e91cd166a025c6384b358c0a1aac21e8bb1012e2fc2245cb4910b2047c34b80e30d562ed431080970172027c59a843d189a10b463840b9891610b405c4bb58d56312c04b842d18c9271e4e38b4c9693) (ReplayFast.packedGroup 6 0x72414e81b70d121a1c0f790e91f2e189c14a8e670eda18f43bf83e3016e07f4669848906da0dbc1c783f917660d0460443f98c9e0fe43f08cdd1e8e33ea1c7ccb719c20e3c692442f99fe14c449b43758636206c2d985cb0dd606ec0a3835705da0bcc0e4829d036e1a2434381ef21d23e5c31382951cce1db431e877f07c602dc0fe848906da0dbc1ba8e2b085e181c32783f90fc2302c8208cac86eb10b41ba845d97ce0d04620445b91623ddc4f0442f97720d04607438f8eb216248b0437592161f2c3da837519ee2b521bacccf183a272c66c42c3952e29fc5398a8311bd09fe13f82c3085e0c841c7832d19da342c24f8374871f0e3c217c32d1a7a101a1c7c32d1a163a14196831b0f4210bc1c78a9c885f03ec81d8407988e0f661a08bec871f0c84676843d188e0df628583311c850cb618d8e36858709fc19082c3065a33b44bf8375839a34aa196c32120420734193c327194a326424f8cb4864f0c9c6ea84a119f90c9e4818cde85870a7c0e68cc3058634d2168c0f917050b0e2168d2a853f0a7c267847a853f0c6c40d8fe12042135413885cb053e32d46528c99198232ec30682c101f643546068341176d0b0621e8da51c850a7e2e584d504e216cc81086eb0636051c17981ef053e34a454d8d09162e34bc6758c4506e637d43d687a70dea1ed425e89cb17023a0c68e429f885a33f466f8d230c1a0dcc87e8df48523051c836428982c6032a0c5c6910bd21bd41b985830cde062a13fcc8d04fe0c7c71b427f84fe1ba418f84d51fa509fe62a8c8b085a31fa027ccd90a0a29ca009ce7907be0e4c28d86211aaa10340278013210202840588713202109f628b86ed1cc21e742f6908884f71bb4730861d0ba21c1a116c22d18c108c628a913908fd08b62518c6c8417292c2828c5c84031f3482c890b21ae44220d2c64519aa141453741859996142c53d4153952e058c68c414596a20b8a07ec76904160a4488640b98d2a129c400409783de161a049c093017245e45d340938172024c0a98097097e03f427f827b092a21ea07ec0b9030a03f408f827b028a0b0413e41858126025c0e2821f028a03f204bc27b01fa054c05c8185023e025c1008e85134a08b45e28b2104fe0692100c9a50d96072c08281130d2618ac35783890fe221d443682010a1612bc64b4201978a09fc64a4097830a054c07e809301721aac37682010512025c4d282310d9e2ef45908ab704fe1a5415187788513025c5fd427f977a12a45d6418584f603f405c811f028a0b040c2827da126351a0c2c11f0172024c07e815304f60514100827d030a182c503842f16450616160827f030a2eba13fc2c11c0509f65de8b21144a2e2c5d686950c1612a44f7427b838a024a116c50b158e325c4f941a5854e38c20c2c4af1d4d054e0e980fd8172024c07e8153030a06945e1850b1459069605c809301fa054c0c289a50d961b3c08f86930d5e1fc40d2837d209a21b20d2c6af0fee1b3c3128c9f034a142c19391db146106960f38bc4830b1b1407e80930172054c08f8567021e1b2c34986af1f9a1fbc0f782f105a2116c0accb9d06762e2a0a9c4ff0996168447d811708fe0dbc0e2880b1e6e1ecc5988bc90a0a289a07ec0b901fa0e3c08f8f0a81fb024c05c81c505a9024e07e809309fe02e408f86ab03a6259408781cb0f4a0a2412c81ef12be054c3ad87f306ea1aca0a9c1530a0e2e8c59381a51721054e5908b9d034a2e2a091ca2b0a0a2f4a07ec0930d9e02e408f80fd02a6048c3f18e730172048c1ec811f0d562c845c58f4503e60a8c0674153823e02e404980fd02a61f8c0ac8507164e09fc55e4159964209fc55b4153823e02e435987f1012603f436586cf02a62ad43c5827f1801054e08b8b450e461f347688293100a07bc2788ba5157e2ca41168b9281fb03f409189650fc61a4c3b34123851e045c79b8fa281fb13fc35980fd0fe2045c0a987cd156a16ec485836f04f903f635987f120b21f3436589650fc6159c8018b89121503e60e58ead03fe3a64175811310b1024e05c86ab0246074c1ba80b9023e048c07c89b303a61aac3598ea70fe21fbc3fc87fb0c16181c84987210f520b0c388871d16422c74444888b164e09645038aa1227a0d342908415034e034c14f870d20ea1c3c07e8093164605646e98b1b02c62c9207cc1d30d56072c0ff80fb021e0414089862b05aa0dbc1c480f90d663a9c3f886070f5211ac8588bc482470cb409180b9023e0614785827a87b32e8c2568b9c830b048c05c811f1d4e18241c74093830a024c0c340fd89ca3f8c07e83a7080e12121c7c64717490cb609180b9023e0a3c08b8f371f461acc75387f90c1226843888bdd179a054c47a8a2c824702e408f89b302460e3c5d1832d17210e3e1c782d50c4a2ec43368767174a0cb45c9438f973a0cb45c54123851e054c09143759d0a03e216acb6914910b065ad8aa2824702e45b490a11196048a13dd04b178509c649685070a162a3a0e9c3df022e074a118c50b014508ae04280811da504be08f8d4681730cfc05c834117f903fe08781ca812703fc04940e3810a020413c40b9867e038c147812f017208ac5f885a50d2e047c3a8914f0a161d12115c11f0d2e038c147812f0172087c76585a504f502e60e2812f0d5608ac28f810f0f4a0a2412c8bf101c6))) (q (q (ReplayFast.packedGroup 6 0x18742fb437d86de028c181832709a2217a1b4c0a30a0a003419f83411e0d00860108b850c1a2dfa1b3c6110c1a2dda1b1c11d08ed0d86281850b14ed0d5e2b985991b8e13721a8c45509bd0b4634482d0869f2b9c08c4327973e0d048518bf48523028c285830284170a4466d850514e906f60de820a8607454419d833f17150ade30b8783056e0fda17fc4cf08f21b6c36042e785f20d82161c5c11d4d0a6e2448ae705350aee3478ec8853f167c27b429b8d0e046424441e196a214446cb80308377179c4c889cf093e26a208cc3ef0f05008630786111a650076010801c806704640fb81fd137100760e181cd0636001400e9021006505e63b28276806700cc69e801c828f10d46be8a4680670c840a38015005202348e18ead0bba0e6c0194147803a1a9418d829b0dde187445d8fbd028e0bb41758053042a0aec01581e1053e16b4329800e828f1bbc00e86a50d121a1c0a381bb02f20bcc10a90af0b610a6e00e86a506360a6c16182ed00a60aec0fd81e103b6121a161c31b0536007434382df02be17742c7830d21de2d441f3801d0376152c0bc429b85360baa15dc2e701de04142d54147828e04cc24b417985760bb4344867d02f10aee099814709250a7e35283670b6109de363857308a2207c0184275877a0ecc7b742698c12181c5894255805a0e6a00ec1c306420072107c62f041e116211bca030d1a2c248208ad08393078c2cf8ef2818312241614021863609d200ec01d0042050c6a94021814e0076010829f003a008415d810502260c6c0608613039206ec49582370a8e009c8e78204846f095404284390759008618d80c1003a00847e790c71aa60b7408991c3098207240dd854704190086010831b0dde07240dd905b06fa014c08283570636184c15f865304aa02140ee83ad07ca13041f987268043008418d86ef039206ec11b81471fa508de309906d2056470c343854709ee37241a84223875a095200ec01d01820c6c11182370aba01d43a68276846f007411b8223803a00866a981471c25007618d8223003a416c06081bb06fa014c0828269004207ec3c083cd0ec21c9c15bc299048109a6111801d00ea11aa12ac4f7081e021c036403380660952111c31b0446416c2ee820303fe07ec06091cf037613041be82e715ce1b1c3b08ef306d2166a111c223063a1bac1ab42238182037c6e4826904461772134c1ff04d1088e06f834f0376088c0a38fe084d31dfc7794223a0da40ac874868704461dfc7cb42238c3209a427b80870c720ada10ec31d23d61d2a068c0d11ee2391c10e8f3a81a33d241118f3281830c6c13a80d101820a7e18d82eb1f9e057a060c0c101a20a7c15dc31b05da19f41408326853f034418d80c10dde06ec09983571bbe1bbc18d83570606470c15d863511c1034618d80d104eb029c21440d186360304377835706360bfc0608fcf23860bcc08982eb05ba130416f829f0b660afc32984fb078207347a8827510720ebc1b180d087830c6c17f82eb0d06030414f877509b10df681d847a85ff0c6c17f898901810bfe14f831b05fe0c9e81d81cd09b206ec23d4275826609d217fc13301820afc17f8833053e16cc18d8275839a051c41c8275060613e45dd8b1f14462ecc5d78945066e02e217fc0c1057e014c17f831b08b50bfe2c783f8853f173c060c31b018210a405380c084ff44fc6858ced0942330a060c27f039a03047e790c70537057c11bc2370bb9030613f843d053e0304138846705360f045318cc1194a2bac5ab896f176e330c19b869d06890a6e83680fb018209fc16d8467053e0c9c17f843d06360a6c6d6843b0782298c64c896f06fa303214dc29b1f19119e14f831b085e06ec233847ba28e055a233c29f04fe17742c785b3018209c407d83af194a32641288cc284ff03041a586ab04fd10f618d829f01823f840e681b70bba0a6c13b429f853e416a1fcd11f07350a7e24e80c1053d0af6198852a842b43a41ab40c181820c6c21480a70183030410a831b023e1aac0e68276842b085406086ab232e08de18d83f8842b0304233843d057a047c11b821b0636085215ec467040607fc18d858f0b1a072405082bd001e103215ec43d01821aac0e6883905fe119c2c6858f03fe047c14e879509fe1a4c1d7896f100238c415e446b839a136441c831b1f19119e0e6831b087a03048cb8215823e1aac10a443d81821aac82d442fa0da04cc1cf442982860bca1fcc2eb05ba0bcc3c7811308e203e41c1808d09810f36291836303f60e6a1d3c3cd09e102a672e83a71cbd00ce01980a887c71a1433d898c871f341c2988d1a86eb444421742d18d0e0db2161c10705d903060e680c08523142c2818a8a836f0c6c07c40c1863606dc41c84d905220b0c6548cb90c5214a47c78f8b018210a42a642c38522181c438883905862a4c6718d01087a18a43e98d2701f22de458783370b8a0a948cf8674858710b4148c4d9107237bc4388cc51a5a2a7c6868cef0a521a6437f82911a660b4407c8601066e2e12148c43d15aa0dcc3d841b79fc20a4424e86eb063606dc40d85cb0b66208c1618375145629b453c8a8d0d361a4421e848b0ea90dd6375831b085a288c52d8a59146e38ac530869b087a159c6fd875485870b0c53241b7893a1bac18d881b0b9616cc1ba88210376051c1ab82ed05e6) (ReplayFast.packedGroup 6 0x30c48268290807f43243f887cd012e1b3431a8477012e10c419886cd0e9a007401f82290c2e43243f7880f0fe21edc27c91b30392189c221843f2382078c7c98321182513e619886cf0d8e13e431391c103c63e4c3998c2089f3007434980430fda14846108557096a1a9460a84f90d122ab227cc68b0876433c41244778ae6025c21883310d9a1d3400e803f0452161c1d286cf0c2e43243f887b7185a30ec27c8911121a0d1c31383b523820f6c0f18f931f2211da1a3c04321160d1c0d385330ad3034c7ef4431812e1b3486487f10f9a18d421880970d9a1d3400e803f0452185c86487ef101e1fc43db8569236607243138443076a47041ed81e30e8e3e4c1928a3a8ad328a41a08a3c88631d345158341147d08a686487f10f9a0fc42888d9716a2081c24482290d0a159412f90bd0b0908a644381b3047e1152103c09d07161d4a01fc587003a1d3404b861721921fbc40787f10f6e18dc01f83370662081c2b98b39064218aa103c74d167500fe1d286cd0c2e43243f7880f0fe21edc3e686450ae600fc0e4862b0cde110c25a858513f607cc508403f8ae643243fb818d0fe21c8c3e686931512284c4fe9165097a0a940f986271f9a08a46db84310ad2081c1178f9304c229dc433803e8c8b28541978a3e8c6f161c3a680970d9a43243f887cd0c6e0cdc1988b3b0c6a06cc3a1844d0c4e1fb459b46378e9a0fc486487f10f9a18dc31a81b30e86113431387ed14fe28448b289fa8c6f28544ff8a9122ca189c42846358aca1a1c6f885848c57072421f8a188b1b0cc459c41c9a366072446640978e9a007404b862b02460d048ea4123824614242c6462b8b7617a64b2834123c516ee1f88617088e12d41c38809231606c446040978b0e1d346a3860d012e11d42d783410b630c842d5c693186630742c4c52511ad11d66a3860d0d2616245ec8be108ea149446b8bc4812f351c30685ab0b5e351c306834121921fc43e6809703661d0c22686270fda30a22d7c341187516ae86487f10f9a2f8404b81b30e86113431387ed179d025e1f886850aca1a1c577900f05e20dbc04b459d8b3a14042828a908b3b344c2848a888b372ddc2848a1a8b330d04568458d8a0228a223ac51b21921fbc40787f10f6e2f644758a3117c246cc313820d0af611d45e789cb172d162686487f120a6351c3068b2c8b0f1bbc797801c83671d0c5c686270365160631787c88a7f18d47ff452386e6148a118c4c7046114b600f8d468a5715cc266450d83c6470227cca2b06622e421ccc32115ed09ee788827a803300641cc40b3802e02ca228c6150b3107b637681ec88931b2422843bd8ba20ef21b5c42706d504662bc811880b3112402c41778d1205da26cc6990b5d092e305824a89731e9425c43cb879623fa059c0b30fb911c608b87ae8873020c7a643c788721d421b1c3630b6a45021b1caab0b862df2146c083010e10da0f6c50d238d05f60be84a3201504b609683068393189c6ce40db9eaa036a0d5cc2d03a2305a0abcae309522bc2063c28d018d04c60ab81ab026105661e384d880ab056475680550d0e24641c1836280ab015423882eb03da056417581c9105111c6651801c83db0c4404941c987060c442ae856d05e23ab40e481ed096d01560ac8ead00aa2464343856f0ae20c2e25b82f080ab05640db815912ea024c2ae856d03923ab435584f908e21b1c082805523763ab40f684b709360c2c2ce872689f3072c0acc15901aa043c8ab831b09f60bc404986830535118e343856f0ae226fa148cabb06822b220acc97502b10846376821082b318840ac801d07120c6c7074159812620a41c4836f0faa13e42958159052212bc8be8b9a852343240ac87ef101e1fc43d481d101260a44231843b02c20032295c7d5012620a41b7838909f20c0c29584af106914ae18190c90fde203c3f887a903a2024c1488341067e118c5fb843b02c1148e25781d089f7473c046809289f316cc2ae811e8047184c31785d1004513de2eb90aa885308fc641415582aa2aba134c2691941105e0108275082e13dc256842889ef008413a8417095a2d8226ec5b9153d12162b985b082ab05546478155090913561f580c4897f07cc64444b7820a044c01844978c1e1256152826089271b8427844719d0a0d8c1c18470891730f460f849f1855121e57c8ce90b7233ba242c2a516a911ee5698c490b72310a23ccc3b06622a4223bcc23066229e2236c60f0c1a2aaa1d8cfe919d1030643f82eb03ee0302009c3b1002511ae7e18cde88cf07ec22d4227844e2c3c581849f15f1116e2648790844727e411144518a2222ea1f9c5b30f02047a0c1c8810305062e2db818a86cf2a742848d2a84eb0d9c1f940a984ea02a216fc7a10c12275a14dc2f10c2e147c344867d0d0e0b7c14d846d01360fc48ae443d99a2336c4e58ce286c718843438489072e165a1a7c0ed00610476036834f00610436086811d00620c2c1b141298252128c2578ca6887319ac15d404f809e142c2818a8887cf0f9c285850516b910d62718fa7087e332a214c60f19cd105e30683670c2212b45b243f987f218343088b4087f32cf43078c4087e734943078b7487cf283c2818a1287cb2fe42838bf2879b0f343078611190d0f365a9860d169d0f0620b852d02050e8e1d1846e877b18bc2b98fe6875f)) (q (ReplayFast.packedGroup 6 0xee6495919285cb28141988ad280eb01d42ee8f3c82df1374502414d829a21741b783db02dd04de35186e70d8204dc17243afa06e0e7626b801c85ab0b545af850b14290e06048896284bf133c21586db0da6111c3b88d6b204e0b8435d825e86fb1b9c2ed86be86e315946db40b18c2e02c41f581f486d30fbc1b6435f8c52357a0c5c60d03150d1e1af8e908617146c20142e7971a1d0c443918b026a06c439242d58a0e3812158c5090a02129c53b412b8256350c3ae82130771055e0ab84a3095e2b9214dc7531cfe221a149c63b1b6d0a26312811907de09b47fa42578d8e14aa0a0c6a705c605041838213119d092e363853684431b1c30c810b076906be0848c10805318a41004015802a00a41cd8f9e820f1b242238b5105c2041c3e240c58a3604641c083ef04da102a04dc5171f3214ec0624037800e026c0d7851f0202024c363885d010e0fac1f7824b05721e142bd8221007600da125c85d07de0fac043851f0ed222fc11e822183ee00ec25c409b8202024c0d78617000e147c363857d0652043c14d809b075a116204dc51f0136375a0f8c51f013636a20d7c1af038a001a0f2c23d117d06be08080930c2e1b1c00386ab0a39056e1f7803082773afc0ad8e688247255c23541018386001a069c3ef06f615e487740bd9ee6410a051ce6710b9025e0b1873880931bbc03240078d5615f40038049111a001c049857300921aac30b86c721921fc43f787b7101e02f404b86f3035e1b7c1dd84ff0202048c09d84ef1482028c1988bf7087e072204bc00701a60b5419f809682eb14347c94097800e034c16a80491f5e1b3c36681af017a154486487ef101e024c30b87650d8e1aac2be834117ee23cc47b81750606079431380970a9208841c0829283cb185c3b2820d238215ec14981e310fe0b9c47c4175a1921fc43db87a90a4610fc1a386270dc6446c42840d3817a1a4c003804901a60d0419f8bff17ee2b140ba8a34835f02f400380490afa1694069834107f20da46a340d3800e02f486487f10092034a05ec007012615cc35581b3088e113405e41758c1a14141a241238f1a18342d783410b550406024800701260b5423a40d38202001c16a804901460cec06941018d1e2e845d48b871442183482040bd86fa403a024c049000e16f40924049800e024c30b86c70afa06bc02487750eca18bc73b8459041a15ec1ed823d020202f40ba41018ba2197c0f28dc9061502f60038101067e1a4c86487ef101e456c3fc8711074612c405e833b143d040686487f10f6e1ea4003812306822fe45fb85231f520402091cba114422e8c5c381630e8d0406193828f0605012635580070126185c024862f0ae60ef42e8865f230a43d44db83af06f901260d78007012607c4125810121921fc43fc8711067e048c82980488497001c2d2800720e643246a387f90c221c44270804883e315cc31786170dda075664890170cc106be003809307e239da090cd83098e16ea069cb97171e183434988da817b1b8c89e40b387e214446cb8617089a06bc6ff8b8d0362102404c82af0a8e3cb204bd08d064d01265938a07163e2c9425885252279001e2be80070b6a16f40248599156501260038587023d01162b986170a22081c1f88b5110a2221c11f8031016624e431d403fa18e25b46a94011870e0f542088121073a065420240078642001c01f850f21921fdc31281e70492012486487f10f9a13c43498dc3008a41643ff86090d1e073454185ff204611e448f8ad1183a16c425681f106e2136c1e0801107a10126003803f0a1e43243fb862503ce28c41a08a4480231104008879703a900fe01f800701a60734287804921921fc405e83211a22095c349824b0b12025a05ec321003a43243f8827104ae025c1a08693017a2d2461340bd889a130c05e8490812f025c1988c1a84af30e47988d288093073486487ef101e15f45ef825700920cc45ca4257889235cc4878bd6849734746188cd70a163cc2069c03f145e0d0452140978d1e09c43a78cea80932f7c51c85091a8d001e01f90c90fde203c3f8868f0afa025c5bd8049003a0e9412b824b039a10c43148007208246cc59d4007a23a432431484150d26069c86c828301a61fc482c87ff1b861a3c14482b10a12001c811888f037110c686487f10b36408c5a042898d26370c86487f120b218a488e90d90562034c20a871f1ab9092e12b803f0495095e00e80490afa00fc04b8b7b21921fc43e686930d1e0cdc42991cb233e141412b856709e241341148af71612253c5864257a1921fc42be803f012e2dec0248337233e1a3c8e58853003a07346888f3519bd092e59f8341165508a63498228809300fc02442298c52092a024c693086201241148341145d08a63498341209a27ca04bc03f21921fc4347857d0dde007422484f90452025c23b90230682268204bd0c90fde203c3f8869323aa025c4298b3b04ae46ca114c03f09f2112400e86ef0c3a43243f887cd0d261a3c0df822906620a248209023233e0a4424683e704630e1c118448da09a12f466b836f04610a26304861105122dc2114c5170c3a43243f88229091a095c10044f9889200fc86487f10d2610c40e68477108e012223bc341024510c65218a09209a27d212bc62704ad08a686487f10d26025c28290531a8e182459f40979672) (q (ReplayFast.packedGroup 6 0x5409f8ce10c1e03a460b832f00ba03a402583af18bd03a6074813f19c2183c00a81dd0bca012c62f868d03410776579804b18be2f0409f8ce10fe6469c0d0c0d119c5067e02580d118bd04fe0258c5f002a2bcc09f8cdd0c2207cc0cf8ce3020203a41a3419f8096317c18e801d0d3e0df20a4c01d1f9e0c3c4cc802508cd04fe025846518bd03a61978c16819315b47134083802a351a02ec52d19c5016e08f805c80970cec60b400b8ff61c74870400992a200241d2805b0096020c0428081010e002c7608e6d1ec63e247c08f2701923a4c20c908f033e0a1a025c56b1b26076c1548009000a1262004c23300120154074804b010a020409f862304f104fe0058081010a37ac12788b880970024025813f07220dfc0a48650827f002402581490b29012e00484c3009625ca074c00909ee35ec1c883c90d0e11cc09f80e9099104fe00484f7079235ec239861b00aa08cc0428081001609e445c813f0e910026004895082b30c6c012c02d004a00ac26040cd8b9e0332072c5f901c90516373845881471a3c30685fc80cb1b1c6bf8e28802b028c1a080a3002a0192066c6e705b1028e06681450676033400a80a280bf172c02f414f87e2114200ac1c3002905165c585071721033e15281f30b72033a08ec11d03ba283207fc5552139034618e8e4b0039033606a801481472e742838ba2812322bc2c14065867e0f92023c047052a028a023c7691ca222fa00ac0150bd100f61868054802b334c36484ff002a18744718ece802b00f400a8871003e2a0c66986cb008e228c7e781ef0d2637147e6836f0aca159c14d8270808f0b14353801510e2007c5418cd309fe18840668e850ad6019414e82a505aa368c0a281cf132a0f540fc82131b02056441c804701a100f601e82c480cb334c36590d9211609c431383f1076900f6765801510e2007c5418cd30d960aac37990d900ca09c200aca83058a005418b8ecb055600f445185b90d46334c27f83130d7e3dac36c825b0f46102446a83f104e1005618985d3002a334c27f8d97003a2a0c16282d5054a00f445181f30d46334c36482c71e72006c4fc90d507860244856401589fe334c312803d0ba60054063cb511125017e31086a30d920de42b5839707761a2c0e784131d0d00f627f8cd30d9218846ca8ece800319fc00081ff2375000636b86230a4600042c7826d081900063638523108203fc36486830cfe19dc34086230492053c1c48383008e08e4121826b00be0fec11d82fb007a3b5400083430342031a291c67f0c4607fc13c87bb07f70fec001450d9d1e4112280c5d9003913e628a91b084e7111c201414d908241b4187856281132c2c5898aff029a022456e814d085a2ba440a87f3065a13e20a6c2fd1d222c4431386c70c3215ec1da8acd068209cc55f4089902a1fcc57f8b0b011228040a684f99b9e2c52044c8190e22204c3908529066a142489e849f094a2bd457486251e6e0e1c28d80fb011105365858aff029a2bd427c86eb118d13e67ec90d0829b053457485010dfe2c4440c82fd1d222c4c3138d7f0cfe3fb20a6c625220a2bd424f850109f22c4c8b3814d160d140628f914b118d13e6294809f0c4a2c442fb82fd15ea206424f85070e221562179c6990c52421a0a7c5970daa1a2a053c0a70286053c17944db8d961b3426cc4d9017111e626d8544804300846af42ff822e11e417f44ef8dd23ee20bcc60f21c5015e2ae878100ae18540fd815f02f10e0618f84c51be61b4c86a8e1905b60e0476c835489c30c7c40344598d3e116226ec1ff00a9135e00e8c570676303a246c01d0f310886110848c890b18442dc90e285031a7c2e7828083c747040f18484899f047c4bc434f8c0e047c86c422186763012029c3130ae61b1c353903b0af6088470c8053069d12e6278849183de25d2246c01d189911e6344902a888311046438add054a2d3a208c6d913610f2e1e5870a878f04040494347803e0f1a120c1dd048237248b886330c261972024c34717de012442f43478c7e0d1c5198b9908f2104459744798c7e0d1c519847587e22172232ce8500390d1e5f7847517c611e430b817f08ca0d1c5c68573236e0b9c35288f116a2100c00b857e868f111c2268bc717a2127c6b1834688f3142423a8be288c7183c19b846308ef21a47e444758e9a217a228c76108a2371a231c3370781104619d8bab003a2b0c19786c908222fbc30782a508ca118c7428be90b72438c06787e117da15cc3918887045e38ca231c8f103de11ac5f484630c4237a2235c1f31585119631386291e822fb2166c4c7124507263f887ef0f6e203c0e440518d12111c02840ad817e02b416642558dd23f1206fc01704a9018606f82cc80b7016c0308e6485c740ec02981fb05c6126222cc5cb0d7d110622082a3205d110655582a7162510c621887051fca1192218c8a3199629bc6738c1919ba0cc405c44118a3e22ea09bc13720750d761ea835d08211096212854a885702745df42e38ade04b635482e3025a00c21eac6230ae207e42cb435d8d0a368417c415382a6310205cc0b90c820d721e7c9330d15004628b84c707aa00442f680b10a9d066e28c8111072646c2025c951042617341e7804b0336107a201c51107e2477a1e8c56d0e850f063078de721c50a7e2b984f5053d0eee1c1839705c5) (ReplayFast.packedGroup 6 0x1d9434f80510d1e18346af86271b6e0fdc7cb8db9053e014c0f1405185aa10b424640218c2e1b1c16a84810aa215cc010817b0a220fc4173867b00a105ee19882c90a5212042a88545068205ec347860d057a10b4658402186620b242b986c705aa18fc284817f0a521a642408551004215141a0833b02f61a3c30680a3057a1ed463d80e9064210f20bdc17f1a361cdc5f481630d4e0c54792817b1d420f3a090c331059214243db82c31396346a010c6170eca3d0409080450c4e052c01042d59d0a10b419882c90a521a6416a88130dca189c00e8e6322e90b563db89cb06620b2419d801d22ea313c498805f10690b2628484d8858b1a7c27742c38d1e1d3a155c45100a908e600f86ae846f07fc70c41ab8c0e177c08f86930c520a1c41581ab008508ce155828681f303e42cc8ac081f303e458c83af046d043622281df021903e611b80f903ba1fc43d482c3160208e4586906d01f61cac1cc40f985862c045608233058a00740808b130342241411c8b0d094e1a4c07c86ac858b2bdc11c8b0d0586219c58042c384722c3444182c315be007418d83211a7a2bdc0808b1300aa07ec1848203098215bc1bf836d07e60f6c71183ed16110b0e19f8d3d1581093e347824e85371b2428642898b3e1c02143c5df069d09e61e5859084e30e341ae425f8bc6097a058c5170161031631280c484870ccc121426f8a061e4a013cead09f50066013801884d718e442b42178a06085a12dc61d08c1093e30483848487183c401423b8406119a10fc1c5043d08e60e68237916a2b7a119c33f15bd03e602a81fb0406220c3f88621072603e418583ef07da3eac11b422b8c1e0b0a112c6e71d050876253822083bb007c86441b38d3e08aa0d5c1a7082a0a0c2b441958b92083a095c4e500b9039e37385cf01cd019e35787f10fee1c8c381872f00ce3a7a07cc3930a360be423e40258c1e1802008c387096a00440ca8410801703e44898acb00162fe40d58c3d004a30dc08085bd20da0c3c4cc80fb0642017400a82510256308a09bd06d061e0ee42b14025835630f402a81fb040604dc59d800b17f22b2c07c89130b9a0c6c012841f08ce1e0461d91ed187106ae00580d117f104de07c84dd03fe30f42ec8d9280170d6c5658137187a007c86487fb0e3a002c61b84dd21c22cea005cacb026e30f400f90c90fe21f344ba81ef09e230e4363831105b6244c0058b3b20760d5407d81170af2396c02e801504a2308a09bc0f9062638da07cc0f9187a30240d58c3b0b82077400a8137003a01540ff8b3b044a38f20d5c1dd01f230f4879801500ba04dc489905f06de2ac41ff87f118461ea40d5801d0d92195c1d140f9826e051461d8acb01f22cec1528233026e1a7c2e5821d03660b1c18c8f6a81f304dc18f80f8846730242e28aca83bb074c09bc1dd186e04dc61e86a701aa28fc1888acb003a2fe460485bf21921fc44898233101a11c459d875723aa226a119c01d17f20cd45658c090b7e43243f887a90d26017400a90f306e646b4268889b031606ac61c8233184504de00e8137074508ce59d80b3187504de351822b181230dc02e8015062600745fc891301aa28fc19a83811846128409b818b187508ae18f82fe83671a7c0d9821d873a407a0eec01d03670d6c5fc410382062cba0d0c38d07e5067e8bd859282fb327419d817c828b0c7c0a2413f8b9204fa0a4c60b1a8d04fe376861b033e196c6f286650ac204fc0d09017038e1e5486181491f3906860008ffc833f186c3768e610ab61c1c332865b010e000c3c241498006109c8d7413f827e38742ea86ed0cf209ba09fc055039a25d442f413b8ade165a081c46b17d101260248bda81d3127c348841a81bb1a3c8008601091e07bc37d8de08023131c6c1801081b310fc0e440b988aa06ca050c11f1b85022620680a11f2a0c2a007c60d011203a40078bcd0c0e18345f281c30e9a28b426d8bdc801f003c30686070d96007c05c8d031022094205cc60501b203a436381bf0c1a037405c8103133a04ea081c641020504ee2908577171a114c44940b981d2007c30680dd001e1b2c4088db0801f03a404486ab0c0e183431f86cb0c0a1b346728ccb0b521b1c0df80b9001d03a606c86070c1a18fc365860504561b1400f890712ea035444980fb020a044c0fb80e919ca094468140e981f6007c06c860d0c7e1b2c144830103c210c2044c60d05ea022436240dd839a0c02044c1c301b2181c306863f0d96073404485c3234e03743f887a901d2136c1a08c2481d30734180831b0d56003c69189c319f63f8c128836f01f6354c17681f703fa1a2434383690981037630686cb0d9a29ec05c8a8c81b3183430786ab0d2618fc1b1846d16f6229c45588a90c0a43243f7880f01d2285c09f801d06361d341d28b75082e18b426d8b6b098615cc7be83a1211e03647b3864305420ab4081852f212903668c2909f123a0b2406e80d9027504fe307863f0c1a2d3c19d83f881d303540e18b29067e2d3a041c5d107ad01760cf800e8097140410e400f80963374671800f006d012e671805d09ba2d7a007c00f0096317a007c00f182e0cc453682db21cd003e671801f002a351c0418ce11302003c0a48eb8801f01745af82bf0dde1b1c4f5830f001d020e02e8b5f19c6020c30684dd19b9020e00f808280bb))))) (q (q (q (ReplayFast.packedGroup 6 0x11e35e82b307fa065a01dc85d008e00ec21380f702720fac088403b808e027c01d80f70d7a01ac03c807d1ac201dc45f80611afe02b2030c3e900c101ae05f829500d602f207bc09f01ee03f201dc69f008e3b5401d81391b6a0a2c08886c71b1504e607b809f00f601e474d86e31d3900ee0238ed5013e01dc747857b0a3e08340d4803b033103de0d68047013e10947fc807f00f235a40d18db501ee1a2c2a580c380f201fc03e8eab0186091a094c07900fa0c6475440fd80f201f475986e31d5d011e364851323ce027c07e80470c4a0fc446440fd8a2601dc0cc81a3006a0fb4094404780ee1b2428991e7008e05c40b3813909e60fb401986b701fa077c259413980fe01e476181390c52048a09cc91b06762532094c2e90065049e4a1833b0015048e4a9833b1241045608a893f02430cec48441158f6a01ec03f874682233a3c79f9042816b01fc03c807d0d920acc04f8d61016a35a2083c8f701b70cfc45e40b784861ddc17b4089839a022205acf3f0535028639482b281130344494807f00f6022405080d113760c844c787df0f721eac1a088ef20da34f407d872b134d028606889cc8113034404481c3109502264e6807702fe142400e8089116e028402289e6814306dc4ee807f00fa2074198892881130224307844913d9022619b850900f601e403e8321131e1a4430187150e3206244308264810f3f3c4cc906d03ee06ba031c83f00c5021616d80739f9e0c3c8c9903c80c7021404380b5016e389202dc08702b5013e1bd836880270f840cd8012807b18243038d04805300f402781cd00e6128c031804f093a00a4093822d19ca2bd411981e28053024c18880a100e6128c34a811f0d561abc3f8809301aa013c014827f130e318c538889b066a2d8c02d82c3112618146758211020d01ce02780290d5601cc04980d50112036c13f899f18de29f40ee83350fe2414c1618b6d1a12224c104810786f6096a06dc08900e6048404940a18ace182414b84ce811301cc04980d500c6013c014811f024e08b4681899d15fe29ec119833514ce351c376860b16d63a0c12d837b112501ce0e6804e80c7022425184a900c63a1464c406381123a1403986070d2a128c03180db027102260398089199a028402740db803a00a408f8c9d066a1d42050c1cd18b608cc5784089895e3a141104073809e04fc742812880c7071402740138a36016400983930c4204543b88088809f00f402786ab023e048c2f38839044e018c04983c70602137402a8203080205648f6823b1eb9018e06a897503ba23f40f787f1066e1f3420084f109ba0c02027c029023e013c26e803d02463c2c180404f807a00a408f81230292100201ec1170642241c049402981b600a40e380d5012500a606d849d023e018c01e80730282128c34a810701420dbc0a086950d5e1fc43e684f10ace13fc13e804f045200a431283e6820f335c2828a7080e700f403180db093a041c34a84a90222055c050836f022e01ca0abc23114c504462548505022208c46574111800e047c34a86af0fe21f3417784f0820f018c083803d0ace001c365880d03de133a01ec063093a04440a08157007a29ea0abc1410a0a00f4679414186c2249a088c06301b612742548111007a08c4246411184323a140d2403d80b20f7c8dc844b0079041e53e850519e9018e24e86ab020e0444031827e8223041c06d849d02221a4c050836f0ee207340be4111820e036c00e811102ae32740938233027e04a2083c0db0b42041c0a084a302f60e9406d86cf093a3a144c28a6f130606ac0f1c27b14cd06160e6809282f73a146724141820e128c06d800702420734631833b183504860ee87f10f9a047c25c4107874a036c367849d023e360c7428185024239cc083827b199d048653e850b1999041e3678e7314d225ec4bb81aa81b7036c08380150223127403140db802a12748a980db220a005206dc107002a13fc24e80db022211fc09084b104390486349836f014200541c9912c820f048424e82b1197a12a4655811f0086344400a8629020e1672090c5530242002c00a8141002a0d0419d8bcb110a31aa0a0c4a9220a13f2090c553002a1b3c24e8d1106b232f428284a9135a26ac27e81ab06ea041e2e8894a804b0cbc012405181a2172c8df402186621424294869905aa00840d980510c0e18a40bd868f1abd0146083802180a2008416a8331059218fc16f812110260bf469880531a3d041e028802105aa1424083860d1a2e058c3208dbc820f034419d8c8518ee014e34782bc80a3008419882c90a1205fc29486990aa214445a88d9700a21a3c3068d5f06820cec3148053020e034412f8ba6820f111c3648bed191a041c18a82e1002e05042d140538a120cc4028868f0a521a643068d5f0c520084164805301d233b2029c50906620084028860d0d1e14a434c833b1abe18a406880e918c5014601082d506620b2428485290d320144029817b06760344642417b8a1214a434c86070c52357c34880d10e69014e31f8d3105be052c1af405185aa10b479a848c80430cec01080510ba61a7c30b87650ae605fc0298045110e13d42d64053804201442b983310a12014c0b189cb1b7a1efc3da86270e3636dc117832b0cd219042fe40538ba61b0c1a0832d1741014601086170662142429486990ae6) (ReplayFast.packedGroup 6 0x183c04881ef00bd0246012810100aa013646e8341122d010601a87f10f9a0104306804d01130224012801f00ee01ec03f807913320c3c16d8fcf20da07dc0f785850aca1a9c345806d1e423af40c9817681131b1c05a80a080db1a9c076810b006101362be807b00f201f44cc830f1f9e41b41d68ea91e1e369c0c9804c80831fc482c87b70e46009403b807b00fe010418784dd1f9e07bc0368047115a1b1c17182ab113e13ac05588a080db01e403e860f00bf00ec132832f10b50106391807900fa3f3c43b81ef092e011c4e886c720da03ec7e782db061e266403b88a90e1207dc02f899b008215e4096405f8f6e1ea403d807f09d626bc42789c10e560c844c2403b80f201f424a4035804a01e403e803b12a602f401a88950c1e218c15281dd0fe21c8c13081ef03e6017a01ac025017a007c01d895300ee00d441b806d11ee0cc416d84dd128e1a4c0ee860d0ea220ac3f884ff0a0a142c4a187cd049624fc49a8b3304e6111c060858b11a501b605e803b12a62534023c02500fe01f44ae81dc806b23dc01280bd003e00ec4a9807700f601fc03e82db09ba251c34981dd0c1a1fc43b587b7008e0cac367803503de07dc0fe8fcd0aca19bc35384e9039e24fa01ac03b0069011e01d8953017a009426e894703ba1fc43e6860d003e19c4048403b808e04fc4a386ed007620dc28c802513ca024c4a6806583ba1ff43ff4047804a250c01d883700ee011c0f780650112251c01b801f05b60bc4402897d01f604240ee8935002a094403687ef015a0452044c1ef00d701540124065808e07bc4a1803b106e00944a680650fe241643ff805f80aa251a023c03b106e00943558047129a047c02f8259128d0196012811f0d6612b401490291269017e2788d790ffd011e0128047128e00dc01d80d5106d011e01d8065106d00ee431802500ee01ec03f803b128e015426e813f03f6080c0f7889512860cdc28480470c1625342b68e27125e3ecc2e387f10f6e1d1c05c893e808f0094346807900fa3f1a01dc17f004a001c02384910075011e012817f000e07743f8872100f601e436686cb1022062201dc02502fe001c0ee87f10ed61f3443185bd00f601f42c2867111ee0cc41954025811200ec05e80b70112017c01d8895066e011c03d80790dfa250c28481870e761ed43a086f70e7e1eac38a80b7011200ec02386fd1286142402f8895066e01ec03f874700d624fc4a680e50076022402384e1126a1a443a081d70df202dc37e89430a120c6402f8895066e01e403e82b511ee07bc012826512a618446c7894681cb03ec044803b008e1bf44a1807709c20b6c0898105126a01b439580ad932a24ea01dc05f007601be19d8890807701bc01d833f10a901be05b833500f601e403e82a300de098c36581870df21df4870406f83ae1dec870403b80be011c01d808900f61a8c037863f054e0b1c18982db1e3603c4183406f80de07bc70c804680df02dc19a8047007601e403e806f01f20a8c12e875f0df21bf4628406fa036011a030c8310a0a242202fc0ad016e022402f8331066a23da02fc50900be011c044807b00fe01e4030893f0e8e1efc38a818901f6435405e40618112017c3fa81150e75017e01d808900ee0184072805f106e01bc4a9851107e223dc010893b089a37fc20180f50056005c13b406f80c201bc023405f80be0cec023803b014214448f3892080bf039405b87f506761c542848335008e01dc073833f122e017c45e40e78d1e34da072c0610c32011c01d80a10112039c072894281cf018430c80470076028419d800b01cb1ba40ce406180c2011c04482250245018605680b700fe01f428480610fea1d0437b8d3b01b70cec48d40618112011c03f807d11ee2534198881d0682018411b8946816f00ec0448831067620da056c0ad008e00ec050808904aa250a056c0470076028419d82550015011e49480890676256201dc03b008e03544774047811200ec19f8958807702240e280ad062602b401d807b00fe01e475e80471e4102b605680bc807700ec05e803b015b0cec083403b815a00ec14286a3056601dc03d807921aa042418982db1c323a54331830d1cfd02b601d828500f601f405b80ad017b23dc1a088c2816f00ec142833b01b601ec03e80ad86323c3a055c07f00fa34ec1f888ac80d701fc03e860b0be2199c30140478326435201dc0470076064c03590d500c100ee01d806b02520182035c33f22150186461833b117900ee023803b216a018408884f30d3e20ba030c047031e00ec072806101ce01e476381230c920b1c75b40618dc6011c0c7804700c200ec09380e500f2155c2628ec480c300ec2fa8127031e039485a80790aae3b140c881a90dbe35dc14586b90d6a01846ee91831d75018629489a2808f00ec02380e50076011c27a8061048a07ac7cb4061808e00ec03d80790bea17ec0308e9b1e5601ac0558f1f0c92048a035c6e70cc2324487a4061808e17ec2fa803b00d6049c03081d5024501ae37381270246018603580610a4a1d0c49f406b8e861494450406180f201f405b4047808e01f403d8f19056600ec6bf82c71e1a19244598953054603e2023c07b00fa3c5401d842706d6011c373806b024e18f42ab829500c101ae37386d90d7a01ec03e81270156155c030cf0d1e261ae478b864d0245)) (q (ReplayFast.packedGroup 6 0x80c0138047047605640624047802218fc0614011817a01040088047212e04ba023c04700ca001c0604047802202f40208047186603241a08bd881932dcc29686111d0a3462023c047002202f43498041068a18343078e8516dd011e00880bd008203e4553860f0a5a0a42008c0c90022011c74280ac808f004474280c0802302f40c181a51a32004402380ac8193019400340c180ca007402380c08187030c05640c58192024a05ec4dd00ca001c05b401180220b32023c6930166019400e85c1008e2f545d0805509ba07bc0338b24808f02cc2e0801d0d2602f402a84dd03de011c56c8067154d011e00e80bd09ba011c02a81ef0ada02cc2e0868d067e293c5a5846303a606f2061c01d00ca0654060cc79067e2f62025c33f145101064aa804106622fdc02580d11869012e0208331009630bc4aa8bf7085e001a020c0c112aa012c36786cd108627f45278a8501a22a2c34980070b7a077416d906d1f9e26643f880fb03de07dc3e68fcd09e2159454382770d4e1b1c53b868b04a20104535404b92aa030426e81ff01860cc4527804b1515030e5fb804b18690306060858d142503061978337147902f617a80b9800e1b1205bcbd5068230ba035c6d100d502d618083b0813f144c312809f07da0dec20540b380ca007441a40ad803a019404940ab81c23982050c2b903c90246032820e811f13d404740898a2e36ea024c04917d901d600e80650c7e0924163815500ea040c19f84bf15c1021e146835080ff1494005407d80ca0c0a03dc6e9063e116203cc28100ca01e46308c670b92083c049407998ce01de03280368003145c00087e480df0b6c01d8040804b0094129406b804a06e2032c39f06220b6c09982ec80c3017c64981f70981017e0fe8dcc80af1744107404d802e0562023d0ed219a2d2a020c87f05f100ee0fb8213047e0ea2015c2a508ee0f02012c02500821fc40ee803b10aa0cfc015403b80560cfc023802500821fc401d88e900be021c01188d11b9e2362023c02500821fc46a44041809a1c840128077008e1374020805700c207dc0fe82f9008200ec0128077018a095c01b4061804a234c03082f105b600da030c03b005601ec03c80fb023620c4139833500c20622023c0470e4600ac012807900fa01540f7805711223fdc42d4057867600aa026c02b009a0cec480404d809a1edc03d807f0fbe015c032806b024200aa035c03b0c3200ac1a580250d5601dc1f881f703fa3a0c22a918b171a06c403586f3016604d4173854d0a8e030c73f840e80d700ec2af8b8c80cb01fc03d87b70fbe00ac090803b00ee0fc4032806b110e08fc037868908aa044c178406f87e214448c591df15de03d4178406b8d0a1a1c57782f080cb11d401d4057809a1374012404d8f6e00ec03d807f008e15b403581ef00ae1f7c0268091114101360f78723005601e403e833304ba0a8c02640578e4600ac03c807d113a0ccc12e82a310d5011e0208723005601e40238267009b00ac19d885a808f01bc015403b80760094015834b01260194023403b8076011e06d802a80770094015834b012600ec3ed87f303b900ee012802b0696024c023802b0696048c012802b0696024c355807700f601fc03e861d009a1594335866f04721fc43db804104b238e409f90b10b9200ec0508015033e24f431384e9099a17bc3058631004a1374450404d80fe01f42f9862700760106015833b122d00ee012802b0696024c2e4845e806b181c2ff402b804a00ac0448035023e01040268ee111b900d601a802b004a013486485b3041d00d60448057005600d4012803b13b10226012802b00ae022407c86930d5e171c1f9838909ad0226015905f0712017a043c0252192017c1de811e80bf009434981dd00bd015e01a80250056021c11c8d4b0d621abc012811f0b66040400e887700ae068443784a310d5021e349802480bf00944b486ae809b00ac0ee8024808300ac01a802500770774080402b806a1fc43e687210f6e416401d8041005611243f887b7004a017c7e7804c80bf009402f8087009b0404026408780f601e403e830f20da05347548f0f03261b7202fc02500f601fc6d98087122e2424080874713320c3c836805f0015021e012813702020d0446e405f80f601f428c86dd12560eb4787402b804a01dc03d807f13b22ae408086c7003a0b6c7e7906d005626d43ef874709d6262c4e489a3098e1454354810c805700944ec81011f9e266403b805f005607dc08e405f804a2764080906d01f63f3c4cc807b00f2081404486cd0d960624043884880831fc402080ab1242009400f801d133213747e7906d03f6017a055c0250fe2010400f87b70ed61c8c03d807f00f201f400e899909ba3f3c83681ef03f6017c459832f0656099433986cb0c1613a44f1814f1369017e03b86ef08b6175c07582411e2d010601284dd0f6e1dac391807b00fe0104490813f00161d1c22489088083009400e805503de01041a0888a808301ec03c807d065e0cac12e82d3053a23a43778e54807700d402080250202013401284dd0fe2416403f807d1a76009408087f10e46017c4e888ad0c1e009402a887d03de00ea02fc07b01960094080805f11521c2402a87f10f6e01ec03f814f11421f7c44e87730de21d1c452409187a2221c14c8dc680bf1fc4391807900fa) (ReplayFast.packedGroup 6 0x138c1ed88510c4e239a017c0030ae61b1c72d8235112600ba01ac573046a02bc05f823d052500be00186c70ae611a44ca80a50d4e1a2c21d80350d26007c02583bd006e005401782750ea100de001804b077a1b1c2b980a500ee185c0df84410f122654006846903ba1fec38e834d010d00d600186170ae600340e481dc805f029403b80d50a4d00a615481db12a1000e052804b119601dc0548003005200d401b81cd067100a601a8029000602a408f8027007a351c01380a9000600a401a803700ee06942858a95142e47b40178a96807b00dc08f807716c233946a391ed034a00bc6734037802a01dc08f83c51a8d00d6014800300ee2dec4b58035007a024c224800d006e27c201ec003005201dc16d80a1067601cc4cb4035843e2dea017c1ed009500a600180a9004e01dc01783c500520284182833b132d00a6014811f1d4e01dc0d286c909fe00d42858b6119ca47b467388bb0e6201e201ac6c900ee2a5450b91ed152e22ec878402f800602a408f80770126061400a802f1a8e2dec4b58449001a00dc875402f80ee149c165802f066e02545b5402f80ee219c53d40259d061bbc0174003815201dc08f86ab21921fcc00189d3006a0094672803d1a4600dc0068e830de600be18d805f00c200bc038403d80ee2a5403b8d2f00ee3394285868d039a024c6428e3b1a7a003a012c077104e232c023400381520094001804b023e43243f7880f0fe218944658089030a031c3db8077001a06940568d3d007902b600682f30a62054c0c0403d80ee1a3453d8c25007a4102001c61f004a012c3ba821109a6001c730839500050096012803580ee019402380930dde0afc80a4025804e02a40128065023e43243f7880f00ee024c01a800d236618a401b832119cd00d603b803508b902562848732806b024c03b811f21921fbc40787f120b21a4c346862d213a0a1c07f85210a5e0ab401a86290c0e092405683db1a7617ac19181d9122a0252056c6250a2236ec0b484370842027421c806908a9009608f90c90fde203c03b8027137a349484e8287055a0a8420a80250f3e019402383a5086500ce86e816706a600ca054c0d50386024a050cc3f0c162cf201bc4ad15621fe43888d6e804f00dc03b8027014a280456680770676070c56e402780ee05fc013833d06621374566402780ee009c0528acc804f009c03b80a101f202a425680a515621fc43db8097067600342248adc815301dc05440a180ee0284054c0a515e9028631f80270aa2005403b84ad014a21e402582c90f7a0cec57f846d04d22b74069831b00c101561bb800c804f01dc054802713aa02a4013804b0126185438583890095009e054804b009a02b402a84dd040607ec013845b083e03e41f981cd1552183c19080150142351a056c077039a2c2a054c0a920da03ec19081dd0fe21ea469e81cd15fa005409540a9809601dc0548e8515b902a603b88c5014b3a1402540a1865e002a04fc6c71b5e095a035c06b086501c674180710de5026e44980998a2e0fbc3b74091840e073a020c23f1419005e00b862507e211540208ff50132026a043c3cd00fa140c29640379196012a003cd3d010e001c0e680b8800f001c4658036800f021c00390eb010e00dc261809f000e02441a08c1881231a5c048409f800e2f0c5ee86930123235c2908525198e0032043c6ab036a07140e081c301aa00dc04986c7021e147c30b80d30a3a0ca42a381f109120bc4111885d0142135203dcc43010e34f403d40879c2a322404f8be920da0c3c043838f001a310c06a8a990dba058c79281cd0a89021e0488d071886021c54c8e151912029470a81cd191102966938021089234ca048c091013f0d0462140919a7a2fa2043c1c30e6d00ce00e809f006501ee1a08be880e301340f0406983ee431a025c0650095019e519869d1501015e288800c809700dc02b81d30095015e05680b30b66171c2e0809101f1012e86487ef101e1fc43d4803709ba009c05686150ada00740598057001a012c03e84af0a06074406c836f00ce01a409f846e80d300dc86487f7031a01540f784dd003a02cc16380a509da01c4152806880e30a94054406781662a9456d813f01f208ac1978ac4809700dc05680550d2607bc025806706760cfc01b84dd1635015e02a863102c1012e01b80ad032a0cfc0384037806e011e00e86c4808314f40b98086801b003405e8041213500360e1800c80830354006401186e602ca006c011063e004471b800c8023004403d8d1b001a0104306860900ca348402b8d1e80830044025907b1a2a011c63d80410642336c05b80e919f102de0088c35002234f41a08bda8097004402381cd18f5011e008833b186900360088047016601ec02081b3063e003402584a10956030405b8cf305ae343a060cafb05ae2c1205bc31f016616fc06680b306e60c7c16280151a26183406e404b863e06cc02580b2801b0c7c0d980b3001a012e34f80cd09de3364216805c801b0074032800d0096293a006c0b3016e0c7c00e80410a16003419f80c11bc631a434f80cd17ee13bc63c802118e5003600e806500190306373818b18f102de00e806500f644ac5ea407b9d0a02dc00e80b3002202f463c8c7b085a01ec63940bd80ca0cfc88740b780220514742804780ca007483f401180ca001c05b801100aa))) (q (q (ReplayFast.packedGroup 6 0x12a01bc1c3010d009618d8086803701a4038801b001e012c0128097068234f401b4069839a021a01dc99905b6027c01d827680cf3a1405e400f801e01ac001861100a60d0401e8053060a0cec039405b8682008a007c00f0a1e02b4007806b00061824000890712ea041408981f700b639da007c00f00ce019401b40678682012a02ac05500ce015c03b8055127201a2035ce8500d5003e30280a90c1a181c0018001016202bc00740b18c1a000c232860f0189003e0ff81cb001e12da057c56d07aa07e421440ab8c4a015c204401f84de139c0b1801e80eb002c71f804480df140c75a406380c601d403d406980d201bc15740a5876602ca049c5bf0165022625280b280fb12ac059400d89be003203dc423001901de1f8800c80eb0fd4006406f8a820032034c5430019019e29c800c80c7114c0064059889a0032028c49f042d013e16e80688083051402840338c32018a018c5070581009628380e8804315e40274019864a3efa00bc84f0019004e00b806f0026003436485e3088e00cc17081cd0159004e0378017099600640098003119602cc0188505004a00bc221802100460b4c02085b711da023a020c001000600c4033801700de093c1b7811709f100661358031002e01bc26585a10156005c46580650c2e1d9403784cb03a6168408b803300b2120c2ee800d00320f8c282808900ea023a019c4cb0b4500c614780168043209c00bc02100de005c00180b70d9200c4285821b014900c60378017000602dc364821b00ca01ec0194017802e000405c81f3006202242858076806302dc03780310412024a018c06f016e1b240b280310c4a005c00084ff0d9616e4314911304021f82018c0330a1601f200bc0b700de13fc396861707e202bc5a88017013a05a200bc041006200d400b40af8afa032c05b83f10c2e01bc27f80b1109e05a40fa80af1c4a39fc4ba80ac819702dc30b821100dd02e605b806f017220f404940b9816e1b2403785b90c5213c41df87cd0fc205e405c850b0066059404440b980ee059403e40938036142c04740218126142c010406f802a232c00e806501720cfc03785090045021e03280ac80d70194035407b867e008a035c01d0159000603580010676021a001c00300f5019e00180668093000c0244075800601d2064c00322ed031e0018102818b000c4b040c380060b92060c00302dd02fe0018486817b000c23d40bb8006122a05cc00320c102de001820a816b000c0a340ad8006217a054c00302790296001916e8147000c42640a18006273a04dc003135102660018990812f000c6864095800630aa049c003140902460018a92811f000c54f408980062872043c003191901e60018b0e80ef000c5b3407380062d52038c0031a5901be0018be280d7000c623405380062d0a025c0031891011e0018b98808b000c60f40438006249201ec003165d00de0018bee8067000c52b402f8006291a016c00315a5009e0018ac2804b000c5404023800628ca010c00315f1007e0018a748037000c67740018006311c0008ced004a0f62000c003003e008c00d8d2b0002070c54e801d188e008400689e9096a09c4685805300f50096001801f0046006c6958001188e008400681c3153a058c198801d13d21a4443282bd0a42342c25d8fcf133241b40fb80ef11c9006e00181c30046311c2a8801a8047000c623801f06820f4c5f640018006000416f402180060084364801f13d20594012401b800634d400e801f00360d040ff8fcf17d90086001801f13d200ca00fc003080e1194182401b8006006c4658cec8037000c1b38a9d066201ec05187b51a5600846858097001a11342618003206a0f62007c621070604ea003c1fb0e7a00b411d801a8007007c0528077001e011c00185730d56185c4658007004602d455887f10f6e009c3c18357056e07a403b90c70d89009e00a83db07e200342bb8434804701dc052800f0006185c36381bf0d89001e0528006803f000c052800f00ee011c00f8023006e189c013802f0b861b1c0b290c90fde203c875804323661484576800c806f15cc0ba402f814a01dc0078047003e000c2c0845c8047007c00180a500ee003c023858108ba029403b8003001e011c00f88cb0d8e059435580b5156200bc00a87f10f6e009c2e18023001a10d41ed8e4910a1008e0b68022805f029403b8003001e011c00f86c702ca05b42bb802388ea011200fc00f014a01dc362400f85b600bc00185730d4e1b1c345843b03ba1fc43db80a500ee012c465800f0c5e39dc0118f4107b6005401e400f8096232c0018617006e00bc2b986a70d8e1a2c0ee87ef101e01bc04c801f0c4e003c473401f8ae636dc7a0845701e6023a007c521009601bc28b8551014a232c03b83a50006185c01b802f004e003c6828531001a0fc48078169086e0e2c06b400f834e07743fb8703003e01dc8b2800f114e2dac3278535055a0a0c035406f814a01dc01b802f03ba1fbc40780030ae6009c03787430c4e239c4229165089e2dd2037c04b119600540018037005e15cc35386c70d1610ec0ee87f10f6e029403b800d017615dc27183db056d00f601e800c806f000c01b816d0c32026c025403d8aee138a01bc003005e02940b685730d4e1b1c345843b03ba1fbc40787f10f6e01dc025803b00de024400a800d0aee) (ReplayFast.packedGroup 5 0x1ae409840098002001c00183a3051e0c0c03e8009098a02947be40098002001c147830300060e8c03e80a7098a39a2003ce370001000e1628001810e0c84043801d1d0a021c0008fcf05b60c3c00491930c9500060058009006e02d4003800d001e01ac00182c301ce1f8438c8013007a009c06380cf090a38cc2dc82bb0002189c117837080270d04005c087002607340054013800e004c0008629008a1a440068009001e006c3f085ff016a001c0098001001a005c0048053005a093400c8002803700240298007005a0a94043801d0c7e003c033864e8033021c00e80d50052441a00bc551000e003400980010c52007a009c087008a1a44003800d003a002431f800f005a014c033806b000615cc0f9802b006e02d2006c087039a0052004c087001206dc0a54009810e013c00e800907b6003401983ab0026005c136811912cd005e043801d00120f6c00683ab009e00cc00c84048027021c0068033007e00740108689218d003600b8081010e013c009800d00ae00241ed801d02a200661bd8966802f003400483db0155004e31281fd0855003604381cd0002001c01b863f001e005c0f781ff0006003405e80c10b7202fc0b1833100f21494432400d80120f740038629006e004c31280870696003c0f384f121fe124c40b87cb0f9a030c00687e10c9e0ab400d80191f7e00bc021815d069200e46ec401b80160cc4048401780120f6c043804f0c4a00740718bbf013a005c244837b05a1005e8638086801b0d0403f90be8013001c01b8013010e006c01180010c520024198816b036e000a004c0070046000431480870c4a002400b8057006e004c00e863f00ce007c02c80250a420034078841c804b001c3148087001e06dc0018567074e1f640f7869b1f9e011a011c0870c4a002400b8057006e177c0198077085e01241a0802301920c6c02680611f0e1c5c03140238c4a00d402a401f8016025405d80c91b363a4200dc087006e00bc217805a801300dc0438009005e07340518007010e013c04882cf0a4a00043638341004615cc836830f133201b401d84791f0d002601b8087039a004c007800900ba011429283311faa007a004c007010e0024198800b00a2025400d82cf0001006e18d801d0066034c0304009801e17f403787b502c601d2003c01b004a001c043801d1f9e012c1754007803600940348087003a143c003808d0dde085429f8940800f021c2878575010e0074287800920da03ec003800f013202840dd803101350026043801d00e2175c0044071810e143c042801d0096021c00e82ed0986050c04380830039012e2e8815e8037006c01b808f0662)) (q (ReplayFast.packedGroup 2 0x22400a8fe30f5a1bd425e85e10f521f0c053800500163dec7bc86b901123fac35080568017000409286c5000e024c181801100120c9c00183a3011200547f187ad0dea12f42f0805f0f521f0c34f80a7000a022c06f839b0ec6126c312836502be002c21c800d00ae01ea006c0890d41002e000810f1fae) (q (ReplayFast.packedGroup 1 0x1434f84590082172c2b586d9076e0a242d340058006029c000869f08b21b6413c4003800206cc00081250d8a001c04983030022002419380030746) (ReplayFast.packedGroup 0 0x418f800101a2019400081250006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30989 : (runProg 6 (evenMask 217) (s30989,get4 s30989 0) p30989).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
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
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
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
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h31 h40 h63 h64 h76 h80 h84 h90 h93 h94 h99 h102 h104 h115 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u38 := (R u102 Z1924 102)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s30989 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3873,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z909,(R Z4915 u84 84),Z909,Z909⟩,⟨(R u102 Z1969 102),(R Z5519 u93 93),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2769,(R Z6644 u99 99),Z2769,Z2769⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4178 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),Z5027,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2189,Z5635,Z2189,Z2189⟩,⟨(R u121 Z2959 121),(R Z6867 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4383 u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1381,(R Z5162 u84 84),Z1381,Z1381⟩,⟨(R u62 Z2351 62),Z5800,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3328,Z7288,Z3328,Z3328⟩⟩,⟨⟨Z657,Z4564,Z657,Z657⟩,⟨(R u102 Z1743 102),Z5307,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2572,Z6180,Z2572,Z2572⟩,⟨Z3620,(R (R Z7752 u28 28) u99 99),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3927,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z980,Z4953,Z980,Z980⟩,⟨(R u7 Z1996 7),(R Z5551 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6740,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨Z294,Z4223,Z294,Z294⟩,⟨Z1189,(R Z5058 u84 84),Z1189,Z1189⟩,⟨Z2244,Z5673,Z2244,Z2244⟩,⟨(R u121 Z3047 121),Z6959,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4411 u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u76 Z1439 76),Z5212,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2401,Z5835,Z2401,Z2401⟩,⟨Z3388,(R Z7356 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z720 7),Z4610,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1790 u51 51),Z5435,(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨(R u115 Z2648 115),(R Z6268 u99 99),(R u115 Z2648 115),(R u115 Z2648 115)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4086,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1070 u93 93),(R Z4973 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u57 Z2093 57),(R Z5574 u93 93),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u40 Z2881 40),Z6776,(R u40 Z2881 40),(R u40 Z2881 40)⟩⟩,⟨⟨(R u71 Z331 71),Z4318,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1224,(R Z5099 u84 84),Z1224,Z1224⟩,⟨Z2276,Z5702,Z2276,Z2276⟩,⟨(R Z3120 u122 122),(R Z6999 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u76 Z582 76),Z4442,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z5232 u93 93),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨Z2438,Z5976,Z2438,Z2438⟩,⟨Z3455,(R Z7529 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z4651,(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u40 Z1835 40),Z5466,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2683,Z6408,Z2683,Z2683⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4138 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1099,Z4996,Z1099,Z1099⟩,⟨Z2154,Z5611,Z2154,Z2154⟩,⟨(R Z2928 u104 104),Z6835,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z387,Z4353,Z387,Z387⟩,⟨(R u121 Z1276 121),(R Z5125 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2310,Z5771,Z2310,Z2310⟩,⟨(R u63 (R u31 Z3230 31) 63),Z7185,(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨Z606,Z4482,Z606,Z606⟩,⟨(R u1 Z1672 1),Z5271,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u80 Z2493 80),Z6056,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3534,(R Z7648 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z847 65),Z4710,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1893 u38 38),Z5491,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2722,(R Z6496 u28 28),Z2722,Z2722⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3877,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z919,(R Z4923 u93 93),Z919,Z919⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5525 u93 93),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u62 Z2777 62),Z6672,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z247,Z4193,Z247,Z247⟩,⟨(R u7 Z1145 7),Z5033,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2207,Z5641,Z2207,Z2207⟩,⟨(R u121 Z2963 121),Z6878,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4391 u93 93),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1391,(R Z5169 u84 84),Z1391,Z1391⟩,⟨(R u62 Z2364 62),Z5811,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3352,(R Z7322 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z677,Z4578,Z677,Z677⟩,⟨(R u102 Z1750 102),(R Z5419 u93 93),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2585,(R Z6208 u99 99),Z2585,Z2585⟩,⟨Z3644,(R Z7757 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4052 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z992 u28 28),Z4958,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2023 71),(R Z5556 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 Z2827 63),Z6745,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z318 71),Z4231,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1199,(R Z5066 u84 84),Z1199,Z1199⟩,⟨Z2250,Z5678,Z2250,Z2250⟩,⟨(R u121 Z3060 121),(R Z6972 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4415 u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u31 Z1461 31),Z5216,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u63 Z2407 63),Z5847,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3422,(R Z7361 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4616,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1820,Z5440,Z1820,Z1820⟩,⟨(R u115 Z2661 115),Z6284,(R u115 Z2661 115),(R u115 Z2661 115)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4111,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,Z4979,Z1076,Z1076⟩,⟨(R u121 Z2117 121),(R Z5584 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u40 Z2888 40),Z6803,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u7 Z335 7),Z4324,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1231 u84 84),(R (R Z5107 u84 84) u93 93),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2280,Z5754,Z2280,Z2280⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7036,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z586 76),Z4448,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u31 Z1574 31),Z5238,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R Z2450 u127 127),(R Z5992 u28 28),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3498,Z7584,Z3498,Z3498⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z4663,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1859,Z5473,Z1859,Z1859⟩,⟨(R u115 Z2693 115),Z6440,(R u115 Z2693 115),(R u115 Z2693 115)⟩,Z3763⟩⟩,⟨⟨⟨Z141,(R Z4150 u84 84),Z141,Z141⟩,⟨Z1103,Z5012,Z1103,Z1103⟩,⟨Z2161,Z5617,Z2161,Z2161⟩,⟨(R u57 Z2937 57),(R Z6844 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4359,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 Z1328 90),(R Z5132 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2320 u61 61),Z5777,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u126 Z3302 126),(R Z7238 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z621,Z4490,Z621,Z621⟩,⟨(R u65 Z1703 65),Z5278,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2515 57),Z6080,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3589,(R Z7694 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z854 65),Z4716,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1899 102),Z5497,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2738,Z6528,Z2738,Z2738⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z943 u51 51),Z4928,(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5530 u93 93),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u62 Z2790 62),Z6714,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4199 u93 93),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u71 Z1158 71),Z5039,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2236 u99 99),Z5663,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6919,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4395 u93 93),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5179 u84 84),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z5819,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3373,Z7337,Z3373,Z3373⟩⟩,⟨⟨(R u80 Z682 80),Z4584,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1754,(R Z5424 u93 93),Z1754,Z1754⟩,⟨(R Z2607 u122 122),Z6232,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3651,(R Z7767 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4067 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1032,Z4963,Z1032,Z1032⟩,⟨(R u40 Z2050 40),(R Z5562 u93 93),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2854,(R Z6757 u99 99),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z322 71),Z4242,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1205,(R (R Z5088 u84 84) u93 93),Z1205,Z1205⟩,⟨Z2259,Z5685,Z2259,Z2259⟩,⟨(R (R Z3094 u28 28) u64 64),Z6980,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z545,Z4424,Z545,Z545⟩,⟨(R u62 Z1510 62),(R Z5222 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u63 Z2413 63),Z5858,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3428,(R Z7494 u99 99),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z746 71),Z4628,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u40 Z1824 40),Z5446,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u115 (R Z2665 u99 99) 115),Z6360,(R u115 (R Z2665 u99 99) 115),(R u115 (R Z2665 u99 99) 115)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4124 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1081,Z4984,Z1081,Z1081⟩,⟨(R u121 Z2125 121),Z5591,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2909,Z6818,Z2909,Z2909⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4335,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1235,(R (R Z5112 u84 84) u93 93),Z1235,Z1235⟩,⟨Z2285,Z5759,Z2285,Z2285⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7107,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z4458,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1650,Z5243,Z1650,Z1650⟩,⟨Z2454,Z6016,Z2454,Z2454⟩,⟨Z3512,(R Z7594 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z811,Z4679,Z811,Z811⟩,⟨(R (R Z1866 u99 99) u104 104),Z5479,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u115 Z2698 115),(R Z6456 u28 28),(R u115 Z2698 115),(R u115 Z2698 115)⟩,Z3780⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4160 u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1115,Z5017,Z1115,Z1115⟩,⟨Z2173,Z5622,Z2173,Z2173⟩,⟨(R u57 Z2946 57),(R Z6856 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4364,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5148 u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2336,Z5789,Z2336,Z2336⟩,⟨(R u126 Z3306 126),(R Z7253 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z632,Z4504,Z632,Z632⟩,⟨Z1720,Z5288,Z1720,Z1720⟩,⟨(R u121 Z2542 121),Z6108,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3610,Z7708,Z3610,Z3610⟩⟩,⟨⟨Z868,(R Z4904 u84 84),Z868,Z868⟩,⟨(R u102 Z1905 102),(R Z5509 u93 93),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2744 u61 61),(R Z6560 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z973,Z4933,Z973,Z973⟩,⟨(R u7 Z1990 7),(R Z5545 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2807 126),Z6725,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u102 Z289 102),Z4206,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u71 Z1171 71),Z5045,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2240 u99 99),Z5668,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6928,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4400 u93 93),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u76 Z1430 76),(R Z5190 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2390 126),Z5825,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3382,Z7342,Z3382,Z3382⟩⟩,⟨⟨(R Z703 u94 94),Z4596,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1758,(R Z5429 u93 93),Z1758,Z1758⟩,⟨(R Z2612 u122 122),Z6248,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3666,(R Z7827 u99 99),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4074,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1047,(R Z4969 u93 93),Z1047,Z1047⟩,⟨(R u40 Z2055 40),(R Z5568 u93 93),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u115 Z2863 115),Z6767,(R u115 Z2863 115),(R u115 Z2863 115)⟩⟩,⟨⟨(R u71 Z327 71),Z4248,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1212,(R Z5093 u84 84),Z1212,Z1212⟩,⟨(R u76 Z2272 76),Z5691,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3114,Z6990,Z3114,Z3114⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z4434,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u31 Z1554 31),(R Z5227 u93 93),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨Z2428,Z5956,Z2428,Z2428⟩,⟨Z3447,(R Z7512 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u80 Z788 80),Z4642,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u40 Z1829 40),Z5451,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2679,Z6380,Z2679,Z2679⟩,Z3737⟩⟩,⟨⟨⟨Z88,(R (R Z4134 u84 84) u93 93),Z88,Z88⟩,⟨Z1087,Z4992,Z1087,Z1087⟩,⟨Z2136,Z5596,Z2136,Z2136⟩,⟨Z2922,Z6826,Z2922,Z2922⟩⟩,⟨⟨(R u71 Z363 71),Z4343,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1254 57),(R Z5119 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2289,Z5765,Z2289,Z2289⟩,⟨(R u126 Z3201 126),(R Z7145 u99 99),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z599,Z4463,Z599,Z599⟩,⟨Z1659,Z5255,Z1659,Z1659⟩,⟨(R (R Z2477 u16 16) u64 64),Z6036,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3528,Z7627,Z3528,Z3528⟩⟩,⟨⟨(R u1 Z830 1),Z4683,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1870 u104 104),Z5485,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2706,Z6480,Z2706,Z2706⟩,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4168 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1127 u94 94),Z5022,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2185 u122 122),Z5629,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z2955 121),Z6861,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z436,(R Z4372 u93 93),Z436,Z436⟩,⟨(R u31 Z1358 31),(R Z5155 u84 84),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2345,Z5794,Z2345,Z2345⟩,⟨Z3321,Z7271,Z3321,Z3321⟩⟩,⟨⟨(R Z649 u93 93),Z4554,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1735 u38 38),Z5296,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2550 121),Z6148,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3616,(R Z7744 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z897,(R Z4911 u84 84),Z897,Z897⟩,⟨(R u102 Z1955 102),(R Z5514 u93 93),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2761,Z6620,Z2761,Z2761⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z910 90),(R Z4918 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z5522 u93 93),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2770,(R Z6648 u99 99),Z2770,Z2770⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4180 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z5029,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2194,Z5636,Z2194,Z2194⟩,⟨(R u121 Z2960 121),(R Z6868 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z4384 u93 93),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R Z1388 u95 95),(R Z5163 u84 84),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u62 Z2354 62),Z5803,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3335,Z7289,Z3335,Z3335⟩⟩,⟨⟨Z658,Z4565,Z658,Z658⟩,⟨(R u102 Z1744 102),Z5308,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2581,Z6184,Z2581,Z2581⟩,⟨Z3632,(R (R Z7753 u28 28) u99 99),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3939,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z982,Z4954,Z982,Z982⟩,⟨(R u7 Z1997 7),(R Z5552 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2816 126),(R Z6741 u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4226,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1193,(R (R Z5059 u84 84) u93 93),Z1193,Z1193⟩,⟨Z2245,Z5674,Z2245,Z2245⟩,⟨(R u121 Z3048 121),(R Z6961 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4412 u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u31 Z1449 31),Z5213,(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨Z2402,Z5839,Z2402,Z2402⟩,⟨Z3390,(R Z7358 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4611,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R Z1791 u51 51),Z5436,(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R u115 Z2652 115),Z6272,(R u115 Z2652 115),(R u115 Z2652 115)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4092,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1073 u93 93),(R Z4975 u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u57 Z2095 57),(R Z5575 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2882,(R Z6796 u28 28),Z2882,Z2882⟩⟩,⟨⟨(R u71 Z332 71),Z4319,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1228,(R Z5100 u84 84),Z1228,Z1228⟩,⟨(R u76 Z2277 76),Z5703,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R Z3121 u122 122),Z7026,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z4443,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u63 (R u31 Z1568 31) 63),(R Z5233 u93 93),(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨Z2440,Z5980,Z2440,Z2440⟩,⟨Z3456,(R Z7548 u99 99),Z3456,Z3456⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z4652,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u40 Z1836 40),Z5467,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2684,(R Z6412 u28 28),Z2684,Z2684⟩,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4139 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1100,Z4998,Z1100,Z1100⟩,⟨Z2157,Z5613,Z2157,Z2157⟩,⟨(R Z2929 u104 104),(R Z6840 u28 28),(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨(R u1 Z389 1),Z4355,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R Z5128 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2316 u61 61),Z5772,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u63 (R u31 Z3231 31) 63),Z7187,(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨Z609,Z4484,Z609,Z609⟩,⟨(R u65 Z1692 65),Z5273,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2501 u104 104),Z6060,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3545,(R Z7650 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z849 65),Z4711,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1894 u38 38),Z5492,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2723,(R Z6508 u99 99),Z2723,Z2723⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3878,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z938,Z4924,Z938,Z938⟩,⟨(R u102 Z1975 102),(R Z5526 u93 93),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u62 Z2781 62),Z6692,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z261,Z4195,Z261,Z261⟩,⟨(R u31 (R u7 Z1146 7) 31),Z5034,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2210,Z5647,Z2210,Z2210⟩,⟨(R (R u121 Z2964 121) u122 122),Z6879,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z473,(R Z4392 u93 93),Z473,Z473⟩,⟨(R Z1392 u95 95),(R Z5172 u84 84),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u62 Z2367 62),Z5812,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3353,(R Z7325 u99 99),Z3353,Z3353⟩⟩,⟨⟨(R Z678 u16 16),Z4579,(R Z678 u16 16),(R Z678 u16 16)⟩,⟨(R u102 Z1751 102),(R Z5421 u93 93),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2586,Z6212,Z2586,Z2586⟩,⟨Z3645,(R Z7763 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4062,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z995 u28 28),Z4959,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u40 Z2035 40),(R Z5557 u93 93),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2829,Z6748,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z319 71),Z4232,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1200,(R Z5067 u84 84),Z1200,Z1200⟩,⟨Z2253,Z5680,Z2253,Z2253⟩,⟨Z3071,Z6976,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z529 76),(R Z4416 u93 93),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1472 u61 61),Z5218,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2408,Z5848,Z2408,Z2408⟩,⟨Z3424,Z7396,Z3424,Z3424⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4621,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1821,Z5441,Z1821,Z1821⟩,⟨(R u115 (R Z2662 u99 99) 115),Z6288,(R u115 (R Z2662 u99 99) 115),(R u115 (R Z2662 u99 99) 115)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4115,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1077,Z4981,Z1077,Z1077⟩,⟨(R u121 Z2119 121),Z5588,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u40 Z2890 40),(R Z6808 u28 28),(R u40 Z2890 40),(R u40 Z2890 40)⟩⟩,⟨⟨(R u7 Z337 7),Z4330,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1232,(R (R Z5108 u84 84) u93 93),Z1232,Z1232⟩,⟨(R u76 Z2281 76),Z5755,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u62 Z3191 62),Z7095,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z587 76),Z4454,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1606,Z5239,Z1606,Z1606⟩,⟨(R Z2451 u127 127),Z6000,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3501,(R (R Z7590 u28 28) u99 99),Z3501,Z3501⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z4666,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1860,Z5474,Z1860,Z1860⟩,⟨(R u115 Z2694 115),Z6448,(R u115 Z2694 115),(R u115 Z2694 115)⟩,Z3775⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4151 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1105,Z5013,Z1105,Z1105⟩,⟨Z2162,Z5618,Z2162,Z2162⟩,⟨(R u57 Z2939 57),(R Z6845 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4360,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5134 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2321 u61 61),Z5783,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 Z3303 126),Z7245,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z623,Z4498,Z623,Z623⟩,⟨(R u65 Z1704 65),Z5279,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 (R u115 Z2535 115) 121),Z6092,(R u121 (R u115 Z2535 115) 121),(R u121 (R u115 Z2535 115) 121)⟩,⟨Z3591,(R Z7695 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z856 65),Z4722,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1900 102),Z5503,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2740 u61 61),Z6532,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u115 Z958 115),Z4929,(R u115 Z958 115),(R u115 Z958 115)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5542 u93 93),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u126 Z2800 126),Z6715,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4200 u93 93),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1161 71),Z5040,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2237 u99 99),Z5664,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6920,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4396 u93 93),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u90 Z1424 90),(R Z5180 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u126 Z2384 126),Z5820,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3375,Z7339,Z3375,Z3375⟩⟩,⟨⟨Z683,Z4590,Z683,Z683⟩,⟨(R u102 Z1755 102),(R Z5425 u93 93),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2608 u122 122),Z6240,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3661,(R Z7799 u99 99),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4068 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1038,Z4964,Z1038,Z1038⟩,⟨(R u40 (R Z2052 u38 38) 40),(R Z5563 u93 93),(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,⟨Z2855,Z6758,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z324 71),Z4243,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1206,(R Z5089 u84 84),Z1206,Z1206⟩,⟨Z2269,Z5687,Z2269,Z2269⟩,⟨(R (R Z3097 u28 28) u64 64),Z6981,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z4430,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u62 Z1515 62),(R Z5223 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u63 Z2415 63),Z5860,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3430,Z7497,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z749 71),Z4636,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u40 Z1825 40),Z5447,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2666,(R Z6364 u28 28),Z2666,Z2666⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4130 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,Z4985,Z1082,Z1082⟩,⟨(R u121 Z2126 121),Z5592,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2911,(R Z6819 u28 28),Z2911,Z2911⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4336,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u57 Z1248 57),(R (R Z5113 u84 84) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2286 76),Z5761,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3195 126),Z7114,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z4459,(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R u80 Z1651 80),Z5244,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2455,Z6020,Z2455,Z2455⟩,⟨Z3519,(R Z7595 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z814 1),Z4680,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1867 u99 99) u104 104),Z5481,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u115 Z2700 115),Z6464,(R u115 Z2700 115),(R u115 Z2700 115)⟩,Z3782⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4162 u84 84),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1121,Z5018,Z1121,Z1121⟩,⟨Z2177,Z5625,Z2177,Z2177⟩,⟨(R u57 Z2947 57),Z6857,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4369 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5150 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2339,Z5790,Z2339,Z2339⟩,⟨(R Z3315 u127 127),(R Z7254 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z638,Z4506,Z638,Z638⟩,⟨Z1726,Z5289,Z1726,Z1726⟩,⟨(R u121 (R u115 Z2544 115) 121),Z6124,(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩,⟨Z3611,(R Z7714 u99 99),Z3611,Z3611⟩⟩,⟨⟨Z877,(R Z4906 u84 84),Z877,Z877⟩,⟨Z1909,(R Z5511 u93 93),Z1909,Z1909⟩,⟨(R Z2745 u61 61),(R Z6568 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3914,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z974,Z4934,Z974,Z974⟩,⟨(R u7 Z1992 7),(R Z5547 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2809 126),Z6727,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u102 Z291 102),Z4208,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u71 Z1174 71),Z5051,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2241 u99 99),Z5669,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6929,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4407 u93 93),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5208 u93 93),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z5826,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3384,(R Z7343 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z705,Z4599,Z705,Z705⟩,⟨Z1762,Z5431,Z1762,Z1762⟩,⟨(R u115 Z2640 115),Z6252,(R u115 Z2640 115),(R u115 Z2640 115)⟩,⟨Z3668,(R Z7828 u99 99),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4076,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1049,(R Z4970 u93 93),Z1049,Z1049⟩,⟨Z2083,(R Z5569 u93 93),Z2083,Z2083⟩,⟨(R u115 Z2864 115),(R Z6772 u99 99),(R u115 Z2864 115),(R u115 Z2864 115)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4314 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1217,(R Z5094 u84 84),Z1217,Z1217⟩,⟨Z2273,Z5694,Z2273,Z2273⟩,⟨Z3117,Z6991,Z3117,Z3117⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z4435,(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R u63 (R u31 Z1557 31) 63),(R Z5228 u93 93),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨Z2429,Z5960,Z2429,Z2429⟩,⟨Z3451,Z7518,Z3451,Z3451⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z4643,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R u40 Z1830 40),Z5452,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2680,Z6392,Z2680,Z2680⟩,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4135 u84 84) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,Z4993,Z1088,Z1088⟩,⟨Z2141,Z5608,Z2141,Z2141⟩,⟨(R Z2925 u104 104),(R Z6829 u28 28),(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4344,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5120 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2295,Z5766,Z2295,Z2295⟩,⟨(R u126 Z3202 126),(R Z7154 u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z602,Z4464,Z602,Z602⟩,⟨(R u1 Z1663 1),Z5268,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u80 Z2484 80),Z6040,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3530,Z7629,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z840 65),Z4684,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,Z5486,Z1871,Z1871⟩,⟨Z2709,Z6484,Z2709,Z2709⟩,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4174 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1128 u94 94),Z5023,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2186 u122 122),Z5630,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z2956 121),(R Z6863 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z440,(R Z4374 u93 93),Z440,Z440⟩,⟨(R u31 Z1359 31),(R Z5157 u84 84),(R u31 Z1359 31),(R u31 Z1359 31)⟩,⟨Z2346,Z5796,Z2346,Z2346⟩,⟨Z3322,(R Z7274 u99 99),Z3322,Z3322⟩⟩,⟨⟨(R Z650 u93 93),Z4555,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u102 Z1739 102),Z5299,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u121 Z2551 121),Z6160,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3617,(R Z7746 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u90 Z899 90),(R Z4912 u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u102 Z1957 102),(R Z5515 u93 93),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2764,Z6628,Z2764,Z2764⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z913 u84 84),(R Z4919 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5523 u93 93),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2772,(R Z6652 u99 99),Z2772,Z2772⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4182 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),Z5030,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2196,Z5639,Z2196,Z2196⟩,⟨(R u121 Z2961 121),Z6870,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4386 u93 93),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R Z1389 u95 95),(R Z5165 u84 84),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u62 Z2358 62),Z5804,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3337,Z7291,Z3337,Z3337⟩⟩,⟨⟨(R Z675 u16 16),Z4567,(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1746,Z5310,Z1746,Z1746⟩,⟨Z2582,Z6188,Z2582,Z2582⟩,⟨Z3641,(R Z7755 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3947,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z986,Z4956,Z986,Z986⟩,⟨(R u71 Z2018 71),(R Z5553 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6742,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4227,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1195,(R Z5060 u84 84),Z1195,Z1195⟩,⟨Z2247,Z5676,Z2247,Z2247⟩,⟨(R u121 (R u115 Z3058 115) 121),(R Z6964 u99 99),(R u121 (R u115 Z3058 115) 121),(R u121 (R u115 Z3058 115) 121)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4413 u93 93),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u31 Z1450 31),Z5214,(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨(R u63 Z2404 63),Z5840,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3412,(R Z7359 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z723 7),Z4614,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1818,Z5437,Z1818,Z1818⟩,⟨(R u115 Z2657 115),Z6280,(R u115 Z2657 115),(R u115 Z2657 115)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4096,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1074 u93 93),(R Z4976 u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u121 Z2112 121),(R Z5581 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u40 Z2884 40),Z6800,(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨(R u71 Z333 71),Z4320,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1229 u84 84),(R (R Z5102 u84 84) u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u76 Z2278 76),Z5705,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R Z3123 u122 122),Z7033,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z4446,(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨(R u63 (R u31 Z1569 31) 63),Z5235,(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨(R Z2448 u127 127),Z5984,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3458,(R Z7568 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z4658,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u40 Z1837 40),Z5470,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2685,(R Z6424 u99 99),Z2685,Z2685⟩,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4140 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1101,Z4999,Z1101,Z1101⟩,⟨Z2159,Z5614,Z2159,Z2159⟩,⟨(R Z2930 u104 104),(R (R Z6841 u28 28) u99 99),(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨(R u1 Z392 1),Z4356,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 Z1316 90),(R Z5129 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2318 u61 61),Z5775,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7205 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z615,Z4486,Z615,Z615⟩,⟨(R u65 Z1694 65),Z5274,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,Z6072,Z2507,Z2507⟩,⟨Z3550,(R (R Z7690 u28 28) u99 99),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z851 65),Z4712,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1895 u38 38),Z5495,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2729,Z6512,Z2729,Z2729⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3879,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z940 u51 51),Z4925,(R Z940 u51 51),(R Z940 u51 51)⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z5528 u93 93),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u62 Z2783 62),Z6704,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z264,Z4196,Z264,Z264⟩,⟨(R u7 Z1148 7),Z5036,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2213,Z5648,Z2213,Z2213⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6880,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4393 u93 93),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1393 u95 95),(R Z5175 u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u126 Z2377 126),Z5814,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3357,Z7332,Z3357,Z3357⟩⟩,⟨⟨(R u80 Z679 80),Z4582,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1752,(R Z5422 u93 93),Z1752,Z1752⟩,⟨Z2599,Z6224,Z2599,Z2599⟩,⟨Z3647,(R Z7764 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4064,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z996 u28 28),Z4960,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u40 Z2047 40),(R Z5559 u93 93),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u63 Z2833 63),Z6752,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z320 71),Z4239,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1201,(R Z5070 u84 84),Z1201,Z1201⟩,⟨Z2254,Z5681,Z2254,Z2254⟩,⟨(R Z3092 u64 64),Z6978,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z535,Z4422,Z535,Z535⟩,⟨(R u62 Z1504 62),Z5219,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u63 Z2409 63),Z5850,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3425,Z7489,Z3425,Z3425⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4623,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1822,Z5444,Z1822,Z1822⟩,⟨(R u115 (R Z2663 u99 99) 115),Z6292,(R u115 (R Z2663 u99 99) 115),(R u115 (R Z2663 u99 99) 115)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4116,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1078,Z4982,Z1078,Z1078⟩,⟨(R u121 Z2121 121),Z5589,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u40 Z2897 40),(R Z6811 u99 99),(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4332,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R Z1233 u84 84),(R (R Z5109 u84 84) u93 93),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u76 Z2283 76),Z5757,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u62 Z3192 62),(R Z7097 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u76 Z588 76),Z4455,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5240,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R Z2452 u127 127),(R Z6004 u99 99),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3503,(R Z7591 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z4667,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1864,Z5475,Z1864,Z1864⟩,⟨(R u115 Z2695 115),Z6452,(R u115 Z2695 115),(R u115 Z2695 115)⟩,Z3776⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4154 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1108,Z5014,Z1108,Z1108⟩,⟨Z2164,Z5619,Z2164,Z2164⟩,⟨(R u57 Z2940 57),(R Z6846 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4362,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5135 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2332,Z5784,Z2332,Z2332⟩,⟨(R u126 Z3304 126),Z7247,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z625,Z4500,Z625,Z625⟩,⟨(R Z1706 u99 99),Z5281,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u121 Z2538 121),Z6100,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3596,(R Z7696 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z859,Z4723,Z859,Z859⟩,⟨(R u102 Z1902 102),Z5504,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R Z2741 u61 61),(R Z6548 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z964 u84 84),Z4930,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5543 u93 93),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u126 Z2803 126),(R Z6721 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z287,Z4203,Z287,Z287⟩,⟨(R u71 Z1165 71),Z5043,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2238,Z5665,Z2238,Z2238⟩,⟨(R u57 Z3021 57),(R Z6922 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4397 u93 93),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u76 Z1426 76),(R Z5181 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2386 126),Z5821,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3378,Z7340,Z3378,Z3378⟩⟩,⟨⟨(R u80 Z689 80),Z4592,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u102 Z1756 102),(R Z5427 u93 93),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2610 u122 122),Z6244,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3663,(R Z7800 u99 99),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4070,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1041,(R Z4966 u93 93),Z1041,Z1041⟩,⟨(R u40 (R Z2053 u38 38) 40),(R Z5564 u93 93),(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,⟨(R u115 Z2857 115),Z6760,(R u115 Z2857 115),(R u115 Z2857 115)⟩⟩,⟨⟨(R u71 Z325 71),Z4244,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1207,(R Z5090 u84 84),Z1207,Z1207⟩,⟨Z2270,Z5689,Z2270,Z2270⟩,⟨Z3103,(R Z6982 u28 28),Z3103,Z3103⟩⟩,⟨⟨(R u76 Z574 76),Z4431,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u62 Z1516 62),(R Z5225 u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u63 Z2418 63),Z5869,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3443,Z7501,Z3443,Z3443⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),Z4639,(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1827,Z5448,Z1827,Z1827⟩,⟨Z2677,Z6372,Z2677,Z2677⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4131 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1084,Z4988,Z1084,Z1084⟩,⟨(R u121 Z2128 121),Z5594,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2913,(R Z6822 u99 99),Z2913,Z2913⟩⟩,⟨⟨(R u71 Z361 71),Z4340,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1251 57),(R Z5115 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u76 Z2287 76),Z5762,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3197 126),(R (R Z7130 u28 28) u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z592 76),Z4460,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u80 Z1652 80),Z5245,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u40 Z2456 40),Z6024,(R u40 Z2456 40),(R u40 Z2456 40)⟩,⟨Z3521,(R Z7605 u99 99),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z817 1),Z4681,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1868 u99 99),Z5482,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2703,(R Z6468 u99 99),Z2703,Z2703⟩,Z3783⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4166 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1124 u94 94),Z5019,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2180,Z5626,Z2180,Z2180⟩,⟨(R (R u57 Z2948 57) u61 61),Z6859,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4370 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,(R Z5151 u84 84),Z1341,Z1341⟩,⟨Z2342,Z5792,Z2342,Z2342⟩,⟨Z3318,(R Z7256 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z646 u93 93),Z4508,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1732,Z5292,Z1732,Z1732⟩,⟨(R u121 (R u115 Z2547 115) 121),Z6128,(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,⟨Z3613,Z7727,Z3613,Z3613⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z4907 u84 84) u93 93),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1914,(R Z5512 u93 93),Z1914,Z1914⟩,⟨Z2755,(R Z6604 u99 99),Z2755,Z2755⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3915,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z976,Z4935,Z976,Z976⟩,⟨(R u7 Z1993 7),(R Z5548 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6728,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u102 Z292 102),Z4215,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1182,Z5052,Z1182,Z1182⟩,⟨Z2242,Z5670,Z2242,Z2242⟩,⟨(R u57 Z3034 57),Z6931,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4408 u93 93),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u90 Z1433 90),Z5209,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u126 Z2393 126),Z5832,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3385,Z7349,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z716 7),Z4600,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1787,Z5433,Z1787,Z1787⟩,⟨(R u115 Z2644 115),(R Z6256 u28 28),(R u115 Z2644 115),(R u115 Z2644 115)⟩,⟨Z3670,(R Z7830 u99 99),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4082,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1053,(R Z4971 u93 93),Z1053,Z1053⟩,⟨(R u57 Z2086 57),(R Z5570 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2875 u127 127),Z6773,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4315 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1222,(R Z5095 u84 84),Z1222,Z1222⟩,⟨Z2274,Z5695,Z2274,Z2274⟩,⟨(R Z3118 u122 122),(R Z6995 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z4438,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u31 Z1558 31),(R Z5229 u93 93),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨Z2431,Z5964,Z2431,Z2431⟩,⟨Z3452,Z7520,Z3452,Z3452⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z4649,(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u40 Z1831 40),Z5464,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2681,Z6400,Z2681,Z2681⟩,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4136 u84 84) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1097,Z4994,Z1097,Z1097⟩,⟨Z2147,Z5609,Z2147,Z2147⟩,⟨Z2926,Z6831,Z2926,Z2926⟩⟩,⟨⟨(R u71 Z366 71),Z4347,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5121 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2297,Z5768,Z2297,Z2297⟩,⟨(R u126 Z3207 126),Z7176,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z603,Z4474,Z603,Z603⟩,⟨(R u1 Z1666 1),Z5269,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u80 Z2487 80),Z6048,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3531,(R Z7633 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z843 65),Z4687,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1885,Z5488,Z1885,Z1885⟩,⟨(R Z2718 u84 84),Z6488,(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4175 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,Z5025,Z1129,Z1129⟩,⟨(R Z2187 u122 122),Z5632,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z2957 121),(R Z6865 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z447,(R Z4376 u93 93),Z447,Z447⟩,⟨(R Z1365 u28 28),(R Z5158 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2347,Z5798,Z2347,Z2347⟩,⟨Z3324,(R Z7277 u99 99),Z3324,Z3324⟩⟩,⟨⟨(R Z651 u93 93),Z4556,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1740,Z5300,Z1740,Z1740⟩,⟨Z2560,Z6168,Z2560,Z2560⟩,⟨Z3618,(R (R Z7750 u28 28) u99 99),Z3618,Z3618⟩⟩,⟨⟨(R u90 Z907 90),(R Z4913 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u102 Z1960 102),(R Z5517 u93 93),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2766,(R Z6632 u99 99),Z2766,Z2766⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3876,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,Z4922,Z917,Z917⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5524 u93 93),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u62 Z2774 62),Z6664,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4184 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5032,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2198,Z5640,Z2198,Z2198⟩,⟨(R u121 Z2962 121),Z6871,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4388 u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1390 u95 95),(R Z5166 u84 84),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u62 Z2360 62),Z5805,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3351,Z7320,Z3351,Z3351⟩⟩,⟨⟨(R Z676 u16 16),Z4576,(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R u102 Z1749 102),(R Z5418 u93 93),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2584,Z6192,Z2584,Z2584⟩,⟨Z3642,(R Z7756 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4050 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z989,Z4957,Z989,Z989⟩,⟨(R u71 Z2019 71),(R Z5555 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2825,Z6744,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z317 7),Z4229,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1197,(R Z5065 u84 84),Z1197,Z1197⟩,⟨Z2248,Z5677,Z2248,Z2248⟩,⟨(R u121 (R u115 Z3059 115) 121),Z6971,(R u121 (R u115 Z3059 115) 121),(R u121 (R u115 Z3059 115) 121)⟩⟩,⟨⟨Z519,(R Z4414 u93 93),Z519,Z519⟩,⟨(R u31 Z1458 31),Z5215,(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨Z2406,Z5841,Z2406,Z2406⟩,⟨Z3413,(R Z7360 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4615,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R u40 Z1819 40),Z5439,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u115 (R Z2660 u99 99) 115),Z6281,(R u115 (R Z2660 u99 99) 115),(R u115 (R Z2660 u99 99) 115)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4108,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1075 u93 93),(R Z4977 u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u121 Z2115 121),(R Z5582 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2885,Z6802,Z2885,Z2885⟩⟩,⟨⟨Z334,Z4322,Z334,Z334⟩,⟨(R Z1230 u84 84),(R (R Z5103 u84 84) u93 93),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2279,Z5753,Z2279,Z2279⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7035,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z4447,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u63 (R u31 Z1571 31) 63),Z5237,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨Z2449,Z5988,Z2449,Z2449⟩,⟨Z3489,(R Z7578 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u80 Z800 80),Z4662,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1858,Z5471,Z1858,Z1858⟩,⟨Z2686,Z6428,Z2686,Z2686⟩,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4142 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1102,Z5000,Z1102,Z1102⟩,⟨Z2160,Z5615,Z2160,Z2160⟩,⟨(R u57 Z2935 57),(R Z6842 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4358,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1322 90),(R Z5131 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2319 u61 61),Z5776,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u126 Z3301 126),(R Z7217 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z620,Z4488,Z620,Z620⟩,⟨(R u65 Z1695 65),Z5275,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2512 57),(R Z6076 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3572,(R Z7693 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z853 65),Z4715,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1898 102),Z5496,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2735,Z6524,Z2735,Z2735⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3880,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z942 u51 51),Z4927,(R Z942 u51 51),(R Z942 u51 51)⟩,⟨Z1977,(R Z5529 u93 93),Z1977,Z1977⟩,⟨(R u62 Z2787 62),Z6708,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z268,(R Z4197 u93 93),Z268,Z268⟩,⟨(R u31 (R u7 Z1149 7) 31),Z5038,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2222,Z5650,Z2222,Z2222⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6881,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z4394 u93 93),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u90 Z1421 90),(R Z5176 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u126 Z2380 126),Z5817,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3372,(R Z7333 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u80 Z680 80),Z4583,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1753,(R Z5423 u93 93),Z1753,Z1753⟩,⟨Z2602,Z6228,Z2602,Z2602⟩,⟨Z3649,(R Z7765 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4066 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,Z4962,Z1023,Z1023⟩,⟨(R u40 Z2048 40),(R Z5560 u93 93),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u115 Z2852 115),(R Z6754 u28 28),(R u115 Z2852 115),(R u115 Z2852 115)⟩⟩,⟨⟨(R u71 Z321 71),Z4240,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1203,(R Z5071 u84 84),Z1203,Z1203⟩,⟨Z2256,Z5683,Z2256,Z2256⟩,⟨(R (R Z3093 u28 28) u64 64),Z6979,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z538,Z4423,Z538,Z538⟩,⟨(R u62 Z1509 62),Z5220,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u63 Z2411 63),Z5857,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3427,(R Z7491 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z742 71),Z4627,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u40 Z1823 40),Z5445,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u115 (R Z2664 u99 99) 115),Z6352,(R u115 (R Z2664 u99 99) 115),(R u115 (R Z2664 u99 99) 115)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4122 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,Z4983,Z1079,Z1079⟩,⟨(R u121 Z2123 121),Z5590,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2900 u64 64),Z6814,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4334,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1234 u84 84),(R (R Z5111 u84 84) u93 93),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u76 Z2284 76),Z5758,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u62 Z3193 62),(R Z7100 u99 99),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z4456,(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R u80 Z1649 80),Z5241,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2453 u127 127),Z6008,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3505,(R Z7593 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u80 Z808 80),Z4668,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R (R Z1865 u99 99) u104 104),Z5478,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R u115 Z2697 115),(R Z6453 u28 28),(R u115 Z2697 115),(R u115 Z2697 115)⟩,Z3778⟩⟩,⟨⟨⟨Z164,(R Z4155 u84 84),Z164,Z164⟩,⟨Z1114,Z5015,Z1114,Z1114⟩,⟨Z2169,Z5621,Z2169,Z2169⟩,⟨(R u57 Z2945 57),(R Z6847 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4363,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5136 u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2334,Z5786,Z2334,Z2334⟩,⟨(R u126 Z3305 126),(R (R Z7250 u28 28) u99 99),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z626,Z4502,Z626,Z626⟩,⟨Z1712,Z5286,Z1712,Z1712⟩,⟨(R u121 Z2541 121),Z6104,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3609,(R Z7705 u99 99),Z3609,Z3609⟩⟩,⟨⟨Z864,Z4724,Z864,Z864⟩,⟨(R u102 Z1903 102),Z5506,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R Z2743 u61 61),(R Z6553 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z971,Z4931,Z971,Z971⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5544 u93 93),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z6724 u99 99),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u102 Z288 102),Z4204,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u71 Z1167 71),Z5044,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2239 u99 99),Z5666,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u57 Z3022 57),Z6926,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4399 u93 93),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1427,(R Z5187 u84 84),Z1427,Z1427⟩,⟨(R u126 (R u102 Z2388 102) 126),Z5824,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3380,Z7341,Z3380,Z3380⟩⟩,⟨⟨(R u80 Z693 80),Z4594,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u102 Z1757 102),(R Z5428 u93 93),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2611 u122 122),Z6245,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3665,(R Z7801 u99 99),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4071,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1044,(R Z4967 u93 93),Z1044,Z1044⟩,⟨(R u40 (R Z2054 u38 38) 40),(R Z5566 u93 93),(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,⟨(R u115 Z2858 115),Z6761,(R u115 Z2858 115),(R u115 Z2858 115)⟩⟩,⟨⟨(R u71 Z326 71),Z4247,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1210,(R Z5092 u84 84),Z1210,Z1210⟩,⟨Z2271,Z5690,Z2271,Z2271⟩,⟨Z3104,Z6989,Z3104,Z3104⟩⟩,⟨⟨(R u76 Z576 76),Z4432,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u62 Z1520 62),(R Z5226 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u63 Z2420 63),Z5890,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3446,Z7510,Z3446,Z3446⟩⟩,⟨⟨(R u80 Z787 80),Z4640,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1828,Z5450,Z1828,Z1828⟩,⟨Z2678,(R Z6376 u99 99),Z2678,Z2678⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4132 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1086,Z4989,Z1086,Z1086⟩,⟨Z2131,Z5595,Z2131,Z2131⟩,⟨Z2917,Z6823,Z2917,Z2917⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4342,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u57 Z1253 57),(R Z5117 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u76 Z2288 76),Z5764,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3198 126),(R Z7133 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z596 76),Z4462,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1654 u94 94) u95 95),Z5254,(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R u40 Z2459 40),Z6028,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3524,(R Z7614 u99 99),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z823 1),Z4682,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1869 u99 99) u104 104),Z5484,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2704,Z6472,Z2704,Z2704⟩,Z3801⟩⟩,⟨⟨⟨Z194,(R Z4167 u84 84),Z194,Z194⟩,⟨(R Z1126 u94 94),Z5021,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2183 u122 122),Z5628,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z2954 121),Z6860,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4371 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u31 Z1352 31),(R Z5154 u84 84),(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨Z2344,Z5793,Z2344,Z2344⟩,⟨Z3319,(R Z7265 u99 99),Z3319,Z3319⟩⟩,⟨⟨Z647,Z4553,Z647,Z647⟩,⟨(R Z1734 u38 38),Z5295,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 (R u115 Z2548 115) 121),(R Z6144 u99 99),(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,⟨Z3615,(R (R Z7741 u28 28) u99 99),Z3615,Z3615⟩⟩,⟨⟨(R u90 Z895 90),(R Z4908 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1923,(R Z5513 u93 93),Z1923,Z1923⟩,⟨Z2757,Z6616,Z2757,Z2757⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3923,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z977,(R Z4952 u93 93),Z977,Z977⟩,⟨(R u7 Z1995 7),(R Z5549 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2813 126),(R Z6738 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u102 Z293 102),Z4219,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1187,Z5054,Z1187,Z1187⟩,⟨Z2243,Z5672,Z2243,Z2243⟩,⟨(R u121 (R u115 Z3046 115) 121),Z6957,(R u121 (R u115 Z3046 115) 121),(R u121 (R u115 Z3046 115) 121)⟩⟩,⟨⟨Z493,(R Z4409 u93 93),Z493,Z493⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5210,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z5833,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3386,Z7350,Z3386,Z3386⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4608,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R Z1788 u51 51),Z5434,(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R u115 Z2646 115),Z6264,(R u115 Z2646 115),(R u115 Z2646 115)⟩,⟨Z3689,Z7849,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4084,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1056,(R Z4972 u93 93),Z1056,Z1056⟩,⟨(R u57 Z2089 57),(R Z5573 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2878,Z6775,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z330 71),(R Z4316 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1223,(R Z5096 u84 84),Z1223,Z1223⟩,⟨(R u76 Z2275 76),Z5696,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3119 u122 122),(R Z6997 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u76 Z580 76),Z4439,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u63 (R u31 Z1560 31) 63),(R Z5231 u93 93),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨Z2432,Z5968,Z2432,Z2432⟩,⟨Z3454,(R (R Z7524 u28 28) u99 99),Z3454,Z3454⟩⟩,⟨⟨(R u80 Z794 80),Z4650,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1833,Z5465,Z1833,Z1833⟩,⟨Z2682,Z6404,Z2682,Z2682⟩,Z3741⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4137 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1098,Z4995,Z1098,Z1098⟩,⟨Z2151,Z5610,Z2151,Z2151⟩,⟨(R Z2927 u104 104),(R Z6832 u99 99),(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4348,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5124 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2306,Z5770,Z2306,Z2306⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7184,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z605,Z4478,Z605,Z605⟩,⟨(R u1 Z1669 1),Z5270,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u80 Z2490 80),Z6052,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3533,Z7641,Z3533,Z3533⟩⟩,⟨⟨(R u65 Z845 65),Z4688,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1888,Z5490,Z1888,Z1888⟩,⟨Z2719,Z6492,Z2719,Z2719⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4176 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),Z5026,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2188 u122 122),Z5634,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 Z2958 121),(R Z6866 u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z458,(R Z4382 u93 93),Z458,Z458⟩,⟨Z1375,(R Z5159 u84 84),Z1375,Z1375⟩,⟨Z2348,Z5799,Z2348,Z2348⟩,⟨Z3326,Z7287,Z3326,Z3326⟩⟩,⟨⟨Z652,Z4562,Z652,Z652⟩,⟨Z1741,Z5301,Z1741,Z1741⟩,⟨Z2566,Z6172,Z2566,Z2566⟩,⟨Z3619,(R (R Z7751 u28 28) u99 99),Z3619,Z3619⟩⟩,⟨⟨(R u90 Z908 90),(R Z4914 u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u102 Z1968 102),(R Z5518 u93 93),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2767,(R Z6640 u99 99),Z2767,Z2767⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30989 ok30989)
