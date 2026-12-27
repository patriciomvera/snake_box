import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s12194 : Store4 := (node (node (node (node (node (lf 1204357) (lf 516151) (lf 3227925) (lf 1204357)) (node (lf 14027202705) (lf 1663051) (lf 1638472) (lf 14027202705)) (node (lf 981886983952621714) (lf 48384015122454) (lf 891813890416492552) (lf 981886983952621714)) (node (lf 102266259734690) (lf 9076870067985174806694) (lf 855785096081817648) (lf 102266259734690))) (node (node (lf 11074183301) (lf 1728707) (lf 102265050841116) (lf 11074183301)) (node (lf 86321931657363) (lf 1679437) (lf 1884262) (lf 86321931657363)) (node (lf 6375858207) (lf 122610245066955) (lf 972878683977744396) (lf 6375858207)) (node (lf 4228243495) (lf 7315742765) (lf 972888582535184458) (lf 4228243495))) (node (node (lf 112710479126669) (lf 14295834757) (lf 8043735265026314502172) (lf 112710479126669)) (node (lf 48930482233365) (lf 14966972619) (lf 128655343566906) (lf 48930482233365)) (node (lf 11208532131) (lf 778271) (lf 8781623044573571514400) (lf 11208532131)) (node (lf 3959873587) (lf 1958097) (lf 3959873587) (lf 3959873587))) (node (node (lf 1140957193) (lf 1035941177416278210) (lf 116559775957036) (lf 1140957193)) (node (lf 1269787) (lf 745555) (lf 828744803935240200) (lf 1269787)) (node (lf 127005875298467) (lf 15772442787) (lf 1044953871812329508) (lf 127005875298467)) (node (lf 9076626847213796245654) (lf 16577781943) (lf 9076626847213796245654) (lf 9076626847213796245654)))) (node (node (node (lf 1597587) (lf 105015844192414) (lf 3162443) (lf 1597587)) (node (lf 10134659219) (lf 129206509478091) (lf 125358016593996) (lf 10134659219)) (node (lf 15944730714125) (lf 729161) (lf 127555697967112) (lf 15944730714125)) (node (lf 128655344124066) (lf 128108541542600) (lf 7969849220534656024624) (lf 128655344124066))) (node (node (lf 110511187435657) (lf 15235342531) (lf 119857237147676) (lf 110511187435657)) (node (lf 117108525703317) (lf 486439342458880012) (lf 7379535399074901999670) (lf 117108525703317)) (node (lf 14966595743) (lf 122060489244826) (lf 8781623033578455236620) (lf 14966595743)) (node (lf 12819243183) (lf 1957999) (lf 127557845844056) (lf 12819243183))) (node (node (lf 112711552966797) (lf 15369609349) (lf 128653330300956) (lf 112711552966797)) (node (lf 119307817394327) (lf 16040845519) (lf 116561923440716) (lf 119307817394327)) (node (lf 1368227) (lf 14966964382) (lf 1044926384021225508) (lf 1368227)) (node (lf 12282388627) (lf 15638077617) (lf 12282388627) (lf 12282388627))) (node (node (lf 3288473609) (lf 44535120453641) (lf 8486484153190006341676) (lf 3288473609)) (node (lf 102815008792731) (lf 14698569923) (lf 7305649318299359805448) (lf 102815008792731)) (node (lf 3288653861) (lf 15638241445) (lf 7969786164642314584102) (lf 3288653861)) (node (lf 12416630936) (lf 7449862207) (lf 12416630936) (lf 12416630936)))) (node (node (node (lf 872488965) (lf 4228259873) (lf 3187075) (lf 872488965)) (node (lf 10403111059) (lf 120410416439491) (lf 125358553464916) (lf 10403111059)) (node (lf 720662262378037388) (lf 14564360392) (lf 1044943974328483848) (lf 720662262378037388)) (node (lf 59926672416781) (lf 59380809351242) (lf 8781623053369664536624) (lf 59926672416781))) (node (node (lf 109961364447364) (lf 15369576643) (lf 128653330300956) (lf 109961364447364)) (node (lf 10256632915856673923090) (lf 114362968260748) (lf 8486340043499488362550) (lf 10256632915856673923090)) (node (lf 14966579351) (lf 6241869901) (lf 972878684648833046) (lf 14966579351)) (node (lf 1958063) (lf 16040943847) (lf 1044949476047454278) (lf 1958063))) (node (node (lf 1216014783430770704) (lf 1026932878649868420) (lf 125355869110316) (lf 1216014783430770704)) (node (lf 101715094446217) (lf 14027448521) (lf 128656551526476) (lf 101715094446217)) (node (lf 6778363941) (lf 15504023779) (lf 1044931881579446308) (lf 6778363941)) (node (lf 1499191) (lf 6577340466) (lf 1499191) (lf 1499191))) (node (node (lf 10805715085) (lf 14564270279) (lf 112162400469046) (lf 10805715085)) (node (lf 120409073885339) (lf 50583441154130) (lf 7305658325498614562824) (lf 120409073885339)) (node (lf 11745468579) (lf 56631426072614) (lf 999900283486847014) (lf 11745468579)) (node (lf 4161232922) (lf 3187075) (lf 4161232922) (lf 4161232922)))) (node (node (node (lf 11074084997) (lf 1597507) (lf 94568469331996) (lf 11074084997)) (node (lf 7748434236364146507923) (lf 1053955576194228418) (lf 125358956118106) (lf 7748434236364146507923)) (node (lf 87971467526284) (lf 52233044189259) (lf 7969732107153134878732) (lf 87971467526284)) (node (lf 11879686309) (lf 15772442827) (lf 1071961177267748926) (lf 11879686309))) (node (node (lf 9887797121270329483268) (lf 14295867593) (lf 109961632350236) (lf 9887797121270329483268)) (node (lf 1253401) (lf 14027448523) (lf 112162668904506) (lf 1253401)) (node (lf 88521223381137) (lf 6241755165) (lf 1044926383752790048) (lf 88521223381137)) (node (lf 11879702701) (lf 16040911023) (lf 1044953874765119568) (lf 11879702701))) (node (node (lf 1433759) (lf 1630279) (lf 8043618180232095678508) (lf 1433759)) (node (lf 7969714099905612644488) (lf 941365585509941392) (lf 126458467762266) (lf 7969714099905612644488)) (node (lf 125355869642914) (lf 15772475619) (lf 127555698196516) (lf 125355869642914)) (node (lf 135802102669479) (lf 1859795) (lf 135802102669479) (lf 135802102669479))) (node (node (lf 11879456905) (lf 14027399305) (lf 125356808634426) (lf 11879456905)) (node (lf 837756402579759250) (lf 14295916693) (lf 7305703361494888349704) (lf 837756402579759250)) (node (lf 15772000419) (lf 9076870068535266394278) (lf 1044939578295173158) (lf 15772000419)) (node (lf 104466155454618) (lf 3244301) (lf 104466155454618) (lf 104466155454618))))) (node (node (node (node (lf 1335429) (lf 4228341815) (lf 3277079) (lf 1335429)) (node (lf 7674638256168252833928) (lf 58829979623499) (lf 116561923440716) (lf 7674638256168252833928)) (node (lf 1286173) (lf 1777753) (lf 936849886690279432) (lf 1286173)) (node (lf 128654538801314) (lf 15638257893) (lf 972878686393663536) (lf 128654538801314))) (node (node (lf 1220741) (lf 1859779) (lf 109961632350236) (lf 1220741)) (node (lf 117108257235091) (lf 44535388921869) (lf 1917034) (lf 117108257235091)) (node (lf 10805829787) (lf 122610245066907) (lf 127555697999884) (lf 10805829787)) (node (lf 7449468967) (lf 7315693645) (lf 127556906319946) (lf 7449468967))) (node (node (lf 112711552868493) (lf 15369576581) (lf 116558702215196) (lf 112711552868493)) (node (lf 48930482233353) (lf 16040714443) (lf 112163608428616) (lf 48930482233353)) (node (lf 1351843) (lf 14967062734) (lf 828753601907441700) (lf 1351843)) (node (lf 3959840787) (lf 1958065) (lf 3959840787) (lf 3959840787))) (node (node (lf 2214731789) (lf 126457260597442) (lf 8412670155297269645356) (lf 2214731789)) (node (lf 50031738724379) (lf 14698586323) (lf 828750301493461000) (lf 50031738724379)) (node (lf 100067236438178) (lf 1876069) (lf 8781623046772594769956) (lf 100067236438178)) (node (lf 9076653869361651826838) (lf 16577773750) (lf 9076653869361651826838) (lf 9076653869361651826838)))) (node (node (node (lf 1597603) (lf 105015844126878) (lf 3178833) (lf 1597603)) (node (lf 10403094675) (lf 120410282221763) (lf 126457528238156) (lf 10403094675)) (node (lf 18143888187405) (lf 729113) (lf 7969849198544423469064) (lf 18143888187405)) (node (lf 1417261) (lf 1925227) (lf 1044939578966261808) (lf 1417261))) (node (node (lf 83572548509828) (lf 14161633475) (lf 1277980) (lf 83572548509828)) (node (lf 117108257235077) (lf 14027432139) (lf 7527109351664846848054) (lf 117108257235077)) (node (lf 12819095707) (lf 122060489179290) (lf 1044926382947483668) (lf 12819095707)) (node (lf 16040468655) (lf 7449960551) (lf 1071975470918910040) (lf 16040468655))) (node (node (lf 774704907479523460) (lf 15369674885) (lf 8634103132980131954716) (lf 774704907479523460)) (node (lf 88520954912905) (lf 8781650092566125297862) (lf 119860458373196) (lf 88520954912905)) (node (lf 1466531) (lf 1859683) (lf 828759099465662500) (lf 1466531)) (node (lf 12550824099) (lf 1712305) (lf 12550824099) (lf 12550824099))) (node (node (lf 5435957257) (lf 48933166964745) (lf 8634058105779951190060) (lf 5435957257)) (node (lf 120407194837147) (lf 14698569875) (lf 7969732104954111623176) (lf 120407194837147)) (node (lf 2617548809) (lf 127558718603428) (lf 1044931881713664038) (lf 2617548809)) (node (lf 1515672) (lf 901214) (lf 1515672) (lf 1515672)))) (node (node (node (lf 1409392645) (lf 507952) (lf 109961363914776) (lf 1409392645)) (node (lf 12013723795) (lf 129207314800843) (lf 126458065109076) (lf 12013723795)) (node (lf 87971467575444) (lf 14564360344) (lf 1044949471886704648) (lf 87971467575444)) (node (lf 59376849494052) (lf 60480320979018) (lf 936853188446388286) (lf 59376849494052))) (node (node (lf 1155085) (lf 14295867587) (lf 6863008536317934354460) (lf 1155085)) (node (lf 100615582834835) (lf 5436465227) (lf 8633913996089433210934) (lf 100615582834835)) (node (lf 14966841503) (lf 6241869853) (lf 1044953870872805398) (lf 14966841503)) (node (lf 16040583343) (lf 16040943823) (lf 1044953874094030918) (lf 16040583343))) (node (node (lf 1302673) (lf 1026937276696379524) (lf 126455380754476) (lf 1302673)) (node (lf 119309428007061) (lf 14027432137) (lf 119860995244116) (lf 119309428007061)) (node (lf 125905692565667) (lf 15772459235) (lf 855785095276511268) (lf 125905692565667)) (node (lf 30239992635415) (lf 2023651) (lf 30239992635415) (lf 30239992635415))) (node (node (lf 11879456909) (lf 15638012103) (lf 1490998) (lf 11879456909)) (node (lf 120407194820755) (lf 414379549934632980) (lf 7969741112153366380552) (lf 120407194820755)) (node (lf 12550791341) (lf 135805726957799) (lf 127555698212902) (lf 12550791341)) (node (lf 12819325107) (lf 3350935) (lf 12819325107) (lf 12819325107)))) (node (node (node (lf 1122437) (lf 5033746499) (lf 8412490002516081475612) (lf 1122437)) (node (lf 1220629) (lf 1053962173398221003) (lf 126458467762266) (lf 1220629)) (node (lf 6375612447) (lf 52233044189211) (lf 1044926382410612748) (lf 6375612447)) (node (lf 11879686285) (lf 130857656139978) (lf 936857586492899398) (lf 11879686285))) (node (node (lf 9887797121271134814221) (lf 15369609417) (lf 7822338307344378200092) (lf 9887797121271134814221)) (node (lf 18143619768329) (lf 14027448519) (lf 116560715481146) (lf 18143619768329)) (node (lf 88521290514584) (lf 1826911) (lf 1044931881311010848) (lf 88521290514584)) (node (lf 11879686289) (lf 1076488969238724782) (lf 1044957173836922968) (lf 11879686289))) (node (node (lf 1695903) (lf 6912811079) (lf 102266124582956) (lf 1695903)) (node (lf 7969822190145161576596) (lf 1728595) (lf 128657491050586) (lf 7969822190145161576596)) (node (lf 125355399856260) (lf 15504007363) (lf 1071957877390688292) (lf 125355399856260)) (node (lf 135802102669463) (lf 1859763) (lf 135802102669463) (lf 135802102669463))) (node (node (lf 14026940553) (lf 15638143177) (lf 128655343566906) (lf 14026940553)) (node (lf 981871590655615122) (lf 14564368533) (lf 7969786148149640167432) (lf 981871590655615122)) (node (lf 15772115117) (lf 8781695141208057757862) (lf 8191327237512327004198) (lf 15772115117)) (node (lf 1564735) (lf 3162383) (lf 1564735) (lf 1564735))))) (node (node (node (node (lf 1597573) (lf 105015911309471) (lf 3277083) (lf 1597573)) (node (lf 1204243) (lf 12175328513094859710530) (lf 119860458373196) (lf 1204243)) (node (lf 18143888236565) (lf 5973385289) (lf 972878683709308936) (lf 18143888236565)) (node (lf 128655344124076) (lf 15638257865) (lf 127555698294832) (lf 128655344124076))) (node (node (lf 1351813) (lf 13624729795) (lf 112160655638556) (lf 1351813)) (node (lf 117108525670547) (lf 59928820162573) (lf 126459138850916) (lf 117108525670547)) (node (lf 10805829783) (lf 122610245001371) (lf 8191327223218675843084) (lf 10805829783)) (node (lf 1450159) (lf 7315693613) (lf 972891881070067792) (lf 1450159))) (node (node (lf 95118293049477) (lf 15369674957) (lf 119857237147676) (lf 95118293049477)) (node (lf 88520954929301) (lf 14966972615) (lf 116561655005256) (lf 88520954929301)) (node (lf 12013838499) (lf 14967062686) (lf 7305658340891777351716) (lf 12013838499)) (node (lf 12550856883) (lf 1908945) (lf 12550856883) (lf 12550856883))) (node (node (lf 3288473613) (lf 126457663258823) (lf 8634031084182186917932) (lf 3288473613)) (node (lf 10404368998033204142098) (lf 14295916739) (lf 1044923083607244808) (lf 10404368998033204142098)) (node (lf 126455515504802) (lf 7248584802) (lf 828759099599880230) (lf 126455515504802)) (node (lf 9076653868811560468630) (lf 893021) (lf 9076653868811560468630) (lf 9076653868811560468630)))) (node (node (node (lf 106663500726404) (lf 105015575691422) (lf 3285391) (lf 106663500726404)) (node (lf 12013707411) (lf 129206375243971) (lf 128656551526476) (lf 12013707411)) (node (lf 88521223397517) (lf 5973385289) (lf 1044939576281907208) (lf 88521223397517)) (node (lf 26941055082509) (lf 60480388161634) (lf 8191327243009885143088) (lf 26941055082509))) (node (node (lf 900803498022609028) (lf 15235375299) (lf 125354795368476) (lf 900803498022609028)) (node (lf 117108525670533) (lf 13758980237) (lf 7822257256844736544822) (lf 117108525670533)) (node (lf 14966579355) (lf 120410617757850) (lf 1044931880505704468) (lf 14966579355)) (node (lf 1433767) (lf 7449927759) (lf 8191327250706466537534) (lf 1433767))) (node (node (lf 918820095555379332) (lf 1026937276964864194) (lf 112161729380396) (lf 918820095555379332)) (node (lf 101715631349909) (lf 12396576851988690042896) (lf 125358016593996) (lf 101715631349909)) (node (lf 1859747) (lf 7181475939) (lf 7305703376888051138596) (lf 1859747)) (node (lf 12550824083) (lf 130857454665904) (lf 12550824083) (lf 12550824083))) (node (node (lf 3288604689) (lf 48933703852041) (lf 125355869110316) (lf 3288604689)) (node (lf 102814874558611) (lf 981901281160872082) (lf 1044925282630533128) (lf 102814874558611)) (node (lf 3288653833) (lf 61029808136231) (lf 855785095410728998) (lf 3288653833)) (node (lf 4161232946) (lf 901182) (lf 4161232946) (lf 4161232946)))) (node (node (node (lf 9463472261) (lf 507936) (lf 116558433779736) (lf 9463472261)) (node (lf 12013756563) (lf 129207314768067) (lf 128657088397396) (lf 12013756563)) (node (lf 87971467575436) (lf 14564262040) (lf 1044953869933281288) (lf 87971467575436)) (node (lf 59376849494028) (lf 16040943843) (lf 972881985465417790) (lf 59376849494028))) (node (node (lf 42334217805837) (lf 15369609411) (lf 7527091322972686172188) (lf 42334217805837)) (node (lf 100615985504407) (lf 7449747535) (lf 7822338321638029361206) (lf 100615985504407)) (node (lf 1318945) (lf 6241820749) (lf 855785094605422618) (lf 1318945)) (node (lf 401455) (lf 16040943791) (lf 8781650087062056714310) (lf 401455))) (node (node (lf 1433745) (lf 1026937276964814980) (lf 128654404042796) (lf 1433745)) (node (lf 119309428072601) (lf 14027432081) (lf 128657088397396) (lf 119309428072601)) (node (lf 125905692565637) (lf 15369789635) (lf 972878685588357156) (lf 125905692565637)) (node (lf 101717107957927) (lf 2023635) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 14026940557) (lf 13490512009) (lf 112162668904506) (lf 14026940557)) (node (lf 120409073901723) (lf 50583239802900) (lf 1044926382142177288) (lf 120409073901723)) (node (lf 15772016813) (lf 135805324288167) (lf 1071957877524906022) (lf 15772016813)) (node (lf 12819325083) (lf 3227913) (lf 12819325083) (lf 12819325083)))) (node (node (node (lf 11074117765) (lf 1630403) (lf 8633850931400998748188) (lf 11074117765)) (node (lf 10182728842672787832836) (lf 1053962173263995074) (lf 128657491050586) (lf 10182728842672787832836)) (node (lf 4228112411) (lf 423388948615282762) (lf 1044931879968833548) (lf 4228112411)) (node (lf 11611185293) (lf 7315742821) (lf 972886383511928902) (lf 11611185293))) (node (node (lf 112709673787525) (lf 13758963845) (lf 8043699236229295472668) (lf 112709673787525)) (node (lf 48930482233367) (lf 14966989007) (lf 119859250413626) (lf 48930482233367)) (node (lf 88521290481808) (lf 778331) (lf 972878685319921696) (lf 88521290481808)) (node (lf 97318457409680) (lf 1958121) (lf 1071984269159415896) (lf 97318457409680))) (node (node (lf 1695919) (lf 12027736546106405347394) (lf 8486340038001930223660) (lf 1695919)) (node (lf 7969822190145161576584) (lf 696403) (lf 1044912088490803208) (lf 7969822190145161576584)) (node (lf 125355869642884) (lf 15504007331) (lf 7969849213937586257956) (lf 125355869642884)) (node (lf 7010591510958326464662) (lf 1728691) (lf 7010591510958326464662) (lf 7010591510958326464662))) (node (node (lf 11879587985) (lf 14564270217) (lf 112163608428616) (lf 11879587985)) (node (lf 981886983952629915) (lf 118761551708308) (lf 1044931879700398088) (lf 981886983952629915)) (node (lf 15772115119) (lf 9076843046387410583718) (lf 1044953871946547238) (lf 15772115119)) (node (lf 4228341815) (lf 3260687) (lf 4228341815) (lf 4228341815))))) (node (node (node (node (lf 1335443) (lf 105015844192430) (lf 3342663) (lf 1335443)) (node (lf 1812111379) (lf 120410416455883) (lf 1671244) (lf 1812111379)) (node (lf 51129505521691) (lf 729173) (lf 999900281473581064) (lf 51129505521691)) (node (lf 128655344107682) (lf 15638241481) (lf 1071957878195994672) (lf 128655344107682))) (node (node (lf 9740205143287027277828) (lf 14161600707) (lf 116558702215196) (lf 9740205143287027277828)) (node (lf 86321931657349) (lf 486439342660231242) (lf 128658162139236) (lf 86321931657349)) (node (lf 12819112095) (lf 122060489244874) (lf 1044953870201716748) (lf 12819112095)) (node (lf 11879702695) (lf 7315497005) (lf 127557308973136) (lf 11879702695))) (node (node (lf 112711552835717) (lf 14295867525) (lf 126454307012636) (lf 112711552835717)) (node (lf 101715631349911) (lf 16040714439) (lf 8043735291414593568844) (lf 101715631349911)) (node (lf 15235063971) (lf 122610177917086) (lf 7969741127546529169444) (lf 15235063971)) (node (lf 12282388643) (lf 1908913) (lf 12282388643) (lf 12282388643))) (node (node (lf 5435957261) (lf 48933703852103) (lf 119858310889516) (lf 5435957261)) (node (lf 87421711769747) (lf 14295916691) (lf 828752500516749320) (lf 87421711769747)) (node (lf 126456052375714) (lf 59380406698020) (lf 7305703377987562766374) (lf 126456052375714)) (node (lf 1515702) (lf 884828) (lf 1515702) (lf 1515702)))) (node (node (node (lf 1089541) (lf 860289795624386718) (lf 3252619) (lf 1089541)) (node (lf 14161191059) (lf 129207314784459) (lf 1736788) (lf 14161191059)) (node (lf 86322065875085) (lf 119311307448473) (lf 8191246156226359771144) (lf 86322065875085)) (node (lf 59926672416805) (lf 60480388161610) (lf 1044953872617635888) (lf 59926672416805))) (node (node (lf 109960827576452) (lf 13758963907) (lf 126454307012636) (lf 109960827576452)) (node (lf 954846693886673028) (lf 14027432077) (lf 102266795671606) (lf 954846693886673028)) (node (lf 12819095703) (lf 6241869909) (lf 828750302432985110) (lf 12819095703)) (node (lf 1564847) (lf 7449927727) (lf 1044953873557159998) (lf 1564847))) (node (node (lf 918828891648401540) (lf 954875284611940484) (lf 1409068) (lf 918828891648401540)) (node (lf 119307817394325) (lf 14027448525) (lf 126457528238156) (lf 119307817394325)) (node (lf 1351717) (lf 7181492323) (lf 7969786163542802956324) (lf 1351717)) (node (lf 837769598262853778) (lf 679987) (lf 837769598262853778) (lf 837769598262853778))) (node (node (lf 9731940489) (lf 14027399367) (lf 128654404042796) (lf 9731940489)) (node (lf 120407060603027) (lf 1744981) (lf 828753600028393480) (lf 120407060603027)) (node (lf 3288637449) (lf 60480052543558) (lf 972878685722574886) (lf 3288637449)) (node (lf 34088820293658) (lf 770110) (lf 34088820293658) (lf 34088820293658)))) (node (node (node (lf 10000343173) (lf 393248) (lf 119856968712216) (lf 10000343173)) (node (lf 14161240211) (lf 981897982156300482) (lf 1785946) (lf 14161240211)) (node (lf 86321998758028) (lf 119311240331416) (lf 8781623031379431981064) (lf 86321998758028)) (node (lf 59376648093708) (lf 16040943819) (lf 999903583229689918) (lf 59376648093708))) (node (node (lf 9887652997286160605188) (lf 15369674947) (lf 7822239228152575868956) (lf 9887652997286160605188)) (node (lf 86871620378770) (lf 5302214727) (lf 109963645616186) (lf 86871620378770)) (node (lf 88521357631641) (lf 6241820701) (lf 972878684917268506) (lf 88521357631641)) (node (lf 401453) (lf 16040911055) (lf 1044953874362466378) (lf 401453))) (node (node (lf 1695889) (lf 1026937276964864132) (lf 6863008545114027376684) (lf 1695889)) (node (lf 6789122479188201341064) (lf 14027399313) (lf 8634103163766457532500) (lf 6789122479188201341064)) (node (lf 94569074278532) (lf 15369789603) (lf 999900283352629284) (lf 94569074278532)) (node (lf 135802505339063) (lf 2023603) (lf 135802505339063) (lf 135802505339063))) (node (node (lf 10805715081) (lf 14564335817) (lf 1523770) (lf 10805715081)) (node (lf 120409073868947) (lf 14564368595) (lf 828759097586614280) (lf 120409073868947)) (node (lf 12550774947) (lf 9076870068535266394310) (lf 7969849215037097885734) (lf 12550774947)) (node (lf 12550824091) (lf 3178765) (lf 12550824091) (lf 12550824091)))) (node (node (node (lf 1155205) (lf 1663171) (lf 100066027552796) (lf 1155205)) (node (lf 83418980732527781374738436) (lf 1053962173398212802) (lf 1867876) (lf 83418980732527781374738436)) (node (lf 6375596059) (lf 414381199000682522) (lf 855785093665898508) (lf 6375596059)) (node (lf 96768634421388) (lf 7315742797) (lf 127556637884486) (lf 96768634421388))) (node (node (lf 95118293082253) (lf 15369674953) (lf 112160655638556) (lf 95118293082253)) (node (lf 48929945346057) (lf 13893198023) (lf 126456320278586) (lf 48929945346057)) (node (lf 88521156264080) (lf 778319) (lf 8191327234213792120864) (lf 88521156264080)) (node (lf 1466419) (lf 16040927441) (lf 1466419) (lf 1466419))) (node (node (lf 113261375897744) (lf 113263121064130) (lf 112161729380396) (lf 113261375897744)) (node (lf 7969822190145161560200) (lf 6107603027) (lf 1044916486537379848) (lf 7969822190145161560200)) (node (lf 6912663591) (lf 15772442819) (lf 8191327236412815376420) (lf 6912663591)) (node (lf 9076653869361651925158) (lf 135255098540210) (lf 9076653869361651925158) (lf 9076653869361651925158))) (node (node (lf 14027071633) (lf 15638012041) (lf 116561655005256) (lf 14027071633)) (node (lf 981886983818403986) (lf 6375923735) (lf 855785093397463048) (lf 981886983818403986)) (node (lf 15772115107) (lf 9076870068535266164902) (lf 8781623047872106397734) (lf 15772115107)) (node (lf 516155) (lf 3326223) (lf 516155) (lf 516155))))))
set_option maxRecDepth 524288 in
private def p12194 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x91c00643938256082a186c48f092a11e4308804909b60a041c9825d093e194c1c38481061a19621c9c2810bae0e4c32944db80920a0426d83070cb119861b4819e8cb30b7c32c465f84020fb232ec13700bd196e09c80ae8cb30bcc18f809b01c2045a32bc049046a092414f800d00ae016c0768117022a028409e46178502185a2ebc49d0937097424c43d1869e0f4223cc611092a11e424d81890016053414f82cf0bad194e23d818909370174329439387060e4c24d447b829a050c1b544798502124423d825d08f2126432b842c88f711ec24e84310caf038c18f45b5867a16d232ac16306f516d612d85b48c9b0d3c1c84611892a195416182cf0c9a032c14081990c2e08ec1e3836b06a21874247831109420c1c308464d82ee0ab4326819f004a056a32ac4950ca7087c14f465180b204f231dc25d093d180602480f102ee180408a8329011e0f7431d860d03f1033610680cd03c10dbe12d836e892b1254328832907b2194a1c9c34f07560e4a329c2810c2e0aac2ebc2ad0bad1946194817705d6128c145828104ba0034124849e8c77010c31d464f8246017a24ac0e1055a12543018476892b05dc07b8287051612522ebc5d70c9a18541e3836a8c9b067c1b483cc8baf0f0c0d885d7033d192e0d883cc8c9305240d68188892b125431dc00d004a06ec0cf4625875612fa30bc49f04ba128a24ac17301ea017a248c491092a09761ce836080d701ac12e45d1873a188a01bc1a90c2d009e0098036802300440134545825a1512092c0730c7502de09280b687f708041f741e38266078a037c06f07f5005600a862481f704b407d4395872a1742173c1ad05cd18fe31f8645009d191e10f829885370a6c14c800b045617bc0c3464580060014321c18300ba0a62320c0f1065518fe02a80570306002c14c463d859206c402f45b181e20ad2289c35306d510f6197843c89fb0c1c16e8300887b0cdc19a843c86ef0f841a8837680ef13f428980770a2913f62d884fc856b0b8c194403980ce0ad401c45cf87be088c1ae800c8a9b05242e744fb89f605b42a645458582151203ec07d027918ee0cd8639803e012a31bc32f05be0bc231ac3b106f50bb617683de8c67035c18a431b863603922cdc349064d15360b5854c84db09b42cd45b184d609a42dc44fd8b6209b42d944f5869a0e741b3437f89fa13d21bdc37f07a60dea2b3c28f07351516192834687f307fc1f7409f87f2027a27dc54502de159a270c16902d613ea05ec505017a138227ec16909f918c60cc81bc8c5f05b40b5854a87330e5c1cc83768c5b0624315c1c503f114ee16382608a7314ec0b685388c53015c02a83ba8c4f0ab4062c21f052d02de06280b68c4b01bc0174623869a0d92306c1270c19181e1b580250c0d188611882430019187e0af85728c3b06b40a481648c37007c0274619829605341ef461780fa049c02f4615834a0664309c143030118462de857d06da16ca307c021015d18360d7805e86b70d6c305c3e107bd095e15f822504c10936126800504ad182600f82ad0c0f087c127460585c60bf2301c1ff03e1180602485ff81e2045a2fec28f064e0e6c1d4833b07d517ee1ec836b004a088412745f981e217de147832c8beb0cec19445f386a60e6a2f8c28f064d17be07883288bdb0d5c00645eb835e082a2f4c35706aa00322f3c2e3064d17961ea83268bbb06e42ee431f865e0c7a2e1c1fb0429034e069811286c30d341c8431f85be0c7a107c1af03ea083a1afc00102ad00de085803686470d641cd40fb864603ea03cc07901fb006c2e1409781f203f404b8326857b0d841af4229857a0d22113c229044e0f7a2f1c223049d17860a1815a8b8f017416c44018766017a04ec037013a0fe620083f888230aec16c440f80160942132c2c704c906ce0d9820a855f01d4157804e8447088c11083de83c706cc106407f80fe0b620eec1dd07ae078a12ec2b704b901de13680768803103c2004409882210222e2c2250b8d006600c85c486bf0d7c00645df82520d22219c0b30131100e0d883ba87fb006401743fb802a0e14017405187fa014201cc40300710fce1008432859b014416683fa84bb0fcc12e45dd8376017a12ec2b3043609a412e44038806014200ec01d033a01860a18156805b03340f5402780c200dc013802d07f1176e09581a9041517660db821688a707fc10944078576087412f41a7834e1702107c12b041d0ffe0e0820303dd0fd603783fe805b103c1fa4017802e00b2201c3fb08220fda1ffc01500950fce203805107e60ffa058c05107fa100c058440d8756114a202c40d0809175e0a1818882bb06bc0c2415982b2000c0ae45c18282058a205c21d04c50fc600581568413006c2e042078412016410342cd87e2102c16645d5827202a408945d383f2072c0c145d1829a06c40c145cf835a060a182c3050b9b0b7417845cb8002002412745c983f2050c2dfc1af0305144611285be81970afc112829e80ef099c288402d80ee032c0164403881a100a0a3c145028e0f7a2e3c2bf04bd04fe160829e819f033c18b413b827e014c09d45c580f200ba2e1c27f005d16fe15f8296868b087c2df4343868a016c1a145c180f609e401745bf85560ae414b428386620a0c18e42e78292060207dc09701f50b9617282e7001907f60e081fd03d9) (ReplayFast.packedGroup 6 0x16140b6857280cb039c0508137022100ee1d983b1072e05e40ba8353031601941de83c307820dac0128237033a14ec01d8303043500ee0b281030716086401d421b85ca003405282fc807716cc2db821b00750866081838b05f6046408b812300be04e40f5828480cb0ec41cb817902ea05ec1a9838b03160ef41b5819d02ca0c442628025049e087410c8615020600ee2be85270b1e16cc2db8065056e00ec15185b9041205b428a40b583d6079c05a80d88acb012415841ed83fe07b2269c33d09a5105e19e841689ef159431784f6815f008c05745078a0e18bc2b8408f811a023c1ef45d3822a168e02b805b0279035617e80d502310a162d182850436167a291c1390cb90fde0948112850b168c2cf85850a46169c15b8065054600ee14283f70075004618884c500ee145400885268b9f0f8c1ef454b86920ca22a1c2eb0651139e0ff83ec881303c4196439d89ce150c0b6854a86c30f841bc4205840a017a1a6c5910a5206342b14041869a010424f434d8946113c1a6839d06c10fde20483f688cb0e941ce8464839b07342264193836e064a041c1390105172601281568b87016c16c4319863219321f8c01f022d0a0e01283f1049d08c6265832c81a7035406940b780ae0d22020c041050617240788231016e170c1ee832d043e0b16160829884630e1c16282430462124205bc0f1016e0caa2e4c0410506132624d8427884e13222e1c44d0b7f000c005824e8993132419884d2858b0b142e4836a89ab0d44305449b87ce033606684d1074e11ba228c4c9073e1352162c3db06ae113214dc1b70425010624d8283008203c42288349050e0cb41ea82c505920f642a6838106760a6a020c0410c810a6e251829b07d516d62aa850502d615ba253c2cb00bd126e2538249046a126a253c23b046a0e0c253449b88f6126a262c307061213122d8c25f06f513661e282b0899b15bc282816d0b050a0e14182e30b6203c419682c108f10a0e122828285c302a42ea861b022d0a0e24b848709460b8419e828289970b041a4407180e207e40938112894f0ef41318343092e128425185b50901127624881f88937124400680ed089912661858309082512460e581cd001912362bb816b0a1501c6089811700e204f2244c33108bd11e61228646871b0d3c1d5838c86330f9c18c8366858f0df41bc82c704bd114602c81330ba502de02080b6829b0534251444b878e067a20ec44b074a10721c8c3e106ba0f7a16dc4870662125a0a6c14d05b60e42226c5bf03f10b6e04d8281048a18ea148c42b0666125a112c605043e008c128414d85b6026c0a68245013616c41128281043e0a6415c82c304aa11341f28290889b0f9419c864d099d053604d814d048a0b6a0a6c14d013616c4215414d894a0b6c2228281029a0a0432684a10caa054c3314445873e121a20dc5c506f50b6e16d83e50c46127a16fc39d0742106a16dc2df05b60f9a0a6c14d089d0b7e16f809b05c611e41944431861e0bf218ec2c307990c361f085ce85bf026c2d8825d099a0f9a12ec487067210aa04dc09b091d032e1d283e68137128c04d830d063a032c10f829f05860a741678255050209741f2832f0c9a136212ec28105be119c12e84d8863b0c74186436787560faa18ec31d0136129c19784270ca611121b0c15106cd0c36186828105b60d8424f430d81360e4404d8281061a0cbc24d442d865e125a213c32f066a132a18ec31d01360cdc14082df09390c7618e83370cad0c7619b809b01960a041c8830d084e0c7410f829f059e0b0c12a864d09410c7619b849905bf0b7c18e44278742113a1c8c21f05390dbe09a85c285b70e741d08450857f0d3c1d5836e84570dac12485ec8137123c30b822b013610ac020c4a5050e03c419483dd03f20ab4124811500821832115c22b09460e8419b83e6845708ac22740418082045432d811685370eac25042918c9a111a12ec3a10c9909561c1865506f60f341bb81a6829b180424340cd87420e7c226409b813603343338254816f190c322863f0a9a02da066c09b066a1344140822b0c86053404d83350cb102de14d80f1022a017402d8291001a0ca408b85d302960f5405780b7019909561158643029a1914213829b0522095204dc2810456190c0a68491091a08ac321814d0c7e1534112828104ba10c4078811706520c1c04d82db05e5097615f839104ba0ea41a5842d091203c41c083d5065112361158643029a0a0431d848c8c87001c0048642891b115424683a70c0300d4154414d8c8a087c006814d0286110e1b58387049d08ae24784a7066e08ac14582870c0210aa115c22b094e10fe21f84430ccf0ce4264443f866a0cdc21f44cd873e0e7426644a7894e128a331c35107060dac0aa84948cab0d441c1836a894f198c186822502ee05cc1408487073e199c1c784a709420ea41c18654894f0e7c333838f075212841c18376894b0bac07b83288913122425384a50ccf0e7c326466385020c3433184a7091a19961d183e68cc7198c1f342bf8cc60e3a112c225057e0a621c8c3910cc70e7c32cc25d091108ae078832905d608ac0bb829900ae016c0068045022e0454053813c8caf0e741f3465382ee195a308c2e505fa087c2ebc0a5001916d61d585b4863b0cf418e44db85fa022c24ac21f001911e614580f702ee)) (q (ReplayFast.packedGroup 6 0x61e2af8525031a163209bc20103fe115a064c0cf0706008402082c7002a061c15883bf03220c4406481350bb10326064829b03f60fa409b4191832211640f984e6832318dc23041878042010410f829f030b01740c240cf819e008402084c90706037c19d832705d201041278003030d033e0108383002a087c067864681a30fb414d840d08a900b608a802d022d033e02e804105860a0c12780030036008c0b28119026a037c10a83e906220782010c2ad002a008406785f3077e0ac2067c38300420b1c00a83bd04920a3c030861d04ae0a340c880d1022a045c09a80cf005a16ac2aa856f0a4216742c1818d06da06ac22e40d181c21514301845b062217640db81350b0604640ce80d103d5067608c808b054206720c8c17f001a03b408a836f093900860108005043e00fa010c1df004203141a98283002a110c0118119022e04d407080f1031f176413a402185020ecc14982c1084e0d4c00a818f00c2008408c8117026a03841888211042a085c1f381910a520fa4292418f884e110c0118119022e04d407083110422085c1f38191031e146218fc22b01de0452019c30d03ce00ca17cc3cb05610b1e163804105f10c5e077854285f306940c242c786a60b1c12483c7055d0b3630a8654858f0d4c1e383c30c0e17ca15dc2830ca90ade02985c2856714840c68582855b0d4c1b58025056d0a8e0a18186828b05142e442a18256040214ac00706bd0986001800b0885088602e8180835f06bc0c4421188ce0c7c23041f388d60eac23441d783ca079a0dec5150b1e05b42be41ab83fe08520d4c201095d0676188819d026e0fa406441a18be6050c165419d8aee16240b6850a82bb0a542f941378a7e16b4108858c825f0bac077812f058a0cb2097c32901de0032064c5410b2208441f6401d83ce133200ac015046e091400e801f0192010430d805300ae04bc14b803e825f03c4171854a807f00fc2f94113801a086c04cc0a50131032600e8015046e007c0bb821b003e124417d82f7001a02660768099022603240384015803a182400a8655033a0104035c3b10be5005600e8015008218242f9801f007f0ef415b4015803e0124127801506aa06741b54033862216a200ac01d02f60da41e283bd078e007c024824f04420874005803f0c1200540b9861d081200cc111831100d6131409b406b83ce075c316834301d2129a019c61d038a07dc0f981e706221314035401d8066007432a412187aa0b1a041c3e100ef04741ef404f87060f3416c805d05760dec1bb8162807707fc2544033806600ec0c58261003e013c122861b00e60f3415b8628809f00cc01d818b009e01cc0de805900ba06ac0d48311098a0d2409740698622020a027c0330076062c13083cd003e0adc0ae84c50316007c0ab81410c52013c11a853b05420ea43048261002a0c4403b801507d60fb409085b70a2a16e42be858f056601a40d082cc82bb062c1ca836a80670f1c01d815d055a00cc0cac1b7053606540ff83a708e905c60b8839c84330b8424c415d82ba00ec0c582450c3601540c581df0309057601d818b05ce086401d818b03be057210cc03b06220da40ef84c50316061402e8059036200541a4821905450b2e1da8180856f0d4c157c06106d509d6301845a823b071c08e4261803e0aba06cc0b301b100ee01d844e843307841f4848d0ab907862b1851702d615fa0efc3bd0be505c610c84f68077067401d412f8b7a16bc1f485ba823b0724006410f87760f32075c58b0a1a05b42bc4083898a16a201dc04901d600ec1408609043e11e414e82c105c60ca407080df01060fa40f884d28107180c26084b9073e0e3a01dc03b023a08dc041801f062a0f1c1b58357043500ee075811d046e020c00f803b021e05c418a821a821f187400a8315025e043c17c832d03d60d0c09b85070616105a097c3150312052c30e82fd03d60f54097820707ee0adc259412f83c204bc0ef41378b0615bc0b48554823b020c00f8049049e0d541b583c70c3a0c5c00a84c503d61332035c5a50b4215bc2ca859d0a0a16ac29b81a306da047403540d3801a04dc06982ca826f003402f813701ce044a069c34301de0cb2041c0eb0076020c02e8189001611ec1e28263059602d619d80de81070d1c0548015003e00fc0758237016a09840cd803b01060c9c06f80a901060bf430e82750226034c30684b6825f06bc097820a81bf0fac1f781ff09a5020e1a18083069102d605482e505ee05c402f8137016a037a1a3c61d033603ac00f8049049e002c110818900b2166c1a344b387de07fc10084b306ce12c2269c62509810d1e1a3842709de13142e684d289df131418882a38abe16340b4857a81d7007c01d80150be605d412b8609033618740bc80eb00b60a4c16086110bd60a8c0f584ee8547005415184ef8a0e12de15b83f78aea156c0b48586856f0fa42a9858102d215b2151c0d304eb038430184bf096e12f412d833d09f6143a10cc16f02d213ba075c609007e007c31382e300be184407582fb07ee0ca2041c0eb026e044a01dc03b036206241de847a80770d4c1de836a80530ecc1d8839702f205d40bd83530716062c01d838706d618540ce8165070e040c310802903d616142b9821904ea020a10cc585050a09e4041c16d0a1100a6032805f00520b5c04141118a12) (q (ReplayFast.packedGroup 6 0xd2209cc27b062904b6099834881530aac054412b840207fc25840bf8a7a138c05f852e80d30ec403441278ab2048e2b9816b0a1102f628e80bd09b9044e29c84e4821f07fc0d441038a5a137c0b6852a8077080401d402f803600ba080c607049903e616e830705e503c61cf806281370cb404d832681df05dc074c00d01ee127206ac49f02a2113a069c14d064d033e001840e81930a3c3204033825a00ca063c0c706fe13b2063c0c702da05ac2a840c78a9205bc2b540c387620c8a05ec16d0a3502ee05e80c3017614c2057c6190301025e09581f5012d02a615c8646811b000404640a5838207ba04dc12d01f10236004825080fb05240d6816280ef0f64194832d045a0b12038c2c1052d01a61ac837880c70ce41f3404f804a125201fc3070b9900de0d6805e80530e5c14c4027815210c2010c063004d006600d8030802f0b9c1c040158266082a008c011048a006401080170caa054c008824b046e0e0c00a80290bae045c08c85a3024604f403f81bb006e0f32016c3e105ca01da014c011002a02a408c801700520edc1dc85228053004400b8021002a02a408c865502a6006409c82cd009d006601080170caa054c00c4017805200840088015046e061c035824b002e0b9400680a5022e04640778091005a01a402e81b900fe0a5c1e6803f080501a61c9816503b900b606a81ea8053004400b8021002a08dc0c3806b04960034052811701de00b40cf8185007e00a41a283cc805b008411b824b002a061c035800d014a045c04a80ef0232048c17281bb03720f2c1e1807d07c6098c06983df06a60a7200cc019038a004411b824b0059005e008824b046e008400b806b00d20062035c35702a60daa034c1c5005b0b9408940198042004400a8237049605cc0bb8145019d005e0108015030d004601080110caa0e0c0a98017046a00b400c8037079a0b3c15585b100d6192201bc3b107720622016c011002e08d4010865502a605541c1801502f600640b98491005a0ac416782d5078216c40b18205019d00b611a838301360324155829f0a8a0c841e681f909aa078a00cc021002e00441e580190b8a159200bc011004219540aa824f043a0e0c1a885fb0b96005c034401987960f0c12a401783ce0f8418681d506f9004601080150022005c01680f100e2054c0cc80af06d200641e082ab0be500b60108015030e00b4038819900320b5409e80e9024e045c0fc808d0c1d00b60c3817b033e0f2c12482350aca026c160813f0a8a0c7c01b849c802f00440108015002e03c40a98071005a02be0c480550ca100b60108015002207ac00b80f102aa01c42d1802d00fe062c081838b06a602bc303824f043a0a12057c015004203c40aa80710b46054c1de85f3015e057400685df062d02be03882970012183c08b80a782460402016c1990041005e0088021002a05ec00b819902e601c41b4802c80e3046408a808b0c1d00b62d1807f021d005e0cf83c70b960dac05783db00e20464074807c802300840538011002a00b4078836900320aac167823504c618740a981550622131400b83c10be60624006805901220d2406340198aca0f340648397080500460108015014e00b407880b906d208d413180190316040c1e58010805b008400a817b062213140c7815502a6055c30e8017046a063200bc117022a00b400b84cc831b03b400641578796055c0c68564831f0054010817b033e18740dd83cb049200bc2b285b5031b026c2a2802c830f0f1c33040a78042005405380f102a6061c0c681858c2a062402a805d036206120c6c3530c0e00fa0c3c0150042029c1b480f0830b0b641e640f188960dac23d835300b5029e01080150622131405380f106d216a20abc3c70b5103c6010801506221314053802d01e20d0c0f381c502aa0da412785e3043a076c063c5b30b760bfc29940a7833e18741e3836b07b60f4c2f180a70036045c08c85b503ea031c0eb4145841e0834093811481bf0d5c13040cf801a03b424e40cd814210ca04cc48f0c6e125a02dc19f0372062201fc0290be5008604c803f00b6008418180cd0c09016e2628020807f00fc010801500b6132410c824b046e0c0c10d80070202048c08c80cd8152126202dc353028a0dac1de85f300b6031413082208133008412284c4807f0084020803f0989008601080990caa092c030409980420914010809902ae03342f3833b0082037a066c041030a033c06684c1097a0c6425f418588b607fc1f681f30912126a0abc099008200840c28478813300841228098828b06840628143044103460ff847681330054010803f049603441a982af06d20f1c04c814505f602a40f582b2828b046409a8195031a085a04cc09905f602a40f585548133045c08c80e1026a063a02dc0c500ba016c0c0800702020b842e9403f849608dc04c803e81a30d4c12582af06d2092c11b803f078e187404c80d1015207ac018817081a3045c0708274813305fc24882e50436026424a40cf83fe0a6a05ac629079900ce09981f8804302d40108655057609240ab8141028a0a5411a8351024200ca010c0b50042010416380150622033c22d81ff01a1033e2c78527031a0a8c2b040c9859e0c7205ac02100820e0c05a80cf002a136406780c9050e0e0c01082c7002a0da422783110536061c1f484030699) (ReplayFast.packedGroup 6 0x6341f3830708a100ee247843f0b9900e627d826b09d1006600080ad014d003e0358353043a003c11d8245098a01ac2898019001e079c122817b040e095c01d400f801e01ac00c817b040e144c01c81e700fa131413f825702d500e6007830300d600640bd8353009a181432a83e3041a023c0bc81ce801f01ac00c817b040e144c00781e7007200ee14185948073078c2e681f8801f003c0358019011205ec2898353049608dc17181e70caa09541f1820d00760bec09c80390126025415a81a7021204a406b403b840e16542ce803b04b604aa01cc1790019003e035801902f60224103818b0a260d4c02685bf0b96073c07f8275026e0dd41b981e70be6095c060821f068a01c430484950b2e147c2b685930a6a16641f3800f023e0a940d18038809b01ac11b80190496144c1de83c70be6067c14b805700990226289827b04fe079c03e85b480f30c242404063822e0f9a00cc65500d6144c00c8245070e13140358513003201f40f380630aaa15bc055816900f2160a031c513048a0e1c18840198032018c0358513070e131200cc06b049608dc031830306a6144c1c3825500fa079c0578605029600340518089003204ec05d841302ce0f240b8414b829601ac057835304d102be035851300fa079c1c383c702e200bc02b80c503bd018e035851303ce018c03e83c702e2006c0358513070e172c06f849503bd018e0358237049606c4171851300fa079c1c3806307ae12441e380af00aa00bc0b8426987c608320d8c06b049608dc1a9806307ba0f5c24881b1052e0174057406380d6092c1a9806302fe0b942e7406380d6079c1a9826900c50a0e13d831080c7081c031859484d30bdc2e7416b89fe15b40b58552843b0624008413787c609a2055c5050aaa05ac30e856e80c704dc055821d074e018a13ec3b1018601f4288837a84eb0d4c134426d8bd20752135c4fb09e205a427c41f386b207ca09cc1390c0909a611182ec84a30c4c12840158726005419441d38696074a133c307097509961d283a308bd095e05581dd03f1095612b82650735018e031821c846303cc194421d840207fc25542198452036a0fcc1ff040212b20f1c2010439074e165839a834f08c4194410b8216040a0b7c3b103f2030a00bc3b1002d05b60b784e109d605b42a7416f8ad205bc2a3416782ce140c133850082cf09ac136415f8a12169c134859e824709d419c825480d711cc03584a281830f94060406b80d6098410c8309047e1202078c33508bd01ae035828301e20984101823b0622079c2d48383081616742e6847f04b6124a035c28301e2098421f849b00d60c440f385a90706074c1cf806302be108a035c261070e0a0c078843f00d6079c2d4812302ce09dc13881e3034d059e0f3816707ce0e7c30f848a82470e1c32a855902ce09f4091428384c2058c14141d3890611f40e9848a850703c4116844507cd09d62128331085103c6130824501e1057e0af842e81e30a0c13a80f1090d09d612e827508490a0e0aa826084eb0e7c1f3415f869e057c12d837084c712542b242618ba2127a115c33507cd074e16e834f07a2096c1b881d309f9058611a822a825f0d740b04009801204ba0c7c003031d0956199848484a302fc2d4424f862616a2107c44906721342060c43d01820ce419984c6818310f410780c0849b00942f040f581ea093419583dd0065093607a832c848303dc22641cd81ee0732116c48f066a121a0d3c3cd034e0dea113c2df0839088623284630742135a10ec21d096a0ce421b421d866e0cd421a4219860e123a10bc461065e119a101c203091d060e11b8182834b071c193418386a2092c01640d98306069432540b580e602d2050c0a101b108462238339099d017e16a82cf00bd036e08481c081af035c06d830f005d083e1988440841b0b8c1ef420b85a20b5c02f42058046136a01ec2b1064e00f40e3402380460bf2101c337085507ee120811c822b012408a40a584060fbc19d80a501c20ad20fcc07d083507ce0f98322822f10e419c84c2814f029c08b41f5829e13d20f9c5c50701005e1ac801683df05fc0f78249038d07be0bf81ef049208d40744151848e05420f7c1f50bed054612885f701ee0542053c0a7023105860b083608217044c08580bc83c70ea432f41e18092067a0eec337007d076e2b383d90be105be0b784f283af008c1f841b1873606c405740bf861602fa0eac3df038f0bac174800c818310ec21e83e6810f004c06080868213015c029834880530b0c014409d829a179a043c087021202720dbc387036d070631c82b083730a3c19141b780d61882055c1ff07e5028e05180ab001906a608f831a825f001c097412187b20482097c001025d048617481208343071c1c8419d8b8a101c158419984de104209fc325027d009e1718026832f038c05241958392071c3104191844e097a0c7c007001616fc1158252831b0e1c2894189870e0daa0c2c0c30a220e620c0c3b5080102fe1838414817702ec05f4035874e00d40cb415787aa0f5c0c28157092e0cf40c04185830a11da0c0c3fb030106160c08203030a061c1f7418587aa06140c04187867a125a0c2c3ff040603842fa83ee83030f842394163847600420aec33505e1055e2f784090066132a0aac23f002105460bf800c828b007c24a413d8592)))) (q (q (ReplayFast.packedGroup 6 0xf5402b80310a9a050c01c403184e60642015c00d000200b407a83c5005e02dc0e04015878a000401783f501fa0ac4147810902990036000802f002a0fd410482b1051e00340a6401580020054006c02f02120034025802b005b0a3c143828b027e04b424e402b81ea01e200ac001004e153400a400d847a007c0ce800c804f0a3c0ed80f502fe0f0401e8180803b089c0ee8220802b0074000802f02b2009c00a82d3047a071c0bf814d0562049406340278be2034a00ec1ef0476053419380158242102c006c4c5062216ca000c001002a011c01580f70092009c07d80f5008605dc0b981f7033618f4006805f046a08bc1198223062213141e6802d07c601bc1ba801c805b0f341ad838880570cb40bb81c680030a1c0138325051e00042ee81330c5601aa000c001051600ac0a1804e8057067c023817700190006013828b050e001c000812d01d1009e0bd814d0c820cac19382e9002a011c04b80ee802b03d4158817300bd004e00982eb00290086044822d0406058c24f8203045a00840c5802f08ee07fc1fc83ed06760ea40ed8018804308b4010802b004e05ec00c402b88ee00841018029835607fc09a811501c207c2013c20302c6127a010c203042e00c4017845b03fe008419d83ed0752076c23781630ba211b2010c203042e00c401783f908b5004e009821f00420a7414b851300ba015c16186310799008610f8013004200a41e64021801200842a2821f004a009c252802c804f18540044021804e00841b5402786a601da010c21f004a127430a40138152144c15c80c5004e004c010802b006e013c1ea83290a260094079820b02ea018201bc037015100ae289802506a606540a181d4804302a40108513004e0ae40628353004a00dc0e3802b065100de0a18512805b050c006402180260b5c05485130572031401383d5004209bc01640218282013c1188036802702a428982b9018a009c1a9810100aa01fc16c82e3056a01ec01580130282013c102808b012217040ec8632802702a41a985130572031408082e3004e0ad4012821f05b2020403d807505de01fc02a847b009e0814074808501160c5430980b90316044c0858103017a004c04f8020805b18d41f1402b87be051c04a804e804f08a415c80c5064a014c094813103320adc13c8277047e0f2c1e080590a26009410f847b093a009c0f3837702ca06f402680ea804f0374128402385b60f9a00bc017003317442514017802e05fc1ac802307c207141ef82e502f6083412382db04ca0f9a00bc02301860d8c10f802b07c20d6400b81fb041a023a00bc02b07c20d64061802703420f7c01d81c9015a018c027801702ea00640cf811903ae0a4c0dd864e802f0f8400b402787c20b8c013801680570d641d880c30ace0a34015802705ce00b41c28068805b091c01d402786b205e4013402b81860a341ac83b10ace01140978027803200b2011c02300820ec40b7807d00560dec13e802703d209c42d4402386b20ec40618363070a01f4015802305f60e141b1802b01860ec41ac807d00d20234067806302ae0e041ef85110bfe073a034c3d503e501061ac83b101860d8c1818041070a01f40158023844a14441c083d50046033c308404186060ec40618041012618440a4815700d1024e05680230c0a0f540c240418082052411c841a811f0e140c283e104f9015602a85c6810708ec11f822c80cb08d4124811c808b0f841738068808308cc123821a806303c4230402f8106010200bc017018500660228018805700c4047802b05a60b541e283cb03c20ff403e81e7022100ae018806b011e0d8c04983c703761594146828903ce00ac240802f04be057a015c1e7011e00c40358363012605e41e385650512177403e81bb009208f4131815b00ca00ac0934093849a0782047c08f006201ac041836302b2079c1a1818701aa155a047c363040e079c0ac80d5021e154a041c5f907b2020a044c42d091d020e1478567019203d409e407984520ac2031c0cf011a0512018c063006201e424b810f08e610ac0cb847680f305ec035403180c600c4035817b051e01e42f3833b021e0fba03cc203007f00fc2474063806201e4035844f074a032c14882e300c617dc2fe824701ee0af203cc44f074a080c1f3406385c60a3c04d800703a60d9202dc009093e121c12e866480770d64041403184ba00c403583e704ca11c40bd81fd08e900c6332833900d610fc091841f04020294210829b02f6106200bc5c5002d002632a8008801f12540d24009807608fc01880090076003c0c480df036e0f641ed8063060601e405f818d00b606241e983db07b206dc1c380b3019a039c086861d0142079413c81b30bb60f3203cc0ed019a02fa031c0310076063400481b701be0e1c0c4800f00f20f4c1ed861d00c602cc0d781e480f306241ed83d9036e0e1c07680cd00c707ac1274009807608fc004404d83fe099a004c03b048600c410e818d01be0f6c1e984c9001209b201dc0110063121c018803b047e01341f38063041e0afc108404d873e128a018c03b047e01e401d824b047e01340f58030809b003c01d804d02f608fc0e880b908ee07b41fc81ab08a6128424083cf03860d0419f806d036a096c0588300809b0134038c25d07cd013622783a7090d00c618a8031015500ee21f803b098a) (ReplayFast.packedGroup 4 0x14420281ed03e2070c08381a8801705ec0034009800e05ec0684007800e0354227849f074a064a003c44f000e10ac00584870012053c01a400b847609142408021060a123a003c011000b020c11f803e800707d402d40018006091c119800105c6091411c8151092200bc04e801500660862001c001001a001400180250036007c003800b01520362005c0f505620be402f81ad018d001e14780f5056205f402f4005800200bc002828f004e03d40be805f01b5001600e800d000e002c12982d3000a0d7400a8001005e00aa002c01d000e002c129800d001e0012015c2b1016a0702007c259002a0b4c000802f056207040398057079a100c0a4837d02121792003c001000e125400780f5000200bc10c4007800e073200ec00d000207bc11d82350492124400e818f0482058200ec24900020182006c3c5001a0ac4000802f03820fd41e3802b004e00f41418149028600b411d8021003a0f9a016c4c502d900ae00083c5005e00340e0805701ea0d22006c3bd000a0964000828f0516003400ac02d029900360018249047a0e240a6813f089a0f5c1ed854d07010016000800d077a0f1400a8003000a092411e801f07120ac40dc814d027e11340e2806a802b00ac013814d0056129400781cb004e003400a83c5078e000401783270382)) (q (ReplayFast.packedGroup 3 0x7b403383cf02ba0bd40438214800b05d40bc80c306b205ec1c186070c42004c047400389460014243839f000608ac247400389460014243839f0006127c0aa80708007001425180010942005c001400580d60014251800109420024122826080130f840038021098a195c24f83510caa0924032815303aa0262002c0050032127a000c00b0012128c1d58367073e139c24384770002061a004c00b07ca001c00483ed07de085410983ad075e01b40bd8477067607b40f881c301c2003408280e3092e0ad407c848e801b046c0288405067a0392005c38d094600241f683ef075a0ebc00584770356114c1f3811b00da) (q (ReplayFast.packedGroup 2 0x10ac07181f0800b001c0018001094205e40028009093e08fc1c1818302dd0026003800302f611dc00481fd08e5002624383a30046000425083e1000e000c002817b08ee0d6410681bf03d900162438007000212840018021091e001424f83a3000e0004250800302f611dc06182810316034415382a903e2) (ReplayFast.packedGroup 0 0x21284001800506b20ec42b38497000e05ec23b80d10052)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12194 : (runProg 5 (evenMask 217) (s12194,get4 s12194 0) p12194).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h48 h52 h64 h84 h85 h90 h98 h107 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u21 := (R u85 Z1023 85)
  have u34 := (R u98 Z1712 98)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u112 := (R u128 (R u126 (R u120 Z3304 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u3 := (R (R (R (R Z4285 u26 26) u48 48) u90 90) u112 112)
  have u67 := (R (R (R (R Z4286 u26 26) u48 48) u90 90) u112 112)
  have u5 := (R (R (R (R Z4287 u26 26) u48 48) u90 90) u112 112)
  have u69 := (R (R (R (R Z4288 u26 26) u48 48) u90 90) u112 112)
  have u20 := (R (R (R (R (R Z5081 u26 26) u48 48) u84 84) u90 90) u112 112)
  have u32 := (R (R (R (R (R Z5345 u26 26) u48 48) u90 90) u96 96) u112 112)
  have u43 := (R (R (R (R (R Z5383 u26 26) u48 48) u90 90) u107 107) u112 112)
  have u60 := (R (R (R (R (R Z5401 u26 26) u48 48) u90 90) u112 112) u124 124)
  have u63 := (R (R (R (R (R Z5402 u26 26) u48 48) u90 90) u112 112) u127 127)
  have u58 := (R u62 (R u60 (R u57 Z2966 57) 60) 62)
  have u59 := (R u63 (R u60 (R u57 Z3019 57) 60) 63)
  have u188 := (R (R u60 (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) 60) u64 64)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u150 := (R Z3528 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s12194 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R u63 (R u32 Z1560 32) 63),Z3415,(R u65 Z21 65)⟩,⟨(R u71 Z370 71),Z1871,(R (R (R (R Z5356 u26 26) u48 48) u90 90) u112 112),(R u71 Z370 71)⟩,⟨(R Z651 u69 69),(R (R (R u43 Z2213 43) u59 59) u171 171),(R Z6841 u28 28),(R Z651 u69 69)⟩,⟨(R u85 (R Z1070 u69 69) 85),Z2665,(R Z7688 u28 28),(R u85 (R Z1070 u69 69) 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u98 (R u65 Z1694 65) 98),(R (R Z4938 u26 26) u90 90),(R u65 Z69 65)⟩,⟨Z467,Z1924,(R (R (R (R Z5398 u26 26) u48 48) u90 90) u112 112),Z467⟩,⟨(R u7 Z725 7),Z2332,(R Z6997 u28 28),(R u7 Z725 7)⟩,⟨(R u7 Z1146 7),(R u62 Z2781 62),(R Z7755 u28 28),(R u7 Z1146 7)⟩⟩,⟨⟨Z288,(R u98 Z1753 98),Z5013,Z288⟩,⟨Z559,(R u71 Z2018 71),(R (R Z5568 u48 48) u112 112),Z559⟩,⟨(R u65 Z840 65),(R u63 (R u43 Z2420 43) 63),Z7485,(R u65 Z840 65)⟩,⟨(R u57 Z1248 57),(R u128 (R u120 Z2912 120) 128),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z1814 u67 67),(R (R Z5270 u48 48) u112 112),(R u7 Z335 7)⟩,⟨Z599,(R u57 (R u43 Z2095 43) 57),(R Z6754 u28 28),Z599⟩,⟨Z958,(R u121 Z2551 121),(R Z7562 u52 52),Z958⟩,⟨Z1391,(R u121 Z3059 121),Z1391,Z1391⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1602 u96 96) u127 127),Z3661,(R u65 Z32 65)⟩,⟨(R u65 Z415 65),Z1900,(R (R Z5367 u26 26) u90 90),(R u65 Z415 65)⟩,⟨Z657,(R u60 (R u43 Z2250 43) 60),(R (R Z6846 u28 28) u52 52),Z657⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2716 u84 84) u124 124),Z7701,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z185,(R u65 Z1701 65),(R (R Z4944 u26 26) u90 90),Z185⟩,⟨Z479,(R (R Z1949 u34 34) u166 166),Z5419,Z479⟩,⟨(R u71 Z740 71),(R (R Z2344 u110 110) u125 125),Z7033,(R u71 Z740 71)⟩,⟨(R u71 Z1163 71),Z2825,(R (R Z7764 u28 28) u52 52),(R u71 Z1163 71)⟩⟩,⟨⟨Z293,(R u98 Z1757 98),(R (R Z5038 u48 48) u112 112),Z293⟩,⟨Z579,(R u71 Z2023 71),(R (R Z5710 u48 48) u112 112),Z579⟩,⟨(R u85 (R u65 Z849 65) 85),(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z7499 u52 52),(R u85 (R u65 Z849 65) 85)⟩,⟨(R u121 Z1277 121),(R u120 Z2923 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R u7 Z340 7),Z1825,Z5287,(R u7 Z340 7)⟩,⟨Z628,(R u121 Z2126 121),Z6799,Z628⟩,⟨(R u20 Z971 20),(R u98 Z2602 98),Z7584,(R u20 Z971 20)⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R u63 Z3231 63),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u32 Z1614 32),Z3866,(R u1 Z36 1)⟩,⟨(R u65 Z424 65),Z1908,(R (R Z5376 u26 26) u90 90),(R u65 Z424 65)⟩,⟨(R Z700 u110 110),(R (R (R Z2289 u107 107) u112 112) u124 124),(R Z6867 u52 52),(R Z700 u110 110)⟩,⟨Z1092,(R (R (R Z2744 u21 21) u61 61) u181 181),Z7729,Z1092⟩⟩,⟨⟨(R (R Z191 u67 67) u84 84),(R u98 Z1741 98),(R (R Z4948 u26 26) u90 90),(R (R Z191 u67 67) u84 84)⟩,⟨(R Z514 u3 3),(R (R Z1974 u110 110) u118 118),Z5426,(R Z514 u3 3)⟩,⟨(R u71 Z749 71),(R u62 Z2356 62),(R Z7253 u28 28),(R u71 Z749 71)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R u120 Z2852 120),(R Z7825 u52 52),(R u85 (R u71 Z1171 71) 85)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u98 Z1761 98),(R (R Z5202 u26 26) u90 90),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z586,(R u120 Z2062 120),(R (R Z5734 u48 48) u112 112),Z586⟩,⟨(R u20 Z877 20),(R u121 Z2535 121),(R Z7520 u52 52),(R u20 Z877 20)⟩,⟨Z1341,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),Z1341,Z1341⟩⟩,⟨⟨(R u71 Z362 71),(R u98 Z1846 98),(R (R Z5316 u26 26) u90 90),(R u71 Z362 71)⟩,⟨Z635,(R (R (R Z2157 u34 34) u58 58) u170 170),Z6811,Z635⟩,⟨(R u85 Z1050 85),(R (R (R Z2637 u52 52) u59 59) u179 179),(R Z7594 u28 28),(R u85 Z1050 85)⟩,⟨(R (R (R (R Z1471 u21 21) u30 30) u61 61) u157 157),Z3318,(R (R (R (R Z1471 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1471 u21 21) u30 30) u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1659,(R (R Z4921 u26 26) u90 90),(R u65 Z64 65)⟩,⟨Z436,(R Z1920 u69 69),(R (R Z5391 u26 26) u90 90),Z436⟩,⟨(R (R Z704 u94 94) u110 110),Z2297,Z6955,(R (R Z704 u94 94) u110 110)⟩,⟨(R u85 Z1103 85),(R u85 Z2764 85),(R Z7740 u28 28),(R u85 Z1103 85)⟩⟩,⟨⟨(R Z270 u5 5),(R u98 Z1749 98),(R (R Z4995 u48 48) u112 112),(R Z270 u5 5)⟩,⟨Z546,(R u71 Z2007 71),(R (R Z5535 u48 48) u112 112),Z546⟩,⟨Z795,(R u62 Z2368 62),(R Z7421 u52 52),Z795⟩,⟨(R u120 Z1212 120),(R u120 Z2858 120),(R Z7844 u52 52),(R u120 Z1212 120)⟩⟩,⟨⟨(R u71 Z330 71),Z1765,Z5227,(R u71 Z330 71)⟩,⟨Z594,(R Z2078 u112 112),(R (R Z5818 u48 48) u112 112),Z594⟩,⟨(R (R Z912 u84 84) u90 90),(R u121 Z2544 121),(R (R Z7529 u28 28) u52 52),(R (R Z912 u84 84) u90 90)⟩,⟨Z1376,(R u121 Z2961 121),Z1376,Z1376⟩⟩,⟨⟨(R u71 Z366 71),(R u98 Z1857 98),(R (R Z5334 u26 26) u90 90),(R u71 Z366 71)⟩,⟨(R Z646 u69 69),(R u98 Z2171 98),Z6832,(R Z646 u69 69)⟩,⟨(R u85 Z1056 85),Z2661,(R Z7603 u52 52),(R u85 Z1056 85)⟩,⟨(R (R Z1496 u94 94) u125 125),Z3375,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z1566 63),Z3427,(R u65 Z22 65)⟩,⟨Z386,Z1879,(R (R Z5363 u26 26) u90 90),Z386⟩,⟨Z652,Z2242,(R Z6843 u28 28),Z652⟩,⟨(R u85 (R Z1072 u69 69) 85),(R u120 Z2693 120),(R Z7693 u28 28),(R u85 (R Z1072 u69 69) 85)⟩⟩,⟨⟨(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z1695 65) 98),(R (R Z4940 u26 26) u90 90),(R u98 (R u65 Z70 65) 98)⟩,⟨Z470,Z1928,(R (R (R (R Z5399 u26 26) u48 48) u90 90) u112 112),Z470⟩,⟨(R u71 Z733 71),Z2334,(R (R Z6999 u28 28) u52 52),(R u71 Z733 71)⟩,⟨(R u7 Z1148 7),(R u62 Z2789 62),(R (R Z7757 u28 28) u52 52),(R u7 Z1148 7)⟩⟩,⟨⟨Z289,(R u98 Z1754 98),(R (R Z5014 u48 48) u112 112),Z289⟩,⟨Z564,(R u71 Z2019 71),(R (R Z5656 u48 48) u112 112),Z564⟩,⟨(R u85 (R u65 Z843 65) 85),(R (R (R Z2448 u107 107) u112 112) u127 127),(R Z7491 u28 28),(R u85 (R u65 Z843 65) 85)⟩,⟨(R u57 Z1254 57),(R u128 (R u120 Z2913 120) 128),(R u57 Z1254 57),(R u57 Z1254 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z1815 u67 67) u107 107),Z5271,(R u7 Z336 7)⟩,⟨Z609,(R u121 Z2115 121),(R Z6783 u28 28),Z609⟩,⟨(R (R Z964 u67 67) u84 84),Z2560,Z7563,(R (R Z964 u67 67) u84 84)⟩,⟨Z1392,(R (R (R Z3069 u107 107) u124 124) u127 127),Z1392,Z1392⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1603 u96 96) u127 127),Z3689,(R u65 Z33 65)⟩,⟨(R u65 Z418 65),Z1902,(R (R Z5368 u26 26) u90 90),(R u65 Z418 65)⟩,⟨Z663,(R u60 (R u43 Z2252 43) 60),Z6852,Z663⟩,⟨Z1076,Z2719,(R Z7703 u52 52),Z1076⟩⟩,⟨⟨(R (R Z188 u67 67) u84 84),(R u65 Z1703 65),(R (R (R (R Z4945 u26 26) u48 48) u90 90) u112 112),(R (R Z188 u67 67) u84 84)⟩,⟨Z481,(R u98 Z1951 98),Z5420,Z481⟩,⟨(R u71 Z745 71),(R (R Z2345 u110 110) u125 125),(R Z7105 u52 52),(R u71 Z745 71)⟩,⟨(R u71 Z1165 71),(R u63 Z2836 63),(R Z7765 u28 28),(R u71 Z1165 71)⟩⟩,⟨⟨(R Z294 u69 69),(R u98 Z1758 98),Z5043,(R Z294 u69 69)⟩,⟨Z583,Z2024,(R (R Z5725 u48 48) u112 112),Z583⟩,⟨(R u85 (R u65 Z854 65) 85),Z2507,(R Z7512 u28 28),(R u85 (R u65 Z854 65) 85)⟩,⟨(R u121 Z1279 121),(R u128 (R u120 Z2924 120) 128),(R u121 Z1279 121),(R u121 Z1279 121)⟩⟩,⟨⟨(R u7 Z341 7),Z1827,Z5288,(R u7 Z341 7)⟩,⟨Z629,(R u121 Z2128 121),Z6802,Z629⟩,⟨(R u20 Z973 20),(R (R Z2608 u118 118) u122 122),(R Z7586 u52 52),(R u20 Z973 20)⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160),(R (R Z4842 u48 48) u112 112),(R u1 Z40 1)⟩,⟨(R u65 Z427 65),Z1911,(R (R Z5377 u26 26) u90 90),(R u65 Z427 65)⟩,⟨(R (R Z701 u94 94) u110 110),(R (R (R Z2291 u107 107) u112 112) u124 124),(R Z6876 u52 52),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R (R Z1098 u21 21) u30 30) u150 150),(R (R (R Z2745 u21 21) u61 61) u181 181),(R Z7736 u28 28),(R (R (R Z1098 u21 21) u30 30) u150 150)⟩⟩,⟨⟨Z247,(R u98 Z1743 98),Z4952,Z247⟩,⟨Z522,(R u7 Z1981 7),Z5427,Z522⟩,⟨(R u71 Z751 71),(R u62 Z2358 62),(R Z7288 u52 52),(R u71 Z751 71)⟩,⟨(R u71 Z1175 71),(R u120 Z2854 120),(R Z7828 u52 52),(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z320 71),(R u98 Z1762 98),(R (R Z5203 u26 26) u90 90),(R u71 Z320 71)⟩,⟨Z588,(R u120 Z2068 120),(R (R Z5761 u48 48) u112 112),Z588⟩,⟨Z897,(R u121 Z2538 121),(R Z7522 u28 28),Z897⟩,⟨Z1355,(R u121 Z2955 121),Z1355,Z1355⟩⟩,⟨⟨(R u71 Z363 71),(R u98 Z1847 98),(R (R (R (R Z5320 u26 26) u48 48) u90 90) u112 112),(R u71 Z363 71)⟩,⟨Z638,(R (R Z2159 u58 58) u170 170),Z6814,Z638⟩,⟨(R u85 Z1051 85),Z2644,(R (R Z7595 u28 28) u52 52),(R u85 Z1051 85)⟩,⟨(R u85 Z1484 85),Z3328,(R u85 Z1484 85),(R u85 Z1484 85)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R u1 Z1672 1),Z4931,(R u98 (R u65 Z65 65) 98)⟩,⟨Z440,(R Z1921 u69 69),(R (R Z5392 u26 26) u90 90),Z440⟩,⟨(R u7 Z714 7),Z2299,(R Z6969 u52 52),(R u7 Z714 7)⟩,⟨(R u85 Z1105 85),(R (R Z2766 u118 118) u125 125),(R Z7749 u28 28),(R u85 Z1105 85)⟩⟩,⟨⟨(R Z271 u5 5),(R u98 Z1750 98),Z5002,(R Z271 u5 5)⟩,⟨Z551,(R u71 Z2010 71),(R (R Z5544 u48 48) u112 112),Z551⟩,⟨(R (R Z807 u96 96) u112 112),Z2401,(R Z7442 u52 52),(R (R Z807 u96 96) u112 112)⟩,⟨(R u120 Z1224 120),(R Z2877 u127 127),(R Z7849 u52 52),(R u120 Z1224 120)⟩⟩,⟨⟨(R u71 Z331 71),(R u43 Z1773 43),(R (R Z5228 u48 48) u112 112),(R u71 Z331 71)⟩,⟨Z595,Z2083,(R (R Z5819 u48 48) u112 112),Z595⟩,⟨(R (R Z914 u84 84) u90 90),(R u121 Z2547 121),(R Z7530 u28 28),(R (R Z914 u84 84) u90 90)⟩,⟨Z1377,(R u121 Z2962 121),Z1377,Z1377⟩⟩,⟨⟨(R u71 Z367 71),(R u98 Z1858 98),(R (R Z5336 u26 26) u90 90),(R u71 Z367 71)⟩,⟨(R Z647 u69 69),(R u98 Z2177 98),Z6835,(R Z647 u69 69)⟩,⟨(R u85 Z1058 85),Z2662,Z7627,(R u85 Z1058 85)⟩,⟨Z1553,Z3382,Z1553,Z1553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1591,Z3446,(R u65 Z23 65)⟩,⟨Z387,(R Z1894 u5 5),(R (R Z5365 u26 26) u90 90),Z387⟩,⟨Z653,(R u43 Z2244 43),(R Z6844 u28 28),Z653⟩,⟨(R u85 (R Z1073 u69 69) 85),(R u120 Z2698 120),(R (R Z7695 u28 28) u52 52),(R u85 (R Z1073 u69 69) 85)⟩⟩,⟨⟨(R u98 (R u65 Z71 65) 98),(R u65 Z1698 65),(R (R Z4941 u26 26) u90 90),(R u98 (R u65 Z71 65) 98)⟩,⟨Z473,Z1940,(R (R Z5403 u26 26) u90 90),Z473⟩,⟨(R u71 Z736 71),Z2336,Z7031,(R u71 Z736 71)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R u62 Z2790 62),(R Z7759 u28 28),(R u85 (R u71 Z1158 71) 85)⟩⟩,⟨⟨Z290,(R u98 Z1755 98),(R (R Z5029 u48 48) u112 112),Z290⟩,⟨Z573,(R u71 Z2021 71),(R (R Z5665 u48 48) u112 112),Z573⟩,⟨(R u65 Z845 65),(R (R (R Z2450 u107 107) u112 112) u127 127),Z7494,(R u65 Z845 65)⟩,⟨(R u121 Z1274 121),(R u128 (R u120 Z2921 120) 128),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z1816 u67 67) u107 107),Z5273,(R u7 Z337 7)⟩,⟨(R Z621 u5 5),(R u121 Z2117 121),(R Z6791 u52 52),(R Z621 u5 5)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R (R (R Z2581 u34 34) u52 52) u58 58) u178 178),(R Z7578 u28 28),(R (R Z966 u67 67) u84 84)⟩,⟨Z1393,(R u62 Z3191 62),Z1393,Z1393⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z1604 u96 96) u127 127),Z3823,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u65 Z421 65),Z1903,(R (R Z5369 u26 26) u90 90),(R u65 Z421 65)⟩,⟨Z680,(R u60 Z2256 60),(R Z6854 u52 52),Z680⟩,⟨Z1088,(R (R (R Z2741 u21 21) u61 61) u181 181),Z7727,Z1088⟩⟩,⟨⟨(R Z189 u67 67),(R u65 Z1704 65),(R (R Z4946 u26 26) u90 90),(R Z189 u67 67)⟩,⟨Z484,(R u98 Z1957 98),Z5421,Z484⟩,⟨(R u71 Z746 71),(R (R Z2346 u110 110) u125 125),(R Z7126 u52 52),(R u71 Z746 71)⟩,⟨(R u85 (R u71 Z1167 71) 85),(R u63 Z2842 63),Z7791,(R u85 (R u71 Z1167 71) 85)⟩⟩,⟨⟨(R Z295 u69 69),(R u98 Z1759 98),(R (R Z5197 u26 26) u90 90),(R Z295 u69 69)⟩,⟨Z584,(R Z2053 u56 56),(R (R Z5732 u48 48) u112 112),Z584⟩,⟨(R u85 (R u65 Z856 65) 85),(R u57 Z2512 57),Z7515,(R u85 (R u65 Z856 65) 85)⟩,⟨(R u121 Z1280 121),(R u120 (R Z2927 u118 118) 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨(R u7 Z342 7),Z1836,(R (R Z5292 u48 48) u112 112),(R u7 Z342 7)⟩,⟨Z631,(R Z2131 u107 107),(R Z6804 u52 52),Z631⟩,⟨(R u20 Z976 20),Z2632,(R Z7588 u28 28),(R u20 Z976 20)⟩,⟨(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160),(R (R Z4861 u48 48) u112 112),(R u65 Z62 65)⟩,⟨(R u65 Z430 65),Z1914,(R (R Z5378 u26 26) u90 90),(R u65 Z430 65)⟩,⟨(R (R Z702 u94 94) u110 110),(R (R (R Z2293 u107 107) u112 112) u124 124),(R Z6879 u52 52),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R (R Z1100 u21 21) u30 30) u150 150),(R u85 Z2758 85),(R Z7737 u28 28),(R (R (R Z1100 u21 21) u30 30) u150 150)⟩⟩,⟨⟨Z267,(R u98 Z1744 98),Z4955,Z267⟩,⟨Z525,(R u7 Z1987 7),Z5454,Z525⟩,⟨Z758,(R u62 Z2365 62),(R Z7353 u28 28),Z758⟩,⟨(R u32 (R u20 Z1187 20) 32),(R u120 Z2855 120),Z7831,(R u32 (R u20 Z1187 20) 32)⟩⟩,⟨⟨(R u71 Z321 71),(R u98 Z1763 98),(R (R Z5204 u26 26) u90 90),(R u71 Z321 71)⟩,⟨Z591,(R u120 Z2072 120),(R (R Z5770 u48 48) u112 112),Z591⟩,⟨Z909,(R u121 Z2541 121),(R Z7527 u28 28),Z909⟩,⟨Z1369,(R u121 Z2956 121),Z1369,Z1369⟩⟩,⟨⟨(R u71 Z364 71),(R u98 Z1848 98),(R (R Z5329 u26 26) u90 90),(R u71 Z364 71)⟩,⟨Z641,(R (R (R Z2161 u34 34) u58 58) u170 170),(R Z6816 u52 52),Z641⟩,⟨(R u85 Z1053 85),Z2648,(R Z7596 u28 28),(R u85 Z1053 85)⟩,⟨(R u85 Z1487 85),Z3353,(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u98 (R u65 Z1689 65) 98),Z4933,(R u65 Z67 65)⟩,⟨(R Z461 u26 26),(R Z1922 u69 69),(R (R Z5393 u26 26) u90 90),(R Z461 u26 26)⟩,⟨(R u7 Z719 7),(R (R Z2316 u61 61) u173 173),(R Z6990 u52 52),(R u7 Z719 7)⟩,⟨(R u85 Z1108 85),(R u62 Z2777 62),(R Z7750 u28 28),(R u85 Z1108 85)⟩⟩,⟨⟨Z286,(R u98 Z1751 98),Z5004,Z286⟩,⟨Z553,(R u71 Z2012 71),(R (R Z5559 u48 48) u112 112),Z553⟩,⟨(R (R Z809 u96 96) u112 112),(R u63 (R u43 Z2413 43) 63),(R Z7449 u28 28),(R (R Z809 u96 96) u112 112)⟩,⟨(R (R Z1229 u84 84) u96 96),(R u128 (R u120 Z2909 120) 128),(R Z7851 u52 52),(R (R Z1229 u84 84) u96 96)⟩⟩,⟨⟨(R u71 Z332 71),(R Z1788 u3 3),Z5230,(R u71 Z332 71)⟩,⟨Z597,(R u57 (R u43 Z2086 43) 57),(R Z6729 u52 52),Z597⟩,⟨(R (R Z916 u84 84) u90 90),(R u121 Z2548 121),Z7535,(R (R Z916 u84 84) u90 90)⟩,⟨Z1388,(R u121 Z2963 121),Z1388,Z1388⟩⟩,⟨⟨(R u71 Z368 71),(R u98 Z1859 98),(R (R Z5352 u26 26) u90 90),(R u71 Z368 71)⟩,⟨(R Z649 u69 69),(R (R Z2185 u110 110) u122 122),(R Z6837 u52 52),(R Z649 u69 69)⟩,⟨(R u85 Z1064 85),Z2663,(R Z7628 u52 52),(R u85 Z1064 85)⟩,⟨(R u32 Z1554 32),Z3386,(R u32 Z1554 32),(R u32 Z1554 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z1601 u96 96) u127 127),Z3651,(R u65 Z31 65)⟩,⟨(R u1 Z392 1),Z1899,(R (R (R (R Z5366 u26 26) u48 48) u90 90) u112 112),(R u1 Z392 1)⟩,⟨Z656,(R u60 (R u43 Z2245 43) 60),(R Z6845 u28 28),Z656⟩,⟨(R u85 (R Z1074 u69 69) 85),(R u120 Z2704 120),(R Z7696 u28 28),(R u85 (R Z1074 u69 69) 85)⟩⟩,⟨⟨(R Z163 u3 3),(R u65 Z1700 65),(R (R Z4942 u26 26) u90 90),(R Z163 u3 3)⟩,⟨Z477,(R (R Z1945 u34 34) u166 166),(R (R Z5404 u26 26) u90 90),Z477⟩,⟨(R u71 Z739 71),(R (R Z2342 u110 110) u125 125),(R Z7032 u52 52),(R u71 Z739 71)⟩,⟨(R u71 Z1161 71),(R u62 Z2792 62),(R (R Z7761 u28 28) u52 52),(R u71 Z1161 71)⟩⟩,⟨⟨Z292,(R u98 Z1756 98),(R (R Z5037 u48 48) u112 112),Z292⟩,⟨Z578,(R u71 Z2022 71),Z5709,Z578⟩,⟨(R u65 Z847 65),(R (R Z2451 u112 112) u127 127),Z7497,(R u65 Z847 65)⟩,⟨(R u121 Z1276 121),(R u128 (R u120 Z2922 120) 128),(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩,⟨⟨(R u7 Z338 7),Z1823,(R (R Z5285 u48 48) u112 112),(R u7 Z338 7)⟩,⟨Z626,(R u121 Z2119 121),(R Z6796 u28 28),Z626⟩,⟨(R (R Z967 u67 67) u84 84),(R (R (R Z2582 u52 52) u58 58) u178 178),Z7581,(R (R Z967 u67 67) u84 84)⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64) u190 190),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨Z35,(R Z1605 u127 127),Z3854,Z35⟩,⟨(R u65 Z422 65),Z1905,(R (R (R (R Z5375 u26 26) u48 48) u90 90) u112 112),(R u65 Z422 65)⟩,⟨Z683,Z2283,Z6866,Z683⟩,⟨Z1089,(R (R (R Z2743 u21 21) u61 61) u181 181),(R Z7728 u52 52),Z1089⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),(R u98 Z1739 98),(R (R Z4947 u26 26) u90 90),(R (R Z190 u67 67) u84 84)⟩,⟨(R Z490 u90 90),(R u98 Z1963 98),(R (R Z5424 u48 48) u112 112),(R Z490 u90 90)⟩,⟨(R u71 Z748 71),(R u62 Z2354 62),(R Z7192 u28 28),(R u71 Z748 71)⟩,⟨(R u85 (R u71 Z1169 71) 85),(R u63 Z2843 63),(R Z7792 u52 52),(R u85 (R u71 Z1169 71) 85)⟩⟩,⟨⟨(R Z296 u69 69),(R u98 Z1760 98),(R (R (R (R Z5201 u26 26) u48 48) u90 90) u112 112),(R Z296 u69 69)⟩,⟨Z585,(R u120 Z2059 120),(R (R Z5733 u48 48) u112 112),Z585⟩,⟨Z864,(R u57 Z2518 57),Z7518,Z864⟩,⟨(R Z1282 u90 90),(R u57 Z2947 57),(R Z1282 u90 90),(R Z1282 u90 90)⟩⟩,⟨⟨(R u71 Z361 71),(R u98 Z1845 98),(R (R Z5294 u48 48) u112 112),(R u71 Z361 71)⟩,⟨Z632,Z2136,(R Z6808 u28 28),Z632⟩,⟨(R u20 Z982 20),(R (R (R Z2634 u52 52) u59 59) u179 179),(R Z7593 u28 28),(R u20 Z982 20)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160),(R (R Z4876 u48 48) u112 112),(R u65 Z63 65)⟩,⟨(R u65 Z431 65),(R Z1919 u69 69),(R (R (R (R Z5390 u26 26) u48 48) u90 90) u112 112),(R u65 Z431 65)⟩,⟨(R (R Z703 u94 94) u110 110),(R (R Z2294 u112 112) u124 124),Z6880,(R (R Z703 u94 94) u110 110)⟩,⟨(R (R (R Z1101 u21 21) u30 30) u150 150),(R u85 Z2761 85),(R Z7738 u28 28),(R (R (R Z1101 u21 21) u30 30) u150 150)⟩⟩,⟨⟨(R Z268 u5 5),(R u98 Z1746 98),Z4956,(R Z268 u5 5)⟩,⟨(R (R Z541 u67 67) u107 107),(R u7 Z1990 7),(R (R Z5525 u48 48) u112 112),(R (R Z541 u67 67) u107 107)⟩,⟨Z785,(R u62 Z2367 62),(R Z7358 u28 28),Z785⟩,⟨(R u32 (R u20 Z1193 20) 32),(R u120 Z2857 120),(R Z7838 u52 52),(R u32 (R u20 Z1193 20) 32)⟩⟩,⟨⟨(R u71 Z322 71),(R u98 Z1764 98),Z5208,(R u71 Z322 71)⟩,⟨Z593,(R u120 Z2075 120),Z5775,Z593⟩,⟨(R (R Z911 u84 84) u90 90),(R u121 Z2542 121),(R Z7528 u28 28),(R (R Z911 u84 84) u90 90)⟩,⟨Z1374,(R u121 Z2957 121),Z1374,Z1374⟩⟩,⟨⟨(R u71 Z365 71),(R u98 Z1855 98),(R (R (R (R Z5333 u26 26) u48 48) u90 90) u112 112),(R u71 Z365 71)⟩,⟨Z644,(R u98 Z2164 98),(R Z6829 u28 28),Z644⟩,⟨(R u85 Z1054 85),Z2660,Z7601,(R u85 Z1054 85)⟩,⟨(R u85 Z1490 85),Z3372,(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z1692 65) 98),(R (R Z4937 u26 26) u90 90),(R u98 (R u65 Z68 65) 98)⟩,⟨Z462,(R Z1923 u69 69),(R (R (R (R Z5397 u26 26) u48 48) u90 90) u112 112),Z462⟩,⟨(R u7 Z720 7),(R (R Z2320 u61 61) u173 173),(R Z6992 u28 28),(R u7 Z720 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R u62 Z2780 62),(R (R Z7752 u28 28) u52 52),(R (R Z1128 u94 94) u118 118)⟩⟩,⟨⟨Z287,(R u98 Z1752 98),(R (R Z5005 u48 48) u112 112),Z287⟩,⟨Z555,(R u71 Z2016 71),(R (R Z5567 u48 48) u112 112),Z555⟩,⟨(R (R Z810 u96 96) u112 112),(R u63 (R u43 Z2418 43) 63),Z7483,(R (R Z810 u96 96) u112 112)⟩,⟨Z1235,(R u120 Z2910 120),Z1235,Z1235⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z1813 u67 67) u107 107),(R (R Z5261 u48 48) u112 112),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z598,(R u57 Z2089 57),(R Z6746 u52 52),Z598⟩,⟨(R u20 Z926 20),(R u121 Z2550 121),Z7561,(R u20 Z926 20)⟩,⟨Z1389,(R (R (R u121 Z2964 121) u122 122) u125 125),Z1389,Z1389⟩⟩,⟨⟨(R u71 Z369 71),(R u98 Z1860 98),(R (R Z5353 u26 26) u90 90),(R u71 Z369 71)⟩,⟨(R Z650 u69 69),(R u43 Z2207 43),(R Z6839 u28 28),(R Z650 u69 69)⟩,⟨(R u85 Z1067 85),Z2664,Z7629,(R u85 Z1067 85)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z3390,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12194 ok12194)
