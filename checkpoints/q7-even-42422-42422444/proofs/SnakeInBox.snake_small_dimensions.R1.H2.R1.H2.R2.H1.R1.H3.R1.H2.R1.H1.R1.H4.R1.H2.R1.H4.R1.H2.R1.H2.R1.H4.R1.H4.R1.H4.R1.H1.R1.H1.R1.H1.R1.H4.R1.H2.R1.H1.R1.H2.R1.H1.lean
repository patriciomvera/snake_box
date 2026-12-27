import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s32941 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136348502523944) (lf 57349) (lf 57349)) (node (lf 88521223381137) (lf 119859251085402) (lf 88521223381137) (lf 88521223381137)) (node (lf 132505178579089) (lf 6124949611188743929864) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523800663) (lf 122058139484228) (lf 8523800663) (lf 8523800663))) (node (node (lf 83572078723204) (lf 136348502523976) (lf 83572078723204) (lf 83572078723204)) (node (lf 7449485359) (lf 119860458373196) (lf 7449485359) (lf 7449485359)) (node (lf 1794139) (lf 936849886690279432) (lf 1794139) (lf 1794139)) (lf 3293449)) (node (node (lf 14027071633) (lf 1080958478770372632) (lf 14027071633) (lf 14027071633)) (node (lf 136351858475160) (lf 7822338321638029361206) (lf 136351858475160) (lf 136351858475160)) (node (lf 6913024067) (lf 8781541973183208931348) (lf 6913024067) (lf 6913024067)) (lf 3227975)) (node (node (lf 10805780631) (lf 981902376980660310) (lf 10805780631) (lf 10805780631)) (node (lf 126458200121478) (lf 8634031101774372962380) (lf 126458200121478) (lf 126458200121478)) (node (lf 131407411962059) (lf 7674737335355692335136) (lf 131407411962059) (lf 131407411962059)) (lf 3506545))) (node (node (node (lf 1138823) (lf 14362402902) (lf 1138823) (lf 1138823)) (node (lf 15235063971) (lf 1080983768879988826) (lf 15235063971) (lf 15235063971)) (node (lf 14295916691) (lf 7674512142180183867400) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 130857454469230) (lf 2039929) (lf 2039929))) (node (node (lf 95117487743109) (lf 1080980467862077524) (lf 95117487743109) (lf 95117487743109)) (node (lf 62125695688745) (lf 119861129461846) (lf 62125695688745) (lf 62125695688745)) (node (lf 999919527894007962) (lf 1044943974328483848) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227925)) (node (node (lf 14161240211) (lf 918817891968155672) (lf 14161240211) (lf 14161240211)) (node (lf 140200551866543) (lf 9371999931821271629878) (lf 140200551866543) (lf 140200551866543)) (node (lf 195719848296484) (lf 1071957876451164182) (lf 195719848296484) (lf 195719848296484)) (lf 3211601)) (node (node (lf 120407194837147) (lf 14362001448) (lf 120407194837147) (lf 120407194837147)) (node (lf 129206375243971) (lf 8855473095452583051340) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507192090799) (lf 891813892429758502) (lf 132507192090799) (lf 132507192090799)) (lf 3359103))) (node (node (node (lf 1409392645) (lf 17046683659) (lf 1409392645) (lf 1409392645)) (node (lf 56628003282983) (lf 123157516910646) (lf 56628003282983) (lf 56628003282983)) (node (lf 52232641372183) (lf 1044919785072312328) (lf 52232641372183) (lf 52232641372183)) (node (lf 1720444884563509310) (lf 8781650087062056714310) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 385055) (lf 1080983766396960858) (lf 385055) (lf 385055)) (node (lf 12550824099) (lf 126458870415456) (lf 12550824099) (lf 12550824099)) (node (lf 123710025195735) (lf 101164465553420) (lf 123710025195735) (lf 123710025195735)) (lf 3211553)) (node (node (lf 954848892909928580) (lf 1277992) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 5033746499) (lf 1144037463137697888) (lf 5033746499) (lf 5033746499)) (node (lf 135805726957799) (lf 101165405077530) (lf 135805726957799) (lf 135805726957799)) (lf 3490139)) (node (node (lf 86321998758028) (lf 1117004865827602472) (lf 86321998758028) (lf 86321998758028)) (node (lf 1495237412451287052) (lf 8634112170965712289876) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1657386792661942320) (lf 122058139484202) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 10201653272))) (node (node (node (lf 581639) (lf 116560715481099) (lf 581639) (lf 581639)) (node (lf 26940786647049) (lf 16107651184) (lf 26940786647049) (lf 26940786647049)) (node (lf 9076798001593970114710) (lf 8781397851398063046664) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162371)) (node (node (lf 3288473613) (lf 1080992560946429963) (lf 3288473613) (lf 3288473613)) (node (lf 105015642841255) (lf 136355548954736) (lf 105015642841255) (lf 105015642841255)) (node (lf 193520556703776) (lf 8781397857995132813332) (lf 193520556703776) (lf 193520556703776)) (lf 3244337)) (node (node (lf 118209782210711) (lf 15033663584) (lf 118209782210711) (lf 118209782210711)) (node (lf 55531042086981) (lf 1117012562409111624) (lf 55531042086981) (lf 55531042086981)) (node (lf 132506789404901) (lf 792721499911225376) (lf 132506789404901) (lf 132506789404901)) (lf 3408231)) (node (node (lf 14966595743) (lf 13691617356) (lf 14966595743) (lf 14966595743)) (node (lf 7449731143) (lf 9150593986731289870426) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 936845484885573680) (lf 811091) (lf 811091)) (lf 1278087)))) (node (node (node (node (lf 548869) (lf 1409035) (lf 548869) (lf 548869)) (node (lf 8264866511433774596240) (lf 131953878990960) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1080987069898653840) (lf 7305541231908302716936) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 7986667575) (lf 936857586492899398) (lf 7986667575) (lf 7986667575))) (node (node (lf 221195) (lf 981896874993221643) (lf 221195) (lf 221195)) (node (lf 4228243495) (lf 131955086458956) (lf 4228243495) (lf 4228243495)) (node (lf 1558297154224275482) (lf 855758700554993672) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3244301)) (node (node (lf 1812111379) (lf 112160387203096) (lf 1812111379) (lf 1812111379)) (node (lf 104466155454618) (lf 8855355989767643299894) (lf 104466155454618) (lf 104466155454618)) (node (lf 15369789635) (lf 828747003898052630) (lf 15369789635) (lf 15369789635)) (lf 3408201)) (node (node (lf 10805780629) (lf 1144034162589548634) (lf 10805780629) (lf 10805780629)) (node (lf 44535120453641) (lf 8265105227498765598796) (lf 44535120453641) (lf 44535120453641)) (node (lf 15772434634) (lf 828759099465662500) (lf 15772434634) (lf 15772434634)) (lf 3424627))) (node (node (node (lf 1204363) (lf 15033491552) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 1117015864433901664) (lf 1351717) (lf 1351717)) (node (lf 14698569923) (lf 6124994647185017716744) (lf 14698569923) (lf 14698569923)) (node (lf 3080313) (lf 936857579513495620) (lf 3080313) (lf 3080313))) (node (node (lf 112711552868493) (lf 1008923973335646294) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030849709) (lf 128657222615126) (lf 132503030849709) (lf 132503030849709)) (node (lf 69825498701915) (lf 8191291192222633558024) (lf 69825498701915) (lf 69825498701915)) (lf 3227927)) (node (node (lf 10182981044251920580612) (lf 8265060162915189489688) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1144019321196298414) (lf 136351925076040) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15369781412) (lf 7674737329858134196246) (lf 15369781412) (lf 15369781412)) (lf 3375445)) (node (node (lf 120409073901723) (lf 15435874344) (lf 120409073901723) (lf 120409073901723)) (node (lf 1053954476615417994) (lf 9150666036628746534988) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 131407411994799) (lf 127555698212902) (lf 131407411994799) (lf 131407411994799)) (lf 3473791))) (node (node (node (lf 4630814725) (lf 954863185621057590) (lf 4630814725) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 131953610063926) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12618104419007622332438) (lf 7453205256490795139080) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17114718399) (lf 1044957173300052048) (lf 17114718399) (lf 17114718399))) (node (node (lf 1187975) (lf 1026943867054456843) (lf 1187975) (lf 1187975)) (node (lf 30239992635415) (lf 139653010145376) (lf 30239992635415) (lf 30239992635415)) (node (lf 140202699612375) (lf 127555697999884) (lf 140202699612375) (lf 140202699612375)) (lf 3195173)) (node (node (lf 30238650343447) (lf 139648446742568) (lf 30238650343447) (lf 30238650343447)) (node (lf 14161600707) (lf 1117021362931564650) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 1071957876719599642) (lf 128108608413863) (lf 128108608413863)) (lf 3375457)) (node (node (lf 2214846487) (lf 1035947767908483112) (lf 2214846487) (lf 2214846487)) (node (lf 114362968260748) (lf 8486484176279750525014) (lf 114362968260748) (lf 114362968260748)) (node (lf 132507192074417) (lf 936857579513495594) (lf 132507192074417) (lf 132507192074417)) (lf 83567715745803))) (node (node (node (lf 1630343) (lf 131953878499339) (lf 1630343) (lf 1630343)) (node (lf 1342097980609806346) (lf 14227767368) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 16711950551) (lf 909801896485928968) (lf 16711950551) (lf 16711950551)) (lf 3318163)) (node (node (lf 5435957257) (lf 85772107841560) (lf 5435957257) (lf 5435957257)) (node (lf 135802505322647) (lf 954865387798429750) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101321425) (lf 855785094202769428) (lf 15101321425) (lf 15101321425)) (lf 3522871)) (node (node (lf 7896026205551489900678) (lf 16107405424) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 97926681115941660810297348) (lf 1117018059967332424) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1117024664621465828) (lf 891813892027105312) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3391851)) (node (node (lf 12819095703) (lf 15033794656) (lf 12819095703) (lf 12819095703)) (node (lf 62128917192783) (lf 9372063002007264231514) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023651) (lf 1044943977012838448) (lf 2023651) (lf 2023651)) (lf 116558702215179)))) (node (node (node (node (lf 286739) (lf 128654404042763) (lf 286739) (lf 286739)) (node (lf 1008894837687255184) (lf 123156845822024) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 6107603027) (lf 8781280757807751200776) (lf 6107603027) (lf 6107603027)) (node (lf 16712130743) (lf 936859785516154954) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269899) (lf 1080976068271767563) (lf 1269899) (lf 1269899)) (node (lf 12819243183) (lf 119860995244116) (lf 12819243183) (lf 12819243183)) (node (lf 122610245066955) (lf 909801896486141960) (lf 122610245066955) (lf 122610245066955)) (lf 3162383)) (node (node (lf 10134659219) (lf 123155503644696) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 9150548930943806783542) (lf 1564735) (lf 1564735)) (node (lf 15504007331) (lf 1044923084546768918) (lf 15504007331) (lf 15504007331)) (lf 3195211)) (node (node (lf 12416458905) (lf 1144039660147687524) (lf 12416458905) (lf 12416458905)) (node (lf 1477224663142154248) (lf 9150548943038434689100) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 62129856929839) (lf 999900283352629284) (lf 62129856929839) (lf 62129856929839)) (lf 3424633))) (node (node (node (lf 1597587) (lf 15435874315) (lf 1597587) (lf 1597587)) (node (lf 125905692565667) (lf 1117021361992040554) (lf 125905692565667) (lf 125905692565667)) (node (lf 186922681647172) (lf 7674521149379438624776) (lf 186922681647172) (lf 186922681647172)) (node (lf 2040041) (lf 999913472794427460) (lf 2040041) (lf 2040041))) (node (node (lf 112711552966797) (lf 1080981567373705302) (lf 112711552966797) (lf 112711552966797)) (node (lf 131953275027600) (lf 123159932829786) (lf 131953275027600) (lf 131953275027600)) (node (lf 53332690001951) (lf 1071984263790706696) (lf 53332690001951) (lf 53332690001951)) (lf 3424537)) (node (node (lf 86321931657349) (lf 9150566928849641881624) (lf 86321931657349) (lf 86321931657349)) (node (lf 516145) (lf 1144026468021420108) (lf 516145) (lf 516145)) (node (lf 61029808136231) (lf 720660605593452570) (lf 61029808136231) (lf 61029808136231)) (lf 3490133)) (node (node (lf 8043618172539877081226) (lf 17046683688) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1679437) (lf 8265105231896812109908) (lf 1679437) (lf 1679437)) (node (lf 1144046262788374702) (lf 999890383050145830) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 9060024331))) (node (node (node (lf 10000375941) (lf 1026920777309929483) (lf 10000375941) (lf 10000375941)) (node (lf 819750800901554310) (lf 13691732044) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14967038151) (lf 6494001586253917896712) (lf 14967038151) (lf 14967038151)) (lf 1148553160883421374)) (node (node (lf 1433739) (lf 1080987063388209163) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503578662) (lf 139653278580836) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1144037465621479582) (lf 1044957168736649228) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3227943)) (node (node (lf 84023517438318590189256710) (lf 131952939335792) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1017928978064261315) (lf 1026932871938015304) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 131407143297191) (lf 828753601639006240) (lf 131407143297191) (lf 131407143297191)) (lf 3490145)) (node (node (lf 4228112411) (lf 1053968763756265512) (lf 4228112411) (lf 4228112411)) (node (lf 5436465227) (lf 9150593984532266614870) (lf 5436465227) (lf 5436465227)) (node (lf 16175145169) (lf 127558247759914) (lf 16175145169) (lf 16175145169)) (lf 981868290710913048))) (node (node (node (lf 40134926082057) (lf 117653516124167) (lf 40134926082057) (lf 40134926082057)) (node (lf 11812577444) (lf 15301640264) (lf 11812577444) (lf 11812577444)) (node (lf 15101239449) (lf 7305703361494888349704) (lf 15101239449) (lf 15101239449)) (lf 3482023)) (node (node (lf 9731940489) (lf 1144000077460652056) (lf 9731940489) (lf 9731940489)) (node (lf 9076626847213796245654) (lf 1035930181091246134) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101206689) (lf 127555698065428) (lf 15101206689) (lf 15101206689)) (lf 3522881)) (node (node (lf 13745439023113) (lf 1116992773615976502) (lf 13745439023113) (lf 13745439023113)) (node (lf 56630151028807) (lf 1080992560946430024) (lf 56630151028807) (lf 56630151028807)) (node (lf 136355549880550) (lf 127555698163744) (lf 136355549880550) (lf 136355549880550)) (lf 3162479)) (node (node (lf 53328528793625) (lf 16107536496) (lf 53328528793625) (lf 53328528793625)) (node (lf 62128917192777) (lf 9371981940512506298464) (lf 62128917192777) (lf 62128917192777)) (node (lf 1859763) (lf 909831590682116158) (lf 1859763) (lf 1859763)) (lf 136349911933048)))) (node (node (node (node (lf 1138821) (lf 1138760) (lf 1138821) (lf 1138821)) (node (lf 3422871587) (lf 1117004869317623884) (lf 3422871587) (lf 3422871587)) (node (lf 6107586579) (lf 6493920521460625080328) (lf 6107586579) (lf 6107586579)) (node (lf 16577781975) (lf 127557308973136) (lf 16577781975) (lf 16577781975))) (node (node (lf 9887797105876965343236) (lf 1026937269984591883) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16040583343) (lf 128657088397396) (lf 16040583343) (lf 16040583343)) (node (lf 122060489244874) (lf 1071931485487398920) (lf 122060489244874) (lf 122060489244874)) (lf 3293455)) (node (node (lf 10403111059) (lf 131951596797976) (lf 10403111059) (lf 10403111059)) (node (lf 11732696719070564040734) (lf 8855446061760190873654) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1876069) (lf 891813891356016662) (lf 1876069) (lf 1876069)) (lf 3391821)) (node (node (lf 1270031589404983306) (lf 12214255656) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 99739700883462732043010058) (lf 8855446073854818779212) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438291503) (lf 101166210170918) (lf 69826438291503) (lf 69826438291503)) (lf 3539321))) (node (node (node (lf 872488965) (lf 16107266160) (lf 872488965) (lf 872488965)) (node (lf 125355399856260) (lf 112162400469046) (lf 125355399856260) (lf 125355399856260)) (node (lf 14295916693) (lf 828747002958528520) (lf 14295916693) (lf 14295916693)) (node (lf 2089087) (lf 1044946177512521798) (lf 2089087) (lf 2089087))) (node (node (lf 253969) (lf 1008926172358901850) (lf 253969) (lf 253969)) (node (lf 3691405331) (lf 131956025983066) (lf 3691405331) (lf 3691405331)) (node (lf 69825364418639) (lf 7453232280287582666764) (lf 69825364418639) (lf 69825364418639)) (lf 3244315)) (node (node (lf 702645114753925252) (lf 8855473066865280729112) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 175926021586976) (lf 1144034164602814554) (lf 175926021586976) (lf 175926021586976)) (node (lf 13208400242012120989734) (lf 101165404864538) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3359067)) (node (node (lf 88521223348365) (lf 125351037042728) (lf 88521223348365) (lf 88521223348365)) (node (lf 44535388872717) (lf 9150566961834990714964) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856716849) (lf 1044957170481479718) (lf 62129856716849) (lf 62129856716849)) (lf 126452897726475))) (node (node (node (lf 1105927) (lf 1144014369970962486) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 15033909344) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430036119) (lf 7453232278088559411208) (lf 14430036119) (lf 14430036119)) (lf 2040049)) (node (node (lf 783713206245867654) (lf 1053967664244621323) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 101717107957927) (lf 139653412798566) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332689952801) (lf 7305631310497920057364) (lf 53332689952801) (lf 53332689952801)) (lf 3522857)) (node (node (lf 118207768879251) (lf 13691486284) (lf 118207768879251) (lf 118207768879251)) (node (lf 55531042021443) (lf 1117009263874179144) (lf 55531042021443) (lf 55531042021443)) (node (lf 8781695141208057757862) (lf 101165807517728) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3424613)) (node (node (lf 6375858207) (lf 1144046255204073512) (lf 6375858207) (lf 6375858207)) (node (lf 5302214727) (lf 8855491115348650704982) (lf 5302214727) (lf 5302214727)) (node (lf 1085498367650955440) (lf 936849889374634032) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 1116976279532273688))) (node (node (node (lf 79791760605869319544422404) (lf 123151745351691) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1433647) (lf 16643981384) (lf 1433647) (lf 1433647)) (node (lf 123159665344664) (lf 855785093397463048) (lf 123159665344664) (lf 123159665344664)) (lf 3178761)) (node (node (lf 10805715081) (lf 1008889885857480728) (lf 10805715081) (lf 10805715081)) (node (lf 12416630936) (lf 1053942375476953142) (lf 12416630936) (lf 12416630936)) (node (lf 6913040483) (lf 7453376399873705295892) (lf 6913040483) (lf 6913040483)) (lf 3227973)) (node (node (lf 88520954929301) (lf 136349911810120) (lf 88520954929301) (lf 88520954929301)) (node (lf 98531217821735768159698950) (lf 1144046255204073544) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630363545429098570) (lf 936836688792551456) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3408241)) (node (node (lf 6509830161) (lf 1008906383632629814) (lf 6509830161) (lf 6509830161)) (node (lf 101553901350691461298487312) (lf 9371981942711529554020) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8121147495) (lf 1071961177267748926) (lf 8121147495) (lf 8121147495)) (lf 117656804573224))))) (node (node (node (node (node (lf 90117) (lf 139647037456424) (lf 90117) (lf 90117)) (node (lf 123705863938201) (lf 123157785968736) (lf 123705863938201) (lf 123705863938201)) (node (lf 131956429430988) (lf 6493884492663606050824) (lf 131956429430988) (lf 131956429430988)) (node (lf 8523800631) (lf 15570763844) (lf 8523800631) (lf 8523800631))) (node (node (lf 83572548509830) (lf 139647037456456) (lf 83572548509830) (lf 83572548509830)) (node (lf 3154468903) (lf 123158993305676) (lf 3154468903) (lf 3154468903)) (node (lf 52232909905995) (lf 999900281473581064) (lf 52232909905995) (lf 52232909905995)) (lf 3326217)) (node (node (lf 14027202705) (lf 100065759117336) (lf 14027202705) (lf 14027202705)) (node (lf 16644513944) (lf 8043699250522946633782) (lf 16644513944) (lf 16644513944)) (node (lf 6913024035) (lf 8191291198819703324692) (lf 6913024035) (lf 6913024035)) (lf 3260743)) (node (node (lf 10268893321) (lf 1008923974744932438) (lf 10268893321) (lf 10268893321)) (node (lf 1035945575395639430) (lf 8855392030659290234956) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 130857656139978) (lf 1044943975939096608) (lf 130857656139978) (lf 130857656139978)) (lf 3539313))) (node (node (node (lf 1204359) (lf 14362001419) (lf 1204359) (lf 1204359)) (node (lf 12013854883) (lf 1026943871886327904) (lf 12013854883) (lf 12013854883)) (node (lf 14698602707) (lf 8191020976244990836744) (lf 14698602707) (lf 14698602707)) (node (lf 25233924214) (lf 891817184522174526) (lf 25233924214) (lf 25233924214))) (node (node (lf 112709673787525) (lf 1080980466318344203) (lf 112709673787525) (lf 112709673787525)) (node (lf 7583703087) (lf 123159664394326) (lf 7583703087) (lf 7583703087)) (node (lf 1826911) (lf 8781541966586139164680) (lf 1826911) (lf 1826911)) (lf 3277077)) (node (node (lf 7748434236364146507923) (lf 1008889885857742872) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200551866527) (lf 9372062982216054931510) (lf 140200551866527) (lf 140200551866527)) (node (lf 128108474425509) (lf 891795194289618966) (lf 128108474425509) (lf 128108474425509)) (lf 3244369)) (node (node (lf 102814874558611) (lf 14630469672) (lf 102814874558611) (lf 102814874558611)) (node (lf 129207314784459) (lf 9371981929517390020684) (lf 129207314784459) (lf 129207314784459)) (node (lf 140203907735783) (lf 909828290939273254) (lf 140203907735783) (lf 140203907735783)) (lf 3383707))) (node (node (node (lf 2483134469) (lf 100064618414134) (lf 2483134469) (lf 2483134469)) (node (lf 56628540153895) (lf 125356540198966) (lf 56628540153895) (lf 56628540153895)) (node (lf 65427317907479) (lf 828750301493461000) (lf 65427317907479) (lf 65427317907479)) (node (lf 1720444884026638398) (lf 1071984267951456326) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 647215) (lf 1080983764853276683) (lf 647215) (lf 647215)) (node (lf 12550824083) (lf 128657893703776) (lf 12550824083) (lf 12550824083)) (node (lf 140202833862875) (lf 891813890684928012) (lf 140202833862875) (lf 140202833862875)) (lf 3244321)) (node (node (lf 954848893111279748) (lf 112160655638568) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 5570617411) (lf 1144039662160953444) (lf 5570617411) (lf 5570617411)) (node (lf 131407277777095) (lf 936849887898239002) (lf 131407277777095) (lf 131407277777095)) (lf 3277151)) (node (node (lf 87971467526284) (lf 1053958868151468072) (lf 87971467526284) (lf 87971467526284)) (node (lf 1495239061920055308) (lf 9371999948313946046548) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 202317723467824) (lf 15570763818) (lf 202317723467824) (lf 202317723467824)) (lf 10201686040))) (node (node (node (lf 1122439) (lf 119859250413579) (lf 1122439) (lf 1122439)) (node (lf 1333091880732508196) (lf 16644522104) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 15101255893) (lf 101164196904968) (lf 15101255893) (lf 15101255893)) (lf 3195139)) (node (node (lf 5435957261) (lf 1117024658043895920) (lf 5435957261) (lf 5435957261)) (node (lf 105015642841239) (lf 139654083887216) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101321425) (lf 101165002211348) (lf 15101321425) (lf 15101321425)) (lf 3309873)) (node (node (lf 6715326495144419672198) (lf 15302099044) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 55531042021381) (lf 1026943867054456904) (lf 55531042021381) (lf 55531042021381)) (node (lf 136904835916005) (lf 7305703374689027883040) (lf 136904835916005) (lf 136904835916005)) (lf 3424615)) (node (node (lf 10671579287) (lf 14228488276) (lf 10671579287) (lf 10671579287)) (node (lf 7449862223) (lf 9371972930014716657754) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 999895880608284720) (lf 811059) (lf 811059)) (lf 1277963)))) (node (node (node (node (lf 155659) (lf 12483657867) (lf 155659) (lf 155659)) (node (lf 1008894837821505688) (lf 136351925502072) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 131956429430928) (lf 7674476113383164837896) (lf 131956429430928) (lf 131956429430928)) (node (lf 17114800375) (lf 999907981276201030) (lf 17114800375) (lf 17114800375))) (node (node (lf 352267) (lf 1008918475777507404) (lf 352267) (lf 352267)) (node (lf 7449468967) (lf 136353133035596) (lf 7449468967) (lf 7449468967)) (node (lf 1558297154224209946) (lf 7305766411889671651336) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3260685)) (node (node (lf 1812127763) (lf 116558433779736) (lf 1812127763) (lf 1812127763)) (node (lf 12752216218) (lf 9150503894947532996662) (lf 12752216218) (lf 12752216218)) (node (lf 15369789603) (lf 6125039690877872898070) (lf 15369789603) (lf 15369789603)) (lf 3457353)) (node (node (lf 10268876937) (lf 1035951070067343456) (lf 10268876937) (lf 10268876937)) (node (lf 44535120437257) (lf 8412679180088710447180) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 855785095276511268) (lf 1957999) (lf 1957999)) (lf 3252619))) (node (node (node (lf 1335435) (lf 15033524320) (lf 1335435) (lf 1335435)) (node (lf 55528088969251) (lf 1080989266438127716) (lf 55528088969251) (lf 55528088969251)) (node (lf 14698569875) (lf 828744803935240200) (lf 14698569875) (lf 14698569875)) (node (lf 2040055) (lf 999907975236206660) (lf 2040055) (lf 2040055))) (node (node (lf 95118293049477) (lf 1008923970718318603) (lf 95118293049477) (lf 95118293049477)) (node (lf 132503030833297) (lf 131955757547606) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332690034719) (lf 1044949471886704648) (lf 53332690034719) (lf 53332690034719)) (lf 3277079)) (node (node (lf 86321931657363) (lf 8855355973274968883224) (lf 86321931657363) (lf 86321931657363)) (node (lf 1144019321196298398) (lf 139650460008520) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 15571132580) (lf 8191246163922941165590) (lf 15571132580) (lf 15571132580)) (lf 3391829)) (node (node (lf 120409073868947) (lf 15704342568) (lf 120409073868947) (lf 120409073868947)) (node (lf 1053962173263995018) (lf 9372026965513663807564) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 140203773485231) (lf 1071957877524906022) (lf 140203773485231) (lf 140203773485231)) (lf 3506559))) (node (node (node (lf 9463472261) (lf 963870384875814966) (lf 9463472261) (lf 9463472261)) (node (lf 100617059360931) (lf 136351656640566) (lf 100617059360931) (lf 100617059360931)) (node (lf 14967038163) (lf 7674566185375712411656) (lf 14967038163) (lf 14967038163)) (node (lf 17114587327) (lf 8781650092559614853200) (lf 17114587327) (lf 17114587327))) (node (node (lf 1302673) (lf 1035951068658057312) (lf 1302673) (lf 1302673)) (node (lf 34638307581975) (lf 128658162139236) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245099679) (lf 891789696731480076) (lf 122610245099679) (lf 122610245099679)) (lf 3227941)) (node (node (lf 47830836387863) (lf 1409180) (lf 47830836387863) (lf 47830836387863)) (node (lf 15235342531) (lf 1144050657277231224) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526567) (lf 127553684144154) (lf 131407143526567) (lf 131407143526567)) (lf 3408225)) (node (node (lf 4228128799) (lf 1026943867054456872) (lf 4228128799) (lf 4228128799)) (node (lf 114362968260748) (lf 9150566962934502342742) (lf 114362968260748) (lf 114362968260748)) (node (lf 16175194321) (lf 127556636950570) (lf 16175194321) (lf 16175194321)) (lf 918817895927611416))) (node (node (node (lf 1122313) (lf 112155286896651) (lf 1122313) (lf 1122313)) (node (lf 10994736874783047434250) (lf 14362001480) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15101255833) (lf 936823494652805128) (lf 15101255833) (lf 15101255833)) (lf 3326211)) (node (node (lf 3288604689) (lf 10470227992) (lf 3288604689) (lf 3288604689)) (node (lf 7010591510958326464662) (lf 981886985562701878) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025113761) (lf 101165002424340) (lf 123710025113761) (lf 123710025113761)) (lf 3211583)) (node (node (lf 7896026205551422750854) (lf 16644276344) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 97926681115943860034904068) (lf 1053968763756265544) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1117024664621465828) (lf 909828290536620064) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3441003)) (node (node (lf 14966579351) (lf 15302230116) (lf 14966579351) (lf 14966579351)) (node (lf 53331750395977) (lf 8486529217773582450784) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023635) (lf 1044949474571059248) (lf 2023635) (lf 2023635)) (lf 117658214260822)))) (node (node (node (node (lf 548883) (lf 12214255627) (lf 548883) (lf 548883)) (node (lf 2617548835) (lf 139649520484424) (lf 2617548835) (lf 2617548835)) (node (lf 5704933443) (lf 5534689829625983565832) (lf 5704933443) (lf 5704933443)) (node (lf 17114783975) (lf 999910180299456586) (lf 17114783975) (lf 17114783975))) (node (node (lf 1663115) (lf 1144026463994478603) (lf 1663115) (lf 1663115)) (node (lf 16040468655) (lf 123159530176596) (lf 16040468655) (lf 16040468655)) (node (lf 122610245066907) (lf 936823494653018120) (lf 122610245066907) (lf 122610245066907)) (lf 3211535)) (node (node (lf 10403094675) (lf 125354526933016) (lf 10403094675) (lf 10403094675)) (node (lf 4228309039) (lf 9371909859828724056118) (lf 4228309039) (lf 4228309039)) (node (lf 15772442819) (lf 828753600967917590) (lf 15772442819) (lf 15772442819)) (lf 3244363)) (node (node (lf 12416393353) (lf 1409064) (lf 12416393353) (lf 12416393353)) (node (lf 1477224663142137864) (lf 8855419052257054507084) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 69826572574823) (lf 127555698196516) (lf 69826572574823) (lf 69826572574823)) (lf 3449251))) (node (node (node (lf 1597603) (lf 15704342539) (lf 1597603) (lf 1597603)) (node (lf 125905692565637) (lf 1144046258291196016) (lf 125905692565637) (lf 125905692565637)) (node (lf 186922681647124) (lf 8191029983444245594120) (lf 186922681647124) (lf 186922681647124)) (node (lf 16712016057) (lf 127557308121156) (lf 16712016057) (lf 16712016057))) (node (node (lf 6346382602072256233604) (lf 1117010364392734806) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131953275011216) (lf 125358956118106) (lf 131953275011216) (lf 131953275011216)) (node (lf 69825498701855) (lf 7305577262904345001996) (lf 69825498701855) (lf 69825498701855)) (lf 3490073)) (node (node (lf 117108525703317) (lf 8855446045267516456984) (lf 117108525703317) (lf 117108525703317)) (node (lf 516129) (lf 1144030866067931220) (lf 516129) (lf 516129)) (node (lf 65427854647335) (lf 747682203357724698) (lf 65427854647335) (lf 65427854647335)) (lf 3359063)) (node (node (lf 88521223397525) (lf 102266795638824) (lf 88521223397525) (lf 88521223397525)) (node (lf 44535388921925) (lf 8634040113371674230868) (lf 44535388921925) (lf 44535388921925)) (node (lf 1144046262788341934) (lf 127554489450534) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 100064618266635))) (node (node (node (lf 11074117765) (lf 1035927978913873974) (lf 11074117765) (lf 11074117765)) (node (lf 1035923583015338118) (lf 14228602964) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16577716439) (lf 828753600028393480) (lf 16577716439) (lf 16577716439)) (lf 2089209)) (node (node (lf 1302663) (lf 1117015861950873696) (lf 1302663) (lf 1302663)) (node (lf 11437512784544503578646) (lf 128658296356966) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1144037465621446814) (lf 828744804740546580) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3309863)) (node (node (lf 84023517546408279848181766) (lf 12215091254) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 46734143692867) (lf 1117004865827602504) (lf 46734143692867) (lf 46734143692867)) (node (lf 135805189808295) (lf 747685503637438496) (lf 135805189808295) (lf 135805189808295)) (lf 3514795)) (node (node (lf 6375596059) (lf 1080990361923141672) (lf 6375596059) (lf 6375596059)) (node (lf 5436465223) (lf 8634103164865969160278) (lf 5436465223) (lf 5436465223)) (node (lf 16175145137) (lf 855785096081817648) (lf 16175145137) (lf 16175145137)) (lf 1008889888475185176))) (node (node (node (lf 79790579942186610048679940) (lf 117656804573256) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11812577420) (lf 15435874376) (lf 11812577420) (lf 11812577420)) (node (lf 16711852185) (lf 7453277314084833198088) (lf 16711852185) (lf 16711852185)) (lf 3514795)) (node (node (lf 10805715085) (lf 94568200863768) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651826838) (lf 1053944579600760886) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843361) (lf 891794094777991188) (lf 1843361) (lf 1843361)) (lf 3547567)) (node (node (lf 18143619768329) (lf 125356809093220) (lf 18143619768329) (lf 18143619768329)) (node (lf 56630687899719) (lf 1117021358502264904) (lf 56630687899719) (lf 56630687899719)) (node (lf 136355549880548) (lf 1071957877122252832) (lf 136355549880548) (lf 136355549880548)) (lf 3285391)) (node (node (lf 2214797329) (lf 16644407416) (lf 2214797329) (lf 2214797329)) (node (lf 53331750363153) (lf 9150639026026098540640) (lf 53331750363153) (lf 53331750363153)) (node (lf 1728691) (lf 936853188446388286) (lf 1728691) (lf 1728691)) (lf 327691)))) (node (node (node (node (lf 1204357) (lf 13690830855) (lf 1204357) (lf 1204357)) (node (lf 6644097059) (lf 981902378054402134) (lf 6644097059) (lf 6644097059)) (node (lf 14430150867) (lf 828743704423596040) (lf 14430150867) (lf 14430150867)) (node (lf 16577781943) (lf 1071971072872398928) (lf 16577781943) (lf 16577781943))) (node (node (lf 9887797105876965343236) (lf 1035944471588290644) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1071961176731410598) (lf 131955623329876) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 122060489244826) (lf 7453376393276635529224) (lf 122060489244826) (lf 122060489244826)) (lf 3326223)) (node (node (lf 12013723795) (lf 136349643374616) (lf 12013723795) (lf 12013723795)) (node (lf 105015911309487) (lf 9150593966940080570422) (lf 105015911309487) (lf 105015911309487)) (node (lf 195719848542276) (lf 936849887629803542) (lf 195719848542276) (lf 195719848542276)) (lf 3457357)) (node (node (lf 1270064574955216906) (lf 1523752) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 99740291179273090748661770) (lf 9150593979034708475980) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110621361578709332299202606) (lf 828759099599880230) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3187075))) (node (node (node (lf 1409359877) (lf 16643981323) (lf 1409359877) (lf 1409359877)) (node (lf 1026915284114751620) (lf 116560447045686) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14295908500) (lf 693629113969360904) (lf 14295908500) (lf 14295908500)) (node (lf 69826438225983) (lf 8191291226307494019142) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 385041) (lf 1008926169741606923) (lf 385041) (lf 385041)) (node (lf 12550856883) (lf 136354072559706) (lf 12550856883) (lf 12550856883)) (node (lf 105784551419033653416149022) (lf 101164465340428) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3277083)) (node (node (lf 7822122132367603810436) (lf 9150638986443679940632) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1597507) (lf 1035951072080609376) (lf 1597507) (lf 1597507)) (node (lf 131407277777123) (lf 936833390257455130) (lf 131407277777123) (lf 131407277777123)) (lf 3391835)) (node (node (lf 720662262378037388) (lf 128649974579240) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1495239061920104516) (lf 9371954912317672259668) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 202317723713616) (lf 101166881308714) (lf 202317723713616) (lf 202317723713616)) (lf 131950455947275))) (node (node (node (lf 73735) (lf 12483354696) (lf 73735) (lf 73735)) (node (lf 26940786663461) (lf 15302344804) (lf 26940786663461) (lf 26940786663461)) (node (lf 16577650839) (lf 7674593206973476683784) (lf 16577650839) (lf 16577650839)) (lf 2040033)) (node (node (lf 1187857) (lf 1080989262411497483) (lf 1187857) (lf 1187857)) (node (lf 105015777091751) (lf 131957099724906) (lf 105015777091751) (lf 105015777091751)) (node (lf 193520556818512) (lf 828753600833699860) (lf 193520556818512) (lf 193520556818512)) (lf 3244331)) (node (node (lf 100615985504407) (lf 14228357204) (lf 100615985504407) (lf 100615985504407)) (node (lf 46734412161093) (lf 1117010363385823304) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076843046387410583718) (lf 891800691847544864) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3457381)) (node (node (lf 10805829787) (lf 12215222326) (lf 10805829787) (lf 10805829787)) (node (lf 6375989323) (lf 9372062999808240975958) (lf 6375989323) (lf 6375989323)) (node (lf 974947) (lf 999900284157935664) (lf 974947) (lf 974947)) (lf 1143997877296545816))) (node (node (node (lf 684626317392527492) (lf 126452897726536) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3288719403) (lf 17046683720) (lf 3288719403) (lf 3288719403)) (node (lf 136353804877976) (lf 101164197117960) (lf 136353804877976) (lf 136353804877976)) (lf 3211529)) (node (node (lf 11879456905) (lf 1143997876691861528) (lf 11879456905) (lf 11879456905)) (node (lf 16644513974) (lf 1080963973643829302) (lf 16644513974) (lf 16644513974)) (node (lf 7181475939) (lf 7674737328758622568468) (lf 7181475939) (lf 7181475939)) (lf 3342661)) (node (node (lf 84122774184073) (lf 1008918477186793548) (lf 84122774184073) (lf 84122774184073)) (node (lf 127008023044291) (lf 1144050653250650184) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630363545429098538) (lf 999887084515262496) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3441009)) (node (node (lf 10625756950164884619280) (lf 1053942379906416694) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 101553901350691461298454544) (lf 9372026978707803340900) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121147479) (lf 108863999754308) (lf 8121147479) (lf 8121147479)) (lf 123154362794024))))) (node (node (node (node (node (lf 155653) (lf 1409031) (lf 155653) (lf 155653)) (node (lf 123705863938193) (lf 126456320852070) (lf 123705863938193) (lf 123705863938193)) (node (lf 123159329734800) (lf 828739306377019400) (lf 123159329734800) (lf 123159329734800)) (node (lf 7986798679) (lf 130854232637508) (lf 7986798679) (lf 7986798679))) (node (node (lf 1138699) (lf 139646433034251) (lf 1138699) (lf 1138699)) (node (lf 4228243499) (lf 125358016593996) (lf 4228243499) (lf 4228243499)) (node (lf 52232909840411) (lf 127555697967112) (lf 52232909840411) (lf 52232909840411)) (lf 3178765)) (node (node (lf 1204243) (lf 12483493912) (lf 1204243) (lf 1204243)) (node (lf 105015911276699) (lf 8265060179407863906358) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504023779) (lf 6125012669280108625942) (lf 15504023779) (lf 15504023779)) (lf 3293511)) (node (node (lf 88520954912905) (lf 1144031963566293078) (lf 88520954912905) (lf 88520954912905)) (node (lf 44535120453701) (lf 9150539935839179931724) (lf 44535120453701) (lf 44535120453701)) (node (lf 15973834978) (lf 1044949473497317408) (lf 15973834978) (lf 15973834978)) (lf 3359091))) (node (node (node (lf 1335431) (lf 14630469643) (lf 1335431) (lf 1335431)) (node (lf 15235080355) (lf 1035951071141085280) (lf 15235080355) (lf 15235080355)) (node (lf 14430134467) (lf 1044916486537379848) (lf 14430134467) (lf 14430134467)) (node (lf 25233924214) (lf 936853181466968126) (lf 25233924214) (lf 25233924214))) (node (node (lf 95118293082253) (lf 1144030862041055239) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583703081) (lf 125358687682646) (lf 7583703081) (lf 7583703081)) (node (lf 53332690034775) (lf 7674755336560062316552) (lf 53332690034775) (lf 53332690034775)) (lf 3162391)) (node (node (lf 1220629) (lf 1080947480969412632) (lf 1220629) (lf 1220629)) (node (lf 140200551833775) (lf 112162668904520) (lf 140200551833775) (lf 140200551833775)) (node (lf 15571132642) (lf 936831191234412566) (lf 15571132642) (lf 15571132642)) (lf 3260753)) (node (node (lf 120407060603027) (lf 15033172008) (lf 120407060603027) (lf 120407060603027)) (node (lf 129207314768067) (lf 9150639015030982262860) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192058031) (lf 936849888703545382) (lf 132507192058031) (lf 132507192058031)) (lf 3408255))) (node (node (node (lf 4630618117) (lf 918834384642424839) (lf 4630618117) (lf 4630618117)) (node (lf 30239724199971) (lf 126456051843126) (lf 30239724199971) (lf 30239724199971)) (node (lf 12618104422856248672326) (lf 720650711733633032) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17114783935) (lf 1044949476315889738) (lf 17114783935) (lf 17114783935))) (node (node (lf 81605370723245044590002182) (lf 1144034160575987723) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 837769598262853778) (lf 131956428636256) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123710025195679) (lf 909828289194442764) (lf 123710025195679) (lf 123710025195679)) (lf 3277089)) (node (node (lf 1237015) (lf 123155772080168) (lf 1237015) (lf 1237015)) (node (lf 6644359235) (lf 1117019163908309094) (lf 6644359235) (lf 6644359235)) (node (lf 131407277777063) (lf 999900282681540634) (lf 131407277777063) (lf 131407277777063)) (lf 3318163)) (node (node (lf 1302559) (lf 1026938369496236072) (lf 1302559) (lf 1302559)) (node (lf 114912724082829) (lf 9372062998708729348180) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175194345) (lf 130854232637482) (lf 16175194345) (lf 16175194345)) (lf 819738704125280280))) (node (node (node (lf 1237127) (lf 125356808634379) (lf 1237127) (lf 1237127)) (node (lf 1333088032240467976) (lf 17047175294) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 16711868629) (lf 74771354435592) (lf 16711868629) (lf 16711868629)) (lf 3227907)) (node (node (lf 2214731785) (lf 1144046255808168048) (lf 2214731785) (lf 2214731785)) (node (lf 100617327796375) (lf 139654620758136) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843423) (lf 792714902841458708) (lf 1843423) (lf 1843423)) (lf 3359031)) (node (node (lf 7895918115861830975622) (lf 15436316774) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 97926090784102505085681668) (lf 1117015860944044104) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136905372803303) (lf 855785095008075808) (lf 136905372803303) (lf 136905372803303)) (lf 3457383)) (node (node (lf 12819095707) (lf 14362706006) (lf 12819095707) (lf 12819095707)) (node (lf 1712209) (lf 9371981937213971415130) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 127555160539184) (lf 679987) (lf 679987)) (lf 1278091)))) (node (node (node (node (lf 286731) (lf 11543830600) (lf 286731) (lf 286731)) (node (lf 1008894837821505680) (lf 139650460385406) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1728595) (lf 8190984947447971807240) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 127556637884486) (lf 16712130791) (lf 16712130791))) (node (node (lf 614411) (lf 1008918473160097803) (lf 614411) (lf 614411)) (node (lf 7449600047) (lf 139651667968076) (lf 7449600047) (lf 7449600047)) (node (lf 1558295504352788506) (lf 7674701293364533772296) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3293453)) (node (node (lf 3422740499) (lf 117657945423896) (lf 3422740499) (lf 3422740499)) (node (lf 12550815898) (lf 9150539923744552026166) (lf 12550815898) (lf 12550815898)) (node (lf 15772475619) (lf 828750302432985110) (lf 15772475619) (lf 15772475619)) (lf 3490121)) (node (node (lf 12416393365) (lf 1080987066341130336) (lf 12416393365) (lf 12416393365)) (node (lf 1477224663142154308) (lf 8634040108973627719756) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 62129856929895) (lf 891813892295540772) (lf 62129856929895) (lf 62129856929895)) (lf 3375481))) (node (node (node (lf 1597579) (lf 15301640203) (lf 1597579) (lf 1597579)) (node (lf 1315073083908046852) (lf 1144039661221429348) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 8043744303020015894674) (lf 675614715459846152) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130793) (lf 127556636950596) (lf 16712130793) (lf 16712130793))) (node (node (lf 112710479093893) (lf 1035945571099918422) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318457409680) (lf 136353804124246) (lf 97318457409680) (lf 97318457409680)) (node (lf 53332690001999) (lf 8781587002582412951560) (lf 53332690001999) (lf 53332690001999)) (lf 3293463)) (node (node (lf 117108257235091) (lf 9150503878454858579992) (lf 117108257235091) (lf 117108257235091)) (node (lf 1144019321196232862) (lf 954875283671515212) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1892455) (lf 1044943975268007958) (lf 1892455) (lf 1892455)) (lf 3424597)) (node (node (lf 6862900449933387776138) (lf 16107044904) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8634058123378647646346) (lf 9372062994310682837068) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1144046262788374758) (lf 891803990382641190) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 83571943604235))) (node (node (node (lf 10000343173) (lf 1008906381149601846) (lf 10000343173) (lf 10000343173)) (node (lf 127005875298467) (lf 139650191573046) (lf 127005875298467) (lf 127005875298467)) (node (lf 14430134471) (lf 1044923083607244808) (lf 14430134471) (lf 14430134471)) (node (lf 140204310388927) (lf 1071984268622544976) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1433745) (lf 1053965465221333003) (lf 1433745) (lf 1433745)) (node (lf 65424633159703) (lf 131956697071716) (lf 65424633159703) (lf 65424633159703)) (node (lf 1144037465621479638) (lf 7674737324360576057356) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3162407)) (node (node (lf 47832447000599) (lf 12483657884) (lf 47832447000599) (lf 47832447000599)) (node (lf 14161633475) (lf 981896874993221704) (lf 14161633475) (lf 14161633475)) (node (lf 127008828350631) (lf 1044949473094664218) (lf 127008828350631) (lf 127008828350631)) (lf 3440993)) (node (node (lf 6375612447) (lf 1080987063388209192) (lf 6375612447) (lf 6375612447)) (node (lf 13758972044) (lf 8412724221582542372950) (lf 13758972044) (lf 13758972044)) (node (lf 16175194289) (lf 1071965570347876394) (lf 16175194289) (lf 16175194289)) (lf 954846692946640920))) (node (node (node (lf 40134925950981) (lf 112159514787912) (lf 40134925950981) (lf 40134925950981)) (node (lf 97318390243469) (lf 14630469704) (lf 97318390243469) (lf 97318390243469)) (node (lf 16711868569) (lf 828759097586614280) (lf 16711868569) (lf 16711868569)) (lf 3350935)) (node (node (lf 5436088337) (lf 954848893110747160) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651925158) (lf 1008908583326974006) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101321377) (lf 891813891221798932) (lf 15101321377) (lf 15101321377)) (lf 3277119)) (node (node (lf 1253401) (lf 17046929534) (lf 1253401) (lf 1253401)) (node (lf 1630279) (lf 1080990361923141704) (lf 1630279) (lf 1630279)) (node (lf 131957033582820) (lf 936849888300892192) (lf 131957033582820) (lf 131957033582820)) (lf 3457387)) (node (node (lf 14966841503) (lf 15436447846) (lf 14966841503) (lf 14966841503)) (node (lf 62127843418185) (lf 9371972933313251541088) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023603) (lf 104465953226814) (lf 2023603) (lf 2023603)) (lf 123155772399712)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1523723) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 1008918478260535372) (lf 2885984291) (lf 2885984291)) (node (lf 5704933395) (lf 5903624711100845686792) (lf 5704933395) (lf 5704933395)) (node (lf 17114783959) (lf 127556906319946) (lf 17114783959) (lf 17114783959))) (node (node (lf 1155085) (lf 963886874261880843) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 125358553464916) (lf 12819226791) (lf 12819226791)) (node (lf 122610245001371) (lf 999873890375729160) (lf 122610245001371) (lf 122610245001371)) (lf 3244303)) (node (node (lf 12013707411) (lf 126454038577176) (lf 12013707411) (lf 12013707411)) (node (lf 8523341879) (lf 8855419040162426601526) (lf 8523341879) (lf 8523341879)) (node (lf 15772442787) (lf 855785094336987158) (lf 15772442787) (lf 15772442787)) (lf 3342667)) (node (node (lf 6789122479188201341064) (lf 123156845821992) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1663051) (lf 8486511192379956658252) (lf 1663051) (lf 1663051)) (node (lf 62129856897071) (lf 891802890871013412) (lf 62129856897071) (lf 62129856897071)) (lf 3473785))) (node (node (node (lf 7158066364012550996100) (lf 16107233392) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 94569074278532) (lf 12483739702) (lf 94569074278532) (lf 94569074278532)) (node (lf 1531270608053633044) (lf 1044917586049024008) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2039993) (lf 127558247759940) (lf 2039993) (lf 2039993))) (node (node (lf 7526974222789667537028) (lf 1144031962157006934) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1466419) (lf 126458467762266) (lf 1466419) (lf 1466419)) (node (lf 52232909938767) (lf 693631311247785996) (lf 52232909938767) (lf 52232909938767)) (lf 3162395)) (node (node (lf 117108257235077) (lf 8486529178191163850776) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228259873) (lf 981902378993926230) (lf 4228259873) (lf 4228259873)) (node (lf 13208400242012121219142) (lf 828753601236353050) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3424599)) (node (node (lf 88521223397517) (lf 981884780365135912) (lf 88521223397517) (lf 88521223397517)) (node (lf 44535388921869) (lf 9150548947436481200212) (lf 44535388921869) (lf 44535388921869)) (node (lf 1144045712696983726) (lf 7674737338654227218470) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 117656804573195))) (node (node (node (lf 11074183301) (lf 1053942375476805643) (lf 11074183301) (lf 11074183301)) (node (lf 1035927981061849222) (lf 14362820694) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14967038103) (lf 747672309497905160) (lf 14967038103) (lf 14967038103)) (lf 2089201)) (node (node (lf 1433735) (lf 1144037459715145824) (lf 1433735) (lf 1433735)) (node (lf 11437512784544503480342) (lf 131956831289446) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1144036915530088606) (lf 7305586274501646270484) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3408169)) (node (node (lf 84023517546408279781031942) (lf 1523868) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 55530236715075) (lf 1144026463994478664) (lf 55530236715075) (lf 55530236715075)) (node (lf 9076870068535266394310) (lf 7305658338692754096160) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375461)) (node (node (lf 4228112407) (lf 1080992560946429992) (lf 4228112407) (lf 4228112407)) (node (lf 6376005711) (lf 9371972927815693402198) (lf 6376005711) (lf 6376005711)) (node (lf 132506789224625) (lf 101166881472560) (lf 132506789224625) (lf 132506789224625)) (lf 1035911486239457304))) (node (node (node (lf 79791760533807327459983364) (lf 119855827861576) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11611177100) (lf 15704342600) (lf 11611177100) (lf 11611177100)) (node (lf 16711950489) (lf 7674638242969750470664) (lf 16711950489) (lf 16711950489)) (lf 3547567)) (node (node (lf 11879456909) (lf 10200875032) (lf 11879456909) (lf 11879456909)) (node (lf 9076653868811560468630) (lf 1116994974384062518) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101206689) (lf 936830091722784788) (lf 15101206689) (lf 15101206689)) (lf 3178821)) (node (node (lf 18143619751945) (lf 136351925371000) (lf 18143619751945) (lf 18143619751945)) (node (lf 98530627489893313900199942) (lf 1144042956669141064) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925227) (lf 855771894694527008) (lf 1925227) (lf 1925227)) (lf 3309935)) (node (node (lf 53328528744465) (lf 17047060606) (lf 53328528744465) (lf 53328528744465)) (node (lf 101553310987325458780586000) (lf 9150666047623862812768) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 135255098540210) (lf 999903583229689918) (lf 135255098540210) (lf 135255098540210)) (lf 9060286504)))) (node (node (node (node (lf 1335429) (lf 13690830859) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 1026938374328189014) (lf 11208532131) (lf 11208532131)) (node (lf 14698586323) (lf 666607516205088776) (lf 14698586323) (lf 14698586323)) (node (lf 16577650871) (lf 127558248497246) (lf 16577650871) (lf 16577650871))) (node (node (lf 1207006482650996746) (lf 1035944471856726100) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 1450033) (lf 136353669906516) (lf 1450033) (lf 1450033)) (node (lf 122060489179290) (lf 7674737322161552801800) (lf 122060489179290) (lf 122060489179290)) (lf 3178773)) (node (node (lf 14161207443) (lf 139648178307096) (lf 14161207443) (lf 14161207443)) (node (lf 105015911309471) (lf 9371972910223507357750) (lf 105015911309471) (lf 105015911309471)) (node (lf 195719848542244) (lf 999900282413105174) (lf 195719848542244) (lf 195719848542244)) (lf 3490125)) (node (node (lf 10404368998033136959498) (lf 589864) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 99740291233317385788735498) (lf 9150611993433217990732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192090855) (lf 855785095410728998) (lf 132507192090855) (lf 132507192090855)) (lf 3219847))) (node (node (node (lf 2483101701) (lf 16644137080) (lf 2483101701) (lf 2483101701)) (node (lf 125355869642884) (lf 117659958689846) (lf 125355869642884) (lf 125355869642884)) (node (lf 1761367) (lf 7305604282303086018568) (lf 1761367) (lf 1761367)) (node (lf 1720444884563640414) (lf 1044949476047454278) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 647185) (lf 1026940568519524363) (lf 647185) (lf 647185)) (node (lf 12282388643) (lf 139652607492186) (lf 12282388643) (lf 12282388643)) (node (lf 105785658228184424664121374) (lf 909804095509184524) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3326235)) (node (node (lf 954848893111279762) (lf 9372026936926361485336) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4765294659) (lf 1053965470590124128) (lf 4765294659) (lf 4765294659)) (node (lf 128108608643271) (lf 999883785980166170) (lf 128108608643271) (lf 128108608643271)) (lf 3440987)) (node (node (lf 87971467575444) (lf 1008918473160097832) (lf 87971467575444) (lf 87971467575444)) (node (lf 12248998395249496195084) (lf 8634103163766457532500) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 202317723713584) (lf 909823886718533674) (lf 202317723713584) (lf 202317723713584)) (lf 85772107710471))) (node (node (node (lf 188423) (lf 112162668904459) (lf 188423) (lf 188423)) (node (lf 22542605918217) (lf 15436562534) (lf 22542605918217) (lf 22542605918217)) (node (lf 118211661586583) (lf 8191102041038283653128) (lf 118211661586583) (lf 118211661586583)) (lf 1974497)) (node (node (lf 1140957193) (lf 1117019160485757030) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091735) (lf 136355146301546) (lf 105015777091735) (lf 105015777091735)) (node (lf 193520556818464) (lf 747678906567671828) (lf 193520556818464) (lf 193520556818464)) (lf 3309867)) (node (node (lf 118209782161559) (lf 14362574934) (lf 118209782161559) (lf 118209782161559)) (node (lf 55530505183301) (lf 1144031961552699464) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870068535266164902) (lf 909815090625462304) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506533)) (node (node (lf 10805829783) (lf 1523884) (lf 10805829783) (lf 10805829783)) (node (lf 7449731147) (lf 8412724223781565628506) (lf 7449731147) (lf 7449731147)) (node (lf 974931) (lf 127555698294832) (lf 974931) (lf 974931)) (lf 10469310471))) (node (node (node (lf 684626317392527492) (lf 128651921014856) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3288719399) (lf 116561923440716) (lf 3288719399) (lf 3288719399)) (node (lf 136354475983000) (lf 891813890416492552) (lf 136354475983000) (lf 136354475983000)) (lf 3227913)) (node (node (lf 14026940553) (lf 11543969816) (lf 14026940553) (lf 14026940553)) (node (lf 136351858475160) (lf 1116992771199664182) (lf 136351858475160) (lf 136351858475160)) (node (lf 6778806339) (lf 8191246162823429537812) (lf 6778806339) (lf 6778806339)) (lf 3162439)) (node (node (lf 10268893333) (lf 1080976071224852556) (lf 10268893333) (lf 10268893333)) (node (lf 117661100425350) (lf 8412670172889455689804) (lf 117661100425350) (lf 117661100425350)) (node (lf 1630363545428901930) (lf 127554086797344) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3457393)) (node (node (lf 88521357631641) (lf 12483657800) (lf 88521357631641) (lf 88521357631641)) (node (lf 132506252353741) (lf 9372026979807314968678) (lf 132506252353741) (lf 132506252353741)) (node (lf 8121147447) (lf 111063023042628) (lf 8121147447) (lf 8121147447)) (lf 125353386082344))))) (node (node (node (node (node (lf 286725) (lf 1409159) (lf 286725) (lf 286725)) (node (lf 725166411895472272) (lf 128655344107626) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 131955422757008) (lf 630578719186059272) (lf 131955422757008) (lf 131955422757008)) (node (lf 7986798647) (lf 909835988728627270) (lf 7986798647) (lf 7986798647))) (node (node (lf 106507) (lf 963882479503720524) (lf 106507) (lf 106507)) (node (lf 7449468971) (lf 128656551526476) (lf 7449468971) (lf 7449468971)) (node (lf 1558297154224275530) (lf 1071957875511640072) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3195149)) (node (node (lf 1543675923) (lf 10201137176) (lf 1543675923) (lf 1543675923)) (node (lf 12752216242) (lf 8486421108292781178934) (lf 12752216242) (lf 12752216242)) (node (lf 15772459235) (lf 693636808805924886) (lf 15772459235) (lf 15772459235)) (lf 3342663)) (node (node (lf 101715631349909) (lf 1008926173768187994) (lf 101715631349909) (lf 101715631349909)) (node (lf 40136939708425) (lf 9371900864724097204300) (lf 40136939708425) (lf 40136939708425)) (node (lf 15973834954) (lf 828753601907441700) (lf 15973834954) (lf 15973834954)) (lf 3391859))) (node (node (node (lf 1597575) (lf 14630871130) (lf 1597575) (lf 1597575)) (node (lf 1017911383462019235) (lf 1080987067414872160) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 14430134419) (lf 8781316786604770230280) (lf 14430134419) (lf 14430134419)) (node (lf 25233924214) (lf 7674737351848366751806) (lf 25233924214) (lf 25233924214))) (node (node (lf 112710479126669) (lf 1144030862041055243) (lf 112710479126669) (lf 112710479126669)) (node (lf 11216124826914795094032) (lf 126458199326806) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53332690034767) (lf 1044946173351772168) (lf 53332690034767) (lf 53332690034767)) (lf 3211543)) (node (node (lf 1243006692703223812) (lf 1143997876692123672) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 140200551833759) (lf 131953878499400) (lf 140200551833759) (lf 140200551833759)) (node (lf 127558718603428) (lf 127553415708694) (lf 127558718603428) (lf 127558718603428)) (lf 3342673)) (node (node (lf 120409073885339) (lf 15301640232) (lf 120409073885339) (lf 120409073885339)) (node (lf 981896882577490058) (lf 9371999943915899535436) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 140203773485287) (lf 999900283486847014) (lf 140203773485287) (lf 140203773485287)) (lf 3441023))) (node (node (node (lf 4630683653) (lf 918834384642424843) (lf 4630683653) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 128655075131446) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12618104422856248672278) (lf 7305631303900850290696) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17114718431) (lf 1044957172897398858) (lf 17114718431) (lf 17114718431))) (node (node (lf 1187979) (lf 1026943869403299936) (lf 1187979) (lf 1187979)) (node (lf 1499191) (lf 136354475212896) (lf 1499191) (lf 1499191)) (node (lf 123710025162911) (lf 936849886958714892) (lf 123710025162911) (lf 123710025162911)) (lf 3326241)) (node (node (lf 30238247673875) (lf 136349911810088) (lf 30238247673875) (lf 30238247673875)) (node (lf 13624729795) (lf 1144040761672581222) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288199) (lf 127555698114586) (lf 135805324288199) (lf 135805324288199)) (lf 3342687)) (node (node (lf 2214846491) (lf 1053959967663112232) (lf 2214846491) (lf 2214846491)) (node (lf 13960323274) (lf 8412697199984778100822) (lf 13960323274) (lf 13960323274)) (node (lf 132507192074449) (lf 909831583300042794) (lf 132507192074449) (lf 132507192074449)) (lf 83571943997464))) (node (node (node (lf 1368199) (lf 128655343566859) (lf 1368199) (lf 1368199)) (node (lf 1333091880732491784) (lf 13690830920) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14430150809) (lf 891787497708011528) (lf 14430150809) (lf 14430150809)) (lf 3260675)) (node (node (lf 3288473609) (lf 1144046255204073483) (lf 3288473609) (lf 3288473609)) (node (lf 105015642742935) (lf 918836590779400246) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101321377) (lf 7305703368091958116372) (lf 15101321377) (lf 15101321377)) (lf 3424567)) (node (node (lf 7896026202252887867526) (lf 15704752234) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 97926681079912863791333380) (lf 1080989262411497544) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136905372803301) (lf 101165807730720) (lf 136905372803301) (lf 136905372803301)) (lf 3359083)) (node (node (lf 14966579355) (lf 14631141466) (lf 14966579355) (lf 14966579355)) (node (lf 53331750412361) (lf 9150639022727563657306) (lf 53331750412361) (lf 53331750412361)) (node (lf 1666396739890462770) (lf 7674737344151785357360) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 116558702633044)))) (node (node (node (node (lf 548875) (lf 117659288002646) (lf 548875) (lf 548875)) (node (lf 1008894837821472912) (lf 119858310889544) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5839167571) (lf 1044912088490803208) (lf 5839167571) (lf 5839167571)) (node (lf 16712130775) (lf 1071965575314260038) (lf 16712130775) (lf 16712130775))) (node (node (lf 1155211) (lf 1053954470104891403) (lf 1155211) (lf 1155211)) (node (lf 11879702695) (lf 117661971955796) (lf 11879702695) (lf 11879702695)) (node (lf 12765570287405265141786) (lf 891787497708224520) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3326221)) (node (node (lf 5570224147) (lf 119856968712216) (lf 5570224147) (lf 5570224147)) (node (lf 104466155454618) (lf 9371900852629469298742) (lf 104466155454618) (lf 104466155454618)) (node (lf 15504007363) (lf 7305631311597431685142) (lf 15504007363) (lf 15504007363)) (lf 3162443)) (node (node (lf 10805780617) (lf 1144037461124431968) (lf 10805780617) (lf 10805780617)) (node (lf 1477220814650114056) (lf 8855401037858544992332) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 69826572574827) (lf 936849888569327652) (lf 69826572574827) (lf 69826572574827)) (lf 3408249))) (node (node (node (lf 1335443) (lf 15436144742) (lf 1335443) (lf 1335443)) (node (lf 10773348921001831055364) (lf 1117019162968784998) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1744981) (lf 7305586267904576503816) (lf 1744981) (lf 1744981)) (node (lf 16712130745) (lf 127556905418820) (lf 16712130745) (lf 16712130745))) (node (node (lf 112711552835717) (lf 1053959967663112203) (lf 112711552835717) (lf 112711552835717)) (node (lf 131953275027628) (lf 139652339056726) (lf 131953275027628) (lf 131953275027628)) (node (lf 69825498701911) (lf 1044957168468213768) (lf 69825498701911) (lf 69825498701911)) (lf 3326231)) (node (node (lf 117108525670547) (lf 8855401009271242670104) (lf 117108525670547) (lf 117108525670547)) (node (lf 1144019320927797406) (lf 1080976073238118476) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 56631493189671) (lf 6125039693076896153626) (lf 56631493189671) (lf 56631493189671)) (lf 3473749)) (node (node (lf 8043492070650799079562) (lf 16643981352) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1053962173196812426) (lf 8043744303011894837332) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1080995317913796782) (lf 936839987327434790) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 10470088715))) (node (node (node (lf 11074084997) (lf 1008906378532012043) (lf 11074084997) (lf 11074084997)) (node (lf 127005875364007) (lf 1523784) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430134423) (lf 828752500516749320) (lf 14430134423) (lf 14430134423)) (node (lf 140203773386943) (lf 1071984269562069086) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1302667) (lf 1080987064931844192) (lf 1302667) (lf 1302667)) (node (lf 11437260579116744491030) (lf 136354743648356) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1008928926708973726) (lf 1044943974596919308) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3211559)) (node (node (lf 84022336846697872777953286) (lf 11544002632) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15235375299) (lf 1008918473160097864) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941351) (lf 828752502127362080) (lf 135805726941351) (lf 135805726941351)) (lf 3473761)) (node (node (lf 2080595991) (lf 1035953265466703912) (lf 2080595991) (lf 2080595991)) (node (lf 13960323212) (lf 8486511197877514797142) (lf 13960323212) (lf 13960323212)) (node (lf 132507191877809) (lf 999910174259494954) (lf 132507191877809) (lf 132507191877809)) (lf 963853892201398296))) (node (node (node (lf 40134926016521) (lf 116557292929096) (lf 40134926016521) (lf 40134926016521)) (node (lf 96768634421388) (lf 15033172040) (lf 96768634421388) (lf 96768634421388)) (node (lf 16711950549) (lf 792708305771692040) (lf 16711950549) (lf 16711950549)) (lf 3449251)) (node (node (lf 5436219409) (lf 1035913686403563544) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925142) (lf 1026922981836488758) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843409) (lf 936849887495585812) (lf 1843409) (lf 1843409)) (lf 3350935)) (node (node (lf 18143619768341) (lf 1008906382558887990) (lf 18143619768341) (lf 18143619768341)) (node (lf 47834058006599) (lf 1144040757645852744) (lf 47834058006599) (lf 47834058006599)) (node (lf 136355080093924) (lf 999900283084193824) (lf 136355080093924) (lf 136355080093924)) (lf 3506539)) (node (node (lf 1318945) (lf 15704883306) (lf 1318945) (lf 1318945)) (node (lf 62128917192781) (lf 8855473106447699329120) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859795) (lf 891817192172601406) (lf 1859795) (lf 1859795)) (lf 128653330300939)))) (node (node (node (node (lf 1106053) (lf 1105992) (lf 1106053) (lf 1106053)) (node (lf 2886000675) (lf 1080976072298594380) (lf 2886000675) (lf 2886000675)) (node (lf 6107619411) (lf 6124985639985762959368) (lf 6107619411) (lf 6107619411)) (node (lf 17114783927) (lf 999913478834339920) (lf 17114783927) (lf 17114783927))) (node (node (lf 1206973497100812292) (lf 981901273039798283) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16040452263) (lf 126458065109076) (lf 16040452263) (lf 16040452263)) (node (lf 120410684874907) (lf 127552476184584) (lf 120410684874907) (lf 120410684874907)) (lf 3260687)) (node (node (lf 14161191059) (lf 128653061865496) (lf 14161191059) (lf 14161191059)) (node (lf 8523341871) (lf 9150566945342316298294) (lf 8523341871) (lf 8523341871)) (node (lf 8634112179769926238370) (lf 101165136642070) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3375437)) (node (node (lf 1269787) (lf 139649520484392) (lf 1269787) (lf 1269787)) (node (lf 58829979623499) (lf 8634085144969901506636) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324327) (lf 7674737337554715590692) (lf 69826438324327) (lf 69826438324327)) (lf 3506553))) (node (node (node (lf 1089541) (lf 16107044875) (lf 1089541) (lf 1089541)) (node (lf 125355869642914) (lf 12214403126) (lf 125355869642914) (lf 125355869642914)) (node (lf 186922681532436) (lf 693629112224530440) (lf 186922681532436) (lf 186922681532436)) (node (lf 16712016057) (lf 130857453862980) (lf 16712016057) (lf 16712016057))) (node (node (lf 7527046280383705464964) (lf 1144031961552699403) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3691405347) (lf 128657491050586) (lf 3691405347) (lf 3691405347)) (node (lf 69825364451415) (lf 828753600296828940) (lf 69825364451415) (lf 69825364451415)) (lf 3195163)) (node (node (lf 117108525670533) (lf 8855464059666025971736) (lf 117108525670533) (lf 117108525670533)) (node (lf 401441) (lf 1080981570796257366) (lf 401441) (lf 401441)) (node (lf 13208400242012121219110) (lf 792718200034115610) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3490135)) (node (node (lf 86322065875085) (lf 139650460008488) (lf 86322065875085) (lf 86322065875085)) (node (lf 42336231399437) (lf 8265123246295321624660) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974385) (lf 1044943976341749798) (lf 1974385) (lf 1974385)) (lf 123154362793995))) (node (node (node (lf 738671712145571973) (lf 1080963973643681803) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 1035927981531652230) (lf 14631256154) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16577650887) (lf 7305658325498614562824) (lf 16577650887) (lf 16577650887)) (lf 2089185)) (node (node (lf 1433759) (lf 1144037459110920203) (lf 1433759) (lf 1433759)) (node (lf 105015777091763) (lf 136354877866086) (lf 105015777091763) (lf 105015777091763)) (node (lf 1843297) (lf 828750302298767380) (lf 1843297) (lf 1843297)) (lf 3457321)) (node (node (lf 100615582834835) (lf 1278024) (lf 100615582834835) (lf 100615582834835)) (node (lf 55530505150531) (lf 1035944469373550664) (lf 55530505150531) (lf 55530505150531)) (node (lf 9076870068535266394278) (lf 7674593220167616217120) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391845)) (node (node (lf 6375596055) (lf 1144042956669141032) (lf 6375596055) (lf 6375596055)) (node (lf 7449747535) (lf 9371981935014948159574) (lf 7449747535) (lf 7449747535)) (node (lf 16174948529) (lf 891813893100847152) (lf 16174948529) (lf 16174948529)) (lf 1080947482513244184))) (node (node (node (lf 79791760605864921497911300) (lf 123154362794056) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96768634421388) (lf 16107044936) (lf 96768634421388) (lf 96768634421388)) (node (lf 136354475983060) (lf 1044931879700398088) (lf 136354475983060) (lf 136354475983060)) (lf 3383707)) (node (node (lf 14026940557) (lf 83567715876888) (lf 14026940557) (lf 14026940557)) (node (lf 136901614297241) (lf 1035927976699035702) (lf 136901614297241) (lf 136901614297241)) (node (lf 1859683) (lf 127553281490964) (lf 1859683) (lf 1859683)) (lf 3195205)) (node (node (lf 1261025489527668744) (lf 123155772080200) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 98531217785703672605851654) (lf 1117024657037197384) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076604459) (lf 891800691847757856) (lf 61030076604459) (lf 61030076604459)) (lf 3375473)) (node (node (lf 6509830169) (lf 102266796605494) (lf 6509830169) (lf 6509830169)) (node (lf 101553901283135817486237712) (lf 9372063005305799114848) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523817079) (lf 127556101013566) (lf 8523817079) (lf 8523817079)) (lf 116557292929064)))) (node (node (node (node (lf 1597573) (lf 14227767307) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 1026940573351444570) (lf 12013838499) (lf 12013838499)) (node (lf 14295916739) (lf 7305577260705321746440) (lf 14295916739) (lf 14295916739)) (node (lf 9372063017957162926262) (lf 1071978769453793374) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 86321394720901) (lf 1053958870366240852) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288719401) (lf 139652204838996) (lf 3288719401) (lf 3288719401)) (node (lf 120410617757850) (lf 8191246156226359771144) (lf 120410617757850) (lf 120410617757850)) (lf 3195157)) (node (node (lf 12013756563) (lf 1116994972370796568) (lf 12013756563) (lf 12013756563)) (node (lf 140200551866551) (lf 9371981917422762115126) (lf 140200551866551) (lf 140200551866551)) (node (lf 1603336999258325028) (lf 127555698081814) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3178833)) (node (node (lf 102815008792731) (lf 13690830888) (lf 102815008792731) (lf 102815008792731)) (node (lf 120410282221763) (lf 9371972922318135263308) (lf 120410282221763) (lf 120410282221763)) (node (lf 140203907735787) (lf 101166210383910) (lf 140203907735787) (lf 140203907735787)) (lf 3416479))) (node (node (node (lf 4630585349) (lf 17046757502) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 119858981978166) (lf 1368103) (lf 1368103)) (node (lf 52232641470487) (lf 7674539163777948139528) (lf 52232641470487) (lf 52232641470487)) (node (lf 1720444884563640382) (lf 1044957172628963398) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 647179) (lf 1053962166686400523) (lf 647179) (lf 647179)) (node (lf 12282388627) (lf 125359358771296) (lf 12282388627) (lf 12282388627)) (node (lf 105785658228184424395685918) (lf 828759097855049740) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3178785)) (node (node (lf 954846693886673028) (lf 11544002600) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 5033730115) (lf 1117015865373425760) (lf 5033730115) (lf 5033730115)) (node (lf 128108608643239) (lf 855785094605422618) (lf 128108608643239) (lf 128108608643239)) (lf 3473755)) (node (node (lf 87971467575436) (lf 1080976068271767592) (lf 87971467575436) (lf 87971467575436)) (node (lf 1495239061920104460) (lf 9150611997831264501844) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1657386792661942320) (lf 104465953177642) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 85772108619800))) (node (node (node (lf 319495) (lf 112162669420620) (lf 319495) (lf 319495)) (node (lf 26940786663433) (lf 15704997994) (lf 26940786663433) (lf 26940786663433)) (node (lf 135804653068487) (lf 1044926382142177288) (lf 135804653068487) (lf 135804653068487)) (lf 139654621692128)) (node (node (lf 2214731789) (lf 1144040758250029158) (lf 2214731789) (lf 2214731789)) (node (lf 135802505339063) (lf 139653681234026) (lf 135802505339063) (lf 135802505339063)) (node (lf 1585320401457250336) (lf 7305658332095684329492) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3178801)) (node (node (lf 118209782145171) (lf 14631010394) (lf 118209782145171) (lf 118209782145171)) (node (lf 55531042054213) (lf 1080983764853276744) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870067985174806694) (lf 828759099197227040) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359079)) (node (node (lf 12819112095) (lf 1409096) (lf 12819112095) (lf 12819112095)) (node (lf 6375989319) (lf 8486511200076538052698) (lf 6375989319) (lf 6375989319)) (node (lf 974899) (lf 891809487940780080) (lf 974899) (lf 974899)) (lf 1277959))) (node (node (node (lf 79174032212100) (lf 128649974579211) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228259887) (lf 117661435084876) (lf 4228259887) (lf 4228259887)) (node (lf 136354475966616) (lf 909828288926007304) (lf 136354475966616) (lf 136354475966616)) (lf 3260681)) (node (node (lf 11879587985) (lf 1026915283241828376) (lf 11879587985) (lf 11879587985)) (node (lf 136351858475160) (lf 1144014369366540342) (lf 136351858475160) (lf 136351858475160)) (node (lf 7181492323) (lf 1044943975133790228) (lf 7181492323) (lf 7181492323)) (lf 3211591)) (node (node (lf 88520954929289) (lf 1144026466008154188) (lf 88520954929289) (lf 88520954929289)) (node (lf 126457193447558) (lf 8486457149184428113996) (lf 126457193447558) (lf 126457193447558)) (node (lf 1630361895557480490) (lf 1071944679626932256) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3482023)) (node (node (lf 123705863954589) (lf 117660227829846) (lf 123705863954589) (lf 123705863954589)) (node (lf 123709085556881) (lf 9372063010803357253738) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523800679) (lf 114361557975108) (lf 8523800679) (lf 8523800679)) (lf 126452897726504))))))
set_option maxRecDepth 524288 in
private def p32941 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d0239bc7530e6d1cc63a987308e3b1d4c38e470d8ea61c323b2c77f0ed91d7e3bf87648e371dfc38d470b8efe1c2a3adc77f0eb5179e3d185e68e8f1e8c3b347458f461d7a377c6ef0e8d1c9e37787268df71bbc37d47438e8a1dd237bc7730e851b163b986c48cc71e7433146c98f3a1bda335c79d0d91179e3c285e6802b19ac00a46678cce0052332c6650029198e33180148cc3198400a4f49838e3d227a8c0f100963b9a789c0671e253a4602a8e90816f023c05b425180ce09421d4c09307510eb604983ac84b3019c12c425580ce0952129c06704a5095e033825686ff01a41bf416380ca058a0b4c06502d105ae032816a8107018c04140b5811e02d20b3c06502cd059603281649cb7024472d41af812206ba0d6c09103590e0603483809e9f0d1c741407f809e01fa7a6c0fd1de13d2e14c80d89e1301940258f089e93022408481989dff144c01a4ee981ce3bfa73ec04b01e2018c77446ed89d639f225ac4b7096a1bb418c4f478b8e3d16278840a870701a41c14f4389a2134c7a0c423093d3cfe2578a1a8e2b1bbc38a407b809a01ea35ac79b0d691a5e083816f029d01f6031807c818b1a5c062407d88d601f2792c05f1e4905fe08180d882f705fc032816500363c2203dc17b00f51a8e3b986a29dd716e41fb49d98dfa19e24eac6ff0e231e7438843ab81260eaa380c2ab01b11a560628eeb02a11a4606286910d2a1e6c3c586790e0201d4004837493a7274c4ea859713b13cf6033828f01b13cee1c583f49e7307440448f38800f0b2c0034f3982160b2c0aa409b8072026a79bc05b07120dda79ac71f07ed3b6e76d80c49e67016c0b981509ce713647394f318cfa1c8a779c691018908f611e82488ddb1bb406247878f3e1e1c2f34edf8baa0ac2370c05b04ba00f403946d38cfa1b82008c17301ca097c13e800780b63bcc3a286d3048e00440038ede9de7016c34086ad1de51bb634b87730dd93c9608581cf01160b2c0cc8f251e5f1aa435c4ee3802a031477186629e5b01940f5845502c91be63c586f88e0f1bbc383469b8d360312349c69301893b960628ee5033139ce06283fb1ce61a4234fc03b00b6039403a869f024d3cae02a8f06830f061c1814f2980b6037404b80751e4f19f43444f258216053a791c417094a1222790c4a517d93b4e0338ed29e3f10442184269811609a278ec2630dae1e5278dc63706051b7639386ef0d1d1a3636e87450d193c6607a826d05593c5e2fb8f15895219d2059c08f01ea09b40594f13851e094236bc77f0dad3b362088ecc8ce719cc3984ed3851e3b4a788c7a50e771e7c39d4f0f89ba3a6431347918f261e4234cc69901893c3639b87530f551cae3cf872a9e17180425786408f431e8c3d08ec28d3f1a7c3ce867a9e1303e40bf807a9e0f087411a4f05809e0202368c78b0da13c0e361867d8f1619f277fc05f04be3bfa0aac05d018a3bac0aa4f01820213c41074185809a061277fc03b00e51a1e3ce86868dbf1b7c1534efd9cbe1d52059c05301653bee0e38ef9818a026434dc6910f361a12336c707018a19b434d4ef78d2a031277ac78b0e013bce0398005029d3bc60278e789ddf024c06c4eed9dd60312371c6e301891aa63c586a89dd71aa43c586948dc71a5c355814e8cd319a437146a58f361a92774c16d00f53b5603980c51daa19e235dc7730d751b363cd86cc9dcf018c03d46b78f3a1ada37ec79b0df93b9635b8ee38f3a1a4a770c6bf03f53b6e76d86989dbf053c03986a50f3619e276ec79d0d3d0ebe04983ae9db7091c76cc6690da53b5e3d287698f3e1da211ec6d3018a19a434c4237846e007411e41b1812204640d846df818a1b7c76ac79b0d213b4e10e82509da3019c14a821d04a51df63d485bd0ce319c43be466f8cde1e443144ecf803e00cc11a4e6387ca0f1a374c09103610cae2fb8e6286530cac06b83288ceb0fc474e42258cea1ba2111c223044a17d2766c4331d971cc431386738ce61e5a33bc6770f413b260ae82f09d8f029c1e74ec58bf2188a761c5f70c8119de33b878d0c4d3b061f884da9d7f18141b984449d7b07b42694ebb8bee189a75cce8500693ade39684329d6b180c32046e58f461b92759c4db0e561e7c3a54eb183de04cc0de4eaf882e1222756c41108653aae0a682d29d53090c16847898f12179a396c7930e591ace33986b28e531ca439cc7a30e713a9e33786e705a51cce3d187329d4b1824751c14d088d3a8631e85bb1d3f1e843d187769d3b188c74dc4db1d331e443c9874c9d2f180c18a82d09d2b103c2184e93843e0c32040c06301013a4608a81389d1f0d1c1d34e8d81260d1c1d74e8b827200bc11c437d80d20dfc30c837c830b018c07c818500f93a2638186ab8ee61aaa743c37f0a7b14f42a385f49d0b087c11085f49d0701a41be4e818c6e064423f4e7f822e10b273ec1e1099d39ee07c8063031e01f2108c18908fd082e10880cb041501fe03180fb00fd39e6031807e9cef03fc1584e758dfa39ce3cd871e9ce30a4c2d943a781260e9a737c40b01961342736c1e1040d39ae312851d1cd31e3c3abc79f0ead399e1cb848c9ccb17dc2af858b1cc7189431f8e618f1a397e3d187a09cbb17ec3134e5b824206ba72cc5fd0c4d395e20f8421006939562528e53882e121a728c24304c52e6e1f683f11735) (ReplayFast.packedGroup 6 0x3e1e0498f86a17f0a742de50bd9c0a321c1c38e0ea177314c6cf83871b4142e6114851c8eb31d643bd50b787da16ea85ac09301221272859c5c7081542c672f863ea15f1cc421850ad811e00a400c8091027e0702855c3971ca942a630a84cea14f162c31f50a5811e0064015823904e9428e0478272a143023c04881c0a13f024c04783fd0795427627d851ca1370e5c24350998126024484a50978c123aaa84ac41d093d424e0478274a123006401582348a7714ec2fa508f8ce216ea846c019005608e2753c0930122108c26484a0844b17f411242d39d4e1e9a112c2d30c4e08943cc508b8f2e3962844c40b0795421e2548488a10b024c0488f409f3300e47cc5083811e024410181bea103023c04881be8ecf1d9c3d3507f8cda0dd283ec28f20f70874129439d87b20d041bc89d5073941e627384d2a0ef017c1098660a0eb042c34a5073a0520eba838c08d07b61d4a0ecc28903b23bda837c5ff0c7d41b60ef80d8a0d703fc834c1e101b1419e664804119e141960278ee68f431e843c6506389f639aa830c4110911417e7348624a0bb108c7fc505b89f6147a82cc0d920af024418650558b7a3ee633887948bbf3ee41ba42d59e221222167c2cf0bbe0b52670c27d05023382829c4850731414602a813e8d1b085c04b868d04d1413e066820ea09b1aec3458098a09716147465049852a0942823c11f0dd11a5602e86949e5f073c0cc8f2f02a1411628790438c3617d2820c0a904e540fe0f1811902d540f622883809ddb07247768152a0770c4418342b38e821eac39f87650b1e15e42ed863c855f0acc06682aea0730aec18350378162070a81ace5f0c7940ce27c851ca063103c219502f8e8a1d52816c7570a3940ae3a887aaa053108c24d4143822606b209ec143003604f2813c58f0c7d409607b8408a0470d1c1bf502181ee02da80fc71b0781407625484dc9f5b0e8c7d6501b8e561d5c28d85e1086140661b083c0a02f12dc2475015883a10ea7f5c0b11fd5404e05881a7038140460ae900f8c3a1182806c61d05dd3ffe7ff857ca01712bc26e50098bde1492803c4a31d85401630e815d05dd15f62c7857ca007141c2c15001874612627ffc7470e2d3ff639584af1ff71d2c26d4ff9834e126a7fbc4a909153fd63cb86269d6f3adc39e4ff38f1e189a7f8c13708753fbe285850900693fb621981251fd7070c1e781ef07ca13827f4c41d09313f9e046808b0af91c06154870083ff08140ff80d89fcb06340de4fe38a0e149a7f0c71b0e7d3f7e0468087077d3f76046808b1fa13f6e3118fd98f221daa1dfc3ef077d3f5e7918fd58e7a3f4e3c886269fa313ec2bf4fcf882212327e6c6150ca11c1602f87051dea3b64006cef7001a09227e5c08d07ba1d4a7e4c08f01e603627e3c01b04693f1602a823889d704042754fc38d0e1bfa7e0c04100ba037c04b86971f7f1a943424fbd8a1a160a7ddc03f070e0ddc7dcc9d900e93ede02580b49f6b108c24c4fb383c604640d64fb18926396a7d7c50d0b613df604b8f7d03f508ee2fa8e85006a142411d41d583aa0b2c0a74fad8846130424c4fab88aa05aa799c283042e3cca7b7c0e3008a3dba76dc08900be0a240e88eda9f5306e47d44eff8a2a3bfa1a5c34b069217d2772c08b050a3b927d4c4f504153e9e27a85d7056602c42044fa58ece1cf42434fa38822121a7d0ce9304713b7e0818ede9f3f0f543a94f9d80ca07a406c42ad85220ab27cdc03907160ee47ccc0751f2f3c9c04c4f958bae0ac2770c6a51dc13e4e28385249f2319741584f8f89020672275c4eb04193e361968f8b865e1b2e15d830c84d707b47a5422f842a09ac365822e9f1316cc2d88f878a1a16227c2c33d06e93e0e0b28f8180623a0a7bfc1fb01323df634386c085d30ba417185f49ef7141c2c44f79824e3dde35086889eeb14342ad4f039e0607ea7b9c64f1ec53dc601c80dd1e653dbe1dc80989edb06341814f6b9d0a08e27a2c5d101e63d127b4c6791dd13d9e2288e829ecb1d4c7704f358ea63cd27b1c2990b653d8674982349ebf0544797819c9ebb1a8c3334f5b8cfa01da7acc33d06ed3d5e27a820c9eab07a47a9c11102c53cee38f83f49e73193c14c832e9e6f063478d4f33812e1a341354f2983a61d4a77dc63305f53be614c8649065d1b2e36586da9de701347734e8b8ea2136a743c10108091e8e17981648f3f10441ad84308f3b18dc2b842f38c3a0bb2175c2eb0bda0bca3cdc0871df108f602f823c8f27037c77d478b80d23a1a3c4c0e91e751e161448f388d3f042434f477f810e3ca23bac0551d151a5e0e486968ee707247994011839200423b8c3d31e6d026e043809a8edb015411a407780b601da039c05b00e501e602d807880eb016c03a419981120662123c05f048d0676044819c86ef01841bb4097810e025a1cdc08d07350dd6030837486f301841bc419b8112066a124c05f0491054602e815082a701740a9414f80ba053a1ccc08d073102660438098813b021c04e426b811609aa1cec08d073901ee032807a8ecf1e4c3c447638f261d8a39ac7930e691b9e3c986e68d631e4c35847598f261d6238cc79f0e3119963c586648d971e2c36546a18f161a823a9c79b1de519863cd86608e1f1e6c3b846f38f361c3a378c6f30de11b6637986d88ea31d4c3a847418ea6)) (q (ReplayFast.packedGroup 6 0x41c0b78d89051609f465185c918e11f2e41a81f70f9520d6031806900ca30bc0e4860b0046005c1e7813900ce01a40318c5700ca30bc0db8c3d0b8a022408582fd19460b1c14581548f0b0fc441a466d81620f3a209c3e707e60fc43058389070a1e1447186290f1e1e343cb872b1cbe1d4461d88a911423a5421b843109ba177420a841308222304336816f1b721f5a336c8b10f76019c032806300b230cc61484c911ca190431e81cb051214c433683789b7305b40e481510d5e1c1c1bc852d0ae122a64548385071236e4233818d01a6018c64a910b887610742674db987e21e141c283891b72442c03280631859442e30588e30c521e5c3a886b3221607dc0bb47858f0a30ea7afc65509a130ee1c48063070a325a2d1c6130b451e161c2838901a6018c32a878509a632523c2c389070a19547af8785187532660c8820e8f0b0e141c483e707d60fcc1f883e50c16034c064806318f632543c2849508ce0f1c10787cb03ee311261dc3f307ce0e241c286550b8a3d7c240806700ca018c62a8c2d193230ec14580590112042c0e786930d6e06727afc0d300c6134464a478580c60e140328389185a11fc23b8e8102da063421e8453188a30740e4810702a21a9c35687110e861e142408f5f18761254648887786820e623c2c06300ca30b40e4806718aa034c01184d10c721e1461d86e910ee1ecc6448f3919320a2c83ac5310b351e16044878520ea3224145864f19311ece02c82cb05121ecc776510b82de13727bbc0d3019205b410788de9c7f02647bb81289b131a543da84670f5918be145827d190e1724636460b8c5e182c31b881700d2018c3e288a980c622a23ffc63700c6034c06487ff041e1f4c43788a98712220e1c28c7a8fff18dc034806308da22a444185650ffd220e3fd80d5019201a403188cf05620a9463683891bad1ffe46583730f8b3ebc63e460b8c5e220c305846501a603240b6820f00c6008c00b813f102e1ffc887910b02de3092305c81701a60324441816d041e18bc034806700ca38fc30584d30ffe443c44d910b029a36243e2855b0aba17c432782f4a21701940318c348fff01a403283891a5a05cc6c147c581a603240b6820f00d2442c3fc87ff0f8a0dcc6c1510b81a603240b6820f00e2443c0fb889b2216232a887c0631899442e034806306e63282441c62f110638fc06986530cb2134c2368db89107035406986350ca6443c197888310861f1c18a846d09a637d281ac3151be93eee01f807506ce1b2433d4ee389f2146a60ec069183a0e241c58cf2983b01a40318c1f070a307246fc06500c6237a0a4c14d1855051e0a481471dc53ebe1c4838b1bf53a2e7e180989c7f01a40318e3f071232ba6dcc7d307e21f5a66bc33d1f751b4e36982a68c17034c307860a909b1b241b247f7909a232c12187fa8c17182c269462f8fee18ba46fc8ad11be306c032806319a705bc61548df80ca22b40318c42915b22b40b9817519a522b666b81711a1921660118017027d1fde31a87f690a71964205484b82e635ba417c0c91043174420547f782da034c0648659041e102c41047c583ee1fea39acdb91c7e14c4727462f8c62194c03480670f8a11cc23688ad0c5e0bdc3fb8735109620bc2ae88530b1622d445486032215214e304806900ce15742c5883f221620a2425c06900ce2134425885910a618042ae84db0b161ff681a87488e6b14b439a82430ff922b623684730ca6443c7d788ad0ffa214a456c6531f5e443c069846d09a60354745832f1bea237c888860706e622b2888c3151105237e18a88de9f5f035403480670c1a156c2ae86591f5d22b606984d300ce22d445488ad09b61d2472f863d0a6236e2745c0691c151f163298635221e1f143e986530fb60c547458eb4a21f0354069806700ca0bac30882f105760cb2886ce8b0c81442e31e8e8b9d161eaa880c1a7037936260fb884c913707dc45445a380d2019c2d1855c90ef019c032831f05760bd2437c06900ca018c68c8c7d02e635a2424c25f04ba3622410c06500c6346c64081731ad91cd60338063104221ec465889b115a214c207860909b61d2c3a6872b0e6a10c4222838718bd2086410910110ee21bc42484daa20301a403383731b6d2126207874d0e6a3afc40b47fd90862134425910110911fde03480670ff61fe43fa87f7081e136c3a5874d0e561cd474a8ebf06be1ffc3fe91098a0a156a6c6c06900c631f412e8d8ca20f01a40318c7d04be375a882c017004a08e2881d0cd1ff544062078ebf09b61ccc3a450b3819242ca87fc01d04a1002633f870307120dd400480748e0b09f4382423d84fa08f287ec11f022a06f287dc2bb061143e60f190f788b2060c0b24f5b87ea3d6c39150f58df21c4a879c22304a143c60458c6aa1df1094876c34f0be905e60bc8164828706dc0a150eb8c9e0cd46464f5f839e042c0b78f5ea1d303c473c50e780aa14a2872c1bf0386044c37445818b02438e1a783a8a1c301940b2802901b100ae03382530056036286fc78f0eae146a86ec41b21b718742fa50d9809a020286bc35f21ab13ec28d50d3884612648118460a1a30d7428d50cf8952433c2f085dd0af23b5c31e50cf89520acc86250cd86be406a865c3a30799432638e875ca18f13bc1e750c58952121a861c58d09fe15e2860c0b104e5) (ReplayFast.packedGroup 6 0x91a614c06700d2337c13e828b19ce3404613c5c90f8114d62c985348ce719cc3144c2380d201942f785e908c130762c9831520dd3066278882e982f17cc60ac5ed08c1304e3398430981703540698657065d23761ef805903ae11043da883581ce097c13e87530d2a19e400280728f430554195470d81aa03247ca43438f423aea164c5310fa9001e00384ef0592018c1a1870d19520e1464a47c181aa0324158470d89ca001a2aec1a721f50d16231813e8687018c1648069000e139464f42c9800e0b24034806506860e2c1c3834508e213bc71d8d2909ce36040b987c0868b0e1c1c58069068a138c1668e0a868b01a40118017068a30ea1a1c00709ca0d0a299cd6d071235a226fcd77071235e21a1c069068638aa1a2c18d027d0d0e1c484ef1c610b360c68858817f37fc2718e00800f0b2405f82cd000e0e241a18cca800f02fc166800711960324033806309be317c64b8531070a0d1465844df859214cc05f800711960b34033806318a614c464390b30827220c6404007817e0b241668413000e0324033806309be314c63d83851902102c2ea856118da1fec12d9105189d137e29982c88827001c064806900ce018c2ac8c97070a0d166ca8caa800f01a41c48345000e328a1a2c387071203240348345081630ec1a1c18d06850d1603480670ff601c43e9818d185230ea166c2c9059a182c034806308fe063463e8faf08250b361a282c9017e0b341a143458592182c034806309bd0b3609987ec859301a416482cd183a33ea166c069059233f427180bf059215740318069183e019c66f80c9081617543868ce685930b241c38cf705920b3441783448e1b097c3fd4345870e0e2467a43438fa601c43fd42cd85920e2427284ef1a050b26164865b0c150b260318c2500c6308c41a82c908d6306c10d816d087a018c38688dc85931394358421b983a308210cc21b0432179a0aac53105163bdc77a837900260d141a18155059a0b2431185e70f1923760c88c14906b018c61184e500c6308c06985a38c1620d205fc0d300c6135c1f985a30c1602fc60d8c230d62064460a883502da018c61084d7087a3094386c06500c6304c0e480c90816019c60b8069183e01642ea90b31832309c67080eb07c214c40058379001e004c34a400b8e063bd43558ef700160542358c47f0d3322a423e40bf89ae182c2d1806900c602fc26fcf6d18f902fe26f80bf0c160c0a26fc3f30b4603240318c81081608f62e88c84817f182c1f985a3017e03240338063031a32046298c4f081632148598c870a6223742b09104817f168c1f9860b017e018c26f874d0f221ac40bb823d031a0624621423d8c521f6205fc5a3019202fc20585cb017e032420585d7047a14ce3058f6c847b019c032806318a630ac6438c6d042607241f0853104b603ac3d8823c8a5f1c343cb41478b8a16ca05fc06307e632a464082290c160634649833d009232ac0a380bf18ea174c1b8c5730ae204362828528817f01940318c310392019c62d821304b603ac05f810c828f018c0438089181630fc0db87ae821b09f402c86930d3208f43318ed90a6614bc086810f048e179c0a3878d0c461f6205fc06700c6316c13e80651862034c02c80bf07c20dc41ec8cad049232943678663021630fc24a90eb09a11e4e044879299b332646bc45a39b72182c7b68cd8800f019c03485590b16182c0648065031a381c1c38d271b6638cc20585cf0b4632646f280071af9381e305806700d215642c580c900ca38f46db8d2d0816173c2d18c991bd2360c003c0e704be09f40b981c9000e1f6419587da9b2b172c20548dd9b2a23726dccdb91c0e0e1c67b4e079b7215760348cfe8ab315742f485589b730fcc30580c900d2381c67d8db9081532ce1e28cb29b73019c0348cdf19f61754673825f1b71381e1f98387105e33d264cc0d3019232626dcc8011b2b3a6c3144d2f839234ba6c4c82f194533661f98ccb819201a461d88211947380c1c38e0c987b0ec4034806700ca01641c3803f1b4234646b4828b01ca072403986790cf63f2c3438e07078a02646614c3b9c1230ce1c38dfe985317546cf825f1ba91c16382800f06f1104e03484131c111e1603480671b42441c2ea8e0c8827032420580690ba238321f9c06900c6104c3e284130f0a0e2c0348e2b07e6182c614847701a6442a614c18d07e62396305847c87e71e141c5841300d201941f9816d1182348c0b98d769183034c064820e8f7701a40328d0f02e233621f9c78508260fac1f987bb118210f41c5806900ce019400b8025183a348c6d68191020e35dc3b986a70d561a1c33f86e11dd236546ef823504da026c66548e3860a0b12460c60b08fe22a620d843a914317dc31e47cb8746160a3ddc7850716104c1f383f307e2182c0c687d90fae18a43c687971cbe1d4426e87ad087a01a4033806500b2348c6d687bb1d8619543ed47bb85960a24776478587e2104c0318069193e1eec1f383f30c16034c3c2816d031a064460f8c470f9610f441ad10b08ed1f2e031806900ca30bc0e4810700ce315c34a828318cd1eee031806901a6023404487bb193630f424a8f5e8f0b01a4209806301a603243c2820f188d1e16034841300c63284031841300d2019461781c90c1611f421e847f00ce315c1f383eb07e60f943c287cb183e))) (q (q (ReplayFast.packedGroup 6 0x724083816f02a21aa436180ed03f5110e031806900ca30bc0038c7d002a090462381c9020e05bc0a886a90d861a9c2218c9d01da07ec1f9c4d907e5110e0318069188e03242028443008e323a221c3b10d0e018c0348065185e041c0338c5700b20b246048c8f078a326c19f8c67087f022c10b8662871f0104164c0df013109062798c98847b187417a421b8d421ae200ac06300d200540038065185e086c0b787b28437086c0318069002a10f40038125047a139432b8c9f0fb612dc80a87d0847b196c23d421b800e018c0348c7d002a086c0c88c9d188e03b40328c2f0392135c083806718ae01640fd86c30d521a5c0ea82c71816322a10dc4ef0029086602080df1c7d00560648015081617440318069194107d629281558bde10ea00ac06300d231f400a86370f9900560318069193a001c63e87c100ca30bc0c88c4703ea13641ea843f088603b40e4816d087a041c0338c57024a11dc4698155008e1f34311878d0432005446783ed111610ec2f585ef083a22e425b88d500d2019c01383c7075e15c42d3855e802b1edc02c85b7002a231c2b088cb0fee1fec16382410dc500561ae835507f21c9c00a41f580d2018c21e8007024a034c2d18c9e82ab188c297838e800f01a403180070592055410d823d03ea307c0c687b90f8310f431a847c8f73018c0348c99188e063442c830308ca226c3e741f580c620bc64b882f07be0324205806700ca018c19e8c25186a06342208c9903ae313462f85cb00d2019c031855919620164145853111961f543dc83791dea07d477b423d82aa032410d840b0592018c11e421b859201a4031821b082631f210dc2c904361f340c68637000e128c034806502aa1f023e9c06900c631146258385188d1f3603480631942325c1c28caa8f6b0e1462d470598de0e1463a4155859201a403181550e0a1ece2798c468e0b018c38284f318891c16277838500c613cc6254155859201a4031815518fa31ec1c284ef19010d16031806918fa0194615844107be035438386ef06f212fc29685310c721c146434155859201a40318155183e3cdc65042cd89de32720aac007059213bc0f9844102a907ce0328063185a0e14618415582aa0b24277821b004606341a24155859a13bc32e86570c6a22d445985f70c4e1e5433881f302a9086e031821a83e71fac336880e82ab22c43da800707be073416480591842221c0c683ed0f9e16ec0f981548f0b3ee42dd47058b8e16ca166c2c900d2019c0318c5718aa0e142778c5a8593001c251806900ce0b24382838b0f0a368466f8db51b6e063427782cc8f0b1ecc27787b3059201a43c287cd105e32646c147cd80d236223c2c7b30192102c2028705007e0b24003806903de1f34651878510de42cc61e8e0e8f9b073407280c908161014034806500b21f3466a8cff02e630a485985d51a02339c1f1825f00e619e4838875319f2021c65947cd894618d40c6806900ca1f0623f87cd08f91ece382838b059201a47048cfb1e6e38f2165c2cb00211e860b98f0300e51c16164800700d237ec67987050f421ecc2798d768f6701a46fd8e2d0c6e38a4679818d00ca348c0b987d90cae19743e087db0fae377c2dc833506551e860348e29031a019469188c109be13640b987d28e0b01a41648dfb19e6063400384a30e0a0b34716479d8a0a1492382c2c900d2019469184f11aee05cc1f28dfb19e60634716838d0c6e1c2c3ec84358f2a18a2164c435059201c40b68389070e001c03287051a4a33d42208cad0ff11c162778435859205b41c48387000e128c0328ccb0f3a10d40b982cd1a4d10d61668c991af90b3631b8ca508f90b263d08389070e001c1ef80c900d2019c03180590f66075c22082c91876328c6cf82cd081642cc2ea90bd1baa14c4073825f0e0a20d2166c0671b3e11040eb83df00b20ff427884351ace11ac23a80e511621ed446e88b302aa18a47dc85c08593001c1c383890f421ecc03382c9031a337467b879d08d630fc46e8ce48593001c1c383890f421ecc22081d707be128c3e782cd05920ff46568cf485931eb403380590f3a0b246d78e33106a33f661f8de085931f3c3d6806900ce01646528db3106a37942e78559059238da652c06900ca18dc23f87cd887232923ceccf5105e33da166c007070e0e243d087b308820f7c0648435081633d41c383890192001c1ef87a10f66110421a840b1c66128c3e782cd0f3910d63e781d709ae11a423187d90f9a18a43c7872b086a1054208815119c312ec37786ae859b01a4032861908c210e416647b3819201946928d270f663366277840a8f670ff441747a199c21ecc78d8389070e032403480651876345c3d0840502e613c46b347b3870e0e2467087b302da06343d0c7a119c20e241c38007019201a403380651876345c6cf840711ba17546ea47a199c20e241c380c900d21ecc3d0818d08d6101461d47b3819233d42e884068f43001c251843d19c20e241c383df00d2019c0328cfd1bfe34946d7863703ae32b423f843908c2187430a8cd900b203940b987ad0fb21ecc3d087da868b005c1a24cfd819232b42024ce187120e1c00380c900d201946518cf71c66349c0c68405088213c46be81730f9e32b623188589843221c0648063080e22c41f68c20994b118430e82fe987f174c3e042478426) (ReplayFast.packedGroup 6 0xa9c00a81f300c60194064840b0ba230d2153c4ef002a001c0f9c06503e60e1c1c48d24848b0e1465441d58e961382061c6770c7900960208f7e800f009400380bd8c6a0c0a034d0550c45016624084ce801b12540d74007801a00940c8816d000e041c00a80c900ce018c02c81d500d2104c21f8443039213bc20283b1078a02f462a8c6f180e09f4075838f0d0e0b3205ec0c9080a0f141d881c9020e018c02c833d008e0dbc251860b048a030c05e83e1059a1a1c1648c0f21663042122c0c9080a0f14031824507e6303a122c0c9080a0ec40e4806700c6016406f8245054e317c6288281216631821b7c047067a019c031805909ea11041b78c0d048a317227ac1c9020e019c03181510d4e1a1c1648c011806303413e83df09e914be23084768887018c62683f381920fca21fc015001a01a420981d5004a06440b68007020e019c03180590886312462c8c9118e6072419e804701d609f4166843f18d113d60e480eb0d29137e11a852888870054012800d00d2104c0ea819102da110c00344ad879a1012221c10709de0324031840b095a072426f844301d6174463b44df8ba2019c0318c7704fa317a256c0630ba23132221c0c9080a0ec4205834107b2034c03180590d2a0b3421e84410e220e6424084cf0ba232ba209c413011a03240318443078a13bc20585d1194d110e06483528827021c0648063181e0fce2e88cd880d30054006806303aa1c1401281910fa605b400383f300d209f4075806321e2018c6498047067a0724034810700b20b3421f8c6a859b1a9c166869287e70054006806900c60754382827d004a06443e980eb039205b4003838507e607ec0e4810700c60164209808b18c90a9e08386950ea610f434e82a688271b0c35f86a90ea60b361b7815083ab00343868c3f0f9901a603380630f6a3152006c00d002a0e1c012819100ce354c034870d001a01a400a8387000e00940c8816d020e03246be8d610c6e3ba412f827d0cf21a943878801017e07541a18d7b1aea200c271864f081635fc2db83e120e900360348015070e001c0b680c900b20b3400684ef0816175c064840b0ba23792166c069002a0e1c27782cc868b021c0468cb8859b032420580670ba236ca153c2a7025101a600a8389070e001c012819102da019c0348daf070e0e2402c800d19fa0e241c38e32801b072407281071dd2097c13e86790cfa1a94366877306e60dbc00642a7885e11da034c38700d2137a145c411182500960128007024a237c2798f76804b005403180250826018c03280251856019c6298015000e04946428c7b067a0a2c35686af0d561d0c38382a7032a310c3d681c9059a135c271834519050b3603180651856072400a8c8500ce314c064806900b2102c859862f0baa42f463683e101d60312153c01500c631ec19e8c8500ca30ac0338c5301a6032403484f1081642cc2db862f217a0f84298859b06f218e421e844120f2320a145c063004a321460c8063004a005400380651856041c0928195188607240a8843d08820a2c47242458082021c08381c90592037c34486850d5219943a98245029d0a2e0318065004a30ac00a8007024a06543e7844109c6320a012c0691946009407280e701ba00541c48c3f1bb232fc7a28d5e804b00541c480691876001c0128015070e035403480671946367c7748edf1ba9009603480251945090670f8e130aee370205fc1d708820542012c6790d4a00541c48387000e01946ff8d17020e009427880bf1ace11043b94025802a0e1c0338d9f071237fc3408669019201a4031840b216616dc2ea90bd1baa0a0412f82a6802b03240348015004a09047d78ca305163822120c24100490a2e27a8820804b01a4012828b059a358a1a9c4ef08090b3661f8d828517001c012801500d201946878107024a1eec0338d551dd219ec76e803b00b204a46bb8353087e356a012c01500d201941458025059a0724694838b1a450b3600a800702ea01a40338065059a36d46948de71dd2097c13e87b109590b3600a800702ea0394034806707160fcc0fd86c30cfa0b347748dac859b01a46ef4025802a0394003803b00d2049406a806700ca009416683f30886368468c81c90f42070c78c8d8c88870b341f980150716001c0ba80e500d2016422181c903f61b0c3548697058e0be417d8e2d08ea1ffa1f9c4d707e5110e0348065187e34b2166c28b00d230fc71e402585161ebc00a800702ea039402c80250b460b3422184d70a5e07341ea8f648b4701a40338c3f1b6d0b360348283059a309c6e540258f5e01a40338db5004a0a0c6e4402580ca01a469480671b6a05d4072803b002e009425686e11b2e08d41368ccd0d1a3722256c1c9020e05d4072803b00b219e433d867f0d4a1d4c76e86c50ee604a40fd843d085e135c256860b08ed14be3df847108d611d43f387eb0fe2103c274c5fb088a1cdc7fa444387e61fb2145c28b0392019403481cd1a5613a403280690192102c2e88d2c8517005400380c909de1014205844305160ec403485d10bae05d401d8ccf1bd20b247938ee8851703242058405078a01a42e885d70b96390c145817501ca01a402c8e391bd23f2c7b444438192102c03480670ba236da166c28b0506373200ac06900c6001c63e80150482311c22182cd09ae018c0348065185e)) (q (ReplayFast.packedGroup 6 0x432428f4225844a1ee44a54d8d869a43b26bdc033003e35ea6c4c4ff0b2e15e26bfc1a70abe17ac24d47c18f820ea40198d7b869e137a407c0530169089632c880f044a35ea407c6551afe0894407865d12c135fe112880f12ce089440784d71b12339c4b5896d0bee189c3c68e5f1afe254c18a8cb11e16162c2cb895d12ca14142b08d609aff0aec1868307092e0c44785863f12ba165c6bf89649b1308944078967044a203c4b58225101e258c4b6895909f636061b0851b1cd23aea6bfc61b08c2057423f48b3a03622ca6bdc80f12b535e628285610a4d35d628285610a49358630c85549a4b0aec8224c7b98f62b7a673c347075130a62f98308982b26a44d889ab0b2e41ba407c1a709360d341d442258f7205166928e8d0cb219740a283af069a30520a2c95b1ac20c4432a865d1a4e19646928e8d072a339c18685f3056a17b42f882bb1df20cbc154829504e617642af8efb18521f446bb847708c205146ba880f0f1e1cec1128a41185a29326bbcae515ae30ec53c4d759576089451f4ce79a4a339c0d74d638cba11da6b0c65d0cb234947468307061617cc16181af182b305423b4d5b835e3e2a60acd5b03ca07a460a830c9ab70c1c18585ed03c611826aac1db1aa7077c1854d2d85760c741834d2b861a34a618381e5035d349e1e285d704e5349632e8093073e1edc32a8967035206ac24b86590fc225b43808d2504e2087c18383111d0a25ac195859712ca186423b4d258e0200d405782729a4718542fa4d198c32157a687c65908f9340e09780349a0312dc2434cff827210ea67ec4b7018533ee2528674978f12bc5e34cf9803e0eba67bc471022604e2440c007110121f6003887c99eb0dc42954cf38c42197a673c031075d33960f2832c99bf1cec7fd4cdd8062007c09f4cd9882232ce0588c9c98af2b8c5648ad914f616348618cb318ad33567628ad8999f19b414e83e50dc13336277866c9997009c1d74c9d993a18a2632cae118ca2b1a65cc5710a4932ce3a387769963180c18a863e995b07f406c4cab8bb6188a652c0b118021494650c34f075d326e18f8c9a993b1e3c3cb872b0ea23fb2396c411185a1cf439d872d0e963fb2634cc2d18d21cec092874b1fd5326e30b86509933184c2af4c97869e1492649c033075d32467ea8c2c9173315445c87a691971d9418888ca991f078c08c81ae98f70c545234c738cea29d2635c101081531a661684111d6d319e2be85f71fb5319655d87f115c91dae337876a98c30c440cb830898bf158c3ce4c5d8ed2316e3bc85ba98b318dc6214c5787e216ea61ec4b7187931562ff85930c79314681985bd04b614da625c3f114e931263188524988f040c1584c45863a0bba61fc60d0aa930f61b98e409877165c85e4c359bb2357c26c8dda96db163c2cb8b6c975f12a42578bae98630d34018860f08c243bc15d8162985f163c2cb8ad4985b10448624c299532309e55b8ac315ba2b7c5f9c41117e64312612c431088a0e1426d4c21806a0b0c60fc4270be93066230815908fd1ca62088fcf0e5210c25e7c4b7179d2dbe17a82fb16dd304e213815f201d30462cb832a981f406c3c7486f90de25825f9c5f71fa92f9e5f38bf2981b175c1e74be789522f9a605ce5f0fa930260778f34980f12a41a14c038a4a30062e883ce96df065423e4b6b8e721d2259dc01f0471239639c8fce91bf040c1e748dd81ae083a46ac4e11d3218a2331c66316e1234e2c7832a8cef17dc33b8f0a919f15f42c7876511971ea431f48c79cc23962460c2330a5122e63c88eba85a3180c18a82d0916b164c83748b38f1e3aea40bc007102d22c67ec8ec4915f433444dc78f0c51222e2578aa4910f0cdc270486f83ee23aa42cc11302810b4612182d0906b2cec2cb8b40905f2b542cb8ae2901f3aec72c8a4c900703a47ad480181be3df23ffc1eb1f551fee0e88ee48ff303ac04b402581be009229ac5ff0a690026074800883b3017c0ec4319850a0c62031c08f00c51fde02180988fe3163c86747ed83c241e23f5c10b1e5d1f9e02080968fb7105c80b47d981c63e6a34fc1750d3d1dfe01c877e89eb0f4427a443f831e10fa209c1e7082500360f3800c82f307740bc47d7823243e23eac3151d691f4e0f68f3889d70784275469780ba1a5a04dc0dd01350b3629f82cc8fa3012c87447cf83ce3ec23e6d01507551f0600f83a88aff13fc2bf47bf8bc212323ddc1a709391ee60d387b789361ed62f9830c8f670fbc26d47b1811a22bc72a88be8f5f069c2d147ad85760bb23d0cfd51ca91d0e38e87808e1f0a3c12b470d805e006c11c46918d22000c00785de8e0b087412a46e38be2156a370c5c31f7218a2366c5f305e11ae60278f068d5b07b432784d08d3b1324814468d80aa0502340c36120b519a63318b6f0b1a2dd2331c5930b1e2daa031c06301e23d2a317c1831ea1178e0788fb68b47107424d459b8a2200d2061c5f7018513d619f83b30731110e2a1837e887f03e40414413892a13421f9c5130742160a1f0c0ff1f22083a1b7c1e9065d0b462c9863f0f4e1b9c3b182d10bc614da166c5e90bde088c147825285930cf41e983b9008a3dbc3cd868902963bd41ba42a781f6020a0f9c081003e3a0a00ac5f909f2437c3124007854e001c00a82c9070e019406481f30816174469342c9800e) (q (ReplayFast.packedGroup 6 0x867e5802108ca19646088f2f18ae3edc2018b7118ca340c72483f11879315e6248abd094a2aba5b8c4031e5e158c31b85ad1c96315c2d68a8715be2dc456985931c35392e5558a8915722b6c5718ad5094a3df2681ca87156e2aa45b884a51c9131965558a8915722b8c53b84b707d6392262bcc3d07e2319455e8a8d072e315a632c58f1c96312625784a9154130f65338a6b202e29b2608c65918922c861e383cd014e102a010cc3d182200846328d03164241e2681c2bb1dca415c6814b219d362c844fa858f1d76030c3ca84a90ce22a045af85ba9d372a2455c8ae314ee12a474d8eba96432b6c5908a7515be3c5455b507995062b0c5648ac514de163c75d878587da1e12010cc3d083610ec60880210a4a14a409b9107058208d2010c41b087604dc83c80211a05441e20d85f50c3215c2608cc3d083610ec09b84671aea437c68184df0a4a14a42e28f050582119c20d8ee505fa17d422b8c11220b35dc56e4d03883610ec09b8d0321f3034c2688c22982340ec4f689ef182227d2878c5f10582137a797cab115462a0c5618ac9158a0e5c79750ed91a627d278cd075061236b60ef81bc98cb2b7455d8a8b072e319261ec65f08fa133478c8d75026610ec20685ef0be6107c292830d070617140cb90ed15ba2aec5728aad1b5a29e461e8ad6a1db3354876878e99ab3aec66a50ed8e7627bc4f08e6713cd3c661a78f18a1d717ec67d50e981220c2a86fc0c7019e083c84050cfa16600d4864c1a3061942ce16082c3006942be2858226a0f31424681808f1fd941d60de81c101e6083a80bc3ef1feb0e5c7cd4fed875e0f327f5c41f0caa0ebc1e383cd1fb703dc2054fd383ce133a7e5c41d034e1ebc21d81371e72134c2298fb1061a17c426f4e9b87d63a6a7dcc58f11413ede23284cc9f630b0428585f49f570e5c3f84f9b894a337c72a4f959262119c5e54b5f87de0fac5af4b7187de0fac5b84f918b2e40ec8374f8b8b1e16ea79bc5f70b1e3cda7bfc5f709523a727bec3971c593c661e383cd0ba214942f785f11e320c32681c5ef0a161424681843a9edb065c7334db99b7214927b4cfd30ef53d7e25b88a09eb7415475d4f4b8b2616ea7a2ce830ab53ce60f6830a9e6f1e143134c4999423122797c417096e0acc2434f13896e18f277dce8504693ba60cb848c9a03105c6804ed983de06f274cc1971c770aec18f830899270aec18f8306964317dc2fe8b20869f19741a78c931c73196456e4c93869e3a6471c8ac3156e0eb41a681451926195456f4c938bee12a44b3843b0266324c48b4e3182c61182654ce311c760e1c6544e99869e259c1a78ee913dd38e60a287af12ce0d3e32c834e978f12a45e34d27862a3c2a1a7ce3907560d3c74c8d270cda25aa74cc34f13e5381e099847c9b132c5c18a8be89ac3186c28885f497a312dc2548bd0869f38e41a783aa99f3186423e4c9383ee3c3a465ce991d7505de0388176869f195471c8c93069d22c62f785eb1db10d3e1a78ee9028a024c71c8ccb069e33e472b8e8d072a358427d843b119625b445889651d761e3c3ab87690a3a15e4114858b04e2174c78985589ac325b44b183951aea3aec3c787691b122592465c2bb1c0e044c186434f828a38e432e8ccb0126252c6c08efb069e27ac4fa8f1b1cae0e5445885f709f6232c4f6434f9d1a0e542e885cb075e0d341a7843b0266343c4fa88b11ac227b2465cff119963a340498395079e10ec09781b7006a0d3c618858b0af2232c1854c31861a17b42af8c31052a0c2a77dc2bb1df53c6e05683ce9e3306dc21d4efb875e0d341a7843b21ba04cc6874eed87d6136a774cd270cd93b9615d90dc9db309342af4ed7896e2f3275bc70d1ab5390e2f883069c7305143d7896b1c7205143d783951aea19544b288b112d9390630c85f49c7338e40a287af129538e671c81450f5e25aa71cc145083a126c0d487af1c7138fe15d831b060d38e632a80930fc2258c4b6870109f617dc71c82709c7b107471bc05508753186254873d0f4e3fdc340cc611d8505163408a990cb205125f9c2bb0c2217d2112d05f21a9051632a8225028a0eac5f98d80828b1a0454f8a9d0bee2a5427d8e3713c6051405882751c7308a47354e37844a0eaa716cd891dae3242340c6550d0138a61af90d7215e1d72634c40f179530c6128855e8d0319643404c2788da30c2340c65d044a1a041ca8c268d03196432e82250d0231a46c0cd7b075d329618890389923165c2ff863c98d31a041128bf3075522c64588d8897e705141128ca48e5b0d8480d46818d0208941ca89f513ce27a45f989f28d0338a411283950d0205143968abb18d22b1a396c5f7044a0e540a280b104ea08a4648872d20c62afa648d06315651a061ca8c91159e2a2c3408aba9923324455f8a830d022ac2648c5f71c5a13ec6488d81150138b62fb8c9115651a0620886809c5308941ca896d15a22af45728ac908221a046598a8c8d030d84218872f0eb61c6c34083c10452025413a4e0785760c3469681ae9bf7183c2fa4de9856a0c326adc1af1ab60c2a6e6c4af0c79372e3a2878c9b9313fc5604c2589f217e47354a458bf2291239bc7510e6e1cc4300840f095e30926dcc5f1061936de15d8db58c360bc26d9c4970be936be06b82069b5b2b942cb8ad69b2f165c5604d958782) (ReplayFast.packedGroup 6 0x286c23388fd03ee3f5464989f50bee12a47874fd588ce23f40fb89db1cb21e5c3a884dd09c212a44fa89df07e244d250dcf110042286c2fb84a913c60d0c1888309032e3f52758cf11004244ac7588e3b032e3f5c4f24eb193ea27947588feb209d44ae78880211d4a44aa758c3110612065c7eb4ea593ca276c25284171cb23f5c3c68797032e1ccc3a88ea509ba3ac447e512b9e2212040108a1b13c60ade89582b6a26f10d428e4f11a252279a463c8c70fa9286e15c89f48c17069c15c85f305760b0c8928ff9093e42142658ed901aa033430589fb0752007c80b80b7031206fa351c4252089199e2548f771e223ad215cd119057227a21b1c6dd07e90ae650d823b13c6008415c89e713de10441b18c9313b50d8e27d85fd1cb21e3c3c382b5060d0ae6188831f056f279c4f78809100a276c20884fb0bfa39643c787970f321d5c39587870ea21bc486b8f1f08660adc15c836106b20d8c33286670e461a8c09381f70672137427084ab094e03bc1fb82a31ded44d632a89f0a2671bcc34244358eb610d27eacfd520c139a67348628a263128c2c58650a25f03bc2dc82810dbd286e4f489e3004244bc50d8e3b032e18a43c7873b13ca3c8c4f34a1b96e244bc4f389db13ca39642528a1b0f1e1e5c092873b0ea23c8c36dc6db09b944be4f781a71c762dc427d89db13ca3964207878d0bce0ad48944021804227ca894c1a7061939a6734909c9437189c3c7872b206210cc2088a1aa22f0d7400a505ba22e416a5a7c36106be2d3a893c1a7083a0c3424f8ff1225142c685887768977031437b84baa09f180420b84b705aa19025c4c4b717113cfe05681c293f7069c1cf91272165182e1078db8804327a401089eb0c1619644f8460b93de413c30584a913f613ec2c78f3f082244bc39d8f77032e1b2c18689db056a180c3c3512f8ef21e942de83310c853cfe23289e28c17182c4f34de9854a16f24fdcde9032e1964305904f13e23cfc4f389e50c023c8c3a087ab0faa3c2c31e83110b1e40e44fd47fd8ffa13726f4d1190ca6182c6f4904e9e7f12a479f4de98d96315c4f784fb13ce276c4f286030faa105c3d28de90f0d44b626c8df2a2570c544ed504f8ca627d26a9c1bd1aa641d22bdc4fb0af5182e32981a70c16413c211849f061a0ea4161801f202e1194236813ea09f069c895460b834e194c896908520ba108c26584a3093e182c1cf830d057642cc0568ed9224e413c0df512d834e194c895c7b5224944a61cf90b2a24f04c405681c0a24b069c7fc8f3909a5448e1af8f1ea2431d642e1510387e2440a88fc0f90385316e8668c5a89ff13fc303858d223b090c29b511b9b1a0eba88cc02113d542560d3909491ff07dc47f51178e721d5288ac34b0705422600e802f2111407e1f683ba8e7f407c39f4db9837a06fc0a2c051027d008601081a7028a18c46dc4fe587e21b827ebc5fb1fad00867f28020a2270a943705079a0f2136a888c4251a45398e1ca8e6299bf196455c4ccb8b7a332c3bb466f99be121a010c0210cdd443e21285f4a217163c7ad5107872a3f3a878c395078d422e0cb8fca9997397c7c840218c62008432c8f15199500864f0802121153ff67fe8e94a11727a44f389e31ff6277a844c13f202d3ace1ad83eb1d663c7a843c4af18a941e63a887809fcb194c0a24d038b1e32c2665cfb71996340c2924f5d872e430a765c1911fc91d163a28776828b19bc0a28eca9db30cbc1854ecb834e0c342f987c1093d2dae1ad8e948deb128c82e46db832e3b62134c2b9056e3d740934215842a199436d82688cc3198437a83668cdf0514010866f16d63b2c5458a79153a2aec8218adc9d970514010866f16d641e44f389e113be10441ad8ecb1e3e0e5c398908b148d3fee208835b07d63b2c78f83970e56221c7fd50798042278a5b5ca8314de29045638a9316d62ac2821c41120853b2e1ad83eb1d95410e1ad83eb072e3b2e21883bb0e361cba5b5c35b0e7b17f47658f1e8cdf324c15d814516d627a43378a8b15ca29e455d8add072e0d6c1f58c2d1fc20eea337c9e70cde1cf44fa89ef13c20e5c6164b6b804229f454f8a6915222a64549839709520fac7f58b6aa02f06f40e080f3016d08f60ae823c9fd7065c1864fcb8822399a394c35b0e513ec628290429eef104484347c780ca3ddc00381950f8d340e2858509219d08ee264905c828b05146818fb10d3a3edc11d4fb1834e051432a8ccb034e3edc7d885250a56142c11a4fb1834e3edc0cf865506e208d47d8803305820c847f680a720b13ede00f80ad1fd93ec611a8f7d85820c1a0a2cd03028a197a797c5f915b105160a28db9180202b411dd0f10619051601081a7033e13440d18091028a0f341e380ad0ba2149429585ef0be217a4611823a9e2b023c04980c721113a6e8598306999703246654b1f8bee17f42fc8b1e9c9705941754ccb9996102c1e344df8066007c28484de9a07008423b4c6587de0fc4533488795be12a455b40218042194c4434b219e46129466f48878042221c20e87af09923042443c0210caa324c59089e913e627c44ed85fd0c461e543cb86710ea227841f788870b8530f627f858d0af52dc62fe85fb14792c860108655164232842948b710836008430a8fb11fe208d25b5c4db16d6122a5b8cb711823381c21d4b719fd6))))) (q (q (q (ReplayFast.packedGroup 6 0x387c1ee8bb4a2870fac2704bcb8cba11fa5d8c4af17952ebe5d78bb09923136c1f58a4e967b3aec06187970ea220d470d84dc95e73aec1a1878d062a397c5798c9115e120d641a8b3c9c370ccc1a14b499692165c5a24ddb9c3618ec6f942cb9a3a369c6ed8c831bea0b2c6b75141836a04640ca513f84c2096c629513d8b9a09c289dcc851bba44e612f8da8a26b187421382bf0be93afe20b84b71d7d2bae575863ca25f35c46428d1f1bee37741658da89c972a2c5638a9d157629e47258eb2a24f070c0e081fd0dd143f625180c2891b2b1c55d84a909192bae6588aed09522baa82acb7b06b62f1281ac61d1d9140465468a9f06b629ea145c629157a0a2c54f4edb81620f2a755c15d05d53a962f982ec9d2f11fc80884769c972aec25b8aac9b77243c25b890c976f0a944d24bb1976212dc5db4cfd9b3621246364bb5a06a2ed2656c5070a512ed66418df51b4e35146ed8d9101ce21241098eda95eb0c5457a4b1782c2403a586cb7907d62eaa57ecb1716162c3457e8eb316352eb63088b5a822f045408b85f4895717dc2554b918322070a5adc2bf05d908061008cac934307840de47b7837e06240e044ed902e00d2011c50700461492262c2431d2d051e08981be8047008c0a38c5f040b35d432f4147840a051a246c48d098a030c53c8a9d15163acc55d44c594f62af45468eb3153d123656380c31591081601185a10919008e28385250a0e162432e84ed0192081401182330462162c3db85b30a861312263c06501a60cb417544c58c36197432d8a63102e024c530862920aa0a7413980a501b2131c1d281a1098a00d442dc42b0935131e04983a7069a0a7413980a501b2216c263816108c1216e15289a1134633f44d847b78cba196c89747298606392a102c0b121820e8c14982b10196081487244ed84ea09c405282930561008e064865b0a0e162411882330a4a024c39483a5004610ac260c035000e216a011c3a50126141c26085a90a8217d416290fd004607fa260c65d012616cc06a8035034a126c26084ed0c3e43f42fa47298cba141c1d38031069a0b142fa85410ae1032628385850192069c3db830b0532193c0f68f8c8193141c2c285250b8a141c2c285250192169c3944b4d95120fac53b4b1587e22d7c5a647298ca615c2333c3150ccd032606485070a4a1236318865e8193141c2c2858901920e9c1a68525224e14a40188027091a024c1ca858b0cb6195c58a826d052607fc0e181bf032e1ca423184711d491ca655d905115ca11ac16a8b91176a1ca45ad4b158192123428385890b0a0e9c1a68525224e196c32b85c5067600cc74784ef09e6139455d82fb15ca1f6c6af8dd51bae36ec6ec8ddb039a0184045838507a603b425b83751dea3bdc13c828304a2366a3edcae1054a26ba064c5070b12024c2c280b1118243041d082750526173411882b1019203fc01a81a3037d123628385850b12024c1ca858b074e009c018834d0a5214948938bad0cae1974755829d04da0a4c0ff81c3037e065c314878f0e7644d42318b15091a1f6c1958315147912365578417091944d68288b1508d63f3c54787db153d3aae28385850b120e9c1a68525224e2eb489d82b50cba195c01380930b1609cc05286290f1a1b9489a843b08c611c40db830b16e20c44195891d155e3aac5265135a27244d289dc30d060e067c77c51398c521e3c395858b22720c2c188832b153e2a343cf8a7aa27318840cf912f01b144d62c5913501b2067c185831106562af289ac621225f16a42b85127804e0aec6498d2d208a0c1c18d8f6320b21724827c0a504e52eb628385850a4a171428385850c42149467985a70ae1193632685f4962b2af475d832b0f2a19c42de831516292e465c882d517592ed65868bc5062a2ee45e2904f176920162c78ea0856f008432e82b6894f40ec81342b793de129c4f882b710094496198832aa2330c54195505b8c32155a76cc4fb21a12036003880c9d63069c24f4e67a0b6399a348c3890d213a965568a4b12362aec57284b7082e111a751c30305d5354e06680cb065d30c627d85788f0f12dc3c34b11963e188a50dc291065d201e32e8020900b27d446987998662442a3c3c4171d45120e1b084828de3130482e460b8dba0fe2253c4a713e512ae30086031621129e32d802085ab180425b841705aa18f2241c35f16a50ce6208841717690ae61ff80d8856f195c010d11913d227bc40380211436182c15b82bb0572279c4fa89db062a301a15cc42f087a13ec15d82b513ce202440289db1d6239642fe81f70f1e1e5c3cc87690f0e1d4437884dd09c2128c25584a7090615e42c58fcd0622195419c89f1054a44ba15bc2b91436201c30582b70041182e6a9860a900f286c15d8021100e30c475289e698630ae4403802114360ade15d89e3056e27d2403ca1b0be6449450d860b0be6069c7fc849f087604cc251909900420aec16085f1100e449c1858ce70c9e30c44f68ec50f2e1d4426e81f711f9354e23390df05760b0c16085f30f5e069c24f823b0996354c76c813701aa033401a820f073e02dc0df512b8c3217d42cdc50f0b353fae0d383089e1b12dc3404a1b943627a2223c601029a1f5478684469fab1044340c78f0f1a1cec72f868109113c467eb8aaa9d6327944f1846711f9286e78880211d62) (ReplayFast.packedGroup 6 0x5b40998ecb037a06045ff8dc08c7b107421d81b70266126c225847c8a672fdc5bd85330515123632e85250c7a141c010445f9b120c5458d84a915f9009e01384df0c7a117c32e8e810b8a06d40f780c9016235d4186830b0be60c443398ae50fa212347589023220919ce33987c714f519ce31487970ea21f1c5649143151918f606480ab014a02c432e8d75011e149429585f10a12142c136830d0346035222fc02709be117c01384df019202ac058865d1aea1f4404782310a4611dc23f863d05f619cc0db830d0616171415a831110f62b9458f903d14f22b5c61d8adc963f0d3c3dd848d958e2a745458abb091a221c7598a7890f718a458f878d1cbe1b9460a87c7149a3aa456c47c786560d0c251834f0f76221c6cb46738f8e45240ca803508b21ffc227834f06a118f615d8f250c3a0c1c2fa8311084a00d441f887d000e2204195852f8b2e21ea26fc65d1b920082013c65d004d0f7606584d4816f057481a900d014f0a5412940279b9202dc26f80271aea0f7402982350a16149429780a718ea174c8118053046a203431e8673084611da4ffca05065627ca3f5c2990b6919ce0478e850b8a3a5c8ac463d889611da297c053046a0ea462743dd9aea009c6e4880d016e137c04785290a1614bc056803507ba11da297c5ef0c7a19ca1eec5ef034a126c2f885ef08fe1154095812283fb280c25789fe816f02dc0fe80531b92137c01382350a1614942e883af078d02de0fe80531b92137c0138d750fa2408405b80cd019603cc8a5913f06fe134483d8235005e087c3749017211227d423b816d087a08f417d817d0fd635241ee8dda83fb07f46e4852b0a52174465083c683fb14ac2e985191aea009c26f8dc90a5214ac2858de10b8a17bc0fe8329045e0dfc74b422f83da13420fec5ef045e06e40da9017002e18f41bf81fd1d2e09520fec29b1f9207f423f422f8a5e094c31e822e8a5f033406b80b70036014437481bc845f0a6c1d685e90be217bc1bf822f08ee17a42f7808f1832308c01a809f01b108be3e880cb016e00dc11781e30a5d18f6251863c87bb0f5431d8d651bda36746f78c7901da4042117cde7045e0f7474b82fa845f18ec117914705f508be6f88dbf1092362c2bb8287045d379e4f9914715d5378601389f49b93141c2928d3f8b8a161226fc02709bd33a61cf83c68f471e8c1754c758ba20f1a575c5f71d7639845754c6989b228bc19a8e25191a0e1c7134a2f98ea37841c38de68a6730d419a912c851714cc62140278cba0a2c283850b004e02ac058808f145e26ec27640d5806a101406a8df4945f02c41458507004e142c05580a51aea023c265852304da11dc1bf83ad0bd217bc5dc8c19080a28bc2ec4bb9a1f200d2265c52b08bf174c138428b8a52008c292826d0462009c0528d75011e117c265837f0515132e2e284cb08ed2ebe01a89bb885606941d4849e8997108c2fa861d102e4562145c26d015602c423b83ad011e0a2c265842709d9132e04785c50996220401a8f250fa24502265c7d1167a17d42e8861d06520bec38291511bb618ec63c8dbf1ba637c46ce8faf0aee097c4dd445f8a52008c1368231004e02ac05280b11aea0dfc22f84cb08ed19ce1d484988997023c33984cb07523d0c348c1a509d919ce1d48fb488bf0ad4145845f1b9219cc19c8c69177119ce59e8baf18ae103c551445f85161f44047843d08be220401a8a0702360ca417d8af51a2a101463c8dbf1ba637cc08a811f1a7e33a40e78171091a09ec1eb869088bf17b42f98b3d0946205c60c8034804f19747168509004602c46ba8027068e0d242fa91550932117c1c040279aea1424294826d0a4a008c7168027014a023c72584290bea0d442e2867322b1365e6cb8ac2a2b30ca4382861f0536455e06c90558996068424d4bff98ae29625e2ca7b17d22a345e28bf720862ffa808c53119ad392e05891549b930a2c7258629202217dc3c68c570bce37245614e2d8a12008c01880331aea17cc162865d22ae19ce81180b11d2e0e5425190110ce62b747168ad68ce72b2454690550ce5404659e8ac9202219ca8abc65d0be602c41a89155207a12628aac28b22aa2d265a48b3d106b20d4443c8870952165c55a4f199e3229628aaca59091a3c6606184a914ad0a2e808828b169521d609781a3024606f40c08f1890e721cc7eb88748feb001c42487f4a2a7186c50385f4a2a317dc31380c30f1a128c72f8fb515d533f601d8074989f11dc2258fb493670c544d9484999fa313c4248d86a29f0bc48a6c11d0be9452e06680cb065928c640b8a068897112c518514788ee08f423f514185f611fc0959141037a06040914f258c3a307a648c4a9048128c62298e84945f451c0f381a509a128a650280c2940f0af479244c780ce03542634a05940a165c5034a1988b6113c2fa46919ba631e46f780ef00b61a423f5cd450fd6347231ec9f50c7a2cf45188597145d18f60618a190c7a3244514514982b2065289fc0cd0b6933f689f8cfc8047008c2c24f25857e00d26fac5b50bb137066e08da71a3a35147928df49b8b0a5c1294d499a9237146d58df91e4a34828a3cf43168b035c2da463d8c7a17fc5a24c918f561d446484673951a2d2c54f8673228a177421851458c4e1e5c53d87511dd92ed60fb91429343268483a43dd9c26)) (q (ReplayFast.packedGroup 6 0x34d2298c5311c19308e0778eea983f00ec08480e5098f0674263807498330f641a08374982b04240e3819c8d2f0e3c7df8696981b03f427184049803141c2c2459f8b3e16125ffc3f118b514e6121853897cf18841814be18a1a1612169c60105a63c2a5e8c1a718512f161eb81f91e69212e68e884b19052ee61ca85829763103c2224baf8b16030a5d2c4a91fa92e46114903296f7108c264846096df17c42f482f09693314c2988c7c967f08a41384b3d89f21e943d387a90eae1d8c3388c50967305542944b1b9c8616123fcc0410ff10c660e8831882df05bc58d4b2b81620f32031c1ed00c51fde07087f68fcf037c3f34179822205e2164c05d05912ca607b8f56963f03dc7d3400b80ba002a58dc1c90595177e1c5803f00e900260b9800907121aac3b98013000a177a57ec29320d52bae2548eb4940703342d849ff81ae16c24ddc08f01260f3246eca071e4920fe16f85f48c77024406780d11f1a43a20acd0b3006a04ac0d1842702b1153e2848524898f1adc33d41fd8a9e17d2069c61b0ab5009e859883e800f35d432e802703fa034c46e800704ea08c411988750c76131c72b843b025e00d42848afd0a4918ee40b81fd004e001c13a823101a621d41198e57087604bc09990d9006a0b1423e85090a4a17d42e885c508ae114c19482fb14ca293c31d8e171f5e320a31dcddb217a3ebc31d8c7891bb0c0c0998b91060521d6850813321bd001e32e80d303fa2c6c00382bb20ae14bc29585250466142440b883f9cae21d401a452f8a1608c42934007963607f40648027000e14ac2978272800f001c41f40d39aea034a440c0cd11b9034e0698bca8c7b070c0df811320a1034e01381fd04e6009c606802703fa034c139445f97a22ec45f040d381a622040fe8027055218f4119823120fa008c297865d0ba614942f8850908ee22044ff903508be42145d7445f88be2f12297c2310466174c29285f10a12415c867445f85f60ca422f8df68983077c0dd40d383fa009c13980d3004e3032069cd63004e07f45758b1b1f2609d411882330a4a17c42f4850904e60aa483e89ff1d920ca46fb80d3210a26ec26040d38a5e034a4ffc2fb140627fa58dc1fd004e2bf62e9827295d7197423b81fd004e2bac119823104e6174c29285f12252415c32e85d3061a14940d1850917712bae0fe802710fb09dc31ec5d30a5514be18a8a34800f001c31e852f10f928a6212835082b305640914a05857640d2069c0d31135280e672823c915b1874887487b915a310c6698c1a83fb19740fe89f4901b107c21d41fd9aea07f2120c59d0b0907f64f981fd1b920084120841d087604cc23e8137025e42644068a2909463fa46bd80350a162bcc4fb8a048feb186460f47c183be452c10741fd83fa27ca14dc4d108260a2e0f6830883fb27d46ba8dc9004207f42518b3c83fb0a2c43d8dc900420a2c4068aeb0f8214ac81187f5004e28a429283cf0bde10040fe829b1d2e162c4fb832a851737240138d81079a3724010828a853742d421190291d2e06841948705053603624fbc31513ed09061208a0295d7009c6008aea95e7281c4214aeb93ea1f046e480210516158459e84a31f6a00840fe8b3c8f8337243e04a05940a0caa4ffc1bf030e070248fc5071a7d1fd63fa88878042277243dcfb508ed21ce2eb83ca90b7069442d48438846436a41acf43093920a614985848feb141c2e985248f8f032c202467383c6059231ec83f1102001c195831510850a2e1458a588a6717c429244df83c604640b1448d805e3f1a22dc7391fed0d361d685090a510b2e08381508517294c52b8a4f1ff62942120ca05140212a406140d38e562ccc59c8b2b0f3e2cc2033c34d074d009e069848d004e171432e84df019202ac6ba808f00ce08c4120843b036e0c3418582b505760c4443d8ae502660c0c3e8828b0f5e0d3c55d8ac719222b72145d03d220909062f9841b083a395c18680071102065c439882881ab0bc417681e902c9034e32e80271aea1f44047806700a6034c2f985f1043e10ec2928235036e06e4099812f0ba21714058802306060b14263803505162994165843b026611f421e80d5068e116c29984510482384c7008e1707662e92299cb3f095207dc7ca445b969235ca165cb3d106a3c62145c49b094640f41458b3d01a90a2e5648a8d15ca3cbc8a240d5923e2cfc59481f70515019e3e8808f0a5214ac2f785090a1610ec0998137025e174c181803500ce1fd2069c027011e014c31e80b104621f1c01180d5036e10ec2108e5701a61ba2011c5070045035631e826d046202940588053004e35d404782cb0a4a17bc284843b025e0352165c0270c7a02c43e3826d0462014c6ba808f0a460b2c19490dd08fa04cc765843b098e395a165c5c500a61f44339841b08ce437421d83030e0a06e42e885f508a6115c22d82cb110e14cc6bb8be6910f221c5278ac918d20a2a443cddb15d618ec4438c791f5e29ba339c08f08fa04cc21d8e5700ce19ca3e3c41d087606dc099849f093611f422985f521de141c1d4463d80a6009c11a802f0a16087429285c50c7a27fc2c287c693ff1f440da81b70dd210ec0f281e30bd6106c5b747c7804e014c11a8d750a161f1c4fa831113fd1f1e4f98053046a18f410e89f50ce643745798aeb110e27a2339c4cd08fa) (q (ReplayFast.packedGroup 6 0xf944b3866d13dd3a7e31f85bf9d3e16fa8efc67123b6170a8eed1131355476e15289aa84b3096418342d194ee29cc51b82d11339345668a8c78845b096c109804304591e8e3d18162a3b3169c7de50b1a16216ea8ebc4f11d0d39062828e40a3ab03fc10751d385de0bc414a9188a3a33544689817318a5096614a8258a39f13e48d851cb84523092853c4c908464002759c04506ca1bec04c464f89ee176c85385848c8709cc11b44d59dfe162215cc4550ce504fe3218e9f217d005e14c81ed0c9e06fc19681a70346070c26a86ad0572005c231813f0532193c0f6832d037e069c356846b09a90ae614c81ed0c9e06fc19681a70d5a0ae432e8f7285730a640f6864f037e0cb40d386ad0fa613540e182bb01223acc28690dd0b12472c15c83ce80130f4c00451cd839207ea8e5c3a708d63372759c29903da193c0df832d034e1ab432e8eb2983f05d460f4df188aa37c28e4c5072321471e2a28d489b5f03346d751c594e2470e533836114d1414e1ed9052a383015402981c0a37f031c067820ca37b438c0648d2a8fd71fac18351bb822606ba8dcc11303b606ba8dbc0f31727014405a4b5f975e157a3fec4a90ff92c5658a8b5f17252fde22f8bf6a36b0fb4370504d808a037c826819c9e3b0fbc2dd4c458c4a0a9478e415b82b60aec62251b38b4203628d8c3610a3546be32b85f7157946b6287837b0aa9423e1f6908ea0d300c400f813897bf024c8344bc9979212bc5ef51ab83ce1ba28d4c5eb0be60bba6e2cdc50b09469e28685070ad146960ed820885670e5c159848a8eb313e43ac51a388a23af28d0c655000d467e15d91949e1b105c786519d8b1e42da8cdc395165546665f082710b1642fa8cbc0070cbd46567fc91938516134a16fc2df0c8a0cba8c8c3a30b11463e05683cca31b17c42f482eca0db0a64836518b82da04f443d44c183ca13027cfc0ed1f3d12fe26c84be9da73b4c13a51678712459a8c4c22304a53d661e983851eb13d1e0808f46a30f06040b25071839a41c20bfc29302fd461627184cea307193c1ee5181884210ea8bfc4591f05154e29e83828a9715342a985f483fb152c0fe4e73839a39ca458c2bd116235828bec1811e01002e0058374a2f70e147c251798a92094a8bbc349087545d60f4816a9e7b040c79e439b87a20cfc1cd4297852e16ba8b9c18f010530262dc8c08a29b046c8a64e7387aa39ca170c61b05c215342fa5171839609fc3a9516f81160a1477b516d86963a0a8b5c11903063cb28b4c1eb02c90f8614881df07c105ee0ee817aa2cf03a403b505b8c9e1fb229dc5410a752d2e20d905a95df0c545774af1862a2bc2506c457089a17d24fbc9f714192bd657a8b4a963b396458e415382e6054a1f1c3e30ea53e6606e8f9899cb0ecc67251658dba0fda8b1c3032019458634a800b22bf004c1ba425d9b2636a412e8c84a2bb0c340f2830691d345744744aed862a2bb28aec1f71289456e08f81aca2b303f4779515582161a1435a8198a2a311d423684cca293106c720514781a2031c04782b104e5227e1f784e0913b227c120889ca28b024c04783caa283033c049809110693e262f685f10aa935967c485869a2b35940b98d148dc717b4371512d831604ea890c0910d95447604985889ff7184c2868ffaa21f108c2505105806600c416248df8152237c13b50f985220c340f280d8a1eb00d40d5830aa1df0e7c1e650e380620b0c7bd830d03560e9a86dc0931ef53286138827501ea02d2601c50b046214a23dbc0b10cda2cac27787b71942300c205810304e51ede33680b10f5e069c0df87b721af078478050cf86c24352866c483153942f607c906483ab43340ea509b820e075c0a850899e7a155a4ecc9d91831092613e8248a10b1a1c1c745df81d2177a82fc61b05e9416e1bf8460a0a315cc82d46078c0e447264bcc97075140f628685a70b0940960528276a0430a7462d501788a23d3a808c2ed05e207a48a790dd02c93fce80d8ff29f8f17d42af82231f8d3fee2d385549f8f0a5417082509f4f0fb42e148dd91ba00d27cad1210a411eee1d187ba91670d6c459428b83ce0a2a7bac6130b4e155a7b4c05b01ce09ec0624f578952228279ac5fb094a3a72797c33f073643d41b34db3a0be435a367c417213519ae6d9830c84831434120422d8d9e19ac1164f258b2617fc7504f1987fa0f1a2cec59d1f793a962f58ea49dfb037403b44498bca1122775c5b11eea16ca765ce83003e39e2764cf690b853ace14c85b09d53123409c4e81805e04e2730c10b02a1392e08b81389c5b12040d74e13807201d26fac11d02d537c60f58168996b022c0448cb48df71bec347498b81fa020a477c98b03ee23ba6f3c911121a12bc48e4de181fa102a4b7c96f128a090c4c54ddb81f6372614782b09b8341d46dfc1dd037919ce08c86729b2f013409f4d8981f2083a6c0c347070535ee2c988b50efb0a943be48f1931e07dc47842cd859a41f42944d778746127a6b1c11102cd352614b82569a7f07a40b446d381ce1b4c03b4ce587a20fda669c5ef21c6127a3b3c7670c8132461f6835d0eb316ec3ac851a98eb163c1128c31076616ea25cc4b9018931a61d2849898bb22d477e903298b713ec3ad8b3f0a39314662e8578989f0f148124c3b89923ed2032c0650616046401a4c29890a) (ReplayFast.packedGroup 6 0x143409089690e0241be13980530471181e32c896512d604844b4894b12aa1f943f08c010b0a258c2f8915d23961c04138412192ca252c4aa87e50fc216dc09085f10a0e0c1c8ae89630c0e25ac837859312da0c846128229229f09c413a80f501b141be4b5894b0bf201a459fcc25053a2cfa303c9550b6e259409085f1060e0c4427b8941054a453c2de877b0eee1d8c72f860720de254c649896ca29f164c329896c824325544a585890b0a162c4b289690fca1f840908963229e16f43bc877b0eae1e44819822904e209d44148e7101ea324c06c895306463b14185896b0352456a8a7c955129616243f0829d04e609c40298229184a25ac8a79175074a42ca6fcc95517c2169c4b6858b22fa0aec4a98cb10f5219c46fc85bca2fb25545f085a712da162c2868307229e0c448bdc32b12d504864aa89690a0e30042c58941054a16f43bb81211cbe169c4b68cb112a60aec696861b061a3ec43358e5a824325a44a58955195a25041528c010b16141c04987e112ca04841d2917512d617e403441219802141c119823121663a6c01a830d1ec60484326517592aa34bc2c2858b0b12194c4af8953072a25b465887a50e76196c4b08c2d1caa256c232895ca2b7257c1ca81970ca625b465882d50f4a257439d8ff708d225828a7cd2f0b0a0c1c8ae8ef89a5f16245f98611057634b43358e5b0619342e30b85f49a0b34140e381cf1a1534166978d04a21b14542c25087996a3f0c7b74f2981123ca279dc3d101da41c479d502983ca0c148ad50058196102a7eccac9096e2a8a76bced717d92d7625484a516b915e61d98578987b3b147ec8c3c9ffb0d3c7f44d11839a075c68845319c4214c46d44c0987ae3022503c32921660c3241fca07107d01ce01d80e502ea01ca7f9c08b04f63bda7e9c1030815275643b89d518313ece2f685f10aad3dd60588fec9ed313e48684efd87463ef2760d16d0abd3ae62ff84a90c8139864148c469c730fbc2e14e1b940e00d428a90dc9a67038c6994e1385320cb26fcc2a512810506018801f0281048e0af81229a6f46a414a86cc9a670ed41e8879a9a0f17c48e94c379be6374c2dc8df8802334dc6988d331a0e004461b428585120a146cc4b4388aa3ecc8144aef95de2d0a591c11b22e9111620b84b708892c4e2fe85f7162518262558609164537361a183331e1d361625b8ac897d3117c5f44135825a04d401a4a5f838e297a60fc1c7183d054e0e481529ac318046e64ce181163da2611c3d7184521de1ec887687370ecc1cd4cb587a645ea655c61923590a5e2a8829698f7062c7794c7383ba45f2625c1dd230d309e2868f74981f03747094add80723bf256dc1b9236d2b4e0d991b89597021c65a41b183c606c2164c38505912b0e15f914e93f7024c4fd4ab7868e309a3c3c6010f0d2aa615e8d60953333841654a87892a3f4a53ac0551d71297e06f81fa93df073c73046cd8bd61b323e2c7c51c11245e09b812f0b35232e14a82568e9b0d847f9474b9dda1d2c3a687570f2232ac86841d58b822b6c32a81d515ba46d45618adf1b0a38e456f8917236a2b0c26e81d511962b7248bca75122e2a644f78acb03aa22bc56e49178b822b6c32a81d515ba46d456181f7122e119c5548adf095e386a4f7c9670b822b6c0ea91a08f030cdc46a45c183aa2b742e091dc8e9f303c31445c1a36a312c56145bf853a0f942e141d583aa196456d41d58ca6297c4b391b515862b7c2e08a9914ea0fc43a78ab7034e07545438cd306b63ff4554905d0846128c6398bf31d8107568da8ac307e2259c4f780b10b7e06fc56581ef03a91d3e8da8ac30952440c2df8aca8b8346d45618c4b15be1d3c8da8ac30b82136a3a7ca5f12ce46d456184a309521ebc55b45c1a3be1d3a2dfc65315be196456d91b515860fc462f8ad30b5a164c2ff86350b822aa42578c730b7e393a2e0c65915b6194c56f85930f02476c2e0478195be46d456187770f02397c3a8906f09c231ec0fb9005122d1986257910c8a0713e428186609e17128c7874ec18c06291a71cc4af09522aa455b896720ba297a6c2c4a315be17dc639d1b518e610f42668a751b0a2b6c71c91b5158610f456f8e5d0cee1e5c39b8a9912ce10747604d8594ea31cc8da8ac31e16361433a8adc9b0b46d448b843d09a629d48da8ac307e216dc06581e10816421c6c286371ad9421e8da81f715853c2e53a91ef15b646d46398ac315be19d456e8f0b0f561cdc2398a989e172b6c21e8adf236a2b0c8438f0b14be2b4c63d860d05ee056c26951efa36a31cc21e84cd0cb2259c53a91b515862b7472e879715be10f439b8a9923d310746084ec194be467c63d4c7398e619647608adca00b0c4480282bb14bd3b0656f8343062231ec81c8a5e98e747a45658ec115ba2b6c8da8c73158526ae15d85f48b7f46d45618563135629d456982a507e231542c985be9d832b6c56f8c5f15a631543d58751236a2b0c7608a74a3db093c2d851e995522b6c8f48a9923da29d20f8c1f10f3547b68da8ac30cea119456e51eb849a089a8f4d1b515862b6c8818a748a7318241b98538967b164c59e8c54a3cf080c0de51e585de478e6478308a3c33d3c1e351b58cba2b6c8ed865d23c22a1c32d8add15b646d453a51e18cba2b6c4d582a50cb62b7432b8adf0bee18943ca86710b86)))) (q (q (ReplayFast.packedGroup 6 0x48a62cb9118905f20bc0ea4ef9a2ba2c9c18646d384fa1b4a76bc1e51df12f1e5e38ed6837701540dd5055843a09c20d4c1a920aa12742f9828aa0ab06a424f4bcf8062006c74d4b47869e1272578caf1168d29162fe8a4497932f242548bce9c634154211885b1c61481e9038270929f00844a75227831a10ea911c621244548962fb863ea447001c4a55125a24a255a910c11122d1487e08e82eea43b014c02a81c2a43708040e1521989da3fbc45650d38992434a90bc4711821485615d8f90a4270aec786520b8bd217c42f791d30222059406b81e924150a3e1478252a42303342044a039406102a907c507226948367f78524a417142c129918c851f0a3c1385209a0fa09ca709c1e51c25481e4078272931f17c44c752059e0a14aa4c7c5e905e2263c17741f58a9e07d4292850b0269263e4c780a6a407128c254905d156546a68d49188a403106c2304ed79dae2f7282ac42320a947fe06584d2a3fb10742fa51fb9c6a42ca8fcc19103020bc28fbc31b063a03628fac5f305ca11820fed00d089e07f28f9c4cd09a6079c24f51f18c4211f25b1c2bb16c541be8378270a3df188423f51e38bde153423051df82be04e28eec3951fd1476e0f680d885eb478c17a4b6396c60c228e5c24d01a52b0e56180d4a37328c42fa5125946e1e3472f8aff0faa29b42548a6e95ef10948954a0f89521ebc50745c195f2170457b4aff8f1a397c3ea8afb89461ee22e0ca771d761e3472f8cb10b160c542fe8c1d204e29cc5f085c095f326e453d4af795f626e457f85f715ee44940344af78b16164c2c78af717c22be28dbc0b1037d0b4e0a682d2a0a3162c82851b58b1e40828d9c1251dd145ee2d480d88f1745ec7de434b86961e2a4dcc655137115ee3aa87470af5404e20d912a937326e44ab4ffb8b4e0fcc7418ffa8ca3184c2d386509fb338346648e1d1c32347c7ec8e029c6738cc662ccc5076a0ecc6604cc59bfa0ee46624e33998e38441db8dfe9373194c4ef8a771372293c71986570266119c8d980b1202607040cb8a7914de29ac7eb8a6ca36729e432b86290f2a19c48d95095834e1ebc84a8b2f0f9946ce5378c651d831e042e14e3393be38cc53b45bf8b7e19b2719ca710cae29e44838a6f03ee18a43c787970eae1d4444f8a67016238cc0ea8275207a08a476051278162449a8d6c1e908c1461e138827522c303d41584dc18ce637028abc4df1b813b0653c8c2514e536b62f785f31d81205e0f28dac8dd7205c3754607902e181a2cfc8170b3d1b9e40b86e69c37205c70d4a75902e29d209ac817026920fe40b883e940f205c5034917902e245a8a9c81722ad135640b84d497bf205c5ef459b902e166a895c8172255444640b91b29ddf205c777417f902e05fa836c81720d943e640b90f8a167205c8a94fef902e3fba610c81718413a6e40b8e9a95fb205c57e4159902e0562100c8170401009e40b802695e7205c57949fb902e27ea835c8172165416640b906a9f93205c82c4701902e1c0272bc8171f9107fe40b81fe84d7205c13540d9902e036271ac8171cad26e632a89b89c6742741148e34937329a432989b896d3069c71d4b678a2644425b1c67305dd26e64ab8a790cae26e48be8a4f047629bc5368cd913bd26e632b8403137245847194b519dfe16124dccb6916ce2d8c4dc8b50a2fb195c23b46498c9216124dcc3ef222626e28bdcf4f0abd45d667384a09c672d4c5bb848316ca0fbc2b98e32a2c338bc5334ee981622cac0e083951dd1456e0588274a04319c481085bc9c6b19b47e98cbe9c5f1cb444d4d4b9c6a38bc2428d4a8147205c6bb81ab20020e8c26a858704d6100405183caa29f390c2c4514da1ce10ea5e8cbd11d6143d60d3830a9ee717cc7584c69874646442c3850d1ee52d6680085ef2321120e5ac848316d100d640b859f18d200d2843c5f51dff205c77f4fd98882421a3c2c7850c453e3e08881649e7745340b24d91867a0d926c7c3b3090d353e6a78d9109b2363a6fcc10b1f1d34be2fc858d00d132fe0588276817302e403a4c998b1a16ea62bc5a71931140e3e585ef200114062808502965f0c3418585f1057607b477c8584964f107472d4b25965e2c941f78b26965f0fac1f88b2e8e8b13fc3a285bc8af315e42dd498f8a1608742934987843606624c1c987130612dc4c74b1398ae3f6455840e181c2331c0778cbe81c303840718dd88d731ae403f87d104e5002e8b0800f00151246248806691bb136479d47e58bf62c4a36ec3d1076a0fd436e80988fc3022c043808d19791bae72b843a8dcf22b446e431983a20c6437586b70335181e2fa859f885610a401a44c587ae16e41fd41218d1a14a2050c0a1098a1434090865512d1131605085850b3e169c8a740a192aa25b46978953062a180c30385850b1618fc3d386e70142457415a87e10482259426289408fc3181c2c2915b12d237e42d940a192aa252c303858522b625b469789530c060c542c5863f0f4e1b9c2c487e50fc20cbc06c830706160ad416182c1035e0e9487a8941014209cc26285cd12ca37e44b4515b8b5216848a7c12112d1181e69789550be21434183915d02420cbc4b482990c0d34be4a589550fca1f8415d8d2d060e0c6c8a7895505760c1c188896d22b61614697858b22f5456e4aa894b1a5a1f943f085150a0e) (ReplayFast.packedGroup 6 0x1241148c490d66333c62d915b1ad61cb41f78a7d103609a62078359206209a42f346b389d217f4312878f029205b462490630452089402487691fba13ec3c68e5f0e56333c8ad8d6b1a4e1acc207874d06b240c42f3881b04d11ace32a8a9e89d31b945e784e902921acc55f8acd0bfa17041f8872c8d671acc4b489611282444c1f885c08e5b1e0476446b38bfa418c11486250f1e1d5c099915b202a17049268ed924722a2467d8a8089d319745e7865d029221bc2fe86250f1a397c32a84e90d662a92274c655026617f4312878d1cbe1e3c3ab8621248208943969217202a49342068b131a4e13a474e838514f521be2fe86250f1a397c4b0895d1a4e20be32a896c8e5b19542fe8aff0c491b9623881488c470c348ae91ba8bc308a42df451b8c4211da27fd15b056d0b3e80a8f75179d05260a481d482ef178464e41498292240c0bb814913b505de0bb814912a505de0bb8149059e195c4cc8a49149a1126152910a859f26645208a4922260fc451b41778c4246840a4817713320b3c52482a52216195c52642cf8c521e5c3a88a41148629240fb84fb226e227c114851a82ef05240bb8a430c521e3c27d9137147608a4396923a82ef052431487970ea2197432a8a41149a07dc2fb901d146a28fc7858ffc829305dc0a488ea82ef05244a58177133e052416791f10c420c0410585fd0c461e543af8621128213fc224850511820204369c86f188601c44ab4449841615c44778d70859f05dc4b4814982920b3c915844922261b4c32b891c8da724441f88906889348ac2fe86230f2a19c447d865711f23b041f888f6859f05240bb891882931b4c0a482cf2456195c4fa42cf829248ac36986571362444c1f28a7b07da19b4546414982ee27c43698149133e05dc32b85fd0c461e3439986e51cbe1e3c39d872b105e2a6c57185050faa4464251858b059e2aac53b844915721bc4530444988223b3478f812506b63ba454442cf862a05343c3844914c20b3c55c836d047e35fa31ec0b10c7a32fa3dbca9307e229a2369d1ef02931b4c0a4817709fb195c923414982ee1b4c3db814922260f94915865714f60fb433684fc82931edc36986210602267c0bb85fd0c461e3472f89f10cae2b8c41783150a0a230453b808100e2118c63c8aab1a7e05223dbcd790da7267c2fe86230f2e1d449188bcf0da6444c1f2866d18ca29bc1f68a828da72f3c4d2899b03ee1edc3695231933e05dc2fe86230f2e1d445e78ac514c207dc3db8b4d09c1480e27287aea23f195c4b6499f933e447c0bb91f18cae48ca88fc177133e447c892c6572461316e4f88c5b1535447e88f85fd2482333a88fc5fd0c4605dc4cf878f0eae170476c84fc9af305dc4d6922b0cae26c24cfc177133e1884180820b10de15cc6b8499f82ee18841808d790b8215cc4cf8071190a3c3e0418f5121b2447a4cfc99f1af317f447a8bcf1232244c488924122260fbc4844c5b8e9a4904544499f8bfa188c3cb8751179e26944d689a703ee4904369c89f133d05de62d81770cba252c1058621060235e4782886f1ae2310c2b087050da635426bcc62108fe082c3108301128221bc6b88d791672300c86c85d304aa21226afc137025e3fba6aacb390a5204dc09789bb1fdd316e31091a102ed1b4e2db85d11ace174c6b6803f1abe0e2c12f86d29797097c6e9417782ee258c0bb85fd0c461e3472f8bcb0caa19745688abf0faa480c52d4bcb82ee17f4311878d1cbe2a9432a865d0d672b446938abe82ef188418091f102ee1acc3108bca8d6717f4311879508c6252c105886f1ae2174c62d4177999e05dc8f88621060219742fe92411e1e35543598d6a9e1f242c3a689089ad72a4c3a68a828d6717f4311878f0eae490486a87970ea207dc78784e109461aca6aaca530e9a2942359d05d069e1acc540901d0caa2a32359c3b3198a35ac0528d55041d05de8f885fd0c461e3c3ab841b08c610ec66781252482195491e924d02ee242476c890682ef1e5c35981f702ee293c8928a7aa49b29bc76c8a82a47b267c76c899c989348f45474aff8f1a397c5518a55155e1f5457f8c48a3e319748f845bf8b7e32fa85fcec50b1a1e5433890bf04e1492e1f88a14a4930fb41e1524793e248ac4fa482f905e32c45714c9987e232628acd159248b0e1c6424daf9b5e395a921ca95246e29a2920d063247f08a48ad523da0c61cb41148a7f22b60adc52a4dbf82d240fc6b18dbea477456c51c5239954a3b6453f4bcf910e252a014c029179d478e2f491e2a3eb17b48fa44c581de1312304c5fb0c1111163008444967b17fc59e44bf87aa12fa004c0e500112c8e1718b229dab016c76a4c098502302287cc08f21f145560e891548593038c16451538846454a8b8c0eb22e13e7e0e68f9e897f073425f4065a1d2019274dd0e91d3548de84e8ed91b6608a48ad8a7ca46b0adc5274ccf856e277228dca49199e28e227ec657212d0d561aa84fd0a35333e6678cbea46725a4915896ca4632b44521922b159948be7018e0d070a386284bca89147248ac54645dd9b6617747144dad8bd636b27f6c01f015e3fb27e4c37b14512bee18a8df688930534224909686430c8c1908fc889bb44040f78afb09b942ae54290ab15651cf62fe8a950e7a3a7437a8ab294130084504522d8042296a915c58f2231)) (q (ReplayFast.packedGroup 6 0x48ba5c2c381177d120e5c2848292f70fc41f6897a993f339c7184c9d86c2399a646c5850b0e144c1d34b9d994224a60288274924324a4490403d807a459a2cfc59f17392dce27683a509a92d8684c8b6083f33a9c0fc4b4189f214da1acc5bb07ca0d62576caed16812d8677f91fc96a72dcc5a9839716c11cbe847872e99170c1c8ae832e9913137c6f885a298e313c468a4c6f862a2b9a5f8cbf10875316e0b5819498b342d42cf849a97c7310c5f18d669893069c21483a5093d30ce2128dfa97ef40bc28e4bbf8bd617a41a84b65819a16ca58aceff01a22d9257fcb1515fd2e761d28350970b2e145ce8bbe96672ccc18a8ae8973b0d6c1af8b9c970b0d741af8b84973711448ba4925973624925f8c5ef223a38d25f4d11d2222227a5f2c5490d212f8e1c38d6897af183467c4bc987560d425d4c5450b092de67908be296eb075c6a24b6d8bda17cc0f691ac96cb16cc44f4b3987421622592cc851ae205cc68f4b1597922f942528bd695ff2f245f8445f88be2fdc5f484a517b52bde0c58ee69563024c0478e3310d929a62b787b6949b0e847bd44e98b5a13a47104a478c32166c2af4a3d890a329a495ca3d12560e1c1c58e26947b389464483891c4528d63fa8af709d927ee1c583891bbd27362869148937f27341f583f1137d27364e683ed137924ce282920a924b2ddc5a983ef16c92486492892107de248a495cc8b070a3232494c92b12660fb4494499fa38e30024a9c58f1d3d19a64a98c5289d319a4274492b87d60fc449549879c32380c1dc8cc892bb3d3c34849539b420e246d248fb8b66161247ccf4f0a86400a122cc95048a327a47bce71113f16142c380931dfd220e6eb8dd5070e31b23efc54722d91f1650185588e5b31bc1c28c708cd319a4396466387e2198a2bbce4f1ba215dc72347b79c3232141c58e028d231f143488c3319011e062208e0e8e7b321470c83891c191cb65b68b788d670fac5d446919f5e220a331d0790b85179e05382f089d3198c5ba44dd98b23132218cfef1462437220acdcb0c490d663b490f118610b3e822859b216507e661d869d073e1a420a4c1f9148e05241ac82ce829307e44a982cf0292080c218841503f22dc44ed8625206e1e3c092872b09b910c620a82cf03f2195c3f286250f1e1cac2188a3689bb28f48188a3a886328f451c8b6b147510560a48471059f0b3c20a81f902922f3c520851b12a628d451d86b319b228fa167c14903f210541678952882b07e4520895303f218a43cb87510f1e1cec3958431082a05240b6862109d228d451c8a3b09ba179c51f44e9824a28d451d90311d5a28f42748a3e886310540fc895303f20524310846702664684218441583f2254c0fc8415148628ec7178a38882b07e40a4846702661054218ca3d148228e45248a35212a0fbc79a8a3e882b052423381f90caa1f9451e8a41149a12bc6e641f983f207521acc46b029109a659c8c0304661baa0fcc359179e07e439e85fd0c4a1e3472f84310bfa1f7a0fcc1f9029209a4233873d082a1acc23585fd14c2296439683f1149d10562fe86250f1e1e3472f872b0f02080c32b9037024a10543db8d031d5a2af23dbcead15711e062fe86250f1e1cec39587810f6e2ac4437c41123663ab23dbc5fd0f6e336439683f114d91ede5628cd915711e063db8a9a8e7b188439e91a10f0120be3e88c528f0335d44b29229105d1cf621b814904d207e439e846712b61cf42fe89631b66255a39ec5fd2482296c32e84670d662a5455f8cd915651b9691f909c8d67108c75889fb225110de32e8bce886325a4681911e882b2a6c6818a9e83f307e41acc14908d609a20fccbcf06b239643cb87510f1e1cac38c8269029205b44b0895912ae0fac8a181f908ce256c1ad8437078610c40208097082a3de22f3c4111d5a3c7c7e58397090e011c08481d3130e049a1acc5fd06b2179c5418a8918ca1cb22f3c3590dca179c72c878f0e5609a42fe86210d6613a439e8f1f06b629bc3c08a768e7b2ac458a872d15710d661ac85e68dcb179c0a4826908ce17f431091a10dc9179e0a4826908ce21bc39e85e715091cf62fe874d14b61cf455f486f88ce39643c787570bfa490a39eca7106b60fac39e44fda1261c0481280d889d308ec8cb42159fba30c47e88287042909a627482690cba47c2134c4e90cba13f42748ccd04d213a432e85fd0c4a1e3c3958657212e21bc9158aaf14f62dac54f486f9556206c54d47b795261edc396481b96d629da372ca9314fa1e0454d44e98a3609a60a4847104d217f40a484e90dca1f7e4b089690e5a0fc44ab46e58dca0b3e099880d059d1b962fe86e512d225844ac878187de1cb2372c5fd026620343108bcf10ea1acc37285051182009c835823104ea09c411380a51b911b9660885ef19711ace5308a59164a1cb2274c86f04d20d6631091a084d313a40a4835912c605b413443598d660d6432e91248d6713a42f3c5fd0c4a1e3c3ab85e7056e48d46d98a528bcf0894920923723890d66274814902da0d644b182698bfa18943c7876909f608948318fdd009217f4312878f0e561e344ad87df04d225721acc35909d22a9454a8abf0bfa18943c7872b2062049420787970ea21cec9168a5b09ba32cc855435989d217f4312878f0ed21cac3c6814902da13ec11290631fba) (q (ReplayFast.packedGroup 6 0x202a458cff1216605621a8c35106f630422e5c241086e3a342e885cb0aa910de120866d086d034e12085190be6034c0ac911b1e36451471a8edb046e33ea069c41f083617cc120916d075e463c06989bb1c69034e0ac88b1049a171c0694c7f8d22293a61cc65d18212f1e63f8c83090a30e25bccb79178e2f528d9c30d235b17c42c451a984622ce409a8268a33f3c6c11c4eb187463ac42f785888c9b028c2838c0111822ce474d906b05320c348ae8c8b1cb619328afc78f0f1a1cec72f8bb89b8b150c1c0424b84963712892c3d107661e2287fc0fd01e20f22823c305208d39de35286fd08820f7c8af80be9aaf00fc03a85df01ca355a5bccbc716f126de06b89b692030a9448049b781960ac24d9c9b3136d1e2e2d3878a99db020c04080cd21fd07060e19125038133ae8ea80d71ced330e6c683a685230a441834cc1819a1012602ccc3180a0e1c6604c1b99da306c1c38cea828f3d446cb8185028d36260e181c103b636228cdd19b07d60fb4513519ba496285a47fc8ff14452b0e2f58ac2a2eb36841ef8da699df33bc675838519d945a64b4896d0b262592654c43910f504862f48120931b0fc45c142cd84a60b3406692069303029c1834245848a32a24bdc4a9130125de4bb897b1319372630e8a311b9213b2715c23319e909161228389071638aa8b3c23119f545662f788c11c6944960ed91d4a23f487c2fa510fa3c21cb2091c2bf024543f628388fa9df7107471e8efaa1f312bc815c4db20563152878c7370f55434e10e8dc4975314345d450c58ade39e412e50638c36418a855d19b18a14286623866c9da30d746af40d581aa3b4483d82ef01ae059284bc61123520baa84ad06922ed37067c78dc0a11f41a440650799b1a0eb21d0c50d06f60e841a84ac38bde17cc561506d86be29f2723cff1004d2fd620e8e46881f103c7144b77872a3e6a492cf4f07991ace4928bf50d662dda014d1f7005140968128020a0c736d408880d4a09b0aec1674ca3a2f61612617cc2f03a9109e836889e8247109c09147bb8fa23bc4321c0fd079d0d662c7835887e70fcc27644018be61b9a0acc0a102b2328c20085d721811006050866d02b10ab60588643197d0566050814919460ab41fe8621080219544ee87bb0c760f9482685d70b9605641808083190a377431083010a3208dc6c989e904c226c47bf89a282b30fcc1fe82410b0a161c1bf85ef02b22d6423b504d9946174415641598f7617bc2f885e90a2a0a6c0ac846103023c82156cca30cba18840a48ca30a320ab4818c2410add0ab631082fb01420524651865513ba18ec3dd89e9055a409678d8fd11d350ab670c8d53045e0ab470e85d909b241b46b84fd187420f1a651c0a11fa202c48638ca292bb25741e34faf874213b2651c0a10c4214646518faf21be456c3868b3b08fe11f420d865f1fe2185474284ec9f5f188428c8ca305fa15cc1578fae9f3327ec3dd4ca39fa20524651850d029202843368e612181328e31080a11fa202c417d816d076214642b58cc9204a32147cc827516760dfc65150258316063c81b4fd18a320abc31082fb0ae63ebe6ee89931ef30a944f849fb834e27ea01ac85b00693d0e1d08fc89a3b04dc79f4d099c6a421a5bacd1d16ea342268ec1cf03a634727a0cb3b14e93c860988f3e9d630e8c75847bb87461eec0d381a91e853c7e86586e8967700cc59d4f0b99b22c6a774c275015e02a459c808f20d60c8474d4d2b84e209d459c808f015e41ac6958e9a9d9b162c2c98be112c90f2e1d1914108463d0480081e71d9a0f2c05491110b0d3b362e585869d83128c2814ead8b162f825dccf5717724312051c3a30b12453c2f780a28f9710743e590010b1643f2753cbe10b52322a4c0c4af1301028605081489d3f3a7c69f89629d3f2564050896712ae10d476c4b5593722d5274ec50d216539ce54f8e2f15192d662338b5899f7144467d4609887a182259cc5131671263e282898e9ccf428490d4a0981da39ca4a8ca0912a131a630a90d296b311cc90b4035a16a00d2051c0a318d22d62330c6010cc1393e0e3904c9c8f2da48cf4d2b81ea43e2650cca1173a006c00f90151c6217c46954e31874e1622713c5fd161d15e62c785789c4b3da41ce4e238b2642da1ceceed07d60d7476c84a9095e0eec1ce838c9bf70d842904ab19d061a445584df1a13210748594ddf8a9247d269fc10d1a7d373632b8bce9b970aec4ee4d3f9b96195469f4dc982be474a69fc6211b92465c69f4d159a2a0a3a36ec0e30db9372e3108cf49b93188432e8cf49abf42dc80f8bb98b162ee269fc9551abe324c69f4db3a02a04d423e4d5f9a7e32b4314878d1cbe259c4b68955242a2592683c5ef1abe10ea090c5ef1a0d045e08b812099f70af48f54a35946a13b42f9837b08c12d6e5ad916905d5092e12588fa98af141c67d8c569aff0d3c8874d7981f609da6b5c3ed18ca29ba6a2ca7b07da2a3269fccad02913456125918699f7150c747900299f31fac38085d89533075c54c440981961022113c5f5044e38d2498d0db19b1133e06584ce925b24c41cb892c8f1714343c5457b8af6427266cc5ab01b1327e30a8c3b0992327a667c39718a128be47c857293f70e8c6bb849d0bde191c3e5472d945e27ec3964ccd8846348a653cd8d07992efe7068e0322b2) (ReplayFast.packedGroup 6 0x2b741fb82a10f3612c401e40019b4e00046d08003196e03046a884bd81f2314c0808da507aa0d1406d83fb07ea1c84343809a87f7040425d8da48183021c03081011b4a0f541a280db01823e7c43840c18182333213dc1011b4a036c25d809c818304046d283d5068a036c06087230c15030603581ef068a04046d280cb1dea19f4607816d23a205d466d8f8f087a00f665a8d9e800700046d080611b4e0d140808da501ea03cc6cd8d510006368c046803d1b560a042dc8a08807b368c1a080f31aa203d46cd80f118a601840808da51b4e0d142c58d9f07aa00fc89283b310061c8c39088dd04c21be4388827b06ce15ec1cd400f98a6212401e8d86800703cc6a881cd01ea366c03081011b4a0f5406d80031b323fcc0608ef5001d030619e8d9e801f0d140808da501ea366c2628dab07aa036c1fa83b10b020fec2db80f31aa207340788c5301960dd43b8843d088214b46898b651b3218e467086f7097a120403383a70bea00c430b816a800703cc6a880f118a601840808da507aa0d1406d87230e3e3bd46628f9f00063ca4007816d23a234d41ba843d0ce5000600080c1196e331607a8cc48183369c00080c1199b314c07d8cc59dc2366a060c0c1068a036c7708d9b01fe35446628cdb02ea3c0c6074cc5820236941ea834501b6331434187270c15331603583450196303c0b691d108b23e3a36ed13915b90ed61d98d9e800304046d28da707aa000465b80f101ea03cc6298d9b076a1b746d191251b3d0ed6629805b1aa204046d283d5068a036c38f80031e5205b48e883b51a691b761a281011b4a036c1fa83b10db9000e02d87230e3e19f47cf800300e91b7674783450202369406d83fb098a16dc6d58da90a8616046c08ccd16c900060808da51b4e0f541a280db010e0004689805d03ae1d4c4384001820236946d383d501b600046a880f918a6016c6628f291a6a314c01c83450202369406d86dd181e43de33d86870976026236ec16d076b11643394001810e04046d28da707aa0d141da843d198a3e7c0008f4f0dba368a662c3450202369406d88718e3e182e1fa84bb8772367a1dacda7039a021c0808da507aa0d1406d88710ea612ec38f848107ea0ec41da860a90e30d1422c8870868b0d146d4460b9d1e368a1a2d21f020236943058dc50a86116422891eb2046344c6d380fb01e203e4662834500ba366c65b8d5124161a147cf8ee184f63662305cdab0c16367a34dcee102dd182e34d8da7020236941eb80db0716314c07d80f101f2366c65b8d510b720ee490584d90c151a6e0808da507ae487c06d80cb202e11446cf8da31d060e2c04683b30062007c6298e7b01f603c487b8d511b3632dc689920b050201740e4869aa43f040490dcda51b420e146cf516b9a6a45ac68952178306344a905c7f7071e361c66d818b1e09040e28c89b88203040c6cd8101066e3542903c3351b3947d60b691d102ea11549108cdaa3d7314c6d2838b1b3d47866a88c5323a205d47a98cdaa15713ec05883cf07ca42aa8e2c0b1219516b62d68e209aef069c8e2442b834a10ac6bb504b9f32008279ed23f0a3924c6055827685e728c417942918b6624c42d7417fa3c243043368fd323c243048ad91eb236e02444db8233206e044c3368f3d05223fbc4588b2b016243bc0bf904b0abe153c32d8570852347842f691eb206e46dc08980910162456c86088b1136e19b48778c4705221ba28f8c567234147ae27991e118d619b28f0c659234129360648a4ca38f20a490351c5965e1ee28dfc6ad0536161a8c7c70d0b9a175c78d8b5096e706ac5b94f138c02163c7894d2181ca3d923c0ce1f0f0234828bccaf502b22bba8aecf8722f5451601c80dd2289454e19f83b7228b414c899d13301313a0600e8e8080c7018c00b513784d6023c00b50b38902133284fc3950b16400c0ea4fb7995a3eda753c58b0655293628388c1014616145268e9b20d63d8c186915d1d4e396c74e508d96760e9a826cc9302913c66649864c9d1b2cec7184c3990ea46fa17ec2d705f92ac6209834e95531a4453c45c998021724139491798de2a32458c233046213b2443c62914f10926079880e82e705cc2ef424780c202341ec8ef6845b09f412d82468427084c116825b0491202e0e181bf0226365a2e5c1f713d110de04180810196006c0b140d388b2059a02bc2410292186c28c82410292034c32e8887214a172c02b8cfb0dd5015e2e5824101a610dc32e88870156070c0c780568b97090411485a5a26e13ec0ea44398ba641ba21bc0d30c42197434c43fd83d23e3a069c13301a609040a48621060610dc01683fc886f10e41208149086e18842d28137025e2aa42768cab1871169609b8241029204cc21b862108720c0c0978aa909da245c86c85a50ba2172c127917918fd172e310855f06f630e221bc241029204dc09784390b4a034c31084368b4b4484826443782660c0c2d284390a320ff459d8437019613f44ee44378b4a1974608850f005a0dec8a983ab14510ff621c8133026e0ff406390df21023b9c23184f115610ff609b891721650d468468f4081a7090431080d3083a42647f8814907fa42cc1cf8f1906a10ff60699099083a10da069c0d30bde0ff421bc91708750ff684f887481a7090428c862101a610dc1fe85cb06a222c4846915b100e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe0018c5300ef05b400240639ea232da002c0010105000e0f7816d00d605d48e88cdb0222000c002845901a6418c1c0400580d607bc19b817519b647440b680c100c607a46d381cd0222039403590bb00ee059c1638d351b4e07a46ce81cd01ca016c0028a6a80ef01ac6ce8d3522ea016c21e809c80c7030403581ef066e45d46d0800302ea336c8e8811101ca05b400091e102ca187421e844f1432018c65b808f00a244ac7f7814508ca367c85d803f1f0a1c1c34180771e824312031cd3522ea36846d381cd01ca00e40888165087a022402d80010202367c7c291531dea018c6d140c180d607bc19b91750006369c0e6817519b6474408880e502da00040f184df0f4603fc0608cb681ff02448fb8142818319cc21e8da1007203046d181011b3e30641db8e8a8183021c339843d03c6016c00081011b3e3e1477a80639dee09e4777400380d607bc19b8da7039a4744072805b02da00042f685f1000632dc043803901820b1c17182bb1b3e040407f8da122ea066c0318d350362078c3398eef1f69018e6d381cd01ca018a0cdc0d704f23cec77b843d1dea3e12031cd9d1b4e016c03180059b320a14002410b9e9e368a080cd9f007201ac85d80ff88b23d3c3398da322a634d2060c003196e01ac0f7833702ea336c8e8811101ca05b46b180d3087a36848ba90bb00c7367c01c8f850dfe1a1c04b400380d607bc19b8da7039a05d466d91d10222039402d816d000607a40f18d3500c6358c0699175087a367404ecda11b321fec8b780131dea42ec1ba406383c634d404481e91b3a01440478da7039a0b1c15d82bd1462058419d8c591b320a140028b35090a368c1a38da122ea42ec83f4005811212d4044819b06321aec25c400380a2023c2f885ed066e47440b691e11e760b8c179843d08b2367419d8da122ea42ec1ba8ef522de3662000c0c1000a369c0008d510202369426c83d5068a036c1fd83f50e421a1c04e400180021a2406580cd1cae09ec65b400180c6336c06580cd1cae32dc07c8c53000a369c00083450cfa303c0b88d13007a368400184bc80c7032c0668e57196e03e46298039000217b42f9834502023694063811500c603fc10f8a75067608e428c8d9f07723dbc37d836681ff032c0668e57196e03e4629803901fe04046d2834501b6212487b8adc80c703fc06580cd1cae32dc07c8c53068a04046d280551092367c56e8f271edd00f608d84591895003e1dc83631edd001600083450202369406d8005007a35441ee8d9f0962314c13f8d570cf219ec33f86b50d0e1b140078d351ede07ec65b84d701ea133c6cd8481066a06746ce810b0695003e6cf8345020200f4258827f18a6355c33c86f300c600046d280cb023e06bc006800e8963367c0808da501e232dc1dc80fb1b36018c0008005007a35441ee83451ede1a1434786b50e4e308c6d584b1164640a48c18d13097737e469a44b181f600f425840639b3e04046d2806318a609fc3ec80c1818232da031cd9f007a35441a281011b4a03ec0788d9b196e0ee47b7868f0e4e308c6d58063240d12c66cd92071aa10f760e581c91b3a0d2e5918d128593307c69a427f807a001400085f10bda032c0b68f3b23a100f66cf80cd0196395c65b80f918a604046d287d9007a34d406580cd1cae32dc0808da50772021c07c8c5300b6031c82c8d9b000a00042f885ed068a05b479d8d13039e30246d5905b1b3a09fc0808da507720d14043805b181236ac00085ed019617c40b68f3b1a2600e404d82c91a661a246d08da30cfa36042a186dc807b032c0668e57196e04046d283b901f2314c002809b0d0a1bcc27384cf150e003e240834a800b04046d2843d1b3e003c0028c530bbe19e437e8cb500790d2e27a8da2801f003c002c005007b11446d040059b3e03c465b8045020236941dc843d196a1bfc3438004801f115421e8d9f0202369462984511b4232d437f8687019603348e88e57196e0ee42bd400581e20d2c65b4001800200f46d080c1196e003c6cf81011b4a0ee407c8d5101f6366c1a280051b56308c39086872415001603081011b4a0f4c1dc83dd1b3a0d1406d80050d5a460c26b843d07ea39d465a43dd81f2354407d8d9b010e45c4342920a800b01140808da507720cf41e98061068a12041ee8d35092a368c27a89d50e2610f437c80050207040c1b343dd808a04046d283b901f2354407d8d9b068a036c3c98e4f1d6609fc0828109085e367466d8063009a44b2002c0f91aa204046d283d3068a036c8ff83dd09ae12041fa87210d6e1c44343834b10ee0e3c0028da319b612540c592211a6a34140ce400f818232dc0808da5007a368400080cd018e314c2588d5120b212ec0078d9f0452031c0668d5120b2366c0808da500720d1419e857b0d121a3c77a86f90e4e32d47ac8367184618145a0902f206515ee01c834a898b10f465a400f9b36361c0078f270fed12ee06083fb196d12c665b8c53020236940f783370fb2367a1a5c0db01310cde6a891f518a503060798d5101ea0cdc6cd403d800236a422887df0701000600080031b4236a401e8dc5070236b429e403d88ae11341a54003819603340808da51b4e13646a88e57196e12ec06580cd0202369426c8d511cae32dc07c8c530072016c07f8d9b07aa0d1406d809b0d121a3c77a867d0e4e) (ReplayFast.packedGroup 6 0x344a0a9cda100c2004c66d80030002369c8ba81cd02861a4c16582791a26078c777415180020d4a0a5c00309ae138c0fd81cd1b4d05160098cdb07620f141c78cb6828710f4220813b0ce6344a09ec107017d04ee22092168223000c0f581e11a2647346a8410b89ae36940018d9f021604ec0e28d9f09ae369400180011e9e3a0c6d1801f011a0f441d98e7b1dce35440c180ed1a2601748e68f650cae1b0436387110e4e0e6c1fc85750b2216dc4ff8daa8217367c26b8da500020444085917318a5042e001810a8223367c26b8da500063544088813b98a6042e01f810a82233d3c0888d1303060012088cd9f1b4a368c1d983d1011a03b426b801319b6000c000805d0392009465b808f1eca01ee13c80d880ef060c7c1403f8bbe3cc4892401380ee368c01f801300f63d3c2358463027901de0888da5000231ec62983d100ed027680b8da6807f000463d8c531b4200fc6d283d300ef01dc6cf403f9b3e004c2788d5109c6369c0e6800118f6314c07291751b4201840018387007e01d433c867d0dfa39dc7c28d13087a05f41fe87c90cae367477b8317124d01de03d801309ae000c03b85df1e621e2203dc01309ae000c03d8cb700a206e40db8d511a6a071c6cf81111b4a03b40fd86c30cfa177c629818b013901ee03d8d9e822313bc00941019b560a046cd407b80f6037406f813b18a501ee009800100f6344c63d804509ae000c62987d91b4a13c46a881c9100101ee00984d700060004088817d1e5a369c03d8c530fb236942788d51039a07ec361867d0202303a059cc0f01ba3e5a03ccc53000601e4607913b04ba02cc65b407780020ec41dc8b93196d004e03b80030002367c63d8c53002635440c48479087a05146d285df0cf21bf43528cb51b42116468989ef1a6a06cc8d240138296000463d8c5301ca367c01f801300ee000c0a0813d08da05f468981c902863a0c6d090bb067a01d453586790cf6110435a86c91b4e10141d883670a3226e4269915103ce12ea0a1c14b1b3e36940a189568297000463d8c530026367c00181451b4a052c3ec8cb68297050c0008051036e34d432c8089038e29dc57b80ed00060004629805b0bbe19e433f86c503f60fa43a9827905460ac46cd414580260004429410f80020ec41db87c719823bbc6d140139b3e01dc001847708fe084421e818b02fa35446298d1301ca00fc00980750cf21a940a989ef058e34d408781b70efe32da087c0a112f1004e0098d9f028636a42e88da48027367c03b847f0316314c01f82111aa203940be8d1308ee10f40928003029601d433c867b0d4a1b240a987730026043c0a285191f760da41d8843308061cc46d287971cb21aca0a5cd9f0002050c2058da4828b15cc6d440ff8762101203bc0391b4a05141d8807708ce03fa0a2c0391b4a367c0a1842f00060514233818b18a600fc2ef867b0d9236441b28da1067e042a0a2c0391b4a367c0a1842f000600044918ef318a600fc2ef86790cf61a943648d9106ca0dac6d08013067e14646d189b91e9e405c493843d08b2369c25981511a25050e000838b18f6314a07fcd9f00060ee465b8f5118a60e2c48340779b3e00e46d2842f0006000403b8da118f63d3c6298da3071600fc2ef83b3067e03fa03bcd9f007236942178001070a0cf403b813302fa06240c58b931a2635446298cb7007e05cc1dc80ff909a19ea03bc00308fa1964490403d8002101201cc001104236a2001c0031aa200f46d284f118d603fc65b807718a600e406e805b010e00f46d280031aa205b46d48f470baa36ac6cd8281012e1a1478090d7038a0f8c6d3413b830a354207fc0031aa203fc0dc8cdb1cfa314c0b88d13007a31cc6d240ff807a36940018d5102da000407f84f1041103fe73e8c53007a36940018d5102da077468981711f52336a01ec16d000204ec0018d510286081c01e816d1ea203fc6d080031aa2077468981e11b4e110409d83e502da314c334817119b604f42318a6a8287000c6a8816d041604ee01e80031aa205b400081b919b604ec62981711a260774107800309e6354209dce7d007903fe01e816d1ea200f41f280031aa205b400080ff19b606e40288e6d02760d1c8118f4f0c32081c0ed90730a1a392a09dc3c715b503fe62980031aa205b40b88d1303ba45fa060c65914ed00f601e8d9e8137038c8b28098807b05b4000803d0716020c629403d996e0ee41f280031aa205b403b803d01820f8404d40c1800635440608c530772038c0b68f6f0d1e1c9c3c483f709ae16dc675409b812643a41e4885e807b01dc6298cb701361be403b8c53196e026c1dc83e5007a024c1e4886c81370ee4344809a807b366c629805b0772011404380031aa23bd433e8add0dba2124130803d19b6015407f813b1b42050c22c81788287016c6898143181236ac2218dc50676109422b83670a323d020a1c1d70296369c2288a6a8277336c0018d5102da0cf41e983771b2232d41b38605085e10f427c813b02f240b40d98d130ec234d40e78c09168103fe66d805b0062041408881131a2634d40e78c091b56110c6d0833d07a60ddc65a83670c0a14045fb8b40807b000c6a881711a2603fc6d0803d08b2312c018811d0aa503fe19e8cb506ce10f428c870d1895034e6258d1281830f5c1ea8dab15fa369a04ec0011dcd)) (q (ReplayFast.packedGroup 6 0x2c6d1803907b60734046800300f604140318cb701ba02fc629805b1dee19f43548075217636a40cd838101cb159423b40bf80c602fa06ec0e5105d018e0398d9f0016368c01c83db039a02340098cdb01be0edc06e8062820b004c593843a80f7024408280730026336c6cf80470016368c01c83db039a0234001800118a6016c0728ed500f63bdc85d86a91b52066c20285d51d062cac7678848820b002c00084050fa20f3205dc21b182901ce0008073087a02ec62980051d963682002c005007102ee0358073087a02ec85d8da90702150c6d582871b3102ee0358073087a02ec13c801319b6367c023803903de000c00080750cfe1b140858da11d0600b406c8105032a052c40684788217000c0098cdb008e02ec03a867904f2002c6d183db0002335c73b852d1a263b846cd81050216173c2d982911371042e6d585951b52040453b41058016368c0f18c29033901ce05d801319b6367c023800b1b46000c0398d13020a314c0858da12176049a085c279000211647418381005a3e746d48d9d0a860a346d5410580e6344c7708d9b03060a9a039c01319b605bc0398c5302f202fa039c6ab0cfe09e40098cdb00e636a414f8edf1b3504062ea85c7020101ee0058da30072004c66d80030002016c01d80e500ea19e403d907080fb0edc10c4063a10a1a4a01ccda700c601f401c921a817f1f4465b40399b4e138c01c407d9b4e01f404ec0df01ca20bc65b407d8016368c0318da107b20d0403e8d9f020a0274353867b0026336c0238061011a000c000807518a6044434982790216344c083814f017e023c8ed83131b3902fe00080bf00160414256410b83d6060c87040bf8016368c0318da107b20d0403e8d9f020a0274390867b017e0ddc03081ef011a000c6d28d5701da0ecc6728c5302161a4c088c1c7039245aa085c5b70a5a004c66d80470016368c13c85951b5616bc2d985751372146479741059b3e002c6d180631b420f640098cdb0006135c2718da501da0ecc01f83f518a61c8439286870d8a0e3c65b8f510306473468940bf80fa002c6d180631b420d041ec86ff1dea1c8c04e84d709c6369407683b307e9027636487110026336c023800b1b4600040598da5080a0ec404e839881671b2438883b309ea02761b384810a3226e4266407d80c636840058da30026336c21e84551832044468940638002004c0318451021611447418349001601f432991f280fb11447418349002610ec23b406388a2138c2058e8322ee012e32c84768017002c025809c8017002c65b80631aa2004c66d80411b3e011c00181510762054c62990bb0165012e0318d51039a002c65b801319b6010406f800300023d3c21e84590336344c353869b0d0e135c0a28404801702fc1e28da500c635440828da709b20f540058da101da0ec46cf8003000204ec21e8189033619e438f86af0bbe0fe43778c530b6e12fc0258f510c7201f4236865e8277002c10341058016405c6d040dd8006017402d87bd1a26060c629400b80c6354405f83c51b4a03b40098cdb00c20f4c0058d350112071c06e80c50d763d2206ec0dd0126000413c80d903da0a146ce400b81ba02fc1e28da51b3e0e141e980631aa203b404980030002079c06c827909ca2a1c21e84551a26072400540dd817e0f146d2806301ba354205fc1511b4a018c6a88d9f0026336c08280bf087a114422a8da11a260f4c1c28f8502233a240b740bf840e041427280bf18a6178c082806300262a1c0de40bf82a2369405f810500c635440098cdb0222135c543869f1a69044600181511b4a367c2ef867f0d8a0f4c030810500c6354407680930002044406c8279027634d42728a86827702240e38d20820b018c6a881511b4a037607680031b4e073426c81fb0d7e062410380031b3e1b0c33e85df18a63bd46d38cb5000b04ec00240bf9b3e0e14103406381ba32dc03183c523ad018e6d28209040e000c6cf806318a6177c33e80e900b6082400080bf1a2606040d981dd02d234d4044810503a607446d38d9d17be0c943f6410587a6024c000807b1ded02fe1e9820901a6000c6cf806318a6177c33c86a50cfa03a402d8001017e369c2738a8717be34d413c8089039e3bda069c01319b6041408380d28413367c00181890cf2177c6298063831e018a0c4c43d1b3e1bf43528cb51b4211440cd8da680c7018c06ec0dd021f00048b940dd98a603740098cdb1b3e011c001804109e2062485d810f0165062602081890026336c6cf804723ae11441d88da701323efc0cd4189808208240c48f4f217506260098cdb008208246298d9f008e000c05983b1031108260c7898a840f3d3c6d041c5817e110435787071f0906ce08c8c4a833b004c66d81dd03c60b246a8412793b201d2020cda50026336c02080031b3e1f647b78c530d123bd435081270026336c08381091a2634d40c187d70ce613146d0409b87a60ee41c2809a8337004c66d8003087a116484d8d12829713c40a58d508313314c0018d9f0fb2475c6d241798026336c0838041000605bc3538edd024d054e1d8801319b60e541e281451b3e32dc344868b0d0e021c06f86a90d8a05e469a81530fae3d3c689843d02dd05e60098cdb07ca000c0848a5f1c9e3e6c4f78d130306262a0a9c01319b6054c0f38495230a10f422a817382de) (q (ReplayFast.packedGroup 6 0x130c571834306220c2a074c0e900f22a6c54486290f1e1cac081881b1555040e53089690dea18a43cb875101d22a247768a768203141c2c482310466438c1d284ec81d303a48e480dc81d329844b480e78292039615d912881bb037403c8a9b159a18a43c7873b0e5618847178a89001625a443780b121962ae206ec07915362b34314878f0eae38bc54481d5213a08a44b4915b13e101ee208915e80f325a44f88079159a34fc03d8621107208c4119915901ba298415d80270cbe142468540dd80f22b340a480bb8192298203cc079151201ec56280bb1556119c48c86290f2e1d445da8a76817701e454480bb06ba29da05dc07b158a39743cb87510f2a1c2c3c787190eae17ec03c8a89002a02cc56a8a77073a40f457140b3844a075203dc07b157202cc1888a6121ea25a2059c65715c602cc195858b0176300461740bb80f201ec55c841d016634fc05d865715c60cac1a184a31fd2168c06e8e3d0a0a186c7d88df108e2118c1a3808114ee24643398e6512560b6463840dd8b1630046738c2f0a0a186c7e340bb817602cc52481492232034e28380bf8b161612059c07b157210740598a49014239643c68e5f0cae2b8c3ea84a31ff22982059cacd0c521e3c3ab80b28177195c57140b380f62ae403c8a89016613dc27c8ad50c3647f415d8a608167434453b407b8cae2b8c75d8471123202cc2318aaa80f301e45718cf308c620e44b4807b017e2ae475d878d0e66397c05d40bf883a10ac3e58ff11dfd02ee5558a771ebe3afc2c58be115a901ee4b4807900f62b8a05cc3ff1d8d02ce3c687330f0e29849098a48813b17ec79a8e630f4101ee75d878f0eae075403d8acd0dca27c203dcebb0f2a1b5c41c817f1a0e14a4114807b08e229dc48c89ad00fb01c47bc826680f705fc4a8407992d2298403e807b0cae2b145b48e3b1572065c03c8f1080fb226c54d807d157225a4395873b10de27c203ec96900fa05244fd8a6080fb25a45b48a6080f725a40ac8acd02fe27c203cc657158a119c48c81f70ca62b8431487970ea213841f280778cda27c203ac655123101ce0288113036e04e2031c65912350176121800080830c4418a804080b7246c1959119062201060208902808f48941888041a072241201fc655123900f615288f4807717e420a8536800b00144e94039815609ca012cb49190d004e2c682a50e89002e4f8800b054a264a005c2af00162794012801313d10096235857306063772009c9f313e21b841f889de801727cc4f885fb1d920abc2b989df1bba0c0c0c98c7707163792002c5930b1e2742001c0cd05264222000c03918a600940028d510016368c046801319b6000c0008d9f007a10f401f8da707b600ec1c58da91b4a11642788d130816041c0eb81010baa1a540738d9a807700fc6d3803d1b3e004c66d803918a600ec01280051aa2000c000819b0d5619fc2ef8cfd181e36940738cb709e2366c2058b1f0baa01e201fc03d08a2009201ec03d1b4a00947418349070200146a88013000236a4278840b0876039201ec00b1b46367c19f801319b600e4629803b000603a41c585df007e0ecc7dd86790cf6135c28c86f3016626e427a8b5d1b4d00e6002810f1aa1009601c80051aa231cc0124039a43600146a88041196e3694012803901d200f201cc00b1b4600e46d08c190e0e1a0c0028d51008232dc012801319b6000c67e803d9e12314a01cc43d000a354401281dd0016368c0098cdb000600e4629803b0302034c0d98d35007a139c2788da71b4a19a40e9848501d2131a01ec0051aa200041074039887a00146a8817b004b00146a8810f0026336c629803b004a344c083800b1b4636841a083d9000a35440018d9f2176071401c8da7087a0784273803d1b4a1bb4269848110ee1c4c37c8102807b00146a881e10016368c00185df0cf21bcc02c84f48073011c7c287030e0e1aac34180b9059500960128da507620542012c00b076a368a002cd9f000a010465b80391b4a13640058da3000600fc417400580e6367c01c81cd0016368c0098cdb000600f403a8005196e037c1db838f004a1a243428687094a1aa4838807d02de016c6d08d1318a6066c0f18076800b00f40398039039a002c6d1801319b601746d0809d048e0014354807b21750176031842f00e6002c6d1803907b607340468001009611640cd8d130d56017406e80c4800b01cc0098cdb1b3e011c01c81cd0016368c001809d048e3bd433e800480eb018c21780730016368c6cf833f0026336c023803907b6073400180bb1b420274123807d1dea19f4388839906b6001603a8c19000a314a05dc00b1b460f6c0098cdb00060004025843d08b2066c68986a715321c4426b80ff0731012e277804b081501f6039800b1b4600e41ed81cd011a018404e8692807b018c0058da31b3e0cfc01c801319b634d42428c150d7a1c5482983b1076e0d6c65b8c1f18a63d442f191e70079018e0098cdb1b3e011c01c800b1b46000c0318d350212121405d8128804b0edc012406389de0004031840a80f718bc0a1817280c7367c0058da30026336c001806303c61f1c689810700fa32dc06e801319b6041c02e83b100e6002c6d18d9f067e00e41ed81cd011a000c34a8693087a11043888da107323a0c25284b7101a19545dd406380e6004c66d8d9f008e) (ReplayFast.packedGroup 6 0x3e541148274853f09e45418a6f06ba091c5628d6b04362b0404a829f158e197c8ec8629072a1e3c38c83bc853f27a4052882b0ca60a7c52c82a3a3ee40e214fcac904f2091c5628a831ad6086c5608a410c060c5475690b08527340c65882859d5a075213fc72b0e7621ba13cc28504fe091c1428ac504f22afc10d8ac113d2258431487950ce240f40ea85e11cd10a165648247158a27a414281d512c205fc0938abe8523091c5db8ac4850b086c56082850b52091c4f4896101620a1e8508272850b086c5f08ac0848f086c560824103aa29bc32c8ac7048e2a4c2ee8284848f19641238285957e19540038960848f1964563821b1582015c4b0421b8a5a086c5648247158e33543c68e5f050a290465887d50b16128c52c81491802161455f85ef014205647fc8c8c850b091c10d8ac715920a1c0ea82850656162c52c89e910560aec6008585061a2afc2f785e9184a08a413a8961034602ac84342878b2e0a14195424784362b2432c8ac5048e307445a82851481091e14387a90ce20a445498659158a086c56489e914820a4c55f8a6f1c46091c5414293862a1ea433887a50eae27a462e91cf045225842df8a828523086c5648659158a0a1c5208c1d14de1e9c3b1859308ca2a8c29c89a4850f086c5648659158a26946bd8285862240e452c421b84361954562427b8192296210dca5914de27a410d8abf050a2a0c143865304f50a1e4f48ee9045240cc3ad87951d8a09fa142c4f907da0d747b48c910eba1d5c2c5858d0e3a1de40ea85c3053a161c1398395012a0ef210dc21b04ff194c563427ba09a2b1a13cc9e9048f05fc4b0422582fe3c6210dc5f9134a0a9469780690433034c0ea42118ca616b2104ca751151081e54182070b1e2b2432984fb15062b1c537843521a1081e27d8c9114dd07ee154827280a3014443e41dd8c2a2d2c0ebd10516cd074e0808cac839f13c463541cd920223ca0e3cf510c86020a0d9c303126506a6636863718ed06762c98f5a828341a4238814081c70c0c2f3400f81c6003a03ac1b51b5d018e6c18d7d070e3132023cabb008e2ab202dccd916a1011e0d98a8a8083012c1d7403f8c9e39aa01ec03f007a194c020403f807e246432a8040807f01040d4803e8083010448d81c7007a0106020846500c50106020805b1232241c1f8804680832474486805b12320104489865b18be244487c8914808323d4031805b1232247403a81d50082245459e846f1bcd01d602d8919123a243430080630b1e13ec4028c51094647746dd40418082016c48c891d121a180432d89111bce3a842c58efd1f7a2ddc4874041920e018c48e865b0081018e48388f5033a247403a891100b6246448282a511d6018c331419d8cb6067448d81c780b606a448c419d807a242c0ce8913120e011c02d8919123a2ffc881858b0b1e128c25481d50a06243a01ec91b007a244c0cec19d11d5071631b8d6880b7016c48988eb0cb2001a03ac0751216243448889070e6e1e5c32c8ebb123501d648686010c72379c488891900ea244c48383f10cea40ac48d8c5f122901d648c86391bce242c4889103120d018e25184a920ba243a020c911121200f448d863907d6016c48c84651bce0104198866280b700f403140478cb62442020c661121900fe329891a807b188401e804700ea247201ec03d1232010401f403d8082247401e8c93120900f6310814902b200f448440418c42010201ec03d123a01060208904807b246c02d89150cae17e448883ef007a3b2202dc91b00b6243c48288eb034e38ec6bb814880b7195c48883ef123607145f0805a838b162c2d381d509f6333a03ac6531236016e32b889b03aa2f3c4758757213a08a486a915b12120d7448340479236016c48a81d5029217dc75d80b30f1a397c023858f1232241c1af890b00ae23aa02dc1d512360524762878d1cbe016c48e8597008d016e0ea84fb0bf239ac11488fd217e01d2020c91b00820714484805b038e245202dcbe10b16016a0e3c91b222e241a0e2c7c301460cac1a1890f1d76162c254878d17c2244472f89150cba22d448c41bd905245820d4c1a9120d06ce36781d4835318a43ca867112120fb401e85c2833b05fc47e419b8ace001a0c4d1f7029106065278a5314a22dac52a40d58bd617cc21080d482f7110434d4179925a24ea0b9c0551d51054e15d82f482a303442da414f979631e20a5c61d0295012e32e804b2096252a0a5c2ed047a0c0a0a2c14912d5012e0a581a90caa19748a0814f03561c04138804b1162153c2e88ce88097197432a814b228205140d4804b0e0209c405880af029e1f3c8f9844b0471053e3da849e8297012c24a809302963ce4380414b82960e7c0258495012609c474988b120dd052e025849505860c32025d0b501460d3c1e38499028a02a42118fe90095051643982728287069c2c78c31072a04ee7b9830c824f163c855411197c20752087d17b17c1042e29289bb1a0d041624b8e5a820743c469340e994c2037606e80e903aa27c4064896881d327c403c81030aea18a43c7873b02920aec56280e91572037454d8969174a05fc5718a89211638ea081c0e9157203744f8865715c615d40a482bb1d763c34555878d1cbe20e47c88ad50a0a1fd435188b11a7d03a64b48a6101d22b1406e8d3f034e3a4c8e08c590946)))) (q (q (ReplayFast.packedGroup 6 0xb3e4aa811f856240f432986570c2a002420d811f07ba3ba459c86551d0a38dc74d837f1e2a119c013864b067e480208fc2b1023e0c3418585f10c91047e15882cf047606e432b86550806194c81e80c90ad20024233830121be137c0cf83510be2047c2c285891e16191c74780a51fb10d4616781a30562119c32b90df0c2a106c84380ab07d10b3e158903d0ca6195c004841b1942119c18082cf0caa100c1a88d2316ce46f48d3837f245e26e21a8c41b1d2210ea19fcc8f061a0c2c161832302c50b3e2338c8918d10ac6329817883f32fbc1218b1882f300240a486150012106c4b5846702f2327c7f8915b1d0a07e20bcc96b0caa119c32b800908360c040bc8c6b0cda1acc1d58e1116a610ec6ff8ad315b6061419f8d43198e38cc6408691228a114470b417992d605e415886550cae430420142b18caa195c7e9817992d619542338657001219b435983ab060235b40bc81f7158d0a3e0398272844702844b5405d85f62b5c71989c100ba2c2a0dcc033030f1454718412d8472088471840bda0d60c32004c61d0012106c74280b707f1002623388a91252061c84980b708ca06e4096861d08360fd423190dd017a0a3c11184ed0a2e04bc8f1800922c6192c32f40098c3a106c0dc90dd025a02dc11185170a9614fc276846308ca10f4181820b0792175c004428f837243740c3846506062dba05ec1b921ba061c14780bd16dd0a3e0dc90dd0a1e00cc1474187830e11940dc845904ea01cc181830d177e293a0c3c187026e057c84980b708ca06e420d82cf0add061e232812d030e477c7f68e9f12d5061e22a8b43016e11940968ffd0ae502de2338187083610ec30e81b9083639048e9815f21ba142c05b850908ca014471591471b9101468d0813900aa01420bccc3b02f238420dcc4650be206e429288c1073e118c15f812d08ce02041a884030ae20c0c8a3843106f60f1434883ab14ee405432f84c90d3a0ac4039858b04e60a742de877b0f22221a1a8c1b90be2149415d82e98caa0b660cd8954837311941cf8463057e0af42f8812d0c3a106c1fb846708763c3c1a881b906060b6421c82e9177e0a3c12e899c83730e7c1fb81b908ce420415e82bf083610ec09b84ed1e1e0aec22c837b0ade0c0c5928904873f0afc15e83e1073d0fde20d83f7057a0fe671b823887ef106c5ce843a87c326ec1fc8467115213b409c834716550e7e23381b9057e0af42f8841b13760fe445484ed027228a48db839f07ed0ba689e855485b3100c2b9873d13720f8416c41b983720ba41fcc41b015e0fa621d805504e90f8637191ed1f110ba60dc82bb08ca106c1f4843a85b315a427442b1857a0afc276837b1956377c52341b988c606e461c8a3083730af4016846705b20afc2f8820b05d220340dc83e102c207840ef82eb056248221f0d1d504e50ba6233820b083609d48ad8adb00ea45dc1fc42d988ce061e2328302825b04b42f882bb057a0afc45483fb07fe105404984ed08c60d1c23282d9030a3a1c0c38c7e85b30fec09682bd057e1054454809309da0d1c233813908ca106c1d283f708c617c40df80a50b0a0ba416c84a3162e0f82174c61d05d244dc23042d9825a17c420d841507f60af415f809309da0d1c1d283f71152119c09c81bf0b0a0294232846305b205841f0ccd917d2197a16cc12d0be2106c20a83fb057a0afc04984ed068e0e941fb88a908ce04e40df85850b160ffc23180a5080a3d44232861d08c2191c75182d90d220f8453c4415a35a04b21ffc58907fb024c7d743fb915204b415d813712a90fa602a813707d10fe64d08b1720e90fde15f82bb23562c5c37443f59ea235e477343e99d3e25d21f1c69110f6241a1f0c0c314f50f7685383cb0cbd04b62328467025a118c358412da1ba04b423384630a2614541ea805512510f5627690df027104b609689cd08ca038a1e8c07314ea09d21e4c02f20dd038e0af82bf005e18740719162801338646428d1f1ae2002470643c58a1228a21dec31f12a90ed650c900c876705fc4aa43af838625521d4c4ab0c122f6a12fcc951b62097c6f14375887a260c257837487431c3c138439d819a102a1cdd0951d050dde818857286eb12944c4436b854a24da1b4c18f23f231ac5f2432186420c1a1b2c24316090d8e1528a2686a7250c1f589448697141c2c290fd16ca471a09dc1a702750d1684e81d48683153c59d433b83462ce477f8e9b1dae161219bc2a51c7108961128a4c86330e8c8f99000862f141c1c08c3306fd0c4e20b84b71e4a31543d287570e76363c77141d3a1b6074a03ac1db00e9010602083a881cf3ac407342f5830610da179c5fb0f41047e08f88e285c7106c1d04115822a1a32169c51123950b2e4dd826883eb26ec0fa42c981d22b820f2c1e5208d0ac630c8a34853f00cc2cf4291945e15c213dcc57184d09e62268b9a8137143458a4045808a026a123c2d30bca111a10dc2bb020246f2103c6710e361d6c868835d09ee357a001c003157e09ec0ea8247158a09e4103400384362b041238ac504f607544d282a505222b248858ac70ac61834282858f04f22a0c4158d6b080637ac72689b7000616c2148c653048e2b1413c8a83158e18a44d28795054a19c46b585c284f725844f4829104f62afa148c9e9048e2b1413c8a8314de35ac1ae829f0522) (ReplayFast.packedGroup 6 0x81e6278409106906960428d770f72334c25180bd08522fcc420808d0116069444788470c060c5446741a59fbe081c38b8c0b10a9061e01180ab0162023404588d111ae061c52c8d770f72334c46684910b1e15f45f98765109e1ea46584187810a127c21480bd14b1008e32986590046061c0d38a59034a0b540d380b107750b5605581a0830f196432980b1011a021c0c38a5903621c5c43481b7877e21720d8c8630e7202240468ff71081061e01186590ca602ac05881a30342061c25184cd08ca06c41c681b70566238446188a320860de2159c089011a021c1df82070e2e116c45f41b78112023404388e7118a229c1df8fe120c106c6044888d119a234446b82b31175068604d8588830f008c32c8653011202340458187119a234446b88bb0afa163c3b782d50e8222ac7e784651525061e0588089011a021c1c6818708ca068447388c5114e0efc7f08fce8343068445f820711850686046808b0952373a0c3c10f030e20da087c089011a021c47388c5116e0efc7f08f228047196432980b100460f0c08783aa830f023404383bf040e1c5c39c87b0821f0e340d3839e8047061c32984130156008c24b80350c563a12011c1a10ca6061c0118229082619640da81b7015602c408788410ca6104c0d8831310c906c60d88e8f0c1e305c6614313836206e47478659010a0c4c418860d17c216a437586590ca618d43188eeb0d72065423c431384522fc4189885c821f02c40dc81b7014a02ac042819f0346043c5a884ed10623d8c3758ab72072210419f831310390cfe04488511132199c45e4313811a021c27c8d9506c2228c44a8313112d068632980230826196405280ab0162021444688d111ae23240d088bb037229640cf81a3021e13b44188ab7062622aa0d0c1a714b1061e3298659010a0cfc0c380a50156067c0d18271021e23da0c3c33f030e00c41d286e90cb226dc1384187867e194c2098659015602c41388187006a0e9a0c3c0a50162061c88681a122ba39c219fc653082619640db80b107860e341cf838d011a021c0cf81a7075a0d343e68ab7067e1c5c7ef83c115360d8446d433f8e721d1c19f83510f610f0e046808b119a234446b857d0eca1ea46818a59109e069c30882bb20f10eee1c6839f90d2219c1038840871b02344488893111e1fc444481a710b90de643c888510d621fc1038a7686ab16e44d643519fba22f219fc089011a3f3c72a8894840f0234043808b1ffe0efa00ac621014205240ac8043067e0d44050804302b2081c4fc8a110bfa0d7431280150f2a28943388057144e466c2e182a51329081e1a8804313b614642fe82070e9626e44638a12840f128c0508149040e0d545278a0f14250d56312878f0f2a1e5c3ab87190e161d4471289f4840f14644dc86550c521e5410389f086a305644f080a1008605640a48621067f07040e88c10859f453c8d98ed70b0d07462f7841d012f107c718404382b2010c5498b4f0e9d010e0218e2f008605640a48519012e17045aa824103a1025e457804382b229f402181490a3226e42e0835104822d5a021c74b06ba0fac3148015059e1e3c3ca8797087a1d5c38c870b0ea20d5429083bb07860e348a183db01be010c04b8fc306f10bce7eb839f1ca90b3e0ac81490142000c167833f14a229fc6bb8a811fae0bcc1cfc197072a46ca19fcb710c4a1e3472f81491c5e2a3c51d8d27153e40f432a833e86a300541b08a9f15263b143c68e5f0292028451d831515d62a446bb8a5283a305640a480a11d761e3c3c687970e76397c3a88351160e2114423839f160612a47ab8f771efe407475c88b90b3207445e2439f9aee2b9a1a8cebb0f1a397c050815902920c545758347950235dc528433f8c42291416483ef1c5e3b2459f8a9685f3107462491951fe241aa167c9e31c5e2782158c5bb2262136a056c3c7079e02b41fe4279812603446b241dd837208e20e0c0090446055620d843b08ca106c0aa8ff108ce002415881c12342429405e81dd0a2616241868b2f068e0c2c7aa8c1683bb119c0aa841b1fe204bc15881c108ca468485280bd00660be423181dd0012052419f81bf014a0b3c2028278859f052453c82cf080a0c04534433f829229e48d090a5017a00cc17c830103ba3a1c13c87b7059e15ba17cd1b70cda2cac86b83fd069d0706231846503810b3e016859b06f62f2213cc27906022aa2158c11f00120ca4231846702aa106c7f881dd08ca047c00483010cbe468452782b115ea2bbc8bc805715e22c4427c878f0eae434448b42b19bda31e41c58df30ba237da0eec1851dce03c40df415588ca05520ebc14914c5055623181550383047c32f4155915206dc097813708ce047c004815505560aa47698ef30cb246842e685d30382227c0a441c185f226bc12e8239043e322c1948af51bed055645481b704e5047e00486570562047c0eb82cf08ce0cfc0ee84df06a207040588155207a31a4718435183ba0b3c23386570562437c004811f03ae185420d812f07a1077616784670cae0ac486f8009023e075c30a841b1fe21a740ee812f07aa29d48ad818683bb119c32b81dc867f0b3c23386570562437c004811f03ae106c19f83511fe21a740dc84ed025e07768ab90751342205c32881dc86a3119c20d828f08750cfe1678615083632fc0bf8ff11ed5)) (q (ReplayFast.packedGroup 6 0x33d411481ad854a099a0c8c65d01d218a43c68e5f1f72086406141878c42002a0bdc2331a7d004600881d882eb004434a40c5802203120b8c0110dbd05be43d81950079055e51982a5132d04f62a489f3055e277c0b78157027905be2b98d3f13e5055e2a4824d047e08a479586b9046a306c0298c0502ea055c0b8869102de07320b8c5490d2205c45f1819505ce0cd46f741718c360aec0bd41578a921a4430d82bb058e0e1c0ab82e71a2e3f040b88be3039a05ee278836882eb18a43ca86d704ca264a0b7c175039e2f8a0abc69105de37b4639833517c504f635c8882825330041bb412388fa002423f41099c064914706410198ca2d3207fc705074103e65f08ad681bf470c06dc35d20d9026631c804c80c3196c001404d8ca62af2022c657002900de1f79112801f11647a7400d801e062c006800f02da03e46b880fb1bba036c3e88cc920ce33c43f386890d161a8435486c5066a37dc0c18d1f020e3f048e6816f02520b1c26b843d085e354c3298476801f003c00680f91ae203ec6ee80cd0fa233240408f0521b207cc00e801f1b2633c421e837f0ff214b434482130d5200040b782511a3e0b9422e854a801f003407c8d7101f6377407e8e1901b61f446648e0d00c20f4c0268081006e380c4c3922f008a241c4ce800f054207c2026c011001a05b407e8e1907a6018407c8d7101f6377406d87d11992060c0c58d1f19e207240268e1d1f821f9c19a82c70d0a37dc3a987d305023882026c1c909b205ea006c7d11992020c73c804d19e2003470e80991c1a048c344818f0fce35c204cc00d1c3a39e40268cf1003e020c3e88cc90306063c68f8d111ae23a0c06f816d087a11ac0b7869b0d4e13643438e1901fe0e3a006ce79003e02640418e79009a00340808e19031e3cfc606400d9cf2007c00680999ece3832006ce791c0600dc00d80830fa2332419e818f1ae2037c04c8d4703ce06bc00684811c2a0f641db91330731026600887d11992020c73c801d1c06013467881011c32063c6b880df067a3bc46c980370212060c6068d1f07621a5c04c82c70d0a455483b8df720920002091c16d0d52060c09e8d1e82030044701833d00c239e40268cf11de2364c01b80830fa233241dc8f6f070a1a244ce86f906ce060c68f822b020e199207ac619221103c60fb8a92811b068c091408b96e60c32044c3610e7e3f2a03ac17f2182463c8ad402388be1cd456b40118046226c0788809102a01d43c68e5f0e760044011808900061f8c0aa8d7710460bcc41240898022008c31084630cba195c41182c9108217ec0d88311062a40e440940879e36073c68e408583a646f203ac0750e7620740c38011010a028c40a407580ea202404680890e76207c7e783b1010e00440118d3f1d3e22f46bb8864810f0ec439d8011010a20b40c38101102901d638c82070e7621840c380111aee1fa2008c011004607543b58fdc80230754011876b002201d407a884080eb01d441888371aea20b203ac08d011615fa008c075002220c4078878f0ed21c64011808b010e30f44088657119a3f7c3f7817f111d021e32a808d011615fc4704075802220c4011808b11b230f432a88da802303c43c78011105a008c0a480751c76008c0a482bb1f62103439d8089011a021c2518493091e2092043c02302921da464d858b1fce20ca03ac0230c4224141818089010e022c69c8cbb00ea01cc6ac8ce31ea205d4631401180460524042801102ae0c7c43281911f6206b469f8421036d06b632b851b0045064601180110c4206b48be415781e21e3c0ab81ad0321055e078878f02ae064639d8655106e008c0c387f30cae444c00187e3102a039c632415780460524042819102ae20b47d88d3f036f107c45888088323008c0a4865500221884042905f049a093c0c88657083a41146d941918046052430b82ef2236023404587e11b8e06448b08d5d066a36f20d6c023029217cc15d8b5912a90046078878f0046052430b815d00220aec18f823d0caa119c0db84c916f60a5c64d4011804605240ae80f10f1e219423380230292141489a8657010a195430b8087011606dc21184c916f6210c29285431f9a0c9c19282d70022126406c81ad1976339c6278ec6840f02340439018836f1cec0c3c089011a061a0d8c63f116a162c5f08830834b08941a54187903e3f3c41240f5804602340458c6681e318a4011c7e31076196c011880880230c9c04280d9058e02240458acb1a72395c07880f505ba0b6c0084023902a008c33686591fa64302011c653036206940c38023036e130456581e5198609cc3088a1a836f008c0c381b1075609d40648b1b0b023a320d8c0230fc10696011808d010e022c65e818700460eac13a81b901923f120c3c023102a069c56540238ca6008a087c30d05860c2c191805a8047196401180b1030e0694087820714b2023404381b10e2e06da087c089011a235c4628893021e3f7c232871711ca229a103c023030e069405280ab0162000c04280890116081c18691b30586313c44f8d3b0616109c1358d3109b234f2103c08d056622243f8888e834b022404688d111ce230c4348ff709521d043d587d50d96215a0c3c0230162061c10381a5112229dc1f580b1040e02240458d3a834b02ac05881a501620b541f7885c85ab02246a186331a99) (q (ReplayFast.packedGroup 6 0x5fc6498657000629845288037133505166e68655192605120a8ca5b14a638bc528414594c218a43ca867114a6296c71785a5045216fc5284115a10642b2089cc9312a903d64df899c81df148c08b40d197ba09fc54940cf933e15c4309878a818f0dd44c1897b1309014600c81d6805b4684011c9550033017429980230516031c016865d00ba195400c90d709a2012c2118c97093e19640d5830300a2481401e82b910f5006602e852f0cba195401180190f3a0a2c67c40c7805a1974687402d8caa008c07a80ef00ba14bc01685f10a0a2602016c52f0a4e1e741298e3f0e09006600c802d01a2448406380ce81eb18ec32c80f5234213aa07ac65903c2017432e91a10e0208342ec879d227d033e06784d281df197402e8655004603bc266804b0cba402464b91f281df008c32a811300ba1964228819301ea28140a48ad70a6203bc5a2913f01b21f440fd411380ba196401186550226114422a846701ea001c08a82fb057607c208ac25d032a08cc08a88590619044e02e865900461954229845508ce001c0898117031a263c0a489468227008c22a81950caa1964003802309460bec81c8311128e0d0c4a4402380ba008c08991210a4a142428284cb11620dfc609411380ba044c295411986de0192089c65500ba05443ce8145019a035c0fd854f214608cc32a805d20d622c474d8a070fd6068c08c81130bb21964594880f05f61eec0b7414580ba19540a2415180ba0aa40a2c5331915031e64585f10bda308474d80cf065d008e02e85251c8617c482b85050bd217bc1a7865500ba14bc32e87eb222a196424c80c70e02176401191f701ee09ca011c1490045031e3f5905701960c740c4802384b2008a02ec65500530b6432e81510052017415d8523224208cc11886e7232608142b3865d1ffa11da02ec151040a15840a2823103360b342b381490ac20bec0ec40298ac205140a8823103360b341028567042600a406580cd018e066c0a281510a4608c4119856105761b9c1c0805d040e09243e880f70c460c346ad8c8f1cb600c441f81cc840f00a4155827280bb05442b38231033643ec01480cb237608cc29180c705761b9c32e86eb08ed00a62b0814502a208c40cd82cd040a148c11985670cba203c10380cf0f8e0eac02e831d057600a40a986e7170a22c2103c14502a2066c2b08231059a08142b3820704270bec0a481d983b20002103c151224205140cd880f03f60362102c14502a20ba406481d31802172487186550b42203c0658d5a828b247c0bf8955028a0814314817f0ac2195415d81e6840b159c0bf896a828b05fc4aa817f028a436c32641458ace05fc0a24041809601041a78d8d051642a414d41d983b2251a0f8c96b0c52079e3c68e5f12ca25b47c8896683b32b5c121897082a3159c69f91f112d503be86d81508077459c28282bb224202740bd86e68023164c27c82c70c5200ec45c819d184a0cac3ca822d0ebe19c436885351e960f4c077801080bb052402e41cd832a0f8a0dbc65d001506c6767848d085905068b3915881cf13bc348409d81ce34fc30d86290f1a1ccc3ca86d7013a35d40e681b1028227d415787bb01d208a42fb89e513be264c0db82a5188a12dc2228267221e08fc1c384e304bd05064dd8505118208c40bf82cb028247ea0d8cd7501d202740d88d45222626c20d8c1e7036207640ea41e79aea03a44f089df07da444c4c941d9a1b6039c0e685051a7e188410d84710a4a0c0c78288f909de31fa0d8c5f701ce07346ba80e90c521e3472f87950ce23ee4813910b09460c4414e81d90362426420e849b04d211c414741d993c246744ef41cd813a1884102409d813a1954074409d813a039c69f861b0c521e5433886210cae000c63281d9039a18a43cb87510f2a19c41de82b083b3278419b8992839b08c443a91591821027632b80e71a7e186c001809d1806073204ec9e5013a06da0e6c9bb0a0a23048ac91fb1a4a06420dbcefb13cd06461d989dc83033c1429440e781ce146a09eca51066e266a073c5050c3618a43c7872b0cba195c07383110f3a04f40c888f903022ea40e641818c521e3c395865d0cae039c188813d1a7e064486d821b030106460c880e8827b197432b80e701d20c4409e817f036e0754469896c836f05fc86d822512a904f632b80e7062219743ce813d0a0a186c0db88f9039b39944fa41b781d243b40ea413d81ce0b6c32e86570f3a03a431083110a0a186c0db813d175207544698a64836f0b6c173865d0c4205fc08b81b70d721f446ed8276836f11ec27981948323075446981b681cf195c07389f501ce06444a5855d13b9064632e80e90c521e3472f878f0e76279c0e689e481cf039c32e80e90cae18a43c68e5f0f1e1cec3958191036e076453f81cd15010766314878f0e56195c0738191036e1974074878d1cbe1cec0ec8a8f15421e7c53541d9839a2a445b58a6c839b12dc7af8f13213e394a0dbcaaf153e2a345b58a7a832314140bd80e70c3606dc314878f0e560602073c5050c360644073817b02fe25540dbc2bb22423a6c019860681cf06444a580e713b9064632b8191036e27d44f284b713cd06de0bf896d036306bc25b903914a906be81c8a568323197407486570c521e3439987950dae1e3c395862103222abc54f89b114f617ec5d88e95070e) (ReplayFast.packedGroup 6 0x264559895f007a32b411489a3054a01c413386d90f06279c0bf8fa71501026601a8cdf1346043c51f8827006a026455e895f022237a43bc87770eae397c52b82170006358455081270322279a093c03501322af44af81d50042049c86a8155033a2a0210bc65b0069044601a8099157a164c088420d860e322c14c8c8c840f2af418a8aa11626091a0c4c58f03a9043e0878ab9134600d404c8abd062a35ec0c481118b16163c0888ab4833b0d8454841898efa32c2087c659006900fe0528274806b00fc55e8655006900fe0c4810f157600fc0a4895f041a2aca0c4c10f0c7200d44af8007143d043e55d803f021e00d201fca57006a062401f8575003206720d7c0b110e643020cec2bb157618a43c68e5f007e3e440ce8ab4834b0ccc805419d956600fc55d86290f1e1d5c01a895f00ae1b9454890cf1501062601f8575006a257c4038a00807f00fc4f34123816206240bb865d024502ee1888ea6807f02ec5598a5703aa257c8528abb0c521e3472f85f7014a40e413a8311045200fa05dc639006a001c4af40698192006201ac06903aa00d40ce8ab8806b02ec55d895f13ce451c0348149157a00d4683816e833b2aec314878d1cbe17dc8138311157601a40d781488177279c55d80690c521e3c3ab895f14da075405d8ab304523b648ad8a8081770d145594069934602ec55d8069040e257c0ce8abd1a7e08a451f85fd188a279c11f824302fe09ec55a419d957618e403489e7034a295a05dc069144202ec4af406995722acc0348abb040e00548d786570c4a2af43c68e5f054a26d46588c1d0b160672034c20700d22aca0cecbe1139101a655d80150cae2af40ce91af00d2162c5f08ab484273e9c0604207840e2acc4af89e7041b032452b42078a32002c1038abb1572084c05e820d1579084e28c8573040e08a44af915b157205540e88c11018211c418184ef1c320fb4540420d9576004411486290f2a19c48cc8ab4840f146455d86290f2a19c436b895f0016081c55a89a31572186c28682a51bd2170c131858b07ca08fc2c1855f0cda3a3a103cc251575077605281d104ea38dc0ee41f1847e414207cc58b0b2603e20f0c3ed018107661af80c083af0fc446a41cd857647920dcd0db241e141c20d914d1c3506ce88683fc834b2af42fb8ab9104e3004526858b15021e14060419b9d3e08a4314878f0eae258c612909d12ca09044b3413f8a2a00bc160808f232234a209ac2c70141044e20e80090876300c0898509026a06ca089c2bb1f6232e2072c127056d037e41482728183037c32d8a6f022626e453d89df0336039406080df103229b42548a4f12ae069432c850d0b0a029481c827314ee162c188813e834b255c06f865903aa039453689df022629c453b8fab024e299a089c113034a29ca072c0c112ae039452741a598be037a0c6cca71ee903060c6899d146e180c18a819b01be277c5278957034a29c406082930f5219c48da82851bd1069606f865902fe032453b810103aa0a944a9419b822629ca0c6c18d14f5044e0c6811314f5064e13c80c90349044e4ce819314ee14b408982d08327196406f418d8ca6037a089cd7b062240e452740df94f218a43c68e5f0f1e1d5c4ef818d0c72255c06f8a4f0c7603245388113032340e4052831104ea193c85c411392ae037c4ef8a4f019229e408985c0814b0294151418d92ae037c52789df01922be206fc18d01be255a0c6c18d0a322be206fca79031a18a43c7875703aa42741148a4f09fe29e4527818d029218a43c68e5f0f1e1da40ea82bb1f2229cc3ab90d50bee1e543388a6701be31d402b8a76831b07544ab8a4f14f206340c88a71003205248a38027032629ea013cd3f046608c405e816f0a12009a0c9ca79031a0644538801914ee05fc75d87950ce23e2c080c101000506464a789fc831b29e40ea865d14ee195c4ce844914f5062615490c082ef04cc733416f82f602f430b811f1a7e027411885711c6a153c8dc41458ae2042a02ec7a7094d014602e8f9300a104b67d683ca822729c4087c65d002902f601a86210226088a047c2c1061900de624906b0c0d00d601b86570caa00d402d81490c42002c86d808f13f602f419d8fb71e3631ac90e40bd829227ec310800b017a47047db40bd8c42002c7b08d3e811f00dc0a48655006a016c310800b21b634fc767848d011e069c74991c109d9023e01b8655006a016c310800b05f605247c9899f000209ec4ed89ed0486264a02dc1490aea18840648d77207a010c139827520fa15ac17d91471676370c66480010506085c7b88c85009e04b419d80bc8087023c05280ab021e068c0cf805a806b195c01b804314b6051401b89dd029205ec69f8231006a191c600414582de00dc0a489dd02fe06e40a2825104f6195c32a862102ee17f431387950ce2000c09e82c882ef29143138795149229444cd8671066e000a0b7c657006e010c52d4145806e05242d58c01006e05242d5814502de19540c3416f8cda32320a2c037029216ac06b86550cae48444ee817f221a456c05890e5047222043868055224d00de32a8c93006e064452980370cae051411486290f2a19c44ee85bf14c10516314878f0eae000c52d89dd0a3a02c40bb403794a2294c32b8003006e38bc52d86290f2a19c453080d31e3900de32a81451b9a))))) (q (q (q (ReplayFast.packedGroup 6 0x3c34188868113ca0c24206861d03463fc4843419d93ba146423189e51e1a0aec022418d9cb21e44310800b031a0b1c31082fb06522bec532418d858e18843bd81490ad606348cc82c8831b17f4312878f0eae0b1c3d381490452296c532851d062a193a0bbcec1006905d60d3885b0f5e36e20b9d101006905b602081ae82cb068c0d085890b0e00e42868e70828b2cbc8d9830d06163a3c15d82c316da11ac0b18c168087010c13a414187de38ec0cb8b21006a2da44b14113a242044a09fc2bb046234548574139a2420aec0a08fb0825340e413980a923ed049e7008dfd090a3502083c87b007903ae3b4875709f615e486a40db8db61222069c6450be9033e24383950799031e15d80210162197c30b8b690319021e7c7918102c901fe2f7840080fb01ac060839106da060c0c5807d1e9a33ba03ec6b9000201fc0b68477087a3d346b68dd91a3603ac13e8107039205d41ef84db0d3501ee03d803480f30d6c80f4037801a02f402281490c5200dc3c68e5f133226c40698cb0806f01f40608079008a044401b814921b6188400680bd060218a43ca86d70ce2021c0388905149a30042c590b71211021e782822901823214133847f0ae2039c2778543190216e4643407d8c4201e4164403780f218a43ca811104521b5c06088fd00fa264a006c111006e3c140068111006e01140a490db009e38d40c5843a801b052408880450a1600cc01b8c01001a1eec718400d806e044403c821f0c421074006853b0ae100de0228037010e0444063814921b6252c4aa8233046245648718cfe818f021c01b811100f2011431081491f260bfc28380c10ae2031c71582cb1c962f5c2a380e6818f3e4c17f908f018212340b980e701b5021e01b811100f201143108087137607d42338523029247248d481350ae2267c0678127025210ec23885eb018e27d2094c9bb235204fc3b640c7818e2d7a093c111006e01144dd91a91299042e7ed8924810f11c403c840308ce011431080c102920bec7c981350d2100de02280870292141c01b8133101a049a01bc0450292141c86d8087022201e431080c10602042c2018f930d3204dc09790d90d2204d45068457043e0b1401b8e8f0b11042e02281490a0e021c08880790c423e4c085801d005e00cc10f8571025238c42a08b608217011423181491f2604d4310830121b60444060810b1c6a013c073410b8216044471b8234821701140a480790c4203040aa8f0f05fe042c7c9829101cd042e0aa847c810f011408880790c4205143dd82fb0c42011403c8111029204e44dd810b02fe030424691c91ef63b3c0b98691200a102c6358c4f019a05dc04390e508fa41ac8094173937623e41be841b041104e6060846308e202e4181906509de257209ac8f90701044669f8044817f02f475d8e270c4901e60a480451f2601e405e8029244501e6022862100f2195400380bf0ac205242838d3f1d9e1234088813521ce1db409c821f1c6247f4233861e826b3b3c2838127a02a38c2088c045029202fc2b080791a7e3b3c1bf86550c42001c32e80c123921eec06d84670cba133460085c7018e091206dc1730d6102fe0228f93029101e6022862100a1011602d801501820284310804500f2056409a8ebb0f1e1cac05f835f1166448c0888034817f011451d86210182016c03c8135008a056418080bd002a0c5406d8a7d1bda0ca46a9865d01ba101c1f68dfe80f3011405e814900b602840608079026204ac00a865d013604d475d878d1cbe049c05f8cb0826b016c0ac8045017a030409a88af161d04d605e85fd151a1d3454f4079802a0284101814900f240dc0e18095024e17f4312878f0e5604d43a69123068d04d600a865d0bfa18943c7871901b629f49248a9a824f22bc51d407993b617f40ac89e10e9a278a022c05b002a11c402d815900f2278403c805b008a049c75d878d0e660564050814902aa28e401e8a7f0f0e0d1a03cc0c100b601140938ebb0f1e1d5c3ca86710e3200541ae90d109ee052432e8d5f00f10116022805a824f016c0ac80c1024e18a43c787950e3219c400a814914ca19741068a8d00f217c4768412780b6028400a920314c9044632b830108f61bc41948c6f1bd9043e80a803480b7290c09381350222043c060865500b605542338a23145623fc0eb405b824e04d40888621021e030470381350caa296c02d90151446287451590eb0069049e32b811193d6258c521810f02aa1f940a48111062a2b42088c6250f1a397c52d8aa51aee2b4401a84b71d69043e0608621017a052454a822313d6296c6bb810f006a1e3c13f872b0f3e2a12087cebb1639003617d800c8207436c05181d281333c3c61540618d220302026ce0b03e6320a01ac06101322a840608035021e28fc23a847300062a44081804c80c300d40308099021e28fc01e803509ae194c1034099806a013401a846d006a00f432d80c1006a000c0fb80991566196455c83f1021e28fc31c84e10e92279c72f8a5719620a4c0c98c2e821f00d432c8099156600d40878c5f1569043e55c810f134604440938abd1926295a093c2a50b1a332c52b410f821e044615d8a56821f2ae40ea80c1006a043c32d800307e20bdc04c8ab30a0e18442fa895f195a11cc62f8ab521a60c5c81a8aa103620dcc0bf84031c11043e55c81d50182) (ReplayFast.packedGroup 6 0x141c081807a816707542fb8ebb0f1a397c02e899b002a006405989ac80bb266c05d84d700ba031401a904b127d031605d84a900ba266c26b8ebb1efe0d0c061878f0f2e0f941eb8311051a1cec3a8901d01da072c1e38395090e122c20c81990d76031481287dc80bb005469f899b1282017401a80dd018101760d3805c81bb02ec00a84d70c423c5c7bf89ad23420d4a05fc62119ea1eec060809d070215c408481f5060502ee4a08011134e269432e89ad1326195c4cd80c90c521e3472f89b103aa17dc059c799204d01768e08f608093324c8cb4015934e0046091801100ba17bc20f841d1c6218a43c787570246005474f8229025900560ce80150452424c02e819d002217ac091841d0be6074483c80b3083617bc1388275015638d41138cfb1a2a195432e85d30b9a13340ea8b130aed0056314878f0eae012400a40b38022017409181d10291017628c805d0089028613881bd04e90176008843b0c42048c02e8e9f002204cc18180a10cba13bc0608f0f06e21eda050c19d00ba048c74f80110c420024608405d8c521e3c3ab801504520126290835d018100560758123002218840ce81c1009200540a4862905761e3c3ca87910eae1cec050909d00ba08a474f8a8d1c762da40cb80352042162c64d84a31d5e29fa050c1d5002b012428c8015008a16dc0ce80110cae09e40918519057634b418680a11aee0772050c01102463a7c5938e3719ee10ea00ac5b70c420054649865e8093012409186550165012602481231519015e20e9194809303ac0248123002218840ce81c101423aec3cb875100ae2e3c5cc81a5017d015e0a48ebb0f1a397c31c812300221464310819d038203740a183430176128c90a8fe90336015c57f4143994a052206ec63901ba0c4455890fa81bb0d0c251834e81772e3433b8b968143048c0088621033a0704050903906220d0c195858b221a02ec06e8035180e2e2206ec2bb224206840458e3d1d3d02fe5c78677173102ee251865d08e22e3c27984b7006a05d44be40a1802a012632e80e88023012405e8123151a02ec02480110292028400a81231d761e3c39d80bf1aee0b3c01a83951f463f3c25b8197028a29fa05fc0490022048c5738011002a197405e8519031902ee0248011002a052432e80bd02462c045c18b872232164c2c58be116fd012600880a10292005432e80bd024601246bb820d0be216142c58e2f017e1e543c686711cbe2a6c2de8a9f06624892024c011002a197405e85191c5e06345744011802238bc024801101760374075c12314a10376314878d1cbe1e3c39d875702460aec81c830d0622065c195864f0b16161c1ca8fcf006a35dc85c8e9e817701240a880bd033a0044314878f0e76048c59882bb061a065c4bf8d7702ca441c01a40498246054431480bd002201243c88a51057607540598a8d00bb17dc02e40b381ba2942024c6290f1e1d5c8d885db06c202ca008c049024605445c18b2d017a2e1c0088b7f0bee18a43c882bb00ba2e0481c80bb17c101260a88a9b02a2256c5298177009200d40ea80bd0c521e3c3b48143153d01260a8895b14a605dc15d80bd0c521e3c3b4873b0eae064407588a5178643541cb804906ae085418684191ed903ae31487950ce21e3c07581d4832305444ad8a5302ee0aec31487950ce21e3c3ab80bd0a32188484e851d20662f045e184f70bb63c345d989c31bd207c462241778576067489080bd0c521e3c39d8757061a00fc6bb819702ca08a401a83950f7e14720a8c6290f1e1d5c0d88229024606dc6fd86290f1e1d5c3c68e5f033a14640a8895902ee42940c88344836f18a43c78757036208a484e819d0f1a397c0918519206605444ad8177113a06440ea41b1833a048c74f90930a3200fc0a84177817a39ca0acd121054504b684e8966824705640ce8519036e048c0968159036e048c0d88655000625b40bb8311207225520d8c65d024606dc0ac819d0a3204b685281b112a9048e0db86290f1e1d5c0ce80b10246197479e84f701be0a1a091c19d036e0564314878f0c42000c0e4863902ee197c18890390246294c659827f081a00d40968318824706743108122839306740db81590c521e3c31091c5006a09fc0e4865f02462a7a0e4c003033a02c432a80e901823f9414e8272836f06dc314819d039203a4001878f0eae0d1411480c11fca0a7413841c98caa06dc0ac86290f1e1d5c1a28229033a456c0e4804b12a9072631080030c5200d44aa82bb12da079c5d28c070952186c4ad83110d0207342069227060506de314878f0eae0d1411481d5033a456c3ca8621036e197416441b78cae19c41ac896c836303a431487950ce21e3c3ab819d057638fc696830d0146324c59c8d5b1cb6006c74e88fb09ee14741148271053a16f4766896c82ef18a43c68e5f06563b0c603858b02ed06be24c80348347168c01a41a1857640545b482f9025e04dc30e8b608173448405c82a2833b067428c8621036d06760ce80bd13ea252c4f189dd002a27a45e78629057638bc5d280351f3227820cec94b13ba14640229121033a2f3c0d0841b1dca14542898e46833b252c4ee9203006a195c0ce41a1802a252c4ee89e503422fd401a41a193d200544ee819d1d323f5a0cec9dd13ea18ec75d819d1296277400a89e9004218a415d8c070952)) (q (ReplayFast.packedGroup 6 0xaec00a805d003a006c4c080670b16168402d82a30622032c04f814b0e5204c473340678b0a002202ec0090b0a00ec02480450c42002c32e82bb0022162c02d83111fd63a6c4568b79018627d202dc011065628b2024c03b002a00243108507000e32e201dc05d129600540048621007608142b8403b80123e4c02e40379c460302011c2051f25005600a801100b6008c15d804880470054011818704820022011c0370012143430d85f50c521e5436b8015000a00443108f870046019c32e803b0842107c060857322da3d14169823f1a1202bc1e78e6104de08a4131826508e201c41b5403b8012008c033865d00763e1c01b861b002a18842b9847b22da0b4c02e915b03fe3c8411c40678012143430d80490bea162403f80668093004400a8a5a80470024011804900f601f4001407f8cd6162203ec037002a004444580bd002a031203dc00900460054314850d0c3617d42068037009202f4008807d00f6125c1868a5a80f71e5c3a8878d1cbe004403d407d8f2e1d443c68e5f0f1e1cec008803516f2121c1ca807b8b3a3ef42c588a117da2e7c3d98bfa8093143430d85f523fa025a011c0091f0e00dc286861b0bea1034314878f0e7600543108023084247f48b680350092342403d80af019d01ee00a8009002218845bc86550ae63fea024c37705a5008e286861b0bea103431487970ea21e3c39d8011017a008c0588ca7219600d45bc80d11cfe036a011c0111f0e143430d85f5081a18a401180a312e5008e0118034806f002401b850d22920122011c0bd0f1a397c3c7873b0022008a024c009017a1884120865e8077143488e808c806f00dc00a801114b602e44b140378012143442188ad0091008e4c88bb900050056004850d002a027401b8023115a210c7184023802a0274004802321b6143401d8a3106f611ac060862103020c0c073403b857605ec4ee4037804600dc69f8053218d00de3108009002a0274011920f21b6143401b82bd14620ff47e44037a1b63e4c90780370c3614342fa846b14320c0c366402380123e4c0048015013a143469f803b0466008c6e588428047008c01d801f009300242868e308077008c69f8009002a35d4286803b00fa02cc718403b9a7e436c04e80c10c521e5c3a8878f0e76483c2868621016e08c4458800300fe0dec514829f1d2e0e5401a84a31f463bb44c684da8047002400a809d241e1434011817b0076150c8b3920f21b613b41fe8a28807706cc80140378a8a09341f940238012005404e807b017a008c8e48ba923de40d4755815d045e00ec60b40238c420c0c0118009002a0274907803705760af40568954806f012401b408d819a035c6514049802a1884024894a806f002400a809d00f634fc2868843006a186c2fa840d1aea0abc01180bd018218a45d48003047a30048af914b0a86055c778872c8047002465680090076002400a809d00f602f46ba920f1fa6102c07b8023239239bc01a8229006e0334802862107ca18a43ca86d7000a3a5c2f98be7011a08fc13181571efe0d8a046c009002a027403d80bd0a1a34642c58621047a0c44196832b009225b203ececf1a7d01ee17181b8806f002400a809d1aea188405e8ba9239239bc23f8c01206a05742a185f3201d008e86d850d04ee3d0c45840159aea002486d8621022203040068037017a005431487950f2e1c2c3a882fb00060b241f884e103de008c03e807b0806472401a8f1713ea0894532407b8d2200ee2a18c0080473e4c0044015801204440028d75006e030431082fb1f2618a43ca86d7059208a4235813501ce01ac0d640098012188400a91a1001200ec00a8023179d00260048cf3007702ec01d807b002a00240bf896c807701ec00a8009029202ec046803b14c90236004808d00f61974314878f0ed22b7c5718ad9218625b45328395027502360a48015006a01ec32e8009000a1884314878f0ed2023404e80bf059207547ae8ad8817f2e9c5d58ba3054a34ba046c0151a7e02ec119823100f60234004896c811b01ec0048015016e188408a8a65057600ec90c80e30256023205dc07b001227d2059c5230c4215c48488ecf15e6027203dc65d00f6001200ac05d001200445688005002a01ee074844903a9005632e8149001202cc00a807b017618a415d878d1cbe031405f80350aba069c1889007168d03160088ad0817f1e4400884a91e1a31847ea80bf02aa2e2c1cb8bd2817f2ef41cb8b7c8177052415d816c81670044916407b80222afa004c0090cae000a004c1490c521e5433880bd0012047c03d8655017e324c09e8a6080f7002432a805d017a047c26b81490022188452d8aa501d205040638a8480bb00444b140158022296a004c4d7179d00164c980091336005406480051292009e05e8c930019002600a899b000a02ec26b86210032002400682bb224204e409f898100ba275c30b831f004e044c0a9405d8012003431487950ce2266c00a8139018200644d680bb193226a2004c005017a26c2002c0bb000a12bc02e899b002a02cc0818019135a01ec06083f11e6e270c4e38009001900164cd801500ba02cc0818ebb0f1a397c00c89ad00f618e40618fb9000a270c09c800c8167005402e85f7133602ec01a84a9016600644d68675018102ce01a84a9175e300203dc01500ba266c05d8ebb0166) (q (ReplayFast.packedGroup 6 0x302023c3e7018101161c380c080870e2406040418716030201fc071018100de1f880c0806b0dcc060402d890210b2014c49b0069009e24e8034803b127c01a4019894200d200ac3a30069004e0d38034801b106c06a4009857e447a002c0110012003432b8013003a009c01f81d502fe08ec0028049081e0302009c011006a004c0138411001a00fc0ea817f000a38a4060401380121954164800d0cae000c06083f1007e05e402484a5082e19bc1ca8b2b0021003600680130005003600486550592011401f81d509ae0fbc0068179009200447fa809e801b002401f81d5004e0054395800d002208ec01a90430181005600486550592019c3bc82128027195c004400d8092009c5b580c080130024164803b003200fc01d40098076002400a800d000a00ec01f802d03a9002602285b7001a001401f800900820302006c0150086011401d801305920034282803f03aa00240148037057604e40138047006a210c02480c10e5e2daa023c397018242dc3a180788053180c164804501820fb418a90b0802700ec021805b00520064028821b1fc5003604b803b002a16dc0c981d5001a164c2db80670026332c15d8036808705fc008402d81ca004200cc0110caa005400c865d000600b4013804317a200d41858307032e0aec33380368087006432e8655069e104c185403f80b6010c16480190022453c58d830b00ea16040cf8701209e00fa021c0110b6e010c3ab804700960e540b291b2808716dc36a8053002a40f46498043012e00dc11480671ca20032029c779013a37a400640478192011c01a85b70eae1cec02580151a0201240aa80271f9e30b40cb8003061a023c0a285f1218234ac730919e80970324002903d00862e4404b40479aee0042020c015216e1ddc72f8041062232c401d9039006d01061f68c910bb642c200ec655008e047c20e8041003a0b0474d832101a6088446f4047a1de02a42058ce8808342646d9403fa23a4442011c0630181007e74283f88033195400c801f0cba00b200fc0190382007c890831d00461c0413940238032008c00f82bb061a0c6c18e9121014a32842f1826d00a600fc0d5808b16c2227c10e82df0b8a44ec03f403f80321954011801f2242029465082bb010a0c6c18e8eb6803f197400c86550046354c75e803f008235dc167801f074d01064078ca0803f090475e861f1aa600c400f841f074a363405a889f16b201bc2e282fd1c3900fe00c8655004607ec13a8c8b0be20c142c485a300a24232011c02302b20b3c04980750021008e15590408033195400c80111aee00641208097004632b400284f904e20aa413a9093008219741888057007e02ac26a8c8b14363a3c5b680468033008c1388275012a0aa41559093008219740ea8019000a19540258069006a0eac036831d1f1a065c0138045072e0222036c03519160bec0f2822f00f6049a034d1f71916286c18281ed1afd012e32a802304e20aa415590930cba012c8fb8c8b1d7a17cc182834f0941012e32e865500de01040ea802304e213341d585cd0ba615da023c2b50576011c00a40238caa008a01cc3eb0181008e020865d062200e401180150482025c002822909f201f4001851f00221d546bb8e5f1d7200d201cc019002200e40d38e93238208e201cc0410452075400c8005006a00e40cb8027008a104464e4039802200e4186804b015606ea02bc2c32191012e00c82c10471011e01a806f00da026c3b340418096197401c801100d246dc86090a503ca175c020403983be00e402386551435011e0ef803905520aac01d912101b100e601d801100ae0c6c0fd82710072014402340578cba077c02b820f01e609ca02bd0a30401010603a80411db5011e0da8fa0805b00440aa802d0076012c266834f165500b601d804502aa015c04d81d5005a001427d91e90092075401a806f082e0e5c7d282b5008d027e8f4803480af00ec04f81550576015c0378047808e00543a086010f5640ec320409f82aa0122002c005159d027600280f8813700141d44047800a011a04bc00515ad02360028a0a80ff00144a3407d800a433203dc005090501be002845e80db001419c4067800a1f6a02ec00513e5016e002883c809300145564045800a2a2a01dc00514c500de0028a4a804f001454e4015800a2b92008c00512d5003600289ae8013001457281890591001e20e8034800b001c31487950ce20044006803b02fe0024002801514a2297401b8a64800f004401d80090c42001c16440118022001452d400d800a2772004c00513ba02f4006803b0cae02f408f8621001217bc60840098c4200ec0048657017a047c23e8027026202ac06f8e66804f002401d80bd0caa451c01380150c42185c32b811f08fa04cc0508f6b21a617cc0e891f9206d009e310850702dd00160138004801709544658f7c800b00ec00a8009000a004431080c1009215bc0228629057644843ca86d7001635dc01f80a5207238fc114870d167609cc1bf829d04c6099c037806d00ba197403a91bf00b638c40e085ef1d2d017647d8e71188e026c78d8c8c80b715d48df8b791ba23ccc668400b80b6002402e85150a2617bc01d8049008a1884005865d22420aec00a858706fe0c342098e471d2d016e02480450576162c183831100b5017601d800900920114310800b2242) (ReplayFast.packedGroup 6 0x3e043ff80108033000402f80c1207e014c01387ff02d6401405080611e9e3a0c1a480690031009e029802700be006c04680c1000240fc08d811d0e1a14f403080951fa60c3c42489b300ad009e02f80b90182014c0008b23004e0e74018d16d00c1009e01380008037000400d8295004f02541b7401b80be0304029800100c602e400d853f0a92009c6fa900500c1009e87985f501ae046c0b5401b8002017c0be80c1207e014c00d87ff00fe010c008cf4f0022009a00dc00100be018c05c8095016a014c017801b0062046c08e80650a9617d42828e0300ba015a031c08b0001017e0008167006205a46df801b005e035c04a811912a9014e17a8000808f00040be80ad1d0600c403f403980c231ac01140159592100c04f80a0800301d40018079008e01d400a8001000a02b401c82a5006e02847e98052807301e401c805f1fa631ac31e89f080bf01e403b8039880604040504001802a000403c804700ea018c23c805f0806037c050803f007200dc5c78b09029a026202fc04700ea000400a806300f2017c4f881c70162019c49280e680cf000403c8047011a017c4f8806722b608748cf406780ea011c000801500c611e403c80b91fa60e744c58c6b218243cc65488fc80bf00dc02f80a080c701e4031808108063f4c1ce8059218209440198e8313e20a94033408180f2028401b807701010216086817f1e363c1a040c0790201018e03c808d00c6028408080810cda0abc02c8848810319b411b40639fa60164014913a80bf01d403c8fd3002a0a94029c0291bb900560008079017201d44d6808f006e02841ce805f016a02b4014809500b600547758558802b02e412890f300a600bc0198511005a00542d8405f80f201d401e89ad006e02844c58c6b009300a4592400b80523212000c0750092020403c84030142017c000809511961c3c6a487050016018c4d6808501b62bb2040c07500f2025c4d280950101025e03a8095010226b401b80a100a20e7412b802900ea3f4c02481cf225d020602480750102002c014825d00fa0d041bf4081808e01d4024808104ae0954066803308160dfc0304081810205fc014825d00fa2cec1bf408180020ca415789f7029d019e0678dd7008a3752024c049008e01660c5818f00b1018e050803715da30da02fc05f00c6023c01b83651729018e4d68ba104862c2202fc03903c207e44d640598fa2070a02ac4030142025c50a8037142d0126787804780ea037400280b50416018c02a81f31ea20a9c0418f050102262c04e80d901c20334065801b014238b402c85b70caa095c5ba8d53000225bc024805f008e30d46a7828904b605c202ac06301ba02d403a820b000a019c0668257070201e407480e300c2008c7e988e9109244ec02a8523017a392a074c0dd016a01d4105810680cf01e4031807501ba02d41058107016a0014834838300cd018e06e80b500ea082c03c8063011a036407480e310f503a605a803c81cf00a403e40e381b202d4105800520d21dd4741806100463f4c42488e881b302d47a8898b01420f3c06c406381ba02d4676807900ea037403180b5000a3a0412880cd0736019e205806080c7037403a8079016a082c43d808d00c63f4c03388fc80c7037403a8079016a082c43d80df000a018c1f140df816a100c49080a081bb01e44b480dd00ea037c4a0807901ce03a4071818b01d602847e980ed073a095a076d13b109202f407740eb806e2582074c0b90a0a02dc08b8cf081cf0494071c07501c60284072c0370005038e03a80dd00f231ac6f0819481bb01d403c80dc81bf00a44ad896303b2380a06ec20b12d2000c01b80a11316462c01e40499bda01246f7405780ae31e2047c08f0806028206dc039122d03664bb8039006e25f206ac4a51b09017659981d915dd00ee02e803a81a7137401d40d1842200ea067c1a90075032684b803a818f2eb401d40c597e600ea061cc3f0075030623a803a817f11a401d40bd8c5a00ea05dc611007502e6306803a816f158c01d40b588e600ea059cbd509522f32057c635007502b6236803a8157345407f40a98a920182052c1471b110286050803a814706147a88d89041502863188e18813f00dc5864073807e321200ec01d12d9008e01d80230c6e071426e80451acd007600e810e805318c401d401d807627d4318803b026e001c23980750cb204bc00e862b241a001c002801f230e09d403680730051027686c810e813717fc3008aa68127024c425404b83b2012c80d8708812f00e40f08a26812b194c01d409393ea12a44f440538076095c87985ef187d00460298d4b00820042048c40b07020182047c03703c226f2046cc5f0075022e12b825501ae00bc0b54089807e31f2042cc791b1609846e9407fa00a31ac62d40438086383203ece0d22763f4c021407b81e223b203cc659007501d632d803a803b024400e40718be63be2037c007035d01b606b84d2802b00542c44069824e01045e34067a0aa41ba031cf4f00b60f1a02ec2f7190a017470680451c05017632c82f708da196c02d8e190082380a02dc10b0805010e0218c8480af37b40228dee8023353472484851c890016232801108ca05540468465000900ee002803a803b024c00e4005800a0172029ccaf147a3102028cd530815010e0218e1880970e4c0604049870a)))) (q (q (ReplayFast.packedGroup 5 0x28403c800c800f001c00280ad00f200640058f5120ca42f407e80a1101600360728968801700340054019801a002c00c8029000e02b47a88005014a01e44b291690036141c068401b800e01e44b480ad000a258c4b6800322d200dc023875903b201ea00cc007015a0a9c00380ad1ea200140008277226a365c6c4894a801b01e4006800700320dfc00280ad19ba116403581cf020d00660508041003100360068045003300a4701400d80523832003c001000e00540068007016a000405d8183087e1f440c5812100320aec0ad80c505e20bbc69b80a7005600bc01980fb005a05cc00d90ff020a0c3200dc26f00f2015200cc0070fa2062c21f83ae801b001c00080bb0032006c0c18e790d72048400682eb1356452a00dc007002a000200cc001000e013c00ac029007500360008d3720f61b32003c07908f2001c28c800d0ada005478780d8802b0e04021400d88f200041ce90050176021c0648121065a0aec06282f1001a092c05582b700e1001e00e8079000e000c23c8015006e02841c081cf080640141ce85b3010e134c3c08019003623c42c988ee803726ec00080bb1a0e35540bf907b1d9e00348088ff1146100666b48d6f0882343200ac4790006001c00e80790032006c5fe801503ee00d41c08d690072082c85e8d5480370064001800700f212bc0fb801b1359006623c8003000e01e449c893d006a12bc1c08e0b216647fc0878c7b0121001e00e8aa3155e01e45538479004e07dc0238001135a00fc00c80070b16165c5ec8507070206041258024800f026c00087fd000e068c59b80c50ce60482023c0370b2602840e7839d0b6635ca013c479154e01e449780370b260e040509005073a16cc2698e0f1c0a387c02284a9013a321a00ec03d004e01345ea8ac903ee11e44d8803f0032011c06a801c8033128c3f68018809b11e400080bb009a42cc036800723123af45ad404d88f2009c00080bb008e01344e28bcd016600fc0fb8007034602740698c85003e076c10588810ada13f44f2404d806a0354257806f013a272c8118088808f011c6b781f713962f3401f80350099011e0518c83070200fc70580351389009e5538beb17f224d40fb84af139e006e01f801901461fb464140199ade310c8ff8082800301e40008019015a02fc00d900502c600bc7a9839d09be11640298251005201f483a89408037000400c845900a6018200cc0290002017c00c83810036014c060807d004e40140b5811b012a014481f830d136637da013c0190702014c02140198036017c06080530172006404a80270ab2156c2868a030085009e000805f003240fc0608053008e) (ReplayFast.packedGroup 4 0xed479d4019800202ec8c6855f08b23cea00bc079000202ec1f289210032141405b80850aad004e00880150016001c03c800105d6004c0e78ceb0142005c490808500330ab447e4017800e01e400a800b0022002400981cf00020bac05481cf19d602840398ddd06aa3882009c0490079002600b800700020054008801300f202ec501840b080640140e7850d01ee002478f81be802f00440058001002e0bac00c845900c1006600080110176005c17682bd018e3a948c682eb002a437c050800b000e01e479d89b713fe11e4046801f1fe221242768fd101e9005e003800b0a8a15440214013800202ec15d8b6303fa1eb2008c015000e01e4000801108060e7480281cf065a00a486f8019049a3f4c00d85ef0026030c226805a8027004403c800100323f4c173801521be0e74802832d0806073c00582a3025203dc0df80170026024c47e401b80020314692850d1c8e18f40104019800e01e40088029073a40141968015000200646db80c5003a14343e24011802a000400580070052010c8d1801b05c200746da8db7057e3ecc3e08e131b720014008401d88b207a46e0401b800200a40058043017617cc226916c80330004561844f0d990056000800d802a002e00580591e1d002e003808d12c601e400583e501b201ac025895a8017)) (q (ReplayFast.packedGroup 2 0x5c0078fd3200a073c00c82e5003617bc29f90df1b8235c40af912b243a24c42e5400f800202ec050801d02c2078c0f584790346007c8c6855f001e01a200fc00101760b94018401d80020064172801b0a7e1534021401780f2005c7e982af014219b4490401780f2005c0508403218223f200dc0010176) (q (ReplayFast.packedGroup 1 0xfc0018c43006e012c03d400f807a0024105800b0da611e40058009041623a48478e830045001e04680068013004400a80010016001c03c80090026) (ReplayFast.packedGroup 0 0x2bc04a807500020034003803d0012082c0058079001e00144b4894112c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32941 : (runProg 6 (evenMask 217) (s32941,get4 s32941 0) p32941).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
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
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h52 h64 h84 h85 h90 h96 h98 h100 h103 h108 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s32941 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4182 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z795,(R (R Z5227 u22 22) u29 29),Z795,Z795⟩,⟨Z2072,Z6718,Z2072,Z2072⟩,⟨(R u57 Z3030 57),(R (R Z7745 u28 28) u98 98),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z4506 u100 100),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u7 Z1139 7),(R (R Z5365 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2295,(R Z6843 u28 28),Z2295,Z2295⟩,Z3357⟩,⟨⟨(R u71 Z369 71),(R Z4781 u22 22),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1445 u84 84) u96 96),Z5454,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u57 Z2521 57),Z7157,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3645⟩,⟨⟨(R u108 Z579 108),(R Z5021 u14 14),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R (R Z1816 u100 100) u103 103),Z5713,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2757,Z7469,Z2757,Z2757⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4278 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z847 65),(R Z5289 u22 22),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u121 Z2119 121),Z6743,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,(R (R Z7768 u28 28) u52 52),Z3071,Z3071⟩⟩,⟨⟨Z285,Z4578,Z285,Z285⟩,⟨Z1189,(R (R Z5382 u26 26) u90 90),Z1189,Z1189⟩,⟨(R Z2347 u125 125),(R Z6867 u52 52),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3415⟩,⟨⟨(R u65 Z431 65),(R Z4838 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1594,Z5505,Z1594,Z1594⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7256 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3690⟩,⟨⟨Z629,(R (R (R Z5079 u26 26) u84 84) u90 90),Z629,Z629⟩,⟨Z1903,Z5744,Z1903,Z1903⟩,⟨Z2855,(R Z7590 u28 28),Z2855,Z2855⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4311 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z924,(R (R Z5320 u26 26) u90 90),Z924,Z924⟩,⟨Z2207,(R Z6777 u52 52),Z2207,Z2207⟩,⟨(R (R Z3234 u61 61) u64 64),Z7831,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4638,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1279 121),(R (R Z5398 u26 26) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2428,(R (R Z6993 u28 28) u98 98),Z2428,Z2428⟩,Z3470⟩,⟨⟨(R Z491 u90 90),(R (R (R (R Z4905 u14 14) u26 26) u84 84) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u1 Z1672 1),(R Z5571 u29 29),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2644,(R (R Z7354 u28 28) u98 98),Z2644,Z2644⟩,Z3739⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5146 u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5779,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2903 u52 52) u64 64),(R (R Z7649 u28 28) u85 85),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,(R (R Z3986 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4383 u29 29),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z982,(R (R (R Z5337 u26 26) u29 29) u90 90),Z982,Z982⟩,⟨Z2241,Z6817,Z2241,Z2241⟩,Z3317⟩,⟨⟨(R u7 Z337 7),Z4711,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1378,(R (R Z5415 u26 26) u90 90),Z1378,Z1378⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7106,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3547⟩,⟨⟨Z538,(R (R (R Z4945 u14 14) u26 26) u90 90),Z538,Z538⟩,⟨Z1729,(R Z5685 u100 100),Z1729,Z1729⟩,⟨Z2693,(R Z7436 u98 98),Z2693,Z2693⟩,Z3786⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5197 u22 22) u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u7 Z1996 7),Z5821,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),(R Z7707 u98 98),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4058 u14 14) u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4191 u22 22) u26 26) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z806,(R (R Z5232 u22 22) u29 29),Z806,Z806⟩,⟨(R Z2080 u103 103),Z6724,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u57 Z3034 57),(R Z7749 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4523,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5370 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6848 u98 98),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3375⟩,⟨⟨(R u1 Z392 1),(R (R Z4788 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5461,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2541 121),(R Z7178 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3653⟩,⟨⟨(R u108 Z585 108),(R Z5035 u14 14),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1825,Z5718,Z1825,Z1825⟩,⟨(R (R (R Z2770 u85 85) u118 118) u125 125),(R Z7512 u28 28),(R (R (R Z2770 u85 85) u118 118) u125 125),(R (R (R Z2770 u85 85) u118 118) u125 125)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4286 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z864,(R Z5296 u22 22),Z864,Z864⟩,⟨(R u121 Z2126 121),Z6751,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7798 u98 98),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z289,Z4594,Z289,Z289⟩,⟨Z1212,(R (R Z5386 u26 26) u90 90),Z1212,Z1212⟩,⟨Z2404,Z6875,Z2404,Z2404⟩,Z3425⟩,⟨⟨(R Z462 u14 14),Z4852,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1601 u96 96),(R (R Z5530 u29 29) u100 100),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),Z7273,(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,Z3707⟩,⟨⟨Z641,(R (R (R Z5083 u26 26) u84 84) u90 90),Z641,Z641⟩,⟨(R Z1920 u103 103),Z5750,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2864,(R (R Z7595 u28 28) u52 52),Z2864,Z2864⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4330,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z940,(R (R Z5324 u26 26) u90 90),Z940,Z940⟩,⟨(R Z2213 u44 44),Z6787,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u128 Z3246 128),(R Z7846 u52 52),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u71 Z319 71),Z4651,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1355,(R (R Z5402 u26 26) u90 90),Z1355,Z1355⟩,⟨Z2439,(R (R Z6999 u28 28) u52 52),Z2439,Z2439⟩,Z3489⟩,⟨⟨Z499,(R (R Z4920 u14 14) u84 84),Z499,Z499⟩,⟨(R u65 Z1700 65),(R Z5582 u29 29),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,(R Z7361 u28 28),Z2649,Z2649⟩,Z3758⟩,⟨⟨(R u7 Z710 7),(R Z5167 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1973 u98 98) u118 118),Z5791,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨Z2911,(R Z7668 u85 85),Z2911,Z2911⟩,(R Z4003 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4411 u29 29),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R (R Z5353 u26 26) u90 90) u100 100),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u108 Z2274 108),(R Z6823 u85 85),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3326⟩,⟨⟨(R u7 Z341 7),(R (R Z4733 u14 14) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1386,(R Z5421 u29 29),Z1386,Z1386⟩,⟨(R u128 Z2488 128),(R Z7128 u28 28),(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3579⟩,⟨⟨Z544,(R (R (R Z4949 u14 14) u26 26) u90 90),Z544,Z544⟩,⟨Z1736,(R Z5696 u100 100),Z1736,Z1736⟩,⟨(R Z2713 u100 100),(R Z7446 u28 28),(R Z2713 u100 100),(R Z2713 u100 100)⟩,Z3803⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5201 u22 22) u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z2038,Z5837,Z2038,Z2038⟩,⟨(R u121 Z2955 121),(R Z7716 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4083 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4239 u22 22),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z810 u96 96),(R (R Z5251 u22 22) u100 100),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u57 Z2089 57),Z6730,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3048 121),(R Z7754 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4543,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5374 u26 26) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2332,(R Z6857 u98 98),Z2332,Z2332⟩,Z3382⟩,⟨⟨(R u65 Z415 65),(R (R Z4792 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1553,Z5479,Z1553,Z1553⟩,⟨(R u121 Z2548 121),(R Z7200 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3663⟩,⟨⟨(R u108 Z591 108),(R Z5046 u14 14),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5723,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2829,(R Z7528 u28 28),Z2829,Z2829⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4295 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z897,(R Z5308 u22 22),Z897,Z897⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6759,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u128 (R u108 Z3114 108) 128),(R Z7809 u98 98),(R u128 (R u108 Z3114 108) 128),(R u128 (R u108 Z3114 108) 128)⟩⟩,⟨⟨Z293,Z4610,Z293,Z293⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5390 u26 26) u90 90),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2408,(R Z6883 u52 52),Z2408,Z2408⟩,Z3434⟩,⟨⟨Z477,Z4881,Z477,Z477⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z5541 u29 29),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2632,(R Z7295 u85 85),Z2632,Z2632⟩,Z3713⟩,⟨⟨Z651,(R (R (R Z5087 u26 26) u84 84) u90 90),Z651,Z651⟩,⟨Z1924,Z5754,Z1924,Z1924⟩,⟨(R Z2875 u103 103),(R Z7609 u98 98),(R Z2875 u103 103),(R Z2875 u103 103)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4347,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5329 u26 26) u29 29) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 Z2220 108),Z6807,(R u108 Z2220 108),(R u108 Z2220 108)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u71 Z325 71),Z4663,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1363 u28 28),(R (R Z5407 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2451 u103 103),(R Z7034 u52 52),(R Z2451 u103 103),(R Z2451 u103 103)⟩,Z3501⟩,⟨⟨Z515,(R (R Z4934 u14 14) u22 22),Z515,Z515⟩,⟨(R Z1706 u98 98),(R Z5657 u100 100),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2658,(R Z7413 u28 28),Z2658,Z2658⟩,Z3762⟩,⟨⟨(R u7 Z719 7),(R Z5183 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1981 7),Z5800,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u128 Z2921 128),(R (R Z7685 u52 52) u85 85),(R u128 Z2921 128),(R u128 Z2921 128)⟩,Z4018⟩⟩,⟨⟨⟨Z161,(R Z4477 u100 100),Z161,Z161⟩,⟨(R (R (R Z1124 u85 85) u94 94) u118 118),(R (R (R Z5357 u26 26) u90 90) u100 100),(R (R (R Z1124 u85 85) u94 94) u118 118),(R (R (R Z1124 u85 85) u94 94) u118 118)⟩,⟨(R u108 Z2281 108),Z6832,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3335⟩,⟨⟨(R u71 Z361 71),(R Z4750 u14 14),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1391,(R Z5426 u29 29),Z1391,Z1391⟩,⟨(R u108 Z2498 108),(R (R Z7135 u28 28) u52 52),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3619⟩,⟨⟨Z548,(R Z4964 u14 14),Z548,Z548⟩,⟨Z1771,(R Z5702 u100 100),Z1771,Z1771⟩,⟨(R (R Z2717 u84 84) u100 100),(R (R Z7451 u28 28) u52 52),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3818⟩,⟨⟨Z765,(R (R (R Z5205 u22 22) u26 26) u90 90),Z765,Z765⟩,⟨Z2047,Z5846,Z2047,Z2047⟩,⟨(R u121 Z2962 121),(R Z7735 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4114 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4268 u26 26) u90 90) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z825 1),(R Z5266 u22 22),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u57 Z2102 57),Z6737,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3058 121),(R (R Z7761 u28 28) u52 52),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z269 u14 14),Z4567,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u71 Z1175 71),(R (R Z5378 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6862 u98 98),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3388⟩,⟨⟨(R u65 Z424 65),(R (R Z4796 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1579 u29 29),Z5491,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2560,(R Z7250 u28 28),Z2560,Z2560⟩,Z3672⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R (R Z5073 u26 26) u84 84) u90 90),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1893,Z5735,Z1893,Z1893⟩,⟨Z2843,(R (R Z7568 u28 28) u85 85),Z2843,Z2843⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4304 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5316 u26 26) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u108 Z2166 108),(R Z6769 u28 28),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3211,(R Z7821 u52 52),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z304 7),Z4622,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1251 57),(R (R Z5394 u26 26) u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2418,Z6965,Z2418,Z2418⟩,Z3445⟩,⟨⟨(R Z487 u90 90),Z4895,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z5565 u29 29),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨(R Z2638 u52 52),(R (R Z7333 u28 28) u85 85),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3733⟩,⟨⟨Z689,(R (R Z5132 u84 84) u100 100),Z689,Z689⟩,⟨Z1937,Z5766,Z1937,Z1937⟩,⟨Z2888,(R Z7630 u52 52),Z2888,Z2888⟩,Z3955⟩⟩,⟨⟨⟨Z88,Z4366,Z88,Z88⟩,⟨Z969,(R (R (R Z5333 u26 26) u29 29) u90 90),Z969,Z969⟩,⟨(R u108 Z2224 108),Z6812,(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u128 (R u126 Z3301 126) 128)⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z4679,(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1369,(R (R Z5411 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2463,Z7075,Z2463,Z2463⟩,Z3515⟩,⟨⟨Z523,(R (R (R Z4941 u14 14) u26 26) u90 90),Z523,Z523⟩,⟨Z1720,(R Z5670 u100 100),Z1720,Z1720⟩,⟨Z2662,(R (R Z7424 u28 28) u85 85),Z2662,Z2662⟩,Z3778⟩,⟨⟨(R u7 Z725 7),(R Z5191 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u7 Z1990 7),Z5811,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2927 u118 118),(R Z7692 u28 28),(R Z2927 u118 118),(R Z2927 u118 118)⟩,Z4042⟩⟩,⟨⟨⟨Z165,(R Z4487 u100 100),Z165,Z165⟩,⟨Z1129,(R (R (R Z5361 u26 26) u90 90) u100 100),Z1129,Z1129⟩,⟨(R u108 (R Z2290 u100 100) 108),(R Z6839 u28 28),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,Z3351⟩,⟨⟨(R u71 Z365 71),(R Z4761 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5450 u100 100),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u57 Z2509 57),Z7152,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3635⟩,⟨⟨Z573,(R (R Z5000 u14 14) u100 100),Z573,Z573⟩,⟨Z1791,(R Z5706 u100 100),Z1791,Z1791⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7463 u98 98),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3827⟩,⟨⟨(R u32 Z778 32),(R Z5215 u22 22),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z2054,Z5856,Z2054,Z2054⟩,⟨(R u57 Z3020 57),(R Z7740 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4154 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4186 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z797,(R (R Z5228 u22 22) u29 29),Z797,Z797⟩,⟨(R (R Z2077 u100 100) u103 103),Z6720,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u57 Z3031 57),(R (R (R Z7746 u28 28) u52 52) u98 98),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R Z4510 u100 100),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u7 Z1141 7),(R (R Z5366 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2306,(R Z6845 u28 28),Z2306,Z2306⟩,Z3359⟩,⟨⟨(R u71 Z370 71),(R (R Z4784 u26 26) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z5456,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u57 Z2522 57),Z7164,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3647⟩,⟨⟨(R u108 Z581 108),(R Z5022 u14 14),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R Z1817 u103 103),Z5714,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7472 u52 52),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4279 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z851 65),(R Z5292 u22 22),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 Z2121 121),Z6745,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7769 u98 98),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z286,Z4579,Z286,Z286⟩,⟨(R u32 Z1191 32),(R (R Z5383 u26 26) u90 90),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2401,Z6868,Z2401,Z2401⟩,Z3417⟩,⟨⟨Z436,(R Z4842 u100 100),Z436,Z436⟩,⟨Z1595,Z5508,Z1595,Z1595⟩,⟨Z2590,(R Z7265 u98 98),Z2590,Z2590⟩,Z3691⟩,⟨⟨Z631,(R (R (R Z5080 u26 26) u84 84) u90 90),Z631,Z631⟩,⟨Z1905,Z5746,Z1905,Z1905⟩,⟨Z2856,(R Z7591 u28 28),Z2856,Z2856⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4322 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z926,(R (R Z5321 u26 26) u90 90),Z926,Z926⟩,⟨Z2208,(R Z6783 u28 28),Z2208,Z2208⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7832 u52 52),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4639,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1280 121),(R (R Z5399 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2430,(R Z6994 u28 28),Z2430,Z2430⟩,Z3471⟩,⟨⟨(R Z492 u90 90),(R (R Z4910 u14 14) u84 84),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u1 Z1674 1),(R Z5576 u29 29),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2645,(R Z7357 u28 28),Z2645,Z2645⟩,Z3754⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5153 u84 84),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5785,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z7650 u28 28) u52 52) u85 85),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R (R Z3988 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4391 u29 29),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5338 u26 26) u29 29) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u108 Z2269 108),(R (R Z6819 u28 28) u85 85),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3319⟩,⟨⟨(R u7 Z338 7),Z4722,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1379,(R (R Z5416 u26 26) u90 90),Z1379,Z1379⟩,⟨(R u108 Z2485 108),(R (R Z7108 u28 28) u85 85),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3550⟩,⟨⟨Z540,(R (R (R Z4946 u14 14) u26 26) u90 90),Z540,Z540⟩,⟨Z1732,(R Z5687 u100 100),Z1732,Z1732⟩,⟨Z2694,Z7437,Z2694,Z2694⟩,Z3787⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5198 u22 22) u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1997 7),Z5827,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),(R Z7709 u98 98),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4059 u14 14) u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4200 u22 22) u29 29),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z807 u96 96),(R (R Z5233 u22 22) u29 29),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R (R Z2081 u100 100) u103 103),Z6726,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u121 Z3045 121),(R Z7751 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4526,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5371 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6849,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3376⟩,⟨⟨(R u1 Z398 1),(R (R Z4789 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1497 u85 85) u94 94) u125 125),Z5462,(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R (R Z1497 u85 85) u94 94) u125 125)⟩,⟨(R u121 Z2542 121),Z7189,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3656⟩,⟨⟨(R u108 Z587 108),(R Z5037 u14 14),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1831,Z5719,Z1831,Z1831⟩,⟨Z2825,(R Z7522 u28 28),Z2825,Z2825⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4288 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z868,(R Z5300 u22 22),Z868,Z868⟩,⟨(R u121 Z2128 121),(R Z6754 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 (R u108 Z3103 108) 128),(R Z7800 u98 98),(R u128 (R u108 Z3103 108) 128),(R u128 (R u108 Z3103 108) 128)⟩⟩,⟨⟨Z290,Z4595,Z290,Z290⟩,⟨Z1224,(R (R Z5387 u26 26) u90 90),Z1224,Z1224⟩,⟨Z2405,(R Z6876 u52 52),Z2405,Z2405⟩,Z3427⟩,⟨⟨Z467,Z4856,Z467,Z467⟩,⟨(R Z1602 u96 96),(R (R Z5531 u29 29) u100 100),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),Z7275,(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩,Z3708⟩,⟨⟨Z644,(R (R (R Z5084 u26 26) u84 84) u90 90),Z644,Z644⟩,⟨(R Z1921 u103 103),Z5751,(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨Z2866,(R Z7596 u28 28),Z2866,Z2866⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4334,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z954,(R (R Z5325 u26 26) u90 90),Z954,Z954⟩,⟨(R u108 Z2216 108),Z6788,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u128 Z3247 128),Z7847,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u71 Z320 71),Z4654,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1358,(R (R Z5404 u26 26) u90 90),Z1358,Z1358⟩,⟨Z2440,(R Z7009 u98 98),Z2440,Z2440⟩,Z3491⟩,⟨⟨Z500,(R (R (R (R Z4921 u14 14) u22 22) u26 26) u90 90),Z500,Z500⟩,⟨(R u65 Z1701 65),(R Z5586 u29 29),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2652,(R (R Z7375 u52 52) u98 98),Z2652,Z2652⟩,Z3759⟩,⟨⟨(R u7 Z713 7),(R Z5172 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5794,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u128 Z2912 128),(R (R Z7671 u52 52) u85 85),(R u128 Z2912 128),(R u128 Z2912 128)⟩,Z4006⟩⟩,⟨⟨⟨Z141,(R Z4471 u100 100),Z141,Z141⟩,⟨(R Z1049 u29 29),(R (R (R Z5354 u26 26) u90 90) u100 100),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u108 Z2275 108),(R Z6824 u85 85),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3327⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4735 u14 14) u26 26) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1388,(R Z5423 u29 29),Z1388,Z1388⟩,⟨Z2489,(R (R Z7129 u28 28) u98 98),Z2489,Z2489⟩,Z3608⟩,⟨⟨Z545,(R (R (R Z4950 u14 14) u26 26) u90 90),Z545,Z545⟩,⟨Z1738,(R Z5698 u100 100),Z1738,Z1738⟩,⟨(R Z2714 u84 84),(R Z7447 u28 28),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3805⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5202 u22 22) u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z2041,Z5838,Z2041,Z2041⟩,⟨(R u121 Z2956 121),(R Z7725 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4086 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4255 u26 26) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),(R (R Z5257 u22 22) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u57 Z2091 57),Z6731,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3055 121),(R Z7756 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4551,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5375 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2334,(R Z6858 u98 98),Z2334,Z2334⟩,Z3384⟩,⟨⟨(R u65 Z418 65),(R (R Z4793 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1558 32),Z5480,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u121 Z2550 121),(R Z7217 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3665⟩,⟨⟨(R u108 Z592 108),(R (R (R (R Z5057 u22 22) u26 26) u84 84) u90 90),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5729,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2830,(R (R Z7529 u28 28) u52 52),Z2830,Z2830⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4299 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z909,(R Z5311 u22 22),Z909,Z909⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6761,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u128 Z3115 128),(R (R Z7810 u52 52) u98 98),(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨Z294,Z4614,Z294,Z294⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R Z5391 u26 26) u90 90),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2411,Z6894,Z2411,Z2411⟩,Z3437⟩,⟨⟨Z479,Z4886,Z479,Z479⟩,⟨(R u32 (R u30 Z1609 30) 32),(R Z5550 u29 29),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2633,(R Z7320 u85 85),Z2633,Z2633⟩,Z3716⟩,⟨⟨Z679,(R (R Z5088 u29 29) u84 84),Z679,Z679⟩,⟨Z1925,Z5757,Z1925,Z1925⟩,⟨(R Z2876 u103 103),(R (R Z7610 u52 52) u98 98),(R Z2876 u103 103),(R Z2876 u103 103)⟩,Z3915⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4350,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5330 u26 26) u29 29) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 Z2221 108),(R Z6808 u28 28),(R u108 Z2221 108),(R u108 Z2221 108)⟩,(R u128 (R u126 Z3291 126) 128)⟩,⟨⟨(R u71 Z327 71),Z4666,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1364 u28 28),(R (R Z5408 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2452 u103 103),(R Z7043 u28 28),(R Z2452 u103 103),(R Z2452 u103 103)⟩,Z3505⟩,⟨⟨Z518,(R (R (R Z4937 u14 14) u26 26) u90 90),Z518,Z518⟩,⟨Z1714,(R Z5661 u100 100),Z1714,Z1714⟩,⟨Z2659,(R Z7415 u98 98),Z2659,Z2659⟩,Z3763⟩,⟨⟨(R u7 Z720 7),(R Z5184 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1984 7),Z5803,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u128 Z2922 128),(R Z7688 u28 28),(R u128 Z2922 128),(R u128 Z2922 128)⟩,Z4022⟩⟩,⟨⟨⟨Z162,(R Z4478 u100 100),Z162,Z162⟩,⟨(R (R (R Z1126 u85 85) u94 94) u118 118),(R (R (R Z5358 u26 26) u90 90) u100 100),(R (R (R Z1126 u85 85) u94 94) u118 118),(R (R (R Z1126 u85 85) u94 94) u118 118)⟩,⟨(R u108 Z2284 108),Z6833,(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3337⟩,⟨⟨(R u71 Z362 71),(R (R Z4751 u22 22) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1392,(R Z5427 u29 29),Z1392,Z1392⟩,⟨(R u128 (R u108 Z2499 108) 128),(R Z7145 u98 98),(R u128 (R u108 Z2499 108) 128),(R u128 (R u108 Z2499 108) 128)⟩,Z3620⟩,⟨⟨Z551,(R (R Z4973 u14 14) u29 29),Z551,Z551⟩,⟨Z1773,(R Z5703 u100 100),Z1773,Z1773⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z7452 u28 28),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,Z3823⟩,⟨⟨(R u32 Z775 32),(R (R (R Z5206 u22 22) u26 26) u90 90),(R u32 Z775 32),(R u32 Z775 32)⟩,⟨Z2048,Z5848,Z2048,Z2048⟩,⟨(R u121 Z2963 121),(R Z7736 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R (R Z4127 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4269 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z827 1),(R Z5277 u22 22),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u121 Z2112 121),(R Z6738 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3059 121),(R Z7762 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z270 u22 22),Z4570,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1177 u85 85),(R (R Z5379 u26 26) u90 90),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6863,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3390⟩,⟨⟨(R u65 Z427 65),(R (R Z4797 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1590,Z5492,Z1590,Z1590⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7252 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3675⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R (R (R (R Z5074 u26 26) u29 29) u84 84) u90 90),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨Z1894,Z5736,Z1894,Z1894⟩,⟨Z2850,(R Z7578 u28 28),Z2850,Z2850⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4307 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z915 u90 90),(R (R Z5317 u26 26) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),(R Z6771 u98 98),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨Z3231,Z7824,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z305 7),Z4623,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1274 121),(R (R Z5395 u26 26) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2423,(R (R Z6972 u28 28) u85 85),Z2423,Z2423⟩,Z3446⟩,⟨⟨Z488,Z4899,Z488,Z488⟩,⟨Z1659,(R Z5567 u29 29),Z1659,Z1659⟩,⟨Z2640,(R Z7338 u85 85),Z2640,Z2640⟩,Z3735⟩,⟨⟨(R Z699 u94 94),(R (R Z5134 u84 84) u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5773,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z7633 u28 28) u85 85),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z3963⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4374 u29 29) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z971,(R (R (R Z5334 u26 26) u29 29) u90 90),Z971,Z971⟩,⟨(R u108 Z2225 108),Z6813,(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u128 (R u126 Z3302 126) 128)⟩,⟨⟨Z334,Z4683,Z334,Z334⟩,⟨Z1372,(R (R Z5412 u26 26) u90 90),Z1372,Z1372⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7097 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3521⟩,⟨⟨Z525,(R (R (R Z4942 u14 14) u26 26) u90 90),Z525,Z525⟩,⟨Z1723,(R Z5678 u100 100),Z1723,Z1723⟩,⟨Z2663,(R Z7427 u85 85),Z2663,Z2663⟩,Z3780⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5193 u22 22) u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u7 Z1992 7),Z5816,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2939 57),(R Z7694 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4046⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4494 u100 100),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1132 7),(R (R (R Z5362 u26 26) u90 90) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 (R Z2292 u100 100) 108),(R (R Z6840 u28 28) u98 98),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,Z3352⟩,⟨⟨(R u71 Z366 71),(R Z4767 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5451 u100 100),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u57 Z2512 57),Z7153,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3641⟩,⟨⟨Z574,(R Z5005 u14 14),Z574,Z574⟩,⟨Z1805,(R Z5707 u100 100),Z1805,Z1805⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7465 u98 98),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3828⟩,⟨⟨(R Z780 u14 14),(R Z5218 u22 22),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z2055,Z5861,Z2055,Z2055⟩,⟨(R u57 Z3021 57),(R (R Z7741 u28 28) u98 98),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4162 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4189 u22 22) u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z799,(R (R Z5230 u22 22) u29 29),Z799,Z799⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z6721 u28 28),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u57 Z3032 57),(R (R Z7747 u28 28) u98 98),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z194,(R Z4511 u100 100),Z194,Z194⟩,⟨(R u7 Z1143 7),(R (R Z5367 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2310,(R (R Z6846 u28 28) u52 52),Z2310,Z2310⟩,Z3372⟩,⟨⟨Z387,(R (R (R Z4785 u26 26) u29 29) u90 90),Z387,Z387⟩,⟨Z1485,Z5457,Z1485,Z1485⟩,⟨(R u121 Z2535 121),Z7175,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3649⟩,⟨⟨Z583,(R Z5028 u14 14),Z583,Z583⟩,⟨Z1819,Z5715,Z1819,Z1819⟩,⟨(R (R (R Z2767 u85 85) u118 118) u125 125),(R Z7481 u52 52),(R (R (R Z2767 u85 85) u118 118) u125 125),(R (R (R Z2767 u85 85) u118 118) u125 125)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4283 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z853 65),(R Z5293 u22 22),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 Z2123 121),(R Z6746 u52 52),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7771 u98 98),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z287,Z4585,Z287,Z287⟩,⟨(R u32 Z1200 32),(R (R Z5384 u26 26) u90 90),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2402,Z6869,Z2402,Z2402⟩,Z3422⟩,⟨⟨Z440,(R Z4846 u100 100),Z440,Z440⟩,⟨Z1597,(R (R Z5521 u29 29) u100 100),Z1597,Z1597⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),(R Z7267 u98 98),(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩,Z3692⟩,⟨⟨Z632,(R (R (R Z5081 u26 26) u84 84) u90 90),Z632,Z632⟩,⟨Z1914,Z5748,Z1914,Z1914⟩,⟨Z2858,(R Z7592 u28 28),Z2858,Z2858⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4325,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z928,(R (R Z5322 u26 26) u90 90),Z928,Z928⟩,⟨(R Z2210 u44 44),(R Z6785 u98 98),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u128 Z3244 128),(R Z7835 u52 52),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u7 Z317 7),Z4647,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1282 u90 90),(R (R Z5400 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2431,(R Z6995 u28 28),Z2431,Z2431⟩,Z3472⟩,⟨⟨Z493,(R (R Z4914 u14 14) u84 84),Z493,Z493⟩,⟨(R u1 Z1675 1),(R Z5579 u29 29),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2646,(R Z7359 u28 28),Z2646,Z2646⟩,Z3756⟩,⟨⟨Z705,(R Z5159 u84 84),Z705,Z705⟩,⟨Z1954,Z5788,Z1954,Z1954⟩,⟨(R u128 Z2909 128),(R (R Z7651 u28 28) u85 85),(R u128 Z2909 128),(R u128 Z2909 128)⟩,Z3990⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4399 u29 29),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R (R Z5339 u26 26) u29 29) u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u108 Z2271 108),(R (R Z6821 u85 85) u98 98),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3321⟩,⟨⟨(R u7 Z339 7),Z4726,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1381,(R (R Z5417 u26 26) u90 90),Z1381,Z1381⟩,⟨(R u128 (R u108 Z2486 108) 128),(R Z7120 u98 98),(R u128 (R u108 Z2486 108) 128),(R u128 (R u108 Z2486 108) 128)⟩,Z3572⟩,⟨⟨Z541,(R (R (R Z4947 u14 14) u26 26) u90 90),Z541,Z541⟩,⟨Z1734,(R Z5691 u100 100),Z1734,Z1734⟩,⟨Z2697,(R Z7444 u28 28),Z2697,Z2697⟩,Z3789⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5199 u22 22) u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z2030,Z5831,Z2030,Z2030⟩,⟨(R u57 Z2947 57),(R (R Z7710 u52 52) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4060 u14 14) u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4206 u22 22) u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z808 u96 96),(R (R Z5234 u22 22) u29 29),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z2083,Z6728,Z2083,Z2083⟩,⟨(R u121 Z3046 121),(R (R Z7752 u28 28) u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4527,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5372 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6851,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3378⟩,⟨⟨(R u1 Z401 1),(R (R Z4790 u26 26) u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R Z1498 u85 85) u94 94) u125 125),Z5471,(R (R (R Z1498 u85 85) u94 94) u125 125),(R (R (R Z1498 u85 85) u94 94) u125 125)⟩,⟨(R u121 Z2544 121),(R Z7192 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3658⟩,⟨⟨(R u108 Z588 108),(R Z5039 u14 14),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5721,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2826,(R Z7524 u28 28),Z2826,Z2826⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4291 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z5302 u22 22),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2131,(R Z6756 u98 98),Z2131,Z2131⟩,⟨(R u108 Z3105 108),(R (R Z7801 u52 52) u98 98),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z291,Z4602,Z291,Z291⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5388 u26 26) u90 90),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2406,Z6877,Z2406,Z2406⟩,Z3428⟩,⟨⟨Z470,Z4857,Z470,Z470⟩,⟨(R Z1603 u96 96),(R Z5532 u29 29),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2613,(R Z7276 u52 52),Z2613,Z2613⟩,Z3710⟩,⟨⟨Z646,(R (R (R Z5085 u26 26) u84 84) u90 90),Z646,Z646⟩,⟨Z1922,Z5752,Z1922,Z1922⟩,⟨(R Z2872 u103 103),(R Z7605 u98 98),(R Z2872 u103 103),(R Z2872 u103 103)⟩,Z3895⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4342,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z958,(R (R Z5326 u26 26) u90 90),Z958,Z958⟩,⟨(R u108 Z2217 108),(R Z6791 u52 52),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3255,(R Z7848 u52 52),Z3255,Z3255⟩⟩,⟨⟨(R u71 Z321 71),Z4659,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1361,(R (R Z5405 u26 26) u90 90),Z1361,Z1361⟩,⟨(R Z2448 u103 103),Z7017,(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3498⟩,⟨⟨Z503,(R (R (R Z4923 u14 14) u22 22) u29 29),Z503,Z503⟩,⟨(R u65 Z1703 65),(R Z5655 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2655,(R Z7390 u52 52),Z2655,Z2655⟩,Z3760⟩,⟨⟨(R u7 Z714 7),(R Z5175 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),Z5796,(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨(R u128 Z2913 128),(R Z7672 u85 85),(R u128 Z2913 128),(R u128 Z2913 128)⟩,Z4010⟩⟩,⟨⟨⟨Z157,(R Z4472 u100 100),Z157,Z157⟩,⟨Z1114,(R (R (R Z5355 u26 26) u90 90) u100 100),Z1114,Z1114⟩,⟨(R u108 Z2278 108),(R Z6829 u28 28),(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3328⟩,⟨⟨(R u7 Z343 7),(R Z4741 u14 14),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1389,(R Z5424 u29 29),Z1389,Z1389⟩,⟨(R u128 Z2490 128),(R Z7130 u28 28),(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3610⟩,⟨⟨Z546,(R (R (R Z4951 u14 14) u26 26) u90 90),Z546,Z546⟩,⟨Z1765,(R Z5699 u100 100),Z1765,Z1765⟩,⟨(R (R Z2715 u84 84) u100 100),(R Z7448 u28 28),(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,Z3806⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5203 u22 22) u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z2042,Z5842,Z2042,Z2042⟩,⟨(R u121 Z2957 121),(R (R Z7733 u28 28) u98 98),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4094 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4259 u26 26) u29 29) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R Z5261 u22 22),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u57 Z2093 57),Z6733,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3056 121),(R (R Z7757 u28 28) u52 52),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z247,Z4555,Z247,Z247⟩,⟨(R u71 Z1172 71),(R (R Z5376 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2336,(R Z6860 u98 98),Z2336,Z2336⟩,Z3385⟩,⟨⟨(R u65 Z421 65),(R (R Z4794 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1560 32),Z5485,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u121 Z2551 121),(R Z7248 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3670⟩,⟨⟨Z593,(R (R Z5066 u22 22) u84 84),Z593,Z593⟩,⟨Z1871,Z5733,Z1871,Z1871⟩,⟨Z2832,(R Z7539 u98 98),Z2832,Z2832⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4302 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5313 u26 26) u29 29) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6762 u52 52),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u128 (R u108 Z3116 108) 128),(R (R Z7815 u52 52) u98 98),(R u128 (R u108 Z3116 108) 128),(R u128 (R u108 Z3116 108) 128)⟩⟩,⟨⟨Z295,Z4618,Z295,Z295⟩,⟨Z1235,(R (R Z5392 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2412,(R Z6920 u85 85),Z2412,Z2412⟩,Z3441⟩,⟨⟨Z481,Z4889,Z481,Z481⟩,⟨(R u32 Z1614 32),(R Z5551 u29 29),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2634 u52 52),(R Z7322 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3719⟩,⟨⟨Z680,(R Z5094 u84 84),Z680,Z680⟩,⟨Z1928,Z5759,Z1928,Z1928⟩,⟨(R Z2877 u103 103),Z7613,(R Z2877 u103 103),(R Z2877 u103 103)⟩,Z3939⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4355,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5331 u26 26) u29 29) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 Z2222 108),(R Z6810 u98 98),(R u108 Z2222 108),(R u108 Z2222 108)⟩,(R u128 (R u126 Z3292 126) 128)⟩,⟨⟨(R u71 Z328 71),Z4670,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1366 u28 28),(R (R Z5409 u26 26) u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2453 u103 103),Z7046,(R Z2453 u103 103),(R Z2453 u103 103)⟩,Z3509⟩,⟨⟨Z519,(R (R (R (R Z4938 u14 14) u26 26) u29 29) u90 90),Z519,Z519⟩,⟨Z1715,(R Z5662 u100 100),Z1715,Z1715⟩,⟨Z2660,Z7416,Z2660,Z2660⟩,Z3775⟩,⟨⟨(R u7 Z722 7),(R Z5187 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1986 7),Z5806,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2923,(R (R Z7689 u28 28) u98 98),Z2923,Z2923⟩,Z4030⟩⟩,⟨⟨⟨Z163,(R Z4482 u100 100),Z163,Z163⟩,⟨(R (R (R Z1127 u85 85) u94 94) u118 118),(R (R (R Z5359 u26 26) u90 90) u100 100),(R (R (R Z1127 u85 85) u94 94) u118 118),(R (R (R Z1127 u85 85) u94 94) u118 118)⟩,⟨(R u108 Z2287 108),Z6834,(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3339⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4752 u26 26) u84 84) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1393,(R Z5429 u29 29),Z1393,Z1393⟩,⟨(R u128 Z2500 128),(R Z7147 u98 98),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3632⟩,⟨⟨Z557,(R (R Z4977 u14 14) u29 29),Z557,Z557⟩,⟨Z1787,(R Z5704 u100 100),Z1787,Z1787⟩,⟨Z2719,(R Z7453 u98 98),Z2719,Z2719⟩,Z3824⟩,⟨⟨Z776,(R (R (R Z5207 u22 22) u26 26) u90 90),Z776,Z776⟩,⟨Z2052,Z5850,Z2052,Z2052⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7738 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R (R Z4142 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4271 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),(R Z5279 u22 22),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u121 Z2115 121),(R Z6740 u98 98),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3060 121),(R (R Z7766 u28 28) u52 52),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z4572,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1182,(R (R Z5380 u26 26) u90 90),Z1182,Z1182⟩,⟨(R (R Z2345 u110 110) u125 125),Z6864,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3412⟩,⟨⟨(R u65 Z428 65),(R (R Z4798 u26 26) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1591,Z5498,Z1591,Z1591⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7254 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3677⟩,⟨⟨(R Z625 u29 29),(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1897,Z5741,Z1897,Z1897⟩,⟨Z2852,(R Z7588 u28 28),Z2852,Z2852⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4308 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5318 u26 26) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2189,Z6772,Z2189,Z2189⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7825 u52 52),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z4627,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1276 121),(R (R Z5396 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2425,(R Z6976 u85 85),Z2425,Z2425⟩,Z3449⟩,⟨⟨(R Z489 u90 90),Z4902,(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R u1 Z1663 1),(R Z5568 u29 29),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2642,(R Z7340 u85 85),Z2642,Z2642⟩,Z3737⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5141 u84 84),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1947 u54 54),Z5775,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7637 u85 85),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z3973 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4379 u29 29),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z973,(R (R (R Z5335 u26 26) u29 29) u90 90),Z973,Z973⟩,⟨Z2230,Z6815,Z2230,Z2230⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨(R u7 Z335 7),Z4702,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1373,(R (R Z5413 u26 26) u90 90),Z1373,Z1373⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7099 u98 98),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3524⟩,⟨⟨Z529,(R (R (R Z4943 u14 14) u26 26) u90 90),Z529,Z529⟩,⟨Z1724,(R Z5679 u100 100),Z1724,Z1724⟩,⟨Z2664,(R Z7428 u85 85),Z2664,Z2664⟩,Z3782⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z5194 u22 22) u26 26) u29 29) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u7 Z1993 7),Z5817,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2940 57),(R (R Z7695 u28 28) u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4049 u14 14) u84 84)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4498 u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u7 Z1135 7),(R (R Z5363 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z6841 u28 28),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,Z3353⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4768 u22 22) u26 26) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5452 u100 100),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u57 Z2515 57),Z7155,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3642⟩,⟨⟨(R u108 Z576 108),(R Z5009 u14 14),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5711,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7466 u52 52) u98 98),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3829⟩,⟨⟨Z785,(R (R (R Z5223 u22 22) u29 29) u100 100),Z785,Z785⟩,⟨Z2070,Z5867,Z2070,Z2070⟩,⟨(R u57 Z3022 57),(R (R Z7742 u28 28) u98 98),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4166 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4190 u22 22) u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z805 u96 96),(R (R Z5231 u22 22) u29 29),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R (R Z2079 u100 100) u103 103),(R Z6723 u98 98),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u57 Z3033 57),(R Z7748 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4518,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5369 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6847 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3373⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4787 u26 26) u90 90) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1495 u85 85) u94 94) u125 125),Z5459,(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z1495 u85 85) u94 94) u125 125)⟩,⟨(R u121 Z2538 121),(R Z7176 u85 85),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3651⟩,⟨⟨Z584,(R Z5029 u14 14),Z584,Z584⟩,⟨Z1822,Z5716,Z1822,Z1822⟩,⟨(R (R (R Z2769 u85 85) u118 118) u125 125),(R Z7491 u28 28),(R (R (R Z2769 u85 85) u118 118) u125 125),(R (R (R Z2769 u85 85) u118 118) u125 125)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4284 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z859 u85 85),(R Z5295 u22 22),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R u121 Z2125 121),Z6747,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7777,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z288,Z4587,Z288,Z288⟩,⟨(R Z1205 u22 22),(R (R Z5385 u26 26) u90 90),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2403,(R Z6872 u52 52),Z2403,Z2403⟩,Z3424⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z4848 u100 100),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1598,(R (R Z5529 u29 29) u100 100),Z1598,Z1598⟩,⟨(R (R Z2608 u118 118) u122 122),(R (R Z7270 u52 52) u98 98),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3696⟩,⟨⟨Z635,(R (R (R Z5082 u26 26) u84 84) u90 90),Z635,Z635⟩,⟨(R Z1919 u103 103),Z5749,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2862,(R Z7594 u28 28),Z2862,Z2862⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4327,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z938,(R (R Z5323 u26 26) u90 90),Z938,Z938⟩,⟨(R Z2212 u44 44),Z6786,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u128 Z3245 128),(R Z7840 u52 52),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u71 Z318 71),Z4650,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1341,(R (R Z5401 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2434,(R Z6996 u28 28),Z2434,Z2434⟩,Z3475⟩,⟨⟨Z496,(R (R Z4919 u14 14) u84 84),Z496,Z496⟩,⟨(R u65 Z1698 65),(R Z5580 u29 29),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2647,(R (R Z7360 u28 28) u52 52),Z2647,Z2647⟩,Z3757⟩,⟨⟨(R u7 Z707 7),(R Z5161 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),Z5790,(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨Z2910,(R Z7654 u85 85),Z2910,Z2910⟩,(R Z4002 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4407 u29 29),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R Z5352 u26 26) u90 90) u100 100),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u108 Z2272 108),(R Z6822 u85 85),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3323⟩,⟨⟨(R u7 Z340 7),Z4727,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1384,(R Z5420 u29 29),Z1384,Z1384⟩,⟨(R u108 Z2487 108),Z7121,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3575⟩,⟨⟨Z543,(R (R (R Z4948 u14 14) u26 26) u90 90),Z543,Z543⟩,⟨Z1735,(R Z5695 u100 100),Z1735,Z1735⟩,⟨Z2703,(R (R Z7445 u28 28) u98 98),Z2703,Z2703⟩,Z3801⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5200 u22 22) u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z2035,Z5833,Z2035,Z2035⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7713,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4082 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4218 u22 22),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z809 u96 96),(R (R Z5250 u22 22) u100 100),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u57 Z2086 57),(R Z6729 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3047 121),(R Z7753 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4539,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5373 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2321 u61 61),(R Z6856 u98 98),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3380⟩,⟨⟨(R u1 Z402 1),(R (R Z4791 u26 26) u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1499 u85 85) u125 125),Z5472,(R (R Z1499 u85 85) u125 125),(R (R Z1499 u85 85) u125 125)⟩,⟨(R u121 Z2547 121),Z7195,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3661⟩,⟨⟨(R u108 Z590 108),(R Z5041 u14 14),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R (R Z1842 u44 44) u52 52),Z5722,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2827,(R Z7526 u28 28),Z2827,Z2827⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4294 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z887 u22 22),(R Z5305 u22 22),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2136,Z6757,Z2136,Z2136⟩,⟨(R u108 Z3107 108),(R (R Z7806 u52 52) u98 98),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z292,Z4607,Z292,Z292⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R Z5389 u26 26) u90 90),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2407,(R Z6881 u52 52),Z2407,Z2407⟩,Z3430⟩,⟨⟨Z473,Z4873,Z473,Z473⟩,⟨(R Z1604 u96 96),(R Z5539 u29 29),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2629,Z7294,Z2629,Z2629⟩,Z3712⟩,⟨⟨Z647,(R (R (R Z5086 u26 26) u84 84) u90 90),Z647,Z647⟩,⟨(R Z1923 u103 103),Z5753,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R Z2874 u103 103),(R Z7607 u98 98),(R Z2874 u103 103),(R Z2874 u103 103)⟩,(R Z3899 u14 14)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4343,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z961,(R (R (R (R Z5328 u26 26) u29 29) u90 90) u100 100),Z961,Z961⟩,⟨(R u108 Z2219 108),(R Z6796 u28 28),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3257,(R Z7852 u52 52),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z324 71),Z4662,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1362 u28 28),(R (R Z5406 u26 26) u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2449 u103 103),(R Z7020 u52 52),(R Z2449 u103 103),(R Z2449 u103 103)⟩,Z3500⟩,⟨⟨Z514,(R (R (R Z4925 u14 14) u22 22) u100 100),Z514,Z514⟩,⟨(R u65 Z1704 65),(R Z5656 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2657,(R Z7401 u28 28),Z2657,Z2657⟩,Z3761⟩,⟨⟨(R u7 Z716 7),(R Z5178 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),Z5797,(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨Z2914,(R Z7675 u85 85),Z2914,Z2914⟩,Z4014⟩⟩,⟨⟨⟨Z160,(R Z4474 u100 100),Z160,Z160⟩,⟨(R (R Z1123 u85 85) u94 94),(R (R (R Z5356 u26 26) u90 90) u100 100),(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨(R u108 Z2280 108),(R Z6831 u98 98),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3333⟩,⟨⟨(R u7 Z344 7),(R Z4746 u14 14),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1390,(R Z5425 u29 29),Z1390,Z1390⟩,⟨(R u128 (R u108 Z2497 108) 128),(R Z7132 u28 28),(R u128 (R u108 Z2497 108) 128),(R u128 (R u108 Z2497 108) 128)⟩,Z3613⟩,⟨⟨Z547,(R Z4959 u14 14),Z547,Z547⟩,⟨Z1770,(R Z5701 u100 100),Z1770,Z1770⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z7450 u28 28),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3808⟩,⟨⟨Z758,(R (R (R Z5204 u22 22) u26 26) u90 90),Z758,Z758⟩,⟨Z2044,Z5844,Z2044,Z2044⟩,⟨(R u121 Z2961 121),(R Z7734 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4107 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4266 u26 26) u90 90) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),(R Z5265 u22 22),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u57 Z2095 57),Z6735,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3057 121),(R Z7760 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4559,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u71 Z1174 71),(R (R Z5377 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2339,(R (R Z6861 u52 52) u98 98),Z2339,Z2339⟩,Z3386⟩,⟨⟨(R u65 Z422 65),(R (R Z4795 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1562 32),Z5486,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2556,(R (R Z7249 u28 28) u98 98),Z2556,Z2556⟩,Z3671⟩,⟨⟨Z599,(R (R Z5072 u22 22) u84 84),Z599,Z599⟩,⟨Z1879,Z5734,Z1879,Z1879⟩,⟨Z2836,Z7547,Z2836,Z2836⟩,Z3863⟩⟩,⟨⟨⟨Z35,(R (R Z4303 u26 26) u90 90),Z35,Z35⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5315 u26 26) u90 90) u100 100),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6767 u85 85),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u108 Z3117 108),(R (R Z7817 u52 52) u98 98),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z296,Z4619,Z296,Z296⟩,⟨(R u57 Z1250 57),(R (R Z5393 u26 26) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2413,(R Z6961 u28 28),Z2413,Z2413⟩,Z3443⟩,⟨⟨Z484,Z4891,Z484,Z484⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z5556 u29 29),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R Z2635 u52 52),(R Z7332 u85 85),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3722⟩,⟨⟨Z683,(R (R Z5114 u29 29) u84 84),Z683,Z683⟩,⟨Z1931,Z5761,Z1931,Z1931⟩,⟨Z2878,(R Z7616 u52 52),Z2878,Z2878⟩,Z3947⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4359,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R Z968 u84 84),(R (R (R Z5332 u26 26) u29 29) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u108 Z2223 108),Z6811,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u128 (R u126 Z3293 126) 128)⟩,⟨⟨(R u71 Z330 71),Z4671,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1368,(R (R Z5410 u26 26) u90 90),Z1368,Z1368⟩,⟨Z2454,(R Z7072 u28 28),Z2454,Z2454⟩,Z3512⟩,⟨⟨Z522,(R (R (R (R Z4940 u14 14) u26 26) u90 90) u100 100),Z522,Z522⟩,⟨Z1718,(R Z5667 u100 100),Z1718,Z1718⟩,⟨Z2661,Z7418,Z2661,Z2661⟩,Z3776⟩,⟨⟨(R u7 Z723 7),(R Z5189 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1987 7),Z5810,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u128 Z2924 128),(R Z7690 u28 28),(R u128 Z2924 128),(R u128 Z2924 128)⟩,Z4038⟩⟩,⟨⟨⟨Z164,(R Z4486 u100 100),Z164,Z164⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R (R Z5360 u26 26) u90 90) u100 100),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6837 u52 52),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3341⟩,⟨⟨(R u71 Z364 71),(R (R Z4756 u84 84) u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1430,(R Z5449 u100 100),Z1430,Z1430⟩,⟨Z2507,(R (R Z7150 u52 52) u98 98),Z2507,Z2507⟩,Z3633⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4995 u14 14) u100 100),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1788,(R Z5705 u100 100),Z1788,Z1788⟩,⟨Z2735,(R Z7461 u98 98),Z2735,Z2735⟩,Z3826⟩,⟨⟨(R u32 Z777 32),(R (R Z5208 u22 22) u29 29),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z2053,Z5852,Z2053,Z2053⟩,⟨(R u57 Z3019 57),(R (R Z7739 u28 28) u52 52),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4275 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R Z5286 u22 22),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u121 Z2117 121),Z6741,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3069,(R Z7767 u28 28),Z3069,Z3069⟩⟩,⟨⟨Z284,Z4576,Z284,Z284⟩,⟨(R u32 Z1187 32),(R (R Z5381 u26 26) u90 90),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6866,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3413⟩,⟨⟨(R u65 Z430 65),(R Z4824 u29 29),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1592,Z5502,Z1592,Z1592⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7255 u28 28) u52 52),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3689⟩,⟨⟨Z628,(R (R (R Z5077 u26 26) u84 84) u90 90),Z628,Z628⟩,⟨Z1902,Z5742,Z1902,Z1902⟩,⟨Z2853,(R (R Z7589 u28 28) u98 98),Z2853,Z2853⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4310 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,(R (R Z5319 u26 26) u90 90),Z917,Z917⟩,⟨Z2202,Z6774,Z2202,Z2202⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7830 u52 52),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z310 7),Z4635,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 Z1277 121),(R (R Z5397 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2426,(R Z6982 u28 28),Z2426,Z2426⟩,Z3469⟩,⟨⟨(R Z490 u90 90),(R (R (R Z4904 u14 14) u22 22) u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u1 Z1666 1),(R Z5570 u29 29),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2643,(R Z7353 u28 28),Z2643,Z2643⟩,Z3738⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5145 u84 84),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5777,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z7643 u28 28) u85 85),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R Z3974 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4380 u29 29),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z976,(R (R (R Z5336 u26 26) u29 29) u90 90),Z976,Z976⟩,⟨Z2232,(R Z6816 u52 52),Z2232,Z2232⟩,(R u128 (R Z3315 u96 96) 128)⟩,⟨⟨(R u7 Z336 7),Z4706,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1374,(R (R Z5414 u26 26) u90 90),Z1374,Z1374⟩,⟨(R (R Z2479 u44 44) u64 64),Z7100,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3545⟩,⟨⟨Z535,(R (R (R Z4944 u14 14) u26 26) u90 90),Z535,Z535⟩,⟨Z1726,(R Z5684 u100 100),Z1726,Z1726⟩,⟨Z2665,(R Z7434 u28 28),Z2665,Z2665⟩,Z3784⟩,⟨⟨(R u71 Z739 71),(R (R (R (R Z5196 u22 22) u26 26) u90 90) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u7 Z1995 7),Z5818,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2941 57),(R Z7705 u98 98),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4057 u14 14) u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4499 u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1137 7),(R (R Z5364 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R Z2294 u100 100) 108),(R Z6842 u28 28),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,Z3355⟩,⟨⟨(R u71 Z368 71),(R Z4778 u22 22),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5453 u100 100),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u57 Z2518 57),(R Z7156 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3644⟩,⟨⟨Z577,(R Z5011 u14 14),Z577,Z577⟩,⟨(R (R Z1814 u100 100) u103 103),Z5712,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7467 u98 98),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3830⟩,⟨⟨Z788,(R (R Z5226 u22 22) u29 29),Z788,Z788⟩,⟨Z2071,Z5871,Z2071,Z2071⟩,⟨(R u57 Z3029 57),(R (R Z7743 u28 28) u98 98),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4170 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32941 ok32941)
