import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s38296 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244315) (lf 882806691430170636) (lf 90117)) (node (lf 106113677893777) (lf 918844284206678088) (lf 106113677893777) (lf 106113677893777)) (node (lf 112713432342661) (lf 112163071557696) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457250336) (lf 9150566955237920948296) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 109960357789828) (lf 3211591) (lf 1071971067906097172) (lf 109960357789828)) (node (lf 8633913991695816810634) (lf 1026906483658555416) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 113813212455107) (lf 136355548954736) (lf 113813212455107) (lf 113813212455107)) (node (lf 6913040457) (lf 1080983764853276758) (lf 6913040457) (lf 6913040457))) (node (node (lf 5436219409) (lf 3375481) (lf 882806692369694746) (lf 5436219409)) (node (lf 1080969475564880044) (lf 1117024657037197336) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 62128917192783) (lf 8855337975369133785142) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192090855) (lf 6051162634893771505672) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 120407060603027) (lf 12886007872) (lf 891809487940730928) (lf 120407060603027)) (node (lf 102816283967642) (lf 9150503880653881835548) (lf 102816283967642) (lf 102816283967642)) (node (lf 16644833480) (lf 7822320312737077985344) (lf 16644833480) (lf 16644833480)) (node (lf 2039929) (lf 7453367386077380771848) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1204359) (lf 3162407) (lf 891795194289242132) (lf 1204359)) (node (lf 11208532131) (lf 981896878281670732) (lf 11208532131) (lf 11208532131)) (node (lf 56629748359235) (lf 126457259802696) (lf 56629748359235) (lf 56629748359235)) (node (lf 6913024067) (lf 954875276960628812) (lf 6913024067) (lf 6913024067))) (node (node (lf 81000833945388945089052676) (lf 3391829) (lf 8191075027137100775446) (lf 81000833945388945089052676)) (node (lf 90673421238059478307602444) (lf 16107044888) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535388872717) (lf 7822320301741961707564) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076604459) (lf 9150621008329054142554) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5570256915) (lf 3383707) (lf 8191102054232423186464) (lf 5570256915)) (node (lf 12282388627) (lf 7084324429206577840156) (lf 12282388627) (lf 12282388627)) (node (lf 114912724066449) (lf 8634058111277509328950) (lf 114912724066449) (lf 114912724066449)) (node (lf 7584211025) (lf 936823494652624904) (lf 7584211025) (lf 7584211025))) (node (node (lf 18143888187405) (lf 15301959780) (lf 1071967769371164734) (lf 18143888187405)) (node (lf 11732412989545260630046) (lf 8634085118581622439964) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 120410684874907) (lf 8412670166292385923136) (lf 120410684874907) (lf 120410684874907)) (node (lf 16510730462) (lf 765688905285664780) (lf 16510730462) (lf 16510730462)))) (node (node (node (lf 2483134469) (lf 3211569) (lf 765699900402040852) (lf 2483134469)) (node (lf 11611185285) (lf 1053958870366240852) (lf 11611185285) (lf 11611185285)) (node (lf 8486430125394151096454) (lf 125358553464916) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678076771388835266596) (lf 8412724216084984234060) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 253969) (lf 3318163) (lf 936849887629803542) (lf 253969)) (node (lf 1433647) (lf 1053944574500093976) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 8412670155297269645356) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1071985919098699946) (lf 675614718748180488) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1237015) (lf 119856096296984) (lf 7453376406470775062560) (lf 1237015)) (node (lf 11437512784544503480342) (lf 7822257242551085383708) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6107603027) (lf 7527172404258653405242) (lf 6107603027) (lf 6107603027)) (node (lf 974947) (lf 6272613635771236352008) (lf 974947) (lf 974947))) (node (node (lf 4228128799) (lf 981879286095626284) (lf 4228128799) (lf 4228128799)) (node (lf 4765294659) (lf 123156845821996) (lf 4765294659) (lf 4765294659)) (node (lf 6241755165) (lf 8855464081656258527296) (lf 6241755165) (lf 6241755165)) (node (lf 3383707) (lf 7305586270103599759372) (lf 3383707) (lf 3383707)))) (node (node (node (lf 581639) (lf 3162431) (lf 882802288551657492) (lf 581639)) (node (lf 1035927981531652230) (lf 1035951068658057312) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13490512069) (lf 131956025983066) (lf 13490512069) (lf 13490512069)) (node (lf 61029808136231) (lf 8412697198885266473044) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433735) (lf 3441003) (lf 7305631313796454940698) (lf 1433735)) (node (lf 16040452263) (lf 1026932871938015256) (lf 16040452263) (lf 16040452263)) (node (lf 14027448523) (lf 8855473077860397006892) (lf 14027448523) (lf 14027448523)) (node (lf 16175177957) (lf 792721503602212896) (lf 16175177957) (lf 16175177957))) (node (node (lf 18143619751945) (lf 918820095219302428) (lf 7305793449980110340134) (lf 18143619751945)) (node (lf 136902151184567) (lf 900805693153017884) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832804051) (lf 8634031091878768312378) (lf 14832804051) (lf 14832804051)) (node (lf 991349) (lf 7674593206973476683784) (lf 991349) (lf 991349))) (node (node (lf 35736342749213) (lf 1035927978913873974) (lf 35736342749213) (lf 35736342749213)) (node (lf 1613893) (lf 128655075131446) (lf 1613893) (lf 1613893)) (node (lf 53332690001951) (lf 8265096218100487585864) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260687) (lf 6493974566855176880140) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 155659) (lf 3391773) (lf 936825693676224524) (lf 155659)) (node (lf 864779649745649808) (lf 981894679258415176) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125908377247941) (lf 123158187999296) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101321425) (lf 8855446071655795523656) (lf 15101321425) (lf 15101321425))) (node (node (lf 221195) (lf 3342663) (lf 693636810148102166) (lf 221195)) (node (lf 26941055131685) (lf 12214255640) (lf 26941055131685) (lf 26941055131685)) (node (lf 129206509461699) (lf 8633895976193365557292) (lf 129206509461699) (lf 129206509461699)) (node (lf 8121098341) (lf 1080989262411497558) (lf 8121098341) (lf 8121098341))) (node (node (lf 14026940557) (lf 3473785) (lf 7453367395972985421850) (lf 14026940557)) (node (lf 1080969475564863632) (lf 105563585773596) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 62128917192777) (lf 8412634131997808754742) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194343) (lf 7231754255613330292744) (lf 16175194343) (lf 16175194343))) (node (node (lf 120409073868947) (lf 13691314252) (lf 111063023042622) (lf 120409073868947)) (node (lf 4362575917) (lf 8486457122796149047324) (lf 4362575917) (lf 4362575917)) (node (lf 52232909840411) (lf 8486403099391829803072) (lf 52232909840411) (lf 52232909840411)) (node (lf 1007723) (lf 7674737322161552801800) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1335435) (lf 3309863) (lf 720660604922314772) (lf 1335435)) (node (lf 11476983971) (lf 1035940073541779532) (lf 11476983971) (lf 11476983971)) (node (lf 47834057990211) (lf 116561923440716) (lf 47834057990211) (lf 47834057990211)) (node (lf 15369789635) (lf 8486457149184428113996) (lf 15369789635) (lf 15369789635))) (node (node (lf 95118293082253) (lf 3539285) (lf 7305658333195195957270) (lf 95118293082253)) (node (lf 95119232770189) (lf 954857684640038936) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082885) (lf 8412616112101741101100) (lf 114912724082885) (lf 114912724082885)) (node (lf 109412288167125515646877738) (lf 9150612004428334268512) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 12013756563) (lf 85771235328024) (lf 7231916398394055458848) (lf 12013756563)) (node (lf 12349489316) (lf 8412490002516081475612) (lf 12349489316) (lf 12349489316)) (node (lf 132506252353737) (lf 9150611981338590085174) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584194609) (lf 6493929528659879837704) (lf 7584194609) (lf 7584194609))) (node (node (lf 85837127663780156267462668) (lf 15704612970) (lf 8781560015069509140550) (lf 85837127663780156267462668)) (node (lf 35738221944865) (lf 9150611967044938924060) (lf 35738221944865) (lf 35738221944865)) (node (lf 990912328639266970) (lf 981890277923536960) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 16510730462) (lf 882782497342128140) (lf 16510730462) (lf 16510730462)))) (node (node (node (lf 4630814725) (lf 3326257) (lf 882793492458504212) (lf 4630814725)) (node (lf 1026915284114751620) (lf 126452897726550) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 136353669906516) (lf 1646665) (lf 1646665)) (node (lf 129757741859012) (lf 8486529206778466173004) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 647199) (lf 3490145) (lf 7674728322658879438870) (lf 647199)) (node (lf 7449485359) (lf 1026926274868150296) (lf 7449485359) (lf 7449485359)) (node (lf 8707854109071898083468) (lf 1026915279752052780) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315742797) (lf 909801899371872264) (lf 7315742797) (lf 7315742797))) (node (node (lf 84022336846697872777953286) (lf 126452897726488) (lf 8781559994178788212768) (lf 84022336846697872777953286)) (node (lf 135802102669479) (lf 8855274910680699322396) (lf 135802102669479) (lf 135802102669479)) (node (lf 14698586323) (lf 8265042167208377647162) (lf 14698586323) (lf 14698586323)) (node (lf 1007699) (lf 7231844327605877866504) (lf 1007699) (lf 1007699))) (node (node (lf 6375596059) (lf 1053936880133685292) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 131952938975276) (lf 5033746499) (lf 5033746499)) (node (lf 14832853149) (lf 9150639008433912496192) (lf 14832853149) (lf 14832853149)) (node (lf 3260681) (lf 6051225687487578062860) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1630343) (lf 3309887) (lf 107756703432724) (lf 1630343)) (node (lf 58827831877675) (lf 1035953267949748324) (lf 58827831877675) (lf 58827831877675)) (node (lf 13490512009) (lf 128657893703776) (lf 13490512009) (lf 13490512009)) (node (lf 135805726941383) (lf 8486511196778003169364) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695919) (lf 3260783) (lf 6493992588950267789338) (lf 1695919)) (node (lf 11215908654132681342992) (lf 1053958868151468056) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 13893198023) (lf 9150666019036560490540) (lf 13893198023) (lf 13893198023)) (node (lf 15906676909) (lf 891800695404544032) (lf 15906676909) (lf 15906676909))) (node (node (lf 1269787) (lf 1008892087498440732) (lf 7674755353052736733222) (lf 1269787)) (node (lf 33539064422427) (lf 8486403079600620503068) (lf 33539064422427) (lf 33539064422427)) (node (lf 52232641372183) (lf 8634058113476532584506) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147495) (lf 7305676339897124077576) (lf 8121147495) (lf 8121147495))) (node (node (lf 53328528777241) (lf 864793392365174842) (lf 53328528777241) (lf 53328528777241)) (node (lf 55530505183301) (lf 109963645616186) (lf 55530505183301) (lf 55530505183301)) (node (lf 12913153249393488019486) (lf 8855392028460266979400) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3195157) (lf 7305631306099873546252) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 548883) (lf 3178785) (lf 7674737324360576057356) (lf 548883)) (node (lf 1008911880453079184) (lf 1026930672914726923) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412670172896167502018) (lf 131954281152576) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101304993) (lf 8855464086054305038408) (lf 15101304993) (lf 15101304993))) (node (node (lf 1269899) (lf 3457357) (lf 6272613643467817746454) (lf 1269899)) (node (lf 33538124898317) (lf 13690830872) (lf 33538124898317) (lf 33538124898317)) (node (lf 8634058123378647646346) (lf 8412553061706957799468) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13282196226605658701896) (lf 1080992560946430038) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 11879587985) (lf 3219847) (lf 8191264180520473935898) (lf 11879587985)) (node (lf 3959840787) (lf 119857237147676) (lf 3959840787) (lf 3959840787)) (node (lf 101553901350691461298454544) (lf 8412670160794827784246) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16040943847) (lf 675614712372822024) (lf 16040943847) (lf 16040943847))) (node (node (lf 8043618171440365453450) (lf 1106006) (lf 936857586492899398) (lf 8043618171440365453450)) (node (lf 35738356244511) (lf 1026906483659030556) (lf 35738356244511) (lf 35738356244511)) (node (lf 104576584825608357357895706) (lf 7822338327135587500096) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007709) (lf 8191264170624869285896) (lf 1007709) (lf 1007709)))) (node (node (node (lf 1597603) (lf 3244331) (lf 101165404733460) (lf 1597603)) (node (lf 15235113123) (lf 116557292945492) (lf 15235113123) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 125358016593996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007331) (lf 981896874993303628) (lf 15504007331) (lf 15504007331))) (node (node (lf 112710479093893) (lf 3490135) (lf 7453250300183650320406) (lf 112710479093893)) (node (lf 130304007577765) (lf 1080958476085461016) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510062301381) (lf 9150485875051465343020) (lf 121510062301381) (lf 121510062301381)) (node (lf 131407411962059) (lf 9150621013826612281444) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 46731190509587) (lf 100064886702104) (lf 909828290536620064) (lf 46731190509587)) (node (lf 1499191) (lf 7822239228152575868956) (lf 1499191) (lf 1499191)) (node (lf 8855446076609906966728) (lf 9150666024534118629430) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507191877809) (lf 7305586267904576503816) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 87971467575436) (lf 16107266160) (lf 87971467575436) (lf 87971467575436)) (node (lf 1441187619047604256) (lf 100067101294636) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6241869909) (lf 8412697187890150195264) (lf 6241869909) (lf 6241869909)) (node (lf 3227907) (lf 999876089398591500) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074117765) (lf 3424567) (lf 999887084514967572) (lf 11074117765)) (node (lf 10847144912192639614982) (lf 136348502523990) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5436416071) (lf 15435874390) (lf 5436416071) (lf 5436416071)) (node (lf 129757741613220) (lf 8634112166567665778764) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 1187975) (lf 3457381) (lf 7674755344256643710998) (lf 1187975)) (node (lf 4228243495) (lf 918844280247222296) (lf 4228243495) (lf 4228243495)) (node (lf 6376005711) (lf 8412697176895033917484) (lf 6376005711) (lf 6376005711)) (node (lf 7584194605) (lf 76974068498444) (lf 7584194605) (lf 7584194605))) (node (node (lf 819742003734659206) (lf 136348502523928) (lf 909817289648881700) (lf 819742003734659206)) (node (lf 828762948696850582) (lf 7822284264148849655836) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14698569875) (lf 8855337977568157040698) (lf 14698569875) (lf 14698569875)) (node (lf 111830139851395718072385586) (lf 8191075019440519381000) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805829787) (lf 900819990092513334) (lf 10805829787) (lf 10805829787)) (node (lf 14161584323) (lf 109963377180726) (lf 14161584323) (lf 14161584323)) (node (lf 14832804045) (lf 8043699260418551283784) (lf 14832804045) (lf 14832804045)) (node (lf 3195149) (lf 828747003226963980) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9739988966106397196292) (lf 3440961) (lf 909834881834975252) (lf 9739988966106397196292)) (node (lf 90068884532267569981440010) (lf 1080992562758418538) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027399305) (lf 128658162139236) (lf 14027399305) (lf 14027399305)) (node (lf 1108016365720846534) (lf 8634103163766457532500) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 2214731789) (lf 3482023) (lf 828753601236353050) (lf 2214731789)) (node (lf 106114751783085) (lf 1117012562409111576) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040714439) (lf 8412580088802280210486) (lf 16040714439) (lf 16040714439)) (node (lf 62129856929895) (lf 909820591069544490) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 85231410240267290920763402) (lf 1053928084040663068) (lf 909828291207708714) (lf 85231410240267290920763402)) (node (lf 94905178124558541550665770) (lf 7822338307344378200092) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101239497) (lf 8634103149472806371386) (lf 15101239497) (lf 15101239497)) (node (lf 7986798647) (lf 882806691161735176) (lf 7986798647) (lf 7986798647))) (node (node (lf 53330676293657) (lf 1008908580441292858) (lf 53330676293657) (lf 53330676293657)) (node (lf 112713432342723) (lf 119859250413626) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101321375) (lf 1026930672914841672) (lf 15101321375) (lf 15101321375)) (node (lf 3227927) (lf 7305658327697637818380) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1138821) (lf 3178789) (lf 720658405899026452) (lf 1138821)) (node (lf 2885984291) (lf 1080973871060746312) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172895966150788) (lf 13422477384) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1859683) (lf 9150620998433449492552) (lf 1859683) (lf 1859683))) (node (node (lf 24740957921293) (lf 3244369) (lf 7231844335302459260950) (lf 24740957921293)) (node (lf 59926672416781) (lf 15033171992) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388921869) (lf 8412580083304722071596) (lf 44535388921869) (lf 44535388921869)) (node (lf 1925227) (lf 8634103167064992415834) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 3441021) (lf 6272640670563140157472) (lf 1204243)) (node (lf 1466531) (lf 128653330300956) (lf 1466531) (lf 1466531)) (node (lf 123709085573321) (lf 9150539923744552026166) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040911055) (lf 101164196724744) (lf 16040911055) (lf 16040911055))) (node (node (lf 18143888236557) (lf 15033491552) (lf 909835981346619454) (lf 18143888236557)) (node (lf 34638576148511) (lf 8855419025868775440412) (lf 34638576148511) (lf 34638576148511)) (node (lf 121510733373595) (lf 8855355995265201438784) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020074998952721350716) (lf 693631310173995020) (lf 14020074998952721350716) (lf 14020074998952721350716)))) (node (node (node (lf 1409359877) (lf 3375405) (lf 909811792090447892) (lf 1409359877)) (node (lf 1315106069256880132) (lf 1008922873824018516) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 127007083520195) (lf 136353133035596) (lf 127007083520195) (lf 127007083520195)) (node (lf 1876069) (lf 8486484170782192386124) (lf 1876069) (lf 1876069))) (node (node (lf 7527046280383705464964) (lf 3473755) (lf 7674638250666331865110) (lf 7527046280383705464964)) (node (lf 1062946280693907620) (lf 1116992771199516696) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130306155323533) (lf 8633995055385167888428) (lf 130306155323533) (lf 130306155323533)) (node (lf 1071986469458690250) (lf 8855491124144743727206) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 46731190509573) (lf 112159514787864) (lf 936836688792502304) (lf 46731190509573)) (node (lf 11437260579116744491030) (lf 9150404801462079504412) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8855446076609906933904) (lf 8412580091001303466042) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1085498367919390896) (lf 5903651732698609958920) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 120957017759884) (lf 837764098019508268) (lf 120957017759884) (lf 120957017759884)) (node (lf 12953518240) (lf 112161729380396) (lf 12953518240) (lf 12953518240)) (node (lf 6510321741) (lf 8412724209487914467392) (lf 6510321741) (lf 6510321741)) (node (lf 3318163) (lf 6051207673089068548108) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 3440955) (lf 999890383049900052) (lf 1105927)) (node (lf 127005875364007) (lf 1053962168901124186) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120437257) (lf 123159932829786) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798631) (lf 9150666036628746534988) (lf 7986798631) (lf 7986798631))) (node (node (lf 1302667) (lf 3309929) (lf 6493974574551758274586) (lf 1302667)) (node (lf 11879702695) (lf 1026930672914726936) (lf 11879702695) (lf 11879702695)) (node (lf 7449731147) (lf 8634103141776224976940) (lf 7449731147) (lf 7449731147)) (node (lf 16175177963) (lf 765696606900404250) (lf 16175177963) (lf 16175177963))) (node (node (lf 819742003734659206) (lf 819740903416971292) (lf 7453250308979743342630) (lf 819742003734659206)) (node (lf 1107986675685179542) (lf 8855301932278463594524) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 12544308438262509879316) (lf 9150503897146556252218) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1859795) (lf 828753600028393480) (lf 1859795) (lf 1859795))) (node (node (lf 14966579355) (lf 981884783653765174) (lf 14966579355) (lf 14966579355)) (node (lf 15235342531) (lf 119858981978166) (lf 15235342531) (lf 15235342531)) (node (lf 1826911) (lf 8855355999663247949896) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 7453178237092054122508) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9740205143287027277830) (lf 3457347) (lf 999907975236206612) (lf 9740205143287027277830)) (node (lf 129205167055019) (lf 864776894657298456) (lf 129205167055019) (lf 129205167055019)) (node (lf 58829979623499) (lf 131956831289446) (lf 58829979623499) (lf 58829979623499)) (node (lf 1108016365720617126) (lf 8855491114249139077204) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 3288473609) (lf 3473779) (lf 765696603209416730) (lf 3288473609)) (node (lf 132504104607917) (lf 1117018059967332376) (lf 132504104607917) (lf 132504104607917)) (node (lf 53331750412365) (lf 8265042165009354391606) (lf 53331750412365) (lf 53331750412365)) (node (lf 110620845065368920025317422) (lf 630578715964833800) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 87421711769747) (lf 12214919222) (lf 7674737340853250474026) (lf 87421711769747)) (node (lf 12550815914) (lf 8412634117704157593628) (lf 12550815914) (lf 12550815914)) (node (lf 136354475966664) (lf 8855491099955487916090) (lf 136354475966664) (lf 136354475966664)) (node (lf 16712130743) (lf 999900281473581064) (lf 16712130743) (lf 16712130743))) (node (node (lf 87046201075363972919787536) (lf 900825487650652224) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125907840311491) (lf 128655343566906) (lf 125907840311491) (lf 125907840311491)) (node (lf 1843297) (lf 8412697192288196706376) (lf 1843297) (lf 1843297)) (node (lf 3490073) (lf 792710504392294412) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 155653) (lf 3277083) (lf 909828289194442764) (lf 155653)) (node (lf 123705863938193) (lf 954873081225707592) (lf 123705863938193) (lf 123705863938193)) (node (lf 125908377215173) (lf 116561118134336) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585320401323032608) (lf 8412724213885960978504) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 109960827576454) (lf 3227975) (lf 5903651740395191353366) (lf 109960827576454)) (node (lf 8633913990596238000266) (lf 1053928081825431576) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 120410282221763) (lf 7379517379178834346028) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121098343) (lf 1117012562409111638) (lf 8121098343) (lf 8121098343))) (node (node (lf 9731940489) (lf 3408249) (lf 909828290133966874) (lf 9731940489)) (node (lf 1080961229026328720) (lf 94568469331996) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53331750395977) (lf 9150485880549023481910) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194347) (lf 6124949611188743929864) (lf 16175194347) (lf 16175194347))) (node (node (lf 120409073885339) (lf 12886040640) (lf 909823886718648368) (lf 120409073885339)) (node (lf 4362575931) (lf 8043735265026314502172) (lf 4362575931) (lf 4362575931)) (node (lf 136354475966664) (lf 8043681241621995257920) (lf 136354475966664) (lf 136354475966664)) (node (lf 206716307161204) (lf 7674728314962298044424) (lf 206716307161204) (lf 206716307161204)))) (node (node (node (lf 1335431) (lf 3211559) (lf 909809593067159572) (lf 1335431)) (node (lf 11476967587) (lf 1008918476045942860) (lf 11476967587) (lf 11476967587)) (node (lf 47834058006599) (lf 128656283091016) (lf 47834058006599) (lf 47834058006599)) (node (lf 6913024035) (lf 8043735291414593568844) (lf 6913024035) (lf 6913024035))) (node (node (lf 81000834017446539126980612) (lf 3424597) (lf 6272631657866327261206) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 16643981336) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551661581) (lf 900814489246040108) (lf 59928551661581) (lf 59928551661581)) (node (lf 109412288176133265261609034) (lf 8855491117547673960538) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 10403111059) (lf 1105931) (lf 7231889376796291186720) (lf 10403111059)) (node (lf 12550824099) (lf 7379472334386467536924) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353741) (lf 9150566945342316298294) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584210993) (lf 999873890375335944) (lf 7584210993) (lf 7584210993))) (node (node (lf 33537319477269) (lf 15436144742) (lf 7674737355146901635140) (lf 33537319477269)) (node (lf 1581121) (lf 8855446047466539712540) (lf 1581121) (lf 1581121)) (node (lf 999920078253867210) (lf 8486457142587358347328) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 2015470) (lf 792710503452540940) (lf 2015470) (lf 2015470)))) (node (node (node (lf 4630618117) (lf 3244337) (lf 792721498568917012) (lf 4630618117)) (node (lf 15369347237) (lf 119855827861590) (lf 15369347237) (lf 15369347237)) (node (lf 1035937878814244998) (lf 126458065109076) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 130307497681061) (lf 8486511192379956658252) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 385041) (lf 3375457) (lf 909809593067487254) (lf 385041)) (node (lf 3288719403) (lf 1116994970222805016) (lf 3288719403) (lf 3288719403)) (node (lf 8707800064226900869260) (lf 8486457131592242069548) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 675614719150833672) (lf 1941613) (lf 1941613))) (node (node (lf 47830433718291) (lf 123154362794008) (lf 7674737335355692335136) (lf 47830433718291)) (node (lf 101717107957927) (lf 8043618171436002656284) (lf 101717107957927) (lf 101717107957927)) (node (lf 5704933443) (lf 7822320309438543102010) (lf 5704933443) (lf 5704933443)) (node (lf 974931) (lf 6493974564656153624584) (lf 974931) (lf 974931))) (node (node (lf 6375612447) (lf 1008900883859898412) (lf 6375612447) (lf 6375612447)) (node (lf 5033730115) (lf 125355869110316) (lf 5033730115) (lf 5033730115)) (node (lf 15101305051) (lf 9150611986836148224064) (lf 15101305051) (lf 15101305051)) (node (lf 3178761) (lf 7453160222693544607756) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122439) (lf 3211583) (lf 909823886718533652) (lf 1122439)) (node (lf 8486322024707295297670) (lf 1035951068926492768) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 110514274869385) (lf 136354072559706) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407143526599) (lf 8634058127770183745620) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695879) (lf 3457387) (lf 7453205266386399789082) (lf 1695879)) (node (lf 1450033) (lf 1080976068271767576) (lf 1450033) (lf 1450033)) (node (lf 14027448519) (lf 9150620983040286703660) (lf 14027448519) (lf 14027448519)) (node (lf 16175177933) (lf 101165808132128) (lf 16175177933) (lf 16175177933))) (node (node (lf 1261025489527685140) (lf 954848892238331932) (lf 7453367402570055188518) (lf 1261025489527685140)) (node (lf 16711688377) (lf 8043681221830785957916) (lf 16711688377) (lf 16711688377)) (node (lf 14295916741) (lf 9150539925943575281722) (lf 14295916741) (lf 14295916741)) (node (lf 958565) (lf 8191102041038283653128) (lf 958565) (lf 958565))) (node (node (lf 53328528793625) (lf 1053942377691824182) (lf 53328528793625) (lf 53328528793625)) (node (lf 42336097181763) (lf 131953610063926) (lf 42336097181763) (lf 42336097181763)) (node (lf 52232909938767) (lf 8412670170690432434248) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293455) (lf 828750301761896460) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 286731) (lf 3440925) (lf 7305793435686459179020) (lf 286731)) (node (lf 1008894837821505680) (lf 1008916276754251848) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 117111747289221) (lf 125357211287616) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101321377) (lf 9150593976835685220424) (lf 15101321377) (lf 15101321377))) (node (node (lf 352267) (lf 3195211) (lf 7453178242589612261398) (lf 352267)) (node (lf 26941055131661) (lf 12482723864) (lf 26941055131661) (lf 26941055131661)) (node (lf 8043708269824413548682) (lf 9150404810258172526636) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584129097) (lf 1117018059967332438) (lf 7584129097) (lf 7584129097))) (node (node (lf 10805715081) (lf 3506553) (lf 7453376403172240179226) (lf 10805715081)) (node (lf 1466419) (lf 109961632350236) (lf 1466419) (lf 1466419)) (node (lf 101553310987325458780586000) (lf 8486421108292781178934) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507192058031) (lf 7305541231908302716936) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 6862900449933387776138) (lf 13691347020) (lf 891820490707484740) (lf 6862900449933387776138)) (node (lf 4362575901) (lf 8855392004271011168284) (lf 4362575901) (lf 4362575901)) (node (lf 50033349713947) (lf 8633977051981774651456) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007707) (lf 8191246156226359771144) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1597579) (lf 3326247) (lf 747682203089190932) (lf 1597579)) (node (lf 12013854883) (lf 1053954472319729740) (lf 12013854883) (lf 12013854883)) (node (lf 56630151012419) (lf 13690912844) (lf 56630151012419) (lf 56630151012419)) (node (lf 15369789603) (lf 8634031101774372962380) (lf 15369789603) (lf 15369789603))) (node (node (lf 112710479126669) (lf 3359063) (lf 7453232285785140805654) (lf 112710479126669)) (node (lf 130303739125925) (lf 94563771711512) (lf 130303739125925) (lf 130303739125925)) (node (lf 121510062301387) (lf 8486403088396713525292) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407546245323) (lf 9150639026026098540640) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 14161240211) (lf 1105944) (lf 7453277327278972731424) (lf 14161240211)) (node (lf 1507506) (lf 9150359765465805717532) (lf 1507506) (lf 1507506)) (node (lf 123709085524113) (lf 9150620988537844842550) (lf 123709085524113) (lf 123709085524113)) (node (lf 7583965233) (lf 828744803935240200) (lf 7583965233) (lf 7583965233))) (node (node (lf 85837127663781805736230924) (lf 16107044871) (lf 8191291228506517274698) (lf 85837127663781805736230924)) (node (lf 1441187619047702576) (lf 8855491083462813499420) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 999919527894007962) (lf 1026926274868330560) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162371) (lf 891789696731086860) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3195187) (lf 891800691847462932) (lf 9463472261)) (node (lf 1368103) (lf 128652189450326) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 14630469718) (lf 44535120453701) (lf 44535120453701)) (node (lf 129757741858980) (lf 8634103159368411021388) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 647215) (lf 3514795) (lf 7453376400973216923670) (lf 647215)) (node (lf 3154468903) (lf 1053947873035026456) (lf 3154468903) (lf 3154468903)) (node (lf 1695823) (lf 1053936877918928940) (lf 1695823) (lf 1695823)) (node (lf 7315742765) (lf 909801899774525448) (lf 7315742765) (lf 7315742765))) (node (node (lf 84023517438318590189256710) (lf 126453166161944) (lf 8781587015776552484896) (lf 84023517438318590189256710)) (node (lf 135802102669463) (lf 9150422815860589019164) (lf 135802102669463) (lf 135802102669463)) (node (lf 14295916739) (lf 8412616119798322495546) (lf 14295916739) (lf 14295916739)) (node (lf 1007667) (lf 7305631303900850290696) (lf 1007667) (lf 1007667))) (node (node (lf 4228112407) (lf 1080958477897957420) (lf 4228112407) (lf 4228112407)) (node (lf 97322144410151951708749891) (lf 136350985551916) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15101305045) (lf 9150666030031676768320) (lf 15101305045) (lf 15101305045)) (node (lf 3293449) (lf 6125012663782550487052) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3350935) (lf 111055640969236) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 1053967666459263076) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027399365) (lf 131956428636256) (lf 14027399365) (lf 14027399365)) (node (lf 135805726941351) (lf 8855446078252865290324) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7600842271574581133446) (lf 3285391) (lf 828752501724708890) (lf 7600842271574581133446)) (node (lf 11216124826914795126800) (lf 1117009263874179096) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14966972619) (lf 7379535399074901999670) (lf 14966972619) (lf 14966972619)) (node (lf 15906480301) (lf 909815093511405600) (lf 15906480301) (lf 15906480301))) (node (node (lf 32437673631771) (lf 1008892087766876188) (lf 8191264187117543702566) (lf 32437673631771)) (node (lf 34638576115755) (lf 8633977032190565351452) (lf 34638576115755) (lf 34638576115755)) (node (lf 12618104422856248672278) (lf 9150566947541339553850) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147479) (lf 7453250292487068925960) (lf 8121147479) (lf 8121147479))) (node (node (lf 53328528777233) (lf 900822189384204346) (lf 53328528777233) (lf 53328528777233)) (node (lf 55531042054213) (lf 112162668904506) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321435) (lf 9150539933640156676168) (lf 15101321435) (lf 15101321435)) (node (lf 3227925) (lf 7453205258689818394636) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 548899) (lf 3211553) (lf 7674755338759085572108) (lf 548899)) (node (lf 1008911880453062800) (lf 1026930675532202056) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 7822338331541218279556) (lf 136352327729216) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123709890896033) (lf 9150611991234194735176) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1400971) (lf 3490125) (lf 6493974572352735019030) (lf 1400971)) (node (lf 59926403964941) (lf 14227767320) (lf 59926403964941) (lf 59926403964941)) (node (lf 8634058124478159274122) (lf 8486340038001930223660) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1621357445350457416) (lf 1117024657037197398) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 14027071633) (lf 3375485) (lf 8781559990880253329434) (lf 14027071633)) (node (lf 11289668611578869858322) (lf 123155772080156) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 114912858317001) (lf 8486457137089800208438) (lf 114912858317001) (lf 114912858317001)) (node (lf 131407411994831) (lf 693629111150739464) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 8043618172539877081226) (lf 1138774) (lf 936859785516154954) (lf 8043618172539877081226)) (node (lf 35738356211759) (lf 1080949679992782876) (lf 35738356211759) (lf 35738356211759)) (node (lf 104576584816600607743361050) (lf 8043699256020504772672) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1007677) (lf 8781559980984648679432) (lf 1007677) (lf 1007677)))) (node (node (node (lf 7158066364012550996100) (lf 3260715) (lf 84666556301332) (lf 7158066364012550996100)) (node (lf 1351717) (lf 116557561380948) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 126457528238156) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15772442819) (lf 1080976068271849548) (lf 15772442819) (lf 15772442819))) (node (node (lf 112711552966797) (lf 3359067) (lf 7674611229068567592982) (lf 112711552966797)) (node (lf 130304007577741) (lf 1116987273641295896) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323589) (lf 7822338316140471222316) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407411962027) (lf 8855491123045232099428) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 15944596496389) (lf 102263909990424) (lf 882793492458749984) (lf 15944596496389)) (node (lf 34638307680295) (lf 8264961085922410414108) (lf 34638307680295) (lf 34638307680295)) (node (lf 8265082710607389065360) (lf 7379562422871689527354) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507057660081) (lf 7453160220494521352200) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 120957017759898) (lf 16644104312) (lf 120957017759898) (lf 120957017759898)) (node (lf 1441187618913386528) (lf 102266124582956) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6241869901) (lf 8634058116775067467840) (lf 6241869901) (lf 6241869901)) (node (lf 3252619) (lf 1071933684510261260) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221601413) (lf 3522871) (lf 909817289648668692) (lf 13221601413)) (node (lf 10847144912193109417990) (lf 1008926172627337306) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535120453641) (lf 15704342614) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892455) (lf 8855473095452583051340) (lf 1892455) (lf 1892455))) (node (node (lf 1302673) (lf 3506533) (lf 8191264178321450680342) (lf 1302673)) (node (lf 7449468967) (lf 109956934729752) (lf 7449468967) (lf 7449468967)) (node (lf 7449747535) (lf 9150566939844758159404) (lf 7449747535) (lf 7449747535)) (node (lf 7315693645) (lf 720658411603361814) (lf 7315693645) (lf 7315693645))) (node (node (lf 86871553228934) (lf 10470088732) (lf 7453367401470543560740) (lf 86871553228934)) (node (lf 1107986675685277862) (lf 8043645193033766928412) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 981901281160872082) (lf 9150485882748046737466) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2023651) (lf 6272631650169745866760) (lf 2023651) (lf 2023651))) (node (node (lf 10805829783) (lf 918834388870463542) (lf 10805829783) (lf 10805829783)) (node (lf 15235326147) (lf 112162400469046) (lf 15235326147) (lf 15235326147)) (node (lf 14832803997) (lf 8265060189303468556360) (lf 14832803997) (lf 14832803997)) (node (lf 3244301) (lf 693631312589963276) (lf 3244301) (lf 3244301)))) (node (node (node (lf 79791760533807327459983364) (lf 3506497) (lf 936856480001851412) (lf 79791760533807327459983364)) (node (lf 102816082665643) (lf 1117021359777448042) (lf 102816082665643) (lf 102816082665643)) (node (lf 936859236700815496) (lf 131956697071716) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1108016365720846502) (lf 9150611997831264501844) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 3288473613) (lf 3359091) (lf 7453232287984164061210) (lf 3288473613)) (node (lf 132503030849709) (lf 1026943867054456856) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040845519) (lf 9150449851752004452406) (lf 16040845519) (lf 16040845519)) (node (lf 62129856929871) (lf 909820591472197674) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 85232590831888008332066826) (lf 1080949681804935196) (lf 909820588183765034) (lf 85232590831888008332066826)) (node (lf 94905178124558541550665754) (lf 918820091662532636) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711950549) (lf 8855464078357723643962) (lf 16711950549) (lf 16711950549)) (node (lf 7986667575) (lf 891813890416492552) (lf 7986667575) (lf 7986667575))) (node (node (lf 53330676293649) (lf 1026922978950807610) (lf 53330676293649) (lf 53330676293649)) (node (lf 117111478853827) (lf 123157785346106) (lf 117111478853827) (lf 117111478853827)) (node (lf 14967070927) (lf 1053952271081717832) (lf 14967070927) (lf 14967070927)) (node (lf 3277079) (lf 7453232280287582666764) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 747680004065902612) (lf 1204357)) (node (lf 2886000675) (lf 954875280248963148) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172896167501956) (lf 119860189937736) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6913040483) (lf 8855491107652069310536) (lf 6913040483) (lf 6913040483))) (node (node (lf 24740957888517) (lf 3293521) (lf 7305631311597431685142) (lf 24740957888517)) (node (lf 90673421238059478307651620) (lf 15301640216) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928551710789) (lf 8486367059599694495788) (lf 59928551710789) (lf 59928551710789)) (node (lf 59930565173323) (lf 8855464095949909688410) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 1543675923) (lf 3473789) (lf 7305658338692754096160) (lf 1543675923)) (node (lf 1466515) (lf 131951865233436) (lf 1466515) (lf 1466515)) (node (lf 132505178595529) (lf 1035927976699150390) (lf 132505178595529) (lf 132505178595529)) (node (lf 16040911023) (lf 882780298318872584) (lf 16040911023) (lf 16040911023))) (node (node (lf 33537319477275) (lf 15033524320) (lf 936857579513495614) (lf 33537319477275)) (node (lf 96111964126363120197550110) (lf 9150566931048665137180) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610245066955) (lf 9150503900445091135552) (lf 122610245066955) (lf 122610245066955)) (node (lf 1941725) (lf 720652908340871180) (lf 1941725) (lf 1941725)))) (node (node (node (lf 2483101701) (lf 3457325) (lf 936833390257324052) (lf 2483101701)) (node (lf 11611185315) (lf 1008922874092453972) (lf 11611185315) (lf 11611185315)) (node (lf 127007486189767) (lf 14227783764) (lf 127007486189767) (lf 127007486189767)) (node (lf 6778806341) (lf 8634058123372137234508) (lf 6778806341) (lf 6778806341))) (node (node (lf 7527046286980976582794) (lf 3490139) (lf 882806692101259286) (lf 7527046286980976582794)) (node (lf 1062946280693907596) (lf 864793387331960856) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121509793800333) (lf 8855355984270085161004) (lf 121509793800333) (lf 121509793800333)) (node (lf 1071986469458690218) (lf 9150639029324633423974) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10182728842672787832836) (lf 116557292929048) (lf 7305793446681575456800) (lf 10182728842672787832836)) (node (lf 11437512784544503578662) (lf 7084387479601361141788) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8855446076609772716176) (lf 8486367067296275890234) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507124760752) (lf 7453178234893030866952) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1302559) (lf 918828891312324652) (lf 1302559) (lf 1302559)) (node (lf 12953452704) (lf 116559775957036) (lf 12953452704) (lf 12953452704)) (node (lf 6510321693) (lf 9150593972437638709312) (lf 6510321693) (lf 6510321693)) (node (lf 3350935) (lf 6272568601973985820684) (lf 3350935) (lf 3350935)))) (node (node (node (lf 73735) (lf 3473723) (lf 909820588183601172) (lf 73735)) (node (lf 819750800901554310) (lf 1080983766665396314) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4899512329) (lf 125358956118106) (lf 4899512329) (lf 4899512329)) (node (lf 6912794663) (lf 1053958868151484500) (lf 6912794663) (lf 6912794663))) (node (node (lf 1433739) (lf 3342697) (lf 828750302701420570) (lf 1433739)) (node (lf 16040468655) (lf 1053952271081603096) (lf 16040468655) (lf 16040468655)) (node (lf 6375989319) (lf 8855464070661142249516) (lf 6375989319) (lf 6375989319)) (node (lf 15906726117) (lf 909811794976522266) (lf 15906726117) (lf 15906726117))) (node (node (lf 18143619768341) (lf 837755301926486044) (lf 7453277330577507614758) (lf 18143619768341)) (node (lf 1107986125593821334) (lf 9150449837458353291292) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12544308434414017740820) (lf 8043735281518988918842) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1859763) (lf 7231871349203642138632) (lf 1859763) (lf 1859763))) (node (node (lf 14966579351) (lf 1008906381149601846) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 123157516910646) (lf 14161633475) (lf 14161633475)) (node (lf 53332690034775) (lf 9150503904843137646664) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162383) (lf 7674539165976971395084) (lf 3162383) (lf 3162383)))) (node (node (node (lf 79174032212100) (lf 3178821) (lf 936859778536783892) (lf 79174032212100)) (node (lf 129205167022243) (lf 900805692213133336) (lf 129205167022243) (lf 129205167022243)) (node (lf 58829979607107) (lf 136354877866086) (lf 58829979607107) (lf 58829979607107)) (node (lf 9076870067985174806694) (lf 9150639019429028773972) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5435957257) (lf 3506547) (lf 7453250302382673575962) (lf 5435957257)) (node (lf 132503030833297) (lf 1117019159478976536) (lf 132503030833297) (lf 132503030833297)) (node (lf 62127843434573) (lf 8412616117599299239990) (lf 62127843434573) (lf 62127843434573)) (node (lf 13503521126143666798638) (lf 5534653800828964536328) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 102815008792731) (lf 12214255627) (lf 7674755355251759988778) (lf 102815008792731)) (node (lf 12550815898) (lf 8486421093999130017820) (lf 12550815898) (lf 12550815898)) (node (lf 15034122440) (lf 9150639005135377612858) (lf 15034122440) (lf 15034122440)) (node (lf 2023655) (lf 891787497708175368) (lf 2023655) (lf 2023655))) (node (node (lf 106113677910173) (lf 954868683179196480) (lf 106113677910173) (lf 106113677910173)) (node (lf 125908377182403) (lf 131953878499386) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332689952801) (lf 8486484168583169130568) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522841) (lf 7231916387398939181068) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 286725) (lf 3293467) (lf 882782497342472204) (lf 286725)) (node (lf 123708011454621) (lf 109960223178824) (lf 123708011454621) (lf 123708011454621)) (node (lf 117111478853765) (lf 12885606464) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101321437) (lf 8486511190180933402696) (lf 15101321437) (lf 15101321437))) (node (node (lf 1138699) (lf 3260743) (lf 6272586621870053474326) (lf 1138699)) (node (lf 8633913991695749628042) (lf 1116978477548142616) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129206375243971) (lf 7822239236948668891180) (lf 129206375243971) (lf 129206375243971)) (node (lf 7584145481) (lf 1117015860944044118) (lf 7584145481) (lf 7584145481))) (node (node (lf 10805715085) (lf 3424633) (lf 936849887898239002) (lf 10805715085)) (node (lf 8855301943827497320592) (lf 100066027552796) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 62127843418185) (lf 7822338321638029361206) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192090831) (lf 6272523563778688778248) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 120407194820755) (lf 13422878792) (lf 7453376415266868084784) (lf 120407194820755)) (node (lf 4094124077) (lf 8265096193911231774748) (lf 4094124077) (lf 4094124077)) (node (lf 1794139) (lf 8265042170506912530496) (lf 1794139) (lf 1794139)) (node (lf 16712130745) (lf 8191237149027105013768) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1597575) (lf 3227943) (lf 936831191234035732) (lf 1597575)) (node (lf 12013838499) (lf 1026932874287022156) (lf 12013838499) (lf 12013838499)) (node (lf 56630151028807) (lf 131954818023496) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504023779) (lf 8265096220299510841420) (lf 15504023779) (lf 15504023779))) (node (node (lf 86321394720901) (lf 3473749) (lf 6493992586751244533782) (lf 86321394720901)) (node (lf 97318390292621) (lf 900814488306286616) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114947140) (lf 8043681230626878980140) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 109412288176133265261609002) (lf 9150639022727563657306) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 12013723795) (lf 100064886702087) (lf 7453250305681208459296) (lf 12013723795)) (node (lf 12550824083) (lf 7527046286976412385308) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556881) (lf 8855446061760190873654) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856716849) (lf 5903633718300100444168) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 85837127663781805736280084) (lf 15435874315) (lf 7674755370644922777670) (lf 85837127663781805736280084)) (node (lf 35738356260913) (lf 9150593952646429409308) (lf 35738356260913) (lf 35738356260913)) (node (lf 999920078253867162) (lf 8855392024062220468288) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 2015454) (lf 101164465160204) (lf 2015454) (lf 2015454)))) (node (node (node (lf 2483200005) (lf 3260721) (lf 101165807435796) (lf 2483200005)) (node (lf 125905692565637) (lf 119856096297046) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035941177416278150) (lf 128657088397396) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 125909316706469) (lf 8855446073854818779212) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 647185) (lf 3408225) (lf 7305793441184017317910) (lf 647185)) (node (lf 3288719399) (lf 900825483422728216) (lf 3288719399) (lf 3288719399)) (node (lf 8707854109071898132620) (lf 8634031084182186917932) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194667) (lf 720650715424620552) (lf 7584194667) (lf 7584194667))) (node (node (lf 47830836387863) (lf 125353386082328) (lf 7674755349754201849888) (lf 47830836387863)) (node (lf 101717107957911) (lf 8264979100320919928860) (lf 101717107957911) (lf 101717107957911)) (node (lf 6107619411) (lf 900822185827434554) (lf 6107619411) (lf 6107619411)) (node (lf 974899) (lf 828750301493461000) (lf 974899) (lf 974899))) (node (node (lf 2080595991) (lf 1026915282369413164) (lf 2080595991) (lf 2080595991)) (node (lf 5570601027) (lf 126455380754476) (lf 5570601027) (lf 5570601027)) (node (lf 14832853205) (lf 9150620994035402981440) (lf 14832853205) (lf 14832853205)) (node (lf 3211529) (lf 7674521151578461880332) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1237127) (lf 3244351) (lf 936845484885409812) (lf 1237127)) (node (lf 1400875) (lf 1053965467436007520) (lf 1400875) (lf 1400875)) (node (lf 14027399367) (lf 125359358771296) (lf 14027399367) (lf 14027399367)) (node (lf 131407143526567) (lf 9150566961834990714964) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1433759) (lf 3162479) (lf 7674566195271317061658) (lf 1433759)) (node (lf 62126769446957) (lf 1117004865827602456) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966989007) (lf 8855491092258906521644) (lf 14966989007) (lf 14966989007)) (node (lf 16175177901) (lf 101165808181280) (lf 16175177901) (lf 16175177901))) (node (node (lf 1261025489527685128) (lf 981870489734168604) (lf 7674737338654227218470) (lf 1261025489527685128)) (node (lf 136352328261814) (lf 8265042150715703230492) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832804037) (lf 1080966172667199546) (lf 14832804037) (lf 14832804037)) (node (lf 958549) (lf 8781397851398063046664) (lf 958549) (lf 958549))) (node (node (lf 53330676293663) (lf 1080963975456096310) (lf 53330676293663) (lf 53330676293663)) (node (lf 46734412128323) (lf 136351656640566) (lf 46734412128323) (lf 46734412128323)) (node (lf 105784551419033653416149022) (lf 8486457146985404858440) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326223) (lf 720652910354235404) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548875) (lf 3490077) (lf 7453367388276404027404) (lf 548875)) (node (lf 1008911880453079196) (lf 1026930672914726919) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 125907840311429) (lf 126456722931776) (lf 125907840311429) (lf 125907840311429)) (node (lf 123710025113761) (lf 8486529204579442917448) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 614411) (lf 3260747) (lf 6051252714582900473878) (lf 614411)) (node (lf 59926672416811) (lf 12885426200) (lf 59926672416811) (lf 59926672416811)) (node (lf 8634004080183119200394) (lf 7084387488397454164012) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8121000009) (lf 1080990361923141718) (lf 8121000009) (lf 8121000009))) (node (node (lf 11879456905) (lf 3539321) (lf 7674737332057157451802) (lf 11879456905)) (node (lf 3959873587) (lf 112160655638556) (lf 3959873587) (lf 3959873587)) (node (lf 101553901283135817486237712) (lf 9150503894947532996662) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175194319) (lf 7453115184498247565320) (lf 16175194319) (lf 16175194319))) (node (node (lf 8043492070650799079562) (lf 14228185172) (lf 936856486981271620) (lf 8043492070650799079562)) (node (lf 4094009373) (lf 9150539909450900865052) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608357357961290) (lf 8855337980866691924032) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007675) (lf 8781541966586139164680) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1335443) (lf 3162411) (lf 765696601867108372) (lf 1335443)) (node (lf 15235080355) (lf 1117004866834595916) (lf 15235080355) (lf 15235080355)) (node (lf 56630687883331) (lf 119860458373196) (lf 56630687883331) (lf 56630687883331)) (node (lf 15772475619) (lf 8855392030659290234956) (lf 15772475619) (lf 15772475619))) (node (node (lf 112711552868493) (lf 3408215) (lf 7674593214670058078230) (lf 112711552868493)) (node (lf 130303739125901) (lf 1026915279751708696) (lf 130303739125901) (lf 130303739125901)) (node (lf 121509793849541) (lf 8633977040986658373676) (lf 121509793849541) (lf 121509793849541)) (node (lf 131407546245291) (lf 8634112179761805312100) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 945853788618670227) (lf 1138712) (lf 7674638256163890004000) (lf 945853788618670227)) (node (lf 1458340) (lf 7379517370382741323804) (lf 1458340) (lf 1458340)) (node (lf 132505178546321) (lf 8855491097756464660534) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192107217) (lf 675614715057192968) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 88521223397517) (lf 16107233392) (lf 88521223397517) (lf 88521223397517)) (node (lf 1441187619047702560) (lf 9150638988642703196188) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1810525) (lf 1080969471202082880) (lf 1810525) (lf 1810525)) (node (lf 3187075) (lf 909804095509004300) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 3359031) (lf 909815090625380372) (lf 11074084997)) (node (lf 10846928735012479320070) (lf 131950455947350) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4899528773) (lf 15033172054) (lf 4899528773) (lf 4899528773)) (node (lf 125909249589412) (lf 8855464088253328293964) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 81605370723245044590002182) (lf 3539297) (lf 7674737329858134196246) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 1080969471201902616) (lf 4228243499) (lf 4228243499)) (node (lf 5436465227) (lf 1080958476085805100) (lf 5436465227) (lf 5436465227)) (node (lf 7584194661) (lf 999873892322099208) (lf 7584194661) (lf 7584194661))) (node (node (lf 84023517546408279848181766) (lf 128652189450264) (lf 7453232293481722200100) (lf 84023517546408279848181766)) (node (lf 100617327796375) (lf 7379562406379015110684) (lf 100617327796375) (lf 100617327796375)) (node (lf 14295916691) (lf 8486403096093294919738) (lf 14295916691) (lf 14295916691)) (node (lf 811091) (lf 7453205256490795139080) (lf 811091) (lf 811091))) (node (node (lf 6375596055) (lf 1116987274916986924) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 102266795671606) (lf 13356277955) (lf 13356277955)) (node (lf 15101305037) (lf 7822338331533634011208) (lf 15101305037) (lf 15101305037)) (node (lf 3326217) (lf 6272586616372495335436) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13745036271621) (lf 3375425) (lf 114354578505748) (lf 13745036271621)) (node (lf 90068884478223274941366282) (lf 1080989264223535204) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455598217) (lf 136354475212896) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407143297191) (lf 9150593983432754987092) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187857) (lf 3309935) (lf 7453223280784909303834) (lf 1187857)) (node (lf 11216124835161333678096) (lf 136347495612440) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16040714443) (lf 9150422830154240180278) (lf 16040714443) (lf 16040714443)) (node (lf 8855504637150434525356) (lf 936836691678330912) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 50031738724379) (lf 1026906486276390940) (lf 8191291208715307974694) (lf 50031738724379)) (node (lf 34638576050203) (lf 8855337961075482624028) (lf 34638576050203) (lf 34638576050203)) (node (lf 12618104419007622332438) (lf 8634085135074296856634) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121147447) (lf 7305703361494888349704) (lf 8121147447) (lf 8121147447))) (node (node (lf 53330676293661) (lf 918836587893719098) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042086981) (lf 116560715481146) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025195679) (lf 981894675970048072) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162391) (lf 7674566187574735667212) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244321) (lf 8781559983183671934988) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 1035937874518523976) (lf 1335331) (lf 1335331)) (node (lf 8412634141899923931268) (lf 112163608428616) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101206689) (lf 8634112164368642523208) (lf 15101206689) (lf 15101206689))) (node (node (lf 1663115) (lf 3178833) (lf 828750302432985110) (lf 1663115)) (node (lf 26941055082509) (lf 704536) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 9150422824656682041388) (lf 1679437) (lf 1679437)) (node (lf 1621361844068073544) (lf 8486511200076538052698) (lf 1621361844068073544) (lf 1621361844068073544))) (node (node (lf 14027202705) (lf 3391869) (lf 7453223284083444187168) (lf 14027202705)) (node (lf 1499315) (lf 125354795368476) (lf 1499315) (lf 1499315)) (node (lf 123709085573325) (lf 8634031089679745056822) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040943823) (lf 720650709317615624) (lf 16040943823) (lf 16040943823))) (node (node (lf 1286173) (lf 14630838362) (lf 891820483057057854) (lf 1286173)) (node (lf 35738356211743) (lf 1116978477548617756) (lf 35738356211743) (lf 35738356211743)) (node (lf 122610379350219) (lf 8412634137495366893632) (lf 122610379350219) (lf 122610379350219)) (node (lf 893021) (lf 8191291192222633558024) (lf 893021) (lf 893021)))) (node (node (node (lf 1089541) (lf 3309867) (lf 882790193923571732) (lf 1089541)) (node (lf 1315075282931302404) (lf 981901276059746388) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 98531217821735768159698950) (lf 128656551526476) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772442787) (lf 8265123241897275113548) (lf 15772442787) (lf 15772442787))) (node (node (lf 6346382602072256233604) (lf 3391835) (lf 7231916392896497319958) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 900819985864507416) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 8412634126500250615852) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407411765419) (lf 9150639028225121796196) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 46731190542357) (lf 109960223064088) (lf 891800691847708704) (lf 46731190542357)) (node (lf 34638307581975) (lf 8412535038512355262492) (lf 34638307581975) (lf 34638307581975)) (node (lf 8855378520966094717072) (lf 7527136375461634375738) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507124990160) (lf 7674521149379438624776) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 990879889489084556) (lf 16644137080) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115288670369) (lf 105564659515436) (lf 106115288670369) (lf 106115288670369)) (node (lf 6241869853) (lf 8855419045659984740416) (lf 6241869853) (lf 6241869853)) (node (lf 3260675) (lf 5682272791614206427148) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221798021) (lf 3359035) (lf 891803990382395412) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 1026940571136852058) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4899528713) (lf 16107044950) (lf 4899528713) (lf 4899528713)) (node (lf 7449927751) (lf 8855491109851092566092) (lf 7449927751) (lf 7449927751))) (node (node (lf 1433745) (lf 3178857) (lf 6125039693076896153626) (lf 1433745)) (node (lf 7449600047) (lf 981894675969933336) (lf 7449600047) (lf 7449600047)) (node (lf 5302214727) (lf 9150593961442522431532) (lf 5302214727) (lf 5302214727)) (node (lf 7315693613) (lf 720658412006014998) (lf 7315693613) (lf 7315693613))) (node (node (lf 100065692762246) (lf 10470121500) (lf 7453376408669798318116) (lf 100065692762246)) (node (lf 1107986675685277846) (lf 8412580074508629049372) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1744981) (lf 8412634134196832010298) (lf 1744981) (lf 1744981)) (node (lf 2023635) (lf 6493992579054663139336) (lf 2023635) (lf 2023635))) (node (node (lf 14966595743) (lf 954863185621057590) (lf 14966595743) (lf 14966595743)) (node (lf 13624729795) (lf 116560447045686) (lf 13624729795) (lf 13624729795)) (node (lf 14832738461) (lf 8412634141893413404744) (lf 14832738461) (lf 14832738461)) (node (lf 3260685) (lf 7231817308207136849932) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9740205138888510980100) (lf 3522881) (lf 909835981346619412) (lf 9740205138888510980100)) (node (lf 102815948431523) (lf 10469212184) (lf 102815948431523) (lf 102815948431523)) (node (lf 1663051) (lf 136354743648356) (lf 1663051) (lf 1663051)) (node (lf 1071983720075411622) (lf 8634112170965712289876) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5435957261) (lf 3391859) (lf 6494019610548032061466) (lf 5435957261)) (node (lf 132504104607919) (lf 1053967664244621336) (lf 132504104607919) (lf 132504104607919)) (node (lf 1712209) (lf 7527172402059630149686) (lf 1712209) (lf 1712209)) (node (lf 62129856929839) (lf 111058526748734) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 85232590957989897477251082) (lf 1116978478823964700) (lf 7453367404769078444074) (lf 85232590957989897477251082)) (node (lf 94905178115550791936065562) (lf 8043699236229295472668) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16711852233) (lf 9150611983537613340730) (lf 16711852233) (lf 16711852233)) (node (lf 2040055) (lf 909828288926007304) (lf 2040055) (lf 2040055))) (node (node (lf 87045020344130017658339344) (lf 1053944576715079738) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125907571876035) (lf 125356808634426) (lf 125907571876035) (lf 125907571876035)) (node (lf 14967070879) (lf 1080973869248593992) (lf 14967070879) (lf 14967070879)) (node (lf 3293463) (lf 828755799320117260) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 792716001010696212) (lf 1335429)) (node (lf 3422871587) (lf 954875280517398604) (lf 3422871587) (lf 3422871587)) (node (lf 1630279) (lf 123158724870216) (lf 1630279) (lf 1630279)) (node (lf 7181475939) (lf 9150639012831959007304) (lf 7181475939) (lf 7181475939))) (node (node (lf 42334217805837) (lf 3342673) (lf 7453205264187376533526) (lf 42334217805837)) (node (lf 90673421238059478307651596) (lf 15435874328) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 42336231399437) (lf 9150449846254446313516) (lf 42336231399437) (lf 42336231399437)) (node (lf 59930565173291) (lf 9150612001129799385178) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 1812111379) (lf 3506557) (lf 7453232291282698944544) (lf 1812111379)) (node (lf 12550856883) (lf 136349911810076) (lf 12550856883) (lf 12550856883)) (node (lf 123709085556937) (lf 1080963973643943990) (lf 123709085556937) (lf 123709085556937)) (node (lf 8855513644349823500462) (lf 891787497707831304) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 15944730714125) (lf 15301640199) (lf 936859778536783934) (lf 15944730714125)) (node (lf 11732417495893935505438) (lf 8412724189696705167388) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122610245066907) (lf 954868679890862144) (lf 122610245066907) (lf 122610245066907)) (node (lf 1933532) (lf 738667307118788620) (lf 1933532) (lf 1933532)))) (node (node (node (lf 4630585349) (lf 3522861) (lf 738678302235164692) (lf 4630585349)) (node (lf 125905692565667) (lf 1035944471588290644) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007486173379) (lf 119860995244116) (lf 127007486173379) (lf 127007486173379)) (node (lf 7315693637) (lf 8855419052257054507084) (lf 7315693637) (lf 7315693637))) (node (node (lf 7527046286980775231620) (lf 3539291) (lf 891813891356016662) (lf 7527046286980775231620)) (node (lf 1062944631225090188) (lf 900822184887795736) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886822541) (lf 9150503889449974857772) (lf 130305886822541) (lf 130305886822541)) (node (lf 1071986469458493610) (lf 9150666050922397696102) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 83418980732527781374738436) (lf 116557561364504) (lf 7453367399271520305184) (lf 83418980732527781374738436)) (node (lf 11437512784544503578646) (lf 7379535384781250838556) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728595) (lf 8855301948771138011194) (lf 1728595) (lf 1728595)) (node (lf 132506990543024) (lf 6051252706886319079432) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 2214846491) (lf 954857688331354156) (lf 2214846491) (lf 2214846491)) (node (lf 106115221553312) (lf 11543429164) (lf 106115221553312) (lf 106115221553312)) (node (lf 6241820749) (lf 8486529200181396406336) (lf 6241820749) (lf 6241820749)) (node (lf 3514795) (lf 6493929530858903093260) (lf 3514795) (lf 3514795)))) (node (node (node (lf 188423) (lf 3506491) (lf 936842186350477332) (lf 188423)) (node (lf 1035923583015338118) (lf 1117012563684425818) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436416009) (lf 126458467762266) (lf 5436416009) (lf 5436416009)) (node (lf 61029808365607) (lf 1117009263874195540) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1695883) (lf 3359083) (lf 720660606935629850) (lf 1695883)) (node (lf 11745452199) (lf 1080973869248479256) (lf 11745452199) (lf 11745452199)) (node (lf 7449731143) (lf 9150611975841031946284) (lf 7449731143) (lf 7449731143)) (node (lf 15906726093) (lf 909811795379175450) (lf 15906726093) (lf 15906726093))) (node (node (lf 13745439023113) (lf 864776899690758172) (lf 909828290939273254) (lf 13745439023113)) (node (lf 12953526455) (lf 7527172387765978988572) (lf 12953526455) (lf 12953526455)) (node (lf 102762974726246480931749908) (lf 8412670162993851039802) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1728691) (lf 7305658325498614562824) (lf 1728691) (lf 1728691))) (node (node (lf 999887088878043286) (lf 1008906381418037302) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 15235375299) (lf 125356540198966) (lf 15235375299) (lf 15235375299)) (node (lf 53332690034767) (lf 954873077937373256) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211535) (lf 6125039685380314759180) (lf 3211535) (lf 3211535)))) (node (node (node (lf 900799099506311300) (lf 3195205) (lf 999910174259494932) (lf 900799099506311300)) (node (lf 6862972516324592599178) (lf 918820090991050776) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99739700883462732043010058) (lf 131957099724906) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584145509) (lf 9150666041026793046100) (lf 7584145509) (lf 7584145509))) (node (node (lf 3288604689) (lf 3539315) (lf 828759098794573850) (lf 3288604689)) (node (lf 132504104607889) (lf 1080992560946429976) (lf 132504104607889) (lf 132504104607889)) (node (lf 53331750412361) (lf 8486403093894271664182) (lf 53331750412361) (lf 53331750412361)) (node (lf 13503521126143398363182) (lf 5682227753418909384712) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 120407194837147) (lf 12214951990) (lf 8191264189316566958122) (lf 120407194837147)) (node (lf 12550750362) (lf 8633995046589074866204) (lf 12550750362) (lf 12550750362)) (node (lf 16644833492) (lf 9150666026733141884986) (lf 16644833492) (lf 16644833492)) (node (lf 2023607) (lf 909801896486092808) (lf 2023607) (lf 2023607))) (node (node (lf 123705863954589) (lf 105562176667712) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111747322053) (lf 136351925076026) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585320401457348688) (lf 8634058121173113978952) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162395) (lf 7453277316283856453644) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 548869) (lf 3375389) (lf 909804095509348364) (lf 548869)) (node (lf 123708011454609) (lf 981894678989979720) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907571875973) (lf 119859653066816) (lf 125907571875973) (lf 125907571875973)) (node (lf 123710025212065) (lf 8634085142770878251080) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 106507) (lf 3293511) (lf 828747003898052630) (lf 106507)) (node (lf 1417261) (lf 11543085080) (lf 1417261) (lf 1417261)) (node (lf 129207314784459) (lf 8412535047308448284716) (lf 129207314784459) (lf 129207314784459)) (node (lf 8121016393) (lf 1035953265466703958) (lf 8121016393) (lf 8121016393))) (node (node (lf 11879456909) (lf 3449251) (lf 909811792090742810) (lf 11879456909)) (node (lf 1080969475564880016) (lf 102265050841116) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 62128917192781) (lf 8265060179407863906358) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090799) (lf 6493884492663606050824) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 120409073901723) (lf 13422911560) (lf 7674737344151785357360) (lf 120409073901723)) (node (lf 4094124061) (lf 8412670146501176623132) (lf 4094124061) (lf 4094124061)) (node (lf 51133398212635) (lf 8412616123096857378880) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712122552) (lf 7453376393276635529224) (lf 16712122552) (lf 16712122552)))) (node (node (node (lf 1204363) (lf 3260711) (lf 999881586956746772) (lf 1204363)) (node (lf 15235063971) (lf 1026932874555457612) (lf 15235063971) (lf 15235063971)) (node (lf 56630687899719) (lf 136352864600136) (lf 56630687899719) (lf 56630687899719)) (node (lf 15772459235) (lf 8412670172889455689804) (lf 15772459235) (lf 15772459235))) (node (node (lf 95117487743109) (lf 3490133) (lf 7453223278585886048278) (lf 95117487743109)) (node (lf 130304007577771) (lf 918828887084204056) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827939107644646129676) (lf 8265042159511796252716) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 109412288176133265261412394) (lf 9150666044325327929434) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 14161207443) (lf 85770966892568) (lf 7674611234566125731872) (lf 14161207443)) (node (lf 12416606373) (lf 7822194192156302082076) (lf 12416606373) (lf 12416606373)) (node (lf 132505178579089) (lf 8486529194683838267446) (lf 132505178579089) (lf 132505178579089)) (node (lf 7584194641) (lf 6124994647185017716744) (lf 7584194641) (lf 7584194641))) (node (node (lf 85837127663781805736280076) (lf 15436177510) (lf 8191264204709729747014) (lf 85837127663781805736280076)) (node (lf 35738356162593) (lf 8855464061865049227292) (lf 35738356162593) (lf 35738356162593)) (node (lf 999920078253801626) (lf 9150539929242110165056) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 1949918) (lf 76969974857740) (lf 1949918) (lf 1949918)))) (node (node (node (lf 4630683653) (lf 3309873) (lf 87965091233812) (lf 4630683653)) (node (lf 15369281669) (lf 123154362794070) (lf 15369281669) (lf 15369281669)) (node (lf 1035941177349128326) (lf 131955623329876) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130307497435301) (lf 9150593979034708475980) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 385055) (lf 3440993) (lf 7453367393773962166294) (lf 385055)) (node (lf 4228259887) (lf 954868679756480536) (lf 4228259887) (lf 4228259887)) (node (lf 8707854107422429315212) (lf 9150539918246993887276) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315742821) (lf 891787501265010696) (lf 7315742821) (lf 7315742821))) (node (node (lf 47832447000599) (lf 125353654517784) (lf 8191264183819008819232) (lf 47832447000599)) (node (lf 101717107859607) (lf 8412553052910864777244) (lf 101717107859607) (lf 101717107859607)) (node (lf 6107586627) (lf 8043681238323460374586) (lf 6107586627) (lf 6107586627)) (node (lf 1007715) (lf 720650711330979848) (lf 1007715) (lf 1007715))) (node (node (lf 4228112411) (lf 1053936879865249836) (lf 4228112411) (lf 4228112411)) (node (lf 6644342851) (lf 128654404042796) (lf 6644342851) (lf 6644342851)) (node (lf 14832853197) (lf 8855491103254022799424) (lf 14832853197) (lf 14832853197)) (node (lf 3227913) (lf 5903651734897633214476) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1368199) (lf 3277119) (lf 111063023042580) (lf 1368199)) (node (lf 32438613270563) (lf 1117015861950873696) (lf 32438613270563) (lf 32438613270563)) (node (lf 114912455614601) (lf 126458870415456) (lf 114912455614601) (lf 114912455614601)) (node (lf 127008828350631) (lf 8412724220483030745172) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695903) (lf 3244399) (lf 6272631660065350516762) (lf 1695903)) (node (lf 62125695672337) (lf 1026937269984591896) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040730831) (lf 9150638997438796218412) (lf 16040730831) (lf 16040730831)) (node (lf 15906676941) (lf 891800695001890848) (lf 15906676941) (lf 15906676941))) (node (node (lf 1261025489527668744) (lf 981870490002604060) (lf 8191246172719034187814) (lf 1261025489527668744)) (node (lf 1531963) (lf 8412616103305648078876) (lf 1531963) (lf 1531963)) (node (lf 120960574963908) (lf 8265123232001670463546) (lf 120960574963908) (lf 120960574963908)) (node (lf 2023543) (lf 6494019600652427411464) (lf 2023543) (lf 2023543))) (node (node (lf 35736342732825) (lf 1116992772475125814) (lf 35736342732825) (lf 35736342732825)) (node (lf 46734412161093) (lf 105565599039546) (lf 46734412161093) (lf 46734412161093)) (node (lf 12913153249393756454942) (lf 8634031099575349706824) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178773) (lf 7231844329804901122060) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 286739) (lf 3522845) (lf 7453376395475658784780) (lf 286739)) (node (lf 8265006124671624773776) (lf 1026930675263766600) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125908377182341) (lf 128655746220096) (lf 125908377182341) (lf 125908377182341)) (node (lf 15101305041) (lf 8634103157169387765832) (lf 15101305041) (lf 15101305041))) (node (node (lf 1155211) (lf 3342667) (lf 6125039690877872898070) (lf 1155211)) (node (lf 24741897609229) (lf 13422362648) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634058124478226456714) (lf 7379535393577343860780) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 8121098313) (lf 1117019159478976598) (lf 8121098313) (lf 8121098313))) (node (node (lf 14026940553) (lf 3187075) (lf 7674755346455666966554) (lf 14026940553)) (node (lf 3959840803) (lf 116558702215196) (lf 3959840803) (lf 3959840803)) (node (lf 101553901350691461298487312) (lf 8265096208204882935862) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16175194287) (lf 7674476113383164837896) (lf 16175194287) (lf 16175194287))) (node (node (lf 8043618172539944263818) (lf 14228217940) (lf 909835988728627270) (lf 8043618172539944263818)) (node (lf 35738356244535) (lf 1008892084881113116) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584825608357357961242) (lf 9150485886046581620800) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007725) (lf 7674755336560062316552) (lf 1007725) (lf 1007725)))) (node (node (node (lf 1597587) (lf 3195179) (lf 792718200033984532) (lf 1597587)) (node (lf 12013887651) (lf 1117004867103031372) (lf 12013887651) (lf 12013887651)) (node (lf 98530627489893313900199942) (lf 123158993305676) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504007363) (lf 9150539935839179931724) (lf 15504007363) (lf 15504007363))) (node (node (lf 95118293049477) (lf 3424599) (lf 6494019608349008805910) (lf 95118293049477)) (node (lf 97318390243469) (lf 1053936877918584856) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871749) (lf 8855337969871575646252) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307900137643) (lf 8855473108646722584676) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 15944596496403) (lf 94567328481304) (lf 8781442900588476366880) (lf 15944596496403)) (node (lf 1507492) (lf 7527091322972686172188) (lf 1507492) (lf 1507492)) (node (lf 132506252353681) (lf 9150639002936354357302) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192107185) (lf 7231799291609604079624) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 121506840682637) (lf 16107044875) (lf 121506840682637) (lf 121506840682637)) (node (lf 11806208975238779502624) (lf 9150666010240467468316) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 6510321755) (lf 1116998268757917760) (lf 6510321755) (lf 6510321755)) (node (lf 3195139) (lf 936825693675880460) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221568645) (lf 3408183) (lf 936836688792256532) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 131950724382806) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 40136939708425) (lf 15301640278) (lf 40136939708425) (lf 40136939708425)) (node (lf 1062975421309026468) (lf 9150611993433217990732) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1187979) (lf 3424613) (lf 8191246163922941165590) (lf 1187979)) (node (lf 7449468971) (lf 1116998268757737496) (lf 7449468971) (lf 7449468971)) (node (lf 5436465223) (lf 1116987273641639980) (lf 5436465223) (lf 5436465223)) (node (lf 7584194637) (lf 76973665845260) (lf 7584194637) (lf 7584194637))) (node (node (lf 84023517546408279781031942) (lf 131950455947288) (lf 7453250307880231714852) (lf 84023517546408279781031942)) (node (lf 135801968320663) (lf 7527136358968959959068) (lf 135801968320663) (lf 135801968320663)) (node (lf 14698569923) (lf 8633977048683239768122) (lf 14698569923) (lf 14698569923)) (node (lf 811059) (lf 7674566185375712411656) (lf 811059) (lf 811059))) (node (node (lf 6375858207) (lf 864791193073483830) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 105565330604086) (lf 13624713411) (lf 13624713411)) (node (lf 15101304989) (lf 918844280918343752) (lf 15101304989) (lf 15101304989)) (node (lf 3178765) (lf 6493947545257412608012) (lf 3178765) (lf 3178765)))) (node (node (node (lf 40133852209157) (lf 3408193) (lf 891820483057057812) (lf 40133852209157)) (node (lf 90068884532267570048622602) (lf 1080990363735162982) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13490495625) (lf 126459138850916) (lf 13490495625) (lf 13490495625)) (node (lf 135805189808295) (lf 8486529211176512684116) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1140957193) (lf 3342703) (lf 6272640667264605274138) (lf 1140957193)) (node (lf 11216124835161333661712) (lf 1053962166686400536) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14966972615) (lf 7822284278442500816950) (lf 14966972615) (lf 14966972615)) (node (lf 1957999) (lf 792727000757698602) (lf 1957999) (lf 1957999))) (node (node (lf 50031738740763) (lf 1035913685262712860) (lf 7453277332776530870314) (lf 50031738740763)) (node (lf 32439015923739) (lf 9150485866255372320796) (lf 32439015923739) (lf 32439015923739)) (node (lf 12618104422856248573974) (lf 9150593969139103825978) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7986798679) (lf 7453277314084833198088) (lf 7986798679) (lf 7986798679))) (node (node (lf 35736342700049) (lf 981886982677020730) (lf 35736342700049) (lf 35736342700049)) (node (lf 97926681079912863791333380) (lf 12482953274) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321423) (lf 1008916274136924232) (lf 15101321423) (lf 15101321423)) (node (lf 3211543) (lf 7453223273088327909388) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1106053) (lf 3277089) (lf 693636807732150292) (lf 1106053)) (node (lf 2617548835) (lf 1053952271081603083) (lf 2617548835) (lf 2617548835)) (node (lf 8412670170696942895236) (lf 116561655005256) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1013431976714698912) (lf 8855473093253559795784) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1155085) (lf 3211601) (lf 720658407912374294) (lf 1155085)) (node (lf 33538393350157) (lf 14630469656) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535388921925) (lf 7379562415175108132908) (lf 44535388921925) (lf 44535388921925)) (node (lf 1621361844068057160) (lf 9150593986731289870426) (lf 1621361844068057160) (lf 1621361844068057160))) (node (node (lf 7674638256168252833928) (lf 3416479) (lf 7674584212968361459744) (lf 7674638256168252833928)) (node (lf 1532083) (lf 126454307012636) (lf 1532083) (lf 1532083)) (node (lf 132505178595533) (lf 8855392018564662329398) (lf 132505178595533) (lf 132505178595533)) (node (lf 16040943791) (lf 792708304429285384) (lf 16040943791) (lf 16040943791))) (node (node (lf 18143888236565) (lf 14630871130) (lf 909834881834975294) (lf 18143888236565)) (node (lf 34638576148527) (lf 8265123215508996046876) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610379350171) (lf 8486421113790339317824) (lf 122610379350171) (lf 122610379350171)) (node (lf 761917) (lf 675616911396077580) (lf 761917) (lf 761917)))) (node (node (node (lf 872488965) (lf 3326251) (lf 891797393312530452) (lf 872488965)) (node (lf 10773348923200854310916) (lf 981901276328181844) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 113812943986883) (lf 131955086458956) (lf 113812943986883) (lf 113812943986883)) (node (lf 8634112179769926238370) (lf 8412697194487219961932) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 7526974222789667537028) (lf 3440987) (lf 7453277321781414592534) (lf 7526974222789667537028)) (node (lf 792728653582860428) (lf 1080963973643681816) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510062301325) (lf 8486421102795223040044) (lf 121510062301325) (lf 121510062301325)) (node (lf 129207851638955) (lf 9150666049822886068324) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 46730922074117) (lf 112159246352408) (lf 909815090625626144) (lf 46730922074117)) (node (lf 65425170161703) (lf 8855256896282189807644) (lf 65425170161703) (lf 65425170161703)) (node (lf 8855446076609906966672) (lf 7822284280641524072506) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507124990128) (lf 8191029983444245594120) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 120956816408716) (lf 819749699509993516) (lf 120956816408716) (lf 120956816408716)) (node (lf 12953518256) (lf 109962706092076) (lf 12953518256) (lf 12953518256)) (node (lf 6510321749) (lf 9150566950839874437184) (lf 6510321749) (lf 6510321749)) (node (lf 3293443) (lf 5903633720499123699724) (lf 3293443) (lf 3293443)))) (node (node (node (lf 882795696314450053) (lf 3391803) (lf 909818389160312852) (lf 882795696314450053)) (node (lf 127005875298467) (lf 1053962168632688730) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436416069) (lf 16643981398) (lf 5436416069) (lf 5436416069)) (node (lf 7449927719) (lf 9150639015030982262860) (lf 7449927719) (lf 7449927719))) (node (node (lf 1695889) (lf 3228009) (lf 6272613645666841002010) (lf 1695889)) (node (lf 11879702699) (lf 1008916274136809496) (lf 11879702699) (lf 11879702699)) (node (lf 6375989323) (lf 8486529189186280128556) (lf 6375989323) (lf 6375989323)) (node (lf 7315497005) (lf 882787998591647766) (lf 7315497005) (lf 7315497005))) (node (node (lf 100066162565254) (lf 774704907143184412) (lf 7674737337554715590692) (lf 100066162565254)) (node (lf 9076626847213796245654) (lf 8633941003393546321948) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544308438262509879364) (lf 8486421110491804434490) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023603) (lf 7305649318299359805448) (lf 2023603) (lf 2023603))) (node (node (lf 10671579287) (lf 954863185889493046) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 12214517814) (lf 14161600707) (lf 14161600707)) (node (lf 8265136760400524181660) (lf 8633995070778330677320) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3293453) (lf 7305604284502109274124) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9740205143286557491204) (lf 3547567) (lf 936857579513495572) (lf 9740205143286557491204)) (node (lf 129205167038635) (lf 837755296490422296) (lf 129205167038635) (lf 129205167038635)) (node (lf 50032947060803) (lf 128658296356966) (lf 50032947060803) (lf 50032947060803)) (node (lf 1108012517094375590) (lf 9150621005030519259220) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 2214731785) (lf 3424627) (lf 828755800259641370) (lf 2214731785)) (node (lf 106114751766673) (lf 1080989262411497496) (lf 106114751766673) (lf 106114751766673)) (node (lf 44535523156041) (lf 8043681236124437119030) (lf 44535523156041) (lf 44535523156041)) (node (lf 13503521126143666995246) (lf 111058929401918) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 85232590957989897410068490) (lf 11543863340) (lf 7453376411968333201450) (lf 85232590957989897410068490)) (node (lf 102816351084699) (lf 8265060165114212745244) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711950537) (lf 8634112156672061128762) (lf 16711950537) (lf 16711950537)) (node (lf 16712130791) (lf 936849886690279432) (lf 16712130791) (lf 16712130791))) (node (node (lf 87046200935750735069642768) (lf 1116994971498381370) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 117111747289283) (lf 126456320278586) (lf 117111747289283) (lf 117111747289283)) (node (lf 1008928926708908190) (lf 8265123239698251857992) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326231) (lf 7453250294686092181516) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 101165136265236) (lf 1597573)) (node (lf 6644097059) (lf 981896878013235276) (lf 6644097059) (lf 6644097059)) (node (lf 43435608825923) (lf 125357748158536) (lf 43435608825923) (lf 43435608825923)) (node (lf 7181492323) (lf 9150666034429723279432) (lf 7181492323) (lf 7181492323))) (node (node (lf 80999653353768227677749252) (lf 3375445) (lf 7674566193072293806102) (lf 80999653353768227677749252)) (node (lf 90673421238057828838834188) (lf 15704342552) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928820162629) (lf 7527172396562072010796) (lf 59928820162629) (lf 59928820162629)) (node (lf 59930564976683) (lf 8634112174264247173210) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1812127763) (lf 3539325) (lf 7674593220167616217120) (lf 1812127763)) (node (lf 12282388643) (lf 6862963500321660567580) (lf 12282388643) (lf 12282388643)) (node (lf 132505178579145) (lf 1116992771199778870) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974385) (lf 909801896485748744) (lf 1974385) (lf 1974385))) (node (node (lf 33537051025429) (lf 15301927012) (lf 999910174259494974) (lf 33537051025429)) (node (lf 11732417495893667069982) (lf 8486511165991677591580) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122610245001371) (lf 8043735284817523802176) (lf 122610245001371) (lf 122610245001371)) (node (lf 16577847519) (lf 747674506507747340) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 1409392645) (lf 3178801) (lf 747685501624123412) (lf 1409392645)) (node (lf 15369281699) (lf 1053958870097805396) (lf 15369281699) (lf 15369281699)) (node (lf 927851487757353094) (lf 123159530176596) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 6778560549) (lf 9150566957436944203852) (lf 6778560549) (lf 6778560549))) (node (node (lf 139275) (lf 3277151) (lf 909828289865531414) (lf 139275)) (node (lf 1062946280693858444) (lf 981886979388424216) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854109071898132676) (lf 954857684774584364) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1062978719843958954) (lf 9150666053121420951658) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10182981046450943836164) (lf 9060401176) (lf 7674728328156437577760) (lf 10182981046450943836164)) (node (lf 11437512780695877238806) (lf 7527109337371195686940) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5839167571) (lf 9150449853951027707962) (lf 5839167571) (lf 5839167571)) (node (lf 1007735) (lf 6125039683181291503624) (lf 1007735) (lf 1007735))) (node (node (lf 2214846487) (lf 94567328825388) (lf 2214846487) (lf 2214846487)) (node (lf 1597507) (lf 119858310889516) (lf 1597507) (lf 1597507)) (node (lf 6241820701) (lf 8634103152771341254720) (lf 6241820701) (lf 6241820701)) (node (lf 3547567) (lf 7231799293808627335180) (lf 3547567) (lf 3547567)))) (node (node (node (lf 319495) (lf 3522875) (lf 96761184387092) (lf 319495)) (node (lf 1035927981061849222) (lf 1026943869671735392) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455614661) (lf 128657491050586) (lf 114912455614661) (lf 114912455614661)) (node (lf 65428391780391) (lf 8265123246295321624660) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 1302663) (lf 3391851) (lf 7231844337501482516506) (lf 1302663)) (node (lf 16040452267) (lf 1117002666804314136) (lf 16040452267) (lf 16040452267)) (node (lf 7449862223) (lf 8634112148975479734316) (lf 7449862223) (lf 7449862223)) (node (lf 15906726061) (lf 747685507328426016) (lf 15906726061) (lf 15906726061))) (node (node (lf 18143619768329) (lf 900805696709787676) (lf 909818389160509478) (lf 18143619768329)) (node (lf 16711622839) (lf 7822320292945868685340) (lf 16711622839) (lf 16711622839)) (node (lf 12544308438262509764628) (lf 8486457139288823463994) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 135255098540210) (lf 7453232278088559411208) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1318945) (lf 1026920779927552054) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 126456051843126) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690001999) (lf 8043735289215570313288) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244303) (lf 6272613637970259607564) (lf 3244303) (lf 3244303)))) (node (node (node (lf 900799099506311300) (lf 3162439) (lf 1071967769371164692) (lf 900799099506311300)) (node (lf 8633859947400709554314) (lf 954848888546885656) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99740291233317385788735498) (lf 136355146301546) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121016421) (lf 1053962166686400598) (lf 8121016421) (lf 8121016421))) (node (node (lf 5436088337) (lf 3252619) (lf 7453277323980437848090) (lf 5436088337)) (node (lf 864788446912544912) (lf 1117021358502264856) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 62127843434569) (lf 8633977046484216512566) (lf 62127843434569) (lf 62127843434569)) (node (lf 13503516619794991923246) (lf 5903588682303826657288) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 102814874558611) (lf 12483387450) (lf 8781559999676346351658) (lf 102814874558611)) (node (lf 102816283967642) (lf 8855355975473992138780) (lf 102816283967642) (lf 102816283967642)) (node (lf 16644735176) (lf 7527172407557188288576) (lf 16644735176) (lf 16644735176)) (node (lf 16577781943) (lf 7305793433487435923464) (lf 16577781943) (lf 16577781943))) (node (node (lf 123708011454623) (lf 981890280943468608) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907840344261) (lf 109964048269376) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457348640) (lf 8855419050058031251528) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3195163) (lf 7674638245168773726220) (lf 3195163) (lf 3195163)))))))
set_option maxRecDepth 524288 in
private def p38296 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33299cc05b02be052a99bc6a108fd4c9e06980d9264d4cd61c781f4a6670cc412d533188aa1ece02d87b2a603057c980532f8fb60332939d273049d4c6698c80cc91eb245c47a8750a65b016c01d8070a6570db41cd5329a5a2210a993c4b5016d4c961e6843ea647057c07b82c524fd4c8602d803d08b601ca98fc3a705d94c762fd8510a63706ec06980e50dfa0e7c38f83a3060d49fe02d92a3118220a4126800f000a49fa951c05b0f961fd49515297a52e094a98cc7e110cf23ac4335317823e0714045836d066a05c4983929b10014c564608834a62701940ed8152911321ac44453119182201295ad2b501994c3e3ee80cca50b0db4066928502e147a6066851123d21f6a986c2db0e694b7e96f813aa6174bcc1d95309820e0bfa969d2d303e94c1e08f814884d70db413553058b5e15142ed858ea4d7019c9355303811609aa42bc91710ad4c0602d80f7037e07d40a492ffa536205297ec8eb10654bee1ae83548fb3227443587d8a5f3027c97bc83511821f5a97ac08f020e0abc96052f3920a21c23dcc7b911394bc6119832ca5df23043db52ed85b2096a975c7991206245c48a47838ec215042d887828f7b1ef4453526b85b249aa29dc53b0bfd22d648b88b490db4a6c418485590aa24844364905920e2412974c7e301994b9e1ae83b89143245c45052e584364af695e92709ae319fc6b852e387561f063e08854a5c308141dd52df8fd224443e252dd89ce03aa949c10325254a0e0669283105d4b6e487882ca5b3040c03d52d78436198412a52d591fe2092969c81525a323fc3e352c780be4b1a967c15f03e94a6602e80cd2532053a966c92110a94b2e08992c98c2a084294fc82f253e0baa963c03900e11f4648887d0a58b49bc17551d38ea21e648e988f282df1f6c41680cd02de09c2961c1092583014405a52bf8116017c10d92a9257b09b441192bb922220ba94bd29710494ae602f92a8a56f06f40cc80cd01424ad63ed890f0f9d4a4e047804b01691eee44487b9819a1eec3f247ad904220a43d687b90f86221c94952b38fbe03323d9c0cd0fb61f7c3d687b30f86220c949d29300e94ac606684310fbe4abe47f8882a55b208495452ab9052230444352a98436093a953c3c90ad210d2952cc7d04d22fea951c07100060522950c09f05d21f4494fc91110814a7604a84e101d54a5694a80cca53723fc3f852998fe24a5e47f87dea52b1f849068148908f1ee44235293800e10c2948c90f0fd94a3e02e803b01ee057c936c071019a49b43e1528d91d6200a93dd27b10414a2e0e28148a513243c410528792221ffa43fc90f10fd4a163ff928392221f720c7c091031d4a0606982fe8fe71fcc4758826a4ff0524038927d8fda49ee48787c2a4f324443f45205812a481293bc7b9105149d6025807a91bf245c46f5273905203343dc87e2a4e3086c126526f819a20fc936c90f0fb549ae110825aa4d3018c040526786be1e1a932c04f08d9498e085807a832702440c948538e121e8a3dfc7bf10a54986115822d0ebd1e0e2ac88a70f061ef63de890aa4bf16ec0f485fe90db21b41d6525d8156132292dc16d034948f691e8854a4b30c54195525791921ef443983aca4ab1e5c1d647c18f8221b2929c5ff0eca14fc46388a30ab1494611180510491493e436884d92422132926c8a1122e2312925c7610f0549262e3879ca48f14fc91448f7828e0cf2459c8f70ea1202e40588a3920e228a403c8b31242201a922c7750f45490e2f792308ff31ef43fc485d9176232c42e5241913e48fe49088b2a47b2484480523b82220bfa91cc58f0ea222dc48388f6a46f227c455c921115548d61bd837d064609fa919d22f0ebd48c617e82f501d548be016802f0c6d48b62ea80ab040606d2915c23105be09fa914c773244f051c2b5522585ba09fa911c5d10dce102425f52218bfa14ee4828907118d14c629880d70a75487e3b2853f0aad487600d802f0825486e27791faa433018c086807aa3cf0f548f35217812a13a41ea8492a42b2084487883ea42713bc0ed85f690c3243c430521181ae039c105407d80c6042c03e520f910a483647587f2a4170c5c194520981ba038c0194225844a089c3af520780d213a421f520589d6124a901c063022611c403e52018216074c10451ff8b9a13128fec4e523f707542fb51f9821647de031807aa3eb042c031846f00f9084e2e684c8841b084c069820ca3e71bac3ce51f18c1a47be2728538a3db018c086807ea3d721fc8f4c90f1129479e04a84e90915184e309879c8c0f075410586070f394796271806908be0f3422051df89c6477a8f1c06309c6119c220446d80c6043c236807ca3c3138c233843ea3bf119c29c51dd8f320eac48a891710dd476e123823f0065476637591d78baa1e728eac5b30f1611e4364858d0f3222cc8e9c92112254746356828185be0a028e7c22904f947363c586c908f21a9a8e5c29b10771e6441d88f11235472637591c78b9a1e728e2c78b0b6611e42c951c38cda46ba8e0c5af0b1d46fe09581b28a33146429580eaa37b1d843b58782a37704ac0c651b98eb21d5433b867105c2096a8dbc7611a7b1db43c14b499a7a0e0c1c58b489a7b2d641c38d3ca36b152c2a68032a3671b2c63e51b18f1a0c341c7838306e146be11482dd04c546b636785b90949) (ReplayFast.packedGroup 6 0x3cc02092bf05d619f411b48298096498a3dbc7b721fe456c8b790b70fc702240e3836d05a2086c19a93a88f6f0b1c1f191fd00be4ab487d90b11fee02240e3811f066a03cc27d914f009a4ddc892807b8112018c03d8081021e11bc234917b22ea45dc2508043099e4ada27dc0f300be018c10b82950082093441488211182243c3f187b70fae1fd441f80cd002a028c0a782eb077e10a427d917723c245ea956c2c70116086c956908b1f86071c1b680f3051609c4418883511fe230440e87d7100a4af484e8199264b027c0018170a57b0a2c10d9377214e010411a52ad866a086c045805f058e4ab47ec828b25794c1e8fc804d21d94ab619a81cb0436022c163836d275147f6163915921e642ac7f9808b038e0db408f828b04de20d4460880502e2200e0ce90568fe3071c02f8335260d13f630691fc87c7012c08191f682df0f8c401915f2306441c8b98f7d21864e7c27e906b023e03e410d8089058a017c01c92c70f86243c3d5882102de005412784cb077e10ac8cc8069088d13f607c821b058a4dec89b8423032e41aa223c05f09fa111c3e18653121e4ab227ec07100f200f42249325232d108e0af811f038a022402f817310021ffc47f89110f8e1fc441287dd102601c403c9339049e03340fb803d0846194c27e93a0a6f74dec9cfc15d20d54dee08f81c501f2086c04482c526f609b441888ff0f8e4b1c835537b820a03e4044808f050e0a248a8906b00a24b1c05a87c3032a243c3fe8172a6c302249cf480387c64dec8ad91591ebe43cc855808b06da071c08f880302e24d849d1911ca6c3065404582c7020a4b049b08f6f22d54d86417891110c61f749d252c18116023c138826f04320a1c960914c9007047c0e380f906da022c16388010ffe200c47f891111d61fac409883304e209bc0028219050e45349b0911d02be0e9c0fa93a3832e415a9b0c051011e041405a9057032a057409d47ed823e071c07c805b06da022c16393a302ee05c40ca85e322d61fb40af911d020a3dba3f6c1c701f2016c1b682c7260e1fb448787c300b6022c95188c1106a4d8413845e38bc6053c3fa931990d20e822f1c5e326320e829d1c05b100223fc3f8930702ba415a9bdc3e300be0b449d18335211642dc79990b10112071c1b6821b04e220c4417883511fe244446087c7104a1f744318805049e194c9bd90d3276242741cec3a707394ec60e3810503aa4ec41d18209276702240ca8171023a408a9d8c2d107394dee07c80cd26f6136c86890cb23ca431c01e845b00e94ebe30a8538a7470b449d18f3b21fe422c07c81cb24fe4eae0ae9038a7470b4404481c72756071c168916f21624e8c7b552e58c221e727b7c1d50c16082a1f1c3e31ede4b948ad91591ebe43cc7f982c701160db407c81c7006e0a2c137882f106a244446087dd10c61f5c04f8195033244749d2916b275e0e8c8c253af858e0e729d2c05b058e4dec8b4839d07464e5e30a820ca5cb0cd49cb908a9edf0f8c97283e30112071c7b7915b22b23fcc163836d05164e9c13751858c1608327b7c1c70112017c16893a51ede45bc85b8ffd06da086c08f80ef006e09c4418882f11fe24443d888250fba005412a80cd077e10ac32984cb230a4eb60348446a74b0b440e38089274a4eae1b6821b275309c49d3c82f1222218c1d053a5a1623dac0e382d1274703e427fd27f02ba416a1f1d15f2306441c8b98f7d2186401c02f82c50112086c07c81c5023e00dc145826d257e20c441788350ca623fc48888c10f621f1c3ee88410fae005403a80cd05d6028c1f1841f09fe4e868cb919923ca4672972d0f321fe3f6487d805f05a2021c14592e4a73f05dc9ced2fd04e14e6e34282eca7331c0c3d352fda5fa200a9cbc1c70112017c1688335216e3ccc8588fc301f20db410d8037051609c4418882f106a23fc48888c10f8e1f7442087d700e201d406682eb05d2027c05181e70892132c38f84ff092a427486881130a694e469518869918221a2995c2d100be071c995939124e14c469888828a72b0b440e3836d24e24e4e1d09391904a23fc432538f8eaa1e929c6c335217d223e435888ea433013490c538b8a3e12fa9c4c90f0ff94bbe00a92ef10514e1e08d815b02914e162348670a707019c0e9834702a14e060e980eaa6ff088412452b188a24ac2941d28304e10a060498280a6fb018c026807e8b0f162c2c391d2a6f7040426880cca6f3012c8fc47e18fc203329bbc04d23f14c5e02f9316a6eb045427180eaa6e715148ea53718a7e474a9b7c11526db139407552b5a56a028a999c1510036498a3efc05b019a016c3ef88ff0fe24ccc0a4536b8e4a14329b4c47918354d9e43f87c2a6cb016c04687bb26814bfe97f81f8a6c70f2499b5361800a01c294bd29701994d7e165927091172444445535d81260b5c075448f812a123a9adc10701d54d6602d80cd0fb6243c3e18075000a49ca9abc2fb01d5220e06687db0fbe243c47f87c3110601cc003842e89270254249535580ce0b64075535388b2142a9a7c1c701124d3a9a8c33524fd4d3e08f833525314d36138800f02e14d2e06b8306a69318e41245347a5a220c29a2c0f909aa4cc29a0c4cd00b60f249a0534380b64d062298430a67f03e426d865b26614cee99d80cca67b2254286533b8fbe4b4403a47e58fca)) (q (ReplayFast.packedGroup 6 0x9b6045826c82e702240b94177811205da218c0610861027e043809e885f0184217443580c210d2219c061086505d6044817484a3017c128425580be0952127c05f049d094e02f8252829f01740a7414b80ba052a0a6c05d0299052602e814888fb023423e40a1810e0282476c5072359156e3b2855a8abf1d942af455d8eca15722acc7650ab109c6045827088ff023423f43718f1a0dc22c9c78b0b25163e3c5858e91d71e2c8e043758f1a0dd21b9c78d06e5155e3b2855684df022c13748b3920e22ca457c907115d21464838850919f241c46748e5922e23f2404c91710111ec647f87b091af23fc46b481d91fe20723f5c8ff0fd5232e487932e8f57243c3d54877921e239243ac87710e9217e43b885e907b21dc41e480f90ee203a3fdc8770ff5232646588c89177232c45d48b1919622c2453c8cb114d224e4658892901b232c40643cb91e20f2a471c8f111c52246478889091a323c446847b592421ed246ec92111b921ae43588ee91b721ac46d489d90d62272460c8c111d9236646088d8903f230440f48bf91d622fa40bc8eb102d0c4e48883128f5f24443d7487d922221f240dc91110351e6648f8798922724743cc48fd922a1e6247dc9130f3123e648d879891e724643cc475191fa1d4243cc8fb0ea1212e47c87508f6b23cc3a843cb90f20f2a189c84b062500563da80148f631ec400a47af8f5e00523d5c7ab0029473e07b805b25a5470e1b681c7059a0e6a8ddc05b037a03e40b08039032e4b4a8d7c05f26bd42de08f805d251521060299326906b019c976482f8f164c12416c093245520a604992249043182c90d481580d247823fec10f23bd1fa608991f08917025424540bd811e02f205cc08f01711f7603391c284b7019c12d448d812a1232248c0950921098e033826284bf019c12f425d80ce0972130c06704c10a16049828484fb024c13e427f812609fa3edc093239d0a0e04982828faf024c8e8444180d211020acc06502b1020e0318082816f023c05b40b5811e02d205dc08f0175054e032815280ff018c03f47c7812246ea0c6c0910319062e048818a832302440c8444380d2110a222c069088910fe034843e8f6f0f54903416f809a47b20aac04f23e9033603391ae810305bc0aa915f2306441c8b9805f058a022410d937b226e06f407e87b7200e0a2c0cc826d105e20d448888c10fba1f5c066809f006a00dc02180811ef91ede8c1937b226e441c8b98ef71dea42dc7be828da0d603f40de821b01120b1402f811d02c2065c3ed8039258e0ea43e187c50f8e243c48888ff0f561ff4410882d0fd2205400a939d02e64aa4938826d027a07dc310854706de1dc414685b723a511b6373879c873b0194414415582de1edc1ce815521fe456c8b78ffd0112071c168836d043609c441a88c1100a498c95093b482ab0b1c9bd815521e63f6487d90e3010e0a2c10d884082ab071c236815525863daa969d2d300e10556163806504364ccc0aa446d81120b1c8ac8f5f223a3fcc1b680f9033200dc145846ca76f3c7c0ce8f0c873b05bc1ce90ff22b645bc04481c706da0b4410d8271106a23044028151276b44ac831939d811204740cb817082a301940e9815100360464992439d8f6e05bc1ce90fb22b23dac0e3937b258744941d387db20b5218e3198032904b01940aa47db81f205840cb92d3258d0e763db816f273a4ed41ce8f3b21c640e41d381c101f2086c02f808b058e023c0b092c70f861f1c48788ff0fb620b440a8843019a09b40fc81f5263e0a1c1448501032a43b4961910e873b01941ce82c70116086c1b68271105e24443ee883111fe20943e387b1038e017c08e92ad032e3d3407c8039019a4aa400a80750996194c1df8421089211048a0439d858e022c10d836d04e220bc4888863038e0e7482653b5858e3d7c879911d01f2071c1b683a720ae4ec60b081970ffe07d29d4c0f9258d4e9625c8612a7431b6439e539f8f3a1b9c1245325820a023c956819526494e760b7937b83a6055e0328156a64b02dc05a91c904151ede0b787b721fe456c8b78089038e0db4168821b04e220d44608805216e3ff493192a122560664956811d20c54a8603281d302a1498e044811902e2067483147b782de0b1c931932521f602243db912501fa0e9c85b8ff7033201ee03d8035009a453c14a92a080f7017c7fb912521f603f403d534d89a2136c8bd846722ed4c96163808b04361edc85b93251fb2438c145884184da20bc488884125794cce08c92ad25b34b640cc81971f594c96163808b04360db4138882f1222218c0e3932505160e747f55325858e022c1b68271105e244442092bd1fd603cc96c92f981160db4138883511821f5c9568003013d4af616392bca5b33fac0ce904ca57b03f41d382e8a55b022c0e3836d273a05c2931c2c722b243cc04581c706da1edc88e80fd216e3fcc145819904de20d446087d7100a4c923ffc08b102e204c475891110661ffc9a650b78096019496c47b780ca074c999446da5f209ba0b7c16f0f6e457c8c1910722e6430c02f82c50112071410d90b7226e03f41f1900705160664136882f106a244446087dd0fae033404f8035008602068cb8063010211b4231919d099e466285bd379200e42dc8fed37722a142de162808904360a2c136882f1222210441888ff103a) (q (ReplayFast.packedGroup 6 0x43cc8ac93bf22be3d7c97a914d0076041c166836d258220c4968807100ee03ec8b4915d020e0ed422d9163108208229dfd0f300f64ee49df911d1fe603c40cc91592782457a9e1c23305794f061668041243245329dfd0571fe645649bb914d04324ef609f915ea7770bfc18386e505794ee69d3807aa76b1b8c8eb4081843209b40408236a76318b435f53ab836229d29d3c063121d4e9636f82bca73f054c017843e902707dc05087d110254e761e88416a73700dc0cc91ce9097093c009843087970f2c425539589de11129c3c6270d7d4aae95584328fd71fac3e9537ba4f204f23f3c4ef087d07d607887c50f921f4440b80a103ea16cc8ee4041851e010209dc7e702753bce01b80ef1de54dd60ce811d006e03bc1375365823a04ea9b1c46f24d14d7e22e8074a6a7138c21f534f864e1d7a00ad20d00294d1615a879ca6874b3447d533f879a104a99ec03108294cde46587e50f86222499b5339844a092299bc075000e10ba3f3d2910fcd4cbe2b4814ea64f232c99e532390be1d4298fc3cd27594c7618b837ea6370f048a053198ca64eb297ec17125fa09c2982d2d100e94be60e2930f09a2182c83e52ed879a110296fc4cf22814b5e32d92d3878210c2963c4b901714b0e294873ca57f13c407552b78a3e1cf294fc2c3253e09b295ac6cd11c94ab636e879ca5531b9c8eb52a7a35e1fcc85b52a1916221e294bc7e702754a3e2679224a51748fc2ee858ca4e706f40cb8039239d456e08484b5017143fe10c803b04da4d1c038404180820864779c09f25ee09b2778c2090cb308442e781b689ff044c10544fb8f3221d41d643d187a60f443af441f897a02e2146c07124fa42da137d2df00e1020640e883080f70204198826f00f6107a09fc19d06b101ee146826f027e43fc03d917289ef244c46485fc80f744941d390fb00f6456c7b5407b9fee44941d390fb033203cc04482c500f504fe040826f21fe43ec1468ff709f645cc19884ff027e3daa14cc1130a6504fe01b80f3038e0224162805f027e208c93b87d10f964ba403a84cb089246ec050849509ee45ec08992750a6504fe0e382c506620934129800f043e08748dd928b074a416c01b80f301123bc477982c500be196498792b30fa249e494392d1013e02840b98075053216cc47988a3027e15041f385568cb300dc0798ef11de649cc3e187c527121f4493c8173013e028414c85b311f604fc2a086590f694a2e198803701e6071c04482c500be4a2c95992e925a2211c9cd8074a51700dc07982c5038e49cc3e1886190c20e7a939d27300e946ee0ce905a89ff13fc9bb914e89ff03cc1628041042e0a54126882325121f4441f809f05d206541d1920089f745cc858833101e60b140e38089023e13ec27f8f6a89f70b149bb84fb229d43fe137821b058a0a34040833121fe3f64145826d230720c496a91aea1ff086c16290ff10624b5412650ff84e209b41b6828b200d0a361378081051a43fa8b7c15f216d43fe198841fa30643fc0e3916f06da0b3410d9262851b0f8c1378081051a43ec8b98f6b083e44941d3915ba376416a20fc2c501f2456c0e9810522e6071c044805f0662416c08e8039083e085c8a791712516094c903927724ea1f2c108807506c211242c0528b80a2074c08280f925164acc97487e525a2211c44e80750d0a4b141768287074602e41088495274a17e4287917aa517074c93a835d042149d6305861522fa13448bd52738996194c2248425088a45da20fd05b007203e4162805f049a208c93b87cb25d2132c03a87af08920efc20f843f22ed456e8b981c7066213fc858428d84de0f8c040915b24e63df477a8ef7220e0a3489b527384360b1419891af1046209c95d886704e20db487183a703820e7a8adc21b01160b1402f8331020a456c7be910701f246bc411927725aa4aec3e5826d050e0a248a8906b00a2047401c93a9017202d43d7807502ba17548619275256607248cf9273262549d622483bf0996107c21f9198a2b70cc48ad81d3020a086c16291af10464aec138826d06da0a1c14490ed00a202e405a85d502a649ce016939ea4c74e9c138515b84360b148d7882324ee4aec138836d1e76422c07c81cb27564a8a1acc11d23a10d461a8875706b11fb612992ab086109be040833121e6457c8ac915b06da0b340e387ed1fe60a2c9d3826e8fdb43cc8af9159059a0db48ad808106620f8c7af80f90fda44741d3926320ad1fb682b90f306da071c3f690ab03a649cc08282cd04124b041d1883310ce0e6a939d0f3023a071c166836d032a05c498c88048fbf019c3ef45e3839e178a938c4df2635498e0de93b0a4570b3497c5225810e4ad290dc05f24e5481e02f9296a3eb03c495b51f1811a4d128f6c2c5267d478626a93648f5b01843d651df837e4a3a8e8c2cd2559470602f939484d7022c13551ad81f64d4a490c4d12639247e163931e923b023499b491b811a4d8a48cc2d1269d245e03092d6922b135c9534911837e4e1a487c10d24e9241e034937491ff06fc99c48fd837e4c8a478c4cf268523be16592be80eb016c03a407180b601c203bc05b00ed01ce02d807280f3016c03c46a78f121a9a354c7890d511a963c486a48d471e2435145918f1616422c6c78b0b1919063b1864082e302240b8424d80be0932051c0870145) (ReplayFast.packedGroup 6 0x7d4892819720b5094695582509de70c541944425824201ec7b59171021a43ec82d93a71fee0674212850105fe0c1c37293c32432453a280c10d01ca0b6c77881b116321af436f86d90611109687d905b274e3fdc0ce83b527550e6627793ac82d70f349a941218242200c03d816b220e3bcc212850107321f0a280cfd9006e01c2212c12102d601ec4018ef3220e3f6401b82cb0436109403882710f864a248d7838f22063bd48718501239d3bd61da8a8c9de7441c77983990f863bda1ccc2cb04364a2496d91af073209c2779d1071de6438c165821b1dea3bdc3e187c925124b6c40b91af266a09c277bc071007240e277ac1070596086c0ca92f521da43fc99682870f8a02d440d8053221200ec31f82389de7441c16593512116074c81c803900e21f0c94491af0a8f0cc40ab416b824201ec0b5810702223bcc93941f583a607d22a1cfef027e414a215cfc3027e408a1e5c1db02b107d61da820882d70484401807b03ea05041e581c71dee3bd4165821b0116017c835811d007201c43e187c525124b6c3d59279235e4ae413886210ee20dbc0b5813d0a861d443df833c8797200c09082cb0436022c02f842b084a09c43c6836d06de3bd4803803700e21f0c3e2928911961f4493c91af25721dc4835938907951096165808b00be20c495d92d125aa4c3c03880792572132c01e803708921094329900d25da403a215c07b100604840fa85470855111e36e86be88570194165821b0116017c835811d007201c43e1928911961eac95c84cb077e10ac22391989de74b649e345478596086c045805f06da4f1c138819510624aec97a92d125aa4c3c996807100f24ae4265803d08921094329915325da45521f2cef323110f2e08e819d0f5605cc050813d0c4210ac2a383e507953bce10d87fda00604fc8334429953e108e36e91d683eb0b2c10d81f521860db49e38271032a20c4968932d00e2429c01b920083eb1ff4165821b05c649fc19a8ef51dee47f489b8429200e00dc0cc939b00e23bcc2118389052607d2214d1fd05961ff493f8335023e10a48a892f5055e014405c85d5036547f616587fd24fe0cd408f842922a247f49159273a00e4dd4835522ba5ea0abc02881af06124f0405c4429859649fc19a821b0116017c01d932d0f864a4494488cb0f56052c95c84cb077e10a4909c653275a46628fec3a30596086c8fe90c306da4f1c9958271032a4e3441883b525a24274996939b214e480697a8fc2a3fb0e8c165927f066a46241da913724e641aa765c01b23ed3b2631386488fff1b6427cc7030d7905d69bc8fc28243200c165821b0116017c03d8121021a041c08881151e763df47a68f0d1ada3e3c1b681990ffe4bf413893c503ee000c95d87cf261e13e4050412190060b2c03d8121220e3cec0ba8291a1c64e9c7ec82910a03068481c4175859605d40ca93791fb20a46020921921d905d69bc8fd902ea422c90083b5220505d619a81cb20720b2c10d811b02921fbc95d826d051e4c1a090c8030596086c045805f00f614048fe8d6d276e484c7648ecb1efa3d341b691d124564f143ff82710006048414882930f9e07dc41992bb014216e4946930f11f64a2c0ba521385960104909921922a1484e165804124254ede04b92d8a3fb086c7c991fd1efa04fc78f531785b60bfa8fec2cb008247f4909c21b027e48648294f93812e06540ce93b70bbb41ac165821b06da09c4418929b0fe2408c90083b520cd140640182cb0436022c02f807b0a024f446b693b91efa3c347a6836d262e023c3ff82711e6607dc41992bb00ca17e4946930f02ea132c2c285dd1f22076c90980eb1f0e0b6c26e8f92a773200c10d93b927954f46280880304364f449e9cf7d23a2047478f53d18a02200c10d93cfa6f24f2e80391d1023a3eb29dfd18904364e068e8811d20cd140603d8501106f20dc94b51a9896e1e7241bd3a725b1140628088030596086c045805f106e3df4786836d038e023c138883125764a6c98787f109963ccc80ac065270120de40182cb0436022c02f806326f2401c1b681c704e220c495d929b261e1fc42658fc303a603ac1be89328ffb071c0e290c28a030654401807b05b646a42808f7d1e1a0db49e582b306fa1af456045018596086c02f850125b235b416d819501164a4c9df828705660bcc3fe826d06fa1af495d930f17f20db48d084dd2331140616d82cb0436017c2809015202514066b682db032a0b2c10d808b00be4a4c14382b305e609b41be86bd25764c3c9e788370a0135b60e381bd226d140626991a106da35e42808d6ca79f45140cb907aa79b4a6c3f853cb832a4a4c94bcf4d032e3c7a8d4c07b252e46a29dfc04b00fe147405b51a981ca082241bc5f905b64a4c0258287056601fc05b826d089212542e68837097e2274231850b09a6133c8d4529785e20ed480192931ee940560459007202a0db40e384d32505458e399879c90074efc7af915922be458c7f98803006e43cc94b9056900743cc8b188031fe54e8e306820ea52f04749e29296a2c74efc7af90f322b2458c88e80f727464f1c8af53c98ba21e729e3d3c50f8601c4001800523a14f161b682cd27124b6c960800f04e14f06371879ca2c7458c9df8f5f21e6415c08e8039252e43cc08e91592712457c960c36d038e05c28b1c19500f6)))) (q (q (ReplayFast.packedGroup 6 0x17c8c4836d038e048413884cb10664a347788f931fde1ff2778c21b1de21ff241bc1af076a414c10d81bb03a6075441b811d02ba430c8e88615032a083241bc2cb0436017c045906b204620dc83e505382224b22806d06b20fa41d40e384db02413e4e08880e525913e462ee90be835f06bc10d91890ffa06bc8c481111de23e44072900c9f2306bc8c48ef104360444104819527013bc610d82cb06da09c44198867038e0e8c1cd8331271a419c0e98159023a006c99245dd82ba419a215c4d120f906be08882cb0436017c0d7842b20d6057477890c288570ed4088836d04e24aec2ee8ef108551776045815d052241ec0ca92f9041906be1da8111035e006c01a80530bba4674835919702ba1164861807503a605643e18331251246ba2eec2cb04360db40e3900d04e20394418883304124b549468f9302a24eca0d7c3b502220b2c10d805f1f224034835815d218607d40d7879d0566177405c500d8596086c02f836d038e048413884cb106220cc96a928d1f263fbc0e981d521a213448694fef811e0824075806527653e4e19a91ae9f23044404580e505b6082410881af0bf23e448ce91a109a6182c3ce919f0566072405c88cb092a12f444a91ad232d3e460e38121264a047483d84d320fd0a4608f815d23a241aa020c0c30436010414888031e7521062e9879c90074a5c9e9454388e2020a148c07b01860b2c14882cb04364864031890f25b2150a020c0c300f60104401483786da047c19a85e326c1010610d80411e763e444208f7480830b2c90c8f9321da20dc0ca804126f23f6241bc83722053e4e90c82cb04363e4c0ca93790a853e4e7c9883782220ed4104820d0106039441b480380f6030c4018f7500f6030c401910300f6030c4018f9387c60f92401c2cb10063cec90c93791f2643b47ec81950081200e1da834b02220b2c10d805f1fde200c1048f91832a4f4a401c1bb03aa3df44018f909fdf48649bc8f93032a150e2a19007008245422a1d1d10a8604740208fac9f2704449bc9219076a082407293ba8697086c7c7910f069641ea2eec6e306090d2e9bc9013027e4672061c08101863d7c2ee911d02c2415a1a2c34506963c7e1ec83d70ebd17760618f5f010201ec2ee80fb22d2415c088815d22ba42ac1da886d83a64b222eec07b0102030c7af85dd20ad21061da93969007134409045dd8222016c879811d02ba457485583b503a607d410881950c2a182c8b4916b039213448af839d81160b34942412181160b341b69282818701ec90c914d043243cc82b811d018644740cb91d122bd030e03d9219229a415c879821926f24ef47f9408180f6200c09080ed018602041ce8f6b01ee03ec077912522f63fdc87d85dd10da453a3f8d27b049d177610b91730a0242c42ee91708a030cd43f887f304990e76040812100f60e7489280f1274e3fda1cec08121f64de47fb905b033a0484076807b073a4864280439d876a45c2040c121018203b4401807b073a03dc07d80ef0102438c8878fd92072441c420908b220617760e983b50bb9210619a811b235e1fcc0a4408182420e7407780f7018603b4401807b01023fac7d6811d200e086c1b691d104e20654418929b0fe210ac0fa87fc8843023c22d8455227a45044208906817f0f44209408182420e7407d80f71006086c05f80c300be020489b904d228a0db408e803904e220c496892d50f620efc03b92b9089210843298f9322810206090839d01f602fc06180ed100601ec78f808120ce047401c91890436017c1b6827110624b4496a87b100ee4ae41df84490842194c7c9918e810303b406180fb1e3e0ed404081d30bbb084430982b30e660c220a8c21b06da054413883312305020607680c301f63c7c05f85dd023a00e47f7808122a221b697a805110da414a040c3b5017e030c076900d003e014c8cb821b00be116c31f807701021f0c14392890f560bfc95c83c101d2484a806c0ed10da4034829c1af0f39403606180ed016a02dc14384b5010218fc8cb4fef8436017c1b6827110624b4494d92d50f6201dc3f892b9077e1124210865321963e4e27184408bbb41ac2ee90229e3f086c8ce907b06da047413891d11062065494d87f121a207d48c9439d8242200c03d839d1e7603b49d38fd901ea03c488790e31def4ddc04190ed08ce0a3c885865b11dd21b615992c6884b109407880ff202510967f580f522890e76401821b0242030c076807b073a4f4c21293a70cb3196408e91d1200e03c489b4659a09a03c47d64425900601ec09080ed01860e749df8803043601ec09080ed01860e749e983b510da4de421281d30cb121b61da80c301da3c7c9bc93770a0110960768083076a086c061842510da0824106813f01ea03948ce88378a520c1a280c501153e4e9417f439d906e06547c9886d1dee400c1ce8f749def086c77b8f1e90db086c0fa8f1f26f2401c4368fc29e3f086c7be8f3310db0db43f8886d04e13bde8019293050e09b44189189279a42fa2eec335254d10962ee8f1e84df1c343d04121824245c40908803084a09bc03d4ef1876a074c778426fa1f645cc0e382d126a242c41378ff7006e3bdc82d80710f8a49e49b24ef7832a0664892811103e909be8b990fb04de416a77ad27b049909be16881c726a242c477a811d007209ba77ac107032a) (ReplayFast.packedGroup 6 0x27c97b9302a33319b4131519790ee1bea8c9c8c91225463e35086faa313485c8f386dd0d75460e08d811f1f3145fe05c86e9083145f69a39302a2f7015401951778c5e45d63bf875e84db0b0c10c828904d945ae26e8655086145a607480d704ba007403f515f8e4a0bb28aec1d70246056289ec4e922790c26159810701710c0618480d50601455618e8378a2a7175405981b89a6f2d041c58d36a2a31e5c929514f8a7e15628a6c5cb0f3945261af8354a28f1b643ce513d87aa110220dc6e10e791046208801f083544c608480b8a23b0f3c20951158eb6193a889c8a7122544462d785fea21f060c98e510b8a92159a884c2430659441e18b832c8d4f1b2c47d88dd0d4d43fe47c88e30d5143ee204864ea1e709dc1bf50c3a1861562869c5c921a543b64068912a1a7060c2d250cb8c5600ca861c8a71216492a85fc8b72157228c2ac50a790fa225a84ec8c5118e228483fc9050ab21d0c925507d83e2180a83ac62b0c5200ca835c8dd11f5419e2ab83e1037213240ef84f50c05415e2a485a2a0a7170c3ce42f385e64d5a487c5b1121d14be387870d01d607f42978616a0471c3c0754203a5e60eb20fec20303fa03aa806c6db0f393fbe361879c9f2709dc35d4f9185f21cf27bec7990e7e492a7bac6270c953d3644888b89e7709dc799c31706f13bde16f8ef1844609fa76ec38b03da069a76dc82f116e35b6482924a922b1874354490f8a82164a436c05f110e4abc93b92b30016093a431c08d09b2232a418c08f020a03aa40ec5c70b51200e1e68461087d1f9e02980b68f9f0db41d047b1891e124c1e782128cb3044c9d145e987921154215c43126ce01d2212c1d502264db220fc05d0ad22454907814e87cb00fc02e80f107ca244494887ce87cb068404f4359858e0e9c1cd434b807a03e422d8074852318b435c4235858e0e9c9748869073507d62e781b8835f4d9c03941759fd6128489e415185b61cc409fc4e70e3904762ce87c681871c8432a86f88183072c19a81488103092418c832a80f70f343f3406d8db64e1a022c28904324a7a020c07b010201048ac80451ed601b4892816120b501b68b880451ed6416c0ae90b121f604441da81d30422182c8be81c90c2a45ec0fa85cf24ea416c01c81b701f6044487d808900be45cc3ce82d10566232c3e1807508b245d4029841e808b43ec03691252432453c08680630112017c487905b23ee020c7fb815b008a006c02790b1262645d4238846922e610ac8bd82d1094247d2036c063018245ec03680f5121e3fda060d0fb2432453c93291750092043410b808900be416c0419173023a119c16891770cb60f04977824e80db43ec8bd810d00c6022402f937923f23fdc00c8035009e46ec041917322ea0b440e384a101421f3c46584cb269a134c8be917f03aa3b6a020c08100f6030c02080ed018203dc07d806d01de04fc8a28feb22620b2c10d805f21c617a48269137023a022c1b691d104e2065441892f5103a1ec488a8235050e02d400d8053068a4c6c89e413f827e054488181511f22074c8c48ef1259105461da815120720574436908a82a30ed410d886d0c2a08340ca829120460d64861413fa02604fc868815d20f504fe88782cb02a24672060c04100f6030409f8f3b21c6018c078890f1fb104fe0608041018601ec10d880300c6243c96c86588183030488180c1018604fc7ba920300960f9209fc0410182218c06083e31ee9030602080c3018203b479d93791fb203d477b910e818301ec1da804101da030c10d80c103a607d410881950b9e4f4c9bc81b68183030402080ed0186086c03d83b50c2a08340ca854327a50306020807b0182077c07f8425274e3e3a060c04100f606bc02080c300f603047ba83e310c503061a580f5018203b41da8175027e03946b6921926f24eea6b6c2cb04363df41b6833524c5218e8c980f5200505d60ba8f32835f3d349d38424827f03b410d834b01ea0ed41048195279e4f4a020c081008206bc09f90e302c240e21a2c465104a0d149a948378c1e1e7209fc07b0102030c02081af027d19a631a88628cbf16142fb465d85b620da215c42b09a2136c8d2442ba356133c8d344218cc619a43af413f885617a4165821b00be19741b6827110624b4432f80e503b635b408e8161007204fc8e88feb032a108403a4d6d84360b2c32e836d04e220c496a8d6d00be0484265900d2572119432984448cbf35b432e812109960db408a85e900ca3b740b0813f1fd6197c047914701d6137c16d91489dbb35b432e812109960db42f4865f201a11949cf465f8c124c4c2fb81190b0a4d82215c05f04360b2c2f48d6d0cba048432f81db085605848a284d1228d197e26585e900ca197c0b0813f228a3fac269808f020e452476dc2db01d5197e26585e900ca41ec21584d320fe4c4c16d802726b64cca215c42b20f519768358161226d17a62f4909d02c2408a2f4c15d02be41320d7c0410186020403d81af207204440ae910321160ed40e982110bf21854305910f2222441c2688edd1db60b2c10d805f0116073c97487e1262a230445f827104da0dac14385e9262e444a2f4c1cf0dfe198432e865f0bce17a42a292a10ad906be03d8081018606bc02048378e620c1a3fec6370ebd17763978304835f20dc7c881d30bba06bc08882cb0436)) (q (ReplayFast.packedGroup 6 0x239448191b712f926f604a809300da1b2c4d449b7870a1d843c6890b122646dc4ef469b931e26dc4df89bd26ea255c2df8387061a1db43c6869a9377411481881991f491a7604a808f005600640488fd12206127424c9101220a14a4209469b8ec20254049924b1206239436189c513764e3447a86190d7e272434d869d22e14e3604a80910a7a150440e89c0a6eb1db498e89c3271a15049ba85c913814e362db8095011e024492589031216228446493670aae077c30181b70baa26ec801c4a1092e400a4dfc9b7131e4aac8b989c1137e174c2e5895702da4e324dfd17313820244497932b12ae05b48438147137d4e364ab892f01b2033c04889c32713082c0f490da931f0d8c4da898f26ae25da9c3c5bf0eda4e063c693798ec23f229bac095012214f42a085a913814d0e3719342a6db131c262851d082d271604a809313894d9e04780910361271636986c9138a01b44e453658ec24baa9abd357266b4bdc99a535b8b8216d451052f7811e024c37492f6a1f34bf4950836d21f14d5e98389b0a66b1a244d05307811e024c17c9306a6671e6c15d498f931e25fa992c08f0122174c0db531d811e024499252ed8b864d1a525c4d913271bf446092e8931f0d8c4da92ab263a263c5258955132605b44cb80d9019e170c10592fc9497263c3cd92ab06c626d498e80db0052096c14380cf012a024c1348a4b24560c0c976806d0d7a1c0498bc9a10cfe269a976c9e312e243bc87cc08f01224c5c9504a4b931e4aac1b189b5263a292c1dd50ef8b5a0e143c6876113c64bbc3b685c7145640b636b8fc99ada23ca525c2690f360a1c06c80cf14964bb497785c30415292e3cd828701b2033c047809125da25c44a6820b0b9617345208a2b026a02747cc498fa5560d8c4da828714960ed44c7899304d24d5c8168fc89327036c014825b0126024484290ef21f20cd44be498fa63a0254048895512fa24b40b689970b52169c8b989930a7a17648ac898ea05b025400c80930052092403689a894974aac1b189b5263a4cd48168a4b25fa2552525c28701b6033c52591472665292e143826906da0dbc525935aa6c325840b68a20a6b7025404892ef0b521d741964a4b812a00640498029049201b44a689e3067a051c525502d850e033c04a8019012600a4048902d04d24d6c9ab8fc9049201b48fb894d12e229940f490832052057479c535b850e036c06783030f3a1b644d4502d8126024484280930122435c97e902d02b624a29abc08f01220a3c1448fcea69b09a476c5343812a023c29184c4a66b4aac1b189b5263a1e749a1895525fa09a44d4828701b6033c04a8019012600a403686d90dba0924181933513154d0e9558363136a4c749a1934712ce29649a4c26925f94d0e9558363136a4c743ce828701b6033c04a8019012600a403686d90dba09241819347268628829a3c095012217ac2d352fd81264bf49a38199033a41029a3d2fd011e024c7d081971fbd4d0e4cb8955266b023c049809102da02747e48fcf05123f32999c30307754bbe9778970a63b023c048931d264b173c10281b4a63b023c048931d264a17540db507f8b6e41fa98ec0db0052096c1c2878d050e1d8404780910dae4c74995879b0b9206c40ef92ed2666244c47988c9120a17fc92585d90ece1e92999c0950126277452990b114c94bb604a8019012600a4976532b811e02440db507f8ec2244c47988a720fd4bae9758d3ca63b023c048931ca64b0e143c68761011e02444e98d3d120a289c479931d8b5a06da513c09501261b2c36a8a26a63711e42c65173812a02442e2931aa02f405c7cb8199203123de3b988f6a2b316fc3b98147026a15ac91b8558a16309a423c90b122e543a62a08558a16342c419a9158a1cf187413484790d513f26047809301223f24873828b21d14c6e2a485a8a62f4c5c19a9017210606847da5317811e024486a902b03423f2a76cc78d012602441ba8ed926854c1e37282ba90b71b2c13483750d4a238c42d52fd811e024c0488fcd21ae068481652f98576036c06783068bd313542f452f784860af2979c68912d941ae83586a484631e341c28230944f28ac0368a26a5df05b452c44f9812a024c27c52ed80da1afc1248a718eb60cb24e5c9cb14e21b444e449cb8d8a1b2c4e552c98d1226c2950c08f01223f4e9508fd2867b1db419e52a1a542411c0ce8fe4909f215c4274fd39fa64372963c6cf12250cf619e924b0f7e24324efc09501261b2c36a89e300da277a955c02701b205627edc1a1032e3f6a855d0ab11e54a9e88985569fa740cc0d08fd2a543065c0cc8fa6a52f0b74114825ca5174c84942d27d02914a0e1109259106949d616c9252a4e7014c05c4371988230a41f48c1684631b2c13488fb259a0dc2117c22f04621d7a931c08b05864ba2929c22104b948ae08883b505fd484e16881cf2565401e24b84a1200d12be2e684af0f39480e08881d501d548062788444a3f30b5c8fc51fd850e4d228fcc2a323eb088c13e51d1876a460270bc68d0d12385a8ddc6830d0e19fc7084a258c3a1902507c055273928065078a0107d62892507c3ed07ce283a8d6c499092e3ea28d5c5b3234f1d848db838925d546961c482e523b906be0d7842ea3431b0436e848a8683044c0828fae86730ce43a28340a33f1a84022519d8516) (q (ReplayFast.packedGroup 6 0x216c66680ad14df1ec48ff4a5b82d205b49168b92948b347474689d90be21e8c38d85ef149e2934075820725cd28de0328153004e03aa513c06704ba00a407549e58b6a1e2c186816d2471201e2c78807034d06ae04e838d0355278e38489df8ef61e824eec5cf0c2d27663be87a493af1e6c0d949d38c4a19224e5c64b0c92015488e49b786360cb24d3c6f10c3e1a8a4b9c6eb01660aea4acc3f5080e00ca0d5c1ab10161572498c0530179249604a80932761244600a9307131e24444928787136224c44da4925802a4c1c4d88911124a24c634189a6924b1dd44da49118ef6005498389b1002a4cd44c7878713691fc63f88074802b00544bf48538f1213e44fa46f58ec216ec7e4469d913e22ac2b5469b826a405a23dc5bf08ef04d48a743118ee2187c8e9430f8ef6214a04dc64b0eb60ca200ac015013626d214ec6c921cd099e1338fc5092e3efa133c499093a43220d4c7770f0d026e4c780998eea1e1a042c50709ed01f63ae832a8083464c2ff4015931e4aac34d89311a7a01044ac89dd00fa005497689d8802b275c2df89df124a0e143b0878d011e0214049809102da15043cc88fb101e48fc46e890f0b1e02644e9809d08ee3f347da81a9034e099c09c8131002a244204cc4d702da275c2df89df124a0e1404780850126024406e85cd13ca296c4f1826908f63f348428ed90132026c0e6874f06220c3c35287af0dea4c3a06ec5cd268501f68b985cb13b205b40478093012243dc7e88269013a278c95689d280834aac4c7869b126234f40209173053a01f406e8293a29a294a06ec76101b6023c0498029012216d40b6830d070a1e3487b8fd1210e0a4c3cc885f06e60cd412d90f080fb1a6c49892ab131e34f4020829d061a0e143b0878d011e0244361807d0b6a05b43cc8ed91fa2421c42f828b051e0dcc87e90eb066a4a0c878407da556263c498804122e60374015801914a61a744a085710c2a2914504843f00fa051c85e8f2b08a6430234ec98f07710a768b9896b12ce172c8a6898f012a024c14e89610d3a25b4036910112e11a764db83850ec21e342d988fb11ba1a24873867f14de25c214ed3430dce4bcc4b940418d3624c469e829d144e010451b8a3b139616d434e49cb84d21b2c186838513963b6251bc3850d964e1a020c69b1262263c69e829d144e01045328a37255a288a51bca3b012a024c532806d14be023c0158019092a027480040418d3624c44c78d3d053a289c04780910082290452d8a1d013a3f444e5c16d0d3b4d1c51b40418d3624c44c78d3d053a289c1c2878d011e02442df80410d3a28ac04e8fd1268e4bba34ec76d0ec24d0c4e58fc880831a6c498898f1a7a0a7451385bf14b6010436185bf0d39010604a809301221af435f87590b521c0c0204a5b812a024c036808f0056006452d4a2792d6289c4b14a5b8dba4db2513ca270b624d1c4b34a27936e1a763b683852701162e37787a689f31b6427c429d931e1a6c4988d3d012a024c7fa85c30b9a162c134829d12ce40b44b0429d861a1d8413486cb0b5a0e143c687991db220f414e93608b171a6c498898f1a7a3fd42e685c30b5a1e6c186876d070a1d843c6858b0082289c51592ef0d39289e4c780950032024c014806d0d7e1d6c12483288b17025404989b712c6259c4b885410d7e18648e94041861a0e143c6808f0122010451592ef206101063b6876101b6025404780930052024403686bf0c3218b41318041144e1b5c04e91d31fa2162c52d868914a9289e5138a1d23a615045104ff58b5a1e6c186876d070a1d843c68095012625ac51d8ff50b8e294c2a0816d21de299403686bf14be186436a91d2a1df0c341c286cb26993fd64c7896b1446027451d8095011e00ac00c809301223fd47e8826921de01b452f900188320fb48004d3da64a34f2880c269205b11e48b8500390f2229c2ab4d3da63a26f2519c5bd1f9126f63c0857c927b1b843ce49318d3624c44c789bd146624f24dbc095012626da519d173070a1d843c6809501264c944b385af1a7a240c47289b78d961b544b8806d12d924f64c789bd0ec202540489003136e16b42db85af127a28dc69e85a70b52240451985d90a7a22ac91449b7a6ce077c1c287610f1a025404789b71192180c27a91b71206239436186d7144e17542625003931e26f44b185b7136e229c464902d220216dc04a808f0122180c2ff84f50bb2169c4b385410aae0f84260900312c140b64b185b7136e2324453876d070a1d843c691030b8e40b44b051038f36258c2db85f9012a023c4b385d70a82155c1f084c309ea180c880c1df077129b636b8a26937b0e143b0878d13be256499289d70b6e244c45388c9011e02444de81df036126f62db8095011e180c99585d50b92274c4ec85412006155a498c98f137a29b44eb917313b205b40ca85f901b2033c0489389126129b634d89bd0ec216ec1c2878d14da1b54975429d876e0274171829c94db1db42dd83850ec21e345368fc8a06302747e84a6d812a023c04986c30dae1b443658a2714da01b452085d10812131a4dec5bb0d360e143b0878d137a40c43b6924b1206239436186d10d961b54536ca6d09f229aa818c9df20fe04d44984a6f812a024c53786d90d7e18b44d34a6f812a024c53789bf8c5a1c4436049bd8b760e143b0878d137a) (ReplayFast.packedGroup 6 0x18c9d5d18b1efe115c7c44a3194623dca7c7c79d01c6034425c8f8f0a69087e10f806500c611349828f2ea74f01940318f2f08963cd28c5c45123154e96032806327471134797506f88b641ba9cfc33511f94e6e30a8f50a71b11748d1506f80d21ee422a906e9e231b844e947b9843e4e3422a806300ca4c14788450f8f72143a9c6c06900c64e3483b845d1e394e5e13491b0a71b11249cb860f27194e5e22480e301a214cc258938d89661e72982c569132129462b48a4d0d1e294295cc21b2435493e16592b88967038c06884b313fa14d2874c1cb26a141e62e684129f1f005c8988f238dca1e72787cf8f093a3c3a533c5b121d129860128017082e1b9c209446d804a005c20b846d082528c62268f708d3b0cd48cd421f80d2018c10f8f1d0d3a117483b469d843e493c03490790892038c068860906ae299c29c868713c2298210fc45500c63c8c2248a3100c61a7210ec21f043a1ed234ec6090d3a3c820a5c885255e483495980090295493e2fc8a38a49b230437e52398c4a192a8cec65b1345462e2268f82a1c3222c411467985a24d4233ac6790ea619d27ebc0df01a208427a3c1bf1f2d3ce622d845523153cb622e8f728fd706843f54f139e2643840ce8fe89e2706840cb8fd69dfb4a440a44ec380d2019484d8ec182ba412a523c4870d7128e62248a3186ae16024a2c68d08122512502c6eb016613224fec025002e1b8c370841493c31dec92749db81c6009449a447d879211f24eac5c50f3927464e78f151df2066478949cf939e3bfc0ce8f38939f06840cb8efc8fd702843f5813c926b1b8c36c848c90f315943ce47ad80d2018c2288f728d3b01a403184511e390d5e49593050d3a1eb40a383570aea27421abc69d12561eb40a3887902ba057c91c84f500d2018c2bd847307c224d44e7835713a9273e29f855b11422314458493586ae276a458c5b70bfd1eb643c892b0d3a05740af9305247213d40348063140a291c2ba847314620f842db85ff249a157a34ec879260a037c9ba80d11256084491c84f500d2018c4e787ad126a05842ba847314720f844fe87730a7e1a742ad47ad81f601a403380652136423c267865b0f5a10ac458824e8857004c002842a939f48e443c80fb260a037c9ba80d112560844034806700ca273c84d908f099e196c3d6825311630b4484b4879a60a037c9ba80d11256084491c84f500d2019403189e11e4a1dd449a89fd0aea11cc51c83e10a7e273c032806300d23cc40338f270cb63b0476183310ee646742b586771162186443c83331e59278606f937501a224ac108806700c627840a389fd1e7e0cd47a349e181be4dd40688211271a1dd403180691e96019c79f865b00ca278433b875b06b644724f0c35713c14e369ba892b139f0d5c4e75305a6ea24ac9829238a71301a4032806308a23cc2982c0df01a20844982845d00d2018c2288f4aa70f1b8432449d186ae2742822c06500c641129c0c6cd008146764f08a3d14c229242db853f028e46721b0c77906c21e1a9bac36301314db6374879ca6cf0d8c3c35363a60a24aa1abc77906be0d5a9b0d32905d54d362e892aca08b407c8228f1900ca018c84ac15b1e554116032901f00c63d1280fd04502be058480f5045a08a057484a534784aa1fcc0a7496fa3ae25ba9a1cf3502b63c8299ac0e301a214cc7a89248a18305748604f5181c6034429c86e30a653cde03280631e6e3d440ad8f22a60b26640f88980a1fb0d8c1084a0b8d8e474a4e7c9db03e2273a4fcd0fd245124d6505893503e227e2812c15f02c24092979c45b227d27f652381f113f9493e03480670e1219e291cc09924720d8c92752efa206105a975c4b10f394a0e4a491031289493e06f80d1042201a4031892b133226144c081f10c02233443a924f1e9e11548a1524f9332260449581f101be034410880e30a7214cc371835f12f2475c4a9838b075a4f244a9892b00ce01944c68135207e0cd480c5239813215d449589911332263429f8363130207c430088c7115e48a41af8978a46f0a8c17f51cd8b921e7251cc93b147207c44fd519d8ad648dc2ab5171929224d4213893ea23b24ac4c8814712f1441688a832886af019c032831506ad440e03480672203189433b50fd9156230a87bc7c9110a114c217800700e543c635a86b70ce10d660e08358a1df1eb412750eba49e0eb2873c285217b0c741bd5087842e40c6169824ea05b4c1444c5001809e4d8a7fac4f108813ed607380d704213b661e7848a9d231df43d14e338b3a064a402d26104b5027e1b6828b013e05c4001800f1c65027e402928d262a1f541358005013d3a362c481769d03073c16a83a09c670b0c8ce4dad838a047c0a74d65820a06b405a4d3d87ba1d7a666c2cb04a9296e093815891df072c0a742e7811a1a8410d921b049e23bc41582e710d61be2527c4ed0d620f7424640ad8ed61d9c0568e81148b17ac3d2474583fa27723a0c8f911c61a8a056c76b0e821d0c3b387450eda1da45228dad1d1a293c5268d1d0ec21e943d185d90be217bc377871b0e2203ac52d8d65063a3a442c28a4f149a0de41bd826502d202b471991c5239a29be47188b8815b03ac2928ccd04fe02b43758a6e999b00b412b8b9382a60d6a52dce91070647547198b930dd6333452d885a97271494748858514b6))))) (q (q (q (ReplayFast.packedGroup 6 0x1b7431984850d711ee6088820904220bfc18384b38b9e3c8a236c2d904b9113e16381010e5647a2182c0530169087e041926901ae007c21f41f78cc240c209ec06500c607dc09e8449043e1154792830511cd087e09e845503be11b40fb813d043e112407180d100ca018c012801709663bec0d0893f0a66113c79a84130f7215940dc493f843e07dc032806309663bec0d081df08da04f422485dd0f723cd47a8879d09624e8a2eec5d5037112ce03181f700ca04f425984511e6912ce0318065089217749d1446d827a115423681f7027a20dc22484b3274911b6032806303ee11b4473d3891e69113e03293a7089e114c864469d8c0a1e72226c5d10acd07de236821f027a1a740fb815b0892018c8c5830511cd07de09e8449089a07dc2c0444d8d3a04f4031918b127e18242b4844d1f0924ee37391c68fab16c42a085568d3b1f5434e813d043e250c49d815d089225244a28063129e27f42598f4f0b02182c5288f94929f057422488791293009400b8417082629844a491030f0a15fa4a4c06700c6252432d8f61060a3cfa4a4ca3d026a25ba4a2c573260a0d5a49dc13d127625142b981f6928b1a7449d8785089204f40128017129124ee224893a928711244a185f90b02250c2fc821f02b604f40fbc1f706ad250e10f815b0d3a04f42248025002e250c4a287850ae625269779170928b112410f815b127725442bf8945027a11240128017082a45c43bd9102902700fc4094937a326180a32fc6090cbd249e2cf818c91cf11347a4487391ce1bf240bc8770df91f4e1d986030f5b2324439469d843e1f4c8228063027a112403287ad1e56113c22990bb0d3a43023d6c21f0fa605743d68a308fd74dd42c047ad80c61f4c10f815d089241143d6869d81c6034434e47d588a204f23e9c06308da1f4c3d6c7ad1eed1f4e031846d00ce3d6409e844901c603443e9853913c246723e9c06300ca11b4795813d127e15a43048f788bbb12cc07180d1096a14cc2ee879c88db115409e41f78ad224fa09ec06908da07dc79c846d00d207dc09e844901c6034422e91910d3b12cc30a92eb0a6507de224821f08da04f418281f70d3a057434e806900ce11748b2918723360b1407c90e88d3b01a4032869c8fa30b941c483b2860b038c06f80d12736185410591d70a6507de0fb83b5089201a49cd83050d5f116c9c6430581c20344012801713fa0c1437586e9082907de1da92e51fad04f6236813d0d5e07dc034844901c6034422e9143127614ca0fbc06903ed1abe0348fe901de019484d806722363b0c89a81cb0cf107de22e845b228612d489d413d8d5e1f440fb813c8d3b1174866413d88da087c0b0844900d2019c03287d322ca43348c393a9058a248c09e41f78fa607dc3e886af08da087c034806700ca4594866811b0faa0e8c34e93008fab019403490cd0236058407b8039089203840688025002e0bfc8a9845b234601c420987c50aaa4dea0fbc7d108da087c0b08926827b06fc08d816101ee00e402c87c30f8a1f2494888cb24f2205c47f813d03ee15542fc85df06ae15e23e8c6af08da087c0b080f701be0344034806700ca008400b81950342065c3e99165219a404488681bf016a062c14383670fa24bd4152915722f24cb410b82cb22f91f460328069219a019c8b287d126a2466a3e9c45d08d91f4603482c505a246023dcc7b912d11abe3e981bf00ca01a40e190cf08da087c304806500d2058407b80390892038c0688533092a116c8628071096a1f147e087d10d5d1f4e236821f02c200e422480e301a224dc2998f51092a1f543f5879d0962116c034806520164314357811b0fa6465494d80c08fd7038c06884491ea246a429947d581c60344224853308da01a410f80670faa3fc425a845b22c11f56032806900ce42a408d80e301a214cc24a8f5102c203dc01c81a10d5e1fac3e987d50aaa4a6c40b88ff03ee15e41ab85db0f3a4cd42ea8964926f24dc224893b8c1e3e3a49bc46d043e05840fa892701be06540108069043e11b449b8f13031a170c0d084490f3a12cc22d900a926f06540688017016e17342248f8e88db11b44c847b98bf628e2357c1a101e202822eec025002e172c83c446d80c601a44a48f890f72087c0328f311ee61124012801708da051c0ad81451e9618443058f8b0f3a177437586e9082a4ec22eec4d100ce01a40318f5d01c2034449b86af058a0b441698f6d23a217747c646af8d5e019c03480631eba038402c80230fc24acc43392d5235e3da413e827f06ce1ab47c68e811ef51abe070806900c6008c045808d1ed23e1c357827e926f0384068806900c6005c07a81011e163db405c86e3076a0c12236c9490f7211b42e5857300c601a44a48f8908921e7449d89370a0a253c4fe89db1efe125c7c3493b92a21b8c347894e88db112449d85cd08da4ec2409c1a1102525263dc806300d20194798821f0c2a3d2c0ad806300d23dcc4a489510f0a15cc49d8523129e1a143459282927724ec224806900c6009400b893708260f9c7bf49498d0e1a3c4a489e1129d41be3248f1d8eb2159a3dcc06300d2087c7b9806300d20194798844901be03442c083570f723e2478e90fd1e953c760ad85fb12851ee62bd80e301a214cc7a893c8843f01a403187b920de087c78e4a3180d2018c51853b180d2) (ReplayFast.packedGroup 6 0x508e089925c86a342f40bd815306a15086247941f89d613b4975541d8c3e1bc4352541b82d20deaa0cc3790776505e16b81070605505605c81b8a8270dec1be809306455046048809306f9503e1918033281b05fc1bd53ffa17a05fc85e93ff02f6054aa05c0d70bed0c8e19183250065502610881b4a46b0df41bd80930eae48d28d4d1a90f49501e0d981b7020a0842a02c78b0f123a92690c78b0f1234827bec90d1ef946568ca84c6a8070b5c13f5235a46a0df4a00c2df0f454ffe18e877d27b20d6a9fec5f709e61e8a9fdc0e90bed4fe61bc882d0ebd4fde47d923f238902162dc8084a7eb0f3c24653f3864618ac3af4cb999721b2436586c519754fc628385031bfd339667286cb0d8a33a29f7d3ef0d921b2c65e53ef99ce1b5c72b53ed84020eea9f5c25727d319dc339915f89e210fa5c9c6e722bd1de63bc831d06f20dec414817b02fe2e4a9d2c78b27494a4e472886f07653956949847299cb3afc3688ce6997332e472a86d719c922de45b88af245132e636786d119714f9e45788b6a7cb4f94344868f1c1d4f96759868d1c3540468088f72a7c74f8c36886cd19b14f8e75986d519c942ee2dd90baa7c34f842d985af1c8d4f8674b85b91c7d4f7e3bf93dd8c621d7a9edd3db1d2e16d45d253db8b5e16ec5cd53d990520de29ebc6e327914f564f18e04a7a74f4c5c085b917494f4e2e085bb1c8d390672085b90b762de29e8c5c11625390672085c117394f3e2e2854900aa159a9e6c6e10e694f2e36486c71c4d4f1e2a28cbea1fb1b9487e4b85a78e16bc2da8b84a78f397c2dd8b82a78b0c741c053c38daa23929ddc5b127754efe2a093bd8a7e3a0a5cbc5bf172d49762ea925ca7770fb489a53b98b6216f471b53b787da0fac6eb48939126123a9d9c6d327630fb49534b978b6216dc5cb539b89c24e6a9d4c055082d4e9e0b4826506fd4e962a092a6a7470e244894e358b6216f42db8e34a737148c247538f86160dfa9c6c5691f614e261328914a6f7236444350cb830e4e3c2d246f58d961bd2206c6510c961034865530da61a1cf2953c765254d4d462918616a66b22a43fd8162a617148c39a52ef8a3e1cd2975c7750f411d063778740a57b014405e4f858b923e1269ec3db1a79484e3639212912703a406b8892a56f14a439a5283919e2dd293cc2e309ea1cf292dd25b0daa1b4c65c525b99b21b5c72552138d961b2465a489385fe46ea14fc83b053d129e04e89131126129a8f4d1e924262dc42dc8b84a42716ec2e08e24a3d316f42db85bf16ed478602880b6a3a307b427d51bb89c213b439c51a98eae0dea8d1c4e1091943de36490f6a227444c2af51a187aa13a42464f739ee61e928cec7890c3a1b1c3a0519b87b604ac9048492a3331a1c6374af383da079c579433d828e0cf28cac49309c21322864d0c916a92a0e0f68a82a3271a243458e1c881717442058566a31707b41c78202a30f21741ba4fc98ed63f228c0c2d705091eb63d683b2a2fb238c48a45218a4203aa8bcd30b249524563638914a2e30f7424950678baa240c48588a11192419a469c8a711a5458627682df22c119ee3bd867aa2c30a140188492a2bf0ffc4e9515986aa075c091818ca277189489d50f78c3e43da8abc115060d44ee3bb8670a26b150448792410aad44368fb8472918748fc46150ff826a1e0a470c8b311c21aa2101c203236d43f617c87388e9f1d3c1ba50f78f1243fa877c1ed126d43a63628eb6a19307a456450c585be1cea501c13d140543063b18fe8a17707b40d24d6d8ed635b283cc2df0e6d40c611482dd050940463d387a50ef638ca805c4650ce93fc63ba87a49fd31e24363861d21fd204e75f86cd1d6906ae2df81aa900f16d4403409f858e027a1cec1c7073904860e3812081e303c44094fd781f643da42dc38510b53f06080915e9f2b017c909441f839a107a3e7c2cd0f9d030e26e80c28a030b442804e8d81f647825bac6c716e92c9e3b58b26928b0e1c4a241c983923a3270bc67f1c2d3e3e29f91589f1b1b8c95b426b859a09aa490c0ff1241247e07e891e9237135448d4917859e245a2d3c5c90b4d249e0ec8926940b17545024a258d8e28924d3c6c5134d3e2e17091988cb3075432c4f758dc23dd24b2c1d912c9271636b89c490a71e34429411d83b20472416c6b310591f6e16e87da9f13123c2468549079e159a7c3c6610855169e0c185a69f0b060c2d2875d06fd3dfe06a80d704fe00c42464f7b89e60b7c0754f7989de200a7b9c75706f11ef63de91bc9edb08144ee4f598442096a1a9c31d06a53d4616c82609107220c000800d035d3ce631386db0c953cd68d086ba9e57057c33c4f0b81f210aa77dd27d00e53b0e18b837a8177042405d4eb185124af2719c4ed05be1ad438e442b885643ba666c21b199934de69b8383070e2d4270cc8a10ab12c962d88b2496eb0fb45124b2996522dd436786cd1c952dd65948eb30da63952594c6c50d921b1c7264b278a7e15b2592c5bf0b7a2dd2518c68b1461298634586850d1e3ac2528c77f0c4a19c251ecc270d06308251ccc1f14631a3c63a49fd87da0fac60a496f8cfa1a2c3448e1892d3384c8dd8e0c92cb04ac7194951964a2ca41f68b26929f088c12449498a9216924a2c5b524b5250e3188032905308a4414493f8092115c31f83ee91cf)) (q (ReplayFast.packedGroup 6 0x1dd48e249c782f60dea1f5c3eb1bb51ed61f693708b231c3c3d1413fa8ee50942e7813f0b22081491a83bb02f60de416b827f00461e74376872f24621de62f787a68b2304fc9098fe90b221dd43bc94db13f63fa43ba94050ef61d9c3b189c70f6a44d461c47b59b4e38bc73b838908f24fdc47d81690f691de63ba9405283e5304732942f1d05164609f89ff0b221de44fdccc7296e339a3bcc9ff027e1644a6d878b24261de44e3ce7b1b92395c1c493b08ef327fc09f859129b6484ca3b94250ec6173c3bc91351b3628b49d1879d06f622ec376816902f6286a3bcd4db1b4e38bc1c494d106f51646a3b85cf0f3a1bb42bb877906f645740bd8169284a164467189fb138e3224665852f0ee62abc2ec94a293f710443bc8fe9284227ec89a8bb893f7321465f8ca119660fa423c8aa9028e431a2c8c37b02f605a4a12859113f615042a28e5a93f751dc2e7879d0dda15dc3bc878b242627ec9db92a70712303a4fdce5b147e345429787730bb2528c5744591a42627ec2a085451b3a38841c4859093f751dc2e7879d0dda15dc1bd817b02d21de43c59213284a1d8c4fd913518020e249d192a71176280450dc58f0bb214ba4fdca1f0bb214bc50d89fb07124fda50fc58f11764e8c6778d9d0ee63d340a38ac693ff04fc9098fe913fe5304a028e651d0650bc71f49ff9fd22efc9098fe915de295c50f8a3513fe290c3c494ae95df0dec0bd94770b9e1e7437694250a5e17647f48aef1a4239fc29f8e629a433fa49098c07071230f429f92f11c612bbea3b85770ef2484c7f487631b661e4c39f8789286a348471d8e7f15de22b49134db3a4263fa49e38db31cc64edc1c492a6a78f3fa4603838924263fa461e92f1254e4dc61f58dd08a5f173c29787a099c715049e349dd8ee64dc209fd4d728ee4ed409f82052832177209fd4d50eea536c3bd8775276a338c1bd816928ee1dec3ba91d70d864ed43c5876306f2099409f8ebf1b964e8c1c488bb11f2163c47185d90b16525a09fc78b0ec653641c482e511ca23ec437923f0766163c0ef85d90f4e277416f813ea9b715042a28e5c99c733a433e8ce2a9ab51dc7f4940d284a5352a6cc67d1b89535e24a8fe928ee5034a12941f29ab0deca0094d3a7f21e8aa5ac27f06f1507e3ba8ea18ef652d433e8ea0a38b05ec7f4942528ee4e9c19682250492007c02a91c5283e124aa00c17b0eaa154c01283d107b64714a008378a38b173c28a84c1035a02ac4ee85ef01d51456292851501d529be53791c4a9a305a49fb54cf8ec23f22a3bc31728ed533639592c4a7ef1e242d993f6928718bc4a1538b8dc60ff49c554cba7be00caa64c3f70acd531e02a841500620922a62c5b7187951de196837b030605eca3b54a78a8a529aa3bd4772987088c1bc54c19b6e0e2466954bfa7fe0d921a8c317281a0d42a5ec6d50d8e339a1a8d15506ba20a41a854bba47e23aa978d2f1250552e637787a2a96f44d465e54b59d4e4ed471f54b38d1239e2a58c67f18cd4a0e3b18789250552be1c4942ea95b1a2468e54a78ee6051ca5354ab86ca0caaa54c7732945529e2ed8f4ca94b0d9490554a3828e3d329f3c70f24624f669f680ea96eb0fb41f58dd891a7234c5ba4f4da7ce163a252cf4d09490d4e18e93d906a552867f8948f0bed527e05885dca93b16c462c549b915a15aaa4cc507126d4f8e9f186c50d961b1c66d54978c3a1a92a4ac5b70b5e377a751c78b0f123a8a74cc78b0f123a62a49c68b176d524608581b8a91f49142798ff0a91b17dc7f853e7a7ce15aa6d8c4eb0bed33466d8838919a1522e2768d3d092514862898520921f243ca44ca6f0d454afe03492bea90f00c42a953a7a48a0b7c7995283a50623ca9c4cc2d1fd3060c1bd45918ec611e43c588fb1fd24e9c2c8513588f20fb43ea9135114a05a4471938906fd52161e88414a85f0fb4a17525b915623ea909d21324b522de2a285db116e20baa41c73d243211caa40cf1f2759164691f88dd0b2151fe1708804a8fb060c761547b8b7a30ba9d1c7890d964e8a76dc76b1db551e60738532a8ef3ccca38827ea8eb1b2c5dc54738dde1764975547181d20b7ca37c5f70f4d51b69ba8c7e93f327e42fe546b8ef61e8aa34c2e51805519e1328f32a8cb1384247546382d23b0aa30c35f24b1517e91f858ea8bb07c4020545b87124752a2cc2470659515e2ec8ff0a8ab50e402981b6a8a715142ed92288b2311e48e285910e9a176435186ef25d551461f392a6880f101c3264e458b7a3912a27c2e5181151361108676a89708cc150544989d61232a23c4f50bb217f2a22c70d0a361cd2a21c223280521ee3d5887b07dd4e3e312864c8f6b187c87b87b504ca4e3aa20c6e1247138d637086509c4b38d4712543f9122155aa1ec54108f20f9c2818557094a224644888a4a87717644f152218bb21e92715d2212495331671586d70d923312715ce2b0d9632ca475c54111d550e60d981b7020a02e272fc5412389104e00e8031082538ee45088e50f161d243c48e3b0aad389671285b90b5e388a712ce250b66397a8bac62522e950de6218687182d38ee71d83e71bf9281e09e8a06a86b1e2c3c48e62a8671db43b48d12a86316dc2d88e96a85f14fc95351358b6244d2a16c68f154150ae1918378a85316bc73254278a4e1312a12c09106f5) (q (ReplayFast.packedGroup 6 0x548604580891f9949be164926f1f81547e01784148fc73e9c7cb8f991f3e1f8c7d052ff837e4bfc0a4551d85860bb22a1c10f0a85546e36f89feaa3308a416e825aaa2f3d64026951581aa47daa89c10d05b20c1aa88d40703a606ca9b8c12326e1543e0858210aa1b055c41280d3003601faa85c4e907aa4eb2a84c657210e20ac46d8692aa0f21b42189505801a004c90d54d78db6535aa81c4df0dfd540637282b8a9ff121c40e54fd8b8617ac2d254fb85c20982a7cc5bf26f14d8607c936100e944462ed9110a9ef1c2433854f5899a1432a79c5bb008153c609a855e87bb1d642d285a907ba512293cc8a9114221d446283b324f2180aa77c4eb091546ee31686728e0b46ec38286b8a9db0d7492c4ef386ba3bca913c2f90775217602a92268b1f21742c754eba8ae0102a74c78d03d20e1c49b48918b7a23b4448921e9e170b1478554e78d9e30d2a72c6c50d9230da9b5c10126d54cee02d933aa9c73b0c39782df0d6a13b48b082850062492424654e1a4c2097aa6fc497127d53761ea9217231218b49d654db81260b7407554d989aa0f24217407b88be01ea997c1cd265d40760b0815f2039535e31386baa1431c0c39b50518e061aea4a4c5c51291409e07c80749f2718b47c94f3780ca3cdc850905102be409a850c15d02c24282a6ac7571fd1534e0b6882ea9a33c8ca3b46ab81c60384355871ca92f0c2415986e3060550d6201938686770c341c7833aa83f1b9417c8736a78701a403380650efe50d43ad835a9f271b7c7c953bd89ea11ca9cdc40313a51ec624786e327361ec29c5c66d1c4142ee1c590ba9f830b247e047cf838e1f3a9c0c5c927794a5636c941e8a4b1b1c2924a438b92290a938c6c7292d2e5e2e8938a970b2e5c5c251618d6a458287dc6e721f52ba62e48ae8a2ef1ba48bb43118f120c422c3c78b0b0d178e02e85e29faf0b549384a4b8ec64e0247fc08d14951a9e02e9294846b070411a44c38f121a9a0a5c05d02951306261879b098106be0af8fd708a6483447f8011000606ba17bc76327850bc617b82f101d552b62e194aca987079c4054fef8b9a3fbaa60c77b0e361e8aa5fc1510f4d408e08992dc928b1c34811480b8b6a150409a855910162512a5bc3b724070b6c90154b38f460b6c97054af840e0eeaa56c5eb0c2d52a60f685bb0bfd528e0279268a80302440479400898f023c04a84c6a8f3024404a85a89913024404780cf01b232226c9c7550eae04b2081c1030171364631483fb0c9103ce6c88d930b7a367a04fc0f3013d4e962d893a49e5305840ad8f28a8bf19ac3af543d840a07d2a1ac77f0ced398e2078e62a85f16e4a6753b78a9215340c951778c5608f4325513583a2064a84ac2472269407e18a91768e0f1c1c9db87389e8b09a414d4d918b6216cc6c84f19a03e3d1484a8f18a84b0fec2a58566a83f1c0435d5419a5e21ceaa06d40d1cda16e4717540d8b6e16f472354098dae140c2dc8936a803033c06c9408a44f025491353ff8dc2192a9fbc5b70c054f1e06780db05fd4ef60c081b695d3060457452f181d24bc29dbc2d705b61aea9d8c2d704f94e8e0699478a6e3075c0a94cbf863632fa940c0e525014bc606b82fea487088c1415241862e0caa913c3cf006547fe17c82bea38b0f6c2454cb38b9215440c08cb322c751242d44cb38b9232cc2d2848d030248228add4db277a399289ace7f0655395e3bf8e570ebd3d3673f875e9e5b0b4499346a591ba1a9275ec1270ebd3a862288f2c9d071afc383827c9cff0c6418d80329cc70fec6d44e57863e395a72dc05322b5395e19080329c7713942994e31827a2612710c2e104b90b9e16982e69b931d0c2ab4ccb9996501a6d9c32f065a0c541b24da9936e0cb418c80329a431b24a1e4d15871e0e0c1014cef84860afa441c0611105339e2e4817d0b51332e0ea81b2997f064c0d84cb38b92168a644c2110361321610d812095df07f407580a903e92ba62a885a494671d845194ac78a124fc46e84481a3fe1ec42409204955f15042d88a0695533bc47994a43830616a2396c72d0f4128b61e684428a4b1874351413fa8ee173c18b832d027e08140dc8051298609221a8c6811d790bd63468689184904fe09f8317065651dc2b994be827f290c17a852528ee290c09f85cf0f3a1bb418b8fe906a252ca17ad477040a173c17a8757145a1e72292c31714860bd42924a358a7e312a17ad477263a08142e789c706f20eec17a916304fe3db401192428a4b3fa452194770b9e1e7409f86ed15520d461a8940d28ee4c7410285cf246a50041bc83bb29a60b5c3bd827f146a506418180311206035c29288a1092613041f0867f0faa3172554c35117aa46dc48188df281a1b1ca3b931d246a50041bc94d304ca1deca4b8c470de2310a521c317148604fa52bc3650651290e9ff8781295528fe2a0853f1b5128d6925876b0eda52b209fc317027d0fae1f683ea945b0eec39787a2943f17ac8694a1b8dda1e72503d45f11f5280e2d8853f295205a40d949ff8b9e1e724fdd2410b1d04fe09f89fb13fd280650085b10b6638ba500ce650b7a38fa4ffcfe913fe16c42d98c2893ff30f42de8c2c93f704fc4fd89ff0b6253543bd93b51cee19f473e49ff892a3fa475094d493f73fa4a3b940d284a0deca0089fb0aee281c2d88a0293f7) (ReplayFast.packedGroup 6 0x25761c5838316791eb60f887ad0bfd256e1c4838b1645255e027807e92ab0434041494d8b7e1704714494b8ed628ca4a3c5b9293125063018d6d118d24e63ac875529ed214e283860281bb25f47ee80dd0c724bdc429492f870a09a417292e290a7023c04881b112aa25dc9a48a62898f1b9c26340dd81ba4b244d0469f922620340d243618a820a4e09a855881bb3f740478091036203741b091730f024bb42be41a1a36e48f48d840dd9fba258c06e81a10526504434f892f12ee214c4b3895b12da25844b88269070a11e4860492fa60e260a429c9472822214c1b08761138a23e44718977131624bc52a89f3098629aa497c99713520a744bf469f81ba06841499411131625547ee80950122265c4d4897f125a05b40f3847921c5130e134869e8527024c86d8a6c83430684370957b01ba3f744b183610ec20254049941125ee0a4c497892912b625844b8895704d211e41c29125126625ac0f884c312ba1bbc7488f0692671b848a6492fa8223f7404a809112662ee44e4892f137211e40b690e303d245344e14933a8223f7404a808f1272250404e894b126627d423c8feb03d245344f8494b9fba023c048816d04d23f1c4a681e9229a297a4a0c9ed04d228aa49cd4110126024434f89ed127205b486b81e9229a288a34fc095011e024c048809d1fee3f3423c816d13e90a4ea08808f012625044b38a21138202744f78fdf03d20a4a0d0d57b1fba504497b81a112ce27044f792fc83433f7406e80192822033c04a8093034224a44ad896112e2255c23c826920b644940b091f71ed50686a088fdd011e024497e81a112961a7c5208a2b13ea272409a809d02da3e6234fd4111ece11e45dc40dd812a023c34f86e3098a174406e89bd06c1251ea08838b071a0e1c4f4935713711a7e1b087810a3e1a7c504868d143a295234fc51f130e0d8406e851f133613d4a088fdd12c61e043b0809501260244343868d143a25b453489f3128e436ca74816d03d229ac871869f21ad287637180dd098e160a4b1c08f0b5a258c52981b912ce16cc2d78a6492c7023c04891730362258c2df85c10b76287406e8a3a92c7258c2de85b714cb258406e896a94a716ec2da935b01ba294a531c9a92af6268252fc36101262994abd90db14be19fc531494b86c2024c4a0893908f22534abd894a83430254047809125b240e487181a11fb1252e4a390db0cfe252a81cc095011e024496c9038898f174420484c694db4c5c1b049c594da27145dc54898c7a4de27eed48901b2033c1088fdd04115226a768f06a6af4d5c1b052c9a5920d82a15c5d913b14bbe23c86c929121632966c6e325dd4a8616686a6a33b0d8c0d449258dbe24927a2c763233920e63ab875b0ce11a967a282690d4a20e246dc0370d2e54f446d87cca34b1b448d249b5a59a46c2357c4550d5d0d861b089b4a527079c86cd0431fc2067486c4361a8c20d844bed41112fd0d861b0902b12aa25f44c1838f254203640678208a057023c04881b101b2033c1088fdd8b9e4caa1b0c3611e0d29662dd83870f1a07b494949ef93de09a452c4f6784d227bc23c89ec9eab06747ee4f1389aa0f247b34f07a8222442782cf1320553c067828f551e020a247834f5585160a3c7aa50ef8b7643ba958cf9d0c7e3ea27b3c06101ea4ac27a9d2af08613c167828f53052a3d9a9eec77b0c5a557a206c6e7081943ee37386489e3b17442048f1d21f540763c486c90b8223926b3c77b27b92076017854f103a40742d14d5b971a16dc5d24b878b7616dc5c34b43968616d42d88b4096872d0c2df8d5a968b2d146b385bb16852d162da85af1689504ea0982752855504e0198189282555ee049809500d908f6315823d21f555e63c486c526f155de3cd8734aaeb167c8fd5573a1fa51da9ecc2f127b155c63e18070896b12d43f3556f8a5a1cf2937c10124dd55b63819244aad753ec7a88736a96f0d8ca5b556983aa07448d454b7a91e3fc4a5b924486ef0ddc08e93f8a96f52dc1dc55678e221aeaab2c38f0f1a0e0c8ee556387b6166c2494f45870a3d12ab0c27506fd557e3888670a67b007499e555d8dd2090c91c555b8dd2192a901c4f32405556638892ea8b4f121c2d3555783b20deaaaac77b0e2219caaa9c4190ae21052aa7c05b2a9d554607c80fd02023d3aaa7c05d00c23cc2aa6c0f90e565472994d3292659040e2e185cf0319012e0258102aa8b014489852958a8a4c6a493c6df04ee0df41bc875b0252249c35f50db8c5a4a527e8d54521b63f42aa5c6e70ca155262e98566aa8f024c16f9022aa8b06847e84fcb8342065c7e5554385a2094aaa0c2c52a7f196ca8347ed8cb60b443f64f8789ba3e1a32ec3b50cb954f60778074aa771c7427987a4aa730b7c142553789c61112971d1b1071e4b8a7eacfd5033a065c7f34fd59faa068486f502ba0563eaa7f1cfe31f3d40de00f807ea06b40d40cc9048a057412c0cc90369fc740ac0cc903e9fa33f8c0cb8fd0a1b7067486d5535aa6631d4640867d18f554cea998c730d0631baa99c67f0d1231e2a98c03b00e554be130825d06924982a96c22f04f954ae2758ed8a6534ca4174508983824222a94c3c909aa10c2a93c6d10d9a32a2a92c0d301ce14d29fac4e127e9548e00d951e86e70c341b9501d83b2062a794c1db02ad3c5e80e8f291e2d)))) (q (q (ReplayFast.packedGroup 6 0x49340dd8ef9011208b47d5865509ba4cc2116c1df028205a40ee8089249a039c3778ef9247a00c4116822104523e749d6866f23be498426c8f351f5948f608f924d01ca3be493d84d309b23ebc7d6923d07aa06ec07380e51df23d64198928b1f52117c21f527b823e02240dd80e50fbd493616a8fa6a47b3e7401d828d23c70cc412d51bb81f64cea79ac59b1e6a558a853c4f12759206e1678fb305863e8c40d90a69f7303747d38881858e0b547d18fb3022a139c9aa45e5aa323e821f7c10d05b209748fb877f1f2e05547cd90c1003e00d4026804f25623e9c2a18fa91f5e115c0aa8f9b01fe0174086808308d23eac26783c11f72220444292af10fa22fc7ec83ef1f4212544f790f1289212447d885850bf615a42f2518f84b600b4412446788ce40dc8f1517b88ce3eba5bccf9d256254220aac10b0a86020c9bb8faf08d23e747d5815516f145ae224845b08820f347d451258ca60b747d082d91f460b847d9805d0582498c46087230df9264e16e8fa101160b647d182e11f660174160810109a61c944c950ef86da05da007c1cb00ba0cd486b92b325324b540078254a1af002400593469b5b09543f98dac85cf1364173481b811619b47d5806101da035c06980d5019e206c77c810f021640547d78f9b1f46133c39582c305124304962481b843208cc3368fab0ca603b406b803b08aa01d42f487c30f8a1f2c7d692db21ae206c4238fa305860a24136823705d61a64958872b079e3ebc254848ca1af04547d790d7099e134c7d5866d1f65435e0888f9b01da022c86b90e3859a3e9a75ec1251d79435e02d88cb218307047d350a7822a3ebc86080ed021a3be40888f9b214e3e7c06a90e31f56435c12e50e382223e6c0868ef902be06fc02d81151f5e03b4229953125a23f647d350d78062035c9d650c1899a133c85fcfad2a163eaa853c15f037e429633c8fa6a0f7057c7b3505b8ad23d9a81cc4651f5d40b634c8284a02b018c08680ea9fbf0d9c7eec19503153f6604582cd25653f4606280c9099e133426884d31f563eb47d88fb3012a542c90188731f4520561ea88149f9b0f448bd4fc780ce4cb40388f9d006a088401e803307a23ea27e0cfa51f7b0d1c7cb4fb9886245ac329865b1f663e7c710801d23ed3dae2258fa9009e11249344f6782b23e5a6b4c22104560cb2570c01d006211a421f80d700fd24fe1da8fa48d23174c8854155878235a426780dd0d22055431f8fa302021cac3dc865b1f3e0b8449f842f15c213b47d689a1214e537a570c10b00c640540758f9703aa4e3249fc63f00920f04440887d29be24fc7d6849511121f3444388d91ad23c1c77c869102aa13b47d1872b15c21a4a783c0fb00e92b8632a8fb30cb63e7c170806711121f3495780dd099e0184080834b15c23be408580eb03764acc534c2c71f4d1ee6534843082ab3e940aa8fa924323e74024869100c603749018fb105b60f040858d69099e01841da83070f7207440e98f991f2e022408f8569085e220443e87af29be08647d694e31f411a460aa8fa9078235a47d980c30caa45ac3908fa3110e486446c92b10d221e047d283b51b6538de080872b0a2135a6229844b1df22de60aa8fa88b330b7c27686b51c66123424780310b323c8c13f4ae18ca602247cc808d1f5a022c7d080c30cb63ecc7cf84ed0d6a38cc24788290b323c8a536c28905d529ae1a38fa494d34dec3494a659eb23e72531c44908a2296a52fc4eb2ac5296e3db8faa88c70f241e18fab1f52118c4ab4a5581164ae2529c10105a6114c7c34a4189524fd251dc1d51f6128ae3918657058a1bda4cdc6570fe2266a40bcfaf0ca60b143f89359099e134c2688fab1f663ec44398f9b1f4e4e7c7cb81db102e1eda3f8c00100161fc2439c65303aa13bc034866d1f3e0b1406e871b084a03ac7d7810b1df2117446b8fad10e61eda46bc08d099a4d62439cfaf02163be422e866d1f3e194c0ea8fa7102e3e5c7bc83351f52550c93d834a902f10e406e86630ca601a440b83312a864a243e18075006a054c0938e56902f056452d81250841079694b8fa08187205c7e0865508a20b2439284cf0186079421840c38e4a0b2432a8451099e030c21981e5a49a221a061c72505921954267887307823ea40098007001a1c941648101102e0bac1c482870caa114426780611d9e3b4496892d511ae01d412786931df23e7c31c86d5009e4dfc7ce82891f4220a434c80c310d621dc3f2889526d614442dc81e50bc2010240bc65505921c942678817107d288e0dd8156815302a40dc43538efa1e8c381835293e71e244f94a2195c22de471b8e271b2a530c6aa4a1d8c3a4bba4ddcfd11375282607b92ce851f282414782891f7928267dc828b214927d62a292ee93e71e2c3c68d6893e346b483949ef93de41ec24e8fae93df128424b8fac93db0db413849e981f640b44d049c982be05324e2c3c122d5270e278938b0cda00c49d649c1803e11024dcc08b254126a62f7826e8833015420c49a1892e53d24cdc2d326b1265e3ec850c93170b3c8c747d3871616ec3e94987830e3b0a4c1c38b21dd25f63bb8701237525de7a8951921b525c60ec8597031d258e4b3896292db150485f858c92d716dc2dd8b0e92cf259c0f881e91611259e60481e71625258e54c8a8d03da29d24b0c1290315) (q (ReplayFast.packedGroup 6 0x21fc0a080090022232c16882c71f3e3e8c1a28ef9252e194c33688f11f550d1611483ef2a3107960e5805d0456057c00385390f864b4443f92910292002400883451f66270c7d584cf11e23f6432981e48a7308ac280c45d00e5001e0e5805d045600040038003007605247ce87f7253649d4444865311e23eac3368fb3068b134c16a92b284a33eac32a8fab0782133c2248431255e2264390892083af3ea47d583c1099e018404a84490456003c27581d71f6609447cd93bd00c604349aa935d1f3e3e847d3866103823d4c7ec4251801e0444305893f0421075e27584f5001e0b6c0b5d01508e50536278800f05b6037480a40c185b64b7203bc08b05124b12009c00f05820b2480a8fa2801f01dc007801308ba3eba007c0131f5e08ac06084d11f62003c3358ef8801f004c7d780c1099a3eb40078fab08d21eda060c0c100ef3be40078fab08d201da060c2511f36004c7d7822b029a3e7c0b58089000200247cc81d71f2e3e9c0af8efb018105ae0098faf045605ac0a68f9f0376220c9ac425180263ebc115816b029a3e7c0dd815503a23be47cc8fa701120b449ac422b81f603fc115416b8ca6003c7d5816b1df211a40078fab01ce034c81b844082d7194c0078fab0376039c128816b088244f41e68fad1f52023401e933a84a305340d7c8831f3d05ae329800f1f5606ec2308fa9007a4cec046950b1f59003e0a68f9f001e3e5c7d382d100263ebc0e98f9b01fe05ac77c8453099e06bc215416b80ee004c7d784cf001e3e5c0eb8f99011206ec0a68f9f00be074c7cd80ff1f4e0b4495992af04a1003e0098faf099e05347cf805f037605ac7cd80ff001e15a47d881d91f4e3e648c182d1066a022495986a7255e057c77c807704a3112423792d71f51003e0078fa6835f053432d8f9e801f004c7d7816b1f36133c07f814d1f3e0b4432d800e82d7004c7d784cf029a3e7c0aa81d103aa3be47cc8fb11f4e03ec2b489188027004c77c847100263be403bc0d30105004e0a68f9f068a03dc7cd81d303a23e5c7cc8fa7066a004c0d785010fea483400292770f9201dc3299542802705347cf87ef068a03dc7cd81d31f2e07547d88fa700263eac07c8fa301ce034c0b58fb308ca1854398853880270cd432d84550ad21fb40098250868b1fbc0a68f9f03760d147d5865b08aa541c441c2d11f4d0d160a68f9f0fde06ec4418fad011a11944f6816b1f663e9c51d8f9722be00bc1a28fa494770b4419a92070ca648024f6c8831f5a19ac7d887ef01ce27b499088031f5127b6046814d1f3e4b444cdcf951f4d21f61c192e290c308bc14247ef818a19ac7d884db1f56135c4cd466b829a3e7c0dd81db03aa3e5c3358fa68f730cd47d3466b9e563e6a32ec46522790ade22e89ec81fb03f407c822b9f36055477c407780e201dc07d845b08aa3ebc7d491e51f5506be0e981d11f2e42dc7cc414d829a29ac335414d835e19ac0a68fb31ad20fbc7d187231f660b240aa8f9b066206ec7d383a7123e218441f41af829a3ecc7cb8ef902d606bc43e414d9f2e034c072822b04ba096c0a6938b0ca60cc47d582b71df2057c7cd8fa503a207547cc91831f623e9c3f7932e856f47dc1f78083009a013c7d184491f524ac42a183c11f5e1cac26787b88457034c00e91f71df20adc7cd822b14750ade0d78f96845708847ce803b04523e84045822b0376034c7cd81d11f320e047d38fa506da0b3415b865d1f5e117407d89ed89a24cea15bcfa11f3a3e8c15b828917651fbe3f787f7257622244f68215044208a47ce8fa104d60a1c144922b1f4527b612e938b0ca63eac26d84550f8921f67cd8fa703aa3ec40e88f9901ca27b412e825b029a194c1988fb3216e137c16a87f524f621a446080f910f927b67cd8fa703a23e6411582291f420e041b68a8a835f3be40af81ae829b039412e938b1f56096c19886530376034c4f68ef908aa3f5c7d884db14d63e5c2b487c5241e05327ebc1db03aa3e5c0d78f9a93db47dc800804d271e4ac454d458b8b96159a0b5cfa5139203940b58f9f0b163e5c1a3918e9393137426984d91f563ebc4cdcfad110711943db416b8cae0b4c0dd88831f2e074c7cd80f71336112422a845b08ba3eac7d4816b1f5d220e16981bb02be3e6c0e881d51f323ec47d38089066a094c9038827105603e4433886b10fb3f5c7d1458b82be3e6c0ea858a8f8b15a4219466b81ca0a366b4825a845b00347d084350ca64a5a0d7d2a1045a3ecc77c80f71f4e06ec07380e500b606bc198926b1f3a00eca7d825b2a3201c4329866b0cda08547d087c325a249847d582cd1fb24b6c2f484db1f5a3ec4ab181d90d3227b47cc41af845a3ecc77c80f70376039c0d78f9d00760a340388f990f861f140ec929110fa3ec44e481490ad200447d5866d2402200ca8584651f523eb4a6f8fae835f08b47d98ef901ee3e9c4418fab08aa06bc03c8fb10f860764948916f1f314a861168fb31df23e9c0dd80e51f460b1c945833123bd4a2e77c8fa7074e0b1c07b8f591f3a00ec994828705123e8411487dd019a09fc7d586530d6a17a47d6422d9df203dc1168f9903b2162a91ed51901163e828efc0f7074e4e441cf488381ca19b492941af81ee06ec06980e508aa15a426d8883035e0b5416382cd1f5e3ecc7d18fa10e623cd61518302845b) (ReplayFast.packedGroup 6 0x3eb439186a10df1169694c85878662097a199c02f09960ccc1cec66d27590cce2658fb309b253747d641f780f63e5c0e5808b00ba06bc94687e1024607dc7cf427186963be2135c2e113923eca0fbc4cb005e4eb43368fb309a6049681c843e8247200496a821b02430cd4126407b805e01ec7d98125111a048403d8fb305c23e7c09182df1f42086c0d781eb8cb6093a091c12100f63ecc1708f9f00be048c7cc8fa705be3e841b6821b05b63e8c07e81eb01d202240d78119005e208c96a92bb250e4acc138817709aa1a641354125824201ec7d982e11f3e0b7c7d0821b05b63e8c07e8fa701d2048c7cc8127024a06bc32984211f560ccc988824e80f7048403d8fa305ae0b647d08f9f073a208c0fb8653249d07de1ce8823024201ec7d182d91f3e0b5c7d0821b0b0e07dc7d54587824203a42a3c02f27590e760918f99024201ec7d18fa705ae3e841b682d91f3e086c0f580e9035e046401792bb250e09c40bb86990d4209ae2c284931f5901ee09080e9024e0494017807b1f3e09ac7d58d69275909ae03d8f9f01fa09ac77c8fa502463e640928127035e00b41a38a2304bd09ae09080d51d9501ee07e81eb02463e6404481af00f63ec426f826b1df205547cd805f01fa4ba44238337866e3e9a03dc0fd035e00bc00d802d073a134c26e84d910663ebc7d58fad0ca64d4c03d881508923ea477c872306962de43e5884711b20bac8fe8692873b017c07e81eb02463e6404481af25d2211c7d3826b1df205547cd83378e46247a135c1eb02463e6404481af024203a4017800f04d63eac3308547240d09ae9d6843f0ca611249ac41eb82463e640e38fa6839318b4aaa412182423e9a0b9c4cb023200b427884f309da3eac7d88fad0b1207241e48a62824327b47cf805f02463e640448125035e046401681c702e6179c3d4928d0242132c27884f309da1f947d58fb11f5a223c2c481c907920db40f5847e82431ea494681730bce048c7cc89ed1f3e049c092802d0242194c2108fab066609ac7d04333838e06bc08c802f04360db452a924f02ee135441185851f5a4aec249869904e109ae3888a6a8243009c010800f01d61ea494681730bce048c7cc81c713da3e7c0938125023200bc01688450b4a04847d68c8514d648147d0858521dd048601781730b4a179c0918f99011206bc0e389ed1f3e017c0928127004e008400780eb108a4ba498a87a910ce4a3408c802d1d9e1acc5358fa10f3e086c1b6839d0f9e09ac3af812102ee0e3419b83330c321b2c2c346b380be1a643cf875f0d6623a22d2c1730bce048c7cc8089035e071c4f68f9f00be00bc0928127004e008400780eb108a1f9444787a9251a04640168fb10b4a3eb42c481c906da3e84535869908fe0f2444645a59f323214249848d0b8e1692642c05f0d321ad4474cc851f4121164228fb109b622368538faa908b429c7d584cf1f5e211426a8fac908b23a4293870328911ea60b985e702463e640e389ed1f3e017c0448127024a06bc3f087a9099e13347d58fad0842542a3d4c02f024a049c0b981231f32071c04481af13da3e7c02f85e70fc2009c010800f099603ac4468fb1108a209c0168faf06824dbc7cd8fa3074e0bb438f87a91f5613547d688e90ca6493c7d086b514d523a638e88bf8d621e7c3af488d89a2136c7d587a9884240e47fa45e78042009c00780ed045603ac2738fae82e7048c7cc81c713da3e7c09281af02320084013802d001e3ecc3d480ed045603ac7d784e309ca13847d58fb11f5a19842c4817311d22234a81891b03d71a645358fa082e708ac7d784e51f6213847d68589018a4a3445f81730bce06542fc81eb24223e6a3d4cfb30f52048c7cc8089035e071c4f68f9f00be20cc97488c124ee36b47d8865713da3e7c0928123035e00b400795030d3229ac7d08547199936b6419802f07323eac79489ed1f3e19840918f99011206bc0e38331240d20ce26e84d9217d1ea63bd8fb302463e640e389ed1f3e017c0448127024a06bc08c802f005a1d7c3168a6b1f42086c1b6883304e21a847d68dad0fc24a340bb8585240a1ea26d6c02f0042009c00784cb09a613742468faf1f5614849a94833811206bc08c883325764a34987817709ba13642c28fab242e3eb2535c37b050927b653589ec9ad3199c337875e94c711fc1b3902c944722047d984dd0ca6022422a8a230f651fbe7d78341021e3e6c77c815f08aa01e20d7d24d1f661fbc38881af058228ee016825c93db00b412d47ef8fde49347d9414f829e483ca6c493f88a63dac77c47ef858200b43f7828521c63e823f7c027058200840d7802f003600b419187ef11e30974440c66528bd1fbe01780270042006c191812b06f50b3e0e78fa684ab00b40078f6709a608ac329803100ba1fb412a8f9f04523e8404582cf0e424ba446588c1112a1be434c86a11f5a13a4246849514c6143212ac7ed045608540148023001e0b4c12a808b011a3e847d682d7044613a47ce901501d63be40888f9b049e057c94487c326590956169805d09a608ac10a92b325aa1ee412a47ed83963e9a335c2d30ad219846d6453989a6137426c8faf1f563eb404a890680d73e6c0df8331019e3e8c007806b02be045c7d3888123bd0d160af81bf0232000c8c18fdd239d00460e592d100ba08ac7ec8fa10f86))) (q (ReplayFast.packedGroup 6 0x4cbc3fb8889253605dc7cf81cd0ad2048c7cc812900ba06bc01692991fb200347d0843505ba194c131877d06a908b60928fab023201ec7cb825f265e1fdc444929b02ee3e7c0e6856900ba06bc1cd92991fb208b21cdc1231f3204ac07e8fa305b254bc329841e84bf05dc7cf85891f4603f4198807b1f2e0734016825f224a096a0bbc07b1f2e1ee40bb8fa3024a3eac1cd8fb30cc20e7403d8f97039a15a40d78119083e435c94c439d824a3eac03d8f9702320b5c7d08fa7066a0e74997439b82ee3e8c03d8f97039a04947d58569035e046416d85e7073605ce0918f99005e00b4045808d1f4205cc7d6439b8f724a620b8c66102e105de07e807b1f2e07340928fab0ad206bc32d817082e713b435a82850312124a0b8c86d2a0a10d2091c12308da3ecc1cd8f9f00f63e5c0e28089024a3eac0d781190042009c00782db0bce05c407590150222045477c8f9b1f5e057c26787b90d4d05c62368fb300f63e5c0e28089024a3eac02e81af099613b427984e70fca3eb47d88faf11120f242b4893f085d048e03d8f9707363e7c3dc8fa31f4e048c07e846d1f660e6c7cf807b1f2e071404481251f5601740d7802d001e05dc98792e91232151c0b89287111621a42b48fa106ce3ec40b982850d321ad47d683c908fe16142fb860b073e0e9c7cd4177824a3eac03d8f970042009c00784cb099e03ac7d7810f06823be49cf8f9a824703f42368fb307363e7c03d8f97038a04947d581af023200bc07482df1f4e3e8419a836d0246151c0bb84d50b0a3eb438b849288db0e6c7cf807b1f2e11b47d180fd0a0111b62c380e9024a3eac1cd8f9f00f63e5c0e28119001e0b5c7d08fa704360db419a866b122e11b47d8882304564a1c7d7865f02ed161e0928fab07363e7c330807b1f2e161c3dc841e8b0f01ec7cb839b1f3e14063dc846d824a3eac26e807b1f2e07140d7808907363e7c3309206883f04947d5807b1f2e04640108027001e03b411580eb1f5e13942708fb1083e3eb21cdc02d0a020e6c07e846d1f450e6e280839b005a1a4c16e82d91f423e9c7d185870a8d1a4e2808a3a8ccf139430485f6873704947d5807b1f2e0084013802d001e132c26e84db099e3ecc7d88faf05c2408c9b7826301d6043c0358ef882e304947d5807b1f2e02240e28119035e4a642b48fb100ba4ba4434930f250e08d41cd81711f360e8c0ca91848a8f04947d5807b1f2e02240e28119035e4a642b48fb100ba4ba4434930f250e4b041b691c3032a08d41d191851f3514067d38169024a3eac03d8f970042009c007850105c2179c2a384cb099e03ac7d783410fde04540878f9b0f863e8c77c929122de057c198928a8a8f01ec09281690a020b842f386531f2e07140448fab00ba06bc08c8021004e003c97487e511961f8443488890f8648342a3932f1f6213cc07587ef08a210c41e48fad0f9e0e847d083670d6a40c2280cd93107219c43ac812c8667138c7d741f7825204ac6b44125824a01ec7cb83330cce1404092833100f63e5c02e802d0cda20d4a8c8fb31f463e8439180fd1f4e072c0fb9263071e211ca8e4667824a0cc403d8f97005a27247d98f8b0665186603d8f97004e003c08a8fa726aa0cd47cf4501824a0cc403d8f97066600b412f43338f723e7a092c07b1f2e01740d7802f024a132c27784e909c613c47d88fad1f5e3ecc0e6808d04561f9444e8333088611242308fa90e422682199c12509de3ec403d8f97099607342718faf045606bc2748fad011a017497488c109e23ecc32987210df90496017843f066648343e484691df214047cf81251f46118429cc34b1f510496016800f024a0b6429c450188d23be4199920d0f921fd493b8449035e178c2808fa3018a0492280c449035e140403a45e3a04e1406002824c86673e9c224807b1f2e06bc08c802f0042072c0a493ad0ca611a477c815f100611947cd8fa91f5e3f4401e822b024a0b9c7d18f9f0e5619b499d873b135d0b9e3f89206824b01ec7cb805d035e00bc19982d905ae3e7c7d38fa10396022c17392b3045604921cec7f319990cce03d8f97035e04640108027001e03ac483901501da04447d78ef91f36057c0df81490d4e483400087c90a0107de045807b1f2e06bc08c8027005a003c0e581f71f460ccc7cf82d9073a4d5480a81111df23e6c0af85890d4e14e629c8fb30cda09722c4c2d90a8f00b48f1439d83ee3e8c1998f9f05b201ec7cb81cb011601740d7802d099613bc27484f10fc24ba47d88fad1f66219c46086a11d020cc437f865304c50cce03d8f970396022c02e81af066a0e7426584ef09e21f847d88fb310ce3a020fbc07b1f2e072c02e81af005e07dc7cf83350666132c27784f124c63ec42c48fb283ef07dc7cc812b025201ec7cb81cb00ba00b46b4854701d2132c27784f104c6498c7d88fb3066216264348e808a8f07dc7cc8129025635a42a3439d80f63e5c0e581af005e0cd4199c2e710ca0e82173d2d5263233320fbc07b1f2e072c132811902d207dc0bb8585073a0ccc1738fad242e1a643f142e7823201ec7cb81cb03ee05dc0d7808b0b0a0e741998f9f066a178c7d8802f275a194c1738ccd1f66209c439886706b23e6a1cec4ef09d23ec42c48fac866706bc03d8f9703960174132833324c62304017839d1f66151c32986672312) (q (ReplayFast.packedGroup 6 0x17e0aa8f9b00263ecc7d381c105be3e84045814d1f460b847cf805f058203f40e18faf0e56247c41f88cb099a3eb41ea90a68027004c32a8fab0cae3e7c329807f01aa2b8412e407f8026194c32a8fab0cae3e7c234807f22d227020e1c10f08cd004e009816f8a863eba009c0131f56030c7d1895500263eac0618fa308a21c8411581551f3611bc7d4842504a24abc7d8889903ae26847d640138dde004c2718faf0e42070c7d181551f3613bc7d884e31f5e17ec0b78c7918ce55dc30b416f89d23eb42718faf01ae10ec0b78957256213048d6938f1861070e00984e91f5a02340aa8f9b09de3ec40e184e31f5e17ec390822b0996035c37782e305921cec63c89ab0876143c4ab91ac8027037400780131f3e0e7c7d1810d26a90e7e0aa8f9b1f4e07041d385431f5e134c39182e30dde3ebc39d89af135649ba009c0dd002605547cd839f1f62070c7d384631f4603f439183a1123d118e1cf8fb102aa3e6c0e184df01ba004c031800f021a4d747d0924f14aa20ac115886b1f5e540c35088151f590e7e0aa8f9b2182037400981551f360e7c7d180fd0e4611b41d0c05f01ba018c0108843107e4b54431824f210e3eb410a8f9d07aa0134019439f81ba004c031800f021a4d747d08fa707420cd41cf43a1a49e209c433882311160434010800f23820e847cc8367032616142cf8fad09b2118c48e434f869e062a23fc1551f3611b648f8fa688bf0b1426784510cb638dc44c92af25aa212a21ac4ed05b64052217c1551f3600842fd93131f611096267844b25a5107e0aa8f9b099e13cc7d88f6b0bf638da1f7cfab1f3e0b1411584cb01863ecc2798fb1127e0b3ca9f439f839a3e5a03bcfb309e63ec4030822b099608841148f9d1f420b0c167872b00ed0e767d1872b01fa13c42748fb31f5a097411082291f3a467c7d0425fa4ea3e7401d825f09e213a47d98fad08ba1c844f48fa9079a1184221425f84be003c513436d89de3de422e8fa9275a542c01e802b1f5a0d647d1872b13d10d66007825f26a90d3e1b38358868b0e7486083311f4603f4010800f1f4e0e9c1b6834f1f4a0d1c1a483431f2e3f1c1a2928486db3e9c7d080911f324f141b6897e869f0e74860833101fa00841b3831d06b2219443492d125463f1c1a78f96873b057c7e0425f9ea204447cd81151f5e07967d28331068e3e5c0f28fa684a713d416280fd0ca6235c40b8fac845b189c32741f9835e3be20e6c021001e054a0d7c0f71f3603f47d1822b1f5e003c7d28177876a4b2a0b9c6df057d04a6007806729b63e843e1887701ba03ac9aa82e11f463ecc39184d91315049622f8fa9007a037422484e300d2003c07589070a4203b47d191a100ea1a643e18877145503160358fb109b63eac26b8fad1f363be40af84650a6212a47d4845b151d030608a80c080d73e6c77c815f00d63e9c06280c900ce01ee33c8f9e80d70374007806b05b64dba035cf9b1df23e8c09184cb001e03ac03d8f9f00d63be4091815f2515048e1708f9f00f74e7c7d34021805e04947d581231f3204a409580210996137426d84d51f663ec47d6859f117e124a010c0211f3e05dc7d881251f56003c03d822b01fa07347d78fa301d2182430c82db05ae17dc7d98fa10cc23334870825e80f701ec7cb87ed1f4e04947d5807b1f2e00847cf833503f208b47d981730cb606bc01092071f3d08b60108f9f024a3eac0d78661240e04947d580211f3e198437781771f62048c7cc802f011602344d28fa11f5a13ac2cf84930d6e19ea0fcc0211f3e05dc7d881231f3204947d5802f01d207e4045808d1f423eb416f859f09263ecc35b86610cf626920fcc0211f3e01ec7cb805d035e4acc96a81f91f660b7c8d78fa083f304947d581af0cc2094a010c02103f20b647d180fd00f63e5c7d381cb224907e60bb8fb100420b747d082e11f66022c0d782d91f4603f403d8f9700ba3e9c0e587e5111e097c465881125d221a40748119005a003c1168f9b074e16940e585f70bf207e40a3839e84bf048c7cc81251f5616142cf891b1f5908b601082dd1f42022c0d782d91f4603f403d8f9700ba3e9c0e587e5111e0b847d980e902ee3ec40918f99024a3eac305839b23f63eb42c2891a804305dc7d881231f3204ac094807b1f2e06bc08c802d039a08b40108fb3110205cc13183310fda4a62010c22d004204947d5807b1f2e0464016839d1df2114c51d865308662214906825b066223bc7d3422d804205dc7d881231f3204947d5807b1f2e06bc016825f028a0fbc7d9839d1df2057c7cd860b07363eb41168e8c87df048c7cc812b025200b4478425f804205dc7d881cd02463e64095812900f63e5c0d78119005a097c77c81551f3606fc1ce8fb3110205cc13183310d4d0e760928fab00f600b412d83ef01863e8a12fc07b1f2e00840bb8fb1039a06bc08c802d04be1fb43ef439b89d655d212fc1251f56114c0bb8fb102463e64017800f011a00047d6807309d6167c24587cd0bee125444e85f90a1500860bb8fb1039a048c7cc807b1f2e06bc08c8021004e00b40078faf084a13947cd80eb037e043c77c815f0c1217dc2cf8fad011a1f7a0e6c021004e003c076822b01d613947d7417782ee3e7c016825f039a03f47d182d9083e08b6329825c839b3e9c11681251f56046403d8f9704be) (ReplayFast.packedGroup 6 0xb0406d806701fa003477c8021001e11240948f9d0442030c7d580351f620db4329825902b23e5c0e58992806b003477c805b0042073c15b88cb006a22540eb40458006004c02282e11f661c8c16082e11f660b747d08fa700ea03f4007826b232e20fc48f82ed1f360e8c9654075801a3be407e84490116016c01086990d423eb45208fa9007a01d43e187cb108e1c8c175891f05da0a1c1348fa51f360e8c9c18f970396232c26e84df1f563ec48d0860d0cb2147ca3b8bfa8253022c02d803b0512086403a87c30f964b6c423826d260605dc17483910de6232a022c00305ba3e841708fb3002603f40068ef90e4604a47ce804502ee1a6435088431f5a4b4452085388253004c00182e11f661c8c0068ef905ba3e84160806701fa0084110812910ba3ea422d834b035e1f2c0a7884705d609a47998be8835f309486d913d184219547d5414f801a3be45208fa908b6308a094c2210026003477c800305ba3e841708fb301d2036c03380211f5a1a84094834b1f52015401983cd07a63eac3608455184501de1938fcc8007019c00780031f5e4a747d6814f00ee3eaa0a7c0031f5e019c00784e3029d01de0018faf00ce003c03b8fb109ca053e06e80ea80ef000c7d780670026003477c800f01ba03ac2738fb30caa0b2416791f08007019c00982e3001a3be400780dd08ba03ac0d7839d1f56030c7d9807709e613b41318fb11f5a0cc41678fc10ad2053ca6c800311121f340a541af801a3be422e80130e5613d417181af1f5619b421d873b184906be32984cb001a3be422e80130e5603f400780c31f6613cc27687131f623eb49a08887255e211c44c8e37124217e47cd8211074655341778fa1050e20a20bbc2c314d9004e0098fa282df0b5c79a415585ae48da0a6c1e51f35052e2298f0680ff41ec7cd404f842e00ec7838237103e1f2a009c00d1df2008400780dd0026194c03f8f9f06b249d40278f9d0076052c7d5865508aa3ecc03a84ed09e61f0c7d68fb110fe53647d285691f7a416a0a5c2d9001a3be412f833280ff004c06e800f0cae196c7d98fab05b64afa009c0131346004c0068ef900ce3e7c0348fab00ca06bc7cb8021001e3e9c9e182d10396017c33c84cf20f63e947d781771f35004e0098fb3001a3be4007814b029a3e7c33a82d300fe4d747d081f90116493c7d392d502aa07347cb81cb066a27241734155801a3be422d8fa91ef227247ca8fb0829b052c0098fb301ba003c9aa84cb02aa3eac41c814d1f5e13842728fb91f5a3ec40068ef9011a115416781af0f6505360068ef908aa0374010822b029a3e7493582210efe3f347d48425007a22243e68f0682ab132c16c80dd0042003c483843d08763ebc0aa80352412095c12a4155801a3be416c80dd001e241c7d7845d0e4208ac78387cb0f9a236444e86950a221e042fc8580829703740068ef9001e052c7cf835905b249d47ce804f029a3eac483825f1f5d05360068ef908aa00ec2658021001e17a403a8fad0f8613ac43f8fb108661f147e0905a8297004c7d9800d1df2003c169807f26ba3e840fc924f25121f0c0a58fab09ba017a0a5c00d1df245ac0068ef900ea00f498f8fa880ff0b4c06e800d1df2003c07484cb009e017c7d5890709de13a47d78fb11f5a117416788d680bf1154215404f801a07e2009c0dd001a3be400780c105b63ebc075822b099613c427684f31f563eb47d89341011a4abc38c85e900763e7493a899b1f3d003603f8653001a004c0278fa2802705bc006807f0ca6017c7d580131f660374031800f099e1144395821505c203ac276841f1f5a22641e48f52801b04347d1810f1f5e1cac02f8fab08a2133c0aa8f9b001a3e5c217814a801b04347d1810f1f5e1cac02f8fab08a2133c0aa8f9b001a052e0e18e36801b01fc0878faf021a3e8c076865300be3eac0aa8f9b1da229a40df8451099e01840a5887f11960034218414b837e1cac22884cf107e225446a82ed05d6143434a83a903e21b5ca17814b086501fe02f8fab02aa3e6c03f8f9f0cb60534076810d021e3e8c7d7845f058a133c228842f1e8e541a0a6c05f1f5601fc7cf865b00263ecc06e81551f36018c007814d042a3e8c06082db086a3ebc0758fad099e114427983c91f6210c48f58920842b3e7c02f80131f660374031800f042a03ac27383ef1f5d085602f8fab0cb6004c7d981551f360b7c7d08fa7249e485448f414d80be3eac03f8f9f0cb6013c7d1872b02dd013e02f8fab00263ecc06e81551f36018c00780c105b610d47d780eb1f5a08ac267845109e60f247d884310bf64abc44c850b235a013c8fb407f80263ecc0aa8f9b05c24a5c710925321823e8400e8f9d23ee022c02f8fab00c203b4086810f1f463ebc1618289099e533202fc0131f6605347d1805f021e3ebc39581551f3601fc0e1c89b108e11b203fc07f00263ecc0a68fa300be043c7d7872b01fa13c40e18469088101fe0098fb3029a3e8c02f810f1f5e1cac07e80dd00c60084329866d1f3e0b1403f884310924b5444e824f042a085c7ce804d03af00cc0e1c3cd07aa3ea47d68457134101fe0098fb3029a3e8c02f810f1f5e1cac23f405f80263ecc0a68fa309e203740aa8f9b00c6003c07582c105c20b7c7cf8fa11f4e086c02f8653049e4b544218eb1123e3e74395917b26f9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c00180d514ca07347cb800d1df2057c0058fa3000603b499687cb108e004c7d08eb11f4d004e3e588470f8621dc0058fa3001e00040048fab000603b406687dd0ca63ecc39182eb050e20a434c86f68017000406481cd1f2e000c076800d1df204540888faf1f36002c0af90a51f3d003e00080c9039a3e5c00180ed001a3be4198800f1f3e004c0888f9b02be49fa009c0010662003c7cf801309ea000c068800d1fa2045a009c1cd1f2e000c0068ef91f5e0d0408a8f9b11fa3e8a007c33100123eac06481cd1f2e000c076800d1df2002c7d78341022a3e6c0af92a3068a211c114800f27163eca007c00300163ebc08a8fa306820cdc7cd400b80123eac0068ef909a2134c7d88fb30cda0db2004c1cd1f2e000c00684cf09ba136c7d78341000b3ecc0358fb0800307347cb800301da003477c8fa7039600047d181111f36057c005807a8003000c076800d1df2016c0e68f971f4e072c00292b325aa4a6c46588110f86000406b80091f52002c7cf83350cf2481c2f180350ca601bc0a5931f1f55002e000800d1df2002c01d8f9d0442000c06a825a801700040e68f971f4e072c0068ef900b6000c076800511961f0c010800f24da41ec7cd8075068100260068ef9007a000c076800d1df20084007812900e20d0403f4005800207347cb8fa7000a3e7c19a897a800b48f4000c1cd1f2e3e9c0e5800301da03440068ef900420cc40028f9f0026022c04680091f423eb411480451f5221747ce800106823e6c0af8072800302347d6800301123e640048001066207347cb80d7001a13d4005811700ea1f0c94888031f564cbc7d8860b073501d60068ef9000603b49af4073829249f49964045802600240008331039a3e5c0e5800301da003477c80451f4604540888faf1f3611640af928500e5011600980891f3202347d6808b1f42002419881cd1f2e072c001800d1df20084007804506823e6c0af83a702924c043fa819510d20d3a022c2e3000603b406b800d1df213d422c81171f4a0d0c1a480450f961f34423889d0e5638dc176850d05d617e41d18495050e08347bf87db1fd21adc8e2875e808b00341384013866207347cb81cb000603b40068ef900b6232c95987c310224a6c01a800b002614e47d14035839a3e5c0e5800301da003477c805b0042003c7d78341022a3e6c7d1916f074e08d47cc8fdf1411004e0e68f970396003477c800301da034406780211f4a0d0c1a480131f3a00ec22e933a802708847e6400b8006003477c8111029900160e68f971f4e072c00180ed001a3be433c8331039a3e5c7d381cb000603b406b800d1df2057c7cd834102223e8c0028fa910063eac22980790002002c77a9026800b00f4094845926761f0c00592890499000e02280c31f5e01d400980031f3e0b140068ef901fa008400780051f5200f422c812926761f0c0059289049a0cc40918fa6800b05c47d0809300ea00147d580690026000c7cf82c5001a3be407e805b001e0f3401a92b3011a3eb427480eb05be3ecc0a786530fe211243db414f80063e7c32b89a4806b00147d5814f087e053c0028fab09d23eb404684430ca600d47d3417181863ebc03a80051f56004c0018f9f058a003477c80fd00b6022c52a92632566194c46092d102523ea41e6814f227a3fd47d68fb30d421c9437d414f801a3be40618faf25a204a47d4800508c23eaa094c03d08b23c1a061c075000a3eac034801300063e7c162800d1df203f402d800f09c6030c06e80eb05be3e840458045256629549688653069647947d44045808a3e9a01ac0750026000c7cf82c501fa00840078035240d048e19a8f668187048c0618fad1f6600147d5801300063e7c162800d1df203f402d87230cae23fc7d381cf03823ec47cd9395061e1fa2091c00508ca3eaa061c0051f561974001900b000a296a03ac1cd1f2e132c0028fab00d2004c0068ef9001e27247d980751f62134426b8faf1f5a119494e913d02461c2c9d78f9a80eb27247d981cd1f2e03240028fab002603f40068f791f5201d47d7846500d621cc9004075801a3be406480051f56004c0018f9f099a11647d682532a150016010800f00ea03240a9800480eb003477c801301fa000c7cf805f858a196c02f400580ea3ebc00980031f3e0b140068ef901fa3e5c002865301863ecc02f91f109b63eb47d8806b00ea3ebc30684fd073616540db8f6e818700140068ef90026000c7cf8f9700ea3ebc16280fd1f0e13740b884490ad23ec4304830f23dd00167cb801300063e7c162800d1df203f402d80c31f66198426e8171134a486c90388cb000a051cab840c39f2e01d47d7801300063e7c162800d1df20b8c00784e70cb611544d28f0b23e247b47d68fb100d618340618fa1249e4a243e1834b1f5211ac25485328187551c71986b5004a28547c6944880eb107400980031f3e0b140068ef901fa003c52983ef08a6133c7d980751f42024c16f80eb00ca3e5c3f6892300f3016c46592b326764cdc3e192d5000a01e40a3824c80eb3e9c0018f9f0436022c267800d1df2004c16280fd00b60084007804525664b541268035866a00d2022c021001e072c01ac1531f2d000e01a800305c23ecc00980451f5e1c94171800d1df21cec22e8c24806b000c1708fb3002601147d7872509a60b747d0808b1f4e) (ReplayFast.packedGroup 6 0x20a4535844110c2504c24946b3964a170471646ab96e22e045b98b2509491a9e6408bcb05ca304a12ed51504b91a960e589b8868f0d1ca8b46a189761f9a0e3c5b927a107166c68b6d03da38220dec1bd038a06fc0e590dc837b1a840de81c7212d1a8684490828d3f1544096469581263dea0eec5db0a8a20bc888856b02d2077c0a081dc8d272c7433f8b168d0b17042de8b5e8cf737542e08b668277046c09d90b6898b11548c842d593b20d7416a43058b9a148c39e84c5020e0c12122c6e9048a45dc4ac4679a17616ec876466b87161a7a330c7570eb619ca182c4c5060a12fa32fd4bd19ba1b2c75a42ef8a8a05b4177465d8d9e23ea32cc77d1489195e2ec91d48c9f07a4405463583da05b430c463183b2063a311c5410f1a42aa30cc38f10aa1652306c3ff096917ee47588c3295117a604b84e88bcf14244c144a7894e0afa2f2c38f06e5178e819902f074e40a2122c2450c91163e5ad85b51b6d091683a82450ca10dce2df816d0a82163c1b945a58b7647422d0c12d128516561c783728b1316248968723229516263958721225d161e4b092330315161661886cd186d151e56c86c715b514ee291873c8947128c57b86c715f9128e36686c515e9127e52785a28937126c24f84a3202514e63ab875d10c10b0e16185a88187176c28380c2852318b414843618b620d821f4c42307d106be34281ae82430b44090453586c640aa299c5b112d9120e241881c8a431df497d450f8b664a52286d411296d140636c870488cf00b4233413f8c7204fa278c0e528e113a62dd8edc813f071c04f447d89aa11f2273c6eb2491138e152941685530aa492844e1809a4dfa26fc5d12991137617c950089b3276c35544d78db24142269c6e523fd132e2e29056896b1b6c76444a9810e5482253c109096912963b28fc8893b1d9480144878db23a0a23fc6d3250511b63b08f7c88cf006c65944638db21c1a22fc5b11a4111662fa90ca863f0c7c9ef44538d1a4662220c5a1233510f61e683d70acd10d636491d28197167c0654433886607a40f88b5688672a0c565442f8cfe3852215c1ed0fa5107e2e891f2882f16e4429440d8b925342203c6e510810fbe1c7839a87d34764a3b43d58eba1d543d2859d06f50f4e30d862310f50f2617e83af8dc255ba1d0c53b237909be2f9826e873f1ddc89d910124720b847ac439d83e222c21cdc30d11ed0e463be90bd063a45621b8c5b502da281a07ec76501f905460a883ba86db0e2c47943598b7e04d43de914e86a317349a841ab87da14fc09a81aa834f02740d3434f8a924f3c99c42a1871a02742e0883b05410a4638882910d821b7c3ed434b8ec61d946f143458c5a18c414243418afa14a42bf429587fe4e1a147c295051e3eea19bc11104210cce1c390aa8643051c76942ef88f229bc35141a3917622d448988c5034617fa176c2d50f4908b636d822c85d748c41dd42e996ea37a41f48e2c85cf1d6c190831f12b24e1a16ec77b0bde1c643d042d987fe552a16ac3b9076e480c3d142d385a62c841c18b1e85a70e241c28b3a859f0e341c38c94859b1d9488942c3831606440ec85a285833e0c24c8f8084f7099c863427184e209ec6184295812e0a3c8518295215d0ade78f843e853f00b40188413081a105a13dc37104e20f9c60f427193fa0dc2136c4cf2a0d09ae6e4924a84c713242e384930981097e3818e9084ab1dec3d24253859a0b4488c42519a9207c4699424f89c2122a11bc051036d083e06780d9041d01ee134807a846b1b7c3ce422b862a407ca654229a0ea090c03c4217a28a12747f642159e3e110a0fcc2430f36398c88a832c83cb4d3c3c341d78aa2153c8ed41cf958e4fc471e41cd871e46c43e083ae8387070c33e8685183d070e610868b18dd06be3408c72800b001453081af0d1a1a1c75741af94c206bc75b41c18dba291a0d7c63914c20d420cac03104fa0a0c16f88e6807718d401d4177938a13743dd4171805a006c124414f809a49a20a6c78d070e4de2081c1030f39052e37191c68293091c88341298e061e8a092c6e51f21048e538864c822f189420341158482441a089c6cf28a103f62df81352155033628e8212819707646d840c983b2064a063ce210d75031637286eb0a69030e2d986c908f2129494a40b186364422044c38d0dae129a03fc38d0dae02742e0829e80f71b14a0e40798dd2193a03ac17f06fe0aa40d8407388d65522038c53f07da16f42ab406f87120bda035d26524321cf202dc0330c6a09ec01d4045a79e441a01dc487088d00d6120832c8043356c2df85bb1cd9004e0098032800702c40018013a36a0fdcaa4401181a2508c089885d0989003ea1894291cd9003608480b480171d9455740098da21bc430f86a4800f130437592170b8e1322002c9691c2e25bc70f4003811e02c4a074001800e0cc40078f9f039a3e5c0008003000a49ac7ce881b0bc900160028fa2800f00040048fa7000604547d7800f1f3e07347cb800d1df2002c7cd815f0002032c06380ed05aa001c7d980710f86004477e400f91060002005c00100060444004ca691f45001653480018006034400080051fa20d02002c001001a002c0018117000a3eb47cd80091f5607347cb80d51df2003c7cf87b70a5a14ac09280c51f6500160e68f97001a136426b8004801f)) (q (ReplayFast.packedGroup 6 0x31d43408c7a837f1d6c3ab875d0cee51fc41c419d80aa02020ccc385070e2c8a0cbc6b90d7e0b7ca96417784960cfa0bac711248904ee7948ff0823f1b9c20485d120dd04661ff90fa81e704aca1c40cd819a06740cc904e819b00040cb8fec81474f9475a91931d7d021e04382f5147231ca043cc811462309a025c043029d011e2cd84eb2389010e1108043009a0972021c04329da545a021c66d04420c9c9bb804d00c6010ca088f3306f654641af91f707c6034c023804a80bb11e49dd404baa321dfc3d140478efe19944408441236a1f1c0fa857c8087545c3bf9221009a1dfc3368221064e028c3af853d00c647dc067844126ee0f8c1af8259010e15f40fa804700862b3c6d38d3f1b6e2d6c2c7836102da27ea021c04d0efe07dc336822108de4864025832701461d7c29e806323ee033c22080d301ae04649bb83e306be05dc12c80870afa07d40768331008e08cc079804309c21f6c5c984b51e221a9ca02805d071203345cd8b8d175a2e043b291d4819b3f4c78290d9099e079c3528a911dde01fa02ecb2b25262aca021c1f702824ddc0de85f908de48640bb84f50ca61124143805d0666471402140a38cda4ddc0fb814107c60d7c0bb84f50efe096402691f7019e021c2be81f501a60c9c03185a1295a063a046c7630eca39ca043c66d044211bc90c8327009a018c8da81cb0ebe0d140df404b84421dfc9c587a2808f011c0bb84f5009a012c9bf805d04424e2c33787a280bb1bac23792192a2e0f8c15d877f098243c48184047809a012c9bf8287019a1e040bb866d044211bc19393770ca607dc0a0844900c611a490c951723ee0f8c198877f019e035c076811f0b4206f4220875f238a46d42be85f90666010e023800100ba021c83090630086028a043c087074e0b1c8258f13209901760d884f51fa60d0c82f872b16fd011e0d88141037a05d40238fd31ff24014395900716fd011e02e827b011a1334023844f1fc1011e1d3815b1ff63f3c0238197027509ee7f583a71ff905d602e803f07ca028c0ba91368147133424c850b0fb2028a0bad12b228205d4163928e823f018c02682210cda0c9ca8b91f7019e034c3bf81190cca1e8a08dc08b010e02347fb4119888209ea079c77f0232046c08f8943006608ac2f186710a961a6a025c46f13a61e6c336937704422e4c121804b03723c44a8986c3096a03343c08177064e013411980632a2e47dc3bf9175019e034c29e834d0f8e46d44f9857d0f4a17640798b49015a4de459286b3171503ce4f987810ec203cc16986ab1622475458c42a185ca2c0a079c38b01e62a440f380fd21b251a45dd40f387161d842e0872b26f24364150876b03ce2aaa066c76102ee13d4336846f064e4ddc026823300c60b242b892192a2e47dc1f180cf03ea033427087db13a62e4c25a8f1122ea075c0df86c313e6185c2ec80f316121cac60082a1176903ce5668da51b8e36d46cc8b59026a11e429940cd809a0b2423492192a2e1dfc336846f26ee0f8c0fa857102ee13d419381f70282090c0668333295a47dc06980cf00c6063c2d0875f0ce214f437780f286671b9496140f38f4a03cc2ec86050f3a4f7436189f306920ccc35ac68918210cce3b08ac91b4234e409a833286932d5c5a98b55143a2d3a164c66d044211bc193804d00c60b2425a862d26fe24944de91b50ebe0d24a8b42c9844211bc0268063206248648fb83e3019e06fc4de81cba36a159a0dfc46f0f364ccc4e984e082ef01348fb810f01da034c067866d044211bca8b835f07c64864193937703ee018c23481770afa46d44408e9082ef53b43bf814100ba08842fc81f502ee199444084410f8e3b0c0de81bf227e413c7f69139228644b48728047033a027c163912722c21f6c10b9145050e135491241bf837e3f6c0ad8a74837f4194836903b00020e9c0cc8b0882ef1dfc198805d089219c4528894326fe046414381cb037e1ad4832907320da41dc8408001058e021c0bb41cb80ba44fc7f6914b2272450c89680870592072c0bb46b582b60f9497f9009074e3ffa13dc27b032519b6110804d00c60cac18a825b01b60b8441c84391cfd188e2a28d9e8a9f0e1c31144418ebe0d362a8854f00650d1e6988dcb071e35f21a1c00120da128483441f783ee545c1a68347065507dea8b94612a2e1adc1a1804d23ee0354929810f01ae033c1f1921908de0884031866d03ee130413386b5236a110461c46b588de0f8c02691f7021e018c90c9517019e035406b92530d6e0d0c336822103ee099c26080d326ee30e4220812b0066153c2be81f50319110644091750e7630c43448c3683ef08840fb877f07b6110435a8b9326fe1bac15d43db87b6407a35ac033091a04ac316875e83ef10e40fb80328d372204095857d03ea062a336d5170d6e0d0c02691f701aa494c3bf810f019e0f8c9bb846f0442018c35a866d110246d437980330a9e1a6a379c46f009a47dc08780d524a61ad433680cf0442018ca8b86b7068622048da83e326ee1dfc34f869a8d834b0c3cd86168d374f74a4584c104ce2a440d88b0d0d3630a235ac063009a47dc06780d524a6545c35b83430b421dfc9c245a18eb2168213dc02f02563d32133c26704f61ad47e146b7aa2e0c54a8b804d23ee0354929877f06a91ad625090d0819b1bac0664441a1e2) (q (ReplayFast.packedGroup 6 0x1e8c09487111bfe1a0c6fd4285802e143409b4145828a1e243bd87a30e22308a0a2c137028a093600b850c843b070c6124145802e061c2fa85f3026e50443c4821d1c3a0514918827a828b0514002421d802e061c2fa85f30bb204dca08821d24620eec0ef824d04f71b64850424d8f221e2470383a11be508763c48005028a38543418e1a828b04dc36d81450f39061e09b8255043a040c0c3421d9fe21e243c58dfd1c0237ec9cc86831bfd061e7f8858082071e943aa82550f4e3dcc8d48189030e170c2d1810320221b8c2cc41ef93c635320b3c1471da904de3c68be881c3495c30140df802e3e1486982750699034638889de80d344d40dc4067871616d450340658dc6084a031cebd02a5008e1608f08802f008c00b83630132005e03480631256266401180df01a22644a76911d0afa005c822832f0416174c09b4017925626cc01194ed12f246dc48588c90ff238c4224892300c6019c03283b5002e254c92f81e90b76177c2f090190c060594847909702660b448dd401781c2034400b85d30f3a525c0dc41618e92386204dc2430dd2026a031ce3100d226cc03184f5004605841ae89790eda46dc48588c908d615f44cc81ef0b7616bc0b341ef932226644d9892b0c0638ac0f485db02cf254c348899482c301a4031846b02c215f4034c9b300c638c44c8892b237a240c450851d1312034400b860f0c2a15c44c6847b00e2254c4cf936d2829018e011806900c638c44d9816708e615c41f0898d132214fc8de89031142155c19885ad0b7a254c3ce8989040a12f42ee4167936638c40b3857d0806267c33f89a313c21a244d641679c6201a4031847282c3008c06f80d104ba082c1de41458b2e3b0a0a1c357065904f6196875d2a9104de07080d1002e1e741588303127a0202090c38706e1038e1c3837280b3451ca3b4039a95a154a012c5c52215008e49589911c62038c2b8898d0072008c0ad81df068609ec71880e302c2240c4508a67229e16f44ca82c91311008e71880e30ae2263401c8991028605140a3827b0ed60d0c4c080e302c2243443a890b0ff2240c450890106c2173c0128761027a016429f816702ba04dc4d1824d06260874090882305be248c3d7842d0f3a07bc1b380e100d2018c011830b06d60cb47b482850dbe47d2189c06900c63b14763860b0ad23b3216fc2d127260482126c3430072268c4c0813d04f600940b089011206228448587f9121a21d44c8814702ce04dc29f81430ed61d8402c83ad07621e4c1c182c5043a0934411831311ea188449187ae83df188447a41678ed6059c3b082df229e14fc16887970f2208742ad824d076600f494487c3204d058692591bd0ed22922071c1ef130226640f880df01a2084401c827b0f020d8471880e30afa01cc4c883e50a9205820f7c981133207c406f80d1042200e413d8991237a242c46483e50ad207bc30043e580d2018c7608f4a83df09ec4cc898103e226448de890d10ea00e40a280df01a20844012813d00c6133c2b483a10f2e0eccaa8954082c317dc2b48f36804b00e44c080df01a2019c0318025133208440f88f3f02ba40fa012c03904f638c41a180df00d2019c01292cb0c1214a40b0815f2236113c890416180d2019c0318f5d1ec615a40b0402586c2173c1f281df004a176430b416194921a0c526402580c6019c01c83e502be38c42b8815b1ec226040f781df02c20d842e785f904f6038c0128f630f3a11bc7af8425092a122c2cf89d6884b019c031834306c2173c3ce8f5f09b23d940348f5d0bf204f42858899255e11f45148425095e3d6a23ec06700d2018c32a8f5c88df019c03480631eba04f4237850b1132225c957888b2a5211f43b48783131911be068806700c6009400b8495092e12647ad917f1e050f9601c806707ca113c237815d207e019c305905888df019c0318f3f0c163d8a227d30500710f96034806700c63d740ae905482c301a4033806302c20f9426784d11eba459c0af860b22350f96034806700c63d848b2815f09b6447c305916c82c3037c0348067259618240b0815f2236136c890416180d2019c0318f6309b63d7201cc06700ca018c2278f270072058480d403984f611bc3b4924b12161fe4033806500c6113c7938069215204f406f80d1211e058c10892cb007217e48568f0701f6133c1f2446f8686268a227c343134601a40328063089e196c798444f889e058432d806900ca4082227c27b0ed2492c48587f9027a037c068806900ca058c0b280390cb6426c10892cb0c1617e486690cf01f6134478383e58f9a2274341851084f70d0c4d189b31c6215dc2ba936301be0344108827b00d2019c032857d06be4474847865b21350d864a9836101be03441048e3107ca26642bb892b132226cc1ac898c87cb09ec4c080650bf207b42be835f223a24ac4c683a7826a40621b0ce310aea09ec033806506ca0c543be835a86af1d742b34349817206c21a1c13d130a0d241a1945706ad0d0e1a189b286930d0c2bb89b2868727843bd9103068626b21a2c6c523a50d0e344899e866316fc90f42f58706165213dc27b12550b7e8de8903121a228443a9255229d03de07b80f922f10b2628e94ac84f7411406f80d104220cac30587570f49097603e954884b315241fe844c849715243e34221870a0e1c59541f7984e) (ReplayFast.packedGroup 6 0x2d7c363842d0b6a04843a1814c812f061c0cf800b06c2476417c86e30696016c0cd81ef1bf238045b18dfd070e16fc36380971bee244c464867f1bf61c244f194470e7107be0f78b6f02960dc656f864f1c1507be0f7834b06e1048602d8395285604821b0c2f90dc61c0c39c879d09560d821b8c0970b621504983828705aa13841b88373072a1b1c2a3864f1c0d0e5602d88f30242176433f89e319fa385430e83ea86e7016c1ca8b6b061a1db430e8a0a86e30e1c1b5c67f0a1507be5b3814b08dd066e0c3819f23b2002c1a58d471686352c0cd86c709c2353a0cdc54123b22cf402d819b01fa2af20cdc0971a92476459e805b0336351204bc5230249002e0cf800b06e6378a005c19f030e07bc2688097089e2e1413c834b00b6002c6fc8e011b0632946fb8b630daa07b4217400b84f20d2c02d854109d2002c6c78c97169a1b541b583708017002c36a8b23194e05b42fd85db194513a66c38e0316ce05b42fd85db1be1113e0c393b5033d025e26881ef033e025c0c34425aa721e8a04bc44f050e0d2c02d8f23086616b427080971c02360c6fb84251bfa07b4363842f8082176433f89e31bf5025e1a586e323ae002c3638e0716d638746c5816d0bf617644f1842e8017150421986e323ae016c0058d8f16de382c0b68983274a23ec3cc84f507c248fc4078593012e13a2005c4330dc6475c02d850d169a05b4005836b8bb2278c1b5450d8a821b8c8eb805b274a244c1f088c90cfe143427a851106e2260c2ec93d48a232d945b4943b0bf9143602d8799101e23ec91f86e323ae142c0b683710b26176423a89e3098217a4702450b861e2da2270cf2309b31c0c371836709561cd2227cdf91c061b8c8eb844f16cd13460cf814b030d12fe05a801f24090f6e36a86c7195907be0c3819f0dc60d2c6a58d531a66134464783890daa0f6c6a491d7167a07b40f743db9a96061c0cf84d1191e351c2d885230b9a13646a385b100b60e2436a85410dc6469c953867f19d60f846a684bf13c60f6c90244d99a961b540cf805b0e063a448d38cea89a3351c2688d490dc6475c59e84d9157907be02d94f30bb219fc0f744d983da16c487f81350ed242746a6943b116113462e68f22895f4dd404344998dba559a0d1c0ab2879067e04393750931066e2ed819f14ce454444f819b2975067e0cf81a311d5126660b8087030e0d2c5f48433013212641af8c2500b6549c257949318362ffc5e882e50b620e3c8ee44af80b637e46c38ca919f616c41c791a48933306c37591c723b211f424c8b6d1c12193c56e44998a824764219805b0d9a2c2ca2b837088fb2d9c237ce03089f193c56c4433870609e41c391d9169910b61c28387194247645af4425994a47645b14395990647645964097812e11d426043939a021a246814313862636320c3c42526ea3054212818706960e546ef8de32ada379c6a18d81072615146ee43938706195c23c83830b660e4c9754395884a061c1a5842d2ada10cc60d83ed0da60d0c1ca8d8a8867351c1a18d4e885b0c3c6a58d87070637e42a085bd1c1a55b4707861f085a195c975442d88f21b241c1805b0e81073e3ff81cf09ad10960c383e5861e0f921f5c30d0eda22ca1f2cc1f03ee0f7633f8c20872b0e0c9d2436f8c3a11e42a083ed0b660174038849d114a0dbc8be43938dde3d121b9cdeb0cfe0c3c6f2436b8cfe36221b3c6d90e060d8635c83238ea604a20c3cc1518360c8c0438187182e0d0e23c85b307da15043ea88a5113e238c91f852528e616320c3c18718450c8e0c3808717d20d2c6f18e0f064637e423c85410b66384402d865d23aa23742ec89a704aa3832191c01714261dd41c18d8706c60bb216ac0170efa0b52189c6891b1d0b7e6a58d510d12354a148c02d290d08769ee81c923ce0a420c3c18702ea087213cc3850706325a0c3c00502cf1dec38887a282cb1b3c3698e10828b17240a2405b8f12308c02d8186826f4914356837c80b7016c3ba8279026e0c5c7f4837b06f24914493837680b71e2402d8c22826737ac1f58e1280b7016c0998578828b441c18b81830b4e08dc8799438826709e42e185eb026e1e7479980f78d5a1e9a02dc27906c209e409b878900b6059c07b8e1d0eea0c8a07bc1670f122b6c0a28d8b142e09e409b87910e961d2439f878f0f2611b492587fb0f7e24041a188ab0efa535467f8df316d6051c47b839503ce058c2b5856d02ca0e4c09984db01ee4cea0b3c7891c1e1e2456d82790a9217142b383e1028a04dc39f878f0e8e0c5c88382330c822344484924b1c3a15cca3084591fd20c4c6f98cff02ae08340b3405b84f21714806813704f215248b985c50ace016c1e784cb0bd616043ba82de80b7005c20a94ff0312016a1b0c045026d0d5e198875e868704dc191c0170a9217142b39173023e509420793f3064600cc3af818907b90cc600b8668862710cc70342df862e0f42164c7111f250b062f587a0850b1c5c3d142798f16306a0e7c63329dd05163c4878b030e05142f58dfd050a38041608017030e05142f582850f161e246fe85ef0be204dca0887570ef60de413c80eb040e0eec9188a3d1bfd05163c58145050a38043c48dfd1bee061c2ec81370f221cfc16487570ea61e7c1bd80cb0d7238ac36e86d9039d0b263c58145050a38043c48dfd0583)))) (q (q (ReplayFast.packedGroup 6 0x151e2f88525295e0faa29ec5f30f4d149617e85248a6706340b891068a5f1b94913861302491406094836727321d5c065837a89cb50441dd93ed09ca07eca6a83eb0f451396a0883bb27da07ec1f5851928de1e9c3a984e50a0255ca292c1e107d61de228cd3fd0f49145608e818d064a4fe2271c4e3020e0de418187570509040e2f581028397515ca7940a9982e02a42bd4017802e072a288c0170d29110600b8440869b005c1a6450d802e1682122c01704890bb600b82ec83f3005c0fc42e7802e0b9a0ebc01703ad08a600b8228853f005c14f450b802e1d12274c017128508ae00b822a85d7005c1754003802e000a270c0171f9901de00b807689a3005c42e40c1802e0302009c017002512ae00b93d888fb005c72b4477802e41d2178c01705e10fae00b894487a7005ca074391802e42521bfc0170a5d0db600b8e7e86d7005c7314355802e14521a9c0171b510d2e00b8aee85e7005c9f342e9802e2562166c01705e509c600b883083fb005c0fe41e1802e48c20d2c01723b503ae00b80ea82c7005c28c4033802e00ca0a0c017236904ce00b91b881532ffc0a0800b015204cc1388c1902960dc458581630bb217ac0d2835f072106965478f8f17a1058e18b92eb0dde1c0c60a838b07da2a3c09a81e7243e229445488e3101e06940b4837f04ca49c46114141801602a4099827116ce16fc56c813503ce37c48a788a90ff6058c0a0814703c233ea138c2cd002e37c450984b30eea16440cd8ad90a5e12ac67d835f06a504ce05481331b0e363c33f830f1b1109ae00b85cf0bd6535422c852e826702a4005814b04e20b341b8834b00b604cc56f8a7b15a20e2c36988f31ada2b4a099c27101520ba409986d31bb62d741ac8dce82670dc41a5805b122623cc40688a7120a09ac0998b6f026a079c2ae81a50a7a15040b494fd1c0109ae1b8805b04d64de41f6874301fa2d72174c38b06d62dba166c5cf0966451c09f42719c2609c45b38ad906b237c2138ce130152173c02d91471e464ed49098ca91baa0e244a58df0815302a460b41e1862e1dd48a440f1a482441c155915506c902a65ff80a901e20d84043800b069607847088b6d1c12071456e838b062e04d413882cd07d610bc13b8378859b04d41c583170eea016c33c94f301fa05a42ec853d0a820dfc975875f1bfe139c416427180b610cc17482cc83c3307c36680a901e20d84005834b04e22a3c02d81e084e302a458541e183ce04d4a31866a83370c5caab8ff081e302a400580f115ba2db46fa813503ce16fc1c5914f11521fec40781a502d2058c85e81471a0103c60548c1f00160d2c0cd84950b9a47cc23e80f10b7e2c2a078c6cd00b61e6441e88e510de0c5c2fc827114f62a9456982e50fa214fc0f080f1215509c6366805b11ca21bc48988a71616079c09a87d1229e328a0cdc0a9183e0dc4366834b00b62c2c1b688a3151e11dc60c40a9815215ea0a2d369184502a661280a9010d037e8aa86ad248902a6270800b0b9e307c1ed89ff0eea0c5c05486ed028a0f4c1aa80de828b17ac0a240df802e002c9d394110b9e0f6c4ff86c30696016c48988a701be17642f585ef03fa066c1f687b51b9e33d45018ad08337487c60c40dfaab2070a054c00b2822173c1ed81150152066c1e940a9802e002c18b89c7274e50442e780a900b6002c4ff86c3022a546ca0885cf07b6037c268853f04e24a9a270c00b0b9e307c1ed838909c228646ec8caf2a36045470d8343033637fa270c389183e524c60f801700160c5c4e393a72822173c27080a98bde07f405480ea89c3002c08a951b2822173c1ed80df182a308c1a18c1a89a3373c6f983431bd90d561af90bd26e20d52255c0171426173c2ec85eb0bde37e40fe8a0288fb47cc216446f86ca4902227c5db074110ce36986cd1bb110be36386cd1c3503c6078944b065910b64ad8b4d071a325a1f5c6d50d9a32ba1edd1f3084604fa1e9c5b10b7a37420cdc5eb01bd002e005857f033615ea0e0c703064607021e3c38526f10e562e4914686e70e0c1c38b4c86e316fc2de8b5c86c316fc2db8b64833f0264043419b8bd63fc20ccc01701ce54943a2418787062ffa098cd8d0706016c8db838f12062434101885705ee21d40e291b1195e0eac13282e312e50486953874326f1002e00593750242305a04bc61b012d048622784d10016061c0cf834b17d210cca30830f183611f45ff81211c0a33f431a8b688243150402d861b161605b404b8cf90c9e2ad204bc30d0ee24c8c2ca400b830e067c371834b00b6025c0058ddf1a86378c650842d0daa052c6f09495122622ec8eb8b5f29a63772005c0970016061c0cf834b00b60484227819909a22e140988df91c02329436a88f3120a19fc6fd87091d2246dc67b4131889e13445c2834b030e067c0058097024204c41b88b6e8273088c26b4131a9da066409881390dc6066c3ce41ef8eae04a20cdc541033613641ed419b89b20e5209cc5410332016c591895f0daa0b5447993a5165a18ec1f541318dc61e740cc8ca916ce04c436584d91c1d04c650982d519f61db41868a11141a150424a805b0a9e4e948e9813902620f1c1e9830f1c19048602d89eb1a96351c6a98c8f0b621b549da8b3d071a0b549b28cea812f002c0cf8187069647641b080971bce377c6a18de31bd6) (q (ReplayFast.packedGroup 6 0x11b41b088750fa20f92217d24104050f961648bc284570d34115420398ca1e0404383e501ba080c9f18b29137a17441bec3fd05b5080e1f28b15040635cc1c3878d0b76533c7444203962a03741be8bf50f1a0b5410143e58f023a443889534876707b42274393970e16fc5ce437d8d8a31c21b0c2030f1231c2101c20318150bde1b082f716bd0dc61b886851b990cf65b4838d19550c86371853a85ef0d842dd8de0855b0e1417b428382521e9428c91fb03b2489c91a422f84d20732005c00b26ea0ab20e2c5db13c906d61178282812f0c74aab4059a6e23b0a005c00b0006025c15680590b8a3c8c3ba8317069e0cb202cc1b5012e0ab4001800b062e066c19e80590a660dea0dac2ad012e066c156800300163c8c2e594a0812f0ab4a308bff0016000c1568775012e0c3c60f833d17d21e942ec81c506fa1b8c8eb81c1064206d21bec003055a1dd419e800b012e0c4c094826f0b8a15240e2837d0b0e3e242d4437d97d21714a03816906fa165204bc00b055a0cf460f8003038a2fa418780970ba63fc466581d929410df65e88a8f0b4e306219ec2ad0ae6002a04bcb0b012e306a190c76300b630744b18c230b761b1c02043138bea3fc20dacb4d036a2cb216fc5f70f49025e0b6876300b62ffc5e88c191842151404b42b38b963c8a156c3e500050a762ed854513c909e69138703273213f487e425184d223820d6c16d0a8a06b20e6c4790a8a05b48c3859280b3101c2e98058839705b476d41c584f2101c15941ad94de0a720c3c16d294d000e2578002826f54ec3d141319e66172c3ce82ab220d004e39487270855000e5ff800b0026021c0c3857300061d8c02d8137071604c40e281cb1c1104c61c5805b0262307209bc0031615028e3bd84e90ebd004e0518003001638445b381ad026e0734009841f2a4d073600585731c062b640f38df10716016c0e58ee303360d7c0ab832119f506b605181cd1c06384c0018b671c22016c0028203035a0b24a9342038b7607b43b0838b08da260c43a872b07650736709800316ce0e2c708800b00b6172c6f88ad90ed6079c8bc82e5195247cc009867b26f1028e051819e830f1b0c9e48432826307b42dd94571495028e051835f010d028e001800b014615cc2d08bff0566080c3b182b300b604c40c381cd071e06d42d28c1c84071b346a88df51c122b742d38d00836b2d9453d85a716c1061e1be805b165a2ad467c81e729d504c6159805b157a35240c3825129d5028e00182b301460b7c0988e131b0e2d9c701918b19f504c6159876302620e4c18981b5071e080a0e6cb2d0b7633e20c3cb3d0b763522051c00b030e174400182b323e6001416f82dd055a1664051839306260c341c7833d0d122b7c5b78cb103ce09a417281cc855b1c44156433d9c3e37d419e8adc830f000c0058013010e15cc2d082f10ec60acc5f48bff030e0df61c7837c85e30bc42e085bb1ba50df602d88e510de258c1d64187830e34021b9cf8905850bc65b285b916b906d6159805b1b1e382c5b781b50b490b6e2b381430a9a152c120823b0065080e101868903890ace4ae83731a650ab6473843f27b906d66a98d8f071e340a0d6c42f0d8a383a0bdc1bf06550596a9184e0826f15cc10640df81ae039c104401382ca10cc6ea40038026037c00585d30f3a000ca4792451fe215cc1f482ad077605ec16d86ed060604dc0698183294105ee1dd9411035a06d40bd82f0855b08040fd91fb0a22443a001c01301be504400582ad07d2081400142ad8026037c00585d30f3a0acc376837d055a06e21bec2ad09c60eea159c0df0026002c2e9879d035a06e400982ad840a16020d6c2b3055a0eec0d6837c833325943d2402380463c3c24b84a11e19037e005801301be174c995877506c60bb206fc0130016066406f45698be2153e38e87a6897b064c0fec5f10f4906662e9879d03321602034c069036d06662e98205287a06cc25e84b90ace25947b640df8b02004c00580df0ba61e74376943d03321d543ab9549065a4cf4029824883334c74a5981990bde17ac0fe41998f420664142c7150ad107f62f881fc81bf002c00982050ba61e74a1e82b30775004e6128013010e1dd400588410bc60fa42a786ed050a037c8838f590392070a2a7c00b0026021c3ba854e830f061c55a454f862e153c88345e3801615cc0434003862e3ccc19685dd0446000a2cfc549143d061e02d8cf90b3e33d2009c0870eea002c2e994610f3a1b0c2b985a10ec63fc42ec8ccb12ca17a4009818717d1004e02d80131b1a35fc0428d84802705a402d85950026178c2dc8085008207c456e45e9a64a476420584df26720d4a2f1ccf515a207c430c401382d24c9402d8d511a8a2af46758085116e35046a3840b09be0604009822506a516566a48ad719f237bc1c78595109e0e6a2d0cd4b1b0e380c2d08cfb1be22b642d3c38f03e243ac1cd45999a96166470745a19a960e0c6c3459f83e2251a2ccce111b0e33ec4978ca882631e5436684331aa2387c0988d008b1f041c183458da6e2544213cc2791a660e24647455b80c60d6a0fec5d30f3a4cac2ad81fd276e06ca2b4c50b03fa03ac08481f48abb0f44aa9455b8ba6159c30581f5036612f4029951f0325153e99285d323b2090411d9485002d02a6073871c8017002c054824d0afd) (ReplayFast.packedGroup 6 0x113c0b583ae8e432c245f3816d180d1c4e18a832c8e171df432280dd05ce1d7c37e830f0f4a1c1c09393128e0f494c1ad46f387120e0c5d946778de619da382c38b07062c1a37fc77d026e1e8c170835a8d831b0434194e518f91b063608eb90d92394a37ec70f1d2119a61fd86688df7102487d46f98f1231f237bc6cb26f11bce36286d119bd1b0636286cf1ca10e061c08e430b7a39a235bc6b71cd616e471646b78b6e391235ac7d5189630b42de921e8d671f542ab85bd1c791ab6356868f176e308c1348be88d5b4a945e446a598861a0c623469fa85a2a3a34dcc290b822c3a34ac5bd16191a4e3748cee8d2330443418c0c8d0b19ec3418c670b6e310a33dcc6b0b6e311a33cd1b3179119de75c86cb19c114de06a80e90a6d19c63388781147a3092338c68f0d0e31e2337c3851769010e021864c8cdb05048ba447d8c4a1dfc06e938f081e0fec9f5847c8cd73bcc6d946698c4a103c23e40df81be185a332cbed070a2eea2f6c5ed0c2d197670a86cb1955195e3c4865686e30dc4343894c8caf239480e94748c773c1422a8451139e3c82253c4a70ca118d60bc844e818f4a5c06342d784fe0b5c862462181ba0ba423b864889c7138c2db85b91851138e2718c3e8c33429c39a46018ac61d7a2fdd1e1057517e606e86510c96103c23b45f381ba11dc27093868a4f149c28b80ea8bd31a1c633402d8efa4554414802c8bc3484c66b83891d0e3ab47248e6f0f12252a0fec77d03f9168672d81b88a7716f45bd44f38bea1e921d0cc99070a34e21c0c5b70b7238a21accc9b070a34ea04bc5db0701000ea7683a100061d8406e83dd012e14a43be89d91d2204a42c889a90bb217c42f586ef07b603ac18f83591816313c6188c7118b62f0c2a2945a86b319fc2298c3318ee31742d9861d13e9025e1ac83a107ba53b4001876101ba1df44ec8e91025216442ec84f3012e113c1ed94770a762a6c6328c0b03e231c45e18b150f121b2c1c0453b8f021d8433f94b10a761a4c2d08c0d18ee1e241c043db81ba17821c0c38b29e50d661d094ed00063a441ed870307022a6c1ee8bf5181631c43c6838306b230c43648571189e252c620435987ba1b8c2b88c4f18820d648eb8b148703000c74883a129da0f6c38183dd0cfe31dc5fb8a9d181a1e24363838113b217ac2b8842e87030e0c33f87810dc615c42298c430702475c349451197ea31bc58a8c7118b6310430f86c908f205b448743db9d2253b41d080030e061df41ed8a9b18ca0f745fa8c0b18de31c43c681f107061da48bc82e31f1a17a21edc7610cfe52c45fb8a9d181a31dc0f886c707b614442f143db87ba1b8c7c682e323ae0f6a2f4cc310b721b249bc45e387061e3491080408bc31b942efc2cd0e7910be4f9867f08a630cc5fb8c7718ba10bc62143db8f021d8433f94b10d262fdc52c8c0c85a70b4c1ed8387071a32322d2c031003e09222d0c7810cfe1a4c0f68c0c8b3319fc3698c328b2b164c6278e41299d164e33f94b108a650bc619453b8cfe1b545e245118cfe52c42dc8c32838f390433f81c71865114e33f8c5087bb114c1ee8453183d142e0a0875e897f1b8c25f830489fb07fc30b44e38b6e51ea257c5b31705120606e81e101d6081c3604201840206ca125c37b28ee092a23ec14108f9010e0218472889f146c29680ea886705c42a9442f8ed60dba1f2c7810afd0f6e1c582d287430c3c001431f8dc60c840838480863b1b8c98542c7a7963112156c5d904a9004e3c4937880071e04a9a80030d12004c3c08087058e000c34482ad0efe0c7c5fd831d217a4dc497d431f80061a2462a853f00260ab4550878d07ca2c6c1c385bf01fa4ecc36191c70b090ab600186890f02021c00982ad058f15c462342ad8f02000c00980870d12304462a8aa1237a240c45080ad06b201c458d8c370b9e147415683db17f50ab634491bd120622841ac8b1b055a069c63042ad87061e342d894890fa9069e06e810185ba53042f5850a80271e04a9a8781010e000c344868d01ba004c6358c551542040416a86b4820307a43b585bb135e26ac1ac838b237a311c481890b121a0e8422791791012232443a85d90bc2177c6308603075a252408082c702d24b140d393268027000c3448b1b18aa53b4001868918d62a8406e8c11237a07c448588c922223184009831f188d004e001868918d62a8460881f1237a242c464911118c2240c45085b700e2180c90f8c3709ea0f8418a8fe9140a2fec5e4878d0559000e3c0953501ba0b540018e890efe1dac2178ba700261d846e0838b0f4a1e8c2ec85eb0e223a6c74c8eb30b6a15148ea93791fde39321c0c53f01f9000e3478003085e004c58a8c4f15360d642b88c40805b0c744ec835b0be24dc40a98381005a439a217c7812a6a1dfc00985cf0f02021c627876b148a15c462d8c410f1616c41f2879d18161b0c9bc838307122fd40788bc287cb08149734013802631921b0c31d217a4dc41ad4013802631ca0c0c1810d3d0c7e2a4831f2a9210141fe83f3006611f4316846684571c6c38c80ea8027004c06e953304560b54605422b989e2a6c0f8831501ba46f4485890d119221d420b91110fa230c462d8bc301664e041968241047608aa009cc65002631ca101d2491d35004e58a82032a6610bc1ae8c0b12c6004c605838b0b76))) (q (ReplayFast.packedGroup 6 0x144461842d785ae088c18f45cd84be1c9a17ec5ef0e1a1e9a17bc52901ba1b8c2e6831d1f1a511417e81e103fe0bda393c78d0d221c9600182f1a6f21d0c3b6876928660bc49d98d2687cf1da41f346f7a86a100c3ac95488d371d6c18c831b0d2b0ba49c3468f8a824c6a346cbf50cfe2fda264c6e30a3e17441fe8b970992542c72a433d8e4a0cf2338cc0b0cfe303232ec725067a2c222f6cb0d0d922c622cfc6910cca2c1ca788a8a85d7082c17544e5a962319225fc25d0656117e20283f306d90f961f28d070b7a343a1f2c5b90b6e34121c9c3ed09390dc61b6832a83ff07fc2f6433d87122c0a190c00316090c7e18c832c860b513409942f78dc60c140ff87b1097e0d42178c00317a5097e34d85bf0d2905de5c383931ccd0516393896b187d016e0bb867102ee097c347825f06e205dc3a69477001624f42e485ad05e2167c3b0868d182a308c02d8bb717d20514134838521ed016e3b6805b19560f1c6a642f18baa24f40054251861a094212fc37105ee05dc178874d0b3e0f94370800304be4534a1b42f186e20bdc17881770e9a2c2c3468c230eda2edc1c686f485ef0f9437091c705ed0c7618e870f0642148c91d82ff06a252b418f42f7800605dc3a6837107ca047c19e876905ee016c5db8b0b18460e3437b433d85ee016c67e865d067a4d921b8c1770e9a0dc427283e5127a174c2e785c902ee117ca1b44e582ee1d341b885d509c91d361ee8687848617a6aad875b22110dc61b885e90b9624f41f2453b8f1a1e246bb43e78ed61db468d43718d0e05dc3c183e706e214ec5c443e78f060f9a37dc09d0e991be672886fb1a150f9e3438177286e2f146198c770df20f9c3c486d7254e14fc6284783829617a634381770bd21be65e2838d162d17a637c876d02ee17a237cc68702ee1be2009c76d00251cfe2d985b91d291bee65b8d970cd2355a37ac7612496195c48145e98d0e17a463b8bc5162e1e2437a46f980062f7a347c5cf09cb24f41ee449f85f213920e6c5c30399117e34385e918ee30cc22f8c5c87cb05dc1ee41cd8ea6127a0bbc177039a5574005428d81d2096a0e6c17707ca000c3c080dd00160a340e685d30d1e50941b283908d3f08fc0a0468f81ba0dac9c7428d839a0f942e9817700061e040058625284a16043bd94b3051a4fa20e6c3e502ee002c37d81cd02ee0c3c34f868f0eda1cfc02d93788d3f2edc1c68b0a8d1f05dc346c00317a1167e2cf8c9f0d9232b22cfc6cb0dae375a0e6cb0b0b8230520bbc1772aba1e0a0bbc1cd02ee1a7c187868f07ca000c3c1868d0df62f8c65c859f1d4630dc5e48c1123563182356c6ad16fe16cc5cc46ad8b8216d471e468d87ca0c3c34781770f061bec65c800317c61be461b8bc9163630442e091a6839b1e4c0bbc3e50d3e172c18780dd0d1a05dc3ce86ed039a081418b832d284a06cc0bf81a4839b1a7c3d481778d1a1a7c001868f061e02b41f285cb039a081450d862517c62f243568bfb15423154a1281b3061a0e140a3816906ea1dec42c93e910a205da0e6c30f0d1a1a7c347800317c631f461b86ad17f61d1458d830d0b821dec62a81cd148a3182346c30f0d1e1a341f286fb18e51ea63bd923502061e943d1851583b2145237dc6250df51a7e3c1955d0d3d1e4e187868f00062f8c3568c1103422fea34fc79328ee1e0c1f286250df60c3c34787610df231ac34f8c3717921d1458d81e928111e4e187868f0e821e0c1f286250df632e40018be318d630dc5e48bfb0b721e3e1c293648f070c3c347868d18e51dfe2e894268d5f1abc9d544c59d4213147bb47798212478212fc05b176e2f44585876d04bd1d3609a80008e97291425e47478dce49223a2cb1b071a2f223a0c78d0f1235e239fc73f1c361b2c657473f8d8a1b4465647298b7e16f45bf412182421d242ab47278b7e16dc58941218242487c5de86cb18a51c961c6838b176908be186822e8e470394554470b8b860b0a37fc38504d24a9c3a6906a8d230e1c1c28b028cdb0e0c1c48c908cd309a40d0447d83f6489a173c00317b9097e1c694f884af13a433940638e0e44c40dc400380061df403182e70db6097c25a840304ae19c2173c00300c611f4173816b08061df42b88025026e1e9407293fa85cf000c031847d05ce037433442e78806048a0b5c40301ba0b9c0b58e34894f129c20d4669862a08fc123866c84af189406e8d910c924fa412b866888fb11f4031877d00061e0406e8315047e091c0a0875f0c8a180600b85f98b96160223ec00300c611f433886e1136e17e2270c6450c01127e3ac85eb093e0b021ccd0a707321e820edc3f921f5018e3be800301ba0c5403181db0c4e1b6c79c84b50ebe08fc2708127018e0d6a0edc69103b6018c001870b062a190c37f469183b6018c06e82d50d22000c4de870b04860d8437986770e46414c4f993790b5a1e72391c76b0ed23142385c0dd05aa1e046d94063800626f43c0866b00c6191c34ec77d0d3a1e92031c0030c4a1df44de81fd298203741f2816300c60c543be87a30e160d6a245d4d700da1c5424546ff8efa1bfa1b0c77d22aa4a5c1b0470b9386010a33bc6770d0619e2383c05103711bfe09b86ff01ca018a1d7c62522020f349f441db80060c5438983e502d70374187877d1d221c34a4086fd0f4a1c1c38581db146e) (q (ReplayFast.packedGroup 6 0xd6458d8c47154202dc141876d026a02dc8db90ff120622842ac855f0e924de43618b290c7a080a1acc0b7163616fc62343518ef61d7a17ec0dd05f90cf63b088f3120a46f49bc876d17ad0cce8de91b717ad0c861238116863b02dc63e42fd837e10e41b642f796361a0c58b42f3823a1d7a175cbbb0fa2300a16bc71b0ce505de59282d70b8216d47114155816e016c8f482eb02aa2e4c344817685d7055434182eb0b6e16fc5cf42eb9cd216ec5c442d78f221e5c59284af0d5504863948120858f52fc1dd42c58d8a539a141c00317c5058e12a85f12982058a0c2c0b72a6505560aa8b8b0b7639aa0aac5b70b7e2e8a0a8c76b0eda3472090ce2d0b822e2a05bc05b00061e0406e806f02a202dc2e984bf05b611ac0928364816f01bc18781510dca000c3c093d7229a275405b81250e7a061433882c705ae16541c1868d038e529205bc15100de4f5c372805b288a14b4090828305f2507c0aa92272ad254e400e823b016e134a141c003061e054403786e507ce13d43ce85ad27ae27548a681850ce20b1c27282d7050616541c58e2b0bb62c42122c2c526c1071e18b81c683f71d743ab88050cc105460fd805b02a201bc28f8a0508020fc409280030f0203741b2837083f70544037805b061e091409281850ce207ec346848107060b1c25984fc83f71b9418b944503f509160a8806f00b614b428d81dd00b614a418784e300de061433882450d1a12041c18725058f166461886c918e1091602d806f0a3614b40a88317138e04820fdc9c707b5077623e812082a301bc02d815101a6035c29683da830b000c3c081e082a301bc372805b288a05420aac6e50bf613720a8c06f00b6000c3c0815503c20484297815082ab000c037812100b61e040fd8185066617c41b281dd1ee6055490541dd80de0c3c338868d0706120402d833305c614a400183e7249645e448681df10ea52b41a883ab085e288412f8725071e1b245f0418580de1b9418786710506000c1f3805b09ca492c3ce89031202242c45a88ab1192061418b89872aae175c0ee8f8d16220b8c0f6838b22f10616925890b119225ac03786e500b61a34240838326f206141718f8d0e7a166416384f518624fdc36481ed163106161c1924b121a21d41d59179071e06120fdc30f05060be409283331f1a13d491384e504be077c4a041e186ca026a0e3c2a306f106160f6832082a30374122893d027e00bc24681850bad048637280dd059a0fac39b40738c3e216a037c06f061e016c2b8812128ee1bdc24080730ce21bcc0e3921302a1071e371851f07fa3e34986925d05fd01ce02d806f0ae20484a3b80dd097e01cc42081c70dc6174c06b851b0e1a1cec1da89d703724edc939954880e721040e385d30dc603747c481e100e64fb41f5946e838f07ec17b89d680e721042e980dd0a92071c2d480730e7605f41794151850613942c9942f1861048602d806f0ae2000c3c0812102a250d43ad94aa82a304841878671067a016c03784c92426000c3c08365041a258c7728594824301bc02d857100b60c3c037815102410a0e2298c4e82a31b84a1a8403079251143ad87531c6a1e943d194811ede0544a41412180b60c3c03784c902420a0c91a83171e660bac299956905ef07641dd872f0f4d0bae175870d0a790bae3cd84590a92037417581c70a5a3dfc39d84cb0f3e4fe2141d21309021a343488594838f1cbc0f085f50f4d0486187805b00de13240e3944502422754141875706f213c4778832c85af1e2c3c48e990cfe3a7a090c003061e016c1f3806f0992484c240868d0d224de2037c06f0dc226f44ff80030f020b5c1b2924100b626f403786e125860b5ca228529061e04fc986923b295a123c17f810713e6097c169800307ce1d84925812126f2240c24d85ed0cae30d216bc05b00de1b84a22813f061e26f4961852901ba07843ce85f10b5a170c16b8f330f4a27cc3a9938707c2000c1f3924b120622842cf812180060f9c925890311424de40908cc4830b15442fa81850b550bc6782865b052b3f8c7e58f5521a909ae3c6878917f104fe370851f05b20ffc14a8f8d25ea18a4131406f861e016c06e82f705e214a41ac831d00de09ac09f82fd2772389c2d98e6085fb0c3c02d82f705e214a41ac831d00de04fc17e80dd04d6000c1f38e992426000c92593791206240466888df11560e841c48bb9190e2ab466c8cc919c60e021d0cac91b4236ac6788d951b7e28fc1c0c1470c3e11e42b686550d450bf62f08dbc80df000c1f3838100de492c481885707420bf42de8bb91a1236543348e4a874335742de8d5480df1204909806e8703484c001867f0df20e042de851087031204037c00307ce01ba18ec31d06b303747b685470be217bc0f0873a85e30c3c17b947709024ed490982f1061e0bdc9da921328ee120433f83810cfe1a342298bc518860e1425242f180061a3427182f1070a2f0a037d24b12064de4037866d074101be33f8359070601bc64945119abe39d46898da30cd2330a27ec4e30e4912063c687891ae214ea17ecd111ce233049cb8da085ef0c3c02d80030f0226f417b921305fa0d942e692410d190bf602d89bd05fa14a406e85110f361c9c39d870f0a8e13f4240472783c21cbc2f887a68a230c3c02d89bd0a520b5c79982f70f3a4adc2e186ef085e) (ReplayFast.packedGroup 6 0x7414f42598b664bba114c5bd08fd07e697b81f884074bdc11441e387220cba0c2cb55150207c45ce416182c20e2c1c18a7682c329e41c38aba82a34c941b54121824234d41c38b4e82430e2c1c18b3e815b1d7405640b78ef602da07fc40507e60d4a05bc4e90a1502b626f805b88160db2021c77b1e663b0c12a83770f4500e63118d9c802702b434380ff015a004c05b805b007204041c6838505ee010c5508bfb062e51dca2c857125520484352404380b602dc0568039002604041c682f7070a000c3418bdf17ee31dc3b6831728ee15c49548c431866492c48188b506f605a40c18e5f18b900e6001805b015a0c8417e80dd0f02054402185710071010e001805b015a0c8417e8043047e0cb2021c05b015a0544001832105fa189406e8293008504c61c28a8a8087016c00980ad026251dc332800306420bf45c9862501ba05844e9804300661dec079417b97622ef4a298bbe80872e4c3128133008505865c983e10d6a229c485833282a3004c0a887a900b602b43c081310af905463488b07071a2eca098c32101ba100c9cd81230f3608fc00b410197921a0c5e240ff815a000c3c0836501361e04001801306ca490407f40438872010c1ef40ff8de619bc5f340f38f3603cc3af40ad82021e0405b9535050603fc0a88003015a004c02d8aa10262173c2b88c47249624044558c55028e14fc593856b083a1764a1e81bf1eda0cb428e93452a8904c65508b1b070e2fec62a91bd1206228423d8c4702621d120a8c781016e04040019535050603fc056805b0ae20d945508c47249624044558c55028e2c9c20e817a8203000c3448bdd0eda1e0405b953501fe016c54d85711882492c48088ab189e051c29f82ad0ad503fe05b80ff0506054407fc0b70f0254d4009805b089202dc0b08aa118d646dc480890b1156232462a945318c203fc5fd810128fa2c6a0b0c01300b611243448c65153646dc480890b11562324627945318b603fc5fa810128fa2c5207fc147236e240442686530eda1e5c186839b067e0e5c12a85d901fd0406156925e81ff492c48588c9120222ac71585ff0ade03fc0f1826c8027000c080818500261a0c0b08bde830b1e245f041618006016c009810102c21a0c10181850ae22e4c5ea8bd30b7a0cf20c2c0030202004c3418bdf02c2097c00181850202058402d8b9307ca004c34182030ec223cc6b68bd680871894a32848f008613b433a418582c2016c00986830202000c1628bde82c3040400981518d120b9a080c16102020544009868900b6061463285af0b72316c12c8c3082c3016c2b88101820205440098689030a310434485b718c904060b0815100260614344805b01ba31042df85b10b7a2c5462d8c310a3a04020c2c1510eda004c344957918e105860c2815180b6000c0b08151058b100c9c7862501ba0c8411f82fd02820d420a8c15102c2097e02d800304bd0a4e3bd844084bf0c843c4878b0c4a037462f82fd0ef6110411f831e82a3016c0b08b9302a2138c02d80130d06080c9b2416180261a0c63b878900b602dc101815118ce1db406e816126f2100c2dd838105ed080e3628c7717260b120aac77b05ad05461ac805b0ae20544009868300b6000c06e878102aa1e241358c77062e00e20aac1510026016c00180dd0f024d941018683016e1a942de893b1865054602d80b702a21db40aa87490f122a7c58c8c45026a430a0aac05b016e4d940a8c25f17260bdc2df86a4802702dc00181510742004c0aa85d3016e016c06e829316520df49f1429380b602dc0aa829318aa0c74635878926f250bc2d78c3707fa009463043a181ba004c0aa805b08060e0609e9549048e1a7a149c38102ab004c05b8155188e0a0c18e876d0f120a4c63585b7236e0e849bc86c327c602cc833853f18a90a4e05b829318a90e8618e8789016e0a0c3b68b29146630da149c0b715420a0c02d8013236e2404455876d0f0254d4001853f028e15ac2b685d9083a06fc149851d1eda52aa149c31d0f1202dc594894b186d055605b801300b605545c982930d6e02dc1ac955d28ee1d049bc80b700060542149c00300b6055400980dd0f02080e19082fd0071055605b86a505060c743b6878906b205540b0c68526f1055618e8789016e0a0c3b6835926f216f449d8c36807318943bd875f026600e41b2839114ad00e62e7820502c646fc01c413380620f5c099412180b6048409180dd07ea0d4a090c5cf040a02dc1418c5502423db4a5685d914063182090c2052a8a07d2009c203002602dc02d8403024608fc12380dd02820484001815106b24de43c4831c824316b42b3401384060d6405b805b002602b40aa8bab05ee1e245c9812126f1055605b8013015a080c1ac815505261a942df813529f2058492542938026080c02d8b932aba02dc09080ad0dea31f20aac0b71541004e1018359016e000c0aa8293166e004c5d5429384060d6405b80030526349468b8d2d156e1e2409a907e86b302dc02d83590d8219dc12182d886b32e4caae8cb885271db405b815505261a9455091b7026a4de40b0c16112050a4e3b680b702aa080c02d8b932aba0d648db86f526f2240c73c874911420a4a1acc76d016e1bd457e4203816e2c6c1018359070315c402d4359816e0a0c18e87890eda31ac2dd93791652107c9f14203816e))))) (q (q (q (ReplayFast.packedGroup 6 0x3a9c1178d7c8ab31e343c48d7a87970f2c3d2428185021e8a2a8cac316022acc55c8acf125e2bfa29ec38b07062d2a29dc74b29f9099e8d2826709f510ae283842a8a733aa474e8e8b15f222dc6944523905a1e8a290c79909f621d43e88c95071e322a0ecc18f03b21e9228bcac3071e2ae2133c2671565122624487150d71144678b90431e860574849415b82b63cba0cbc75d0eae065c17e952b0f49116636c870308b204a439c87532762135a285c5230a2e1414191c32309ad14168fa80e50a0717dc9cc44598252093c22c4331866200cc69e86b90d7e1c5c13e44ff8a0e260a27ec6d90e0609ec39a93b10062093a276c053093503de07b837889cb1b748e340e183e2038226fc0e52969042633f8108870316f49d9426783ce2caa011c3810046057413344dd8b960b6a243c2e510f9120e243848289a74804a9b873481bf037c222433d881e0cf2263cf1f2412520224dc0690172034c0c94487870a0e2469f44859cfa16c47534483992a0e0c64e43f59cf60fd46b143df8eaa1d4c1ef44678eba119a1f8c3f11cca16d45c644598ea6116223fc5ad255a47a2109c6dd042511f63b1876515cd0fde2db8a7e832b0c5c1b6819507ed116636c84870d71114e57f8a8515da2bc45618af915ca06b455940e381c639ca223c78b0f1a35aa1fbc75b07ee0db2177cb8d1cca358c71782ef1cb9102e73e8b01175e3a9c4058d7c87ef1214223437186e21b4436786cd19690dc61b88cdb0dae39321b8c6d30daa32ea167c32f04820dc2039c6f100e5088611082cf16950f3e0d28d910f3650921dccc4917961bec61c43b5a6261e921cdc40b18fd0a2e1cd815d00024194145905c87373f14859828b21710e064f789f120e10d7636386c518e50a3614685030a1230da146cc6b0a0a30ba0cfd3250702097203ec4ef13bd001622c800506c601f42fc83b880fb116403e83b50aca24f422c83b5033e01f41ae812505190d7622c83b50aca00141b18581033e01f42918f23298d067e1da800507ee0d8c1ae84590fd6172c196839b063207dc0df83cd033d0ed603e800506ba11641e787eb0b96451c2418567060a152c49e800b08fa0ed21e7c45908a6050a1dac6af079e10fc1da84ef0c2d11f630a8609058d114e22c800506c617e21dbd3d708290a369eb94c684971c8c12541fb9546114c5f2407d80fa07ec146800500fa00c400e847e851b08fc005407d800a0d8c03e8086833f1d6c3ab81bf27d20a34401407d88b2001403e840f07f611fc323887908b101f6002836300fa048c043407d800a0fdc1b184590c02091c043400588fa0cbc0cf8459000a1b6403e419f88b253b426380550936134c1db819e8937026424d44c7800a12d40cf449b8486021a03ed14d098d0016002807d1de60ca43ab84d305d90ef61338b811ab232f471f819d84d205b4842407d800a01f422c87eb0b960ef449e819c877b01f43f58459077a24cc00543cf8d5e457c39d43bd879e126c1de407d800a11643f5807d00aa172ca76832b09a60db41c0879d07f61bb2269d411002901f622c87eb0b9601f2264d3db1566334c6458c9519aa333c0c38b2a876f0fec1b84005800a0cba159cc2b0bb630b2002c459098e0acc22c84c7076e090c2b98004898f02642c043b7898e0eda03ec07d0acd131e22c82b1035245342c044c58a621aba04ac6bb0d7a025419844bf8e22535a257d15f24020f3478844a58c2613fa24dc733106d082e06a80e504150fe637383f92209124ea088317088112061519442877b18541de43f786ba50444c743058eb21d5418241fb88b24dd42c085cb03f60fdc24044838ace10f43aa8759088610fc9f480e91eb1120606e8087024608fc123801687ef172c3ce808707f6103c323847e8773053ca51814283f716040fd8615077107ee23e84c503f60f3e1e7845d08ae3dc20fdca2d079a10fc8af80e9065649640fd438187ee0e0223fc35d06a6441c4c7447d829e0cba233c75b07bd116e9ca920125d511669ba857e88a7051c62b442f828e34a220ecf290f49102e61c847918c510265ea814718750fd61348cc687e316fc2d88b9a81c72ea46ba8d2901c63a721f2c4c10dd90f76a368c0e879f3ddc22d918c847b17249b640b5816a3c72084c73f1c7216bc72140b5898e10242e886e7284a46540288017047a02d406b81090926488a160c77d05810df62a4837d079e16a21ebc08f25f10af6049808f057905de3ca817687431d5c18d874a873750940a1840f06a50e5e0f68d14807328fc01c439184760d4a0fcc409004900d60fc92f7048600d48849425081e0db2058c13f0bad01e697b8243016244243ad831905d201e21c0c05b06550df62a4916312910dae121840300690d662e18f2286a331c43668c7c86670ccc1a4c25d264a0fec0f1433f857a460415f433d87f60db2199c32f033a0972192c5d11e45080e88385390659074e0ab915d01a6074c1a44035936e080c03c875b006906160c28af3219236e202dc75d00b507fe2e181fe86431b8c3bf431d8706169a0fbc3dd03ed097e014825e82a3054417342fd8eae2912173d32507010b5e99284be80cb148c03242c58b8e120a156c3150a410a7e017846683b718a40ed408d8ec20232149c54b09bd0a0e3c4906a802302ac008426d8b7653a2044c5c1011101d6192807484bf) (ReplayFast.packedGroup 6 0x39e03780e70272016c00a80050eae0d3c2e2845f0285038e09c81e7029654d2039c1970025016e037875d02ae065c0fc80e30b8e0b14a3c805b00e5038e09c815703f254d49eb80e283f3055c0a581f882af01bc3ab81e7032e07e40ab826f00e60c6c3ae85c506e5055e0fc81e702ad07e609c953483cf01bc17e80e781ce065e0378139032b07bca9a413980de1d5c09c8015032a0c9c176419580de0c6c09c800506320054174875b0c9905666368c3917fa2c74283826c827301bc0ac81970466091c49d8195002602d409c8008816b07e405a4195aaf606520cbc6e70eb6192a0acc06f0eba1d5ca70831b032e079c119822d00260bbc49e83f10bae083c2798158841f15e434d89e712ea27dc10790f887e31b8418d875b0eae2754a1a84c31126069419e8467095e4e543d042ef80260022116c1e700de0c6c18c875b0db616ac268864883cf065c0378f3900e61d7407385c528f20cf4012419780de0c6c17e8197045a004c26181a505de079c34d857e85df172ca12422d832e091c037831b06321d6c36d85ab229a0bba0cbc06f05fa039c3ad86db032e08b21eed57b067a08b20e2cc6d18f62f945fe8c5718922c7463f8c630c3e14fc0e243bd8db6004a1bec23f03fd0c8e2448bc90dae30da177c62113950b0e2b881f6854314e474e8d7502da2ea20c3c187154508be90891fb0f4d061e9ed818718d9038e0d680e2844308241b240e78026088407342098ae20012071c08d0026038a09cc1390af100260048c80840f2c6c1508b0883ff11dc34a4073802609ac63f8c1317960084365807281c7038c20593bf03fe36dc5ad8cf31b8a36bc69f8dbb0ee2186c0e241ff80260b4c058409783da025a0d6c27b25e24a04281415785a604fc00980e781ce2f2a09fc6d90e0604a43a984d70d724e6427594ef0bee00c4072827c81cf318c58e85b501cd04e63709445027d02c66318c6d18ae176c05840e798c631fc58e8c5717ca2ff41178c388163318c6248b1d17ca17945fe407398fe31245f28bfd04d21d94290400998fe31ec5e58bfd0d4e0022037c32b00e601bc19680e7016201cc1b280050afa17ac2e185290c2e07fc10383eb0f4d039ea9a807300de0d9419680b103ae15f43a380050bd6170c82994fd0b46191c36d950b02ae062c01791a3295a4ddc23940b186ca00142e28549004a27541fa840307fa05c41619535228e24d41be80e7031501ce0488019011e033c06c92ab122208248fb83651e3226ec494406f86560cb41b2800500de01cc0d680b10afa05c40c888250b4a052c29492bd02721064921849118fe07ec1de40b1835a0d9400286e1127a51140588365000a1b841f884470442052c95b83670dde151c9f787a50ea64e1c1f0856d05de39ea0d6c1ad0b4a15f40a58139002506b61b280050dc224f4a2281ad0163118c05841ad82960d9c009407380de15f403995348213165457c407380de0cac1b283a3065a24ec95e8109002608841ee855f035a2a1457d8ac315722bc40398ab2835b0ee458e415781ca039c2b4410986560d9449d832d048e08fc00286db02121c5c8fa848b005e1882084c6db29ae47d48fc80d50f4e181c1dd40a98152042455886cf154d042636b86d115c502a608086d70da22dfc71e90ff1c5901be1958365000a0cb42b8832301524f5c0ab810900de088426484530b82061c7428d6f1d2e3aac5d281ad1c8d055e11f8247286a05042f083ce815354d419583650646055c0028571065a005c054848282af3ca40ab4483847e091c0a0812d079d02a60c789710151061e6318c5717ca2c740c38bfc86470cb41958365000a15c4241832309e254d2084d3d302123902282d1fb0f4913c61958365000a13b620184b489131b443678bb8890713c48fa44638e0608fc31394d708c612242824017847e091c00b84030b0104e609484590ea604e21fad4250b49079e00983f519ca1d940f3446388b2142c26b846323e9099e03484ed28a9079e1f885590906244c45385170ab20fc413381e6890f14f45ad83871a7d12161fa84850b62348c6b584871b6d17be3b9853f0c3a12721b7c77306dd17b68b9802501fe16022e8c5eb04a917362b7874b0365169e3c5878d157d15ae40986c721d1121e669892f1d490fd66b18d191b4e331c73e83f5090d102e32f808d0ab200846b18d191b4e0fd429040e39d3a3a2c07185db1d51038e6e185cd01c501ce186816d00e5079e6e58baf1602079c20545178ba2169a133c2d3068e099c47d8517109a15aa2f0c753083a076409645d196b62b3c09a8da68743173c19583a1287117366ba838f1a5117067278eb51aea2ea46948e9d19ba08bc74542ef9cee187c17745ab8d7e1ae438b91f4898729cc4ba89f7139a28bc2618a5c8a4314f44da88fa89f7111ca068dc319e637146cd8da71a7e36dc1f6861b0ee20c342a0849c868f120c27d8521068d00067ea9035000116a679c85e928ed165655c8ac3061a16522d3cdaf229e369a29dc5eb15d21d743ab853a8b3f1904512861b1d75165655c8ae515f62bb457587710727186c29f839289fb40949a1436786ce04a427e875309ad164e0008eff02ba3eda2b7c60b0f4915ae0f3856a8adb4efc953415782ae02a63d380e5015110be2178e8a8ad72ce45ca83ef1695157e75f8e591a623a4c6748baf0d5a)) (q (ReplayFast.packedGroup 6 0x322c68f8385035634bc13484790a1e22e445e88e310be06cc35481690e9d06ae01089ff0db61b640cf41a38042016c00482050b9e001410481870bb206620cfc1672a6906666248aa318c6280c62b4187a63a08147b681630a5614a416392e10f4e1c5c181405b8042016c2ea92ad002505b6010800902da475c8ec92a90baa001414983fd0162159c034875509720f8c0cc84730366208485387a082db1dec2ea800507fa159c0cc81b30a0a1c643d14067834603aa02dc06700b503fea60877b000a4c942e9884102ce1bb416d80ff1eb24d140dc84610a0a1c6433a405b8012016c009827906cd016e02d953282a350e4a2a813f80a204f2058c171136d016e02d821d0025016e00980b10042002448880c300b601e603c800480b738941b3832300b61e3409f8bc50f1e2f7a09fc05b06ce0c8c71287690d061e341e38bc880b70d9c02d40c382a2174c00b40b180420ef44ff4095990230e46368c6318ae030c63f403182a20d24173832709c10026004830f012a00840098009276a00c409f8365016227cc27d8bfd070602345008c7b17ca30e46248c6318fe065c3b8830d0a8210d209fc009061e0254010801306ca002405893b5096605b2018c02106ca002405886e113fe32240f18031005e007c0ff85828163101c1994009812a0024040c0130381002601080950026002409f8187016247246098013090a15ac4f9808d06ca0d1c0ef8db3293e02020c3c021016224ec2be413f812a00840098009016204fc0a1c9f317fa072c63a413f80420024058857d0042173c9b6813e81630d9419993250ba652ac167843d037d0026004953481370d940cf4009804202540098365013602c42ea893b2802078c1fc8233001102c604a802106ca0d24009809b19ca02c209fc365004236cc12383a080df050c0378c72812b0d940108187276a451c27c86d90e06173c09f82cf03de00bc00f8a57012a0a8c13d418782ce00840d581870af906ae1b2833304ba1b7c43c4187804227fc36d953482db4fbc058413988320cb2058c55918f62f945fe8c7f1892318c1cd8bcb0ee2187c3b2854104a101be367858480b72fec3418bf68043016c1878139004206ac5fe4021827205b40c3802100de016c0f081c501610786037955d00b5061e09c806f006a016c0e2856b030e17140b691f302ad07060e08aa283570e1c58e40b18ad602c20c3c139030e05b602d85d100b601bc8e48167035604e42ac8bfd02da072e63f8be518ae3124631836f187105b602d877b03b201bc0b382dd2392123caae81391d6a2ea474e8e4f02da11e420e8af9085e422a0d5c06f006a06aa0e2c62d0dbe1c4435d9519039102c6046855918fe2f945fe8c57189231d430e830d13b901be03780b10af906763ad850c80df016c3bd806f050210742e881d902722f2c63f8bfd163a07ec0ce8c6283431b443668bc28163016c187813900b606840e28005002a02c40738186838b068403781390aa207066368be517fa315c18e8c12834308240d041ab8ae2021a0d0c13900de016c3bd8281148a07640acc301179631fc5fe8b1d0d4e318c134816d21e904e6037801281cf1dec1a785ec8163100c9cd938f0f36005a037c16700b5019e0b3801280b7016c033806f0162056479185ad035604e40e080e70ab2023463a81c517ca2ff427381a08383016c058852f02b106ae17c86e5000a090c1e486930d4219420cbc61d0c3e31ba0acc06f00ce04e45fe8c49163a16fc1c38158832b150451a40b180b6019c03781951e4616b40cb8013090e31fc63d8be517fa315c6248c13061a14fc3b280b109ce0c443648c38832f004c07383591892456c3b280130ab231fc63d8be517fa2c746098c630c3e0c340b6875110be0bd20cac05b03c254d20acc0e70ab231fc63d8be517fa315c6248c810c3e0c3429f8765068901be02d80350272056479186e5229a17141508c6d00de2ff20acc05b006a54d20abcc7519022a8c3b181588273004c033c05b0dbe019c0ab9053032a070423f819702722ff45f28c750f1a039c0d0c30d029b31ec62b8c49072630e209cc05b032a1c0c36f815700ce07040cb905308fe06840a6813917b905361f381ab0cfe16640a68b1683572c54632941f072e302a0cbc2431ee906560ca805a82af016c0ab8195821254d20abc15700ce016c79184d90bad055e0ab819502ae016ca9a819703ed06860ab868c832f1c0c36f85290e7204a43a984d705460cb20abc05b0213090c79c406f81ce04245f2406780b601bc03385c500e73c8ca9a406780b601bc36f914d00e60a840718763088e016c5fe8c6d02ae347c6918cf3167215142ed816d00ce1b4c3668d0d064a34c20abcc6d01ce0426631876318f6315c58e861b053901ce02d806f00e6038c08441438da61612084c6df229a0a1c08481398cfe2f7a084c3e70d3252c40848bf1168a2f9c5f783b3160d0426084924b12022434426887502720e0c1c781a11a2a0cec1d58689043607cc94f41398e423b6c6024109980e0e5c588407380b601bc36f914d00e5038e13c953480e7316c58a8bf5189e072c632406f86d6090c002836507ba0ca202dc06f00b600540718073015a15f2073c0e71a3e1dbc69540e78ee21dcc747407381c604e4039819701ce15649e9810918da30e45e58c5718922c7463a81e90355) (q (ReplayFast.packedGroup 6 0x1a7202dc00f008a010c004831522121df449d806d0cb20764a76805a80db55eca6b84b500da1c540eb8ed880bb1964071404581360204004805d0afa07f42bf8045062a1df43af91c90a3a02e43168d6705ba0cb40b8824903160144a7e9171098102e68e480090efa0c5419684e50b4a01ca04dc05d008a002418a877d0ebe010c119809b0c5a000e00180b8813700243be8043044a01742be83150ebe07340fe804501ee026c4d4834107b503de2d2863708b254d2071c1d9016b000c0ac40a987a204e2040c05d0afa15fc02280090efa02048e484012672010a040c05d00121df418a83d1008a04e202ec0090efa0c5402e9261010101e6069940a80bb01742c0800f001253b418a8043016a00942b3844d0f3602a403c8e910e36108438480e3057648648ab847280f300243be8581008a0c543af800f29da01e491780c280f318cc03c80e305764864239824f0ffe14dc8ab40e387c61de423940c38efa0ed41ad40a9801202d422680250efa010c02e8045062a1d7ca7680c30c5a0c3c90980a8818700243be85a5062a01cc0d69534816b00243be8043044a01742c08045062a1d7c2b283fd080a0924791809b0c5a2ca4054c00302ad026e022953480bb0114004877d062a162c1e8805d0085020674888811c41017611280550492107caa9405b80260562022c009008a15f42c0816b00121df418a875f0c4e02d48848059a9da000c04d404580120c54021877d0ebe190c34e400f8012003c85e877d008a04743d2404580120c54007877d00b20d6c1b088810f45003e0048315065a088c3be842500120c540079109065a0a8c0b3827b2a69003e004877d062a003c1b090bd26e20d6c414862d05e60342007c7db00121df418a800f0eb2010c8fa80e50ab5010e3358008801f1df4291875e8013002418b9411001e00141bc8043138e3fa4022811504e609d425583d3086e016c28c849f062e0dec002805d07be0fcc2be405b93fe0a9c970404580120c5c00780431fd2271c1bc80450a321d542be8005062e5044061832d2a9210144a7404580120c5c021800f008a08247f48005030e176410285cf00260202022c009001e010c18b89c725c2504429289ff0db6067a021c009001e010c02291c9083e15f2022d107008a0c5c1bc822300b615f202ec0cb2021016e49d84e50206016a022c005269a15c400283fd062e441c125844c8087002418b800f06f2010c07f824105560a8c1dd9569094a04943ce831706f209cc13b837b2822011497285d724220f540c485970146153a022d569229a2754908822f0a321dec38e404381c6002418b800f06f203fca2180430a0205bc069822306f600142be84ed0492011429940438012040c18b837901fe038ca21804300ba18149cc4043801e001400481030ae20c5c1bc80ff01c6510c171804306f609940b780d30a661f1c313875f0ece05dc95e823301522c741dc8aa2815302a417b8101071a0a6c41e846c81c7003c1dd800901fe038c9089569062e0dec1bc94110afa03dc2fb8597008a005c4a740f7801203fc071857d062e0de4111820b04fe1404ab4837b202203dc265879d0a66159425a40e3862e1844305879d01ee038a07fd1070011039e55085071521038e7998ef70f4d02e663f8c3918ea312462b88d300e1026e61c8c81163a304c63686a7085502060cc8be480f3542c03c407da2be01f202dc31700b60dea03cd0a70d79017618b893d228e3ccc1bd822300b7137c29940218a8a07b42ed941b100d005635784730015003e237800980b6002427380790042016c004800f000a00543a3805d01ce15f203cc02100b64ed400487472a6901ce11287fc801f008402d800906ca026c007857c80cf08dca1c405b80b601e401080090b920a7c040800500e6019c2be40b1861a0fb42f7408d84760904193844080e74c94039408180ce016c03c808080e70b6c20283f3072200ca033c0090ba2019c01080090b9201cc02d40798042002436f91cc80cf008400485c926da016e02d800900f2019c00480210666088407340798042002402d877b0062019e2e8857c80bb058c0d3405b80f201740338021001217243ce86c3002a001402d8c6d17ca2ff461c8bcb18f631d418687710f1a16e41c2808d18fe0534134802507c2515422f8169065a0dd41198859119e167a046c079004200241ca953480f3019c010801500b6030c2be406780b6070402ec0210012172400991472a6a1b6c8e6405b801200842f5805b030e001202dc02100120d94007c53b0655002602d844700120014010805d276a175495491d9255a339400a80790ef6019c0b6800f011a2ff405c8c7f0c3a02c205ccaf91d5234a474e8cdd1d160e1492d945281632f2c1c2826929720a0a033d4c1030e0b742f8806680f3008402e93b5255254d202ec0b9061e008400481430162016c03c86870172038c2238bfd189231d463f8c3918c615049f083ed08f203fc359805d114a238c48a8369276503fe1f68c6d287e23b2071c40701fd02e6010800901621a1c0029535024a14b428d81dc80f3059c00480b100f2038a058c0210012050c00a857d0ba6030c05880690172034c0c98200817302e4939813e8287016c004802113fe08240d186e90dbe050a0d1c009004227fc36180050b9e081402d81870bb2068c6768d0d1a46) (ReplayFast.packedGroup 6 0x31e2079c963051a4bcc7a740e397b6051c626409d82220c1a010c00506ca008c010403587c652440414023a9f64912010c00506ca00d40118021013a18247f8409d8af6047c01293a3294101de5e78147180900d60028365004600843ba80350c121e9201ac77501fd008e0a794a302450086002836508b601dc3578021000a0d9422d86af096a1dd420e8123048e08fc12183271276008c4ff85cf28721b84321844101e612f4034813680471dd407192bd28422a3c0118c14804300141b287750af600c40028035085a12d41b28775083a047c01281232842091c11f8327079e4af40a0812d02d207640938ad7158a2b4c5688ad5154a29ec04e8020824f008c67a8dd31ba222dc6e74077800a0d943ba807701ff15ec19e84e1065902fe8278f4f02ba427a03bc00506ca1dd420e845b0ae602fc2b78a451276104c90e84bd00ee3ce42f48425284203fc370841b261a27fc98487a50bb204fc5e88a8f1832049c60b413f8c7604e658c8b0716222c0c58690b1160903fe00283650eea15cc522893b0ade03fc00283650eea02fc209921d097a01dc79c85e9026e1e9406a85d924e62f445478c19182e06c4093cf8f161503fe49d800506ca1dd42b980bf148a15bc20e845b0826487425e80771e7217a418080ff0a2204dc06a9273036218ec10340ff8b4e2a3454a8a8b152e2a845488a930706151407f40bf82920c5c49d80be824b4e5490087a0823b04b41ab411398162a6c58a8bf52986316a081cbc305ca31ca080caa1150e0b945464011aa6e1114900801081ff16f408940f780023c1422580cd819a43940668fdb207503c62ed825881c7073417e8440812f1e2c04b40d98f16176c472949a81a319e436886c5178d031e6238c6116363044062d4c317f5030e061949d187d030e2d794c48173300c2db8c0880774f8c01d8370816f16ec1fb40b395220fb4549409b8f1a1e2456040958a7e1dbc24e40938b8a15241378372810f11d413286be801f1dec00740858336000a03dc24d000501a69d3800280b71d9437f40438d9e0212016c533031d00a63c687891ac1009e2e9801b00d1004e3c0800280234bc439c4009953e2a1c54e8aa100f62a2a001c009062a000c02d80290022504485e915502fe004c08a8275016e15f2009c16728ed004601480090006004c2ea801129da5002008c0130006009c05986eb00120b542ea80290efa36cc8a981b70476074410880d500220444095897308462182013c00900060c543be808700120b5400180130baa00a43be83151b661634013817100d201449bf835a804f000c00480290efa031a009c0290012000c01680130b923c8c049802701b2010c0a982ac812700b4009800905aa016c001877d24b236cc046824109d218b414f4043812650043cd83d68027016c18780290006004c992857c802700a42be802d0086016c00483150efa090411d81410ebe18b400185d305b60f840148013012900b60048003062a1df40168087810e0cb4018834e805b002400183150efa00b4043c0290af900b62e9832d006205c405a402980b6002400189ff298200a4a0882d528d61c44078802c805300a400185cf00b60b7400494c103fa4cac1a540298172016c16e8009298207f40018087008605c4014809103260d540d340298b9e08dc9168249005203aa043c9ff0b9e1df4389809b0b4a05c404386ed13c617ac2a984bd046e4ce205cc05b000627fc2e780090efa0c54a2c86250dd224ec0798043047e02e202dc00900060c5402d90bd22aa05fc94b80c280b7031402d8003276a54d2062c05b2552000a02dc0090006010c02d80d101c6031407b8171080e15f207bc0090006010c02d80d101c603dc2e9857c81ef031400480030086016c06880e30efa3c8c05a834f0af9038e3be83150b9e07f4259893d0b4a05c403985cf2656019c05a859d06fd0346a9a80c580121df400180c5018f00c42be40c5808608fc121800300121df418a94590b9e27fc32180f3017302d4995805c80b700241b08043000600243be805b276a451c38185c90f4209ec8fc81ce80b70024021805b2a6902d6033806900a2126a02dc77d062a5164121823f0db6189c02d80c70ebe049c1ad409b93fe139436f86db02e207f42e7877d2656019c25e85eb05821c5c142408782e2173c1a78069097a0542040cbc10b6e2eea007c62d0932003a036c35d06a1016e36d805a80bb11dc220405baaf60cc202cc6af008b1824396400f8c5a016c3af40038012003c8aa80028057009c0158552802f16942194003808a000c2be85610ac6005c06e82da802f01143ac8017000615f42a4830f0a9a064400494ed001e016424c80b480b3000c02c800880b7034402389be8007005c021823300120c5402d910902ce4724001800900b60c5488480450ac215c4791808680b7010c02d81710b4a0114004805d0cb2154a02ec00900b61df4022801705ba0c542b882b71272021a02dc00f002e12fc00494ed061e1df402e4017808a016c2be854d0ac2010c0048315002e54d437e92530185005e06e801680b7010c02280090efa0c5402d806d04824724040857f2a6a26a4372834129021574a414081847609042a585630a9a13742b8914d098e4824067814f00160314357406d8012010c02d81710b4a011432c82c30aa5016e004805b0dc2)))) (q (q (ReplayFast.packedGroup 6 0x48e1878022822f1c1c00187752671044e2bb80028217260c60141038aea000a07fcff10af9028607a89970141030e0098aa2808f166c0238a5f042601e205cca7127fd0206040867b09c61b8c0a291cd018502060a28081050e044ca3b8103021a02e407f811301020b9443e82690215044e2718423028903fe07f810f8efa499c001410da6ea000a085cc690b6e3112081cbf30b6e2fb2040c081028a476427140ff97aa16dc5ed40f983060c5cab0849281ef0114108404fa07a413c81f8f1508ba013a079c6cf09fd03c63689467239503a63ac875b0259039676994ea81b7151407840c7818e11542288f4e818f450c22e8f4a818b51840059240816f18943bb93e91eb203a4170843f227502be00180a7813602961af800a81370264001405f8016026202bc4db00bd01062679540804f302c0f88c648033000c3ba9107065e0cb41b1875d0eb60c6c18c83cb018a036c0df80e50ce6055438481c90e3202dc04d80f31ef2193402b800b0aea15dc232858f00320114138401982221c24036826b00ae176438c80190a220104a4f80af014a123402c822b19ce00d4010810305ca009c61b8c7d06863182020c967022205142ec87090032031c2fa822b014e197402c804129d631aa020c041289d031e07b80c70e5644fc31f911681e73fc400140df83e253aa05bc4690015026e196875b00061dd41978319037e0394339871902aa031406d809b01be011413887a51ef2015a04dc32d0eb6000c3ba9107065e0d8c18c81bf01ca19cc38480c501b6002c0b081c90136045c2ba857708fa2a6405b84a312c653aa072cf8b2489037e001832d037e441c19780c501b60c2c1b1949f0016045c2ba857708c211f402b80af02ce2a2454f8a8d1516138c543838f0461036e06e836c818b002c21c81be815b186423940838132004c613405f81f2017a029c291044901160ea8ff08023039400840319e3e0e62013cbed188a30a461e838326e500866158c3b189e314c1a18c4a8023034c183400b800a0d9400887770042002c0188625015a036a005c00506ca008429a8011001601148838026808b14d43bb8327008a01540a1824926fe089c0414045aa921d640564027865a04f44db8319037e0f347bc80330f6e132c0298026801700141b2802100221ddc022814f064e283c2bd87770282002c16e80de80fb0ac4180404580420cb418d9107000a0d9400887770af6173c2e64021800a0d940088777004202b43ac86250c5e011403e8055082a107c99c407d800a0d940088021015a18bc1938777018a01f415b40c5800a0d940088021015a1d643128045089a15cc0a7800b061e1312056c3270eee079404183051eb203a415b404580420c9c002836500221ddc507857b00420c9c002836500221ddc02282dd056d01162bd8021029e004400580450d5d0086002836500221ddc01080c501e6048c1fd840f075e158c0568352818b031400840f3804200141b280110eee0cb43ae875b037e03cc1e6880327d203a440240f38eba15cc002844d00160c3c298820d01e5031610f81bf06590086883832d063615ec3ae8011000a0d940df87b70e16036c005830f004203dc062868b1541031634580c481ef044c62040c598c230440628c4681bf0adc35740db8eee048c1d7825f04b60b840748803227502b606d880481071d7c09993e8808b182412a40359806302c6008c0f0686301a010cb1b0d162c5200ec0e92695004606e8011064e03fc010800506ca1e1400e805507a20edc9ce401d842a053c01a93d7004a15cc005801d0d5d00d610a814f0af605340054011800a0d9407f8021027e004402293b5006a04f420385d3136e51543ce9147145a158c88387850ae620940da826702fa09bc04182990b41020ea2a808300a60c246b280ad0a22016406f84fd224e0a2488b40df88ba11447b482891ead020e0dc8337010602b654e80938d022a6a041c0591e021174145405997822ef45d88bb5063a2eca022c011000a0d9402280832946034c012857329410116008800506ca03fc01080450f0a016488380ad27ae548cab68093003902b602c800506ca1e14022801101fe00949eb801c80cb1cc4922401d803a1e9202cc00506ca1e14022820d002204fc07f8021220e016435785650ac63c8c06f86e3015a1cf439a930d0ebe4a0417f930906421ac42c3806481bf01643579107000a0834a9189312ada024c0ec80658c762c543408b1680b3110c269879b0879011600880050ae60d92008c0110af5007603c8e3a8023008407f8011000a0d949da8035027e27fc2598785003a11149009537283100762088058802304fc07f9107029200442bd8083021e042c10f83e3294649a400d80d3031603dc06a801d04fa098400f810d01ae5434032873d274252b449a8138802315ec0a4813f000a0d9407f80210f0a00140a5841100221e7402286af272a037a008c79b0c1e00443574149827e03fc0a4857b01fe1b9479180212392104430784d30d5d053635786090e5a20da0a4c6e507c6020c17d82be812b187404a4143864e08ec3c291d902c905064ff861502820ad40fa414193fe18540fa84b92a89027619b80e5013900d61f18083006a441c19680d30216172465f413f8042002a07fc02101fe002a093ca750b7e2a4a088c7630eca310207fc1af0386) (q (ReplayFast.packedGroup 6 0xa6001877501360d7c057813b064e11cc02d8003015e026c3ba936706be04ec2bb84490e3e1e040148185000a164c632807f166a2e445aa831d168d01fe46d89d08053000c3ba9367013602bc1af813b0a3e55b427a85770aea02040028029010601fc5f98b33171e2e845bb878d016101fe03f83ed12c6024e84c8f4902ba412203fcb2f169e048403f8b3e81071d8c001877526ce04d400089d1202e18f41f6815f185e048413594ea80531d8c00187750aee15d4040956d01360d7c9b38c3f0052020c000863d0215020e69b8b5116822cc403fc38f01c1016e370823f048e192407485f280871d8c95a40138f36113ca2285de800b024c037800915361a24551867d153a4674546868b0106004c02d80050d9a1d8c1f491d928c215d4545810115120204ab240138126004a002c09300de000c002807f153100165488043153e1e24049806f000600140048a9b0ec605544538099152a029403885751525010e049806f00122a6c0b380428133000c3c081428127000c3ba80930aee04f43c340939532026402d93b5152216e4049830f1539026602d878b0f122a5c1ca8a9e8127002454d8a910da600143b186811226020c4538575152a2a4c059921e80b700140048a9b0ec6016c09380990126000ca30919d0352053c0a980a68127000c54e80ad0106002404940ad8132016c093800500122a6c3b193752ada15dc053ca9f1532258c3c486c729d502660018781016e000ca30801312c6002454d800500b6049c0378a9900061b343b1809929d61e343c48a8b153e0c5c007c1c92a32003a04cc06f0012010c54d401380de004c551807f80122a6c345807b8aee020a02dc0131546050c05280130aea2a8a021c67d15390016002804302062a4a021c05b00262a8c002814300860d8c2bb8a75151a0fa406c405b80262a8c002800915362a4402d8a9d0cfa01bc0a180432ada0d8c2bb8a75153e2a341a18383152e1034545405b80262a8c8ce8a8d071629d41c48a8707062a2c08a80050aee2a643bb855500122a6c0598a9105920c3c54f806f152a0d0c4488a9708ea03e43ac8a4280870e1c1c58a8b00f62a32002c005151a0e0c54580c500050026089804300fe10a4021807f23b22a1c04c80ad0dce2a6438f80a715261d9404080c30d321e24a3b8a8b070a23e447180091726274c04183e10a12016ca3984f680ff010c0538a930eca02040618a9914ea03940738a9f0f1201fc5468963071653aa073c60d0af5039604c86c50da22a7c0848a8680ff010c05380c306c61e1c2bd87530231010e54c80990e3e029c549876501861e0454880e70d9e010c53a807f153e1e244c18a8d016f0d8c0a1407f818624b43138f3900fe1e2c54b877503ae079203fc4b507c23ce411986db0c4e010c53a8a91014e2a4c3b2807f04862a1a021c0a715262a5429f809915221c7c54c80e70eca020405b85fd118a228445a855707c212d454f878902c2010c54b823d150e51dc09840b7814e02da06cc383151502de2ec80fe8133030c54c8099152902b636786d11522476454340a7818615d40a580c30eea15d40418a9914ea2a5404c80a7000a02945468963041a06a454e8125084e3b9c77485e6814f1b3c08f8a908133518403780b7014e053404c86e1016e4dd43c28687015a11ac39e930d26124f1c91d80b90d36055c322875f025606c2056c6e1239a1a1c04486510c9202b412386290a36074c64481a501d205e4a4640b78dc23c4409c80b6814f01bc053808126ea1b84ab5805f011208344b180d914ea2c1458b8b090eea04ec18e8147160e423c32d909b062e00c206cd56d027603646018bd5188a30a4549838b028e1e2436480e481b3058c546807701b1058e3b2838b24f211ec5488a9f0f121b24a7540a78aea029a037c06f02ca30440b18be3002632040898c6b018a31545fd831d154101be0b28c11022631ac55081f102c62f8c62a814702d2311c0378b1b01b311ec09a933480df044c0098c8102ca30446358aa103e2058c5f18775083a31540a3831d17f605a4623831707d230dc0378ed501b21a1c63980a907da426206ccc470eca044c0408165182231ac0f8801319022f24191838929d501be08981651822058c5f18aa118d6315418e8bfb002632041f48169188e14fc3b28081010a01a418b81470ee61dd44d88fb504e2027403786930b5251645e49477064608fc1c4862708820364630406f82ca30440b18be31542044c6358c55063a2fec042950f013a3ed40348271186e05a4623853f01020c5c0a3801319021dd420e844918e601bc05483ed00e23b5c9538fbf1e5e42d444f8297074a00dc4268245067105a600985751901059600993751901058e0099461190105862d9868e80b71e2402d41598a2a18c20abc24706f905562dc92c682a70d7c2bb800a82a3101c0058332829b052c089857a829702941a44083810604f60528002816f1b8405b8f11029a0fec09e40b7a882076c05b408982960b62043c031290501fe03f80870111053e36c870112fa25dc39b414d816e48e20a5c3ff1726147c05641498aea0d9416b4113822602ba0a2c27f280641e20a1c099154502b620d92190dc24e1ca4183d90159050602a84150aea106209fc3b7275104f64e99239073e015499f413988c20e7a099d4c11eb104b61f7884f272d) (ReplayFast.packedGroup 6 0x214a508002807b00dc5f98653007a01a418b800100061dd47f8924506f604dc79d8158807b00dc5f98069062e194c00080030eea3fc4922837906f604dc1bb8597046900de002838f07060e8c000806f006e0eac00f86870cfa319201bc871005b21441f78c4c80532ee41728c00804b0114a874021837206c43d285c90191007ea278bc080272c145e68bd50c9e2f62004c00100061dd409b4001861e0004057800307c6004c010877526ce00247c692cd0e1e4c22004c775126202ec05e8473003e0e62000c0250f3a000488386c3006e000c3ba956d00260a04010936705a6026c1af841d02a6002c040800900020014135805912c6044414794eb01c50096010800301361dd4005801302a64d9c05780250bae3e3494094a0804b1e6c00980032ada000404d877500160c7c0a28f3306be4d9c0a980090b8e484c196830b0059002e1af85750015004e001956d00021b9415e92450e1a1c3c01482cd010a004c18f833e802700840018f23000255b404d86e5057a1dd41af8009061e4914387802905f61a8415283e30e1a0b34042813b008a01941718123050e0cb43ae830b26ce00140098093007a009481e8f3d02ba4232012c08b04d6012431f821904722c546378bdd18e22674605804f17ea206409a812f0c3e1dc41c787ab18820ec41df83c3078a1134012887109223bac4594013800a258c009807a807b4104848815d1e8100a637282030571002601080010dc2002425380030012000437082bd248a1c3479193ff0c5619447ba802105f60b343508085067d0026001809b00021b84328900106be510401193ff0c561dd49b3802102263dd438f8781028a00a49e39281248a01941f5810702761e947bc820d0c7200244b18593018e1a5c46d88d51e823cfc7a592890596086c0f540298006026c1af80010dc2194439e846b0015008600080b90052008436c811328ee026c001877526ce0d7c01e814902a100f6089803d00020cb201bc037000500f6001809b06be000400c830b0db21b0c01093b50eea4d9c016c7a50bb200b201bc72f248900b60408005022209ac02c802d1816303c6008c05181a300c1f68094805b09ac0168c4d17e62f6c0968c68805f06cc0229406805b1bcca2e402980064734ab6802113fe51dc4f993b524261e742e985ad0eea4d9c0028111006a1bcc06f8017802e30ba010c00300021b9405c8f230b5a026c1af830f239a4ed442084b30eea4d9c8838129248a1bbc0028111006a0084015801703e200a45fc831d17c100a600187750d92065c2f180db17e1005e0018c3f18b231941a18c68802713f422e845702b63c6a000c00301360d7c00580130006026c00093b5064e1dd49b3956d0aee00a400b802f0f361b94a3b85a500ce05c405a83130f4a259403981170e120cdc39d401780061dd42bb8001276a4d9c29680f7002e1e6c3728062802f00a4001877526ce026c1af800102920c9c8e6803d0ebe00dc0168287002d00f6000809b00064734ab6877526ce0d7c0a48053061e00a431b85a5050e00b401bc0050a5a000c04d80010a6a019439b83eb010a0d7c8e6877526ce15dc07b847100521074ab68149276a08cc28880350042009c0f883a9005630fc1148c68805b14b4001809b000214d4032873707d602141af8123239a1dd49b3857701ee11c4014841d2ada05242248013276a1c7c002803500421444049802b005a051c5ea83ed17b900b6792908f007a0912015cbeb185e0c745e940298006026c1af8775083a004c00085350dc219249228157005e1c3c31a80e8802700049da809b064e000c3ba936707a202942bb846b02824f34370824308361c348e6928105bd000604d800306be002c00187750136000401493c10b8e12b425893670dc6471c9e4806b092a004c02a832707a20d7c38f84492ada3e340448461259a5114986841d00a620d42408709049201cc14382fb038e00ac07581d90376046caa7820d005a258c08d8047008200dc12990471fca44e401f80a08083010407d80f51dfd01067a780ef1fd900de99380411e9e00dc7f64047808e133496f4047a28613548a24041a64e48947f6402d819a3c144e882951fa6133c07d8f2c8053015419383d126ce02942ba857708d60504121823f0c8a24f43cd873d0bae4f1c220401380020154001877501360c9c1e8808f0052478495e80d501a63c8c1218013027d00a625d93c0800300a4000802d0ef212dc9e0402d8052000497a80af1f1a00bc37292bc8053000c3ba936702260832000c0030002024405785750aee00b4296802906260fac922402d800202bc001802d06260004057802f0dca1b840b8818b015e00bc37280030eea55b42c88aa8805f000c04d83270eea0c3c043402d80061dd42bb956d0aea0764042818d005e00b43ce944504c6175a016c6e10dca00b2014c09100061dd40ec8591010a149c0c687c70bae006c791893d26710006761809b064e000c3ba8001061e00c2000c0030eea4d9c04d835f015e04ec2bb956d0aea11240148543009a012c90c9483221a3e3439d841b0dca1f5c076933909521e940de80470002258c020912322523f9c86f809f226501064a88041165e29f45a78b73167e04b45be4041842e128424b8ffd201e01047f94001819a000478282951fa601841e084cf05a24acc95782f10861))) (q (ReplayFast.packedGroup 6 0x1024a2b81f10f5a17fc3828383118a1a1c8ec8bf517d600345f74011802e07c400380030136002c040836300021dd4171801d0022441ca4687a509ce17643d685ff070623143438bf517d62fbc5f6800d914201c2003c003021e1dd404d841d0016020400b8327000e090c11f8247001a4aa429a8013002a001400d81f1003e105c15985fe803f07c446388cd115e21d43e8817a8037005c087809b00060d8c0058081064e001c00692a90eea107411f82470a6a004c00a80050072301c6008c05179e176c28389f88027060402e400d800201bc001809b06c608340068001000e090c180810f0eea10740058081002e258c00280230a221cac1728ff117762ec45de85d90a7e27e2006c007048e026c00d80030eea02bc000900108d247dc25a910101aa04da003c09b00061dd4005808106c6005c00080070a86009490c804d001a004c2d28171267209244a78553007600544b180210222007a010ceed0e563b8200fc0030cba53aa00ac00100dd004e0068007200202bc2348003013601342a1910d019e48641b18025064e043c3ba841d000208ec00984e7011a0d3400f801500dd007e0018775046a04742cb87a4802b000c04d810f0eea10740058363002a00144b18022802b000459480170006026c057910d01ae0354067810f0eea1074005808106c6001408889630b121c740ce84e903121e94382826b0bb25172009c003000e40040578469009a150c88680d3294100360039001015e11a4001809b009a150c88680d306c600941f181b90b925282003c09b064e000c00583630eea001c1e880a900aa00348ec85d502e24ce401785530b3a1e92006c0030136002c3ba8327000e02a41b1801700020034273801300de04446208c3b18062c3c61e86cd012d004e00380030136002c3ba832701520034273800507c2000c04d8363041a043c3ba841d0016020400b8963032a008c2ab88a1118a515c1ce400d8006026c00380550eea0c9c1e880af08d6002c0008171267209244a785530076007a003c00d0026001c001809b064e1dd401880dd011a198c92240078006026c1b18015041a004c0878327015e1dd40068031001e119420e800b0102005c0008021000e4bd41548f3313e60014288806f022201b44b1872b00461c1449b40218006026c1b18015041a043c19380af0eea0034018800f08ca107400580170002175c3ce807d004d005600982410476000c04d810f064e02bc3ba800d0062003c2328439083a002c1b180170a6a47640198181004201d400a82af004f0004001806f000a00d428881f10e5602fa010c09b064e000c0878775015e1074009823b001a00c421c82410a6a00cc0c0843b008a5232009c0030136043c19380af0eea0034018800f08ca10ec1b1800100260084a3b8015008a52343d291cd0b92332c06583e480430034001809b021e0c9c05787750062003c00093e308ca007e001809b06c608340008301021e1dd420e800b0102007c00b40138006026c0878327015e1dd4018800f00024f8c0b883630602119421c841d0016020400b808f00a2028c2a98013041a007e0378005022219744b185110e563bb4a75401380a205c4001809b00361dd40478257021e0c9c0078363000247342e486ed005e02ac0be822a801b02bc2398013003e014400680212a89007e000806f0006026c1b180af08e6007c0878775083a001400b800b003613d400983010a22009c33e81a10222020401586030126233443a82eb07da00a42ee865d004624dc07082e51daa3b7c19a8bb08057001404d832700060d8c087801712c607c400a8c0d001e51da010c4b923ad004e001809b06c602bc239801f021e1dd420e8013000a0004001851101ba491400880c0802708ec001809b06c602bc239801f09ea006c0878775083a002c040801700020b8c0378005004e19f4010802b12c647cc273802d0c06008c25b9333010a231413284250026215c8d8816717ed009e0408c4f17ba3104013853f028e27e4792909b00ae423a015c017000201bc001809b001604440028363015e11cc00f84f5021e1dd420e80810042258c301809300462314450802a805b000c057851309ce5232015c02b081230a45878ed501e500ae1f68c2b08f62c32011c07716120e9c6014021800201bc001809b06c6043c3ba841d0cfa03741208327001647640108c0d060a003c05181810069008600191d9000201bc04d8363015e11cc00f810f0eea1074002867d01ba090427a83270016020400b81f120fa024c46388af00420fb45ea8c4318760c741828bed00ea028a010c00518562f4c01594532711007e02292ca802f043400b8c088037000c1af813300450056193800300161dd40dc87a50bba00840d885c90152006c0bc801f0cce0054277948c803f01e48fb401787460004001806f006e319c0878bdb007a020461f8765002e55740ba8bc1003e034463483892aca1e245f980f10466006200bc03d187e02040878bdb006e319c000806f000a3194366802d17e60c5c0078c690f12005c01f853f1899005e01b8c67021e0004037800517b600f40408c3f18ca00b45f98317001e0e2c58983e91fd2005a01fc0fd07022c4c1f48c2e805b1b343b2878d070600b4479403d821e000c2ba805e806f000c01b946117b500de01b8bf3062e00f47f4803717e6) (q (ReplayFast.packedGroup 3 0x51dc2d4800f181619f4606400b8006026c1b18c05021e2f3c0058c030a7e1d9400387750102004447288ad244248a2008c78d220e2f9a004c007220e0022006c1a11e720342004c00301360d8c0048017021e1dd4005808100b21bcc17292210f590026003800301360d8c0878001001a011404e821101aa04140b980190011003600b80070006043c3ba809b083a002c0408011220e07c4001800d0026231446388cd114222bc43a8015075a3fc42ec801b008600741c7868717b900765e68bef248e2fb200dc78d1daa2f340a38bee802b1c141c1868723b22fbc5f68bf500e22faa009c72b0c0500360f880032126) (ReplayFast.packedGroup 1 0x89800100de001400480070006026c1b1810f00161a1c605867d00323032005c00301360d8c0048007021e00040068bb5001619741c28be7062e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38296 : (runProg 6 (evenMask 217) (s38296,get4 s38296 0) p38296).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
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
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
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
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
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
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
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
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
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
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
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
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 46] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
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
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h20 h28 h52 h64 h74 h76 h84 h90 h94 h95 h107 h108 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38296 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3445,(R Z6993 u28 28),(R u1 Z4 1)⟩,⟨Z798,Z4470,Z798,Z798⟩,⟨Z1751,(R (R Z5116 u20 20) u84 84),Z1751,Z1751⟩,⟨(R (R Z2479 u44 44) u64 64),Z5685,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3644,(R Z7166 u74 74),(R (R Z191 u76 76) u84 84)⟩,⟨Z1073,(R Z4745 u76 76),Z1073,Z1073⟩,⟨Z1898,(R (R Z5190 u20 20) u84 84),Z1898,Z1898⟩,⟨(R u52 Z2669 52),(R Z5793 u107 107),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u7 Z344 7),Z3858,(R Z7354 u28 28),(R u7 Z344 7)⟩,⟨(R Z1230 u84 84),(R Z4901 u76 76),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2038,Z5451,Z2038,Z2038⟩,⟨Z2852,Z6717,Z2852,Z2852⟩⟩,⟨⟨Z632,(R (R Z4138 u20 20) u84 84),(R Z7698 u95 95),Z632⟩,⟨(R (R Z1499 u95 95) u125 125),Z5010,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),Z5588,(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,⟨Z3071,Z6857,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3498,(R Z7046 u74 74),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),Z4524,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1768,(R (R Z5133 u20 20) u84 84),Z1768,Z1768⟩,⟨(R u57 Z2521 57),(R Z5708 u107 107),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z269,Z3708,Z7199,Z269⟩,⟨Z1102,(R (R (R Z4765 u20 20) u76 76) u84 84),Z1102,Z1102⟩,⟨Z1937,Z5248,Z1937,Z1937⟩,⟨Z2735,Z5830,Z2735,Z2735⟩⟩,⟨⟨(R u1 Z405 1),Z3881,Z7420,(R u1 Z405 1)⟩,⟨(R u121 Z1277 121),Z4924,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2069,Z5484,Z2069,Z2069⟩,⟨(R u52 Z2884 52),(R Z6743 u74 74),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨Z663,(R (R Z4168 u20 20) u84 84),(R Z7786 u95 95),Z663⟩,⟨(R Z1579 u63 63),Z5038,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2339,Z5611,Z2339,Z2339⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z6889 u74 74),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3546,(R Z7070 u74 74),(R u1 Z41 1)⟩,⟨(R u90 Z907 90),Z4576,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1814,(R (R Z5151 u20 20) u84 84),Z1814,Z1814⟩,⟨Z2585,Z5732,Z2585,Z2585⟩⟩,⟨⟨(R u7 Z304 7),Z3756,(R Z7252 u28 28),(R u7 Z304 7)⟩,⟨Z1129,(R Z4822 u76 76),Z1129,Z1129⟩,⟨Z1972,Z5271,Z1972,Z1972⟩,⟨(R Z2771 u125 125),Z5961,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z493,(R Z4020 u76 76),Z7468,Z493⟩,⟨(R Z1366 u28 28),Z4969,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u57 Z2089 57),Z5521,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2939 57),Z6781,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4224,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1663 1),(R (R Z5066 u20 20) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2368 62),Z5640,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3341,Z6910,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3606,(R Z7120 u74 74),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z968 u84 84),Z4654,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u108 Z1846 108),(R (R Z5169 u20 20) u84 84),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2632,Z5762,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z328 71),Z3805,Z7300,(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R Z4853 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2007 71),Z5304,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2809 126),Z6307,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z557,Z4080,Z7605,Z557⟩,⟨Z1427,(R Z4993 u107 107),Z1427,Z1427⟩,⟨(R u108 Z2163 108),Z5547,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6813,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z761,Z4350,Z761,Z761⟩,⟨Z1712,(R (R Z5098 u20 20) u84 84),Z1712,Z1712⟩,⟨Z2408,Z5665,Z2408,Z2408⟩,⟨Z3386,Z6935,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3452,(R Z7004 u95 95),(R u1 Z12 1)⟩,⟨(R Z805 u76 76),Z4484,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1755,(R (R Z5120 u20 20) u84 84),Z1755,Z1755⟩,⟨(R u108 Z2485 108),Z5690,(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3651,(R Z7179 u95 95),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,(R (R (R Z4753 u20 20) u76 76) u84 84),Z1077,Z1077⟩,⟨Z1909,Z5218,Z1909,Z1909⟩,⟨(R u52 Z2677 52),(R Z5804 u107 107),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u71 Z364 71),Z3862,Z7371,(R u71 Z364 71)⟩,⟨(R Z1234 u84 84),(R (R Z4908 u20 20) u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2047,Z5458,Z2047,Z2047⟩,⟨(R u127 Z2856 127),Z6723,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z644,(R (R Z4146 u20 20) u84 84),(R (R Z7735 u28 28) u95 95),Z644⟩,⟨(R u62 Z1515 62),Z5016,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2310,Z5593,Z2310,Z2310⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6864,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3505,(R Z7053 u74 74),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),Z4534,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1776,(R (R Z5138 u20 20) u84 84),Z1776,Z1776⟩,⟨(R u121 Z2541 121),Z5712,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z287,Z3715,Z7220,Z287⟩,⟨Z1108,(R Z4774 u76 76),Z1108,Z1108⟩,⟨Z1951,Z5252,Z1951,Z1951⟩,⟨Z2744,Z5841,Z2744,Z2744⟩⟩,⟨⟨(R u65 Z430 65),(R Z3976 u76 76),Z7436,(R u65 Z430 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z4931,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2073,Z5497,Z2073,Z2073⟩,⟨(R u52 Z2891 52),Z6753,(R u52 Z2891 52),(R u52 Z2891 52)⟩⟩,⟨⟨Z677,(R (R Z4176 u20 20) u84 84),Z7822,Z677⟩,⟨Z1620,Z5045,Z1620,Z1620⟩,⟨(R Z2346 u125 125),(R Z5617 u107 107),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u127 (R (R Z3263 u95 95) u125 125) 127),(R Z6893 u74 74),(R u127 (R (R Z3263 u95 95) u125 125) 127),(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3551,(R Z7074 u74 74),(R u1 Z45 1)⟩,⟨(R Z913 u84 84),(R Z4602 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1818,(R (R Z5155 u20 20) u84 84),Z1818,Z1818⟩,⟨(R (R Z2607 u116 116) u122 122),Z5738,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z315 7),Z3762,Z7267,(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),(R Z4832 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1976,(R Z5279 u107 107),Z1976,Z1976⟩,⟨(R u62 Z2780 62),Z6005,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z514,(R Z4030 u76 76),Z7478,Z514⟩,⟨Z1376,Z4976,Z1376,Z1376⟩,⟨(R u121 Z2115 121),Z5525,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2943 57),Z6785,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4240,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),(R (R Z5070 u20 20) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2384 126),Z5648,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3355,Z6918,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3611,(R (R Z7137 u74 74) u95 95),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,Z4676,Z1032,Z1032⟩,⟨(R u108 Z1853 108),(R (R Z5174 u20 20) u84 84),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2656,Z5769,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z332 71),Z3822,Z7309,(R u71 Z332 71)⟩,⟨(R Z1203 u20 20),(R Z4864 u76 76),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2016 71),Z5310,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2816 126),Z6323,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z599,Z4094,Z7618,Z599⟩,⟨Z1455,Z4997,Z1455,Z1455⟩,⟨Z2207,Z5562,Z2207,Z2207⟩,⟨(R u57 Z3020 57),Z6822,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z771,Z4372,Z771,Z771⟩,⟨Z1724,(R (R Z5103 u20 20) u84 84),Z1724,Z1724⟩,⟨(R Z2426 u63 63),Z5669,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3413,Z6939,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3469,Z7017,(R u1 Z16 1)⟩,⟨(R Z809 u76 76),Z4491,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1759,(R (R Z5124 u20 20) u84 84),Z1759,Z1759⟩,⟨(R u108 Z2493 108),Z5695,(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3675,Z7190,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1084,(R (R (R Z4757 u20 20) u76 76) u84 84),Z1084,Z1084⟩,⟨Z1922,Z5229,Z1922,Z1922⟩,⟨(R u52 Z2687 52),(R Z5811 u107 107),(R u52 Z2687 52),(R u52 Z2687 52)⟩⟩,⟨⟨(R u71 Z368 71),Z3868,Z7385,(R u71 Z368 71)⟩,⟨(R u57 Z1254 57),(R (R Z4913 u20 20) u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2055,Z5467,Z2055,Z2055⟩,⟨(R u127 Z2862 127),(R Z6731 u74 74),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z650,(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z7749 u28 28),Z650⟩,⟨Z1556,(R Z5023 u107 107),Z1556,Z1556⟩,⟨Z2319,Z5598,Z2319,Z2319⟩,⟨(R u62 Z3182 62),Z6871,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3521,(R (R Z7058 u28 28) u74 74),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),(R Z4554 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1788,(R (R Z5142 u20 20) u84 84),Z1788,Z1788⟩,⟨(R u121 Z2548 121),(R Z5717 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z291,Z3722,Z7232,Z291⟩,⟨Z1115,(R Z4781 u76 76),Z1115,Z1115⟩,⟨Z1961,Z5256,Z1961,Z1961⟩,⟨Z2757,Z5855,Z2757,Z2757⟩⟩,⟨⟨Z447,(R Z3992 u76 76),(R Z7447 u28 28),Z447⟩,⟨Z1341,Z4956,Z1341,Z1341⟩,⟨Z2077,Z5506,Z2077,Z2077⟩,⟨Z2914,Z6757,Z2914,Z2914⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R (R Z4180 u20 20) u84 84),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5058 u20 20) u84 84),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u62 Z2354 62),Z5626,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3321,(R Z6898 u74 74),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3575,(R Z7079 u74 74),(R u65 Z67 65)⟩,⟨(R Z941 u20 20),(R Z4614 u107 107),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u52 Z1824 52),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R (R Z2612 u116 116) u122 122),Z5743,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z319 71),Z3780,Z7278,(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R Z4838 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1986 7),Z5286,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2787 62),(R Z6031 u74 74),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4042 u76 76),(R Z7533 u95 95),(R Z540 u76 76)⟩,⟨(R Z1388 u95 95),Z4981,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u121 Z2128 121),Z5529,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2948 57),Z6790,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z733 71),Z4322,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),(R (R Z5090 u20 20) u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2391 126),Z5655,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3373,(R Z6922 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3616,(R Z7146 u74 74),(R Z162 u20 20)⟩,⟨Z1049,Z4712,Z1049,Z1049⟩,⟨(R u108 Z1862 108),(R (R Z5179 u20 20) u84 84),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2660 u116 116),Z5775,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z336 7),Z3830,(R Z7322 u28 28),(R u7 Z336 7)⟩,⟨Z1210,(R Z4881 u76 76),Z1210,Z1210⟩,⟨(R u71 Z2022 71),Z5437,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2826,Z6469,Z2826,Z2826⟩⟩,⟨⟨Z620,Z4108,(R Z7646 u28 28),Z620⟩,⟨Z1469,Z5002,Z1469,Z1469⟩,⟨(R u108 Z2279 108),Z5573,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u57 Z3033 57),(R Z6840 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z777,Z4396,Z777,Z777⟩,⟨Z1739,(R (R Z5107 u20 20) u84 84),Z1739,Z1739⟩,⟨(R u127 Z2437 127),(R Z5674 u107 107),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3425,Z6964,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3488,(R Z7038 u74 74),(R u65 Z20 65)⟩,⟨(R u1 Z817 1),Z4504,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1763,(R (R (R Z5129 u20 20) u84 84) u107 107),Z1763,Z1763⟩,⟨Z2507,Z5700,Z2507,Z2507⟩⟩,⟨⟨Z261,Z3691,Z7194,Z261⟩,⟨Z1092,(R (R (R Z4761 u20 20) u76 76) u84 84),Z1092,Z1092⟩,⟨Z1928,Z5241,Z1928,Z1928⟩,⟨Z2719,Z5824,Z2719,Z2719⟩⟩,⟨⟨Z387,Z3876,Z7411,Z387⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z4917 u20 20) u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2061,Z5471,Z2061,Z2061⟩,⟨(R u127 Z2868 127),(R (R Z6738 u28 28) u74 74),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z654,(R (R Z4162 u20 20) u84 84),(R Z7776 u95 95),Z654⟩,⟨Z1565,Z5033,Z1565,Z1565⟩,⟨Z2330,Z5605,Z2330,Z2330⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z6885 u74 74),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3527,(R Z7062 u74 74),(R u1 Z37 1)⟩,⟨(R (R Z888 u20 20) u26 26),Z4562,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1794,(R (R Z5146 u20 20) u84 84),Z1794,Z1794⟩,⟨Z2560,Z5727,Z2560,Z2560⟩⟩,⟨⟨Z296,Z3738,Z7243,Z296⟩,⟨(R Z1124 u94 94),(R Z4811 u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1966,Z5264,Z1966,Z1966⟩,⟨(R Z2766 u125 125),Z5863,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z458,(R Z4008 u76 76),(R Z7456 u95 95),Z458⟩,⟨(R Z1362 u28 28),Z4964,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2081,Z5515,Z2081,Z2081⟩,⟨(R Z2928 u128 128),Z6764,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z4200,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R Z5062 u20 20) u84 84),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨(R u62 Z2362 62),Z5632,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3326,Z6903,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z88,Z3593,(R Z7104 u74 74),Z88⟩,⟨Z961,Z4636,Z961,Z961⟩,⟨Z1831,(R (R Z5165 u20 20) u84 84),Z1831,Z1831⟩,⟨(R u52 Z2622 52),Z5750,(R u52 Z2622 52),(R u52 Z2622 52)⟩⟩,⟨⟨(R u71 Z324 71),Z3799,Z7296,(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),(R Z4843 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1993 7),Z5299,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2800 126),Z6245,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R Z545 u107 107),Z4064,Z7572,(R Z545 u107 107)⟩,⟨(R Z1392 u95 95),Z4988,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2159 u44 44),Z5540,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u121 Z2961 121),(R Z6808 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z746 71),Z4340,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1701 65),(R (R Z5094 u20 20) u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2401,Z5660,Z2401,Z2401⟩,⟨Z3380,Z6926,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3627,(R Z7155 u74 74),(R Z166 u20 20)⟩,⟨Z1064,(R Z4738 u76 76),Z1064,Z1064⟩,⟨Z1879,(R (R Z5184 u20 20) u84 84),Z1879,Z1879⟩,⟨(R Z2664 u116 116),Z5783,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z340 7),Z3839,(R Z7334 u95 95),(R u7 Z340 7)⟩,⟨Z1223,(R Z4892 u76 76),Z1223,Z1223⟩,⟨Z2032,Z5447,Z2032,Z2032⟩,⟨Z2848,(R Z6713 u74 74),Z2848,Z2848⟩⟩,⟨⟨Z626,(R (R Z4130 u20 20) u84 84),Z7668,Z626⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z5006,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R u108 (R Z2289 u107 107) 108),Z5581,(R u108 (R Z2289 u107 107) 108),(R u108 (R Z2289 u107 107) 108)⟩,⟨(R u121 Z3048 121),(R Z6845 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z783,Z4422,Z783,Z783⟩,⟨Z1744,(R (R Z5111 u20 20) u84 84),Z1744,Z1744⟩,⟨Z2454,Z5681,Z2454,Z2454⟩,⟨Z3437,(R Z6983 u95 95),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3446,(R Z6995 u28 28),(R u1 Z5 1)⟩,⟨Z799,Z4474,Z799,Z799⟩,⟨Z1752,(R (R Z5117 u20 20) u84 84),Z1752,Z1752⟩,⟨(R (R Z2480 u44 44) u64 64),Z5687,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3645,Z7173,(R (R Z192 u76 76) u84 84)⟩,⟨Z1074,(R Z4747 u76 76),Z1074,Z1074⟩,⟨Z1902,Z5210,Z1902,Z1902⟩,⟨(R u52 Z2671 52),(R Z5794 u107 107),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u71 Z361 71),Z3859,(R Z7356 u28 28),(R u71 Z361 71)⟩,⟨(R Z1231 u84 84),(R (R Z4904 u20 20) u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2041,Z5452,Z2041,Z2041⟩,⟨(R u127 Z2853 127),Z6718,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z635,(R (R Z4140 u20 20) u84 84),(R Z7699 u95 95),Z635⟩,⟨(R u62 Z1504 62),Z5013,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5590,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6858,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3500,(R Z7047 u74 74),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),Z4528,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1770,(R (R Z5134 u20 20) u84 84),Z1770,Z1770⟩,⟨(R u57 Z2522 57),Z5709,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z270,Z3710,Z7203,Z270⟩,⟨Z1103,(R (R (R Z4766 u20 20) u76 76) u84 84),Z1103,Z1103⟩,⟨Z1943,(R Z5249 u107 107),Z1943,Z1943⟩,⟨Z2740,Z5832,Z2740,Z2740⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z3903 u20 20) u84 84),Z7426,(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),Z4925,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2070,Z5486,Z2070,Z2070⟩,⟨(R u52 Z2885 52),(R Z6745 u74 74),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z664,(R (R Z4170 u20 20) u84 84),Z7798,Z664⟩,⟨Z1606,Z5039,Z1606,Z1606⟩,⟨(R Z2342 u125 125),Z5612,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),(R Z6890 u74 74),(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3547,(R Z7071 u74 74),(R u1 Z42 1)⟩,⟨(R u90 Z908 90),(R Z4590 u107 107),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1815 u107 107),(R (R Z5152 u20 20) u84 84),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2593,Z5733,Z2593,Z2593⟩⟩,⟨⟨(R u7 Z305 7),Z3758,(R Z7259 u95 95),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),(R Z4824 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1973,Z5272,Z1973,Z1973⟩,⟨Z2772,Z5963,Z2772,Z2772⟩⟩,⟨⟨Z497,(R Z4022 u76 76),Z7469,Z497⟩,⟨Z1369,Z4971,Z1369,Z1369⟩,⟨(R u57 Z2091 57),Z5522,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2940 57),Z6782,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z714 7),Z4228,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1666 1),(R (R Z5067 u20 20) u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2377 126),Z5641,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3351,Z6911,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3608,(R Z7122 u74 74),(R u71 (R u65 Z115 65) 71)⟩,⟨Z969,Z4656,Z969,Z969⟩,⟨Z1848,(R (R Z5170 u20 20) u84 84),Z1848,Z1848⟩,⟨Z2651,Z5764,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z329 71),Z3806,Z7301,(R u71 Z329 71)⟩,⟨Z1182,(R Z4856 u76 76),Z1182,Z1182⟩,⟨(R u71 Z2010 71),Z5305,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z2812 126),(R Z6309 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4084,Z7606,(R (R Z569 u28 28) u44 44)⟩,⟨(R u90 Z1433 90),Z4994,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u108 Z2164 108),Z5549,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6815,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z765,Z4356,Z765,Z765⟩,⟨Z1713,(R (R Z5099 u20 20) u84 84),Z1713,Z1713⟩,⟨Z2412,Z5666,Z2412,Z2412⟩,⟨Z3388,(R Z6936 u28 28),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3454,Z7009,(R u1 Z13 1)⟩,⟨(R Z806 u76 76),Z4486,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1756,(R (R Z5121 u20 20) u84 84),Z1756,Z1756⟩,⟨(R u108 Z2487 108),Z5691,(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3663,Z7182,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R (R (R Z4754 u20 20) u76 76) u84 84),Z1079,Z1079⟩,⟨Z1919,Z5220,Z1919,Z1919⟩,⟨(R u52 Z2678 52),(R Z5805 u107 107),(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u71 Z365 71),Z3863,Z7377,(R u71 Z365 71)⟩,⟨Z1235,(R (R Z4909 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2052,Z5459,Z2052,Z2052⟩,⟨Z2858,Z6724,Z2858,Z2858⟩⟩,⟨⟨Z646,(R (R Z4148 u20 20) u84 84),(R Z7741 u28 28),Z646⟩,⟨(R u62 Z1516 62),Z5018,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2313,Z5594,Z2313,Z2313⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6866,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3506,(R Z7055 u74 74),(R u65 Z30 65)⟩,⟨(R u65 Z851 65),Z4540,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1777,(R (R (R Z5139 u20 20) u84 84) u107 107),Z1777,Z1777⟩,⟨(R u121 Z2542 121),Z5713,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z288,Z3716,Z7221,Z288⟩,⟨Z1109,(R (R Z4775 u76 76) u107 107),Z1109,Z1109⟩,⟨Z1952,Z5253,Z1952,Z1952⟩,⟨Z2748,Z5848,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z3978 u20 20) u76 76) u84 84),Z7438,(R u65 Z431 65)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z4935,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2074,Z5501,Z2074,Z2074⟩,⟨(R u52 Z2897 52),(R Z6754 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z678,(R (R Z4177 u20 20) u84 84),Z7834,Z678⟩,⟨(R (R Z1628 u28 28) u64 64),Z5051,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2347 u125 125),(R Z5619 u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3317,(R Z6894 u74 74),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3555,(R Z7075 u74 74),(R u65 Z62 65)⟩,⟨Z917,(R Z4608 u107 107),Z917,Z917⟩,⟨Z1819,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1819,Z1819⟩,⟨(R (R Z2608 u116 116) u122 122),Z5739,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z316 7),Z3763,Z7272,(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),(R Z4834 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1977,(R Z5281 u107 107),Z1977,Z1977⟩,⟨(R u62 Z2781 62),Z6007,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z515,(R Z4032 u76 76),Z7482,Z515⟩,⟨Z1377,Z4977,Z1377,Z1377⟩,⟨(R u121 Z2117 121),Z5526,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2944 57),Z6786,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z722 7),Z4244,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1680,(R (R Z5071 u20 20) u84 84),Z1680,Z1680⟩,⟨(R u126 Z2386 126),Z5650,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3357,Z6919,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3613,(R (R Z7139 u74 74) u95 95),Z141⟩,⟨Z1044,Z4680,Z1044,Z1044⟩,⟨(R u108 Z1855 108),(R (R Z5175 u20 20) u84 84),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2657,Z5771,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z333 71),Z3823,(R Z7310 u28 28),(R u71 Z333 71)⟩,⟨(R Z1205 u20 20),(R Z4866 u76 76),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2018 71),Z5419,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2818 126),Z6325,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z602,Z4096,Z7620,Z602⟩,⟨Z1458,Z4998,Z1458,Z1458⟩,⟨(R Z2212 u44 44),Z5564,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u57 Z3021 57),Z6823,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z773,Z4376,Z773,Z773⟩,⟨Z1726,(R (R Z5104 u20 20) u84 84),Z1726,Z1726⟩,⟨(R u127 Z2430 127),Z5670,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3415,Z6940,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3470,Z7022,(R u1 Z17 1)⟩,⟨(R Z810 u76 76),Z4492,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1760,(R (R Z5125 u20 20) u84 84),Z1760,Z1760⟩,⟨Z2495,Z5696,Z2495,Z2495⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3677,Z7191,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1086,(R (R (R Z4758 u20 20) u76 76) u84 84),Z1086,Z1086⟩,⟨Z1923,Z5230,Z1923,Z1923⟩,⟨(R u52 (R Z2689 u20 20) 52),(R Z5814 u107 107),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨(R u71 Z369 71),Z3873,Z7387,(R u71 Z369 71)⟩,⟨(R Z1256 u26 26),(R (R Z4914 u20 20) u84 84),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2057,Z5468,Z2057,Z2057⟩,⟨Z2863,(R Z6732 u74 74),Z2863,Z2863⟩⟩,⟨⟨Z651,(R (R (R Z4156 u20 20) u84 84) u107 107),(R Z7754 u28 28),Z651⟩,⟨Z1558,(R Z5026 u107 107),Z1558,Z1558⟩,⟨Z2320,Z5600,Z2320,Z2320⟩,⟨(R u62 Z3183 62),Z6873,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3522,(R (R Z7059 u74 74) u95 95),(R u65 Z34 65)⟩,⟨Z864,(R Z4556 u107 107),Z864,Z864⟩,⟨Z1790,(R (R Z5143 u20 20) u84 84),Z1790,Z1790⟩,⟨(R u121 Z2550 121),(R Z5722 u107 107),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z293,Z3733,Z7233,Z293⟩,⟨Z1118,(R Z4782 u76 76),Z1118,Z1118⟩,⟨Z1962,Z5258,Z1962,Z1962⟩,⟨Z2758,Z5857,Z2758,Z2758⟩⟩,⟨⟨Z451,(R Z3996 u76 76),(R Z7453 u95 95),Z451⟩,⟨Z1352,Z4959,Z1352,Z1352⟩,⟨Z2078,Z5509,Z2078,Z2078⟩,⟨Z2920,Z6758,Z2920,Z2920⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R (R Z4182 u20 20) u84 84),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5059 u20 20) u84 84),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u62 Z2356 62),Z5628,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3322,(R Z6900 u74 74),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3579,(R Z7089 u74 74),(R u65 Z68 65)⟩,⟨(R Z942 u20 20),Z4624,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1825,(R (R (R Z5161 u20 20) u84 84) u107 107),Z1825,Z1825⟩,⟨Z2613,Z5744,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z320 71),Z3782,Z7280,(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R (R Z4840 u76 76) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1987 7),Z5290,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2789 62),Z6173,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4050 u20 20) u84 84),Z7540,(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1389 u95 95),Z4983,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2131 u107 107),Z5530,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2955 121),Z6794,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z736 71),Z4328,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1695 65),(R (R Z5091 u20 20) u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2393 126),Z5656,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3375,(R Z6923 u95 95),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z163,Z3618,(R Z7147 u74 74),Z163⟩,⟨Z1051,Z4716,Z1051,Z1051⟩,⟨(R Z1867 u116 116),(R (R Z5180 u20 20) u84 84),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2661 u116 116),Z5777,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z337 7),Z3833,Z7326,(R u7 Z337 7)⟩,⟨Z1212,(R Z4883 u76 76),Z1212,Z1212⟩,⟨(R u71 Z2023 71),Z5441,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2828,Z6471,Z2828,Z2828⟩⟩,⟨⟨Z621,Z4112,(R Z7654 u95 95),Z621⟩,⟨Z1470,(R Z5003 u107 107),Z1470,Z1470⟩,⟨(R u108 Z2280 108),Z5574,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u57 Z3034 57),(R Z6841 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z778,Z4400,Z778,Z778⟩,⟨Z1740,(R (R Z5108 u20 20) u84 84),Z1740,Z1740⟩,⟨(R u127 Z2441 127),(R Z5676 u107 107),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3427,Z6965,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,(R Z7040 u74 74),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),Z4514,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1764,(R (R Z5130 u20 20) u84 84),Z1764,Z1764⟩,⟨(R u57 Z2509 57),Z5702,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z264,Z3694,Z7195,Z264⟩,⟨Z1098,(R (R (R Z4762 u20 20) u76 76) u84 84),Z1098,Z1098⟩,⟨Z1930,Z5242,Z1930,Z1930⟩,⟨Z2725,Z5825,Z2725,Z2725⟩⟩,⟨⟨(R u1 Z389 1),Z3877,Z7416,(R u1 Z389 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z4918 u20 20) u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2062,(R Z5476 u107 107),Z2062,Z2062⟩,⟨(R u127 Z2869 127),(R Z6740 u74 74),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z655,(R (R Z4164 u20 20) u84 84),(R Z7777 u95 95),Z655⟩,⟨Z1574,Z5034,Z1574,Z1574⟩,⟨Z2332,Z5606,Z2332,Z2332⟩,⟨(R u126 Z3207 126),(R Z6886 u74 74),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3531,(R Z7063 u74 74),(R u1 Z38 1)⟩,⟨(R u90 Z895 90),Z4564,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1797,(R (R (R Z5148 u20 20) u84 84) u107 107),Z1797,Z1797⟩,⟨(R u52 Z2563 52),Z5728,(R u52 Z2563 52),(R u52 Z2563 52)⟩⟩,⟨⟨Z297,Z3739,(R Z7249 u28 28),Z297⟩,⟨(R Z1126 u94 94),(R Z4813 u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1968,Z5265,Z1968,Z1968⟩,⟨(R Z2767 u125 125),Z5864,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4010 u76 76),Z7461,(R Z461 u26 26)⟩,⟨(R Z1363 u28 28),Z4966,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2082,Z5516,Z2082,Z2082⟩,⟨(R (R Z2929 u116 116) u128 128),Z6773,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z705,Z4212,Z705,Z705⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z5063 u20 20) u84 84),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R u62 Z2364 62),Z5636,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3328,Z6905,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3594,(R Z7112 u74 74),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z964 u84 84),Z4640,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u52 Z1834 52),(R (R Z5166 u20 20) u84 84),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2623 52),(R Z5757 u107 107),(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u71 Z325 71),Z3800,(R Z7297 u28 28),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),(R Z4845 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1995 7),Z5300,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2803 126),Z6269,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z547,Z4068,Z7582,Z547⟩,⟨(R Z1393 u95 95),Z4989,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2160 u44 44),Z5543,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u121 Z2962 121),Z6810,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z749 71),Z4342,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),(R (R Z5095 u20 20) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2402,Z5661,Z2402,Z2402⟩,⟨Z3382,Z6927,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3632,(R Z7158 u74 74),(R (R Z188 u76 76) u84 84)⟩,⟨Z1067,(R Z4739 u76 76),Z1067,Z1067⟩,⟨Z1888,(R (R Z5185 u20 20) u84 84),Z1888,Z1888⟩,⟨Z2665,Z5784,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z341 7),Z3840,Z7337,(R u7 Z341 7)⟩,⟨Z1224,(R Z4896 u76 76),Z1224,Z1224⟩,⟨Z2033,Z5448,Z2033,Z2033⟩,⟨(R Z2849 u63 63),Z6714,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z628,(R (R Z4131 u20 20) u84 84),Z7673,Z628⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z5007,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R u108 (R (R Z2290 u76 76) u107 107) 108),Z5582,(R u108 (R (R Z2290 u76 76) u107 107) 108),(R u108 (R (R Z2290 u76 76) u107 107) 108)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z6849 u95 95),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z787,Z4430,Z787,Z787⟩,⟨Z1746,(R (R Z5112 u20 20) u84 84),Z1746,Z1746⟩,⟨Z2463,Z5682,Z2463,Z2463⟩,⟨Z3439,Z6984,Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3447,(R Z7001 u95 95),(R u1 Z6 1)⟩,⟨Z800,(R Z4478 u107 107),Z800,Z800⟩,⟨Z1753,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1753,Z1753⟩,⟨(R u108 Z2481 108),Z5688,(R u108 Z2481 108),(R u108 Z2481 108)⟩⟩,⟨⟨Z194,Z3647,Z7176,Z194⟩,⟨Z1075,(R Z4749 u76 76),Z1075,Z1075⟩,⟨Z1903,Z5212,Z1903,Z1903⟩,⟨(R u52 Z2672 52),(R Z5800 u107 107),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u71 Z362 71),Z3860,(R Z7357 u28 28),(R u71 Z362 71)⟩,⟨Z1232,(R (R Z4906 u20 20) u84 84),Z1232,Z1232⟩,⟨Z2042,Z5454,Z2042,Z2042⟩,⟨Z2854,Z6719,Z2854,Z2854⟩⟩,⟨⟨Z638,(R (R Z4142 u20 20) u84 84),Z7712,Z638⟩,⟨(R u62 Z1509 62),Z5014,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2295,Z5591,Z2295,Z2295⟩,⟨(R u108 Z3107 108),Z6860,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3501,(R Z7048 u74 74),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),Z4530,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1771,(R (R Z5135 u20 20) u84 84),Z1771,Z1771⟩,⟨(R u121 Z2535 121),Z5710,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z284,Z3712,Z7204,Z284⟩,⟨Z1105,(R Z4772 u76 76),Z1105,Z1105⟩,⟨Z1945,Z5250,Z1945,Z1945⟩,⟨Z2741,Z5833,Z2741,Z2741⟩⟩,⟨⟨(R u65 Z427 65),Z3914,Z7428,(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),Z4926,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2071,Z5491,Z2071,Z2071⟩,⟨Z2888,Z6749,Z2888,Z2888⟩⟩,⟨⟨Z675,(R (R Z4171 u20 20) u84 84),Z7818,Z675⟩,⟨Z1608,Z5040,Z1608,Z1608⟩,⟨(R Z2344 u125 125),Z5614,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),(R (R Z6891 u28 28) u74 74),(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3548,(R (R Z7072 u28 28) u74 74),(R u1 Z43 1)⟩,⟨Z909,(R Z4592 u107 107),Z909,Z909⟩,⟨(R Z1816 u107 107),(R (R Z5153 u20 20) u84 84),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2596,Z5735,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z306 7),Z3759,Z7265,(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),(R Z4826 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1974,Z5273,Z1974,Z1974⟩,⟨(R u62 Z2774 62),Z5971,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z500,(R Z4026 u76 76),Z7474,Z500⟩,⟨Z1370,Z4972,Z1370,Z1370⟩,⟨(R u57 Z2095 57),(R Z5523 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2941 57),(R Z6783 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z716 7),Z4232,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1668 1),(R (R Z5068 u20 20) u84 84),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 Z2380 126),Z5645,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3352,Z6912,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3609,(R Z7123 u74 74),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,Z4660,Z1023,Z1023⟩,⟨(R u108 Z1849 108),(R (R Z5172 u20 20) u84 84),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2652,Z5766,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z330 71),Z3818,Z7302,(R u71 Z330 71)⟩,⟨Z1197,(R Z4857 u76 76),Z1197,Z1197⟩,⟨(R u71 Z2012 71),Z5307,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z2813 126),(R Z6311 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4090,Z7613,(R (R Z571 u28 28) u44 44)⟩,⟨(R (R Z1445 u76 76) u84 84),Z4995,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u108 Z2173 108),(R Z5556 u107 107),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6817,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z768,Z4360,Z768,Z768⟩,⟨Z1717,(R (R Z5100 u20 20) u84 84),Z1717,Z1717⟩,⟨Z2423,Z5667,Z2423,Z2423⟩,⟨Z3390,(R Z6937 u95 95),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3456,Z7010,(R u1 Z14 1)⟩,⟨(R Z807 u76 76),Z4489,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1757,(R (R Z5122 u20 20) u84 84),Z1757,Z1757⟩,⟨Z2489,Z5693,Z2489,Z2489⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3666,Z7188,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1080,(R (R (R Z4755 u20 20) u76 76) u84 84),Z1080,Z1080⟩,⟨Z1920,Z5222,Z1920,Z1920⟩,⟨(R u52 Z2680 52),(R Z5808 u107 107),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u71 Z366 71),Z3864,Z7378,(R u71 Z366 71)⟩,⟨(R u57 Z1248 57),(R (R Z4910 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2053,Z5462,Z2053,Z2053⟩,⟨(R u127 Z2859 127),Z6725,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z647,(R (R Z4150 u20 20) u84 84),(R Z7743 u28 28),Z647⟩,⟨(R u62 Z1520 62),Z5019,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2316,Z5595,Z2316,Z2316⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6868,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3517,(R Z7056 u74 74),(R u65 Z31 65)⟩,⟨(R u65 Z853 65),Z4546,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1779,(R (R Z5140 u20 20) u84 84),Z1779,Z1779⟩,⟨(R u121 Z2544 121),Z5714,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z289,Z3718,Z7222,Z289⟩,⟨Z1112,(R Z4778 u76 76),Z1112,Z1112⟩,⟨Z1955,Z5254,Z1955,Z1955⟩,⟨Z2749,Z5853,Z2749,Z2749⟩⟩,⟨⟨(R Z436 u74 74),(R (R (R Z3980 u20 20) u76 76) u84 84),Z7439,(R Z436 u74 74)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z4954,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2075,Z5503,Z2075,Z2075⟩,⟨Z2907,(R Z6755 u95 95),Z2907,Z2907⟩⟩,⟨⟨Z680,(R (R Z4178 u20 20) u84 84),Z680,Z680⟩,⟨(R (R Z1629 u28 28) u64 64),Z5052,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2348,(R Z5622 u107 107),Z2348,Z2348⟩,⟨Z3318,(R Z6895 u74 74),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,(R Z7076 u74 74),(R u65 Z64 65)⟩,⟨(R Z938 u20 20),(R Z4610 u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u52 Z1821 52),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R (R Z2610 u116 116) u122 122),Z5740,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z317 7),Z3764,Z7273,(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),(R Z4835 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1981 7),(R Z5282 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2783 62),Z6019,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z518,(R Z4036 u76 76),Z7495,Z518⟩,⟨Z1381,Z4979,Z1381,Z1381⟩,⟨(R u121 Z2119 121),Z5527,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2945 57),Z6787,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4248,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),(R (R Z5088 u20 20) u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2388 126),Z5653,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3359,Z6920,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z152,Z3614,(R (R Z7140 u74 74) u95 95),Z152⟩,⟨Z1046,Z4684,Z1046,Z1046⟩,⟨Z1857,(R (R Z5176 u20 20) u84 84),Z1857,Z1857⟩,⟨Z2658,Z5772,Z2658,Z2658⟩⟩,⟨⟨Z334,Z3824,Z7314,Z334⟩,⟨(R Z1207 u20 20),(R (R Z4874 u76 76) u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2019 71),Z5429,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2821,Z6331,Z2821,Z2821⟩⟩,⟨⟨Z609,Z4100,Z7624,Z609⟩,⟨Z1461,Z4999,Z1461,Z1461⟩,⟨(R Z2213 u44 44),Z5568,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u57 Z3022 57),Z6832,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z774,Z4380,Z774,Z774⟩,⟨Z1729,(R (R Z5105 u20 20) u84 84),Z1729,Z1729⟩,⟨Z2431,(R Z5672 u107 107),Z2431,Z2431⟩,⟨Z3422,Z6941,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3471,Z7026,(R u1 Z18 1)⟩,⟨Z811,Z4494,Z811,Z811⟩,⟨Z1761,(R (R Z5127 u20 20) u84 84),Z1761,Z1761⟩,⟨(R u108 Z2498 108),Z5698,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3689,(R Z7192 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),Z1088,Z1088⟩,⟨Z1924,Z5233,Z1924,Z1924⟩,⟨(R u52 (R Z2691 u20 20) 52),Z5818,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩⟩,⟨⟨(R u71 Z370 71),Z3874,Z7405,(R u71 Z370 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z4915 u20 20) u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2058,Z5469,Z2058,Z2058⟩,⟨(R u127 Z2865 127),(R Z6733 u74 74),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z652,(R (R Z4158 u20 20) u84 84),(R Z7769 u95 95),Z652⟩,⟨Z1559,(R Z5027 u107 107),Z1559,Z1559⟩,⟨Z2323,Z5602,Z2323,Z2323⟩,⟨(R u62 Z3191 62),Z6875,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩⟩,⟨⟨⟨Z35,Z3524,(R Z7060 u74 74),Z35⟩,⟨(R (R Z885 u20 20) u26 26),Z4558,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1791,(R (R Z5144 u20 20) u84 84),Z1791,Z1791⟩,⟨(R u121 Z2551 121),Z5725,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z294,Z3735,Z7240,Z294⟩,⟨Z1121,(R Z4801 u76 76),Z1121,Z1121⟩,⟨Z1963,Z5262,Z1963,Z1963⟩,⟨Z2761,Z5858,Z2761,Z2761⟩⟩,⟨⟨Z453,(R Z4002 u76 76),(R Z7454 u95 95),Z453⟩,⟨Z1358,Z4960,Z1358,Z1358⟩,⟨Z2079,Z5510,Z2079,Z2079⟩,⟨(R (R Z2925 u116 116) u128 128),Z6759,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4184 u20 20) u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1649,(R (R Z5060 u20 20) u84 84),Z1649,Z1649⟩,⟨(R u62 Z2358 62),Z5629,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3323,Z6901,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3589,(R Z7100 u74 74),(R u65 Z71 65)⟩,⟨Z943,Z4628,Z943,Z943⟩,⟨(R u52 Z1828 52),(R (R (R Z5162 u20 20) u84 84) u107 107),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2619 52),Z5747,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u71 Z321 71),Z3793,Z7294,(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),(R Z4841 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1990 7),Z5296,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2790 62),Z6175,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4052 u20 20) u84 84),Z7546,(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1390 u95 95),Z4985,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2136,Z5536,Z2136,Z2136⟩,⟨(R u121 Z2956 121),Z6795,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z740 71),Z4330,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1698 65),(R (R Z5092 u20 20) u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2394 126),Z5657,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3376,Z6924,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3619,(R Z7152 u74 74),(R Z164 u20 20)⟩,⟨Z1054,(R (R (R Z4733 u20 20) u76 76) u84 84),Z1054,Z1054⟩,⟨Z1871,(R (R Z5181 u20 20) u84 84),Z1871,Z1871⟩,⟨(R Z2662 u116 116),Z5779,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z338 7),Z3835,Z7332,(R u7 Z338 7)⟩,⟨Z1217,(R Z4890 u76 76),Z1217,Z1217⟩,⟨Z2030,Z5443,Z2030,Z2030⟩,⟨Z2829,(R Z6577 u95 95),Z2829,Z2829⟩⟩,⟨⟨Z623,Z4116,Z7661,Z623⟩,⟨Z1472,Z5004,Z1472,Z1472⟩,⟨(R u108 Z2282 108),Z5575,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z6842 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z779,Z4408,Z779,Z779⟩,⟨Z1741,(R (R Z5109 u20 20) u84 84),Z1741,Z1741⟩,⟨(R u127 Z2443 127),(R Z5677 u107 107),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3428,(R Z6972 u28 28),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,(R Z7042 u74 74),(R u65 Z22 65)⟩,⟨(R u1 Z825 1),Z4516,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1765,(R (R Z5131 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u57 Z2512 57),Z5703,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z267,Z3696,Z7196,Z267⟩,⟨Z1100,(R (R (R Z4763 u20 20) u76 76) u84 84),Z1100,Z1100⟩,⟨Z1931,Z5245,Z1931,Z1931⟩,⟨Z2726,Z5826,Z2726,Z2726⟩⟩,⟨⟨(R u1 Z392 1),Z3878,Z7417,(R u1 Z392 1)⟩,⟨(R u121 Z1274 121),(R (R Z4919 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2067,(R Z5478 u107 107),Z2067,Z2067⟩,⟨Z2874,(R Z6741 u74 74),Z2874,Z2874⟩⟩,⟨⟨Z657,(R (R Z4165 u20 20) u84 84),(R Z7782 u95 95),Z657⟩,⟨(R Z1577 u63 63),Z5036,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2334,(R Z5608 u107 107),Z2334,Z2334⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z6887 u74 74),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3534,(R Z7068 u74 74),(R u1 Z39 1)⟩,⟨Z897,Z4570,Z897,Z897⟩,⟨Z1803,(R (R Z5149 u20 20) u84 84),Z1803,Z1803⟩,⟨(R u52 Z2572 52),Z5729,(R u52 Z2572 52),(R u52 Z2572 52)⟩⟩,⟨⟨Z298,Z3741,(R Z7250 u28 28),Z298⟩,⟨(R Z1127 u94 94),(R Z4814 u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1969,Z5266,Z1969,Z1969⟩,⟨(R Z2769 u125 125),Z5866,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z462,(R Z4012 u76 76),Z7462,Z462⟩,⟨(R Z1364 u28 28),Z4967,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2083,Z5518,Z2083,Z2083⟩,⟨(R (R Z2930 u116 116) u128 128),Z6779,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),Z4216,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R (R Z5064 u20 20) u84 84) u107 107),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u62 Z2365 62),Z5638,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3337,Z6906,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3595,(R Z7113 u74 74),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z966 u84 84),Z4644,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u52 Z1837 52),(R (R Z5167 u20 20) u84 84),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2626,(R Z5759 u107 107),Z2626,Z2626⟩⟩,⟨⟨(R u71 Z326 71),Z3801,(R Z7298 u95 95),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),(R Z4846 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1996 7),Z5301,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2806 126),Z6271,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z548,Z4072,(R Z7591 u28 28),Z548⟩,⟨(R u90 Z1421 90),Z4991,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2161,Z5545,Z2161,Z2161⟩,⟨(R u121 Z2963 121),Z6811,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z754 u95 95),Z4344,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u65 Z1704 65),(R (R Z5096 u20 20) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2403,(R Z5663 u107 107),Z2403,Z2403⟩,⟨Z3384,Z6933,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3633,(R Z7160 u74 74),(R Z189 u76 76)⟩,⟨Z1070,(R Z4740 u76 76),Z1070,Z1070⟩,⟨Z1893,(R (R Z5187 u20 20) u84 84),Z1893,Z1893⟩,⟨(R u52 Z2667 52),Z5786,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u7 Z342 7),Z3841,(R Z7343 u28 28),(R u7 Z342 7)⟩,⟨Z1228,(R Z4898 u76 76),Z1228,Z1228⟩,⟨Z2035,Z5449,Z2035,Z2035⟩,⟨(R Z2850 u63 63),Z6715,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z629,(R (R Z4132 u20 20) u84 84),Z7675,Z629⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z5008,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),Z5584,(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z6850 u95 95),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z788,(R Z4434 u107 107),Z788,Z788⟩,⟨Z1749,(R (R Z5113 u20 20) u84 84),Z1749,Z1749⟩,⟨(R (R Z2475 u44 44) u64 64),Z5683,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3441,Z6986,Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3451,(R Z7003 u95 95),(R u1 Z7 1)⟩,⟨Z804,Z4482,Z804,Z804⟩,⟨Z1754,(R (R Z5119 u20 20) u84 84),Z1754,Z1754⟩,⟨Z2484,Z5689,Z2484,Z2484⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3649,(R Z7178 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,(R (R (R Z4751 u20 20) u76 76) u84 84),Z1076,Z1076⟩,⟨Z1905,Z5216,Z1905,Z1905⟩,⟨(R u52 Z2674 52),(R Z5802 u107 107),(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u71 Z363 71),Z3861,(R Z7364 u95 95),(R u71 Z363 71)⟩,⟨(R Z1233 u84 84),(R (R Z4907 u20 20) u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2044,Z5457,Z2044,Z2044⟩,⟨Z2855,Z6720,Z2855,Z2855⟩⟩,⟨⟨Z641,(R (R Z4144 u20 20) u84 84),Z7713,Z641⟩,⟨(R u62 Z1510 62),Z5015,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2304,Z5592,Z2304,Z2304⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z6863,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3503,(R Z7050 u74 74),(R u65 Z28 65)⟩,⟨(R u65 Z847 65),Z4532,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1773,(R (R Z5136 u20 20) u84 84),Z1773,Z1773⟩,⟨(R u121 Z2538 121),Z5711,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z285,Z3713,Z7209,Z285⟩,⟨Z1106,(R Z4773 u76 76),Z1106,Z1106⟩,⟨Z1949,Z5251,Z1949,Z1949⟩,⟨Z2743,Z5835,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z428 65),(R Z3974 u76 76),Z7429,(R u65 Z428 65)⟩,⟨(R u90 Z1316 90),Z4927,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2072,Z5494,Z2072,Z2072⟩,⟨(R u52 Z2890 52),Z6751,(R u52 Z2890 52),(R u52 Z2890 52)⟩⟩,⟨⟨Z676,(R (R Z4172 u20 20) u84 84),Z7820,Z676⟩,⟨Z1614,Z5044,Z1614,Z1614⟩,⟨(R Z2345 u125 125),Z5615,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),(R (R Z6892 u74 74) u95 95),(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3550,(R (R Z7073 u74 74) u95 95),(R u1 Z44 1)⟩,⟨(R u90 Z910 90),(R Z4594 u107 107),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z1817 u107 107),(R (R Z5154 u20 20) u84 84),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2605,Z5736,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z314 7),Z3760,Z7266,(R u7 Z314 7)⟩,⟨(R u7 Z1137 7),(R Z4828 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1975,Z5275,Z1975,Z1975⟩,⟨(R u62 Z2777 62),Z6003,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z503,(R Z4028 u76 76),Z7476,Z503⟩,⟨Z1375,Z4973,Z1375,Z1375⟩,⟨(R u57 Z2100 57),Z5524,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2942 57),(R Z6784 u95 95),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4238,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1669 1),(R (R Z5069 u20 20) u84 84),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u126 Z2382 126),Z5647,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3353,Z6917,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3610,(R (R Z7131 u28 28) u74 74),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1028,Z4666,Z1028,Z1028⟩,⟨Z1851,(R (R Z5173 u20 20) u84 84),Z1851,Z1851⟩,⟨Z2655,Z5768,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z331 71),Z3821,Z7308,(R u71 Z331 71)⟩,⟨Z1198,(R Z4862 u76 76),Z1198,Z1198⟩,⟨(R u71 Z2013 71),Z5308,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z2815 126),Z6321,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4092,Z7615,(R (R Z572 u28 28) u44 44)⟩,⟨Z1447,Z4996,Z1447,Z1447⟩,⟨(R (R Z2187 u74 74) u122 122),Z5559,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨Z3018,Z6818,Z3018,Z3018⟩⟩,⟨⟨Z770,Z4364,Z770,Z770⟩,⟨Z1723,(R (R Z5102 u20 20) u84 84),Z1723,Z1723⟩,⟨(R Z2425 u63 63),Z5668,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3412,Z6938,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3458,Z7016,(R u1 Z15 1)⟩,⟨Z808,Z4490,Z808,Z808⟩,⟨Z1758,(R (R Z5123 u20 20) u84 84),Z1758,Z1758⟩,⟨(R u108 Z2491 108),Z5694,(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3670,Z7189,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,(R (R (R Z4756 u20 20) u76 76) u84 84),Z1082,Z1082⟩,⟨Z1921,Z5223,Z1921,Z1921⟩,⟨(R u52 Z2683 52),(R Z5809 u107 107),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u71 Z367 71),Z3866,Z7383,(R u71 Z367 71)⟩,⟨(R u57 Z1253 57),(R (R Z4911 u20 20) u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2054,Z5466,Z2054,Z2054⟩,⟨(R u127 Z2860 127),Z6726,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z649,(R (R Z4152 u20 20) u84 84),(R Z7748 u28 28),Z649⟩,⟨Z1554,(R Z5022 u107 107),Z1554,Z1554⟩,⟨Z2318,Z5596,Z2318,Z2318⟩,⟨(R u62 Z3181 62),Z6869,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3519,(R Z7057 u74 74),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),Z4548,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1787,(R (R Z5141 u20 20) u84 84),Z1787,Z1787⟩,⟨(R u121 Z2547 121),Z5715,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z290,Z3719,Z7227,Z290⟩,⟨Z1114,(R Z4780 u76 76),Z1114,Z1114⟩,⟨Z1956,Z5255,Z1956,Z1956⟩,⟨Z2755,Z5854,Z2755,Z2755⟩⟩,⟨⟨Z441,(R Z3984 u76 76),Z7443,Z441⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z4955,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2076,Z5504,Z2076,Z2076⟩,⟨Z2908,Z6756,Z2908,Z2908⟩⟩,⟨⟨Z693,(R (R Z4179 u20 20) u84 84),Z693,Z693⟩,⟨(R Z1630 u64 64),Z5054,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u62 Z2351 62),(R Z5623 u107 107),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3319,(R Z6896 u74 74),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3574,(R Z7077 u74 74),(R u65 Z65 65)⟩,⟨(R Z940 u20 20),(R Z4612 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1822,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1822,Z1822⟩,⟨(R Z2611 u122 122),Z5741,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 Z318 71),Z3778,Z7275,(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),(R Z4836 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1984 7),(R Z5283 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2786 62),(R Z6029 u74 74),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z519,(R Z4038 u76 76),Z7506,Z519⟩,⟨Z1387,Z4980,Z1387,Z1387⟩,⟨(R u121 Z2126 121),Z5528,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2946 57),Z6788,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z725 7),Z4318,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),(R (R Z5089 u20 20) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2390 126),(R Z5654 u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3372,Z6921,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z156,Z3615,(R Z7145 u74 74),Z156⟩,⟨Z1047,Z4700,Z1047,Z1047⟩,⟨(R u108 Z1859 108),(R (R Z5178 u20 20) u84 84),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2659,Z5774,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z335 7),Z3825,Z7320,(R u7 Z335 7)⟩,⟨(R Z1208 u20 20),(R Z4879 u76 76),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u71 Z2021 71),Z5433,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2825,Z6449,Z2825,Z2825⟩⟩,⟨⟨Z615,Z4102,Z7637,Z615⟩,⟨Z1464,Z5000,Z1464,Z1464⟩,⟨(R Z2214 u44 44),Z5570,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u57 Z3032 57),Z6833,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z775,Z4392,Z775,Z775⟩,⟨Z1735,(R (R (R Z5106 u20 20) u84 84) u107 107),Z1735,Z1735⟩,⟨(R u127 Z2435 127),(R Z5673 u107 107),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3424,Z6953,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3472,(R Z7037 u74 74),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),Z4499,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1762,(R (R Z5128 u20 20) u84 84),Z1762,Z1762⟩,⟨(R Z2504 u128 128),Z5699,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨Z247,Z3690,(R Z7193 u95 95),Z247⟩,⟨Z1090,(R (R (R Z4760 u20 20) u76 76) u84 84),Z1090,Z1090⟩,⟨Z1925,Z5235,Z1925,Z1925⟩,⟨(R u52 (R Z2692 u20 20) 52),Z5821,(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩⟩,⟨⟨Z386,Z3875,Z7406,Z386⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z4916 u20 20) u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2059,Z5470,Z2059,Z2059⟩,⟨(R u127 Z2866 127),(R Z6737 u74 74),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z653,(R (R Z4160 u20 20) u84 84),(R Z7770 u95 95),Z653⟩,⟨Z1564,Z5029,Z1564,Z1564⟩,⟨Z2325,Z5603,Z2325,Z2325⟩,⟨(R u62 Z3193 62),(R Z6884 u74 74),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3525,(R Z7061 u74 74),(R u1 Z36 1)⟩,⟨(R Z887 u20 20),Z4560,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1792,(R (R Z5145 u20 20) u84 84),Z1792,Z1792⟩,⟨Z2556,Z5726,Z2556,Z2556⟩⟩,⟨⟨Z295,Z3737,Z7242,Z295⟩,⟨(R Z1123 u94 94),(R Z4810 u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1965,Z5263,Z1965,Z1965⟩,⟨Z2764,Z5860,Z2764,Z2764⟩⟩,⟨⟨Z455,(R Z4006 u76 76),(R Z7455 u95 95),Z455⟩,⟨Z1359,Z4963,Z1359,Z1359⟩,⟨Z2080,Z5511,Z2080,Z2080⟩,⟨(R (R Z2926 u116 116) u128 128),Z6761,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4196,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z5061 u20 20) u84 84),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨(R u62 Z2360 62),Z5630,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3325,Z6902,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3591,(R Z7101 u74 74),(R Z87 u74 74)⟩,⟨Z958,Z4634,Z958,Z958⟩,⟨(R u52 Z1830 52),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2620 52),Z5748,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u71 Z322 71),Z3795,Z7295,(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),(R Z4842 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1992 7),Z5298,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2792 62),Z6203,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4056,Z7547,(R (R Z544 u76 76) u107 107)⟩,⟨Z1391,Z4987,Z1391,Z1391⟩,⟨(R Z2157 u44 44),Z5537,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u121 Z2957 121),Z6799,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z742 71),Z4332,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),(R (R (R Z5093 u20 20) u84 84) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2396,Z5659,Z2396,Z2396⟩,⟨Z3378,Z6925,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3620,(R Z7153 u74 74),(R Z165 u20 20)⟩,⟨Z1058,(R Z4737 u76 76),Z1058,Z1058⟩,⟨Z1876,(R (R Z5183 u20 20) u84 84),Z1876,Z1876⟩,⟨(R Z2663 u116 116),Z5781,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z339 7),Z3837,(R Z7333 u28 28),(R u7 Z339 7)⟩,⟨Z1222,(R Z4891 u76 76),Z1222,Z1222⟩,⟨Z2031,Z5446,Z2031,Z2031⟩,⟨(R Z2847 u63 63),(R Z6579 u95 95),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z625,(R (R Z4124 u20 20) u84 84),Z7667,Z625⟩,⟨Z1490,Z5005,Z1490,Z1490⟩,⟨(R u108 Z2285 108),Z5577,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u121 Z3046 121),(R Z6843 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z780,Z4416,Z780,Z780⟩,⟨Z1743,(R (R Z5110 u20 20) u84 84),Z1743,Z1743⟩,⟨(R Z2449 u107 107),Z5680,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3430,Z6976,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,(R (R Z7043 u28 28) u74 74),(R u65 Z23 65)⟩,⟨(R u1 Z827 1),Z4522,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1766,(R (R Z5132 u20 20) u84 84),Z1766,Z1766⟩,⟨(R u57 Z2518 57),Z5705,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z268,Z3707,Z7197,Z268⟩,⟨Z1101,(R (R (R Z4764 u20 20) u76 76) u84 84),Z1101,Z1101⟩,⟨Z1936,Z5247,Z1936,Z1936⟩,⟨Z2729,Z5828,Z2729,Z2729⟩⟩,⟨⟨(R u1 Z398 1),Z3879,Z7418,(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),Z4923,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2068,(R Z5479 u107 107),Z2068,Z2068⟩,⟨Z2878,(R Z6742 u74 74),Z2878,Z2878⟩⟩,⟨⟨Z658,(R (R Z4166 u20 20) u84 84),(R Z7784 u95 95),Z658⟩,⟨(R Z1578 u63 63),Z5037,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2336,Z5609,Z2336,Z2336⟩,⟨(R u127 Z3254 127),(R Z6888 u74 74),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3545,(R Z7069 u74 74),(R u1 Z40 1)⟩,⟨(R u90 Z899 90),Z4574,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1813 u107 107),(R (R Z5150 u20 20) u84 84),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u52 Z2576 52),Z5730,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u7 Z302 7),Z3754,(R Z7251 u28 28),(R u7 Z302 7)⟩,⟨(R Z1128 u94 94),(R Z4818 u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1971,(R Z5268 u107 107),Z1971,Z1971⟩,⟨(R Z2770 u125 125),Z5869,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z465 u26 26),(R (R Z4014 u76 76) u107 107),Z7463,(R Z465 u26 26)⟩,⟨(R Z1365 u28 28),Z4968,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2086 57),Z5519,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2938 57),Z6780,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4220 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1659,(R (R Z5065 u20 20) u84 84),Z1659,Z1659⟩,⟨(R u62 Z2367 62),Z5639,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3339,Z6909,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3596,(R (R Z7119 u74 74) u95 95),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z967 u84 84),Z4652,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1845,(R (R Z5168 u20 20) u84 84),Z1845,Z1845⟩,⟨Z2631,Z5761,Z2631,Z2631⟩⟩,⟨⟨(R u71 Z327 71),Z3803,Z7299,(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),(R Z4847 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1997 7),Z5303,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2807 126),Z6299,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z551,Z4076,(R Z7599 u95 95),Z551⟩,⟨(R u90 Z1424 90),Z4992,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2162 u44 44),Z5546,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6812,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z758,Z4348,Z758,Z758⟩,⟨Z1706,(R (R Z5097 u20 20) u84 84),Z1706,Z1706⟩,⟨Z2406,Z5664,Z2406,Z2406⟩,⟨Z3385,Z6934,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3642,(R Z7162 u74 74),(R Z190 u84 84)⟩,⟨Z1072,(R Z4741 u76 76),Z1072,Z1072⟩,⟨Z1897,(R (R Z5188 u20 20) u84 84),Z1897,Z1897⟩,⟨(R u52 Z2668 52),(R Z5792 u107 107),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u7 Z343 7),Z3854,Z7347,(R u7 Z343 7)⟩,⟨(R Z1229 u84 84),(R Z4899 u76 76),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2036,Z5450,Z2036,Z2036⟩,⟨(R Z2851 u63 63),Z6716,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z631,(R (R Z4136 u20 20) u84 84),Z7677,Z631⟩,⟨(R (R Z1498 u94 94) u125 125),Z5009,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u108 (R (R Z2292 u76 76) u107 107) 108),Z5587,(R u108 (R (R Z2292 u76 76) u107 107) 108),(R u108 (R (R Z2292 u76 76) u107 107) 108)⟩,⟨(R u121 Z3059 121),Z6856,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z794,Z4438,Z794,Z794⟩,⟨Z1750,(R (R Z5115 u20 20) u84 84),Z1750,Z1750⟩,⟨(R (R Z2477 u44 44) u64 64),Z5684,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3443,Z6987,Z3443,Z3443⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38296 ok38296)
