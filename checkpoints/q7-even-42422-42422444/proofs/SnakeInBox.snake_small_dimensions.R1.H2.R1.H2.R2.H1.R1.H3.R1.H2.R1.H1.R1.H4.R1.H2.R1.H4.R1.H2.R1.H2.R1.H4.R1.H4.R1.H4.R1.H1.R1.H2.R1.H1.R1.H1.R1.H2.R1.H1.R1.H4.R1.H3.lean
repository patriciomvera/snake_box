import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s16323 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 981890277923422272) (lf 155653) (lf 155653)) (node (lf 15436792007) (lf 8191327221019652587528) (lf 15436792007) (lf 15436792007)) (lf 2023603) (lf 131956428636256)) (node (node (lf 5972893705) (lf 1008918473428697164) (lf 5972893705) (lf 5972893705)) (node (lf 6107603027) (lf 855771895097180192) (lf 6107603027) (lf 6107603027)) (lf 3227943) (lf 1053928082765594652)) (node (node (lf 10846928735012479320070) (lf 1103509461182251016) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 137453719216338) (lf 3539327) (lf 819754094939258932)) (node (node (lf 1107989974220062870) (lf 138003205521450) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 131407143297191) (lf 12214403126) (lf 8855301946572114755638))) (node (node (node (lf 79791760533807327459983364) (lf 8486466149786613104704) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57729259970569) (lf 87965896540172) (lf 57729259970569) (lf 57729259970569)) (lf 8523800631) (lf 7084360455804573614104)) (node (node (lf 50031738707987) (lf 8634058128869695373398) (lf 50031738707987) (lf 50031738707987)) (node (lf 103367511432038939215151174) (lf 7674737355146901635140) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3260743) (lf 819749698234925100)) (node (node (lf 58827831877675) (lf 1130491477466808342) (lf 58827831877675) (lf 58827831877675)) (lf 53332690034719) (lf 139648178307096) (lf 8855301945472603127860)) (node (node (lf 1414164371814629402) (lf 1103509465343000646) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 66528037642313) (lf 123157785346106) (lf 8634058111277509328950))) (node (node (node (lf 99516339658901) (lf 1144019866925072448) (lf 99516339658901) (lf 99516339658901)) (node (lf 44535388921869) (lf 720657309206052884) (lf 44535388921869) (lf 44535388921869)) (lf 16779215068) (lf 954846689523990552)) (node (node (lf 120957017759892) (lf 1053962167626055770) (lf 120957017759892) (lf 120957017759892)) (lf 66526426882133) (lf 3539291) (lf 8265060173910305767468)) (node (node (lf 7449600047) (lf 16844931098) (lf 7449600047) (lf 7449600047)) (lf 1585320401457315920) (lf 98967589650476) (lf 8265105214304626065460)) (node (node (lf 106115691405495) (lf 1130534363252768862) (lf 106115691405495) (lf 106115691405495)) (lf 925741) (lf 12885884992) (lf 981886979388538938))) (node (node (node (lf 14362542231) (lf 1008926169741606984) (lf 14362542231) (lf 14362542231)) (node (lf 7449731143) (lf 8191327228716233981974) (lf 7449731143) (lf 7449731143)) (lf 3244301) (lf 1080947481506611224)) (node (node (lf 87046201075363972919787536) (lf 1144040757646000230) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 66526963769369) (lf 3506547) (lf 1080958476085919788)) (node (node (lf 134152566751396) (lf 1130525563267301412) (lf 134152566751396) (lf 134152566751396)) (lf 15705358563) (lf 100067638165556) (lf 1144013269855305780)) (node (node (lf 55530505183301) (lf 7305631303900850290696) (lf 55530505183301) (lf 55530505183301)) (lf 139654084813030) (lf 119860995244116) (lf 1008908579166224442)))) (node (node (node (node (lf 548899) (lf 1080969471201968192) (lf 548899) (lf 548899)) (node (lf 40136939708425) (lf 81368826675212) (lf 40136939708425) (lf 40136939708425)) (lf 1859795) (lf 15704342628)) (node (node (lf 88520954929289) (lf 1080976068271964236) (lf 88520954929289) (lf 88520954929289)) (node (lf 14698602707) (lf 8560262118987189125158) (lf 14698602707) (lf 14698602707)) (lf 3375413) (lf 6715425585324827770924)) (node (node (lf 15503646887) (lf 137999446966284) (lf 15503646887) (lf 15503646887)) (lf 14832853197) (lf 94568200896536) (lf 9371765743541136310324)) (node (node (lf 8120623157) (lf 1130512370872401982) (lf 8120623157) (lf 8120623157)) (lf 9076843046387410583718) (lf 123157516910646) (lf 954863182198407222))) (node (node (node (lf 9887797112474236461060) (lf 8855446067257749012544) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 57730333745161) (lf 972881979022753804) (lf 57730333745161) (lf 57730333745161)) (lf 17114783959) (lf 6863008534118911098904)) (node (node (lf 1286173) (lf 1053959967663226966) (lf 1286173) (lf 1286173)) (node (lf 122610110881991) (lf 8560226106682844512324) (lf 122610110881991) (lf 122610110881991)) (lf 3178833) (lf 864785693166534700)) (node (node (lf 10994736881380318609451) (lf 1130512368188047382) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 105785658228184424664121374) (lf 102265050841116) (lf 1008905279020531764)) (node (node (lf 16778748082) (lf 138003205521482) (lf 16778748082) (lf 16778748082)) (lf 7181459531) (lf 131953878499386) (lf 1053942375477182518))) (node (node (node (lf 98966516727957) (lf 112158239719496) (lf 98966516727957) (lf 98966516727957)) (node (lf 120960239378628) (lf 7969849205141493235732) (lf 120960239378628) (lf 120960239378628)) (lf 1720444884563509310) (lf 7896161310237346398232)) (node (node (lf 2080595991) (lf 1080987063388242016) (lf 2080595991) (lf 2080595991)) (lf 53332287348761) (lf 3408225) (lf 918828890037256236)) (node (node (lf 1974465) (lf 138004682096666) (lf 1974465) (lf 1974465)) (lf 123710025179345) (lf 11543314476) (lf 981883681524891700)) (node (node (lf 105565935583414) (lf 5903633718300100444168) (lf 105565935583414) (lf 105565935583414)) (lf 1957999) (lf 14630469704) (lf 1144016568389795898))) (node (node (node (lf 1677910037) (lf 123152013983816) (lf 1677910037) (lf 1677910037)) (node (lf 62127843418185) (lf 972865486348091418) (lf 62127843418185) (lf 62127843418185)) (lf 3260687) (lf 810733702887145500)) (node (node (lf 123708011454617) (lf 137997836189704) (lf 123708011454617) (lf 123708011454617)) (lf 123709622509721) (lf 3424633) (lf 1035922480349102124)) (node (node (lf 1499191) (lf 1130507971215212582) (lf 1499191) (lf 1499191)) (lf 1892455) (lf 112162266251316) (lf 8633913996089433210934)) (node (node (lf 14228750533) (lf 7231979435594699227144) (lf 14228750533) (lf 14228750533)) (lf 132507192074449) (lf 131955623329876) (lf 1144016568390025274)))) (node (node (node (node (lf 2483101701) (lf 918839883811356736) (lf 2483101701) (lf 2483101701)) (node (lf 57730333745223) (lf 936831191234035724) (lf 57730333745223) (lf 57730333745223)) (lf 2007253) (lf 128658296356966)) (node (node (lf 972865490711134356) (lf 8265105231896812109908) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1531272257522401300) (lf 1044943972181000234) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3359035) (lf 8633886968994110799916)) (node (node (lf 1368201) (lf 16844931084) (lf 1368201) (lf 1368201)) (lf 15101304989) (lf 105563317338136) (lf 864790089333997620)) (node (node (lf 4362510361) (lf 1130525565012131902) (lf 4362510361) (lf 4362510361)) (lf 62129454243941) (lf 131953610063926) (lf 100062269603894))) (node (node (node (lf 2214731785) (lf 8634112159970596012096) (lf 2214731785) (lf 2214731785)) (node (lf 58829979607107) (lf 5903633724897170210836) (lf 58829979607107) (lf 58829979607107)) (lf 16577650871) (lf 819738703118647320)) (node (node (lf 18143888187405) (lf 1144031961552978006) (lf 18143888187405) (lf 18143888187405)) (node (lf 118211661586583) (lf 8560262136579375169606) (lf 118211661586583) (lf 118211661586583)) (lf 3424597) (lf 954857684640268332)) (node (node (lf 3020251173) (lf 1130525562327777302) (lf 3020251173) (lf 3020251173)) (lf 140202699612375) (lf 119857237147676) (lf 7822338320538517733428)) (node (node (lf 35738356244511) (lf 1130525566220091472) (lf 35738356244511) (lf 35738356244511)) (lf 16779165931) (lf 112163071557696) (lf 8855491097756464660534))) (node (node (node (lf 1237015) (lf 1053958868151468104) (lf 1237015) (lf 1237015)) (node (lf 120960239378628) (lf 7969714098252183502870) (lf 120960239378628) (lf 120960239378628)) (lf 3293443) (lf 8265105198911463276568)) (node (node (lf 6375596055) (lf 1144037459111116896) (lf 6375596055) (lf 6375596055)) (lf 53332287332425) (lf 3309923) (lf 954857687056285740)) (node (node (lf 3959857203) (lf 1130512368859136032) (lf 3959857203) (lf 3959857203)) (lf 1013431976714698912) (lf 119858310889516) (lf 1008905280631341108)) (node (node (lf 139650796044470) (lf 7674521149379438624776) (lf 139650796044470) (lf 139650796044470)) (lf 69826438324303) (lf 983112) (lf 954865383637680186))) (node (node (node (lf 1677910025) (lf 128649974808648) (lf 1677910025) (lf 1677910025)) (node (lf 101553901283135817486237712) (lf 118753161723930) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3277079) (lf 837755300651417628)) (node (node (lf 123158188531868) (lf 1130494775062216712) (lf 123158188531868) (lf 123158188531868)) (lf 119311374647448) (lf 3187075) (lf 1144008871808794668)) (node (node (lf 34638307581975) (lf 1130522264866586662) (lf 34638307581975) (lf 34638307581975)) (lf 57731273252903) (lf 123157382692916) (lf 7527136373262611120182)) (node (node (lf 56630687899719) (lf 7674728314962298044424) (lf 56630687899719) (lf 56630687899719)) (lf 1666396739890462770) (lf 14630551642) (lf 8855491099955487916090)))) (node (node (node (node (lf 188423) (lf 8265096213702441074752) (lf 188423) (lf 188423)) (node (lf 57729796874309) (lf 4966268940) (lf 57729796874309) (lf 57729796874309)) (lf 8121147479) (lf 16107110512)) (node (node (lf 32437673631771) (lf 1008922872817385556) (lf 32437673631771) (lf 32437673631771)) (node (lf 9003002017000365523092) (lf 7674728344649111994430) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3522875) (lf 819749695013699628)) (node (node (lf 15637717129) (lf 138004682096652) (lf 15637717129) (lf 15637717129)) (lf 1826911) (lf 123155503644696) (lf 8043645206227906461748)) (node (node (lf 1405158271735988248) (lf 138001997447238) (lf 1405158271735988248) (lf 1405158271735988248)) (lf 66527500755017) (lf 12482838586) (lf 918834387595395126))) (node (node (node (lf 1220629) (lf 1053947873974894656) (lf 1220629) (lf 1220629)) (node (lf 12175328519692063694914) (lf 81368826724372) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 2056411) (lf 864774696171208728)) (node (node (lf 10738704532) (lf 8634112174264247173210) (lf 10738704532) (lf 10738704532)) (lf 9076798001593970114710) (lf 3359067) (lf 94564711465004)) (node (node (lf 4228243499) (lf 137999849668634) (lf 4228243499) (lf 4228243499)) (lf 139653010940118) (lf 128653330300956) (lf 7896161325630509187124)) (node (node (lf 34638576148511) (lf 1103509466550960216) (lf 34638576148511) (lf 34638576148511)) (lf 876621) (lf 123158187999296) (lf 1144014369366933558))) (node (node (node (lf 84023517546408279848181766) (lf 1008923970718318664) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 7449747535) (lf 882787995303313430) (lf 7449747535) (lf 7449747535)) (lf 3260681) (lf 9371927857734559154200)) (node (node (lf 53328528777233) (lf 1144042956669141092) (lf 53328528777233) (lf 53328528777233)) (lf 48933972287513) (lf 3359091) (lf 1008900881242652716)) (node (node (lf 12550856883) (lf 1130525562998865952) (lf 12550856883) (lf 12550856883)) (lf 6913040483) (lf 128654404042796) (lf 1035926878395613236)) (node (node (lf 5033746499) (lf 855758700152045576) (lf 5033746499) (lf 5033746499)) (lf 140203907735783) (lf 13691027532) (lf 8265123232001670463546))) (node (node (node (lf 1677893641) (lf 128650914381896) (lf 1677893641) (lf 1677893641)) (node (lf 16107839692) (lf 972886377069330458) (lf 16107839692) (lf 16107839692)) (lf 3490077) (lf 85768618442780)) (node (node (lf 6644097059) (lf 137997836697608) (lf 6644097059) (lf 6644097059)) (lf 1558297154224275482) (lf 3383707) (lf 7822239241346715402292)) (node (node (lf 855784546461073558) (lf 138001460477994) (lf 855784546461073558) (lf 855784546461073558)) (lf 128108608643271) (lf 131953475846196) (lf 8265006136212335362102)) (node (node (lf 98531217821735768226848774) (lf 7969885227341442498568) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2007219) (lf 14630715482) (lf 1144016568390189114))))) (node (node (node (node (node (lf 286725) (lf 1008911876090298432) (lf 286725) (lf 286725)) (node (lf 44535120453701) (lf 8560262102494514708488) (lf 44535120453701) (lf 44535120453701)) (lf 2056419) (lf 15033368672)) (node (node (lf 88520954929301) (lf 8855446073854818779212) (lf 88520954929301) (lf 88520954929301)) (node (lf 6107619411) (lf 8560181053094384680996) (lf 6107619411) (lf 6107619411)) (lf 3260711) (lf 9371999917527620468764)) (node (node (lf 10847144907794593103878) (lf 1130534357481406472) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 137453853434066) (lf 12214255623) (lf 8486322028001467220020)) (node (node (lf 9076653868811560468630) (lf 138003608223786) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 9076870068535266394310) (lf 112162400469046) (lf 864791192066850870))) (node (node (node (lf 9740205138888510980100) (lf 8855401031261475225664) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 57730333810761) (lf 972865486348091404) (lf 57730333810761) (lf 57730333810761)) (lf 7986798679) (lf 810731502521712664)) (node (node (lf 10404224882845128286226) (lf 9371927891819419615318) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103367511432038939215151126) (lf 7969885260326791331908) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293511) (lf 8633913990591875072044)) (node (node (lf 58827831894059) (lf 1130494776001740822) (lf 58827831894059) (lf 58827831894059)) (lf 69825498701911) (lf 94568469331996) (lf 864790092555223092)) (node (node (lf 1414164371814563866) (lf 1130531063107223622) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 16175145191) (lf 12483067962) (lf 981884782378696758))) (node (node (node (lf 117108525703317) (lf 112156897542216) (lf 117108525703317) (lf 117108525703317)) (node (lf 42336231399437) (lf 7969714097152671875092) (lf 42336231399437) (lf 42336231399437)) (lf 2089087) (lf 963853888912949272)) (node (node (lf 2214846491) (lf 9371999951612480929882) (lf 2214846491) (lf 2214846491)) (lf 48934106603545) (lf 3277151) (lf 918828888695078956)) (node (node (lf 1581229) (lf 138002668584986) (lf 1581229) (lf 1581229)) (lf 1585320401457315872) (lf 100067101294636) (lf 8486466143189543338036)) (node (node (lf 140200686117051) (lf 1130534363923857512) (lf 140200686117051) (lf 140200686117051)) (lf 827469) (lf 139650862661696) (lf 102261292859450))) (node (node (node (lf 117659959230615) (lf 119853479051336) (lf 117659959230615) (lf 117659959230615)) (node (lf 7449862223) (lf 87963749056538) (lf 7449862223) (lf 7449862223)) (lf 3162383) (lf 774704902646890524)) (node (node (lf 106113677893785) (lf 9372026982006338224234) (lf 106113677893785) (lf 106113677893785)) (lf 66526426767385) (lf 3252619) (lf 94566053871660)) (node (node (lf 134152566751380) (lf 1103509463061299236) (lf 134152566751380) (lf 134152566751380)) (lf 7047258211) (lf 102266661453876) (lf 837769591081353270)) (node (node (lf 55531042054213) (lf 7674566185375712411656) (lf 55531042054213) (lf 55531042054213)) (lf 139654017663206) (lf 14227898452) (lf 1035930175722520634)))) (node (node (node (node (lf 9518817198302440767492) (lf 105561169920064) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 48933703852103) (lf 972858889278226444) (lf 48933703852103) (lf 48933703852103)) (lf 1859763) (lf 16107044964)) (node (node (lf 119307817394327) (lf 112158239916108) (lf 119307817394327) (lf 119307817394327)) (node (lf 1531272257522516036) (lf 104458571202602) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3424567) (lf 810742495758942252)) (node (node (lf 15436529831) (lf 16844668940) (lf 15436529831) (lf 15436529831)) (lf 14832853149) (lf 98966247473176) (lf 8264979113515059462196)) (node (node (lf 4362526745) (lf 138001460576318) (lf 4362526745) (lf 4362526745)) (lf 9076870068535266164902) (lf 12214632502) (lf 963870381587365942))) (node (node (node (lf 9887797121270329483268) (lf 1008911877701107776) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 99135754527527676485861384) (lf 1044943972181000204) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 17114783927) (lf 7084369463003828371480)) (node (node (lf 18143888236565) (lf 8634112172065223917654) (lf 18143888236565) (lf 18143888236565)) (node (lf 122610110881943) (lf 8560262135479863541828) (lf 122610110881943) (lf 122610110881943)) (lf 3211601) (lf 8633941012189639344172)) (node (node (lf 10994736881380318601250) (lf 137998776221718) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 123710025195735) (lf 105563585773596) (lf 98962757976116)) (node (node (lf 1564735) (lf 138003608223818) (lf 1564735) (lf 1564735)) (lf 7181262891) (lf 12483231802) (lf 1080963973644058678))) (node (node (node (lf 116558702772373) (lf 963886874261880904) (lf 116558702772373) (lf 116558702772373)) (node (lf 13960323268) (lf 972859988789903382) (lf 13960323268) (lf 13960323268)) (lf 140203773386943) (lf 8265096191712208519192)) (node (node (lf 4228112411) (lf 123153356193888) (lf 4228112411) (lf 4228112411)) (lf 66526426882121) (lf 3440993) (lf 8265096202707324796972)) (node (node (lf 16107700396) (lf 1130494776672829472) (lf 16107700396) (lf 16107700396)) (lf 123710025113761) (lf 112161729380396) (lf 8855419039062914973748)) (node (node (lf 1144019871287689398) (lf 7010438362724686807048) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 69826572574827) (lf 15033172040) (lf 8265060181606887161914))) (node (node (node (lf 18143619768329) (lf 1053965465221333064) (lf 18143619768329) (lf 18143619768329)) (node (lf 62128917192781) (lf 999887084514967578) (lf 62128917192781) (lf 62128917192781)) (lf 3293455) (lf 819740898920677404)) (node (node (lf 105563922071704) (lf 1130485978969063432) (lf 105563922071704) (lf 105563922071704)) (lf 123709622493337) (lf 3449251) (lf 8855491092258906521644)) (node (node (lf 4228309031) (lf 1130512369261789222) (lf 4228309031) (lf 4228309031)) (lf 57731273482279) (lf 116560312827956) (lf 8855274924974350483510)) (node (node (lf 1671365) (lf 7305766411889671651336) (lf 1671365) (lf 1671365)) (lf 16175194345) (lf 139652204838996) (lf 8634112156672061128762)))) (node (node (node (node (lf 1409392645) (lf 8855355995265201438784) (lf 1409392645) (lf 1409392645)) (node (lf 48933166964745) (lf 87963077918732) (lf 48933166964745) (lf 48933166964745)) (lf 2007221) (lf 15436021862)) (node (node (lf 972861642219094152) (lf 963886876543598676) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 119311307415701) (lf 118753161986090) (lf 119311307415701) (lf 119311307415701)) (lf 3391803) (lf 8855247897879028072492)) (node (node (lf 1908903) (lf 138002668584972) (lf 1908903) (lf 1908903)) (lf 14832804045) (lf 10201137176) (lf 7527136372163099492404)) (node (node (lf 8120705077) (lf 1130531062570352702) (lf 8120705077) (lf 8120705077)) (lf 66527500755045) (lf 12214796342) (lf 1080963973643829302))) (node (node (node (lf 5435957257) (lf 8855473088855513284672) (lf 5435957257) (lf 5435957257)) (node (lf 12175256455500821782594) (lf 720657306387431444) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 1693419988264484952) (lf 9371765728147973521432)) (node (node (lf 1279039888305635340) (lf 8634085152666482901082) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 122609976533143) (lf 8191327260602071187536) (lf 122609976533143) (lf 122609976533143)) (lf 3490133) (lf 963864884029227052)) (node (node (lf 3020251149) (lf 1130534358420930582) (lf 3020251149) (lf 3020251149)) (lf 123160269373654) (lf 123155772080156) (lf 918833286741590068)) (node (node (lf 69823350956091) (lf 1103509466014089296) (lf 69823350956091) (lf 69823350956091)) (lf 16779141346) (lf 116561118134336) (lf 1053942376416755766))) (node (node (node (lf 47832447000599) (lf 116556286296136) (lf 47832447000599) (lf 47832447000599)) (node (lf 5436465227) (lf 8191075027137100775446) (lf 5436465227) (lf 5436465227)) (lf 3318163) (lf 963853891194765336)) (node (node (lf 6375858207) (lf 1053968763756265572) (lf 6375858207) (lf 6375858207)) (lf 66526963769429) (lf 3457383) (lf 963864884968865836)) (node (node (lf 3959873587) (lf 137999447310368) (lf 3959873587) (lf 3959873587)) (lf 1013431976446263456) (lf 123156845821996) (lf 1053941275965554740)) (node (node (lf 1581121) (lf 7969669054559328321544) (lf 1581121) (lf 1581121)) (lf 69826438324271) (lf 17046683720) (lf 8043744288718243676218))) (node (node (node (lf 48929945346057) (lf 131948912345160) (lf 48929945346057) (lf 48929945346057)) (node (lf 101553901350691461298454544) (lf 104458571202586) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3293463) (lf 864776895194464284)) (node (node (lf 123158188531864) (lf 137997836435464) (lf 123158188531864) (lf 123158188531864)) (lf 123159866687640) (lf 3219847) (lf 7084369478396991160372)) (node (node (lf 93696104730988573316399126) (lf 1130525563401519142) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 61029808136231) (lf 12080414772) (lf 7822284278442500816950)) (node (node (lf 56630687883331) (lf 7969876220142187741192) (lf 56630687883331) (lf 56630687883331)) (lf 2056437) (lf 126458467762266) (lf 1053944575440011322)))) (node (node (node (node (lf 319495) (lf 8855392024062220468288) (lf 319495) (lf 319495)) (node (lf 44535120437257) (lf 118753161592844) (lf 44535120437257) (lf 44535120437257)) (lf 8121147447) (lf 17046683768)) (node (node (lf 50029859676187) (lf 1053958868151599188) (lf 50029859676187) (lf 50029859676187)) (node (lf 9003002018649834291348) (lf 8560172060188781084734) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3547567) (lf 819749696892747820)) (node (node (lf 1908873) (lf 137998641610772) (lf 1908873) (lf 1908873)) (lf 53332690034775) (lf 10201366552) (lf 8265006135112823734324)) (node (node (lf 1531963) (lf 1130517868967493702) (lf 1531963) (lf 1531963)) (lf 66528037642341) (lf 112162668904506) (lf 954863184614424630))) (node (node (node (lf 46731190509587) (lf 9371999937318829768768) (lf 46731190509587) (lf 46731190509587)) (node (lf 1679437) (lf 972858889278275604) (lf 1679437) (lf 1679437)) (lf 2056379) (lf 8855301930079440338968)) (node (node (lf 120957017759892) (lf 8855473103149164445786) (lf 120957017759892) (lf 120957017759892)) (lf 1777753) (lf 3391835) (lf 1053936877918814252)) (node (node (lf 7449468971) (lf 16844668954) (lf 7449468971) (lf 7449468971)) (lf 139652943790294) (lf 131951865233436) (lf 8265096207105371308084)) (node (node (lf 69823216705591) (lf 1130531064315183192) (lf 69823216705591) (lf 69823216705591)) (lf 876589) (lf 12885721152) (lf 864793387868880954))) (node (node (node (lf 84023517546408279781031942) (lf 117654455763016) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 5302214727) (lf 7674728322658879438870) (lf 5302214727) (lf 5302214727)) (lf 3293449) (lf 1008889887468552216)) (node (node (lf 53330676293661) (lf 131949449314404) (lf 53330676293661) (lf 53330676293661)) (lf 66526426865689) (lf 3391859) (lf 1008900882584829996)) (node (node (lf 1482805) (lf 1130531060557086752) (lf 1482805) (lf 1482805)) (lf 7181492323) (lf 131952938975276) (lf 8855491096656953032756)) (node (node (lf 6644392003) (lf 972852292208508936) (lf 6644392003) (lf 6644392003)) (lf 140203773485287) (lf 131955086458956) (lf 8486484160886587736122))) (node (node (node (lf 2214797321) (lf 131949449314376) (lf 2214797321) (lf 2214797321)) (node (lf 16107962577) (lf 118753161986074) (lf 16107962577) (lf 16107962577)) (lf 3178785) (lf 963856090218020892)) (node (node (lf 55528894341157) (lf 1130517864806744072) (lf 55528894341157) (lf 55528894341157)) (lf 1558295504352788506) (lf 3408255) (lf 7896026217641687826484)) (node (node (lf 1107989974220161190) (lf 138001997414442) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 131407277777095) (lf 12080578612) (lf 864791190724673590)) (node (node (lf 98531217821735768159698950) (lf 8560181037701221892104) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2056439) (lf 139652607492186) (lf 918839882200711232))))) (node (node (node (node (node (lf 548869) (lf 105559827742784) (lf 548869) (lf 548869)) (node (lf 48933166964805) (lf 81366679191564) (lf 48933166964805) (lf 48933166964805)) (lf 2056403) (lf 139653010145376)) (node (node (lf 84122774184073) (lf 1008918474770874444) (lf 84122774184073) (lf 84122774184073)) (node (lf 14430150867) (lf 91264431505446) (lf 14430150867) (lf 14430150867)) (lf 3309863) (lf 1080949680529866780)) (node (node (lf 10847144912193109417990) (lf 137998641561612) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 15101305051) (lf 12885426183) (lf 8855256909476329340980)) (node (node (lf 4362526773) (lf 138004279394346) (lf 4362526773) (lf 4362526773)) (lf 9076870068535266394278) (lf 116560447045686) (lf 9371810780636921724982))) (node (node (node (lf 9740205143287027277830) (lf 963875881427320896) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 48933703852041) (lf 118753161723916) (lf 48933703852041) (lf 48933703852041)) (lf 7986667575) (lf 8855247886883911794712)) (node (node (lf 10404368998033204142098) (lf 1008923972329013334) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103367511405016791359471638) (lf 8560181070686570725444) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3490121) (lf 864785691287486508)) (node (node (lf 10994520702001000833058) (lf 137998775959574) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 69825364451415) (lf 98966515908636) (lf 9371810779537410097204)) (node (node (lf 137451705688242) (lf 1130534361642156102) (lf 137451705688242) (lf 137451705688242)) (lf 16108036326) (lf 126456320278586) (lf 9371927874227233570870))) (node (node (node (lf 117110136316053) (lf 1053954470104891464) (lf 117110136316053) (lf 117110136316053)) (node (lf 5167996941) (lf 972858889278406676) (lf 5167996941) (lf 5167996941)) (lf 69826438225983) (lf 1008889885857742872)) (node (node (lf 2214846487) (lf 9372026973210245202010) (lf 2214846487) (lf 2214846487)) (lf 53332287348809) (lf 3318163) (lf 8633995055385167888428)) (node (node (lf 1974445) (lf 138003608223770) (lf 1974445) (lf 1974445)) (lf 1585320401457250336) (lf 102266124582956) (lf 8855401024664405458996)) (node (node (lf 140200686117047) (lf 5534689829625983565832) (lf 140200686117047) (lf 140200686117047)) (lf 827437) (lf 13690830920) (lf 1035930175722291258))) (node (node (node (lf 14362787991) (lf 1053962166686400584) (lf 14362787991) (lf 14362787991)) (node (lf 1712209) (lf 855771894291628058) (lf 1712209) (lf 1712209)) (lf 3211535) (lf 6715425576528734748700)) (node (node (lf 123705863938201) (lf 1144042956669255786) (lf 123705863938201) (lf 123705863938201)) (lf 123709622509781) (lf 3375481) (lf 1144008871808630828)) (node (node (lf 1098977826827436180) (lf 1130531060825522212) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 6778806341) (lf 105565196386356) (lf 8043618185729653817398)) (node (node (lf 55531042086981) (lf 7969714090555602108424) (lf 55531042086981) (lf 55531042086981)) (lf 1974385) (lf 126458065109076) (lf 1053944574500438074)))) (node (node (node (node (lf 872488965) (lf 1144019866924679232) (lf 872488965) (lf 872488965)) (node (lf 57729796874311) (lf 882787994900283404) (lf 57729796874311) (lf 57729796874311)) (lf 1728691) (lf 983140)) (node (node (lf 119307280507017) (lf 1080976068808933452) (lf 119307280507017) (lf 119307280507017)) (node (lf 1531272257522515988) (lf 1044942872669356074) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3277113) (lf 7527082324569524437036)) (node (node (lf 1368229) (lf 138001460477964) (lf 1368229) (lf 1368229)) (lf 15101305045) (lf 100065759117336) (lf 8633913994989921583156)) (node (node (lf 8120705079) (lf 1130517868430622782) (lf 8120705079) (lf 8120705079)) (lf 9076870067985174806694) (lf 126456051843126) (lf 981884780365283382))) (node (node (node (lf 9961593105864873607174) (lf 1053947873035321408) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58829979623499) (lf 999917870841004044) (lf 58829979623499) (lf 58829979623499)) (lf 16577781975) (lf 819738699897421848)) (node (node (lf 18143888236557) (lf 9371981935014948159574) (lf 18143888236557) (lf 18143888236557)) (node (lf 119311441649815) (lf 7969930297422576746566) (lf 119311441649815) (lf 119311441649815)) (lf 3375445) (lf 864785694508711980)) (node (node (lf 1417261) (lf 1130517865746268182) (lf 1417261) (lf 1417261)) (lf 140202833862875) (lf 10469572636) (lf 1080962874132201524)) (node (node (lf 35738356244535) (lf 138004279394378) (lf 35738356244535) (lf 35738356244535)) (lf 61030076604459) (lf 139650460008506) (lf 100063612010550))) (node (node (node (lf 116560313385109) (lf 1008922871206674504) (lf 116560313385109) (lf 116560313385109)) (node (lf 14765654221) (lf 999881586956779542) (lf 14765654221) (lf 14765654221)) (lf 1148555360443678942) (lf 954846691940007960)) (node (node (lf 6375596059) (lf 1053965466160939104) (lf 6375596059) (lf 6375596059)) (lf 48934106505241) (lf 3490145) (lf 954857685714108460)) (node (node (lf 1466419) (lf 137999447048224) (lf 1466419) (lf 1466419)) (lf 1013431976714764496) (lf 116559775957036) (lf 981883682867068980)) (node (node (lf 139650863194298) (lf 7231799291609604079624) (lf 139650863194298) (lf 139650863194298)) (lf 69826572574823) (lf 819272) (lf 918836585276473402))) (node (node (node (lf 2214797335) (lf 123153356161096) (lf 2214797335) (lf 2214797335)) (node (lf 62128917192777) (lf 972868784883023898) (lf 62128917192777) (lf 62128917192777)) (lf 3162391) (lf 819740902141902876)) (node (node (lf 123156108116120) (lf 137997836304392) (lf 123156108116120) (lf 123156108116120)) (lf 123159866687700) (lf 3473785) (lf 1053936878858616876)) (node (node (lf 4228309015) (lf 137999849963558) (lf 4228309015) (lf 4228309015)) (lf 61029942616135) (lf 117659824472116) (lf 837769594302578742)) (node (node (lf 1736901) (lf 7674701293364533772296) (lf 1736901) (lf 1736901)) (lf 16175194321) (lf 14362116182) (lf 8855473085556978401338)))) (node (node (node (node (lf 4630683653) (lf 918839885153534016) (lf 4630683653) (lf 4630683653)) (node (lf 57729259986953) (lf 2818785292) (lf 57729259986953) (lf 57729259986953)) (lf 8523817079) (lf 131957099724906)) (node (node (lf 972865490711134344) (lf 1008922871475208276) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 9003002018649834406036) (lf 1044953867785797674) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3440955) (lf 810742498980167724)) (node (node (lf 1351817) (lf 138003608223756) (lf 1351817) (lf 1351817)) (lf 14832803997) (lf 112160387203096) (lf 7822284277342989189172)) (node (node (lf 8120606745) (lf 1130534361105285182) (lf 8120606745) (lf 8120606745)) (lf 57731273498697) (lf 139650191573046) (lf 100063611781174))) (node (node (node (lf 5436088337) (lf 1035933475465379904) (lf 5436088337) (lf 5436088337)) (node (lf 12175328513094859710530) (lf 81366679240724) (lf 12175328513094859710530) (lf 12175328513094859710530)) (lf 2089211) (lf 7084387477402337886232)) (node (node (lf 1279038238836817932) (lf 9371954915616207143002) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9076798002144061571222) (lf 8560262142076933308496) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3359063) (lf 981879282807144492)) (node (node (lf 1417380) (lf 137999446966298) (lf 1417380) (lf 1417380)) (lf 1144037465621479638) (lf 10469802012) (lf 8855355988668131672116)) (node (node (lf 69823350956087) (lf 1130531063778312272) (lf 69823350956087) (lf 69823350956087)) (lf 925803) (lf 117660629778496) (lf 9371999931821271629878))) (node (node (node (lf 84022336846697872777953286) (lf 1144030862041055304) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5436465223) (lf 82468338483222) (lf 5436465223) (lf 5436465223)) (lf 3178761) (lf 9371909843336049639448)) (node (node (lf 1318945) (lf 126451891093604) (lf 1318945) (lf 1318945)) (lf 53332287332377) (lf 3285391) (lf 8634040091381441675308)) (node (node (lf 12282405043) (lf 1130517866417356832) (lf 12282405043) (lf 12282405043)) (lf 1013430876934635680) (lf 11543543852) (lf 1080962874132430900)) (node (node (lf 12953575585) (lf 8191029983444245594120) (lf 12953575585) (lf 12953575585)) (lf 132507192090855) (lf 119860458373196) (lf 963872581550260282))) (node (node (node (lf 5972893719) (lf 8053882952) (lf 5972893719) (lf 5972893719)) (node (lf 132506252353741) (lf 972881979022753818) (lf 132506252353741) (lf 132506252353741)) (lf 3195163) (lf 8855301932278463594524)) (node (node (lf 2617548835) (lf 1130507969201946632) (lf 2617548835) (lf 2617548835)) (lf 123159866671256) (lf 3416479) (lf 819754093060210740)) (node (node (lf 105015642841239) (lf 1130531060959739942) (lf 105015642841239) (lf 105015642841239)) (lf 108203214782563847118798918) (lf 126455917625396) (lf 7896071254737473241142)) (node (node (lf 98530627489893313900199942) (lf 8560172030501967134728) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2007267) (lf 128657491050586) (lf 9371999934020294885434)))) (node (node (node (node (lf 1122313) (lf 954868682172563520) (lf 1122313) (lf 1122313)) (node (lf 57730333745221) (lf 87963749056524) (lf 57730333745221) (lf 57730333745221)) (lf 8523800679) (lf 774702706844860440)) (node (node (lf 50031738724379) (lf 116556286427220) (lf 50031738724379) (lf 50031738724379)) (node (lf 1761367) (lf 7674737351848366751806) (lf 1761367) (lf 1761367)) (lf 3162439) (lf 8633895976193365557292)) (node (node (lf 32438747504683) (lf 1130491477332590612) (lf 32438747504683) (lf 32438747504683)) (lf 53332690034767) (lf 131951596797976) (lf 864790091213045812)) (node (node (lf 34638576115739) (lf 1130522267014070342) (lf 34638576115739) (lf 34638576115739)) (lf 62129454227529) (lf 116560715481146) (lf 963870383869182006))) (node (node (node (lf 46731190509573) (lf 1080969471739166784) (lf 46731190509573) (lf 46731190509573)) (node (lf 44535388921925) (lf 720657307058569236) (lf 44535388921925) (lf 44535388921925)) (lf 2056413) (lf 864774699392434200)) (node (node (lf 14765260957) (lf 9371981937213971415130) (lf 14765260957) (lf 14765260957)) (lf 53332287348821) (lf 3440987) (lf 1080958476085690412)) (node (node (lf 4228243495) (lf 138001460477978) (lf 4228243495) (lf 4228243495)) (lf 1843297) (lf 10469965852) (lf 8855392017465150701620)) (node (node (lf 69823216705583) (lf 1130534362850115672) (lf 69823216705583) (lf 69823216705583)) (lf 925797) (lf 126456722931776) (lf 8633941019886220738618))) (node (node (node (lf 118209782161559) (lf 117655797940296) (lf 118209782161559) (lf 118209782161559)) (node (lf 6375989323) (lf 7674737329858134196246) (lf 6375989323) (lf 6375989323)) (lf 3178765) (lf 9371954879332323426328)) (node (node (lf 87045020344130017658339344) (lf 9371999958209550696550) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 66526963769417) (lf 3424627) (lf 1035922479141126188)) (node (node (lf 1387137825643986964) (lf 1130534359092019232) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 106993846205060452603936802) (lf 11543707692) (lf 9371999930721760002100)) (node (node (lf 1613893) (lf 7010483398720960593928) (lf 1613893) (lf 1613893)) (lf 1144046262788374758) (lf 13691191372) (lf 8634058113476532584506))) (node (node (node (lf 48930482233353) (lf 954875279242330188) (lf 48930482233353) (lf 48930482233353)) (node (lf 1728595) (lf 999917870841004058) (lf 1728595) (lf 1728595)) (lf 3244321) (lf 8634112140179386712092)) (node (node (lf 12148121765) (lf 1130522262853320712) (lf 12148121765) (lf 12148121765)) (lf 1126021967399051474) (lf 3441023) (lf 8043600170231632674868)) (node (node (lf 1107989974220161174) (lf 16844931114) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 131407277777063) (lf 102266795671606) (lf 8486367065097252634678)) (node (node (lf 1753287) (lf 7969930263337716285448) (lf 1753287) (lf 1753287)) (lf 2023651) (lf 15033204832) (lf 954868679756546112))))) (node (node (node (node (node (lf 548883) (lf 1053947873035092032) (lf 548883) (lf 548883)) (node (lf 57729259987013) (lf 855765297221763084) (lf 57729259987013) (lf 57729259987013)) (lf 2056371) (lf 15435874404)) (node (node (lf 119307280507029) (lf 1053954470105088076) (lf 119307280507029) (lf 119307280507029)) (node (lf 14698586323) (lf 8560172046994641551398) (lf 14698586323) (lf 14698586323)) (lf 3195179) (lf 1144000075715772444)) (node (node (lf 88859811120685952352403462) (lf 16844537868) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14832853205) (lf 85772107743256) (lf 819754096281436212)) (node (node (lf 3691421721) (lf 138004682096682) (lf 3691421721) (lf 3691421721)) (lf 8781695141208057757862) (lf 119858981978166) (lf 918834384642572342))) (node (node (node (lf 1245321) (lf 981890279936835648) (lf 1245321) (lf 1245321)) (node (lf 57729796874249) (lf 104458571202572) (lf 57729796874249) (lf 57729796874249)) (lf 17114783975) (lf 810731503863889944)) (node (node (lf 10404369013426501148690) (lf 1035945568885309526) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 103367511432038389123694614) (lf 7969930296323065118788) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3195211) (lf 7527136367765052981292)) (node (node (lf 10994736874783114616866) (lf 1130507970141470742) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 69825364451359) (lf 100066027552796) (lf 954862082686779444)) (node (node (lf 16778772667) (lf 138002668585034) (lf 16778772667) (lf 16778772667)) (lf 7449960491) (lf 128655343566906) (lf 1008906380142968886))) (node (node (node (lf 117110136348821) (lf 1080976068271767624) (lf 117110136348821) (lf 117110136348821)) (node (lf 44535388872717) (lf 855765298027413524) (lf 44535388872717) (lf 44535388872717)) (lf 1720444884563640414) (lf 83570937364504)) (node (node (lf 6375612447) (lf 1053965465221365856) (lf 6375612447) (lf 6375612447)) (lf 66526963769431) (lf 3375457) (lf 8855355984270085161004)) (node (node (lf 16174817453) (lf 138004279394330) (lf 16174817453) (lf 16174817453)) (lf 1585320401054597152) (lf 105564659515436) (lf 963869284357554228)) (node (node (lf 140200551866551) (lf 5903624711100845686792) (lf 140200551866551) (lf 140200551866551)) (lf 630829) (lf 14227767368) (lf 1053944574500208698))) (node (node (node (lf 1253401) (lf 1144034160575987784) (lf 1253401) (lf 1253401)) (node (lf 53331750395977) (lf 87965896540186) (lf 53331750395977) (lf 53331750395977)) (lf 3244303) (lf 8855247889082935050268)) (node (node (lf 123708011454621) (lf 1144046255204139120) (lf 123708011454621) (lf 123708011454621)) (lf 119311441764505) (lf 3408249) (lf 8634112148975479734316)) (node (node (lf 134152566636692) (lf 137999849701414) (lf 134152566636692) (lf 134152566636692)) (lf 7047258181) (lf 12080185396) (lf 8264979114614571089974)) (node (node (lf 14228750533) (lf 8191075019440519381000) (lf 14228750533) (lf 14228750533)) (lf 7584161873) (lf 128657088397396) (lf 1080966172667314234)))) (node (node (node (node (lf 1409359877) (lf 7822338327135587500096) (lf 1409359877) (lf 1409359877)) (node (lf 44535120453641) (lf 82468338319372) (lf 44535120453641) (lf 44535120453641)) (lf 9224480056518695862450) (lf 17046683748)) (node (node (lf 720660063086346376) (lf 1144026463994839116) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1531270608053633044) (lf 972886377069330474) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3309881) (lf 810742497637990444)) (node (node (lf 15637733541) (lf 138001997414412) (lf 15637733541) (lf 15637733541)) (lf 15101305037) (lf 102264782405656) (lf 837768494790950964)) (node (node (lf 8120623129) (lf 1130522266477199422) (lf 8120623129) (lf 8120623129)) (lf 1908841) (lf 128655075131446) (lf 1008906378532159542))) (node (node (node (lf 1140957193) (lf 1080969471202197568) (lf 1140957193) (lf 1140957193)) (node (lf 58829979639883) (lf 1044953867785797644) (lf 58829979639883) (lf 58829979639883)) (lf 16577781943) (lf 819738701776470040)) (node (node (lf 15944730714125) (lf 1080981566367072342) (lf 15944730714125) (lf 15944730714125)) (node (lf 135804250415255) (lf 8560226107782356140102) (lf 135804250415255) (lf 135804250415255)) (lf 3391829) (lf 918828887084433452)) (node (node (lf 24741897609229) (lf 1130522263792844822) (lf 24741897609229) (lf 24741897609229)) (lf 140202833862871) (lf 116558702215196) (lf 98964100153396)) (node (node (lf 35738356244527) (lf 138004682096714) (lf 35738356244527) (lf 35738356244527)) (lf 137454927306978) (lf 12885491776) (lf 1035927977907241014))) (node (node (node (lf 116560313417877) (lf 116554944118856) (lf 116560313417877) (lf 116560313417877)) (node (lf 14765629636) (lf 7010483406417541988374) (lf 14765629636) (lf 14765629636)) (lf 1148555360443547838) (lf 8043744270026546003992)) (node (node (lf 4228112407) (lf 1080987063925211232) (lf 4228112407) (lf 4228112407)) (lf 66526426882073) (lf 3514795) (lf 8634031084182186917932)) (node (node (lf 3691421747) (lf 1130507970812559392) (lf 3691421747) (lf 3691421747)) (lf 1013431976714764448) (lf 117659287601196) (lf 8855446060660679245876)) (node (node (lf 139650863194294) (lf 7305586267904576503816) (lf 139650863194294) (lf 139650863194294)) (lf 69826438324327) (lf 16107044936) (lf 8855355991966666555450))) (node (node (node (lf 48930482233367) (lf 1144037459110920264) (lf 48930482233367) (lf 48930482233367)) (node (lf 101553310987325458780586000) (lf 104457765732378) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3227927) (lf 8633913981795782049820)) (node (node (lf 1008911880453062808) (lf 1130491476527284232) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 1008925627905638552) (lf 3506553) (lf 9371999926323713490988)) (node (node (lf 3691307031) (lf 1130517866820010022) (lf 3691307031) (lf 3691307031)) (lf 61029942616103) (lf 119858847760436) (lf 864791188845625398)) (node (node (lf 1630279) (lf 7305793433487435923464) (lf 1630279) (lf 1630279)) (lf 679987) (lf 123159932829786) (lf 9371981919621785370682)))) (node (node (node (node (lf 73735) (lf 7896161332227578953792) (lf 73735) (lf 73735)) (node (lf 48933703852101) (lf 104457765601292) (lf 48933703852101) (lf 48933703852101)) (lf 8121147495) (lf 15704457322)) (node (node (lf 972865490711117960) (lf 8634085149367948017748) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 9002984002601856041108) (lf 7305793463174249873470) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3506491) (lf 7084369473998944649260)) (node (node (lf 1908901) (lf 138004279394316) (lf 1908901) (lf 1908901)) (lf 14832738461) (lf 119856968712216) (lf 7896071253637961613364)) (node (node (lf 8120705049) (lf 1103509465208782916) (lf 8120705049) (lf 8120705049)) (lf 66528037642343) (lf 105565599039546) (lf 1144014369366540342))) (node (node (node (lf 1812127763) (lf 8855491103254022799424) (lf 1812127763) (lf 1812127763)) (node (lf 12175328519692063703115) (lf 855765297221812244) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 2056427) (lf 9371783742546483036184)) (node (node (lf 121506840682645) (lf 119854821310554) (lf 121506840682645) (lf 121506840682645)) (node (lf 9076770979996205891734) (lf 8560289168072744091736) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3408215) (lf 1008900880974020652)) (node (node (lf 3154468903) (lf 137999715434522) (lf 3154468903) (lf 3154468903)) (lf 139653010940122) (lf 126454307012636) (lf 918833288083767348)) (node (node (lf 34638576148527) (lf 1130534362313244752) (lf 34638576148527) (lf 34638576148527)) (lf 876645) (lf 119859653066816) (lf 1080963974181027894))) (node (node (node (lf 84023517438318590189256710) (lf 981902372551442504) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 6376005711) (lf 7305793441184017317910) (lf 6376005711) (lf 6376005711)) (lf 3227913) (lf 8265123213309972791320)) (node (node (lf 53328528777241) (lf 128650914381924) (lf 53328528777241) (lf 53328528777241)) (lf 66526426865737) (lf 3482023) (lf 981879284820557868)) (node (node (lf 12550840499) (lf 1130522264463933472) (lf 12550840499) (lf 12550840499)) (lf 1859683) (lf 126455380754476) (lf 98964100382772)) (node (node (lf 12953567392) (lf 720650709317664776) (lf 12953567392) (lf 12953567392)) (lf 140203907735787) (lf 123158993305676) (lf 963872582892437562))) (node (node (node (lf 2214797333) (lf 1080990361923141704) (lf 2214797333) (lf 2214797333)) (node (lf 131956429430988) (lf 1044942872669356058) (lf 131956429430988) (lf 131956429430988)) (lf 3244315) (lf 864776898415689756)) (node (node (lf 2886000675) (lf 1130512367248523272) (lf 2886000675) (lf 2886000675)) (lf 52232909840411) (lf 3359103) (lf 7527091336166825705524)) (node (node (lf 105015642742935) (lf 1130534359494672422) (lf 105015642742935) (lf 105015642742935)) (lf 108203214755541699262988326) (lf 128654940913716) (lf 8043645207327418089526)) (node (node (lf 98531217785703672605851654) (lf 7674737322161552801800) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2007251) (lf 131956025983066) (lf 1080966173204283450)))) (node (node (node (node (lf 9739988966106397196292) (lf 8265105220901695832128) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 48933166948361) (lf 855771894291628044) (lf 48933166948361) (lf 48933166948361)) (lf 8523800663) (lf 6715425574329711493144)) (node (node (lf 50031738740763) (lf 1053958869091172436) (lf 50031738740763) (lf 50031738740763)) (node (lf 52232641372183) (lf 972881979022852158) (lf 52232641372183) (lf 52232641372183)) (lf 3227975) (lf 8855256905078282829868)) (node (node (lf 58827026571307) (lf 137998775828502) (lf 58827026571307) (lf 58827026571307)) (lf 69825498701915) (lf 10201530392) (lf 8486367063997741006900)) (node (node (lf 34638576050203) (lf 1130525565549002822) (lf 34638576050203) (lf 34638576050203)) (lf 66527500738633) (lf 119859250413626) (lf 981884781036519478))) (node (node (node (lf 46732801187861) (lf 9372026958916594040896) (lf 46732801187861) (lf 46732801187861)) (node (lf 5436448843) (lf 7010483405318030360596) (lf 5436448843) (lf 5436448843)) (lf 2007261) (lf 9371810764144247308312)) (node (node (lf 14765236372) (lf 8855491117547673960538) (lf 14765236372) (lf 14765236372)) (lf 48934106603593) (lf 3490139) (lf 94566053642284)) (node (node (lf 7449468967) (lf 138001997414426) (lf 7449468967) (lf 7449468967)) (lf 53332689952801) (lf 139648446742556) (lf 954862085102796852)) (node (node (lf 69823216705567) (lf 1130531064717836382) (lf 69823216705567) (lf 69823216705567)) (lf 925773) (lf 128655746220096) (lf 864793391090106426))) (node (node (node (lf 12215058583) (lf 1144031961552699464) (lf 12215058583) (lf 12215058583)) (node (lf 7449731147) (lf 936831191234461718) (lf 7449731147) (lf 7449731147)) (lf 3195149) (lf 83570937593880)) (node (node (lf 87046200935750735069642768) (lf 1080990362460094566) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 53332287234073) (lf 3473779) (lf 1053936877919043628)) (node (node (lf 99517816152213) (lf 137999715483684) (lf 99517816152213) (lf 99517816152213)) (lf 15772475619) (lf 139649520484396) (lf 1080962874669400116)) (node (node (lf 46734412161093) (lf 7231844327605877866504) (lf 46734412161093) (lf 46734412161093)) (lf 139654084813034) (lf 139651667968076) (lf 9371927876426256826426))) (node (node (node (lf 5972959257) (lf 963882478497087564) (lf 5972959257) (lf 5972959257)) (node (lf 5839167571) (lf 1071975465952673818) (lf 5839167571) (lf 5839167571)) (lf 3211559) (lf 8855491083462813499420)) (node (node (lf 12081004709) (lf 1130525561388253192) (lf 12081004709) (lf 12081004709)) (lf 137453853442267) (lf 3506559) (lf 8264961099116549947444)) (node (node (lf 1107986125593821334) (lf 138002668585002) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 135805324288199) (lf 105565330604086) (lf 8633941017687197483062)) (node (node (lf 1884359) (lf 8560226073697495678984) (lf 1884359) (lf 1884359)) (lf 2023635) (lf 126458870415456) (lf 963875879145504832))))))
set_option maxRecDepth 524288 in
private def p16323 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2cbe09b8b1a965b067c49b4b2787c62c961b4810296470bdc4be4b1d886a10dc1ef875d07da266a586c3ed12fd2c164998995006e2bfe0cf80a695f7249c495823104711c36222870c95db067c094c3ad046204a2560c93105ee24aa4b2c9c105ee26ba4adc93304be24aa4abc97b0eba252211ac235027204ec4c4875d132908d64bc897b0eba08d24a4c97d04be261a089c2350225251e4c882f7131524de4be82f71305044e4bc813b1329004600b810d02262594008895a8ddf003c58e894884730eb411c423582721bba094c129078e08d23aec435086e1d72118c139033e001c00480a7046204aa497c06b006e138c582401180f60042475c06b0189238e035805491bb2c344d2825b135d20fe231802c907724ec418c0f702051ef610782728f6b067c3ec477f8efe04fc0a089688eff25dc09e89948ed710d421b843b088a067c1d387f488d70eb43ee410388d6040a27ac3ad12f1136e27a84db07e11da603880548dcf10e421a843b0dce06b40da87de8023004400f4765853a0cf419a475d87020f8a386c3ad13551bbe0a089868dd70cfc139426384c62bb2082caff02091b9e21c843508761e940d987648d5725240cf8986895f01bc257416188060fec21a843702c1115e22b846080ab00dc02a46a385060c6c17c449389ea124a062c0170062031406e8055107e11f2274c29d066a251225dc0e906a901be037892100fa23aa037c07300de23ba257c92f12ae01ac47e44918356075a244c3ed07bd0fce17c84fb072313d425d415d89d613a2098c4f5095d003e0078131086a10ec0e8800f072204c421b83f302860524375893b091210d421b8939026e049c1b4815c87e7003c5748130872304c421a843708762bec37741318262101c1fd8435086e24f4248814502860fcc35181b311c605ec0898109128e23741c888d88d4704c449e849102860fcc0a2840707f61a8c084817a8d4710d421b83dd10622522248c93d0262101c1fd8435086e1bbc0d981bb0d561a740a486eb02f612260898109128e1b9c1c886de87e710d421b83f3035a06ec41d43f3886a10dc3da81b30efd04c621b843b0d46050c3de8ae9026105861ef8384826304c449e415d87ba2c8a007c00f086e10ec2d3413195820fcc20383fb086e10ec0da876902f604340b0870d03261fca007c93b0262003a08ec41f06461122007c75d12760474593876b092213e42448435087624dc59681d1039a05dc49c801b15e21214262845b03aa045449a88ed00f600c4592801f02a2003c0ae4b2d880e0fec21a843b03a204340bf475d8eba24f2594c98b04be2652593c1690eba10d421d81d112791dae593875d927606ac594875d03662cb4096840707f610dc086811702f6251c3bf87b302921dac1cd87a8965b24dc09789068ebb10d421b87b50eba06ac20383fb165704340bd4b2983761d74086816b12711d762038435086e24dc568875d01f62362593c1a10346054c0a8811d164e23b4483812f022a24da593c93d086a10ec0e68b25802e074c0ea8935006201ec0cc848f091a131426a845b0906007c57880111272043449b4b23879a2462590c1530376068258fc4990936130417c4b1d92760eb44a048ff91fe23b248ec037162d246e1f183df07460e22482c91d123624140558906923702c4056891a923b247449a80af12112c4e589891f0186248258dc02d15fe2bc222bc4e308ad2c6612f896c962f00640168b0100b520ce1b78373134520c621b8435106220cc1e6883a962b03d40814b13818a032449a4b1192da0dcc4cc447f93362c1c4d84127803603dc584812708fe13cc2434aff95fe12023f7c43b086e10d43f783cb0fd52c3e21e80270112021405d4b0d84be09844cc4b0b805a07dc23384e3093d2c2607b8102960f10e421a82b306752c16237805486ff00dc1bf476b887610dc3b5869f02421ec2581cb0100590dfe1bf802c907f138c2374833886e10d441f8837079e20ca580c46f15ff138c233437f88d20dfc02a40d195fe2514068891e95ff0324066893095fb007c577c02d15de115257dc14303992bd60648054923310ec21a81cd02862bcc4ae8919130e2bd4294c43d087610dc05e8539024214a248cc949015a246257cc47109aa120a57bc46d09e2115257acae903aa257421e8919017a2524056852288e70224013445388e603dc0808453090911ae242802d08a611aa579c43b086a07540e64af181ee0402577c4f108c52bb612e89ae95d710ec21a81d095d310ec21a81cc89970b7413683a109952b9e208844095cb01740bf4ae3882e0e642194ae1882a112256fc04115bb104c0aa816289bb13741a14adb89620a3256cc42108912b5e1a084dd895e13d426444b988220a14173831500860a5225ac4dd07e112c627584b0884b13e425c42a389f212d2029c4250592014c151424986120922265c433068213a427584ca95ab0afc569c27f05152b462098160959f2b3c4fe820d13f12b3e56589ff042227da0d4c43b03512b3621a84409597088c10589fa86ff1354238437983fe0de41bf840e9593055c0b04ac7811203aa562c08300952b0e187825086970d2c13d4ac1886a10dc21d87f4957f127427884a891ff23e417b88fe957b0d2c19b4abb862e110255cc30f0881221620683ff021205fa27bc4f909ed09a6134826d1109) (q (ReplayFast.packedGroup 6 0x7bc0a08489041e1184255826107f6100c1c681f90fde127404f809d09e200b423d80dc923707bc58847ef84c21fbc3f6c1f9157e09ca255c26103de119c271849f162207e2230c20f014607bc0a0848904c20fec201838d0872028421a8337067a0cec14e801703b207d424e849f09e2138c23d84a908ce09cc137822d08be027c04e802d01bb04fc06e445f87ca10d421b843b0fea0f3421d87ef0fd90df600681d9048200a4230845f09c613cc24f84ab06f9028e05080a308ef00c40178033087210d44898abd12110dfe0f7843908060fec21a8437087605041c6837f157a254c4ae894b075a03421bfc9a7136e0eb4094422f887210d44898abd1299050620183fb086a10dc48d412983de100c1fd843708760dfc4b740a38282067c06580a1002e10e421a812906760a74496822f13322c1c154892b135200dc039805708de138c23b80a312921d744d78259134e2af4488c953015a24424a4c92b0356101c1fd843b12da060c4a4422f828204a40cf8437087608bc2d3492d83de096c12a812b91ba2cd44d34129828204e406580a1002e10e421a802d08ca119c27984e308ea121c253846f025624b40948999160e24ac19d8037053a0aa402b8073135124b609581410272032c00b802d08ce138c237846309e212a40508933125a268e21c8435066e0cf44d14933887210d419d829d002e269449982a9006e015c03989bc934710d421b8b1d0eba0f7c1f283eb04e6089c4d1492d8142050409c80cb002e00b423384e308de067c4b880f7164d11fe23f892c9267269458389329263032c4984b278356101c1fd843b046226945838183126625260b8857c8463005c21a8437164d04ae0a081390196005c016846709c6127c23284f3094e121c23a819f014210e421a823102520cec19b829d0f7a04ac0fa47bd8426083c4d48349134d04ae2438009074e04aa094c19f0272032c0944231828204e40658017005a118c27884a9014210e421a8437046226bc1ef8b35066e0f944d3833d0f7908c60a081390196005c016846709c6127c23284f3090e11d4050823112921d92598c2131379252600b8439086a083c59981f48ecb005c21c8435086e0cec19b829d03ea07ec109836907c626dc1a489bc86fb005c21c8435041e07d43b2826e828302841be89491662050406580a1002e10e421a802d08ce138c24f846f12fa2cbc4bd8b07124a0cec01b829d0552015c0398980965f076400b8439086a0cec19b829d03ea084c1078b2e92e3005c21c843512d62c1c491833b006e0a74154805700e625c259bc971069225ba4c2c1410196005c016846709c6127c21c843512fa259c59b897b160e26144924b37802e10e421a81d906e607ec599c29d06752cc6050837d130d261619d803702e20a7458b437d887210d421b8337067a2c6c3ae83df07c625ec59983e506fa2cc44c2849d042a13c4254827316192cce4bd825b12f92cc621c843506760a7400b843712fa07640fd836907c52cbe4bf834913012c6e21c843506760a74065840307f610dc1ef83e307d60e24583897d12ce2c34492813d04a624c601b8171162d04964e0813b04c2005c21a843b005a119c271846f024a25cc0e88af302d205dc471c95911c624c2092c13b04c22c22050c125014200bc48a4aed92e6270420183fb086e10ec4cf837f871a03461b987ea8143028409289c11356097c00b843508762bb44c8898302762c6c4b981d115e605a40bb895900f603441bf8ac09637028409289c1130604ec584c017086a10ec57981d112b205a40618b1a95db028409289c104be005c0658141005a11942798475090e129c5768982932b01ec07040dd886a10ec4b481cd15e6074c4a5807b01b920c621b83cb079a1fbc04e867c891324644ca402b801a00aa092c0a105ee26bc13180cd002e10d421d897d027620c44c581d102d22c24016846508ce13cc271848708de12042448124961300c459848318ed625f2244c17715e62b044718952824b04ec21a843b12da04944c581d102d220c2092c96d01ee04ec0cf8489024920c600b8af0894305ac4b640a1966a02844d889830942032c0618b371321128621a843707c60da405089ab04a600cc00b843b161226440e884a103ee267c3ae8973026e20c20fbc253002e07640fb4b09886a10dc1f1836904a600cc00b8139005a119423384f309c611d4243849f090208c4591899f0eba2c244b94b23802e07de10781f6894305a44d582530066005c24f84a109c613542338471005a04dc4b98af302ee25644718ac084e312a41384489877604aa050c435086e12240508b2305ee10f421d898b134e2bcc1a88b2d92a60cfc2d04b23886a10dc2448b2302720bdc0668017086a10dc4d3803304ae00b4231846709e2138c254849f09020f7c1f183e506d223ac4cc875d161225b2475c2570066005c1078273063607e2050c09d01422cbc5968931086a10ec599899103a207340b481d311d62cde5798958966b10d421b8488965b2cb417b8b2f0142027421a843b1582262c0e881cd02d2074c4758b3195e6254a597c09f086a10dc21d8b31166626440e8817712e6122421a843b03a205a400b89b1006626ac4d88253165e260a599c19f13052cc621a843709122cb417b809f1646269c12b8017086a10ec4c589a7006607440b4817712da) (ReplayFast.packedGroup 6 0x118423184f108f610e421a8337067a0cec14e8319003a101c1fd893108fe2af41a4807d160e060c49084af0dce038203ec951133a01f406f80ad121d028e21c843506760a7419b8017136e24cc1a48b310145029e0658001014e004421c8435086e10ec05481f9033e1f7438687de83f3260c0088439086a008a054c011087210ec0048986814f10d421b83df07da25bc4bf813d01ee08c2000c0010152029c12c825304c226ba053c0a912d200040088017087210d419d833704c20a7419e877f091219bc21c840307f610d421b81ef041e029c1b9838d093a22f445c84f103e70f2c2548272820f13cc25340a980020044054825904a602944d740a9819600040088017087210d419d829d014a1dfc016846508ce13cc2718475090e129c24f846f014e02a44998971160e24c457d8984815310e421a833b053a004405280cb002e00b423384e3093e029c23184f109520cdc19e896b126224a4155899d044a09bc4cc8241121d029e00b820f0145029621c843b163600260cf859e8003004400b81f3000a00044c88969131203344c580a50efe1224016846509e6129c3e08009164a07fa052c435086e0f7c1f183eb06d2264c4bc8227026e0292002c25704a626aa000c1f3002210e421a80050efe02a4000897312ee008e22285fa800310e40658017005a119427984a7002210d421d8001044a008c053819f0fbe11dc065801108ca13cc23a81f9160a26f404582ad00c1029e23484d50986119427984a70196004419489868047032c00b802d08ce138c240800903fe0da40b5810680031194279847508c613c422a80cb0022005c119819f014e0004011447784721ed2119c439002210d44c38477130502a621c84350876267c4d284450fbe067c4bd4005802210e421a843708760f7c1f183e507d60da400280a912ea259c113837e8153032c0088017027a00b423284f3094e029411389ad0466090448b40a5802e00b423184f108aa008c0018102800b032c00b8005000e1f1c4b98975044e259c052813900590296008801708c6119427884f308aa12a423a802104e61bac0528067067a252c05480ec8f8f00240658017027a040a3e0c23912f11ed622289aa8653260c222832904ce08cc4be4477888a219a0f9c011002e10e420183fb086a10dc0f78255041e05043bf838d03e626444b48489019a0dcc01688bd1172118c23383cb09e2138c254849f04e60c8c05141f383de05043bf820f04aa005c065802d08ce138c24f80a308ce138c24f846509e6129c1fd81ef08060e3412a801103e62c8c23b8b1106e608e44b344778022083c21c843b130e0dfe0cf87c083e710e421a81d903e626ac4d78445117907e6132843d06a2004421c843b138225744c3833f0f69028e0f781f503f2076458889ae8143032c008800703b2029c0cf897c8023028423b87ef06fe004421c80a1086a0cdc19d80a3003a10f421d809b0f8e07440bb8949069212bc04a850f017a02742834949887a266c15483548f8f00443f7837f163a028c59487c6925b11ec07047ef8fde0dfc0088439014210d419b833b014610f420383fb0876026c3f6834903a205fc159805d12a2267448780bd00fa02b428347ef925a0f240518b290fdd24b61bf8439014210d419b833b0146122421e8435086e050404d82a907be0fb41aa437f8146028421c843506760cdc008837f1236122412c8265053a10f421d892d03a22bcc0b48177095624761aa82a912f624a409d891c925b028c008837f1236122412c87c7846a1f1a48dc435086e10ec3ae83df131205240e6437f84ca0284051837f091209643f687ef8efe1f1a3f6c439086a0cdc19d843d080e0fec21d8af303a20d54155817e8f8f00440508439086a0cec14e80a3002e19be4c48b070552249c4c78037019201cc0168b0100ad0dfe05180a104c3099421c8435066e0cec21e843702820aa41ef835507d62bcc486824d1326262c12082270b8900a621c8435005104a60ec89a68053263455e894e802307bc21c80a1086a0cdc19d80a3002e0fec21d8405005204a404d82610912237422e813b095600b4008898b06fe269a255c4350876030c589894f02ee0742008c1d9053a005c231846709e2138c22a849f03ea0854008445d887210d419b833b07f610ec202897f12f20dfe1a481d102ee0ada130c43d086a10dc1ef83ed07d625541aa89b505d2085403d8512825300a421c80a1086a0cdc19e833b053a028c00b843b04aa083c06e84890252262c4be8af303a204ec4a9816902ee030c48e892a8253028c00b80a1087210d419d829d066e0cf410780dd0912095421b843b03b207d424e849f09e2138c254846704de09041168129005a027c3e341298276242a06ec255086a10dc1ef83e307ca0da43f6402983de028c05080170282122413080dd0956118424f84e308ce00b4061802912a6026e21c8435157a2bcc4c64029814607bc0a0848904c2037425580170142118424f84e308ce00b404d809f01861274278845d087a10e421a843708760dfc117800d005208b4094866f157a02f2230c26103de10e421a833b053a0cdc00b846103b22c443de81f8895704ec09f896688c3098421c843506760a7419b801703ea07ec1098373166d037605181ef02821224230891b002e028421c843506760a7419b833d0146))) (q (q (ReplayFast.packedGroup 6 0x259a003cb350002250c0038b35000200ce21e8439120e093409f8940804b04f44b34007800224f459a80011286000401980070eba24fa003c437086a2cd400383e306d2009409c8001001e005c21e843b127225041268253045a166c2ef81bf107500ce21b8435166a001c1ef83e507c60da401281390002005c12a80dd002200b4231846709e2138c254849f11d62512012c00112750046069894480030044000802f00622bcc4844011800200bc008890c804725a4244843908060fec21b838d13120dcc45c4011887210ec0088009000200bc4868001005e00c4019822f004607e44c34023966a0004003c033005e244a002c439086a10dc46288bf079e22ea000c011087210d421b8001000a001c0118957163a009424485fb07a217d2012c0110049008e00381ef04b604aa003c25504b2094c4d7875d133100160008005000e032c2558af3013601ba003c0050002004421e8439086a10dc21d800700462bcc0e681d103a605a40bb8b1d123201542fa80bd075a24442984055929a24940358037018a02b44854023800e00140008011002e2c7411a802d08ce138c23780a700ae008c012c43908760022011c439086a261c0118978803b10e421a843b033e11143ef4007800a00040088439086a10ec0f78007035607440b4817704c224640128037003a015419d845d053a04ec58b401d83de0fec202831905720072012c007000210d421d81d102ee004400b8925027624ac0168105020e119200ec439086a10dc01b829f1142228c1e98b16800f00140088017087210d400e8113005a119423384f309c6129c24f81f7004a001c11b833701421ef40ec81050ec9009600281bd003b005c21a843707be0f8c59a83eb161a0da44c68129136a04e410a8b0a800b00040088439086a10ec00280cb019212ac579806f124e0cec159859f131224344c5809906f900161328001087a10e421a843b000a06ac57981d102d205dc012801d12362464039833b066e0a7448e4073802e260c054813b160500760128005000210d421d81d102ee05a40e681d315e606ac1328011087a10e418c801d06a212243ae825712a1009600284350022005c21c8437041e009403982611232049409d8337005a0cf423184f110ca07cc4334073800a083c01281ef000210d421d81d102ee05a40e681d315e606ac1328011087a10e41fd8437080a0c6400e83510572122406683df028e17d40908550800b00040088017000a08d4016846308ce13c427184a908de028c0fa80a700af004421c8435087608c419d8009053a005c4bd82b3055224944c0803700e6015a118c439086e10ec4c189c1033e11ac4d541f58eba268c4cf40a3802e00040028235005a119427984a7002207d40de80a283eb0004008843908761d744c4800912f500160088017041e00141188113005a119427984a703ee001e23384e3093e119427984a708ea004400b8439086a08dc19d829d03ea02840038afe846f00444e08983020a26aa118c20f01ba08c44c840dd841e005c21c843506760cdc14e833d01b908c6008843908760dfc4c140058022005c0028113005a119427984a7037a07de4bc8489020a262a0dec011087210d421d859f0bf61114355400584ca004421e8439000a2434126898b027f09042ea4005886a10dc1f183690022005c21c843b0b3e17ec00281bd005902a600b88e2803b005c054813b005a118c23384f109c611ec2378769003902a600b80a9129a2494497847c820b076411c4025800210d421d81d102ee05a40d58af30956005c4a68025124901560928982803b0074490402580d6015423684f108aa0092066c439086a10ec3ef87d906461f4a051c9790912262c1d6823f046d028623384e3093e2cbc4be406f819603344c8400588ce138c24f846509e611d40fb8b230142262a000c40707f610d421d800103a205fc03780050186050458380a281872464131825f11ba2c1c4d5400584ca1fb4002406f8002004421c8437020a01bc4b78b3512da24642fa83ad12cd01be000843b086a0fec20381d102fe2bcc00884390806098448c813f018608c419d82b300de254209fc00104c204fc48c4261887610d40e68437046504160008af3002210f421c82650fda0d44082894b12e6095e19f85ee820b2bcc118843b086a07340d58437020a1224119c14907bd000e00b8002827f10ec21a81d102d2005c09f802d08c6119c27884e308aa1204119800380f6007c0018100820b04fc00b802d08ce138c240823304ca10d421d81d102d22bcc21e8351020a2c244c14233886a10ec0e8816915e6005c578894c820b005c09f8011087210d421b833f116a22cc1e78105005908c606680c312b1037e09b8af08153253400ec33f13290006000801d131a004459a80a78912262c052c439086e13d42fa407d891225a421c840307f607bc037c373071a17ca00ec001002210e420383fb086a10dc065807d014e0cec19b80a5067a02a446e8b070552060c4ad86e7003a2c640b887a507a21e8200ec01d087210d44db8933137a2af4236806f12ba13c449640a983de2372053c0a304c6270412f89aa814710d421b83df07da26c412e89a680fb032c0008011002e029c052877f005a119c271849f08de028c2308971014e00040658017002202943bf802d08ce138c24f846f0146) (ReplayFast.packedGroup 6 0x12d206fc4eb09150376278883e81a7126c24c40d1899e1332067c4cf097d033626784b28197133c25240c9899e11e2063c4d709a5029627c80a48147131405140c5898a123a061c4d5091902a627083f0814f137c1f840a589b20fc2051c4d106b9002e228800a806f006c06f4019806e006457a40a18826059204fc4350899026e21a844e8133104414a4089886e0eca041c43905fd01f621c830080e710e417e406f88220a6a035c411052d016e208829880b310dc1d84057886e0eba02ac41302c500d62098166806710ec0d3403188760692016c439060500a62098ac8804b000447e4023800223e200ec00111d90046041805e801f022402f4009801202b40558a08801328840578a40800b0cdc19c82890601000e00384350876074400e843b000e10d41fd840702fe0734579843d080602f4004800f00062c1c0a0838d1232052421c8435086e00140088435086e027434188310cfd004621b843b0065000e007843b086a073421c840307f610d421b8149022a046c00183851232004417b8005918600141e688b8802325cc4c1891512c226fc09b812f06de049a004c00707f6101c0bf8af3087a100c05e8009160e05041c689190dde0eb44b3894d121625ec05683730a6d002621e800715e610ec21a81cd001224d44a2893b0dde241c59a824d12860d4419f82410f9604840a186c08013001c579843b086a073421b8009129a0eb41198918801310f405e84390876002417b85310b3e02b4485812102861542004c435086e260c0048011122900760038af3087610d40e6801d000e2bcc00088ef11da10f421b80bd11d202b429c401d800223cc47688ef087a10d421b83ad120602f4474801187be02b40a385290a4500260048982800710d421b8002800f0094003801100020072008c0070022008c088819f000210dc21d88f90062240a008c0070002004400380230222067c0008b3511f610f421d88e9049a09042cd4023800e000408888f2803b044447a4011822223e2004c3ad1381001e20183fb086e10ec00380090dde032c064806f131625a44bc8489124e2c1c1d6838d1312008c1b9809f0fd5002600e893d019e0044004891e803b032c064806f124e00265838140800f001c20383fb0012060c00e86ef005200b44c589690912249c1d6816f006e006c21c8435086e1e844a3833b053a114c02d402d880e0fec0c1803502d600b201ac19f087615f2016c16d124500a600e86ef080e0fec0048183000e000421c843511e625e44b38925130e006c01b817100520cec14e805b08e21354241811512be03d40804029887210d44c18937088a1e9200ec01d004b250449d83ab001d007659a840707f600240c1843d087210d421b801d02820f8c1bd8025066e0cec154824d06aa0354016898b0052264c486898f0482088c2e2402d887210dc21d819f0afa167c2d3859b045a1282012cb35080e0fec0c1843d08720934012898b128e263409f890c804b10e421b843b033e15f42cf85a70b362b04116817112d9007659a840707f6060c21e8439086e25e44be8967124a05c42c78587049a08b42c14009804a0024377801d160e00b44c58947014a1222016cb070dde00b401a876b135500d60cf8437087600c61d685a6805b067c5838439087625942cf401d87f6100c1c6802d086e10ec00e898b12d22624244807d06e60eb4018401d87f6100c1c6843b033e00744b68999135e0dcc2d2401d833e0fec201838d087210d421b843b003a0cec155811b006a0eb43f5883312d60db44ba403587f6100c1c6843b12ee26944de89c304220dc43e2401d833e10d421b843b003a0eb43fa844515d900761fd8403071a26944e082f702360072019c45f0fe100c63f5809d161e19f200ec4390876067c00e87db12ee0dc44e1402d800210e420183fb086e10ec47888f511f2240c0cf83ad0fba23fc583838d01a223da004c025000200b40a08b0708e623b40008439087623fc00488f4805b2cd421e802d001e25044a1893502822c1c0198351128a0934116833f0bad00b659a8025000e10d421b814107c62c1c1b4802d12e626ac4ac89b1003603dc1298035020500b659a843d160e0d4421d802d128e0bdc0cf8b2d134d00b659a843d160e0d4421c802d033e263412b894e805b10e421d859e804b001c0008439086a23cc4be8967003600944c3825f005a2c1c19d897b053a076402a81fb0946131408a8485162a257a016c987127625f44bc8439086a260c22282f70bf5009600088f308e62cd44bf893b12fa25e421e8439129a00d458d835113060bdc12b4007800e04e409b8968800f00944bc400382c20f72000c007000210d421d81d102ee000c5798b128003000c0038001080e0fec21a843b15e607440bf8935018e2514583814100ad000e01880030876001c21a81cd0002003c21b80571276048c08f83df028e1512001c007000610d421d81d102ee00044a08057123e01c421a8007087607440b481cd03a6000400b843915e62cd449a894304a600b4231846709e2138c23d846f01c2016419e833f09d1000e00180318062001c0008af31269000e0018001127204dc49d4003800e000400b840707f610d421d8af303a205a40bf8939126a000c01682610185000e231846709e2138c22a84810005001e003805780021bba02ac98706e6)) (q (ReplayFast.packedGroup 6 0x3c42dc8a65016228dc043804506ba16ca000c0a504de017c032801d05d2021c045802100020724005801505fa027414b40158a4e15fc2c4809d01b62992005c0010042017c00e808b011a021c03282e705d20aac052826f00ce0a7c00585270a0616142bf809d01b606bc0d88a331426299c53589d7007a09740178afc801709bc032801d0002072415782ab031a06ec04d85c28003017c00e808d00ca0aac0108001014a002c1bd8526801709bc02f801d010e006c0108065055e022c17382e905560aec028809d03ae06ac0e8809f001609ec0d0801508361644126811a803705340a9815100aa158200ac49502ba12c4219824d002a17a42e781030bb500561d083bf0b89002e04e83d707b202cc0a9841b0312068424a849701be033c0b9801b0962057421980dd050205e4070828b051a076c07c836307520dac00a803b0146002a059c5850b02163c2c68ae309ce124c1c881a3075605e2010c05f003a01940458087053202942c38531120a02ca00ec0650532029413783290042161c2988303003a074421a80b3831204fc2b7401d80ca0a642c381f500be02cc0dd85fb025217bc1808139003a0caa09cc19f144a02bc52240b3816604dc0748301149202bc5144137852a28fc0578a1e816729d451b8a17060202c40748a648043019419481f5014a09bc05981c90026149c2c2857f013a00840948595036605ac53a402181e20de2009c05f00ce019409c8013035a06ec19f82a88027014417e809d0836054c0b081a1146e29bc50b8495092e004c05880df019e063453281730b66141417b8ac7026e0a0416b812913b20be42e1802f004209741938aee82730bf402f8067013a0cac5388a75158e04e40dc80168167019419481f5014a09bc02f80b301d20d3c1a8831903a205dc18e809d04b60caa18ec371012d096e04e825b0bd606ec14bc29714c9096e04e828105ae0be426080d31642174a0bbc5270b0a0274195816b85ae160208dc3bf0b0502ce0e98065065207d4052826f00be019c1b6800f06fa0274059858505f628ec50d89db007e00f401780c58332007c062845a8167003c03281f506fa02cc1b9803501fa17f41e285528167106c0a9809d001e035403281f500a200740d08495092e057406f84b10192033c06881730166062400d80dd05020b4c0bc82f914e2276c219828b068e0914190831d026e00bc11083e7023503762b5803501fa178c1e2854c803b003c00e806503ea017c03381b70372005c169818906d1005e51d8a7b1436276c0b58013002e00bc00f8a6d08aa042c0bb80dd14fe096c1c08a7886fb149c299852f05a600941bdc189027e14921b6c065065207d4052826f06da0de629382fb013a0caa1b6c06503ea0db402f432b865628ea1b6c49106d90dce0c4857086db025c1b6818906de15c21b6c09706e224141b64371831214941b7c11500690db60a9809d03421254258818906ba0da609f856a86bb0a04169828d065729a40588a1a865302941958aeb06510d5e2fb839b0be10d46197834e86930f142c5433f8252170a19ec27b04990cae00380a506530ca422043038606161a194c4130822013a181c18d0b6d0bf60c6852a85370c7c17c4299851201f2052c26f00be019414c829b05fa0a6c02f8065097209bc0e480e302ce039405c80bd0072010418580a50b060f0c2c540a582a6106c0c4856b0ad215c42b7828105a60a3425680a507720d5c04485768603178416985ee85fb0bf417fc0e303ad0bf600384b90562104c02080550882039420583170616022417f818d05ee16c42db82fd0b7d0bfe2c285890b06161c2c782d305fb08b45498a9f033e29ea17dc58505a6162217bc5b305a616e2072c31101ca02f2158c2ad0afe064c2b042ad831a06242b242a9853e0b4c2d981ad0b090a7e2dc81ad0b110a6e02f829b01c600442c985c1030a15ec01a805501fa102c2ae80890776185a14dc05f017202f402083170bba164c2bd81850b82050c1e3855c8533021c04580b884df09bc14c81430a890a660a483c10b510a5e51b80b1142d0a5605580ad140d09ce0578a2284df09bc2d54271863e167a137c597031a15f2131c05d050a07fc15b4261873e0e6c43b425f8702042a12cc30b017d07060e08159006108e613f823884af09fc15e832309ba0a3212ac2bd06460474129c34304a3034427f4239857a04741468237896213f211ac04100a908ce022805484630c34220422f82ae06a20fdc437088107e60ab805483ef05540f941f5850a0262050c155014107ce218805d02f907be07381d683b30c2403941bf89920d020dec43100ba0b9c15a41a785022b6c25e41a581fa04aa060c2d3051a0a2c01c81dd0182094406a8265068d060e1fb844083031044566417985020bea0bbc25f01b9059e18b80bc82cb0c2403e416386be015a0b0ca73148e02bc513414185120c141958072827f104c220413d86262b9a09dc315088101360268315017904ae0aa8ad0825310a4197809a824f0c44220412587ae0162091c3e107be04461af8088806f044401b411f8626026208dc0dd04e1044e15883788223120c0618198803305bc01b8af90031041e00f8af700310416068834082070a040ef828a820305e4200818081ef0e3c5674001800223fa07ac2251595007e00b801e8043005c01040e189d6) (ReplayFast.packedGroup 6 0x9be0c9826e85fb06243bb42bb905a06343d442b9831a1c7a159c715031a1be2145c28b0e390aa6154871a8563063437e40c1862e139c277813101a20302157c42f02f50aae16982d710d50aa60c686fe81ef0b1c16e884a81eb03dc07a429f919a0c7c4604299884a131a14bc06501290a560f88374851f078c56a428b831a1c02139c2d105a621d2137c1890ef5098e16882d3057a2172130c7210e0a06343af425d8c4e18840c6861e84b70634384424585a20b4c39741af835e1d4c1da8754835f0ef41db875a833f0b9c0cf417784ca05da0b9c21502e506ae0d581ae8237104408d424387260982120c30f01cd08fe0da8ad8805700bc01540d9878e0362055c0ab04e629a211ec30d0131068e2118419083e23820bbc20f03e903de0bb80f681eb05dc4ff80f5140505de0d18176847300fc11c422b88620acc0bf421185020a2a055c0b10156286a0fac1f50436088455741f59542089c55241db862a07d20e8c9df13c6080c4f041b9840627420b9c20d02e506de20483fd057106c6108821d13dd06be0d78aa304522a920d7c21f04422ac20d5c209042a084c55541a38426083c10a8ab4833f10c4131417993f608144fa417782ee08941138ab082ef2ab41148aae82e7081c4f8417188262aea065c22b019613ba0b6c38b07fa0e1a0b5c309027d01d603a89c882c301b44e24069939201a44e3407980f601e40388a30829b1124082c10509fd014e0a6805282bb2b5c145414d8546131a0a0c43b088104e61ec8427013d04a620b843282370a14067c431081d026e21581c50135017e02f80cf0a89017e02f801f803e1572081c30b017903e655d803c819b0334508823d14190336120824314b502be18780ae815302a4066828a807b0f1c01e40e18776182202fc05f078a0524069c3c10c15017e2a1841b02a6034c2a6805f0aa60b4c06c854b01c2155407c84ef01520d8c21940f9819a0a2c0f1854880bf017c0a4855b02360c3c07c40a5860a0292070c27d050205942a840d38a860004069818f0a11034e09c80d30a46010c05f40d38016154404e813901a613040708103057603a4094809081c303842a982eb01d20cac094c189008a1502070c00b0aa21a8c2a78189050a0b9c2a080450131034e0058551013a054c0698b210342157c0d580e102520bac17385530a9e0ccc18d816d149904a60b68a4a81c303842a981290a9e0b2c2a44139862604de06c854a82370364220854b0822039e0f6824e81b30f0c2aa40cf878a168a062c30d05ca07d2057c275049902961968082810b036404280ad015e28f2042c0d9140a02ac50e405f886a0744003404d8622039c05e403d878a1762005c307001500460dd8010807704841168a8b14aa05c4542402d809a02e2005c28700f90006000800b001f003c00fc3c50c19005e006801e801f050c2ae400b80160004052826f00ca07242c985c10a7a054c00780d3034202742fc82890282059400b802d01e2180c2ee84ff0632036c0688345047e2a02007c5c10a02005c2fc809d001e06142ae80150af5005e14480df005a186c008c31915b1003e50b813314dd002e000826f0016164c0d685c08017052400081430aba0f0430c4001814a09bc03280010016004401d80c5001e027400b803d01be0f042fb403d835602d401e8084802f150c2a881bb01be157a007c14b00ca046c21481ab01360aac094805f00ce00f40eb800f002e16441e08542802f06dc0dc8017019e0f041e2860a819f156c2a982d3019e153208dc12300b20372062c14901890216032809d0109040e2a980e185ba152206cca1514c602c451a40c5807609bc03280a5001600440d580b501be04a4092830301e20a7c04e80c5035a03262df83bb0a8d03162a1857f0b1e036c0908a62816b02d42ca81b30afd02d60d6808b8376170a042c08b010a04e414482ab0059022e2fd81bb0b0d02160a0830705f606ec30282d30bd500ee09a814301fa0ac2008c1ab0a4e06b40dd852b0a7e10a4094809b0a660c6404581bb0a7e106c008853b099614b2008c125077614e2005c0a50016004401d80850117050c2914085878214ea01dc1470a460f1429a401180160004052826f00be019401d81d1011600440428087029200e406f80b5018a17dc0a183c10aa1031603380c9018a033e18980f8818b02740e9804f02b6033c2c482fb14d2276c50d80d9001a0312067c09d02a6068424a84b10782033c1ae81430a99033e0a18552819302742c8860102a606240d08579092a0114258835d0bd102d606f830d061e03e42c885f702a602740d084970192033c05a80f901c217da07cc3bf077a1762070c5e90bb609140bc40df85120cc401640b38c220eec2ab408b8016052400580b302860374044840b00aa062404540dd81ba18541e0855881bb0ed41dd855a81670d240a18542807700ec0a180a38292022c0c4808d8692150a045c5790782150201ec01103ad00ee0eb8011004301542058089003b052400dc01b077a0edc30a401b8c120ed4305400b80160ac41a48543002b03f409a400b814a0bf40e48001014a09bc032800b06060a240a0802d060e0c24155818d05ee16c45148245153d004e09b82968017054c02f8065013a285c53981a1092a12c40c682b100160ba4186830f002616cc2d880390502090c147400b942e)))) (q (q (ReplayFast.packedGroup 6 0x5242a340ad815a08b40994233873a16ec1c985bc845b005406c4133815a02c405b839d009215cc099839307aa15d2099c56f0a4a15a42bb822d001102b605880ad0ae602c41ce839f0acd02b61ce80ad01af17241cf85f0815b02bc119822f016e02b4289852d0b32035c04e8a63142604cc00a8548815b0e740578233045e02dc1cc839f0a6a181c2d1851b07aa027406b860914ce0eac53140ab815602b2119c39d0b960e7c2fe40b1873a08cc28d839f0a250026004847914ce02c450c4479801228e21d9c111003508ce0ca839c816f0ecc05b839d046611e223ec357073908ce1d9839d08fa0e741cd823288fb065428e447b873a11e62bc839b0ae507060e0839c876702dc079c39d029203ca1c4c193073907060e083890a1606242864389832a0eca119c1950a3503ce1c48511032a159206cc03d01b208ca05bc0b7073a03cc1bac5bb073e16ba079c39d06ea02dc0798479015e0e740cb83c30a2911e605b839d01da0dd41cd81970a390dd60cb851a81db0e741ba85ba816f11c456e80b7027e075400340b7816e03b4186804a88ef002c081804a88eb0eb418b85dd07861832239c1ed04950cae1958616800b10e4002415d849a093c13281dd02b9060e21c8305030601f2238c22f08d9022e238808b0afd11c610a81ad0b2911be1de860c842b06cc0da857c83eb0e3c10a81f4873b183423786130ba20e7430c83d5076e185a237c3950ba111a607e840e88af240423489b28057115c015446d8286017a235c2f101d20bb2234c20f1341119e32f83bd0cc111960c9856c88c7227413988ca88070b5c201446190d209cc427440385ba225204bc0e3012d0f961f284030cb904ee208813a856f0a14218805d056d06f614281bc80b70c5402d445f84ea2b0a1eac3d502c502b65058a3b015a290a07dc60d0aba03ec2bd407f80da01ec03f89d288bb0f041de86b882c3054c0d0407780ee035403c816088b7116c3b881930ded116e0c681890e25025602e809486870c6c1a1438387b20e0a119c45b0d9105f62158155046a2b740e2823302fa2b140eb445b8d860e7c3574455808e2b720b5c43902d5114e3d78835030a1d62083c14501fd0036017800d020d11461048aa8852300fc148444f81fa2b4211ec2eb047900a607e8028868b0bac1a2444d81b60d0a155c2ab10a20b7444b43a9863e2b62103c1ab13e6081c5014389832e064c28541c7885e04240e3438783260e1a154c3890551097612e83a8885b102c1fe817c86bb06cc31442fb85f60d72016c315017e010c01642d9885a21020acc15907e5068e0d182d8800b001404144478ede063c31c440d881a0152222c06102fd10b63fc81ad0f71033e0aa80ce879b00940b84207840e27e216ac3cd05a9109e0d9876287631f8419187d6875f0ec41d744258d6e0b4c35843418d7e1b6c16886d085c30d0432082e110990d0616d82d30c890b563df81bb0f05098e16a82630682226220dc05d0201103e0208034848b091417b8193030a0d761ae879a85ef0bdc405881d05a220aa202c1ad0c6d0f961f28657064a1942201c659063619521e6c1b503661db216cc41711590b0e0c9868a857f0f3415f82d9058621721f7c2d705c619221e6c8930c9a0b3442942bf8c8e0afc329437f94b627341078a5686eb0e7c1cd880884bb0dfc12e819706e90e0621d813e81330c5404c437382b206a2145c28b07021c02145c18906e509be137828a85f30fbc17c43a987520f321bdc37b0d59096e12d818903261e121fdc3f1067d0fde3b08841030a1ee2194c32910290fce2188ae4867f1b8c1dd88d685fb0cfc3a842b185fa064c15842fd85fa1c62194c3290e6d0c7618e874c87e30f141db86ec87cf107c141832507e61122129c25308910f9618f83230c9d070e0e183d286830b7c429405380a60d021f1c03915b9070e25e84b1042100ce0e1803287bb061441243d385020be214dc28105350b5616a826287a30b4c16b82db0c890b5616a82d910d90d763d382d10f290916122872f0ea20b4439f424587a209141ae43d18e520b5c39d42638cb6191c168864c84bb0ea412e40f787a6098c07b83d087a70f8c1ee83d287c7224444c82cb10990f7616082d710b10f4e43682bf11490f4644982c510a506fe351831b037d0f36313870703161c8a1d9c18f0ac10ec617082c705ba190a016c0f300590ebe1d782cf05c621621d7c645059619421d6c0f301790ea61d481d306fe06140c8863087530dfc3c181870c790e2619f818903261de20e3c1fd071100c60ac81c700610cfe19f882a87170c9418f88a4863b0c74413425b84b61c921c3c18d0de90e060ca862e86ff064c0c481950c550df6205803086f706143504379885a103a1bac18f0de50dce0c7862286930c3c1a443718646111a1b6c1930cd90dae27680c706e90a561ad83cf05290da61b483bb078a226a1b4c6cd076e1b3a1aec2dd0e4d0d461db83bb0dc50d3e0c98696869b1a441e28752869309d41a6434581d20d3a190c321068a0f141e186c4868b1b7c1e3888686430ee41db83bb0d850c060c9873085670acc39f832110390ace18082b2867f06143d3432b87720edc4454329830a1e62193c19310210c860c2879a863b06143d14181862606020a0c31308220502181c805031a1e420dfc391037d0c060c981890ee5) (q (ReplayFast.packedGroup 6 0xcb4161812501050cb64218125072d0b0e1e1839c8107020c2e74237883209fc0a9823706c60d9c0544237883209fc21984e7026208dc1b28ad283b306344044083877a027c43982c30612020c1da8871159a076413182ed01560e941b84083865a0c2404142c3871e210a04fc09f02920eaa14cc3c50d3109ce1e286be813f027c42783d3078a1ac204fc3ab0b320f6c1e982c304e6027c43183c50d69027e1b680b9078a090c33186b707ae027414c83190636027c21486b286db201435c88690cf2027414c83190636216c214809f07ae0eec43842c3873e0f4c161427386da0f14139886885870f7c05c843502e20f1416186be87bf10d40b8820c87b70eac057839e84870f1412143d3828a0eaa1e8c3b705fd0ee61dc83bd078a1af21dcc45d10e50eae2e683bd0b9d0e860c68792873f0e441c9c393108604941cec3b710890e6e0a386b887270f0c1c98390872f0ee44384393878e051435c4391871e211c1de8842871f0efc1e1887286fb0df40444389831a20321a6c1930e550bfe40382a9032621e214ec29d0699065e0e282fe8317065c323818b0f29065e0c681970c590e16187813e870710840dd825280df011c037405b808e103402d437980da277a1bac6e1078e2222058c0b113fe11445574021808a00820bbc87107761ae2058c177016227ea037c31500dd0dc620880f713710db616b8340848f02741f3422d845e0732066c0cd045a283c1238a5e856f0adc31d81950e410ade0c982b686d7064c396435d863e0c6c42f42d785ae0b4c35b43578d421a540c3861c86ab03f401a429d853a0ebc43682c90c8d0d361d7865310ba0b7c452434b8802102c1c24345868a222c1e386e2868b0f141e186c88663107418f8448865301e43e4429987a60a642264327863e08ca18ec0130a790bf63e783c30fcd0be61de83bf0f990b8e04e828102c32c7c0b04233813a08ca017c36d0cc9005e017801685c30ef439a42db864e1cca128c193102508fe128823e85b31eac1db87b085ab20bc1db8836857f116c19442b7832e1892106c8050e56064c43a40b7883e0dc2058c20d016d02b620880b0805b02b401642b188960f7a12cc2e7056d033e20980ce834710540d1421384b20afa105c85710ce0c8c430420585620c7207cc30f06a901fe03f80f90426082c10289f080ff01fc16a821f042e27da16acaa1044a27ba03fc07f1545030613f80c0829b0c8c0a6425184a2113214dc09d05350aa615481ae859f0c341a242a9828a0d3203fc07f1559098613082a90f02064c3db42a9830a062441e425b84b60fda131c3db02c5096612c82cb07dd096612c82cf05b6212a12cc6410582190a121c3b70d7508de0a984da83b30cc40d9c28903b104760d9811c84672b840d0c4fb09260e4417c81a0845b033452c4215835a06ec40641f3859607c41b58ae283930aa417e41c190161e540c2872e836b05541f9418382aa2cac095415d861a0d52099c13314a601c44f3413380f601b44ea407f81f2086c4fc407580fe01d205fc40b07fa05ea040c081017e06d40dd863482430b1c169881682070fb413d40f981f227cc1078aa681f3080c10489fc81e7098c17083d105c60b7432540ed80962b7205fc081080a18fa040c0bf0c6501d603a89e500e2294203ac08100e9036616a82d8817f0d7431540b9878a1a9203cc1b5084d01de11b821080d301e403b8068816f083c10189f481630a141bc408b8ad2064c2d84009873a022c004839f078a1522045c39d00120e7c0458389002a159a056c0470109022e058814706ea0e72004c39d001215cc04581930b75022e0a480b0801302c40a480b1011600241ce85bb015a08bc2d180150aaa055456f8535013a02dc09280e0816f16ec2d181cd0c1e07cc0d983e70bd902b60c6858a810b0c5405f40098012005404240a5808202fa042c0d9016202e405b400980120214052804f020602b206bc5410326151a056c0ad08f902961ce800b0ade0294005847c810b00241ce808501ae013c005835681af021404580e308f60e740c980ec810b022c1ce80d701c6037c04280b901b1037e0838134810b02142b740d78012013c00580b68013002405b80d70162060c06c814704b203c206bc0b90612020c005834b08e502e6184808306320594144827d00160e741c780af000a07f407b80d701720e642e3815d0b95035e20483ff070502e62f2815d0bfd02de06b839c815b15bc1ce80a5829202160c985b6801302e4058839d001214940a480b68013002404280b1015a02941d58576815b02c406f839d0292064c05640df80120eac04240bd84fe0b0414640b7832614aa045c08b073a02dc1cf839b0b9d02de1ce808b0c160e842e640b1876602ae1ce80ab0c160e5c30340ab84860e72045c0f3011602ac00a839d032e1422045c08b016e03cc05e843d082603e2056c23307aa16fa055c01502650296055839c811702dc058839d015a11dc0458525010a02942b281470a8207042b181210aee02ae1ea8573072615d2052c1970a15022e05b80ad08ee0e741178021045a11e456e84770016072400982150116167428780a50b59022e23b81c90026002c0d6808b0b0a1434052c0a501be0b6c17780aa88f30e7405b80ad08ee08b40cb8506845b00842958085045e165c00a823302660f5409085be8267) (ReplayFast.packedGroup 6 0x168413885ac80d3143428c85210a1e141c04185168027000403480810026141a01ac03500f601b44e54035949e01c44ee40238396018c0118080800b0c240024029826205b414685e6804300841e083bf077a1b0a010c37507860f143634003800611c408a812a8007000c026802908e2000c22a8adf004a052423880290006115456f81550256104c0f6827b04960bd401a807f004210c4087811302fd00d62e283c30b99009617a8024804307b401a4003800600a42388431004207540c1402188e200840148413046203b41748094804709cc0804003880e2b44011810d000500860a48471005204ac01080ed021a06d2010c021011f0c4c19e408782920eca023c35111ca1ecc14f8288808309ec239402188e20524010804103fd0086238814904ee069402083a5008e00840f481d6808f11c40a48041074a11c456e8149034a09dc02383b8808305540148109036a08cc02080dd00df11bc30c4047816201bc07a4025808e03cc012406f8526012a01ac035012608a410e822313e1019610381ab036205e2031c063010e082410d8a9c80c72a644f4820f152d010621b835f015900d60498035043e085c4ff403593ea08945544029806a0dbc0144035805200d40208026805300a401a841300c607bc04782f108aa2bac093406380ca0bb2014c03500c607ac014406380de013403183cc80df010404b4029805200d4037808f04260f32014c413006a01bc0478213004a110401a806f011e084c0a4831104ee00a40be80938332024c10c821b1405024e4fe8221156900a601a831104ee0c2c0188173066a2acc0dc8029001204ac0af8092837321ec424826b10d906b618a831703cd023e0718041011d021e4f5820313d900d6043810d003a00d4238802100c2055410a417d822e021a0afc3a5021e082a080c1d104ea01b40dc89ce80c7018c14e409380620a740b98335156d019601082f280c70ebc13340378626093a01ac087022a019401a8471022e04340a4806500c6074c0ad81690416040417882130156075403a803680cb0194043c12b08e101960a48117021a021c0be80e903aa03dc032815f08e20abc055809282fb021c0be801d044e06b413c84bb06a60c1419d4227810e0a5c08b80f70012024a043c01d08d6023c0af808708e2043410ac17f07fa02220ebc0b1077106665558aa7044e27ca061c1e700fd023e04781d680cb2b74032409380ce074c0ad81690332030c22c821480cb0194049417d82fa0a5a144c681113e1fcc17188c080c703b403142159406005c517420b82aa10bc2224173842a082c1ae886e82db04c41db828d0bc5023e02a816d011d02c60b980b084e701c4139837e84eb0de41bf42738436082452e4179835605e2133c26705be0b1432942678cb60b34452425584ce2232119c04b00a900d6025803484571fa43e187d5052a1f8a0fbc4170832208209fc419027d07660fb81d90b1d07de0ec83b70b1507660c680c9031a0764416814503e70ef441b41d9831a07620edc2330e720b1c39d413f86b604fa0ecc3b70b7505ee46981f110e105d6018885482db05d4032413f873207ca09cc1f708a502661a0842505ae0b743654047808e076a019c0470066026206ec0dd034a050c0a28139077a0ed415d413985aa063416c40dd81ba05240ec80dd02aa10bc084817b045a04241d183d9027205b4115813e83b303740a481d8847b0114206823c806f2a5401b8a888177010c18a80ba846f00fc05e423385a60b043a041f783ee062415c41f78efa064c38141d9819206340ec41f583261dd20ecc1d90d360edc34e41d987760f143d441c1869e1a220b9c1f502e627bc10c89f681f30bac07c41a1880e049a006c07507ca28b45008a61001a29f2090c121103e0b0440c4177839a07da0aec1930e85055e17580e902b904fe0fe816c81732ba40034029877201e405c8793031200a439640b9877a1e4403c81890e56055c22783b8810706ec1d4831f013a068203cc07910ea09cc041407981060524161803100f207040bb818b03b204fc119818d046e01141aa80b8846f19cc3dd8803064e20043fe82f7046e1ffc14483c302ca1fea119c13f006207640c5817703820b0c03c87630cd61dbc119804506aa0a62119c78f064e1e3406d84150f120bec12a82530f160c640d982fe827f04fc0c685ae827f0b0c3358763006207640c58177038201e404182330f1a10e4182813e846708cc19283c306321e2c3c382e9069103e6074827501f10b0e0418149058605da17fc3c30f0d0b0e0c581c10586063423480b88587062c0e0846905310856105831f064a21620ecc3890f2d020e0418143077106b621b838480f301e43b78079042a1eea03cc329035a01e43cb403183b200c421a813d072508360228adc8317062c223880a83b300c40c08390838307041c3876f03121c42041c177077a21ec0ec87928067011c2064031810600cc10688050062051405c420d80620834121c27310e90836106803104860d32139c14504e5090e1db812505fd0836117808282ef0c0c43a4031810605dc1de880910f600c41d04177810621d4402818d00621e4204fc36b1011020e0418125013e05dc0a1824282ef020c04f812510e20eec1cd416b848605da04fc09f01060b0c092820d02d60f42106c09f058605ac10642c38106))) (q (q (ReplayFast.packedGroup 6 0x10600180050a3615cc0ca860c807300fc0d3829a8063047c0f5806a800b001400083bd0c32037c1e2855c80570004026802a805b0f14374401980aa233c12a887a800b006400283bd078a05242ad4019800200141e280d6802f0ccc04d40058002050c00283bd028a0ada002c145002e04240338005001200b402e8041083605641f9834b022209ec0e682b1037a07b4125808b006203345438a8d003229da016c0170212001403d81c706e6073405f4017828a00b4072802d002e00e41208050802f0514023802d00ce0014096800900a208ec18780e7049e093417581dd04ca012404882cb145e10cc00b80ca809311942da40318062110c024807e805b00b406f81ff04f609640f683c30496022a032c1e3132d00b6004804700da00b406f806500a201c4219406d81be011c03a806d00a101d6047805080e30ef4038406d80ca002421984e7026213bc068806c800b05140a183a5000a01e400080750083042421882e900ba106c0ac8885056a0cbc0e64005828605140408041000902461de809e810305140008079000a01d4189819f07460cf203fc07f03c60c02002c117000901fe0f181e1101d01e60a18079085e0e8c084807b06e6048c0e681fd017e0e3203dc00104c601ec0c981ae80f70edc0f94079828a0e9203ac3bd056d01c603881930e9e1d14060873c80e320a440d80c1104501b603283bd00da1d14390874f0cce1cf456980db03ba0d1c1a1826504921d2a036c1930cea208c11b881a80cb04840c981da80a30ef41e1825100a1018e000825a80c3000402782ad009e0ef41e28261028a0702027c001004705240a1802303120ef41e28692800b0004010800505b6000400280610326018c0a2804e80c70efc3aa40618042001403083bf028a20ba030c021000a0f1c354400580c600140c98060800b00841e183bd000a0514409406382560192030c063028a0182034c069031207d2034c717031a1bea032c02100020f0c15f4025877a0092030c05100c100860a181490041013e1e3868e8057013c0154063878a0f0c34640618eaa0efc399405b883e0532028c3c305c1012e2088437046101260f281e102e900e60cf8038808f106420b815d03ed00ee167800b067500e602480c4805703a4174805d0121005e0158016806706ec04e8160805322c433d87d701061e72013c2f905f9007e3f087d1057a1f5a00ac025077e2202006c3bd0f6d000600a8001034a003400f4015802a051400a8125001a0fea00ac0150095003600a800c804b23241e18882801b00dc00683d501b90036117804700760554001800d004a0d8405c811a804b011c0318241004a01a41db82aa804b00ec0068063001205540138adf15a20bd40b88025023226ea013c03b01da003401d80330076011c0068009086a0d840678add04fa00e401484e7025202ca006c03700c600ec028800d015e016a006c03700c602bc031803b00a211540b4800300ca03bc17981810016009c030800c80cb00ec1068051806e018c02880af01ed014601b8063015e011c004800305da05ac064836900ca139c27684e50262031c27b82a300da01440d18071077608ac36c86e5023a1b4a038c8d91152231c08e87e480a3011c0b5806d0076080402883bb0da61b7409f81f1074e2a3a028c1550856080400488d31152105c05e817b04fe0a9401c8ab100a20284087817e80db0edc1e2828f0da901962198129083222ac1db88a680c7011c190405b841a0eba023c05b0076011c001810d011208b405f400d866a003202dc125006d011e095803b806e0004001812503b100de01b80d30aa900de1de83c50ab500ce001817680470ef41e2869e800b0f0c1e286a68003000c0008023000a0c4420981fb03b203f40194023800a000456884130341000611780050006000401b805903b20c5c19540138046011c46d40018006072c002800702e2001400980030396000412f80370616005402d81d90c2e17e42ee855d0b5600ec2c9405b82460f540ff4037814a0eb2019c3f1006d004e00181cb000e00140b88003000a00cc11a840b00da02240ec80d90396000c11a840b011207642078007082601e4031806500b6004c0048a9a80c70194031406d800a00cc234802080cb06b4220403380060014036807100ea00cc0c581e7004e019203ac03307d2079c03c802700fd01c6001800500da00cc13b818b004e030a036c003000a00b400083ad05de0c2c19b847503b206dc044406387d20464031406988c2100c2314005845e0012023c3bd07862232009c06900da2272002c01500260014057803c8027004c0028021047a090201bc1d9067d00160018037008e036403a800500e101d60238071011210240b285930c0616ac30d853d010617e2038c345008f00dc00181d9007a07b402c8103049500f601e8136800b0014023406d83be078c445406983c2078c43e405584d206e2025c003029500de00181cb0026011401b80d901e20c7201bc013008a01542058003006b02240ec4023877e0ef44454013804e004c0fc804b002600d418683808027000c0758001002601d4288850d031a147a009c0150006072c0758013009600d417281fd05260c34000807900d2008c01b827880d300d420981fb08be0c8201ac00301de08bc1168027002611dc00080ef066e01a401a8133016a) (ReplayFast.packedGroup 6 0x39c01080a28047002400380dd017a037c010c0f7008d007e01081410011006e0a3801307aa01fa009c1490036002400980e3003e03e404b401f800a000c03580090026038c0778141086e04ec005801f050600b403880070172003c1ac807500ee03c405384db018e12dc1bb82a1054e05bc049401f8012001c014400b800e0ce400540138012004c04b8095002602ac009801904ee00240038201005a0e94557807101ba0efc0734013828e00f2008c0f50045002e03980608013002402c802100130004035804100de007c0a38013033600fc00280d90012003c1db801d004a01740408065001600bc1488039047212b4076804d09ee0044033404180de007c0a3803f00c5007e004801300de00fc00783b7003a0f1406580c30132032400583d5005a0d6420e801f00920104054827d004501060a980a4803f1074140831f042202a40e184ad033a0102004c00f076e002400e4013801e0edc00e8437009e004c002803f00de051c018800f076e007421b801f00ae027a00fc03f00de051c01880af00f601f4058800f001602ec06c806901c2007c036823e807f03bc037401f8062039405d841f01c202bc03d801f01d6036c129803f04ae03641f1806a806f034c070800500a900c60a28005039e0df400d4013806e0524002808d0062056c009800e806300040354013878a031403540078062004c00280068063004c0028031028e050402f4031801e023c02580ce8027004c018803c805f00bc05040c5830a0312052c005014903a607b81be8183003c1de80c081c7050c01b406181ea0182014c02901c5001e003813c80a303dc0284075805a01d400740b981d202dc18d80b880e307c403840f7858a01c203ec2d100e1008e03e802281eb0c1c0114007886a001a044c26d00e101ae035814501120f14007406b80d603ce1de800e807f00fc12b402f830a00ba00bc3c5002d0166007800100b1005e00b808881e305440a780b081df003c09280ce8063051c01840cf876e0072066c31f070501560c280b0803b0014066801d019e061400082a8802f015400b400f80aa003a022c055008900a602a802881db01542c940eb80aa0ec2049c055012500b602a802c80df0154037401f80aa007a00cc0550031004e02a801281b3015406c40e980aa0e2a073c055115d039602a87d681c7015445240e180aa1efa06fc0550f31037602a887e81af015434240d380aa1c3a068c0550e0d033e02a8838819b01543d940cb80aa1b42064c0550db5031602a86ac8187015437840c180aa233a05fc05511cd02f602a888e817701543fc40b980aa22c205bc05511a102d602a87b8816701543fb40b180aa1db2057c0550fa102b602a8760814b015435040a380aa1eda050c0550ced027e02a867081370154343408980aa1a52043c0550cd101fe02a83fa80eb0e540384073850e008a004c30f001101b618c80678366008a032c31700110186039802280b30f0c02c4017800a0dea007c00f0002005a004c00903f5015e0048aba809f002455c40498612008e0118001010d008e0028023116e0f140a186d6804701240308022809300043a680610e91002e0f180708013104421f80e7007a002c0fe8411087e039c0048071028a04d413c8117022a115a022c7f90fee0f2c3f9400b800a002c1fc81a908d900d6022804f00e9002e005800500920e8c01a4049882601b420983bd002d002e00583f50112006a005c0670292002a01ac3f501120764024400b806a1044209805d002e002c03881ed072a0192024c1450826002408380fb12c500d601a814507d60fd402b83fa806b01241fa8034809301241fc83f280e301fc038824307550156038800100aa050c00080050145025e022800c812b09e40ab40938f4e1e7416287948123038c05d402383121e7a006c00d004601d2038c00500c101160228187031e01c2033c14900550116033800c800f10ec0034031806200ac022809080630a1401582e70061024602c83c3002d014e14182c900a5008e0c48001004500be002802e8117001412d4077882e01da031c00500c501ae035875e810f00141024081800a091203fc0010e5600143c8818910e9009600281c8802b009400a407b80021f84002870b03121d9a03cc3cb00a1013e027802a80ef107421188b080e3019c015814300021d5c002806700e10036015800d0002013a006c02b000a0032027c005009e0a2a03ac02b0292119a038c3c506ad00363d683c50d42051c006402b800200aa035c75500d601b60028260804700ac00286270046188a035c005004500b60168005000204e2016c8d500d6051c016406b877a237a034c077075100b601688d480bb00141594059800a0afa02ac00504dd01461918105016d013600280690e8e0f743ce4049800a042a023c1bb00b5010627b83308057001412e400b800a04e2003c1cb000d0016000800b000a005e2b985bb03261832005c041010e002c0a180050c0e03fc2aa8021015e17340ff83a5002e07c42f6819f0055005e0048a91145604bc541400b800a15cc303860d0016017400b8143038a1554216808901c1005e0a483e100b2006a005c0050bfa00242f682c70252139c272813109ee011c3078197002e14d400582370bc5011e05b83cf079201643044041800a146c02380410b75011e0c880010ae5)) (q (ReplayFast.packedGroup 3 0xfc000800f000600140058031002d00160048007000600fc000804d011600140cd80d900220034123802e802300240398010801700dc001c03f0012002c0018035000e00ea006c283015a034c04380d1064a00ca005c009000e006c00580f301cd002e00c8009000e002c05c80050036004c05b80bf016a02240748053013a0034048809a80270064005801f000a006c00980c101ee0054051808900f2008400e401581ee020c0dd80cd002a016c06a808902ce035a010c0510792058a00cc009000e007c00d8013016601ec07280bb011201441e481630089002e0058008802b00240038019002a009c01183bf017e) (ReplayFast.packedGroup 0 0x48001000600ac02180848003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16323 : (runProg 6 (evenMask 217) (s16323,get4 s16323 0) p16323).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h46 h54 h64 h69 h79 h84 h88 h94 h100 h114 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have good : Claims4 f s16323 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5590 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),Z6878,(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩,(R u121 Z2957 121),(R u69 Z4664 69)⟩,⟨⟨(R u28 Z566 28),(R Z5732 u114 114),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u57 Z2089 57),(R Z7455 u101 101),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3501,(R Z5052 u124 124)⟩,⟨⟨(R Z938 u20 20),Z6022,(R Z938 u20 20),(R Z938 u20 20)⟩,(R (R Z2346 u77 77) u101 101),Z3886,(R Z5321 u114 114)⟩,⟨⟨(R Z1392 u92 92),(R Z6480 u85 85),(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2658,(R (R u69 Z4324 69) u100 100),Z5440⟩⟩,⟨⟨⟨Z163,Z5620,Z163,Z163⟩,⟨Z1834,(R (R Z6940 u70 70) u101 101),Z1834,Z1834⟩,(R u57 Z3031 57),Z4786⟩,⟨⟨Z618,Z5792,Z618,Z618⟩,⟨Z2210,Z7798,Z2210,Z2210⟩,Z3647,(R Z5220 u124 124)⟩,⟨⟨Z1032,Z6176,Z1032,Z1032⟩,Z2405,(R u69 Z4048 69),Z5349⟩,⟨⟨(R (R Z1470 u30 30) u61 61),Z6646,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2683,(R u69 Z4396 69),Z5484⟩⟩,⟨⟨⟨Z478,(R Z5652 u124 124),Z478,Z478⟩,⟨Z1928,(R Z7076 u101 101),Z1928,Z1928⟩,(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R Z4839 u100 100)⟩,⟨⟨(R (R Z704 u70 70) u94 94),(R Z5833 u124 124),(R (R Z704 u70 70) u94 94),(R (R Z704 u70 70) u94 94)⟩,Z2245,Z3741,Z5261⟩,⟨⟨(R u7 Z1149 7),(R (R Z6272 u77 77) u101 101),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2475 u46 46) u64 64),(R u69 Z4192 69),Z5383⟩,⟨⟨Z1580,Z6708,Z1580,Z1580⟩,(R u62 (R u54 Z2787 54) 62),(R (R u69 Z4464 69) u124 124),(R Z5524 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z541 u67 67) u73 73) u79 79),(R Z5680 u100 100),(R (R (R Z541 u67 67) u73 73) u79 79),(R (R (R Z541 u67 67) u73 73) u79 79)⟩,⟨(R u7 Z1996 7),Z7287,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3375,(R Z4901 u124 124)⟩,⟨⟨Z783,(R Z5868 u124 124),Z783,Z783⟩,Z2261,Z3840,(R Z5300 u114 114)⟩,⟨⟨(R (R Z1336 u92 92) u94 94),Z6392,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R (R (R Z2556 u81 81) u97 97) u114 114),(R u69 Z4256 69),(R Z5417 u124 124)⟩,⟨⟨Z1724,Z6786,Z1724,Z1724⟩,(R (R Z2876 u87 87) u103 103),(R u69 Z4560 69),(R Z5570 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5595 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1822,(R (R Z6895 u70 70) u101 101),Z1822,Z1822⟩,(R u121 Z2961 121),(R (R u69 Z4680 69) u114 114)⟩,⟨⟨Z577,(R Z5740 u114 114),Z577,Z577⟩,⟨(R u121 Z2121 121),Z7628,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3563,Z5193⟩,⟨⟨(R u84 Z952 84),(R Z6044 u70 70),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u126 Z2382 126),(R u69 Z3984 69),Z5326⟩,⟨⟨(R u28 Z1398 28),Z6576,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2663,(R u69 Z4344 69),(R Z5444 u100 100)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5635,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1838,(R Z7005 u70 70),Z1838,Z1838⟩,(R u121 Z3056 121),Z4799⟩,⟨⟨Z652,(R Z5803 u114 114),Z652,Z652⟩,⟨Z2220,Z7810,Z2220,Z2220⟩,Z3689,(R Z5241 u114 114)⟩,⟨⟨(R Z1047 u5 5),Z6208,(R Z1047 u5 5),(R Z1047 u5 5)⟩,Z2425,(R u69 Z4068 69),(R Z5356 u100 100)⟩,⟨⟨(R (R (R Z1498 u77 77) u85 85) u94 94),(R Z6660 u101 101),(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z1498 u77 77) u85 85) u94 94)⟩,(R u54 Z2725 54),(R u69 Z4412 69),(R Z5495 u114 114)⟩⟩,⟨⟨⟨(R (R Z487 u66 66) u73 73),(R (R Z5661 u100 100) u124 124),(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,⟨(R (R Z1971 u101 101) u118 118),Z7141,(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,(R (R Z3234 u61 61) u64 64),Z4859⟩,⟨⟨(R u7 Z716 7),(R Z5840 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,Z2249,Z3759,(R Z5266 u124 124)⟩,⟨⟨(R u88 (R u84 Z1226 84) 88),(R Z6292 u77 77),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,Z2485,(R (R u69 Z4208 69) u100 100),(R Z5391 u114 114)⟩,⟨⟨(R (R Z1600 u79 79) u87 87),Z6749,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,Z2825,(R (R u69 Z4484 69) u100 100),(R Z5531 u100 100)⟩⟩,⟨⟨⟨(R u28 Z549 28),(R (R Z5687 u100 100) u114 114),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z2042,(R Z7303 u77 77),Z2042,Z2042⟩,Z3386,(R Z4950 u124 124)⟩,⟨⟨Z803,(R Z5956 u70 70),Z803,Z803⟩,Z2275,Z3860,(R Z5305 u124 124)⟩,⟨⟨Z1341,Z6416,Z1341,Z1341⟩,Z2613,(R u69 Z4272 69),Z5427⟩,⟨⟨(R (R (R Z1760 u66 66) u97 97) u100 100),Z6848,(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R (R Z1760 u66 66) u97 97) u100 100)⟩,Z2910,(R u69 Z4580 69),(R Z5576 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5602 u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1826,(R Z6912 u70 70),Z1826,Z1826⟩,(R u126 (R u121 Z2997 121) 126),(R u69 Z4696 69)⟩,⟨⟨(R Z595 u92 92),Z5754,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7671 u85 85),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3589,Z5204⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),(R (R Z6080 u70 70) u101 101),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,(R u126 Z2390 126),(R u69 Z4000 69),(R Z5340 u100 100)⟩,⟨⟨(R u28 Z1406 28),Z6592,(R u28 Z1406 28),(R u28 Z1406 28)⟩,Z2667,(R u69 Z4360 69),(R (R Z5448 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5643,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1888,Z7038,Z1888,Z1888⟩,(R u121 Z3060 121),(R Z4811 u124 124)⟩,⟨⟨Z663,(R Z5816 u124 124),Z663,Z663⟩,⟨Z2230,Z7828,Z2230,Z2230⟩,Z3710,(R Z5248 u100 100)⟩,⟨⟨(R u54 Z1083 54),Z6224,(R u54 Z1083 54),(R u54 Z1083 54)⟩,Z2439,(R u69 Z4092 69),Z5363⟩,⟨⟨Z1556,Z6680,Z1556,Z1556⟩,(R (R (R Z2769 u85 85) u101 101) u118 118),(R u69 Z4428 69),Z5503⟩⟩,⟨⟨⟨Z493,(R Z5668 u100 100),Z493,Z493⟩,⟨(R (R Z1976 u70 70) u118 118),Z7198,(R (R Z1976 u70 70) u118 118),(R (R Z1976 u70 70) u118 118)⟩,Z3325,Z4869⟩,⟨⟨(R u7 Z723 7),(R Z5852 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,Z2253,Z3773,(R Z5275 u124 124)⟩,⟨⟨(R u57 Z1242 57),Z6324,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2504 u128 128),(R u69 Z4224 69),(R Z5401 u124 124)⟩,⟨⟨(R (R Z1605 u79 79) u87 87),Z6759,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,Z2839,(R (R (R u69 Z4508 69) u100 100) u124 124),(R Z5549 u124 124)⟩⟩,⟨⟨⟨(R u28 Z554 28),(R (R Z5694 u100 100) u114 114),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z2053,(R (R Z7339 u77 77) u85 85),Z2053,Z2053⟩,Z3427,(R Z4977 u124 124)⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z5980,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,(R (R Z2292 u100 100) u124 124),Z3866,(R Z5312 u124 124)⟩,⟨⟨Z1358,Z6436,Z1358,Z1358⟩,Z2623,(R u69 Z4288 69),Z5432⟩,⟨⟨Z1773,Z6858,Z1773,Z1773⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R u69 Z4628 69) u114 114),Z5581⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5610,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1830,(R (R (R Z6926 u70 70) u77 77) u101 101),Z1830,Z1830⟩,(R u57 Z3021 57),(R (R u69 Z4724 69) u124 124)⟩,⟨⟨Z602,(R Z5772 u124 124),Z602,Z602⟩,⟨Z2187,Z7771,Z2187,Z2187⟩,Z3596,(R Z5210 u100 100)⟩,⟨⟨(R u84 Z1012 84),(R Z6100 u70 70),(R u84 Z1012 84),(R u84 Z1012 84)⟩,Z2401,(R u69 Z4024 69),Z5344⟩,⟨⟨(R u28 (R Z1415 u20 20) 28),(R Z6632 u101 101),(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,Z2674,(R (R u69 Z4376 69) u100 100),(R Z5462 u124 124)⟩⟩,⟨⟨⟨Z440,(R Z5648 u124 124),Z440,Z440⟩,⟨(R Z1897 u5 5),(R (R Z7062 u77 77) u101 101),(R Z1897 u5 5),(R Z1897 u5 5)⟩,(R u126 (R u121 Z3156 121) 126),(R Z4826 u100 100)⟩,⟨⟨(R (R (R Z699 u70 70) u77 77) u94 94),Z5828,(R (R (R Z699 u70 70) u77 77) u94 94),(R (R (R Z699 u70 70) u77 77) u94 94)⟩,Z2241,Z3733,(R (R Z5252 u100 100) u114 114)⟩,⟨⟨(R u7 Z1143 7),(R Z6244 u77 77),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2452 u79 79) u103 103),(R u69 Z4108 69),Z5373⟩,⟨⟨Z1565,Z6694,Z1565,Z1565⟩,(R u62 (R u54 Z2780 54) 62),(R u69 Z4444 69),(R Z5508 u124 124)⟩⟩,⟨⟨⟨Z518,(R Z5673 u100 100),Z518,Z518⟩,⟨(R u7 Z1987 7),(R Z7266 u101 101),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3355,Z4882⟩,⟨⟨Z773,(R Z5859 u114 114),Z773,Z773⟩,Z2257,Z3833,(R Z5292 u114 114)⟩,⟨⟨(R u121 Z1274 121),Z6340,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u57 Z2509 57),(R u69 Z4240 69),(R Z5410 u124 124)⟩,⟨⟨(R u1 Z1672 1),(R Z6770 u77 77),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2856,(R (R u69 Z4532 69) u114 114),Z5559⟩⟩,⟨⟨⟨(R u28 Z560 28),(R (R Z5703 u100 100) u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R Z7379 u77 77),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,Z3456,(R (R Z4996 u100 100) u114 114)⟩,⟨⟨(R u1 Z827 1),(R Z6008 u101 101),(R u1 Z827 1),(R u1 Z827 1)⟩,(R (R Z2318 u46 46) u61 61),Z3881,Z5317⟩,⟨⟨(R Z1388 u92 92),(R Z6460 u85 85),(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2642,(R u69 Z4304 69),Z5436⟩,⟨⟨Z1790,Z6865,Z1790,Z1790⟩,(R u121 Z2953 121),(R (R u69 Z4644 69) u124 124),(R Z5586 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5591 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1819,Z6879,Z1819,Z1819⟩,(R u121 Z2958 121),(R (R u69 Z4668 69) u124 124)⟩,⟨⟨Z573,Z5735,Z573,Z573⟩,⟨(R u57 Z2095 57),Z7550,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3503,Z5053⟩,⟨⟨(R Z940 u20 20),Z6028,(R Z940 u20 20),(R Z940 u20 20)⟩,(R (R Z2347 u77 77) u101 101),(R u69 Z3914 69),Z5322⟩,⟨⟨Z1393,(R Z6484 u85 85),Z1393,Z1393⟩,Z2660,(R u69 Z4328 69),(R Z5441 u124 124)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5622,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1835,(R Z6942 u70 70),Z1835,Z1835⟩,(R u57 Z3032 57),(R Z4793 u114 114)⟩,⟨⟨(R Z620 u5 5),Z5795,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z2212,Z7799,Z2212,Z2212⟩,Z3649,Z5231⟩,⟨⟨Z1038,Z6184,Z1038,Z1038⟩,Z2407,(R u69 Z4056 69),(R Z5350 u124 124)⟩,⟨⟨(R (R Z1471 u30 30) u61 61),Z6648,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u84 Z2699 84),(R (R u69 Z4400 69) u114 114),(R Z5486 u124 124)⟩⟩,⟨⟨⟨Z479,(R (R Z5657 u100 100) u114 114),Z479,Z479⟩,⟨Z1931,Z7078,Z1931,Z1931⟩,Z3211,(R Z4840 u100 100)⟩,⟨⟨(R u7 Z707 7),Z5834,(R u7 Z707 7),(R u7 Z707 7)⟩,Z2246,Z3754,(R Z5262 u114 114)⟩,⟨⟨(R u88 (R u84 Z1219 84) 88),(R Z6276 u77 77),(R u88 (R u84 Z1219 84) 88),(R u88 (R u84 Z1219 84) 88)⟩,(R (R Z2477 u46 46) u64 64),(R u69 Z4196 69),Z5385⟩,⟨⟨Z1583,Z6712,Z1583,Z1583⟩,(R u62 (R u54 Z2789 54) 62),(R u69 Z4468 69),(R (R Z5526 u100 100) u114 114)⟩⟩,⟨⟨⟨(R (R Z543 u67 67) u73 73),(R (R Z5681 u100 100) u114 114),(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨(R u7 Z1997 7),(R (R Z7295 u77 77) u85 85),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3382,(R Z4925 u100 100)⟩,⟨⟨Z796,Z5870,Z796,Z796⟩,Z2262,Z3854,(R (R Z5301 u114 114) u124 124)⟩,⟨⟨(R (R Z1337 u92 92) u94 94),Z6394,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R u54 Z2561 54),(R u69 Z4260 69),(R Z5419 u100 100)⟩,⟨⟨Z1726,Z6788,Z1726,Z1726⟩,(R (R Z2877 u87 87) u103 103),(R (R u69 Z4568 69) u114 114),(R Z5572 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z5596 u100 100) u124 124),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1823,(R Z6897 u70 70),Z1823,Z1823⟩,(R u121 Z2962 121),(R (R u69 Z4684 69) u114 114)⟩,⟨⟨Z579,(R (R Z5741 u114 114) u124 124),Z579,Z579⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z7654 u85 85) u101 101),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3575,(R Z5196 u100 100)⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),(R (R Z6056 u70 70) u85 85),(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,(R u126 Z2384 126),(R u69 Z3988 69),Z5333⟩,⟨⟨(R u28 Z1400 28),(R Z6580 u101 101),(R u28 Z1400 28),(R u28 Z1400 28)⟩,Z2664,(R (R u69 Z4348 69) u114 114),(R Z5445 u100 100)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z5636 u124 124),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1844,(R Z7020 u70 70),Z1844,Z1844⟩,(R u121 Z3057 121),Z4800⟩,⟨⟨Z653,Z5807,Z653,Z653⟩,⟨Z2222,Z7813,Z2222,Z2222⟩,Z3690,Z5243⟩,⟨⟨(R Z1049 u5 5),(R Z6212 u101 101),(R Z1049 u5 5),(R Z1049 u5 5)⟩,Z2428,(R u69 Z4072 69),(R (R Z5357 u100 100) u114 114)⟩,⟨⟨Z1553,(R Z6664 u101 101),Z1553,Z1553⟩,(R u54 Z2729 54),(R (R u69 Z4416 69) u124 124),(R Z5496 u114 114)⟩⟩,⟨⟨⟨(R (R Z488 u66 66) u73 73),(R Z5663 u100 100),(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,⟨(R (R (R Z1973 u70 70) u101 101) u118 118),(R Z7184 u77 77),(R (R (R Z1973 u70 70) u101 101) u118 118),(R (R (R Z1973 u70 70) u101 101) u118 118)⟩,Z3257,Z4861⟩,⟨⟨(R u7 Z719 7),(R (R Z5841 u114 114) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,Z2250,Z3760,Z5270⟩,⟨⟨(R u88 (R (R Z1232 u72 72) u87 87) 88),Z6300,(R u88 (R (R Z1232 u72 72) u87 87) 88),(R u88 (R (R Z1232 u72 72) u87 87) 88)⟩,Z2489,(R u69 Z4212 69),Z5394⟩,⟨⟨(R Z1602 u79 79),Z6755,(R Z1602 u79 79),(R Z1602 u79 79)⟩,Z2827,(R (R u69 Z4488 69) u100 100),Z5535⟩⟩,⟨⟨⟨Z551,(R Z5689 u100 100),Z551,Z551⟩,⟨Z2044,(R Z7304 u77 77),Z2044,Z2044⟩,Z3388,(R Z4954 u100 100)⟩,⟨⟨(R (R Z805 u72 72) u79 79),Z5964,(R (R Z805 u72 72) u79 79),(R (R Z805 u72 72) u79 79)⟩,Z2281,Z3861,Z5307⟩,⟨⟨(R u28 Z1346 28),Z6424,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2617,(R u69 Z4276 69),Z5428⟩,⟨⟨(R (R (R (R Z1761 u66 66) u97 97) u100 100) u114 114),Z6849,(R (R (R (R Z1761 u66 66) u97 97) u100 100) u114 114),(R (R (R (R Z1761 u66 66) u97 97) u100 100) u114 114)⟩,(R u88 Z2911 88),(R u69 Z4588 69),Z5577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5605,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1827,(R (R Z6917 u70 70) u77 77),Z1827,Z1827⟩,(R u126 (R u121 Z2998 121) 126),(R (R u69 Z4704 69) u124 124)⟩,⟨⟨(R Z596 u92 92),(R Z5759 u124 124),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z2177,(R (R Z7674 u85 85) u101 101),Z2177,Z2177⟩,Z3591,Z5205⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),(R Z6084 u70 70),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,(R u126 Z2391 126),(R (R u69 Z4004 69) u100 100),Z5341⟩,⟨⟨(R u28 Z1407 28),Z6596,(R u28 Z1407 28),(R u28 Z1407 28)⟩,Z2668,(R (R u69 Z4364 69) u124 124),(R Z5451 u100 100)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5644,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1893 u5 5),(R Z7053 u77 77),(R Z1893 u5 5),(R Z1893 u5 5)⟩,(R (R Z3092 u58 58) u64 64),Z4812⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5819,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z2233,Z7843,Z2233,Z2233⟩,Z3713,(R Z5249 u100 100)⟩,⟨⟨(R u54 Z1086 54),Z6232,(R u54 Z1086 54),(R u54 Z1086 54)⟩,(R (R Z2449 u79 79) u103 103),(R u69 Z4096 69),(R Z5367 u114 114)⟩,⟨⟨Z1557,Z6682,Z1557,Z1557⟩,(R (R (R Z2770 u85 85) u101 101) u118 118),(R u69 Z4432 69),(R Z5504 u124 124)⟩⟩,⟨⟨⟨Z503,(R (R Z5670 u100 100) u124 124),Z503,Z503⟩,⟨(R u7 Z1981 7),Z7199,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3326,(R Z4874 u124 124)⟩,⟨⟨(R u7 Z725 7),(R Z5853 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,Z2254,Z3789,(R Z5279 u114 114)⟩,⟨⟨(R u57 Z1248 57),(R Z6328 u101 101),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2505 u128 128),(R u69 Z4228 69),(R Z5404 u114 114)⟩,⟨⟨Z1606,Z6760,Z1606,Z1606⟩,Z2840,(R (R u69 Z4512 69) u100 100),Z5551⟩⟩,⟨⟨⟨Z555,(R (R Z5695 u100 100) u114 114),Z555,Z555⟩,⟨Z2055,(R (R Z7364 u77 77) u101 101),Z2055,Z2055⟩,Z3428,(R Z4979 u100 100)⟩,⟨⟨(R (R Z809 u72 72) u79 79),(R Z5984 u85 85),(R (R Z809 u72 72) u79 79),(R (R Z809 u72 72) u79 79)⟩,(R (R Z2293 u100 100) u124 124),Z3868,Z5314⟩,⟨⟨Z1367,Z6440,Z1367,Z1367⟩,Z2632,(R (R u69 Z4292 69) u114 114),Z5433⟩,⟨⟨Z1779,Z6859,Z1779,Z1779⟩,(R u121 Z2950 121),(R u69 Z4632 69),(R Z5582 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5614,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1831,(R (R Z6928 u70 70) u77 77),Z1831,Z1831⟩,(R u57 Z3022 57),(R (R u69 Z4732 69) u124 124)⟩,⟨⟨Z603,(R Z5775 u114 114),Z603,Z603⟩,⟨Z2188,Z7774,Z2188,Z2188⟩,Z3620,(R Z5216 u114 114)⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),(R Z6108 u77 77),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,Z2402,(R (R u69 Z4028 69) u114 114),Z5345⟩,⟨⟨Z1447,Z6636,Z1447,Z1447⟩,Z2677,(R u69 Z4380 69),(R Z5471 u124 124)⟩⟩,⟨⟨⟨Z447,Z5649,Z447,Z447⟩,⟨Z1924,(R Z7064 u77 77),Z1924,Z1924⟩,(R u126 (R u121 Z3157 121) 126),Z4835⟩,⟨⟨(R (R Z701 u77 77) u94 94),Z5829,(R (R Z701 u77 77) u94 94),(R (R Z701 u77 77) u94 94)⟩,Z2242,Z3735,(R Z5254 u100 100)⟩,⟨⟨(R u7 Z1145 7),(R (R Z6248 u77 77) u85 85),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2453 u79 79) u103 103),(R u69 Z4112 69),Z5375⟩,⟨⟨Z1566,Z6696,Z1566,Z1566⟩,(R u62 (R u54 Z2781 54) 62),(R (R u69 Z4448 69) u114 114),(R Z5509 u100 100)⟩⟩,⟨⟨⟨Z519,(R (R Z5674 u100 100) u114 114),Z519,Z519⟩,⟨(R u7 Z1990 7),Z7267,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3357,(R Z4887 u124 124)⟩,⟨⟨Z774,(R (R Z5860 u114 114) u124 124),Z774,Z774⟩,Z2258,Z3835,(R Z5296 u124 124)⟩,⟨⟨Z1288,Z6344,Z1288,Z1288⟩,(R u57 Z2518 57),(R u69 Z4244 69),Z5412⟩,⟨⟨(R u1 Z1678 1),(R Z6775 u77 77),(R u1 Z1678 1),(R u1 Z1678 1)⟩,Z2862,(R u69 Z4544 69),Z5561⟩⟩,⟨⟨⟨(R u28 Z563 28),(R (R Z5705 u100 100) u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R Z7384 u77 77) u101 101),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,Z3469,(R Z5027 u124 124)⟩,⟨⟨Z882,Z6012,Z882,Z882⟩,(R (R Z2320 u46 46) u61 61),Z3882,Z5318⟩,⟨⟨(R Z1389 u92 92),(R Z6468 u85 85),(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2645,(R (R u69 Z4308 69) u124 124),(R Z5437 u114 114)⟩,⟨⟨Z1791,Z6867,Z1791,Z1791⟩,(R u121 Z2954 121),(R u69 Z4648 69),(R Z5587 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5592 u100 100) u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1820,(R (R Z6889 u70 70) u85 85),Z1820,Z1820⟩,(R u121 Z2959 121),(R u69 Z4672 69)⟩,⟨⟨Z574,(R Z5736 u124 124),Z574,Z574⟩,⟨(R u121 Z2112 121),(R (R Z7572 u85 85) u101 101),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3505,(R Z5054 u124 124)⟩,⟨⟨(R Z942 u20 20),(R Z6032 u70 70),(R Z942 u20 20),(R Z942 u20 20)⟩,(R u126 Z2377 126),(R u69 Z3922 69),Z5324⟩,⟨⟨(R u28 Z1395 28),(R Z6488 u85 85),(R u28 Z1395 28),(R u28 Z1395 28)⟩,Z2661,(R u69 Z4332 69),Z5442⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5623 u124 124),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1836,(R (R Z6978 u70 70) u85 85),Z1836,Z1836⟩,(R u57 Z3034 57),Z4796⟩,⟨⟨(R Z621 u5 5),(R Z5800 u124 124),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z2213,Z7801,Z2213,Z2213⟩,Z3658,(R Z5235 u100 100)⟩,⟨⟨(R Z1044 u5 5),(R Z6188 u85 85),(R Z1044 u5 5),(R Z1044 u5 5)⟩,Z2413,(R u69 Z4060 69),Z5351⟩,⟨⟨(R (R Z1495 u85 85) u94 94),Z6652,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,(R (R (R Z2713 u100 100) u114 114) u124 124),(R u69 Z4404 69),Z5487⟩⟩,⟨⟨⟨Z482,(R Z5659 u100 100),Z482,Z482⟩,⟨(R u54 Z1934 54),(R Z7114 u85 85),(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z3231,(R Z4842 u100 100)⟩,⟨⟨(R u7 Z710 7),Z5836,(R u7 Z710 7),(R u7 Z710 7)⟩,Z2247,Z3756,Z5264⟩,⟨⟨(R u88 (R u84 Z1221 84) 88),(R Z6284 u77 77),(R u88 (R u84 Z1221 84) 88),(R u88 (R u84 Z1221 84) 88)⟩,(R (R Z2478 u46 46) u64 64),(R u69 Z4200 69),Z5387⟩,⟨⟨Z1586,Z6731,Z1586,Z1586⟩,(R u62 (R u54 Z2790 54) 62),(R (R u69 Z4472 69) u100 100),(R Z5527 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z545 u67 67) u73 73) u79 79),(R Z5683 u100 100),(R (R (R Z545 u67 67) u73 73) u79 79),(R (R (R Z545 u67 67) u73 73) u79 79)⟩,⟨Z2030,(R Z7298 u77 77),Z2030,Z2030⟩,Z3384,Z4937⟩,⟨⟨Z797,(R Z5871 u124 124),Z797,Z797⟩,Z2269,Z3858,(R Z5302 u114 114)⟩,⟨⟨(R Z1339 u94 94),Z6396,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u54 Z2566 54),(R u69 Z4264 69),Z5423⟩,⟨⟨Z1729,Z6789,Z1729,Z1729⟩,Z2878,(R u69 Z4572 69),(R Z5573 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5597 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1824,(R Z6909 u70 70),Z1824,Z1824⟩,(R u121 Z2963 121),(R (R (R u69 Z4688 69) u114 114) u124 124)⟩,⟨⟨Z581,(R Z5750 u124 124),Z581,Z581⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7665 u85 85),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3585,Z5197⟩,⟨⟨(R u88 (R u84 Z997 84) 88),(R Z6068 u70 70),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,(R u126 Z2386 126),(R u69 Z3992 69),Z5336⟩,⟨⟨(R u28 Z1401 28),Z6584,(R u28 Z1401 28),(R u28 Z1401 28)⟩,Z2665,(R u69 Z4352 69),(R Z5446 u100 100)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z5639 u114 114),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1879,(R Z7031 u70 70),Z1879,Z1879⟩,(R u121 Z3058 121),(R Z4801 u100 100)⟩,⟨⟨Z654,Z5810,Z654,Z654⟩,⟨Z2224,Z7823,Z2224,Z2224⟩,Z3707,(R Z5245 u124 124)⟩,⟨⟨Z1076,Z6216,Z1076,Z1076⟩,Z2430,(R (R u69 Z4076 69) u100 100),(R Z5360 u100 100)⟩,⟨⟨Z1554,(R Z6668 u101 101),Z1554,Z1554⟩,Z2735,(R u69 Z4420 69),(R (R Z5497 u114 114) u124 124)⟩⟩,⟨⟨⟨(R (R Z490 u66 66) u73 73),(R Z5665 u100 100),(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,⟨(R (R (R Z1974 u70 70) u101 101) u118 118),(R Z7185 u77 77),(R (R (R Z1974 u70 70) u101 101) u118 118),(R (R (R Z1974 u70 70) u101 101) u118 118)⟩,(R Z3258 u128 128),(R Z4866 u124 124)⟩,⟨⟨(R u7 Z720 7),(R Z5848 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,Z2251,Z3762,(R Z5271 u114 114)⟩,⟨⟨Z1235,(R Z6304 u85 85),Z1235,Z1235⟩,(R Z2501 u128 128),(R u69 Z4216 69),(R Z5395 u124 124)⟩,⟨⟨(R (R Z1603 u79 79) u87 87),Z6756,(R (R Z1603 u79 79) u87 87),(R (R Z1603 u79 79) u87 87)⟩,Z2830,(R (R (R u69 Z4492 69) u100 100) u114 114),(R Z5536 u114 114)⟩⟩,⟨⟨⟨(R u28 Z552 28),(R (R Z5691 u100 100) u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z2047,(R Z7328 u77 77),Z2047,Z2047⟩,Z3422,(R Z4964 u124 124)⟩,⟨⟨(R (R Z806 u72 72) u79 79),(R Z5968 u77 77),(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,(R (R Z2289 u100 100) u124 124),Z3862,(R Z5308 u124 124)⟩,⟨⟨(R u28 Z1347 28),(R Z6428 u101 101),(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2619,(R u69 Z4280 69),(R Z5429 u124 124)⟩,⟨⟨(R (R (R (R Z1762 u66 66) u97 97) u100 100) u114 114),Z6851,(R (R (R (R Z1762 u66 66) u97 97) u100 100) u114 114),(R (R (R (R Z1762 u66 66) u97 97) u100 100) u114 114)⟩,(R u88 Z2914 88),(R (R u69 Z4600 69) u114 114),Z5578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z5606 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1828,(R (R (R Z6920 u70 70) u77 77) u85 85),Z1828,Z1828⟩,(R u57 Z3019 57),(R u69 Z4712 69)⟩,⟨⟨(R Z597 u92 92),(R Z5768 u114 114),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z2185,(R Z7683 u85 85),Z2185,Z2185⟩,Z3593,(R Z5206 u124 124)⟩,⟨⟨(R u88 (R u84 Z1008 84) 88),(R Z6092 u70 70),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,(R u126 Z2393 126),(R u69 Z4008 69),Z5342⟩,⟨⟨(R u28 Z1410 28),Z6600,(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2669,(R u69 Z4368 69),(R (R Z5452 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z5645 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1894 u5 5),(R (R Z7056 u77 77) u85 85),(R Z1894 u5 5),(R Z1894 u5 5)⟩,(R u126 (R u121 Z3151 121) 126),Z4813⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5822,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z2238,Z7844,Z2238,Z2238⟩,Z3716,(R Z5250 u100 100)⟩,⟨⟨(R (R (R (R Z1127 u70 70) u85 85) u94 94) u118 118),(R Z6236 u77 77),(R (R (R (R Z1127 u70 70) u85 85) u94 94) u118 118),(R (R (R (R Z1127 u70 70) u85 85) u94 94) u118 118)⟩,(R Z2450 u79 79),(R (R u69 Z4100 69) u114 114),Z5370⟩,⟨⟨Z1560,Z6684,Z1560,Z1560⟩,(R u62 (R u54 Z2774 54) 62),(R u69 Z4436 69),Z5505⟩⟩,⟨⟨⟨Z514,(R Z5671 u100 100),Z514,Z514⟩,⟨(R u7 Z1984 7),(R (R Z7232 u85 85) u101 101),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3351,Z4875⟩,⟨⟨Z758,(R (R Z5855 u114 114) u124 124),Z758,Z758⟩,Z2255,Z3823,Z5281⟩,⟨⟨(R u121 Z1265 121),Z6332,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R Z2506 u128 128),(R (R u69 Z4232 69) u114 114),(R Z5405 u114 114)⟩,⟨⟨(R u88 Z1640 88),Z6761,(R u88 Z1640 88),(R u88 Z1640 88)⟩,Z2852,(R u69 Z4524 69),(R Z5553 u114 114)⟩⟩,⟨⟨⟨(R u28 Z556 28),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z2070,(R Z7366 u77 77),Z2070,Z2070⟩,Z3443,Z4988⟩,⟨⟨(R u1 Z814 1),Z5996,(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z2294 u100 100) u124 124),Z3875,(R Z5315 u100 100)⟩,⟨⟨Z1379,Z6444,Z1379,Z1379⟩,Z2634,(R u69 Z4296 69),Z5434⟩,⟨⟨Z1787,Z6861,Z1787,Z1787⟩,(R u121 Z2951 121),(R u69 Z4636 69),Z5583⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z5615 u124 124),Z141,Z141⟩,⟨Z1832,(R (R Z6934 u70 70) u85 85),Z1832,Z1832⟩,(R u57 Z3029 57),(R Z4782 u124 124)⟩,⟨⟨Z609,(R (R Z5777 u114 114) u124 124),Z609,Z609⟩,⟨Z2189,Z7777,Z2189,Z2189⟩,Z3642,Z5218⟩,⟨⟨Z1025,Z6112,Z1025,Z1025⟩,Z2403,(R u69 Z4040 69),(R Z5346 u114 114)⟩,⟨⟨Z1459,Z6640,Z1459,Z1459⟩,Z2678,(R u69 Z4384 69),(R Z5479 u124 124)⟩⟩,⟨⟨⟨Z458,(R Z5650 u124 124),Z458,Z458⟩,⟨Z1925,(R Z7070 u85 85),Z1925,Z1925⟩,(R u126 Z3198 126),(R Z4836 u124 124)⟩,⟨⟨(R (R (R Z702 u70 70) u77 77) u94 94),Z5831,(R (R (R Z702 u70 70) u77 77) u94 94),(R (R (R Z702 u70 70) u77 77) u94 94)⟩,Z2243,Z3737,(R Z5255 u100 100)⟩,⟨⟨(R u7 Z1146 7),(R Z6260 u77 77),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2454,(R (R u69 Z4116 69) u124 124),Z5379⟩,⟨⟨Z1568,Z6700,Z1568,Z1568⟩,(R u62 (R u54 Z2783 54) 62),(R u69 Z4452 69),Z5517⟩⟩,⟨⟨⟨Z529,(R (R Z5678 u100 100) u124 124),Z529,Z529⟩,⟨(R u7 Z1992 7),Z7273,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3372,Z4888⟩,⟨⟨Z779,Z5865,Z779,Z779⟩,Z2259,Z3837,(R Z5298 u114 114)⟩,⟨⟨(R (R Z1313 u30 30) u58 58),Z6348,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2530,(R (R u69 Z4248 69) u124 124),Z5414⟩,⟨⟨Z1712,Z6784,Z1712,Z1712⟩,(R Z2873 u87 87),(R (R u69 Z4548 69) u124 124),Z5562⟩⟩,⟨⟨⟨Z564,(R Z5715 u124 124),Z564,Z564⟩,⟨Z2083,(R Z7392 u77 77),Z2083,Z2083⟩,Z3471,Z5047⟩,⟨⟨(R u84 Z901 84),Z6016,(R u84 Z901 84),(R u84 Z901 84)⟩,(R Z2342 u101 101),Z3883,Z5319⟩,⟨⟨(R Z1390 u92 92),(R (R Z6472 u85 85) u101 101),(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2646,(R u69 Z4316 69),Z5438⟩,⟨⟨(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z6874,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103)⟩,(R u121 Z2955 121),(R (R u69 Z4652 69) u114 114),(R Z5588 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5594 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1821,(R Z6892 u70 70),Z1821,Z1821⟩,(R u121 Z2960 121),(R (R u69 Z4676 69) u114 114)⟩,⟨⟨Z576,(R Z5739 u114 114),Z576,Z576⟩,⟨(R u121 Z2115 121),Z7610,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3519,(R Z5056 u124 124)⟩,⟨⟨Z943,(R (R Z6040 u70 70) u77 77),Z943,Z943⟩,(R u126 Z2380 126),(R u69 Z3976 69),(R Z5325 u124 124)⟩,⟨⟨(R u28 Z1397 28),(R Z6492 u85 85),(R u28 Z1397 28),(R u28 Z1397 28)⟩,Z2662,(R u69 Z4340 69),(R Z5443 u100 100)⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R Z5630 u124 124),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z1837,(R (R Z7003 u70 70) u101 101),Z1837,Z1837⟩,(R u121 Z3055 121),(R Z4797 u124 124)⟩,⟨⟨(R Z625 u5 5),(R Z5802 u114 114),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z2215,Z7808,Z2215,Z2215⟩,Z3663,Z5236⟩,⟨⟨(R Z1046 u5 5),Z6200,(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z2417,(R u69 Z4064 69),(R Z5353 u100 100)⟩,⟨⟨(R (R (R Z1497 u77 77) u85 85) u94 94),(R Z6656 u101 101),(R (R (R Z1497 u77 77) u85 85) u94 94),(R (R (R Z1497 u77 77) u85 85) u94 94)⟩,(R u54 Z2723 54),(R u69 Z4408 69),(R Z5492 u124 124)⟩⟩,⟨⟨⟨Z485,(R Z5660 u100 100),Z485,Z485⟩,⟨Z1937,(R Z7139 u101 101),Z1937,Z1937⟩,(R (R Z3232 u61 61) u64 64),(R (R Z4847 u100 100) u124 124)⟩,⟨⟨(R u7 Z714 7),(R Z5839 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,Z2248,Z3758,Z5265⟩,⟨⟨(R u88 Z1223 88),(R Z6288 u77 77),(R u88 Z1223 88),(R u88 Z1223 88)⟩,(R (R Z2480 u46 46) u64 64),(R u69 Z4204 69),(R Z5388 u124 124)⟩,⟨⟨Z1592,Z6733,Z1592,Z1592⟩,(R u62 (R u54 Z2792 54) 62),(R (R u69 Z4476 69) u100 100),(R Z5528 u100 100)⟩⟩,⟨⟨⟨Z546,(R Z5686 u100 100),Z546,Z546⟩,⟨Z2041,(R (R Z7301 u77 77) u101 101),Z2041,Z2041⟩,Z3385,Z4949⟩,⟨⟨Z800,(R Z5872 u124 124),Z800,Z800⟩,Z2272,Z3859,Z5303⟩,⟨⟨(R (R Z1340 u92 92) u94 94),(R Z6404 u85 85),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R u54 Z2572 54),(R (R u69 Z4268 69) u100 100),Z5424⟩,⟨⟨(R (R (R Z1759 u97 97) u100 100) u114 114),Z6790,(R (R (R Z1759 u97 97) u100 100) u114 114),(R (R (R Z1759 u97 97) u100 100) u114 114)⟩,(R u54 Z2890 54),(R u69 Z4576 69),(R Z5574 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5598,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1825,(R (R Z6911 u70 70) u101 101),Z1825,Z1825⟩,(R u121 Z2964 121),(R (R u69 Z4692 69) u114 114)⟩,⟨⟨(R Z593 u92 92),(R Z5752 u124 124),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7669 u85 85),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3586,(R Z5202 u114 114)⟩,⟨⟨(R u84 Z1000 84),(R Z6076 u70 70),(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u126 Z2388 126),(R u69 Z3996 69),(R Z5338 u124 124)⟩,⟨⟨(R u28 Z1404 28),Z6588,(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2666,(R u69 Z4356 69),(R Z5447 u100 100)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5640 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1885,(R Z7032 u70 70),Z1885,Z1885⟩,(R u121 Z3059 121),(R Z4807 u114 114)⟩,⟨⟨Z657,(R Z5814 u124 124),Z657,Z657⟩,⟨Z2225,Z7825,Z2225,Z2225⟩,Z3708,(R Z5247 u100 100)⟩,⟨⟨Z1082,Z6220,Z1082,Z1082⟩,Z2433,(R u69 Z4084 69),(R (R Z5361 u100 100) u124 124)⟩,⟨⟨Z1555,(R Z6672 u101 101),Z1555,Z1555⟩,(R (R Z2766 u101 101) u118 118),(R (R u69 Z4424 69) u100 100),(R Z5501 u124 124)⟩⟩,⟨⟨⟨(R (R Z491 u66 66) u73 73),(R (R Z5666 u100 100) u114 114),(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨(R (R (R Z1975 u70 70) u101 101) u118 118),Z7193,(R (R (R Z1975 u70 70) u101 101) u118 118),(R (R (R Z1975 u70 70) u101 101) u118 118)⟩,(R Z3260 u128 128),Z4868⟩,⟨⟨(R u7 Z722 7),(R Z5850 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,Z2252,Z3763,Z5273⟩,⟨⟨(R u57 Z1239 57),Z6316,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2503 u128 128),(R u69 Z4220 69),Z5400⟩,⟨⟨(R (R Z1604 u79 79) u87 87),Z6757,(R (R Z1604 u79 79) u87 87),(R (R Z1604 u79 79) u87 87)⟩,Z2836,(R (R u69 Z4504 69) u100 100),Z5539⟩⟩,⟨⟨⟨Z553,(R Z5692 u100 100),Z553,Z553⟩,⟨Z2052,(R (R Z7334 u77 77) u85 85),Z2052,Z2052⟩,Z3425,Z4975⟩,⟨⟨(R Z807 u79 79),Z5972,(R Z807 u79 79),(R Z807 u79 79)⟩,(R Z2291 u124 124),Z3863,Z5309⟩,⟨⟨(R u28 Z1349 28),Z6432,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2620,(R u69 Z4284 69),(R Z5431 u100 100)⟩,⟨⟨Z1765,Z6856,Z1765,Z1765⟩,(R u57 Z2947 57),(R u69 Z4624 69),Z5580⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5608,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1829,(R (R Z6923 u70 70) u77 77),Z1829,Z1829⟩,(R u57 Z3020 57),(R (R u69 Z4716 69) u124 124)⟩,⟨⟨(R Z598 u92 92),Z5770,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z2186,Z7769,Z2186,Z2186⟩,Z3595,Z5209⟩,⟨⟨(R u88 (R u84 Z1009 84) 88),(R Z6096 u70 70),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,(R u126 Z2394 126),(R u69 Z4020 69),Z5343⟩,⟨⟨(R u28 Z1413 28),Z6622,(R u28 Z1413 28),(R u28 Z1413 28)⟩,Z2671,(R u69 Z4372 69),(R Z5453 u100 100)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5647,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1895 u5 5),(R Z7059 u77 77),(R Z1895 u5 5),(R Z1895 u5 5)⟩,(R u126 (R u121 Z3155 121) 126),Z4825⟩,⟨⟨Z691,(R (R Z5826 u114 114) u124 124),Z691,Z691⟩,⟨Z2239,Z7849,Z2239,Z2239⟩,Z3718,(R Z5251 u100 100)⟩,⟨⟨(R u7 Z1141 7),(R Z6240 u77 77),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2451 u79 79) u103 103),(R u69 Z4104 69),(R Z5371 u124 124)⟩,⟨⟨Z1564,Z6688,Z1564,Z1564⟩,(R u62 (R u54 Z2777 54) 62),(R u69 Z4440 69),(R Z5506 u124 124)⟩⟩,⟨⟨⟨Z515,(R Z5672 u100 100),Z515,Z515⟩,⟨(R u7 Z1986 7),Z7265,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3353,Z4876⟩,⟨⟨Z771,(R (R Z5858 u114 114) u124 124),Z771,Z771⟩,Z2256,Z3830,(R Z5290 u124 124)⟩,⟨⟨(R u121 Z1268 121),Z6336,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2507,(R u69 Z4236 69),(R (R Z5406 u114 114) u124 124)⟩,⟨⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z6764 u77 77),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,Z2853,(R u69 Z4528 69),(R Z5557 u124 124)⟩⟩,⟨⟨⟨(R u28 Z558 28),(R Z5699 u100 100),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z7375 u77 77),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,Z3445,(R Z4989 u124 124)⟩,⟨⟨(R u1 Z823 1),Z6004,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2310,Z3880,Z5316⟩,⟨⟨Z1384,Z6448,Z1384,Z1384⟩,Z2637,(R u69 Z4300 69),Z5435⟩,⟨⟨Z1788,Z6864,Z1788,Z1788⟩,(R u121 Z2952 121),(R u69 Z4640 69),(R Z5584 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R Z162 u20 20),Z5618,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1833,(R Z6937 u70 70),Z1833,Z1833⟩,(R u57 Z3030 57),Z4784⟩,⟨⟨Z615,(R Z5784 u124 124),Z615,Z615⟩,⟨Z2207,(R Z7783 u101 101),Z2207,Z2207⟩,Z3645,Z5219⟩,⟨⟨Z1027,(R Z6172 u77 77),Z1027,Z1027⟩,Z2404,(R (R u69 Z4044 69) u124 124),Z5347⟩,⟨⟨Z1461,Z6644,Z1461,Z1461⟩,Z2680,(R u69 Z4392 69),(R Z5482 u114 114)⟩⟩,⟨⟨⟨Z459,Z5651,Z459,Z459⟩,⟨(R u54 Z1927 54),Z7073,(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R u126 Z3205 126),Z4837⟩,⟨⟨(R (R (R Z703 u70 70) u77 77) u94 94),Z5832,(R (R (R Z703 u70 70) u77 77) u94 94),(R (R (R Z703 u70 70) u77 77) u94 94)⟩,Z2244,Z3739,(R (R Z5256 u100 100) u124 124)⟩,⟨⟨(R u7 Z1148 7),(R Z6268 u77 77),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2463,(R u69 Z4120 69),(R Z5380 u124 124)⟩,⟨⟨Z1569,Z6704,Z1569,Z1569⟩,(R u62 (R u54 Z2786 54) 62),(R u69 Z4456 69),(R Z5519 u124 124)⟩⟩,⟨⟨⟨(R (R (R Z540 u67 67) u73 73) u79 79),(R Z5679 u100 100),(R (R (R Z540 u67 67) u73 73) u79 79),(R (R (R Z540 u67 67) u73 73) u79 79)⟩,⟨(R u7 Z1993 7),(R Z7278 u101 101),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3373,(R (R Z4892 u114 114) u124 124)⟩,⟨⟨Z780,(R Z5866 u124 124),Z780,Z780⟩,Z2260,Z3839,(R Z5299 u114 114)⟩,⟨⟨Z1322,(R Z6356 u85 85),Z1322,Z1322⟩,(R u121 Z2544 121),(R u69 Z4252 69),(R Z5415 u124 124)⟩,⟨⟨Z1723,Z6785,Z1723,Z1723⟩,(R (R Z2875 u87 87) u103 103),(R u69 Z4552 69),Z5565⟩⟩,⟨⟨⟨(R u28 Z565 28),(R Z5723 u124 124),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u57 Z2086 57),(R Z7394 u77 77),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3500,Z5051⟩,⟨⟨(R (R (R Z915 u66 66) u81 81) u114 114),Z6020,(R (R (R Z915 u66 66) u81 81) u114 114),(R (R (R Z915 u66 66) u81 81) u114 114)⟩,(R (R Z2345 u77 77) u101 101),Z3885,Z5320⟩,⟨⟨(R Z1391 u92 92),(R Z6476 u85 85),(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2647,(R u69 Z4320 69),Z5439⟩,⟨⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z6876,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103)⟩,(R u121 Z2956 121),(R u69 Z4656 69),(R Z5589 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16323 ok16323)
