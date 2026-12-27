import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s17736 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8264952085320225423400) (lf 155653) (lf 155653)) (node (lf 3288670245) (lf 8053882964) (lf 3288670245) (lf 3288670245)) (lf 14027448523) (lf 3522861)) (node (node (lf 1155085) (lf 8264961099116549947444) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 1103472078725873686) (lf 11879702695) (lf 11879702695)) (lf 794701) (lf 3187075)) (node (node (lf 46732801187861) (lf 12214632502) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421737) (lf 1103492972534120516) (lf 3691421737) (lf 3691421737)) (lf 57731273498665) (lf 105562176651328)) (node (node (lf 1302685) (lf 126457528238156) (lf 1302685) (lf 1302685)) (node (lf 14161633475) (lf 7969786163542802956324) (lf 14161633475) (lf 14161633475)) (lf 8523817079) (lf 8486340029205837201436))) (node (node (node (lf 1335443) (lf 112161460944936) (lf 1335443) (lf 1335443)) (node (lf 128104984289417) (lf 8634112172065223917654) (lf 128104984289417) (lf 128104984289417)) (lf 132506252353681) (lf 3227973)) (node (node (lf 647185) (lf 12080283700) (lf 647185) (lf 647185)) (node (lf 106114751766697) (lf 1103500666297057306) (lf 106114751766697) (lf 106114751766697)) (lf 14967038159) (lf 918820095219302428)) (node (node (lf 12282159251) (lf 9371999931821271629878) (lf 12282159251) (lf 12282159251)) (node (lf 102816351084699) (lf 1103503968455868496) (lf 102816351084699) (lf 102816351084699)) (lf 129758144512202) (lf 123154631229524)) (node (node (lf 2886000675) (lf 139652339056726) (lf 2886000675) (lf 2886000675)) (node (lf 12027736550504384708614) (lf 7969930285327948841008) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1693419988264484952) (lf 123155772080156))) (node (node (node (lf 11074084997) (lf 92367030485032) (lf 11074084997) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 1103466580228128776) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 5704818709) (lf 3490135)) (node (node (lf 1695919) (lf 98962758074420) (lf 1695919) (lf 1695919)) (node (lf 12550840499) (lf 1103478676869480486) (lf 12550840499) (lf 12550840499)) (lf 7181492323) (lf 918826692289069096)) (node (node (lf 118757323341960) (lf 126456722931776) (lf 118757323341960) (lf 118757323341960)) (node (lf 140200686117047) (lf 8560027917512914272268) (lf 140200686117047) (lf 140200686117047)) (lf 110621361578709332299202606) (lf 123154631426144)) (node (node (lf 99517413499043) (lf 15704457322) (lf 99517413499043) (lf 99517413499043)) (lf 13758980291) (lf 3350935) (lf 1035913683047972892))) (node (node (node (lf 1630343) (lf 918828887621337132) (lf 1630343) (lf 1630343)) (node (lf 792728653582860428) (lf 1103475376589717516) (lf 792728653582860428) (lf 792728653582860428)) (lf 9076798001593970114710) (lf 3285391)) (node (node (lf 1450129) (lf 1080962874132430900) (lf 1450129) (lf 1450129)) (node (lf 1499191) (lf 1103509463463952426) (lf 1499191) (lf 1499191)) (lf 61029808136231) (lf 963869285632622644)) (node (node (lf 1302559) (lf 8265105220901695832128) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 7010456384819777716246) (lf 1581121) (lf 1581121)) (lf 811091) (lf 774704905868115996)) (node (node (lf 100617059377319) (lf 9371981929517390020684) (lf 100617059377319) (lf 100617059377319)) (lf 114912724033677) (lf 3195157) (lf 8634112140179386712092)))) (node (node (node (node (lf 548899) (lf 9371756729744811786280) (lf 548899) (lf 548899)) (node (lf 3288670217) (lf 126451891093588) (lf 3288670217) (lf 3288670217)) (lf 14966972619) (lf 3309873)) (node (node (lf 112710479126669) (lf 837768492375031860) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226791) (lf 1103486372377247766) (lf 12819226791) (lf 12819226791)) (lf 630813) (lf 3383707)) (node (node (lf 10537312403) (lf 963870381587464246) (lf 10537312403) (lf 10537312403)) (node (lf 8120623145) (lf 1103509465208782916) (lf 8120623145) (lf 8120623145)) (lf 62129454227497) (lf 1053947875249963072)) (node (node (lf 1286289) (lf 15033172052) (lf 1286289) (lf 1286289)) (node (lf 55531042086981) (lf 7969903257133114802212) (lf 55531042086981) (lf 55531042086981)) (lf 8523800679) (lf 864776895999770652))) (node (node (node (lf 872488965) (lf 11275108392) (lf 872488965) (lf 872488965)) (node (lf 1044931881915957384) (lf 1080987063388242016) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1080987069898670224) (lf 3260743)) (node (node (lf 1187975) (lf 126455917625396) (lf 1187975) (lf 1187975)) (node (lf 132504104607917) (lf 1103475378200330276) (lf 132504104607917) (lf 132504104607917)) (lf 17114587295) (lf 1008892087766876188)) (node (node (lf 14429905047) (lf 8265006138411358617658) (lf 14429905047) (lf 14429905047)) (node (lf 102816283967642) (lf 134704670818392) (lf 102816283967642) (lf 102816283967642)) (lf 129207784521898) (lf 128652189450324)) (node (node (lf 12013854883) (lf 131956428636256) (lf 12013854883) (lf 12013854883)) (node (lf 127008023044291) (lf 8560289146082511536176) (lf 127008023044291) (lf 127008023044291)) (lf 69826438225983) (lf 10469965852))) (node (node (node (lf 13221601413) (lf 1008898683561574440) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 1103478674856214536) (lf 26941055131685) (lf 26941055131685)) (lf 52232775720983) (lf 3391845)) (node (node (lf 3288473613) (lf 98964100251700) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 1103492970520854566) (lf 12282388643) (lf 12282388643)) (lf 15772442819) (lf 864785695783780396)) (node (node (lf 10671595675) (lf 139650862661696) (lf 10671595675) (lf 10671595675)) (node (lf 105015911309471) (lf 8560081960708442816524) (lf 105015911309471) (lf 105015911309471)) (lf 62129856716849) (lf 756690504942682140)) (node (node (lf 810742502202319010) (lf 17046683768) (lf 810742502202319010) (lf 810742502202319010)) (lf 15772278987) (lf 3227913) (lf 1144000075715477532))) (node (node (node (lf 1188972292462395396) (lf 1035922479140995116) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1062946280693858444) (lf 1103490769752735756) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 66526963769431) (lf 3457393)) (node (node (lf 1543675923) (lf 102266795671606) (lf 1543675923) (lf 1543675923)) (node (lf 4228309015) (lf 1103496269726875696) (lf 4228309015) (lf 4228309015)) (lf 128108608413863) (lf 98965107179572)) (node (node (lf 4228112407) (lf 9371909865326282195008) (lf 4228112407) (lf 4228112407)) (node (lf 12953567408) (lf 8191210135125922136086) (lf 12953567408) (lf 12953567408)) (lf 2007267) (lf 810733700471226396)) (node (node (lf 127005875364007) (lf 1080981565829988436) (lf 127005875364007) (lf 127005875364007)) (lf 1062962225558880396) (lf 3277079) (lf 9371999917527620468764)))) (node (node (node (node (lf 1335429) (lf 837761895305265192) (lf 1335429) (lf 1335429)) (node (lf 92919941079177) (lf 1144042956669141076) (lf 92919941079177) (lf 92919941079177)) (lf 12396716465226540220432) (lf 3178809)) (node (node (lf 112711552835717) (lf 7527136372163099492404) (lf 112711552835717) (lf 112711552835717)) (node (lf 91882494649641645491191848) (lf 1103500666028621846) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (lf 15101321431) (lf 3506559)) (node (node (lf 12147925125) (lf 1080963973643927606) (lf 12147925125) (lf 12147925125)) (node (lf 8120705065) (lf 1103509465343000646) (lf 8120705065) (lf 8120705065)) (lf 16108036326) (lf 15033524320)) (node (node (lf 15101075613) (lf 16107044948) (lf 15101075613) (lf 15101075613)) (node (lf 112163408068740) (lf 972867686848200740) (lf 112163408068740) (lf 112163408068740)) (lf 7986667575) (lf 8486367050803601473564))) (node (node (node (lf 1409392645) (lf 139649252048936) (lf 1409392645) (lf 1409392645)) (node (lf 58827831894059) (lf 1035951067651424352) (lf 58827831894059) (lf 58827831894059)) (lf 1761491) (lf 3195211)) (node (node (lf 1302667) (lf 139650057355316) (lf 1302667) (lf 1302667)) (node (lf 7084346957107568115856) (lf 1103490771363348516) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 53332690018385) (lf 1053928084040663068)) (node (node (lf 1237141) (lf 1035930175722389562) (lf 1237141) (lf 1237141)) (node (lf 69823216705583) (lf 8560081958509419560968) (lf 69823216705583) (lf 69823216705583)) (lf 16175177933) (lf 139647037456468)) (node (node (lf 8338730055520019054755) (lf 16107044964) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035945575865442438) (lf 8560262135479863541828) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1720444884026638398) (lf 8486421093999130017820))) (node (node (node (lf 7231862348606289805445) (lf 8633895976193365557292) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351106279510458404) (lf 1103496267042521096) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 103367511432038939215151126) (lf 3359079)) (node (node (lf 5436219409) (lf 8486466143189543338036) (lf 5436219409) (lf 5436219409)) (node (lf 1482805) (lf 1103509463195516966) (lf 1482805) (lf 1482805)) (lf 1603338648727339044) (lf 94567329103916)) (node (node (lf 12550660251) (lf 963875879145603136) (lf 12550660251) (lf 12550660251)) (node (lf 140200551833775) (lf 8560262104693537964044) (lf 140200551833775) (lf 140200551833775)) (lf 1657386792259289136) (lf 8633832917002489233436)) (node (node (lf 810742502202318980) (lf 1053954470104957004) (lf 810742502202318980) (lf 810742502202318980)) (lf 44535388921925) (lf 3178765) (lf 963856090218020892))) (node (node (node (lf 106507) (lf 1008900882584829996) (lf 106507) (lf 106507)) (node (lf 7449485359) (lf 1103503963892465676) (lf 7449485359) (lf 7449485359)) (lf 14966939803) (lf 3424627)) (node (node (lf 10403094675) (lf 7896071254737473241142) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 134701986463792) (lf 105015642742935) (lf 105015642742935)) (lf 1108013067185963174) (lf 100064618512438)) (node (node (lf 1302679) (lf 1008911877701107776) (lf 1302679) (lf 1302679)) (node (lf 5033746499) (lf 8560289131788860375062) (lf 5033746499) (lf 5033746499)) (lf 2023635) (lf 7527091322972686172188)) (node (node (lf 1384489) (lf 1035951066443415636) (lf 1384489) (lf 1384489)) (lf 5436465223) (lf 3178789) (lf 6715389554328785485864)))) (node (node (node (node (lf 1597575) (lf 7896071247040891846696) (lf 1597575) (lf 1597575)) (node (lf 128104447402121) (lf 1008923970986836054) (lf 128104447402121) (lf 128104447402121)) (lf 132506252353743) (lf 3350935)) (node (node (lf 7527046280383705464964) (lf 864790091213045812) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751783085) (lf 1103472078994309146) (lf 106114751783085) (lf 106114751783085)) (lf 140202833862871) (lf 837755301926486044)) (node (node (lf 10256777031044682629126) (lf 1008906378800791606) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1414164371814629418) (lf 1103503968053215306) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1630363545429098570) (lf 1138808)) (node (node (lf 1008911880251736208) (lf 14362116182) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 13691822212) (lf 8560081977201117233194) (lf 13691822212) (lf 13691822212)) (lf 16577781975) (lf 9371810766343270563868))) (node (node (node (lf 4630683653) (lf 92365688307752) (lf 4630683653) (lf 4630683653)) (node (lf 129204361732267) (lf 1144040757646000230) (lf 129204361732267) (lf 129204361732267)) (lf 1728659) (lf 3342673)) (node (node (lf 1433735) (lf 8855355988668131672116) (lf 1433735) (lf 1433735)) (node (lf 1466419) (lf 1103503965503078436) (lf 1466419) (lf 1466419)) (lf 123709958062288) (lf 1144000076588236828)) (node (node (lf 1220745) (lf 12885590080) (lf 1220745) (lf 1220745)) (node (lf 106115691405471) (lf 7969669056758351577100) (lf 106115691405471) (lf 106115691405471)) (lf 69826572574827) (lf 117656804851798)) (node (node (lf 55528894341157) (lf 131956831289446) (lf 55528894341157) (lf 55528894341157)) (node (lf 12175328513094859710474) (lf 972891876104011856) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 140204243140798) (lf 9371864809538799108124))) (node (node (node (lf 581639) (lf 864785692092792876) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 134699302109192) (lf 97318390292621) (lf 97318390292621)) (lf 122609976533143) (lf 3441003)) (node (node (lf 14026940557) (lf 1008905279289163828) (lf 14026940557) (lf 14026940557)) (node (lf 134152566751396) (lf 1103489672254357546) (lf 134152566751396) (lf 134152566751396)) (lf 1892455) (lf 12080701492)) (node (node (lf 15944730714125) (lf 1053947873035190336) (lf 15944730714125) (lf 15944730714125)) (node (lf 9371810785588751548574) (lf 8560081965106489327636) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 132506990739632) (lf 7084324429206577840156)) (node (node (lf 88859811120682653817520134) (lf 8265105227498765598796) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 5167947789) (lf 3162383) (lf 1035913683048103964))) (node (node (node (lf 1155211) (lf 100067638165556) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 1103490770289606676) (lf 4228243495) (lf 4228243495)) (lf 14899822746) (lf 3424633)) (node (node (lf 12013756563) (lf 112162400469046) (lf 12013756563) (lf 12013756563)) (node (lf 1107986125593821334) (lf 1103500668712976446) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1108012517094375590) (lf 102263910203450)) (node (node (lf 12819095707) (lf 13690896460) (lf 12819095707) (lf 12819095707)) (node (lf 15235326147) (lf 7969930273233320935450) (lf 15235326147) (lf 15235326147)) (lf 1728691) (lf 9371765730346996776988)) (node (node (lf 26940786663433) (lf 1144037459110920276) (lf 26940786663433) (lf 26940786663433)) (lf 7449731147) (lf 3309863) (lf 98967321215016))))) (node (node (node (node (node (lf 286725) (lf 810740298614734888) (lf 286725) (lf 286725)) (node (lf 2751766537) (lf 139646433263700) (lf 2751766537) (lf 2751766537)) (lf 14027448519) (lf 3178801)) (node (node (lf 80999653353768227677749252) (lf 819754094939258932) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 1103473178237517846) (lf 12819243183) (lf 12819243183)) (lf 794653) (lf 3219847)) (node (node (lf 46732801122309) (lf 131953610063926) (lf 46732801122309) (lf 46732801122309)) (node (lf 8120623157) (lf 1103496271069052996) (lf 8120623157) (lf 8120623157)) (lf 66528037642343) (lf 105562445086784)) (node (node (lf 1581215) (lf 131955086458956) (lf 1581215) (lf 1581215)) (node (lf 15235375299) (lf 8560081973902582349860) (lf 15235375299) (lf 15235375299)) (lf 8121147495) (lf 9371783744745506291740))) (node (node (node (lf 1597587) (lf 11274977320) (lf 1597587) (lf 1597587)) (node (lf 792726454291169416) (lf 9371981935014948159574) (lf 792726454291169416) (lf 792726454291169416)) (lf 1080987069898670284) (lf 3162439)) (node (node (lf 385055) (lf 117659824472116) (lf 385055) (lf 385055)) (node (lf 97318390276241) (lf 1103509462390210586) (lf 97318390276241) (lf 97318390276241)) (lf 17114587351) (lf 85770967351324)) (node (node (lf 14429642899) (lf 1080963974181027894) (lf 14429642899) (lf 14429642899)) (node (lf 104466155454634) (lf 1103509466014089296) (lf 104466155454634) (lf 104466155454634)) (lf 129758144512170) (lf 9060515924)) (node (node (lf 11208532131) (lf 15033204832) (lf 11208532131) (lf 11208532131)) (node (lf 12027736550504854511622) (lf 8560226095687728234544) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 2007277) (lf 10469802012))) (node (node (node (lf 13221568645) (lf 1144006672785244200) (lf 13221568645) (lf 13221568645)) (node (lf 8633913990596238000266) (lf 1103472077786349576) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 12544182333624451366932) (lf 3318163)) (node (node (lf 7600842271574581133446) (lf 1035926877187506228) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12148170915) (lf 1103486373450989606) (lf 12148170915) (lf 12148170915)) (lf 15772475619) (lf 92368305553448)) (node (node (lf 1269787) (lf 128655746220096) (lf 1269787) (lf 1269787)) (node (lf 140200686117039) (lf 7969759128750899150860) (lf 140200686117039) (lf 140200686117039)) (lf 1974385) (lf 7084306414808068325404)) (node (node (lf 99517413531813) (lf 139653681234026) (lf 99517413531813) (lf 99517413531813)) (lf 129206375243971) (lf 3482023) (lf 1053928081825890332))) (node (node (node (lf 1122313) (lf 963864884029325356) (lf 1122313) (lf 1122313)) (node (lf 1062946280693907620) (lf 1103478675124649996) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1777753) (lf 3309935)) (node (node (lf 1712273) (lf 1035926878395613236) (lf 1712273) (lf 1712273)) (node (lf 4228309043) (lf 134701583810602) (lf 4228309043) (lf 4228309043)) (lf 108203214782563847118798918) (lf 98965107015732)) (node (node (lf 2080595991) (lf 8486466149786613104704) (lf 2080595991) (lf 2080595991)) (node (lf 4362592305) (lf 8191048005539336503318) (lf 4362592305) (lf 4362592305)) (lf 811059) (lf 9371720694350722990108)) (node (node (lf 127005338443943) (lf 1008923970718318676) (lf 127005338443943) (lf 127005338443943)) (lf 1062963875027697860) (lf 3227925) (lf 1035913684256079900)))) (node (node (node (node (lf 1106053) (lf 7084369471799921393704) (lf 1106053) (lf 1106053)) (node (lf 7046832169) (lf 1144040757645852756) (lf 7046832169) (lf 7046832169)) (lf 14966972615) (lf 3326257)) (node (node (lf 112711552868493) (lf 8264979113515059462196) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 1103489670912180246) (lf 1450033) (lf 1450033)) (lf 1826911) (lf 3408255)) (node (node (lf 12147925139) (lf 1008906378532257846) (lf 12147925139) (lf 12147925139)) (node (lf 4362510377) (lf 134703328641092) (lf 4362510377) (lf 4362510377)) (lf 66527500738601) (lf 105562176946240)) (node (node (lf 1581213) (lf 819284) (lf 1581213) (lf 1581213)) (node (lf 11953868503918561476612) (lf 7969930278730879074340) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 8523800663) (lf 7896071240443822080028))) (node (node (node (lf 1409359877) (lf 126455112319016) (lf 1409359877) (lf 1409359877)) (node (lf 1044931881915941000) (lf 123153356193888) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 1080987069898653840) (lf 3293511)) (node (node (lf 1302673) (lf 128654940913716) (lf 1302673) (lf 1302673)) (node (lf 132503030833297) (lf 1103478676735262756) (lf 132503030833297) (lf 132503030833297)) (lf 140202699579599) (lf 85770967482396)) (node (node (lf 118209782145171) (lf 12482936890) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564735) (lf 134705744560232) (lf 1564735) (lf 1564735)) (lf 16175177963) (lf 131950724382804)) (node (node (lf 15235080355) (lf 15033368672) (lf 15235080355) (lf 15235080355)) (node (lf 127008023109831) (lf 7969876249829001691198) (lf 127008023109831) (lf 127008023109831)) (lf 1720444884563640414) (lf 918820091528314908))) (node (node (node (lf 11074183301) (lf 1144006672785539112) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 1103486371437723656) (lf 26941055131661) (lf 26941055131661)) (lf 48934106488855) (lf 3424613)) (node (node (lf 5435957261) (lf 1144013269855010868) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 1103496269055787046) (lf 12282388627) (lf 12282388627)) (lf 15772442787) (lf 11543863340)) (node (node (lf 10537361555) (lf 918839882737614912) (lf 10537361555) (lf 10537361555)) (node (lf 140200551866551) (lf 7969876222341210996748) (lf 140200551866551) (lf 140200551866551)) (lf 62129454063665) (lf 7895963154052764991516)) (node (node (lf 774711505958748292) (lf 1008918473160163404) (lf 774711505958748292) (lf 774711505958748292)) (lf 15772246211) (lf 3260681) (lf 8265105201110486532124))) (node (node (node (lf 11342520453) (lf 94566053740588) (lf 11342520453) (lf 11342520453)) (node (lf 1433647) (lf 1103492968776024076) (lf 1433647) (lf 1433647)) (lf 66526963769429) (lf 3482023)) (node (node (lf 1812111379) (lf 9371783759039157452854) (lf 1812111379) (lf 1812111379)) (node (lf 3691307031) (lf 1103500667773452336) (lf 3691307031) (lf 3691307031)) (lf 127008828350631) (lf 98965375615028)) (node (node (lf 6375596055) (lf 1008911876358930496) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 8560172038198548529174) (lf 1597507) (lf 1597507)) (lf 2007251) (lf 8264952078723155656732)) (node (node (lf 6715398561535624495238) (lf 117655797940308) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1062963875027648652) (lf 3293463) (lf 1080949680529866780)))) (node (node (node (node (lf 1597573) (lf 105564391079976) (lf 1597573) (lf 1597573)) (node (lf 128104447402149) (lf 131949449314388) (lf 128104447402149) (lf 128104447402149)) (lf 12396716473473078771728) (lf 3211577)) (node (node (lf 112711552966797) (lf 864790090139303988) (lf 112711552966797) (lf 112711552966797)) (node (lf 91882494582086001678942224) (lf 1103503964563554326) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 15101321423) (lf 774704907143184412)) (node (node (lf 810733704834072708) (lf 100063611879478) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1405158271735988264) (lf 134703462858822) (lf 1405158271735988264) (lf 1405158271735988264)) (lf 15638249640) (lf 1138788)) (node (node (lf 1581201) (lf 983124) (lf 1581201) (lf 1581201)) (node (lf 112163408068740) (lf 8560081975002093977638) (lf 112163408068740) (lf 112163408068740)) (lf 17114783975) (lf 8633941003393546321948))) (node (node (node (lf 2483134469) (lf 918826688598081576) (lf 2483134469) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 1053965466160939104) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 14430134467) (lf 3178833)) (node (node (lf 1433739) (lf 918833285667848244) (lf 1433739) (lf 1433739)) (node (lf 8855234388183685070992) (lf 1103492970386636836) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 15101321433) (lf 1080949681804935196)) (node (node (lf 10134659209) (lf 1080966172667183162) (lf 10134659209) (lf 10134659209)) (node (lf 96111964126363120197550110) (lf 7969849198544423469064) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 16175177901) (lf 139647305891924)) (node (node (lf 1351717) (lf 983140) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 972885279034245188) (lf 1663051) (lf 1663051)) (lf 140204310257855) (lf 8633995046589074866204))) (node (node (node (lf 73735) (lf 8855256905078282829868) (lf 73735) (lf 73735)) (node (lf 1351104630041640972) (lf 1103500665089097736) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 122610110881991) (lf 3457383)) (node (node (lf 9731940489) (lf 8855401024664405458996) (lf 9731940489) (lf 9731940489)) (node (lf 3557187621) (lf 134701315375142) (lf 3557187621) (lf 3557187621)) (lf 13134550210374361710628) (lf 819754097288069172)) (node (node (lf 12550627475) (lf 1008911876090396736) (lf 12550627475) (lf 12550627475)) (node (lf 140200551833759) (lf 972854492708667404) (lf 140200551833759) (lf 140200551833759)) (lf 132507057856721) (lf 756690507358601244)) (node (node (lf 1368103) (lf 1080976068271833164) (lf 1368103) (lf 1368103)) (lf 44535388921869) (lf 3195149) (lf 8486511165991677591580))) (node (node (node (lf 221195) (lf 9372026947921477763116) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 1103509461450686476) (lf 3154468903) (lf 3154468903)) (lf 14161633435) (lf 3252619)) (node (node (lf 12013707411) (lf 8265006136212335362102) (lf 12013707411) (lf 12013707411)) (node (lf 855784546461073558) (lf 1103489673596534846) (lf 855784546461073558) (lf 855784546461073558)) (lf 1044962122311188646) (lf 100064886947894)) (node (node (lf 1564831) (lf 9371954901322555981888) (lf 1564831) (lf 1564831)) (node (lf 13356277955) (lf 7969732114849716273178) (lf 13356277955) (lf 13356277955)) (lf 2023603) (lf 819740899725983772)) (node (node (lf 2751782949) (lf 1053965465221333076) (lf 2751782949) (lf 2751782949)) (lf 6376005711) (lf 3162407) (lf 6715425583125804515368)))) (node (node (node (node (lf 1204363) (lf 8265006128515753967656) (lf 1204363) (lf 1204363)) (node (lf 97318121808009) (lf 8855446079352376918102) (lf 97318121808009) (lf 97318121808009)) (lf 132506252353741) (lf 3522881)) (node (node (lf 7527046286980976582794) (lf 864790092555223092) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 132503030849709) (lf 1103473178505953306) (lf 132503030849709) (lf 132503030849709)) (lf 123710025162911) (lf 864776899422322716)) (node (node (lf 10256777044238822162438) (lf 1008906380142968886) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1414164371814629402) (lf 1103509465611436106) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1630363545429098538) (lf 112159514853452)) (node (node (lf 1335331) (lf 128657222615126) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 855777395071238186) (lf 1630279) (lf 1630279)) (lf 16577781943) (lf 112160655638556))) (node (node (node (lf 4630814725) (lf 1035920280117739560) (lf 4630814725) (lf 4630814725)) (node (lf 102815948431523) (lf 1103458883646619656) (lf 102815948431523) (lf 102815948431523)) (lf 5704933445) (lf 3391829)) (node (node (lf 1695879) (lf 918833288083767348) (lf 1695879) (lf 1695879)) (node (lf 3691421747) (lf 1103509463061299236) (lf 3691421747) (lf 3691421747)) (lf 1859683) (lf 774711504212951080)) (node (node (lf 1777813) (lf 117660629778496) (lf 1777813) (lf 1777813)) (node (lf 140200686117051) (lf 8559964867118130970636) (lf 140200686117051) (lf 140200686117051)) (lf 69826572574823) (lf 1144031962425442390)) (node (node (lf 88253503491431971867082756) (lf 15436021862) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12175328513094792527882) (lf 8560289168072744091736) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 17114579134) (lf 963856087936303132))) (node (node (node (lf 1122439) (lf 8265006130714777223212) (lf 1122439) (lf 1122439)) (node (lf 130304007577771) (lf 1103463281961631756) (lf 130304007577771) (lf 130304007577771)) (lf 9076798002144061571270) (lf 3457387)) (node (node (lf 1187977) (lf 8486511179185817124916) (lf 1187977) (lf 1187977)) (node (lf 134152566751380) (lf 1103496269324222506) (lf 134152566751380) (lf 134152566751380)) (lf 61029942616135) (lf 12080734260)) (node (node (lf 10537361549) (lf 1080969471202066496) (lf 10537361549) (lf 10537361549)) (node (lf 9371810785588751483038) (lf 7969876226739257507860) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 132506990543024) (lf 94568469331996)) (node (node (lf 88859811120685952419553286) (lf 1008918473428697164) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 114912724082885) (lf 3244303) (lf 1080949679992897564))) (node (node (node (lf 1269899) (lf 7527091336166825705524) (lf 1269899) (lf 1269899)) (node (lf 7449468967) (lf 1103492969312894996) (lf 7449468967) (lf 7449468967)) (lf 14094516378) (lf 3449251)) (node (node (lf 14161240211) (lf 12214501430) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974220062870) (lf 1103509464806129726) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1908841) (lf 1008908580441292858)) (node (node (lf 14966579355) (lf 117661435084876) (lf 14966579355) (lf 14966579355)) (node (lf 13624729795) (lf 8560262112390119358490) (lf 13624729795) (lf 13624729795)) (lf 1108019663920054450) (lf 7084387479601361141788)) (node (node (lf 2751782921) (lf 126450683117652) (lf 2751782921) (lf 2751782921)) (lf 6375989319) (lf 3162411) (lf 7527082322370501181480))))) (node (node (node (node (node (lf 548869) (lf 8855247895680004816936) (lf 548869) (lf 548869)) (node (lf 7046766629) (lf 1053968763756265556) (lf 7046766629) (lf 7046766629)) (lf 14966989007) (lf 3211569)) (node (node (lf 81000833945388945089052676) (lf 8855256909476329340980) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 1103475377260806166) (lf 11745452199) (lf 11745452199)) (lf 696397) (lf 3416479)) (node (node (lf 10182836931262867980292) (lf 12214796342) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4362526761) (lf 1103500669115629636) (lf 4362526761) (lf 4362526761)) (lf 66527500754985) (lf 963875882702389312)) (node (node (lf 1843359) (lf 13691191372) (lf 1843359) (lf 1843359)) (node (lf 8338874188302428700867) (lf 7969849213937586257956) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 8121147479) (lf 105563585773596))) (node (node (node (lf 1597603) (lf 117659019165736) (lf 1597603) (lf 1597603)) (node (lf 1044931881915957412) (lf 1035951066443448416) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1008921229322190992) (lf 3211591)) (node (node (lf 81605370723245044590002182) (lf 123157382692916) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132503030833321) (lf 134700510068762) (lf 132503030833321) (lf 132503030833321)) (lf 14967038111) (lf 85771235786780)) (node (node (lf 12282224791) (lf 105565599039546) (lf 12282224791) (lf 12282224791)) (node (lf 104466155454618) (lf 134704133947472) (lf 104466155454618) (lf 104466155454618)) (lf 129758144315562) (lf 126453166162004)) (node (node (lf 11476967587) (lf 126458870415456) (lf 11476967587) (lf 11476967587)) (node (lf 118211393151171) (lf 8560262124484747264048) (lf 118211393151171) (lf 118211393151171)) (lf 1999084) (lf 126454307012636))) (node (node (node (lf 10000375941) (lf 963862687287787560) (lf 10000375941) (lf 10000375941)) (node (lf 8633913991695749628042) (lf 1103473177297993736) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1761367) (lf 3514795)) (node (node (lf 1187857) (lf 1053941275965423668) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 1103489671985922086) (lf 12148170899) (lf 12148170899)) (lf 15504007363) (lf 810742500255236140)) (node (node (lf 32437673631771) (lf 131954281152576) (lf 32437673631771) (lf 32437673631771)) (node (lf 140200686117023) (lf 8560054939110678544396) (lf 140200686117023) (lf 140200686117023)) (lf 62129856913489) (lf 92369446043676)) (node (node (lf 95119098552453) (lf 16107110512) (lf 95119098552453) (lf 95119098552453)) (lf 15772262603) (lf 3178761) (lf 1080949679992766492))) (node (node (node (lf 9740061023700435124228) (lf 1008900880974118956) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1062946280693907596) (lf 1103486371706159116) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 53332287348821) (lf 3375473)) (node (node (lf 14027202705) (lf 1080962874669400116) (lf 14027202705) (lf 14027202705)) (node (lf 3691405335) (lf 1103489672657010736) (lf 3691405335) (lf 3691405335)) (lf 108203214782563847118798886) (lf 1035926879670681652)) (node (node (lf 4228112411) (lf 8855401031261475225664) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028272) (lf 8559982887014198624278) (lf 175926223028272) (lf 175926223028272)) (lf 1666396739890462770) (lf 98966515908636)) (node (node (lf 127005875314855) (lf 117654455763028) (lf 127005875314855) (lf 127005875314855)) (lf 936861435992506508) (lf 3162391) (lf 9371981903129110954012)))) (node (node (node (node (lf 1138821) (lf 819747496795750440) (lf 1138821) (lf 1138821)) (node (lf 7046766601) (lf 1080992560946430036) (lf 7046766601) (lf 7046766601)) (lf 999913480378728646) (lf 3375413)) (node (node (lf 95118293049477) (lf 837768494790950964) (lf 95118293049477) (lf 95118293049477)) (node (lf 62126769446957) (lf 1103490770423824406) (lf 62126769446957) (lf 62126769446957)) (lf 69825498701911) (lf 3441023)) (node (node (lf 10537312389) (lf 100062269702198) (lf 10537312389) (lf 10537312389)) (node (lf 8120705077) (lf 1103496271203270726) (lf 8120705077) (lf 8120705077)) (lf 66528037642281) (lf 1106004)) (node (node (lf 1843357) (lf 15435874388) (lf 1843357) (lf 1843357)) (node (lf 11953940561512599404548) (lf 8191327236412815376420) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 8523800631) (lf 8265006121918684200988))) (node (node (node (lf 2483101701) (lf 131952670539816) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 1144037459110953056) (lf 1400875) (lf 1400875)) (lf 1728595) (lf 3342663)) (node (node (lf 1433745) (lf 131953475846196) (lf 1433745) (lf 1433745)) (node (lf 132504104607913) (lf 1103486373316771876) (lf 132504104607913) (lf 132504104607913)) (lf 9371954918370892693662) (lf 1035913685531148316)) (node (node (lf 118209782210711) (lf 123157785346106) (lf 118209782210711) (lf 118209782210711)) (node (lf 69823350956091) (lf 6494001586253917896712) (lf 69823350956091) (lf 69823350956091)) (lf 15906726093) (lf 9060679764)) (node (node (lf 12013887651) (lf 15435874404) (lf 12013887651) (lf 12013887651)) (node (lf 963883583311200390) (lf 8560262132181328658494) (lf 963883583311200390) (lf 963883583311200390)) (lf 1720444884563640382) (lf 8265060165114212745244))) (node (node (node (lf 13221666949) (lf 98967589650476) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 1103489669972656136) (lf 24741897609229) (lf 24741897609229)) (lf 52232641372183) (lf 3457381)) (node (node (lf 3288473609) (lf 8265105214304626065460) (lf 3288473609) (lf 3288473609)) (node (lf 12550824099) (lf 1103500667102363686) (lf 12550824099) (lf 12550824099)) (lf 57731139018789) (lf 94567060373548)) (node (node (lf 12550643867) (lf 8265060184905422045248) (lf 12550643867) (lf 12550643867)) (node (lf 140200551866543) (lf 7969903243938975268876) (lf 140200551866543) (lf 140200551866543)) (lf 1657386792662138960) (lf 8264898035527627112476)) (node (node (lf 810740302977712260) (lf 112156897607756) (lf 810740302977712260) (lf 810740302977712260)) (lf 8634004080183119200394) (lf 3293449) (lf 963856088875843612))) (node (node (node (lf 11342585993) (lf 1144008871808499756) (lf 11342585993) (lf 11342585993)) (node (lf 3288719403) (lf 1103496267310956556) (lf 3288719403) (lf 3288719403)) (lf 15101272279) (lf 3359091)) (node (node (lf 1812127763) (lf 105565330604086) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 1103503966308384816) (lf 34638307581975) (lf 34638307581975)) (lf 135805189808295) (lf 1144013270459334708)) (node (node (lf 6375858207) (lf 8486511185782886891584) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 7969930271034297679894) (lf 4765294659) (lf 4765294659)) (lf 2007219) (lf 810733702887145500)) (node (node (lf 8486285992611741450374) (lf 1144031961552699476) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1695823) (lf 3326231) (lf 9372026939125384740892)))) (node (node (node (node (lf 1204359) (lf 7527136365566029725736) (lf 1204359) (lf 1204359)) (node (lf 97318121824393) (lf 1144046255204073556) (lf 97318121824393) (lf 97318121824393)) (lf 123709085573325) (lf 3391803)) (node (node (lf 6346382602072256233604) (lf 7896071253637961613364) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91882494649641645491159056) (lf 1103509462121775126) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 17114603743) (lf 819740903148535836)) (node (node (lf 1237015) (lf 1144014369366638646) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 1103496271471706186) (lf 1531963) (lf 1531963)) (lf 16108036264) (lf 16107266160)) (node (node (lf 1843345) (lf 17046683732) (lf 1843345) (lf 1843345)) (node (lf 13222035588) (lf 8560262118987189125158) (lf 13222035588) (lf 13222035588)) (lf 17114783959) (lf 8855301932278463594524))) (node (node (node (lf 4630618117) (lf 963862685006069800) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 9371999954911015813216) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14430134419) (lf 3211601)) (node (node (lf 1695883) (lf 8265060178308352278580) (lf 1695883) (lf 1695883)) (node (lf 8855301943827497320592) (lf 1103496268921569316) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15101321425) (lf 85770967646236)) (node (node (lf 1237129) (lf 1144016568389894202) (lf 1237129) (lf 1237129)) (node (lf 106115691405495) (lf 8191327221019652587528) (lf 106115691405495) (lf 106115691405495)) (lf 15906480301) (lf 1008923973335646294)) (node (node (lf 55528357437477) (lf 17046683748) (lf 55528357437477) (lf 55528357437477)) (node (lf 12175202411205714526218) (lf 8560262138778398425162) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 17114775774) (lf 8855355975473992138780))) (node (node (node (lf 188423) (lf 837764094328520748) (lf 188423) (lf 188423)) (node (lf 1351106279510409228) (lf 1103503963624030216) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 122610110881943) (lf 3359083)) (node (node (lf 1187981) (lf 963869284357554228) (lf 1187981) (lf 1187981)) (node (lf 3557072917) (lf 1103478677137915946) (lf 3557072917) (lf 3557072917)) (lf 1603336999258325028) (lf 864790093561856052)) (node (node (lf 6862900449933387776138) (lf 105559827841088) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 7084410014100092207262) (lf 8559964871516177481748) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 132506789224625) (lf 6715389547731715719196)) (node (node (lf 88858040197222780681601030) (lf 112158239785036) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 42336231399437) (lf 3244301) (lf 8634085118581622439964))) (node (node (node (lf 352267) (lf 6863008549512073887796) (lf 352267) (lf 352267)) (node (lf 4228243499) (lf 134699570544652) (lf 4228243499) (lf 4228243499)) (lf 14899888330) (lf 3375481)) (node (node (lf 14161191059) (lf 864791190724673590) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974220161190) (lf 1103492972131467326) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 9076843046387410583718) (lf 100064618807350)) (node (node (lf 1826975) (lf 1080969471739166784) (lf 1826975) (lf 1826975)) (node (lf 13624713411) (lf 8191210137324945391642) (lf 13624713411) (lf 13624713411)) (lf 1859795) (lf 7896026204447548293148)) (node (node (lf 22542605918217) (lf 1080987063388209236) (lf 22542605918217) (lf 22542605918217)) (lf 7449747535) (lf 3211559) (lf 6862999535715749363752)))) (node (node (node (node (lf 1335435) (lf 864783495485456424) (lf 1335435) (lf 1335435)) (node (lf 128104984289445) (lf 1008923972329013334) (lf 128104984289445) (lf 128104984289445)) (lf 123709085556881) (lf 3547567)) (node (node (lf 253969) (lf 9371810779537410097204) (lf 253969) (lf 253969)) (node (lf 132503030849705) (lf 1103486372645683226) (lf 132503030849705) (lf 132503030849705)) (lf 140202833862863) (lf 864776899690758172)) (node (node (lf 84023517546408279781031942) (lf 1035927976699265078) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015911276715) (lf 134703731294282) (lf 105015911276715) (lf 105015911276715)) (lf 1630361895557480490) (lf 117656804573268)) (node (node (lf 2617548835) (lf 131955757547606) (lf 2617548835) (lf 2617548835)) (node (lf 12027664488512300269574) (lf 8560262121186212380714) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16577650871) (lf 10469670940))) (node (node (node (lf 9463472261) (lf 1053934678895657000) (lf 9463472261) (lf 9463472261)) (node (lf 102816082649251) (lf 1103463281693196296) (lf 102816082649251) (lf 102816082649251)) (lf 5973385237) (lf 3359063)) (node (node (lf 1433759) (lf 963869282075836468) (lf 1433759) (lf 1433759)) (node (lf 3959873587) (lf 134701181157412) (lf 3959873587) (lf 3959873587)) (lf 6913040483) (lf 810740301231980584)) (node (node (lf 14563844233) (lf 123158187999296) (lf 14563844233) (lf 14563844233)) (node (lf 106115691372719) (lf 7969687071156861091852) (lf 106115691372719) (lf 106115691372719)) (lf 69826438324327) (lf 123154362826848)) (node (node (lf 95119098552483) (lf 139653412798566) (lf 95119098552483) (lf 95119098552483)) (node (lf 113813212455107) (lf 1044953868188581976) (lf 113813212455107) (lf 113813212455107)) (lf 140204243140798) (lf 1008892084881096732))) (node (node (node (lf 1237127) (lf 11543412780) (lf 1237127) (lf 1237127)) (node (lf 95119232770189) (lf 1103472078054785036) (lf 95119232770189) (lf 95119232770189)) (lf 9076798002144061571222) (lf 3539307)) (node (node (lf 11879456905) (lf 8855446060660679245876) (lf 11879456905) (lf 11879456905)) (node (lf 1098977826827436180) (lf 1103500667370799146) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 61029942616103) (lf 98965106884660)) (node (node (lf 10537312397) (lf 105561170018368) (lf 10537312397) (lf 10537312397)) (node (lf 9371810785588483047582) (lf 8560172037099036901396) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 132506722107568) (lf 7527046286976412385308)) (node (node (lf 100616656707747) (lf 8486511192379956658252) (lf 100616656707747) (lf 100616656707747)) (lf 114912724082829) (lf 3293455) (lf 85769960849436))) (node (node (node (lf 1400971) (lf 819754093865517108) (lf 1400971) (lf 1400971)) (node (lf 7449600047) (lf 1103496267847827476) (lf 7449600047) (lf 7449600047)) (lf 122059885199514) (lf 3473785)) (node (node (lf 7748434236364146507923) (lf 117659958689846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 134702925987902) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 62129454243941) (lf 12886007872)) (node (node (lf 12819095703) (lf 123158993305676) (lf 12819095703) (lf 12819095703)) (node (lf 14161600707) (lf 7969759141945038684196) (lf 14161600707) (lf 14161600707)) (lf 2007221) (lf 102265050841116)) (node (node (lf 7046766631) (lf 128649974808660) (lf 7046766631) (lf 7046766631)) (lf 7449731143) (lf 3195179) (lf 810740297540993064))))) (node (node (node (node (node (lf 286739) (lf 810740299956912168) (lf 286739) (lf 286739)) (node (lf 57727112224777) (lf 1080990361923141716) (lf 57727112224777) (lf 57727112224777)) (lf 13893198023) (lf 3244337)) (node (node (lf 81000834017446539126980612) (lf 819754096281436212) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226795) (lf 1103478675795738646) (lf 12819226795) (lf 12819226795)) (lf 696349) (lf 3359103)) (node (node (lf 10182981046450943836164) (lf 918834385179476022) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8120705079) (lf 1103503967650562116) (lf 8120705079) (lf 8120705079)) (lf 66528037642341) (lf 1008911878976176192)) (node (node (lf 15101075615) (lf 14362001492) (lf 15101075615) (lf 15101075615)) (node (lf 1613893) (lf 7969876235535350530084) (lf 1613893) (lf 1613893)) (lf 8121147447) (lf 7527136358968959959068))) (node (node (node (lf 7158066364012550996100) (lf 123156577386536) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044928033423917192) (lf 1053965465221365856) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1080978823360118928) (lf 3227975)) (node (node (lf 1187979) (lf 12080414772) (lf 1187979) (lf 1187979)) (node (lf 106114751766673) (lf 1103473179177041956) (lf 106114751766673) (lf 106114751766673)) (lf 17114587343) (lf 1008892087498440732)) (node (node (lf 14429708439) (lf 864793388674187322) (lf 14429708439) (lf 14429708439)) (node (lf 104466155389082) (lf 1103509466550960216) (lf 104466155389082) (lf 104466155389082)) (lf 1062978719843958954) (lf 128651921014868)) (node (node (lf 11476983971) (lf 128657893703776) (lf 11476983971) (lf 11476983971)) (node (lf 127007486173379) (lf 972874283917967408) (lf 127007486173379) (lf 127007486173379)) (lf 2089087) (lf 131951865233436))) (node (node (node (lf 11074117765) (lf 9371909852132142661672) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 1103475376321282056) (lf 1417261) (lf 1417261)) (lf 52232775721031) (lf 3375461)) (node (node (lf 1140957193) (lf 1080962874132299828) (lf 1140957193) (lf 1140957193)) (node (lf 12550856883) (lf 1103490771497566246) (lf 12550856883) (lf 12550856883)) (lf 15504007331) (lf 819749699509993516)) (node (node (lf 10404098780955983101962) (lf 12885884992) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105015911309487) (lf 7969786150348663422988) (lf 105015911309487) (lf 105015911309487)) (lf 62129856913457) (lf 7527028272577902870556)) (node (node (lf 99517145063557) (lf 139654083887216) (lf 99517145063557) (lf 99517145063557)) (lf 13893198019) (lf 3211529) (lf 85769960718364))) (node (node (node (lf 1188959098322862084) (lf 94564711563308) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1062944631225090188) (lf 1103489670241091596) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 66526426882133) (lf 3441009)) (node (node (lf 1204243) (lf 1144013269855305780) (lf 1204243) (lf 1204243)) (node (lf 4228309031) (lf 1103490772168654896) (lf 4228309031) (lf 4228309031)) (lf 108203214755541699262988326) (lf 1053941277911760948)) (node (node (lf 6375596059) (lf 963875881427320896) (lf 6375596059) (lf 6375596059)) (node (lf 12953575601) (lf 8560081966206000955414) (lf 12953575601) (lf 12953575601)) (lf 2023669) (lf 7527082315773431414812)) (node (node (lf 127005875298467) (lf 1035945568885194836) (lf 127005875298467) (lf 127005875298467)) (lf 1062963875027697804) (lf 3227927) (lf 1053928082765594652)))) (node (node (node (node (lf 1204357) (lf 819747499211669544) (lf 1204357) (lf 1204357)) (node (lf 97318121824421) (lf 128650914381908) (lf 97318121824421) (lf 97318121824421)) (lf 1712209) (lf 3391797)) (node (node (lf 112710479093893) (lf 105565196386356) (lf 112710479093893) (lf 112710479093893)) (node (lf 91880723694654925561987088) (lf 1103496267982045206) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 53332690001951) (lf 3473791)) (node (node (lf 12147990677) (lf 1053942375477051446) (lf 12147990677) (lf 12147990677)) (node (lf 8120606761) (lf 1103500669249847366) (lf 8120606761) (lf 8120606761)) (lf 132506789404841) (lf 15033491552)) (node (node (lf 12953297041) (lf 15704342612) (lf 12953297041) (lf 12953297041)) (node (lf 13691822274) (lf 8560262117887677497380) (lf 13691822274) (lf 13691822274)) (lf 7986798679) (lf 864776897073512476))) (node (node (node (lf 4630585349) (lf 11275272232) (lf 4630585349) (lf 4630585349)) (node (lf 58827831877675) (lf 8855473106447699329120) (lf 58827831877675) (lf 58827831877675)) (lf 5839167571) (lf 3162443)) (node (node (lf 1695889) (lf 12080578612) (lf 1695889) (lf 1695889)) (node (lf 132504104607889) (lf 1103489671851704356) (lf 132504104607889) (lf 132504104607889)) (lf 1843297) (lf 1053928083772227612)) (node (node (lf 7896026205551422750854) (lf 12483231802) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 69823216705591) (lf 8560036922513145774088) (lf 69823216705591) (lf 69823216705591)) (lf 15906726061) (lf 9329115220)) (node (node (lf 15235113123) (lf 15704342628) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177349128326) (lf 8191327254005001420868) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1720444884563509310) (lf 918820092602056732))) (node (node (node (lf 13221798021) (lf 810742496564248620) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 1103490769484300296) (lf 26941055082509) (lf 26941055082509)) (lf 103367511432038939215151174) (lf 3539301)) (node (node (lf 5435957257) (lf 963869283015376948) (lf 5435957257) (lf 5435957257)) (node (lf 12550824083) (lf 1103503965637296166) (lf 12550824083) (lf 12550824083)) (lf 1603338648727339076) (lf 94567328809004)) (node (node (lf 10671579283) (lf 8486421113790339317824) (lf 10671579283) (lf 10671579283)) (node (lf 140200551866527) (lf 7969930265536739541004) (lf 140200551866527) (lf 140200551866527)) (lf 1657386792662138928) (lf 756690506016423964)) (node (node (lf 810742502000967812) (lf 1035940071327039564) (lf 810742502000967812) (lf 810742502000967812)) (lf 1679437) (lf 3326217) (lf 8486466129995403804700))) (node (node (node (lf 756683911430455428) (lf 8265105209906579554348) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3288719399) (lf 1103500665357533196) (lf 3288719399) (lf 3288719399)) (lf 15034163414) (lf 3391859)) (node (node (lf 10134659219) (lf 864791189650931766) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841255) (lf 1103509463866605616) (lf 105015642841255) (lf 105015642841255)) (lf 1108013067185963206) (lf 864791193073483830)) (node (node (lf 1302683) (lf 8634085138372831739968) (lf 1302683) (lf 1302683)) (node (lf 5033730115) (lf 8560226081394077073430) (lf 5033730115) (lf 5033730115)) (lf 2023651) (lf 100066027552796)) (node (node (lf 8486322024707295297670) (lf 123152013983828) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 5436465227) (lf 3162395) (lf 1144000075715772444)))) (node (node (node (node (lf 1335431) (lf 864783493069537320) (lf 1335431) (lf 1335431)) (node (lf 128104984289447) (lf 139646433427540) (lf 128104984289447) (lf 128104984289447)) (lf 132505178595533) (lf 3309887)) (node (node (lf 7526974222789667537028) (lf 8265006135112823734324) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318524526761) (lf 134700241633302) (lf 97318524526761) (lf 97318524526761)) (lf 123710025162959) (lf 819740903416971292)) (node (node (lf 10256632915856606773254) (lf 963870383869182006) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638576050203) (lf 1103500669518282826) (lf 34638576050203) (lf 34638576050203)) (lf 61030076604459) (lf 1106040)) (node (node (lf 1843393) (lf 123159664394326) (lf 1843393) (lf 1843393)) (node (lf 112163408068740) (lf 7969786166841337839658) (lf 112163408068740) (lf 112163408068740)) (lf 17114783927) (lf 864776898415689756))) (node (node (node (lf 2483200005) (lf 1008898681950863400) (lf 2483200005) (lf 2483200005)) (node (lf 102816082665643) (lf 1144037459111116896) (lf 102816082665643) (lf 102816082665643)) (lf 1728707) (lf 3244369)) (node (node (lf 1302663) (lf 8486421107193269551156) (lf 1302663) (lf 1302663)) (node (lf 8855301943827497287824) (lf 1103500666968145956) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 15101272273) (lf 85771236081692)) (node (node (lf 1777815) (lf 112163071557696) (lf 1777815) (lf 1777815)) (node (lf 106115691405487) (lf 972852293685411848) (lf 106115691405487) (lf 106115691405487)) (lf 62129856929895) (lf 1035945571368353878)) (node (node (lf 55528894308389) (lf 128658296356966) (lf 55528894308389) (lf 55528894308389)) (node (lf 99740291179273090748661770) (lf 8560262142076933308496) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 17114775742) (lf 918820093944234012))) (node (node (node (lf 319495) (lf 105564659515436) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 1103509461182251016) (lf 97318390292645) (lf 97318390292645)) (lf 119311441649815) (lf 3391851)) (node (node (lf 11879456909) (lf 9371909858729212428340) (lf 11879456909) (lf 11879456909)) (node (lf 1387137825643986964) (lf 1103486373719425066) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1603338648727093284) (lf 864790093830291508)) (node (node (lf 1286173) (lf 1035933474257272896) (lf 1286173) (lf 1286173)) (node (lf 9371810785588751548590) (lf 7969732111551181389844) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 132506990739664) (lf 6862963500321660567580)) (node (node (lf 88859811084653856798556166) (lf 1144026463994544204) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 44535388872717) (lf 3326221) (lf 1008892086491807772))) (node (node (node (lf 614411) (lf 7084369478396991160372) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 1103472078591655956) (lf 7449468971) (lf 7449468971)) (lf 14899888282) (lf 3408249)) (node (node (lf 10403111059) (lf 864791192066850870) (lf 10403111059) (lf 10403111059)) (node (lf 1107989974220161174) (lf 1103496270666399806) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1108013067185733798) (lf 1144014369970962486)) (node (node (lf 10671579287) (lf 1144019866925072448) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 7969876230037792391194) (lf 14161584323) (lf 14161584323)) (lf 1859763) (lf 8264961085922410414108)) (node (node (lf 3288670247) (lf 123153356161108) (lf 3288670247) (lf 3288670247)) (lf 6375989323) (lf 3260711) (lf 7084360464600666636328)))) (node (node (node (node (lf 1597579) (lf 9371810772940340330536) (lf 1597579) (lf 1597579)) (node (lf 128104447385737) (lf 9371954913417183887446) (lf 128104447385737) (lf 128104447385737)) (lf 132505178579089) (lf 3195205)) (node (node (lf 385041) (lf 112162266251316) (lf 385041) (lf 385041)) (node (lf 132504104607919) (lf 1103490770692259866) (lf 132504104607919) (lf 132504104607919)) (lf 140202833862815) (lf 10470088732)) (node (node (lf 10671546515) (lf 9371981917422762115126) (lf 10671546515) (lf 10671546515)) (node (lf 105015911211163) (lf 1103500669920936016) (lf 105015911211163) (lf 105015911211163)) (lf 130307900334283) (lf 123154362794068)) (node (node (lf 2885984291) (lf 14362280022) (lf 2885984291) (lf 2885984291)) (node (lf 12027736546106338197510) (lf 7969876242132420296752) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 8121032793) (lf 117658213859356))) (node (node (node (lf 10000343173) (lf 1080956277062533160) (lf 10000343173) (lf 10000343173)) (node (lf 6862972516324592599178) (lf 1103464381204840456) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 48933972254741) (lf 3424599)) (node (node (lf 1695903) (lf 1008905279020630068) (lf 1695903) (lf 1695903)) (node (lf 12282405043) (lf 1103475378334548006) (lf 12282405043) (lf 12282405043)) (lf 7181475939) (lf 864783496760524840)) (node (node (lf 1777801) (lf 12885721152) (lf 1777801) (lf 1777801)) (node (lf 106115691372703) (lf 7969732107153134878732) (lf 106115691372703) (lf 106115691372703)) (lf 110621361578709332567638062) (lf 123154362990688)) (node (node (lf 99517145063587) (lf 131957099724906) (lf 99517145063587) (lf 99517145063587)) (lf 13893214411) (lf 3318163) (lf 85768618541084))) (node (node (node (lf 1368199) (lf 123156845821996) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 1103473177566429196) (lf 97318390243469) (lf 97318390243469)) (lf 9076770979996205891734) (lf 3162479)) (node (node (lf 14026940553) (lf 1008905280631341108) (lf 14026940553) (lf 14026940553)) (node (lf 134152566636692) (lf 1103503965905731626) (lf 134152566636692) (lf 134152566636692)) (lf 57731273252903) (lf 963869285364187188)) (node (node (lf 86321998758028) (lf 1144019866924777536) (lf 86321998758028) (lf 86321998758028)) (node (lf 9371806279240076607646) (lf 8560262109091584475156) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1085497268139327664) (lf 774704903452196892)) (node (node (lf 127004935774371) (lf 1008918474770874444) (lf 127004935774371) (lf 127004935774371)) (lf 112713566560397) (lf 3326223) (lf 1144000075715608604))) (node (node (node (lf 1663115) (lf 7896026217641687826484) (lf 1663115) (lf 1663115)) (node (lf 11879702699) (lf 1103500665894404116) (lf 11879702699) (lf 11879702699)) (lf 794709) (lf 3539321)) (node (node (lf 1220629) (lf 123157516910646) (lf 1220629) (lf 1220629)) (node (lf 4362526773) (lf 1103490773510832196) (lf 4362526773) (lf 4362526773)) (lf 66527500755045) (lf 12886040640)) (node (node (lf 14966841503) (lf 13691027532) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 8560054952304818077732) (lf 15235342531) (lf 15235342531)) (lf 2023543) (lf 837755299309240348)) (node (node (lf 57727112241161) (lf 131948912345172) (lf 57727112241161) (lf 57727112241161)) (lf 7449862223) (lf 3391789) (lf 7896017203845363302440))))))
set_option maxRecDepth 524288 in
private def p17736 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf1423a856b0c09314e160832298a30aa42ad4b75834a0902322c6450cb12da615083688b6716cc1924b63897e14725b0c52f0b4905b603c80d5018505960b2816316d105960b28b6102d62dd20b2c16902ca05b45b14c3781c630da5b4c16702ca2da2627cc1f00c9308e0ba80e3184531362be81cc989700bc1cf8c1f00cd312601e8096988f12840bbc43108e903de0bb80f702a931162ca85b698870ba40dd42ed82d20bb40dd4c418862124423a4c3f819600d41eb80869867159c2d244cb899630ca1bfc5970b690df61bf837d0af517c60ce85f90be2075261ec2bf05b130ee2ca84990b7130e62968526985f01746174c37896a066261ac3390185309e141817f18493076261852698270db41ce4c118a621692607c02b00c90416020806e806f00dc16a810497b30ddc1ca414781d605640a3468988161a225e8c083020a178c2ea45e985d603b42f481da8d1311641d8468587ae0212341c4030849154e2a985a48c6702943194681879e104233dc0d300dd0de61b9839486ef0de41bb857a8ce7165424c85b48b9b2fec2e6806485f7038c21242f385e615cc17d45f380ae17ca338c07117a1074602b81d0877701dc1dd466d80e2303a335c07b17b1198e0308c268cbf0fc4608465b80e2304a08bc273022d0196029806480d3014c034406780a6019a0eac05703a9021e0388086846b01d411a414780e6051a1d0c05907410e7e02c839e810701c404143b780ee0eda1cec05907390e8e02c83a283b3015c0ec41d780ae075a0edc05703b5046602a81188237015408d43b580ee0ed21dcc0770771021603880848cab19ec338463f8cf618fa325c67b0c9517fe34285fe8bc719cc2f140a58d020292317c6810cbd1876340862e8c37187430d46018c3a1802329c66b0cb5194633586528c9b19ac32643338d120cca321c6890ca918e634486508c33186431c461f8c86198a2b2c6830c3d0cce336856484eb0c5c0b282750665300e02b8c1c81db03b402a8c028cf3017c33c466580fa19925e7c061179d026603c809885bb15f416e41eb80be07aa1e6c07f079907b602f81ec848b01f4122423f80fa08fa120c07d0481090e03e8242875f01841d7412f80ba04ba04bc079012d025603c8094813701e404d42db8afa0b6a16fc57d05bd055603d8154876301841d843ad80c20eb25edc57d17b52f561bd8bd483df017c0f74c338992009a302c52d0b4917f630285fc97ff14d41f141f983f22ffa618c4ad17ef10c423d46178c86185a000c16305d600022f7c5d10d0217ba2f9cbf7045e17ca5efc0e917bd01be02d806e8437010410d4c2f82e2030a616c12101f930ae0d181ca9853102c27c4c2781ca100c0614c2581ca308e20280c297a32f44043411d80ea0472610c0e10185307e31185c4983b09cc5fb46318d0618c260dc07d04fe030a60cc2ab018500160298067000a0e7260bc05f0502030a2ecc0530bb1305629b89c2982700a40434c1180a60e7a319c6330821176600280668777145c1dd40a58bb202920e8c1d103ad19be342866f0ac92ffe06680008bf3014c0fa802d00c9001e2e486068007014c01780668003014c00086430bf20754003800317fd000602985cd0bd60002310c6730c4118b630c862c97a32f440524c0f80a6031c04180670d2317242ea466980be19a2119c0750465185634286148baf18e430c85d681af035c12f82b08cf30a040f54669850219a2322c67b0cf117762ee80a48c83190432286908c771a1431d4c0d83c20bd2343c58b091a16ba2f0c6890d0e2fba2e3c5e10d06171a605c1350451177e06985de8bf71a042fd45db82fe030a2e4c6730b91047602a80a50bb604722e9c6830ba530265f982928beb27d4323411780ea015c0d08117046a17d4603c6830bf9301602b811697a3176434085d08bbf01e401e80948b8318b405285c10bbd189e3398626822f06840eb400180ca000408b460980822f42302c6830c09179e33985e68bb7179c33985da8b7f16fc3044bdf80aa0b5418981170c22179634085e48be72f7c14745f18be217ca601c163022d300634085f28c471a04311466186ce0d6a2f4c5e90cc217da5ffc11700ca2ff62f285f18d0217120ddc055022d067e2f8819f05aa00dc0dd4bfb8b7e17e25fcc68b0caf1a1432b41d18bf202942df85dc8393072400881d097ef06840ea4bf5851e2fce05286030d021762334c1a303d510ae21585ac8b87170c3344a1b8b0216b41acca1b0b410d5e20584b883570d6405e8356835306a40d5857a97e304a417c408981120faa5f7c5810b5d183e342860e97db043c5f5c57d057e0b6a5f4c047039519c633885648c7b1a2431e4327864a0c9c166824097cf0abc14f80c28ccb0a14120454d8a5a0f141f1442b8a9a1a1c34486648847108c057842a97cb003c011839097c72d2c1278b9e97c30c94194807d034a0a1c12042d98afa0b625efc5f30d02180a5eec6610bd12f6e16082d897b301f419486f897af02d405d802697ab018420383ac97a702f40cc421b80b6037410d806e97a3016c10f806e979f100c1d64bcd8ad616925e5c6770c931a143244bc98ad62f1e29a85a4978b15e42b881e505f1286e33a89f58d121a1a4f4c9e913ea119c50d49e988d211ac4f44bc3851a15420f7c1a7050a07ba5e0c93b08d224f25dfc28d04a1) (ReplayFast.packedGroup 6 0x8ec2d285670b720b8c172cd03004e107404583eb01c2347a171c56700ba017c03086e30dce1ba436e86ed05fa118425f85810da61b7c28e842f0cb2195417282e3151134963eb830d0f19348e4fb830d12a5348620f82ab07d6347e02782689a3b28cc186896e92d70c344b54d1b8606246268cc30d141d345e3228cc49a2b1ea4689c5070f4d344623587a89a1f11ac4d948f5860623d2686c2a906d1342e0d382850489243e181890e9a1311ac232899e9a0f05bc0cc4d058f8e0c0c3b94d03846e05440614d018f8e1b5618687888b831b5437483070da513f623588ae8727013c1c9400183f600021fdc4fd0b8101661fd805899ab168c66a44e38b12138a002c0cf00090a5606882948773033c1dc41f984de07e264cc4ff19311a160658684993f0a0c64f43bb87f20eea336c0290cd90ed61f783b4986f13f4640467b82ea30da32dc0c70cb500f601e867a99e333c467e809899ff143c1d74381879a00941c08c5b048533f6008801319f7090406083cc99f316d42dd8571063e11da67bc14d08f133d60a68cf388ee15e41944cf1815a02bc1208025079933be16382f4999f0d0466745018a0206d464045cd8042003c0e6406585d607ec074802b00ca06ec051809d0b9a076a032c02b03f617ac5ee8bfb0b96076c04f80648cd315e417c41f3841e19a20eac19d03e6075260ac4a318f128e602581128b1f163c2c2858b147126f66768c15137933b629d8539136d33ae453898b02021e8a286c9b30a1a20a2410c389104133a627e85071375339e4d98c971359020e01480829893067413c81d481a7034c6244c7782f631da672c4c7004d0d662c083590b550ed61b783d1076931f6194835e8ccb069c3324083818e020c032438d807613341c6437f86b60dfc1aa4c4d8a5a13241e1852085630ac429982b68e6b1cd44a9846712e11cd6232846912b905f60be835c8b8312f4640853b18f901660398059088e059c2e08c128e3b1cd438f84690e391cd623584670e6930160b5844d0231051e030800b002e313455840398072051a27ac06100be166427a44e38a76138a139c273180917c60fa85f099c714cc2d244f7897a133a279c4f70ade13ca670c5810b55337e1e2852099bb14d404983ea99b70cb45f740bb81760064298852b07990e5e1e7839699b311fc3864cd78032002c1ca4c4b86da312a66acc4d04cd17be00881ea800b172c3148004828f032c0b381590d0a17bc0a341d7833a09ec0eb4cd397ae0eba651c4e91945096e14281a704b6199429582b299a3128c1af4ccf8b2e16da2eec05502d61772621c16901d2310a1c1c433070615ea666c3bf188d332e2be8bc68aff15fc664c4950b69331e2c985b4998b160c2d04cbd897e133a60ec1290b3a1caa5cdc597068216e2395c43108ea0e64230472982e6324237dc5810b411be61e283e88de7167422d46eb897e191c32185188d9f14d404982648d3301fc03e8c1c8ccf192c33341c380f201f415081c304c10cbe19786cf0df6064434c84870df11b3e23f86f884a306e412846b98b2616da359c6eb02021ada358c1b509ad1a5e24584788d2701fc03d8478865f062c1978697090e1bca197c6930d9e062c35880b301621acc2438721197a0d7c399832f0d721224660871a8d731ccc03e8b9b0e551ace34986cf03161ac435c87290d66122438d46b98d261b3c0c584870d611ace03f8079003e003435c46b180fe01e400f800d0d521a9424286a10d661ac435cc52d19891ace24286a119821acc05980b100fa32f41af86b9065e2e6a659c52b19651b3e241818b08fe1a92349c6cf0316121c3494cc18a623302662c39507d1330e03c807d055232da660c07f00f2106c1f34cbf897e134265ec07f00f6125423c4cbb8052019265cc079001a01f400e85a504ca099c1508c4c996f14cc1324cb580fe01ec21884a308f932ce03f807d0a4904be058801b195e04ba658c42907cd32be03f807b17ed32b601480670d22196a655c285034e07b2103c207099a20a2654c00317fa06ea653c2810346083c0f64ca5835a06bc2bd4ca38346084c0f643f780ee0fdc0524ca18b1216b264fc0e1193b05cc0614c9b81c22e4e0ba80c2847f09fc12b81a5047d2cbe5978b3103f62e4a597c20b03ee08245974c998a0e26e264bc50309fe26c22f0c5e10ce932562188c5a89ab12fc26a4c4f9922030c03d83288ba3153c2e1867c87730fc462783a2810b0fe428b80cb07a602142e8861d0771020e34880829927033c2fc4c9180fa0a1c06145c78a5a148a083c43f00ce171c08345fd809e009a147c4c50b3615ea136c26d051e17f41194c8f87fa136c1cf4c8d818202bc0f6801100dd0a562a482949917102c1d84399880e0e62644c179063e0a1c1aa4b9b845e14e45cd4c87866a0b1c19148038a1a141c4014c85900a142c4704c83807e01ba640c4bd09a131fe29d85ac98fb139431c864698f7043c16d4c79886211da63bc0f102a931d629c85ac98e70a1c1ae43df8a5616921ccc37b075d0e3e1c7801307310e4602483df06ea0e42638c2c1065131be16082da98db04a42ce846098d70afc6304c698b3a0bda633c2ad0ab1319615f82dc98c70f1423d4c618b3a04a417b4c5f8afa169262ec56d0b49316e0a6847698b30a1c1ad4c57838630f260cc29b183130ce61985b498ab)) (q (ReplayFast.packedGroup 6 0xc3450081b904a2191c32182531412155c287830b10811d66379884f118a2304464855709f61bec33b86490cae094412981b51186143c3fe46f391960c3450b46ab8032020435586f3090627dc4a985a50ace272c181890a8ea70cd438fc2ad06d11bce04086008d5718042418d268c9f0c344354601890622fa171c59b05f1095621886f28103121c0d683bf07820064171871f0dc61d4c355876d0ec206e43f3841b00fe094432786010ab60a2c12a808107d60e5400581870f2d1d4e1d987dd0fce106c3b687610fde06e412886470aae190c12987e30a1e1d4a38fc2e3090e1b8c357c47f0fad1aae37187dc85c7121c0d683bf00fe2f2417186ab08361b8c357830d10a21e4a355c6e308fe1f52171cbc9090e06b41df801900fe33b43bb841b09721b8c23186ab08360ecc38f82e303720944326867d0aae13ec37d83030ef11c7e38f81b904a2191c32686430cfa2d8c1168c870aae34f43cc471f8e3e1d62355c41b0f1e1aac428477799da2f2424380190dc633c423f83030eed33c623f871f0f1933b61868bc9890e1b8c3b24187830e2f9a3b5c47f0ed5272e64383350ea9094625f825109a1243621889078b3a04a422e488d855a156a428c18717ce156a3d5c41b09711e1e20d85568eab1994677471f990e0cd42d286650ace33ba369c48913991ad624488b2835b30cc0d646a7890a1e1a0d6c1ad19ea1ad435387690da6321c68246d3835a33d43538d010d6b06b43538489116633d44ea830d1afa321c34746a799ea1214243876719ea121c24287b7090e12143538c870ee11a6e181890c8d1f0c0c483465d861a252a1ecc7b904a61ec21c0c30310a10c86233846b1431094e260853d0a31094627d8556835b00641d9822d04a20c84450808b04a61f0a045c08b19fa33c4332807f0702053406080bf078e2f5c23b815f064e06b42b8813103161a3a129c75f0f561efc0dc8b630cb21974325860109aa0f641294321891225e2128c485090e0c8412886e30f650c8637187b684a30ecc1168019090a11fc243869b16c6197430083210d6a1b8c6b1875d0516094235accf119fa022c242847f090e0c84332807f0d4e0e040a680c1017e0f1c5eb847702be0c9c0d6857102621a3a353c4870d4712146b3469b8f5e06344ed43218ece063445a42e386061d5211dc2c7066a0c92054c59b19dd022e010802319f500666198019077e01fc0458cf302a205346ac8d45015208dc2418d00846f348c45f40a988fe121c03f8d451a4a1daa045c019077e0f040a9807f046e08ec676808b01520b8c24187c70d46030c6818d5d06720d243c483070ee50b8e054801900fe054c1e0823b01160efc34d8321032e0b8a34dc72d1a062232171c0a9003201fc0a983c10476022c1df8321179211dc68186d305c50c8611b822d077e01fc1d989f90e3e22fc4f985810186340c6ae8477069210b448582bb13de12fc1908b628153006403f8153078208ec04583bf19da11fc24380a90d3616942b584771a06065c35340a982a608ec0458ced0fae1ad4054888c8d37121c23f801900fe054c1e0823b01160efc6768d6f179211dc68182e3061a1a6a3d6c7ad13961eac24087bc9397120c24489ca8f5b121423f84870f59006637180191ae235a2628c047012d0066371807f1ad20aa42d28d650ad60f3423b80191a06038c6284d699ad235f46bc8d818f8e35fe24489d49afb252c24487889af7274424487c29af335e418687689af3122418688b29ad312142438d690ecd35de6a988c9110e25726a9cd531131340668087689aeb0bfc48d4d7389fe331240dc30f1035201e1868806946314f45184d718552098c1328047012e03646284d6f8f1a0c343b54d6d8b0a25a23fbc3090fed21ee448830710f535ae11580d304d135a63c3830d0f6d359e1868786929f0c344a74815861e20523fdc3110ff53596200855a82a710e40a984769ac71edc6b1877186061dc26b1c33506d1358620083cc9337119c4cd4d5f858e0a3a1bdc37b080e0f326aec4770af20c92371c14d0dc5221e17f8912900f0c2c4244305900e0c144434d5b88ce1f2a3a9c30b0ea5351620d85a50ada159c1918d4500ba017c05c868e9ab30aa413283dd18a11c2e2ad82a50a251bd620084b88ddf141c45645c18b821bd438583030ddd355e0bc835a9aab0c443fe481f861a0c3c40f4d53861a354618188ee91eb0c3447a4d4f854209a26a6c433004d352e464889991260c1c43e42e585ca22626a4c881112d351e0c080c29a870d2c6a14d459832156a6a1c5970b7935062818cc49a7f11ac4d44d3d89f61bea69dc30d12ad248e17f892291030c1c4404d39867616ea69bc5070a9d34c62c4853b0b5528366988a0c9a6b0d2417b4d338452095c1134d318a7628124dcc5390a7a26e2697c5390a7a281a696c469130d34ae21a857a9a53048c2304d27861a27da690c04f072922362d287290ada0c9243ac32d0b591fd644687f5061221d268fc42919b91bd618682ff0de933b60a68bc908ed235e29b8a0a91071bec2d0858511ad1c0627e88cc8dd333b44df46e7875a13e2371cbcd08ed1b7e29c8a1a8da70c34380468f85f20d7232ac68f0d0d0b961838882815308ec0a982e4811702a40458d21004d0c8632a865885fb14ec65042e388e60efc1e0822d00fe0ecc0a98321063e) (ReplayFast.packedGroup 6 0x11ec242808f13bd06be0d786ab0fae237c11b8a370b5621c40dc87411466053411d832917c216ec48d86650576163416682d7143906be3558971046e28cc3eb88df0e8228dc2d5814d05fe0c941948be10b76246c1958349045a19940d7848513be062411e83bf08f633dc245840b064e094c51842cd829a0ca40d7832506723254250818f047902660a682370af215cc163810d18b611ec65784a1094a193c05c808f079a0dec009809902760b32396c59d17e11aae23f85ab83161aaa28dc5390b562fe428d46ab846e285c4fb87d711922574507872d029a12044ea82ff12260b1c19283290b760cac1a4822d0cca06bc0c48c91077e11ec67b85710916102c19384f90a7a282211bc2370e6a1cf43f788d90fe60c0c35589188fe708dc39e87350fde25ac46c473d83161cd411b847f12aa1fbc18688c08e6b08dc36aca2b08fe280211bc771046d1a8e49188e4895712ac2da468f81a215242d6c271181108de0c582368b23142c26a42378fde16b411b86a30b220c3434787ef0b5a08dc35188810b2328cc4388a1d11be06e42c8868f1235164615d859105ad1a8e11b897110b625bc4b0889703721cd42c284d509fe25b435c834b11e60aec16b460d872a0f8a2d6c47f0fde16b4306868f061a2262306c8c9029a1a8c44345ad92ba2544449885912b21cd42c281b909aa13fc4ab86b90696354226ac5a1179632fa260c389130512b60a686d5145a063c513873d143212b421785710aea15e4192832906560ce43328c910b5a0efc3458cf70cde102c26084f914490b5e25f842f0666191c30684d508820b5a047c14d0782023a3aac47f142116c62fa8cbe864f0c9c5fc85b086cb0a341b287f30fee2efa193c4bf0a350b36098845e811f023c166410d829a316c23d83270ea9023e086808f02bd12b60a6847b18b60efc19384ac8fab05343ea4803894e0efc23c47f783662f6a3ebc14d0fad1fce195822d18a51fbe1608c7a886710cc2bd47e787660e1c1f147d785821f565f08bda8f7f01240af47b7865231cc192454f851a153a3d9c47f090222ca3d8c8bf090a22d23d7c7b10f5d16ae29c858d0b551b5619d86d48f6311fc24089d48f5f27dc24289de8f2f10241e64793860624223bcc5730b6d1dde17f89468133057c06a80988d57321c33285970d551dce4bc848113111dc62518c948edb1db418387f68edb1fcc18888768ec3244c18088408ebf0c3c181880c89fb229427e88a08def1bdc17f830110391d76186830f0606202a193c0b1064d1d66186830f102d1d5620484ac8ea701e403f80a7016a32c2398c7311a1234b44c9423d802e06c411e80c28e6326244d58467132d1c9e03d801d0b75022607180888a6f130429b851a860b0c1444d435990063212045c08b11390b3e29c8358859b0b3416780268e4701ec03c815e8dab0c942b986d48def203c18588f68de70fa406c84288dbb09fc12046d5867616da369c3030ded1b3629c8ce08d570cd4677464b8c960c0c18688f2864f02f40bf83268cab0b1c32a46a3858e0d2c19246398c7211fc24187c28d1f0b1c1a585970ca918e64f984870fa9111e25e8c370c8e19344fa86390cfa34c427184471a8119e64df8507135d197602280948cb30a7411145638ac60b5a32ac7550645194e2cd84c70af5193e1ae83268c9735d44b842538aea15c4129464386221ffa2ddc329064a0a1c1204473860e21e21a7cbcb0b41094e0f384f8830f0ab4112415384a613fc68b415189de13e428781ea81770cd4054c1e50151022e18888088033006429881870116350c1ec85bb067602ec68287688177352c6bf84890cb9022e0c380190a6214cc0458d7b069e006429985310116061c05d87c70daa0d8432140bb817600640c384890a62275205dc34f030e006429880bb0a66168c239848902a61b4c0dc865d0d1e0ecc6438151045a273c5b184ff0cb2192c64044738a6614c42448860869f006429985310116061c45984890ed1061e00c818707b216ec19d8487069e14c4239851d890a1eda239c5310d450f6667c8cf4869f16ec19d85311a860d3c24288ba869f121443d4187803214c4299808b030e121c128c4850f65061e2428251030e006429985310116121c29881530f6e0ecc2d18533017614c41a785310f5e06e425f87b107b2196432584d109fe1eda1a7cd6702a21dc2128c0190a6614c404584850a6214cc243875c830f006429985310116061a0d6c0110cf1061e2428531090e1d9a0a8c59b00fe08ec643847319fa32946af80268117022c67a408182a20d3c23b85710b7100666198187010206b400c851d083612e437184630f921d7c3e187690f7e06e4128864d0cfa155c27d86fb0f8d14761d98081030e193c28e86e30c871f1c3c48303061e1dcc3a987488a3b0ecc04081870c9e34641d98081030e193c18682ff0f8e285c50089f71226053464a8cf5097e0b1c4f5822d0c861472327c8c50ed2232c46088bf029a325467a8477117a08b42bc8b630c870c94329832b0ca9061e04081ad077e0064355841b0972118c03f83b30c86193c36e86cd0de606e40c3872710a225620c3c41b00fe0944326867d0aae156c27d86fb0e5a061c4ae46f388361c8c42889548d9b106c366885110b11b7620d86dd10a2224a327c41b00fe1cc4428895e8c871bcc3ac8d190c9e))) (q (q (ReplayFast.packedGroup 6 0x16c62d88c7481e703cc013492386822da248dc47b18ee11d2162c2c5004d162e3e9847f0f8112362ce812908bd08b6217858b0d0e1234232822c923304a40a0491585ce09e40ed46d58ae21b521d8c4030761244e0f2822492230d142dc40e381c612e2487c159087e1e72016c02d00cd05ee0bd8154850b09c45f98294834f069c14281ea9217037414082b691ef072461582db857e012c16d40e581ca085403744e789fe139a37ac4930dea11d247ac3ef0821212e161802702160b6a3fbc2bf10961fda479c1b31879239e2bc857308b920b62be882c91b314ec61b86678cce34da223c503088d231609a82f29183359429045db883e176a2fac2fd0bea30da0bbc4a302ed22ee17f84fc916b308c459c40308b519860b781548c1705cc330429381a20a4c20886190c15227602d840900fe036c06141078056041a44dc2a5039d02e623f870e816f02e402f805d016e0b1c17c45b38ae615c40a685b318b51b6618686d89133055423b444f885e113a448c59500c2017421884a308c11be62bb856f05f1162629982a90ab10fee2c483fa800b0fc4002429584e20a520fcc2eb03f117ce29686f8846308c42f942a785ce312214cc2a70532030a1a2c3450686030a2f0c5e10df5221e03c807f07d1220603d807f08f504ae095845f0fe61172162c73d05891a4e03d807f016230c4349487b82420be243bc129120e15e46344871853a1562435c59b03ca13c2431c30d08e5192e3258d4890c3250429e894290b715dc2b782f690a705fc1ad485188ea11ec623817b01851dce3b9847f090a25f240ccb8510322e422d7c2c70e5910ce2ce84328b1f163c2d7479390a20c443c94851911e0c3c4094815902a2242425c1a30e591d763ae8640905b0afc147481f9272119c49d481d80f601f4194480d901a2eaa404c07f1011206e40d8b97168e09345c0481b903609241278b4290372cfc1258b7c903316a45c6480f90b211fc42d480d975e16a45d946858ae213c22e8c14b0ba100d601a868490170694121480986ea009a403c0e9023120061d283848fef04a43968c69051207b23f9c40b075d05260a484768fe323ec47f846b12091f5e2cd873d0af51db63b6895c8fab204c3c9c30d0ff11db623f89708617211418589668ebb11fc3a04759861e20623a0c7591aaa224a055c0ad01560d6a162c59d1a550b0e16182c5004d1cf6164873c8e7f2ef45d685a917751cf616580268c9f10142124643861a190a320c64f0c81022e045881f10960c2c4bb472789fa0c3434d46f781260f9a376c12905e51b562bc82f48da731b423746cd89fa1a6c18686ab85fe241234dc947127211ac49e469785be0c12105cb2f041a082c0fe8b2c81e703cc07a857a8d1b06246a3465382e60d6a045c08b11cd193e403881b12e1190646f88010622225a31fc32d05f902de02e80b706b60bca2e8c43908ed16be2c18a22860b16bc37b8304835f06bc4af45af8eba1db228cc6d30dd912b619b8c3488a30c3442642cd859a256a16bc2d7129110764cd898e882b1bec2d0830d1ad90f66186850712890d3625f85188673142c283882c859f166c27842cd861a231a15dc58d05b1094e29c85d10df508ee5f18b86846f06340474187869a16da086c41d082a030a04cc49507b1023e04c808f1456061c04c808f046e28ac3ea88d90476043416682528477053411d896a821b026404789ef046e04342b588d9090a276c5158a2d0b02289c48c864f0576304425685391451061e16082c71a362362047c099011e11fc4fe408f88fe061c16382c1011e0264228423d834a2fa20c3c727030e023c04c823708fe120450189cd029a0b340868be1064a16ec194818f0c8227942b585710aea0ce4332823d091a30441df89ff19ee0b3c281840b09f613bc4fd44518d362302216c66518a5061e0478099030e08dc1298237011e1aac23f80990c82280c4f2814d021a16042468325065210b42b8832b0cca16bc346863f08a2045417c464186420b9623489e4830f0b1c16088f505c902660c3818b013116ae2cc857b0a37131467241878316061a193c5f50d99061e0478327030e146a2c8c467143d146e186893c8703194c0134327830e31ec45242538daa16aa116c64108a106d60da8590830f0c9c1668327011e094c63d814d04762f8419283290a36061c234846b0f25061e0a6823b0e7a0e04116832b029a08ec34b8303061e1bec3f884fb0a0e061c429473d829a08ec2c081b908fe243c0a6823b09aa0c0c18784fb0a0e20340c389108a37053411d8237021a15ac116847f0f6621f445e88c51822123425f851b118d1a5e33b86750cae27d45b18bef07661a5a193c3270d561b560a68c95064a16ec25284a1068e005c0c48c4e864f0c9c36a808e8e6b11a423588628dab11fc2d3c30d12710c9e12986ab0b4e31ec0a6810d064a15c42ba8347069205341948665045a16ec00b8325065611fc3d988c5117a06242468c4f064e0efc29e84791852230a2d5c14d0b563252355c2530b4e193e0a6832502e61eda166c727029a2f842dd83290cca0b322d5c4a50f6d16360df81c7004d094e23f8252830f19940c34253846e094c047814d04762f8448a830317b6232a16bc30d1161094e047823708fe05345f0895f17b606be18688ca811f1b542d586ab035e15e43a0873f029a) (ReplayFast.packedGroup 6 0x1024008802507da02541ca8085074206142f68bdd0c5a172c1d18b0d02462bfa1d0c497151a2a2c0678c4a84eb1a6c13a431785d20b9c541423f8d360d9c1b083a1027e08fc13ac16f04ea0c5c192c0610a2614541d58be6862f15a42b384f90a2509d60b783670ada069c14081eb064600840c58154847f292c2b385b70ada15f41928a41047e069c0f98a4714860c5c16a87f4847f296413e85690ace2914173823f0bd6310c51f845508ae295452784f90b52138448f423f85ce185c5fd827503aa291c11f8a4287431a6c2b3856b14a625c4372813508be11742058be70a29016607f846300b210fc33586090c820f6c09483a089fb15f427e8761119113f63af857d10fa0c243fe43db81fe118c320868303261b9434483a18afa13f41d083da8d3715b400e807d001a01e440e8cd5065d1a262b3856b08ba117c205856d18c20cf444080c28d071b942be8305033204a406d81408c83159c2b6857d0ad61c8c0c58305025231845f8890708be0a24205868c8c1310fc02c857d084a1964304818b0c8211ac185460980b2109421f86088cd710fc23189710e3a1ce232cc57d0e0222f2304c7cb08d6041a066c0cf019a2ba22d3c0e90235125e5478555150d076655a8555155506760ce81f503b110fe0ca819700b2118c2b6857d087e0c1419b8c6088e728040db8840887f06340cb80590afa041c321893a86e710fc1b9443d8afa0c12212c57d106a27ac18788bc87b71fc4180830310810e862be84fd0202344424b436b8afa27bc41b81b7117d01661b5805912fa15b42be8425087a01b40cb84fd0e620e8428884e90c121cb43f8813505aa2a9c1758a80874310f40cb806b06f20e84584843f0ada15f427e87310e5a0f6c3f8443d88c603fc2be843c88b72c240278378884b0dac23180ff0afa109421ec18b0356065c27e8731060624643f8442586d6118c2b3856b032e04d422f8730874315f41088abb05aa065c27e436b92fa15f4212806b08e60de41b583a104222aec16a843d11410e864be81350b4d0dae02c842500da01ac2398379072a0dac0f885110c12086411084d908b60b545558aa7156209bc1d0862b17f6076c181877688b715b42be845a8b4f2b4423185670ada15ac54a845f05f20bac1f4891688e71094036897d0ada15f42d38b090c12086455782d508b7116c457888f0e5a11ca2d3c57d087e264c2d388a0892f262408087a0884b118c07f8141087a109222dc57d07d22352212c57d1aee04a41f489ea87630f841c74069983e01a20c2c169100d049e2be86a28247033c00141078afa049a05bc57d0f9a233a042ca9d15ae299457e8af715ea056404240598246065c091897d1396118c2be8059020e25c461d842508b60614061829d016e0ec43d5838f1aee10fc5838b0b15ca2bcc2d483631291116e24b841909711096231856d00f601f4006801f11660e545848aa315c22bec21f83170cd50ec60918491020d06ae2be8993115e04043d4410787d210f44f540b78ace15b46064059824606ac02c8351069612540c2837e80b3118c4e5812303560cdc0c285670ada168c05b842506b609ac14e82890ab20be42ad850f0242106c1d8838f031a12d409a81550f9e1964628810711c613845228ac5159e2b0454d80cd00b110962318123030a272c2b6856b103a0d1c37a80c2866f06142b3856d0ad625c44838bf10932125c1448c4f06b506ae09181850ad215b42d1857d066e354c21f83e90ce60b5c0d5835d0f6e0c7c14e85590ab6148c287841b071e2c2c431886087d315f440f8399861a228a1aac56d016620741aa43738afa228219bc1230afa06340c28337024f049c46a43378ad215b42d1857d0ce606ac1ae87b7063e0a74291855b096a0064620412793d604043e841239396118c2b3857d0ad61cc44b888710a1e22cc091845d08be1fcc1cc840b00460dcc37280c3024e16dc1a183510d99049e23187310dca102c618812703161c7c19b8154824f0a7423187310dca168c0cc815b07d21a0c2ad41238e62118c2b385a30afa15ac0948123024e116c201855b055a1b32093c5a3080a2234093412390e2143c09183990d1215ac23a43db8606264a091c9cb08c61cc443888b30a1e048a093c57d0d99048e398812708c625c4061829d02521fc4091857d09fa168c45d869b03161c7c09a8337051205542ad8bf7084a0f741ed810711c61f8c5628a9b121e297a471ca751616243c5524107949e2a7c57f8a69018e03ac0ac81068fc7138418188e30fc522ee39881290fe215f445d48b38ace15ac00f80b519fe117c094812e90e31cc44e584630ad6220443886e512e2257445980c2916b1b944b885670ad622d406148718b4621c24e5c195032601b423180ff0afa1cc448c86cc9337268c687898a92fb167c4be48b38ace15ac4cd88b2935f010c1bc499b8b4610142ab497d887a264a4bbc98b0a0e2642372c5670ad605d40b8845c8d5b03fc391857d0e4a1ab408086e48a0725dc281850713f525de4ff84ff140d1ace07f857d0e461acc39749718ace15ac02e806108bd238e2be8a090202238a4b5c29d03c208a23e6c1010f99250e4a1857d12cf1fe4080874492bb168c2ab49439046262c28589928f9f15f43e788d10202279a3e5c57d0f96233408089e2927715f44a8889502021e2a142c0d10509)) (q (ReplayFast.packedGroup 6 0x102466b8375068a07cc1ca847104d60a2402780730002206a023c5a30ab605cc2ef80950016003c02381f30cc209ac1448001044614545934145841e064c1b48173028a0d7c44881f2828b064c0c585a304ca098c0238097048e0da40b9832b06c215ac13582890686051423b83cf0ace15f42b580f702aa117439585cd027e13640f8821b07fe03345608acb0a920a4a066c3ff00ae033451f8a511492291c0b58075050903360668c0f00ca17145428c0104e5086e52a8a9300ca2b3a0a2c5a309161784039815508e2008c30640738b46156c0008b1f15d62a8456e8acd07ea03442a480730342015c0fb868f04da05143f640018b46156c2b48567026e04fc22984f90a222bbc5918a9514ae2b4455180d1000107ce2b381f306bd083e2b685a300fa01e440e8265065d02de04280d706d205cc19580590ada15f450d80b70a32083c03d807d016631f2107c05901ae0da405b819302e60d842b485a303b62ca409b813f01861ca425682890a462b8c5698a59152e2c9457881f705d6033c47582311241076e02c8b2901ae168c09f8a590ab62cac5928af10056082428884d907560ee458940b7832605cc2b3833b068602dc0ed81f38956030a0edc5690ace168c02f80610ab62cac08ec4f90a2102de2d18cb9065d021606b80590b4602dc58f8aeb010a156c28a851101a202dc02c857d034e047445141a789b207c42b3856d05c2079456682f904de076c09a8c0114a617146074085816e035c02c85a30abe021459340b7832e11ba042c5670ada04bc042818b023a02dc0f28c0b05f102de3e7850309fe02da097c57d119e141c46940e1979630da06bc0590106035c09780e105aa083c09b82e1034e0c5c0f98a8105d22ab2107c20f0d66016404180d7025e038416a85670ada04dc09f8005043a086c17c8904843715a42b3856d043613bc653421d94862ad4540820d019e03a660780e917fa046a10dc061194e07cc1d58c9f18c100165918abb152a295c074811b019e2f742e580050006116c588420f80b2020c06b812f01c204fc097830f061a0c0c02c808301ae038416a821b043a083c5218ab5019e303c2e285e50b4e04dc540421d8ada15f439688fb11da062c19b421b8afa208c409818b12cd038616a80ff164e2c7c4b88ab70436294c10680cf181e1714600821d06060384320894281c32c9c10d8a53041a03841078acd18062b7413f8d3312ba0ad464b8367122a2be210ec0ff0356062c48c82178d56251a097c08300b207ec0978b270afa085a097c1fb010615f40978217914e168c2be85570ddd06162be88a709fe22a2097c0831646035c09781f1026e04fc54a8a5701d2033c60785c50bca046c0c282e1034e2bea0fdc57d115d05f6464846d08fe237a08cc0e902d60462097c57d115e03842b685a30afa04bc1828c610506155c15b412f8ada15f41b3818b18c204bc18487f8825f13f42be833681af035c2be88a281af035c083c9eb020e063423f8a1c81af0c3404282d500b2047406b836712a224ec0c6847f12c1035e2b3856d05ee0bd409b820f156d0216212818102020214187818b0e9502160c581068107021409783670106035c0be818186160c343ac417d85aa159c2b6821d042e2a0417c8aa7023a0bac48b40d78ace15b42be88d5112a190c183821705f221fa041c12f06ce021402c857d026e04d458f8a53019e020c46a88950c860c1c10e8217156e2b342f8827b1651020e14180590afa0b5455b821d01ae10940e4830514de040412382f1010607ec566412f810a038402c857d025e04dc09a8171163e294c067817d05aa2adc10e842503920404123825f0cda29ba0becaf90ace15b42be86e102fa21fc17a82170502305c3ff83ed04062adc6538ca30346073426c8b0f009e312c582417d8afa235418482e70ffe085c566412f8ace15b42be82f7025e235443f8309062e085c3ff412f8ada159c17b811d122e0c5c180821710890476181830d121223c4080818b0ee902160428217043a08840f8805901fe159c2b6872d023a2c7c4b88acd0282294c55b812f019e17e42e28c01054e2be41b3828302fa12ac64f411d810a085c2b6872d043a08840f88137034e0c5c08e8361055a144426c8355030208fc5538bdf150508fe13c835c8303028c0b4835d150504760428217026e15b439681a708da038407f857d0ad6170411f8453064a04746838476823b085c18b821d044207c407080ff0e4606046108c1b04d60a7428884d906aa0d745228acb15a62a0c55f80cf07ea03a40b4811c86bb076c2fb8c0117ba17146218a3f151e324c540435595862a240328a4a862f0c5c56182eb15110cde43c81010edd0c962b383ab0e5509d602483e6847f11b42b382170ada1cb409b857d0b8203842b4856b08c213e40ba851103320a7439184a11841069e07085670afa05cc1b383550506170406184ab06b9021607080ff0ace15b42be856b010a0c146308bf102e60a0c02f812308da144c0cc84e90e4630842508c6c8247159c2be856d060a2fc402f8c61066e1904341408586ce15b463080590d3608fc0158085163e1b944b8857d0a26145426c82a917ce07241d58ab7161e080c1dc408580b208fc015869b06ce038414585690ace15ac13a81370316060c2898515064a136414f82a909f211840a881a7182e) (ReplayFast.packedGroup 6 0x155c5268a5907ea10f40908a3f05c2039c28984d903f6293c1b6839f0c4a18a42e98bdd187e03b408d8c05147629042258a5502b6341c2598a5283f704842b3856d09d20be2043c46711bd00ce53c8a5b14ee29f453d83f10066032c1e9808703f3175c20841f792ce208a021c04300dd07ce13381c31a41076e6558ca704cd07462b6856b08de1b4c6578c2718c1073e1ee837a838700940098cd482f30ca40bc8322834f11fc241874883432174243875a830b121c24489ce82f70c3435e416782ce05ec087c145021e1c8a0bec30d0db5059e0c2801b001a044c0c6818b0db61c640be847f02cd06160bd8723028905f6186870682f71c6438a85070e25059e1868702828b0514243848909061c6c6608720828b1a94242847f0d423304354412f801a007444d81cc824f02d434941198a5e1a62083c0d703860cba081c1e50451040603c807d196d03fe35b84870e5d03a603f807d0a51035e03e807b18e103360118437018b11ec0bd8474816f1e543cc82fd0f2101ce4a984830f1101961a78cbc80571abc3e34017877e124c23a400789f22f5429040058ece12143b44001802e001c002800101ae01640328073142604043f5818b12ea00ac093407380b2035c0008005000e005c032807308da00ac0d5818b0d561db2039c05901ae01ca042c6910cb501962be88e500ca01ce58f8aeb0a922ca2032c57d02f9002e24189f6800f0004083400581ae000402c81fb05aa001c593813f026e001417f81ab0316251a003c5a30abe07ec005813f163e001c575400b8b46157c005820d138a26cc0d5882f19d2062c11481e5042d002e5288a49000f152c4e240018afa0004003800b111d011e449847f112d002e00380d700b215f4183800b0a86011c43c802b8a2a14440158137163e2bac06881a6808f002c2a183070622001c06b80590ace15b42be80650c8621fc0978b27026e011c17c40658afa019443c85670ada2fc4094804680cb15f43fc404780b207940c2804680170c1c188800701ae01642d1857d0016157c46988e1100a22143778129008f2c9c09f8005036608aa005c00701ae168c2be800b0ab6234a005c307000e159c2b6857d002e22140058bf0802f035c2d1855a800f005c186800101ae168c00384fb0abe2512003c017061e0c3418182d50002035c2b3856d0b46011c4a8881711de1c0c4ad8bf1025231842af8289042608640038a43150203140744047802e0c3400080d70b460194023855b12c90196186830311d9011e07f8001061a040403285670ada2fc46308289008e001a032c7230d39011e0c48784802f0c34000893f0a860c3c186830305aa00042b3856d0a0e005c4a8881711de1c0c5f8812918c20a24005800700da001200bc05905aa141c2a1830f020611fc22084d70c9a19f46b98047163e2c9c55b8b050a2a013c1bc821f002d011e186830305aa00042be8137027e001401588f108da192a015c5670ada002c17c4017961e0ee45294001810a035c1b4817306c2159c2b685a3032e064c0c5800117e204a419e834100be1a2409f801709f6157c64b802b008e061428181010b1500ae2d184fb0abe325c170857d003a01f400680790d5a09940f281cf06b20b5410e40178ace15b45f8817301ae01642b5800700f60074006801b003e01fc05a8c310da6334c27480731655001e2b3856d17e2017c0b980d700b2168c06181db0ab6002c03940018326021406b836906c201642b385a30ad6083c00b80b70ab601cc28a851103e21364003813f026a0864575845d08be2a445668271000217a42388aa0800f035c2d18369010a064c1078017016e156c02c836100e614540f8851102e600ac09b8b1f15d6294c0688006805713640f880cd15d22924543802b00ca0ee456084e915cd033626c81f10656159c2b580cd14a22a3c0328acb00be0a2427480c309421182066c27100b203441fa8549052a181c30185c90bce18bc6078541147e04642f04073964e2bbc591813f01a2295c1048007981e001c14a40178b4613ec2af8047030a0c0c00b404782e615a42b384f5008e030c02bc3ab09dd011e2b48567051213c200bcc9719322472005c51503ca1442000c19306d205cc2b485a300c2114c2058459162e1a24394820f0a4e2b7459484ad0a2e156c33c818b03260da40b9832b06c2159c0a280010b6a0d7c135828900160254007866118f1002e2d1855b001617841ff8073002e168c2ad83ff00e6159c2b580d1008e2b74566845d14de01d402b81f701ee092c5fa81671541011e09b813f008e2a5452b8ad102d607e2023c0d107fe168c2ad85150a2207c426c8295019a16fc55f8a8300ea1772005c5670b6a168c2ad800b07fe271c023807395d62bbc5748ad51582298c09b85150a2201d40d080cb150e07c426c816b03a1011e2d1855b0a92005e58f8b23159604dc09f851103ee1364066400b8ace16d42d1855b16422bb456f8a710a92092c4394001828a168c2b48523041e062c0c9819706d205cc195857d091617840238001001607cc0e780170042009403941f386d205cc66885a30ab6062c1b4857d05120d0c0f9813f0446145427e820b12cd07ce2d1855b163e2bac2a489c68017062c0c9819702e6002c007801300e707cc330879701820d0c6184001841e062c0c9836902e60d842d183e707d6)))) (q (q (q (ReplayFast.packedGroup 6 0xa40278a670006173c30c841107da0fcc1f88a71028e326a027c533011a025c12b82a50386002400c8029019e15f42a1804f039a068c52f8a7507ea0de42088a690c6e138431385c90bb2197a014c3cf07260f3c06780530a86299c1e8800314d617142e786190c46298403a85690a4629d408d837b07ea09dc5388a69082602941b6848f07390066004840f054a023404b8257038615f400a85690ad614cc123802907d6019c1e983d7160219b40ab85230031019e0678cac8053033c027815080130a94046809704ae14cc0f9857d012e04bc04682a5053600240148a6d14ea0ffc1fe8a71028e308a014c00901420aa41528015012e023412b81c3048e027c656866d079e055c05180290cf6019c58e83ff1631019e1fc83d5161500a658183d5162900260468097001229b42b4855514e615f40978567054a0a6c014866309de329c08440298ad605bc0ba84768013091c0638cad054a023404b8257038615f409780530ad20a6c29983cf001229b45308a670aaa01d40178a730a4629d46b0827714d60dbc03385c50c46029464781610cc629a2004c3cf054a023404b825703860054123809f014603f41ea8ad91616145c13b802900ce17142fd861d046a00241dd40fd8afa2c542aa8b1b0cda055c51c819b14f5028e2be856b0032055c336409f84ae15a4299852280330f343cb80bf0032226204bc08d00a60aac14d82a90a66091c1338a5d00fa01c4063802900ce32b433685c502ae025c55a80a30cf62af45578ab907aa0ffc5598401185e2a040b580a504fa09ec5568aa702e6017c6484097811a29740638247195a0f5c557808d14ba031c1238543071e0f3c55e865b07ea07e2046c16901fa027c12f82590a66150c04b808d01260de4089409782d203f404f825f04b214cc2a1809701220124089caaf155215a42918abd06f60fd4559836f023d025e0b4806101fa103c04f825f04b22aa403a805305560a6c2998543012e0f3c1bc8abd07c60fd413b84070c6605840b64045808a044a0cdc57d035633ac28581f682d303f412f8ab107e2027c12c8aa90a862af40b483911566145c1b8838f079e066c208416984be09645548abd0a6615a429180fd15620fc4207809f00f20a9414d82a90a862abc1b6811f156605a402f8aa709c2312a0b4c1690812326a08fc3d1023e145c0cdc6350c620eda0b4cabd0ace15f42da8ab902d22ab464f860b003210320b4c57d0b52022a07ec09f04be096455480790ad20a9414d828b0a66091c55a81d90146148c55e827702d22ac41fe80fc82d301e42b58168813f097c12c8aa900f215a42b582a505360a2c2998247013e02840678ab503b2148c1d880fd02d301840e78c2308e903f65578abd157615a42b38543156213bc1b68c8f09b603f4312862b00be07b4603861f1846066c11985410b6a2ae418a85a90c162ab20a8c3971959047e1e888f4823715a453a852307ea1e5c20883d114d504260fd89bb1056142c4d640fd95762af455384dd03fe20aa051c0a3071d03be2be82ab0a66306460d807901db04bc13340a3854a14cc12383cf07c207cc12b8cad14b900b6411846b104d005600a829b00420a942b3856d005a03bc154857d060a0be40f684d905c203c408d85cd0a66150c0518063013a2a0454c8ab5156203b41f88c4b0bda2abc30c868117c9028e00a829b00420a942b3856d005a03bc154857d060a0be40f682e1023617340738023001e006c2b4855509de198c0b08395013a2a046548aae813b15f410187d5036d005615285670ada00b407782a90afa0c1417b81090236008c007801500360aac29980cf018e327c0b9813b0332106425c8a6d072a10241f18096805b15b42b5802d023e05bc07e406389d2155a016c57d054a0aa410482a9054a039c2be85cd0236018c14d801500363064105809d0046003c2a1802d156a0fb42b3856b072a2abc00185cf0c32104420983d1095e2acc2378409080e1182016c56d0ad603f415482a501ce15f42e6811b00c60a6c00a801b1832082c04e820d0046003c0108533033e0e542ab83ed0516144c10b80a30b8a00b2051c51309b213ec1f685e50c3a18bc0ce81d70146101c2748ac9076a2b12051c4d90ad2159c2a1815105c206ec051816b02d215042f081b78afa26cc41781b7115d075e26c8b0b15a6312c2748b12833b30042f281f505da06740eb827305c22bf46448ae2842f136454b8a8b0742000c27485c5150630040fa81d6833f046c15482a501ce15f42e680630536005400d8c1904160274011800f151e067c2e283ed00a60e5458182071646144c59284d918962c34203840b09d22c545908acb02d609ec1fb419f805a046a04ec57d048e027406780c714fa29b409b8259151e2b6c18282e10376179455a8203033d082e00a801b0ace15ac3318c25083234a423740638236018c15282a90415083608d82a505520832107c4190e6108362318063041715f4104814082370a9400782ab00de046a043c57d0416021c23284691191021e105857d010e0daa105c20b06d6119c51581b71091082e232846908e50826090830483f707ec26e84df162507ee56984db158d046e15482a5023629442aa8a570afa1734521800f00460e5452684cd127e26cc188882882b7327c17b411b801e008c1ca840f05520aac1528533048e) (ReplayFast.packedGroup 6 0xeac075873080630f9401a8b7704762e7c5ad8b4b170e0b540184035806a2d3c5a38b5116722d4c5a68b3d0a96034402a816304e2019a01ac03516f62dcc08d8b78806b00dc01a8b5f02362d5a01bc07116da2e845db8bb9171607e402a81630192093c2d6403582b200d42ea85e3007200dc5c4403982b200d42ea862107ae00e41b78bbb071a2e3201ec03d008607a404580dd03620acc037800d007e084409f824700b6032c0c182988197013c27689af0806101c20583ab026a0d9c0cb818b05ee03e40b2820f0e620154065408b808607a401e8105135e013c02d808b05e20bbc06d8139027e05cc03782dd001a030c201840708160eac25c821104022d645b38b83174a2e8c5d482d509621124466420187ca08443988b8f1762080406a42058e622c9a0d4c20501a9022e02181e900b6036c09f806f001a022c1d58b9310ed022e027813f0422010c09a809709da0bdc10c836917aa0eb420585bd01161cfc398818d01f211f2065c0cb176d010e019804306d20a240f5801101b601ba021c1050086082c01f86968087010c1d6843d09da10c40d44043818202bc021421184220ce428689b0842327142868509105d074640d884c820b084408240b18162035c1ad40cb96a22ef45d68b5f176a032c13e81d0843710cc16242198b360afc17b42178af601a621c8437004d00c6064803100d1083e5b58b6f16762d945aa803916e1074601881d080bb0c34456404f843201742748025009e02b40f6420d9a82191429b420b80de02b40f540f380b600fc079414f829e129463c4209891212143ce420392fe12243d141ff886211720fecd81090e14720fdc5750a3e11ea0fccbb90a8e2e82075c49308f101a6075815917a100be609802f00d107de2b9857709e107d61a886b8820b036c08240038936000a0f9c07904c1076e285893e83b306f40e2802683af02cc1ad40c7818e32ea0e8c3d307de19c20e7c6ef115d01ce039848708fe1e320e6c815061a1fea07bc431094630542ca80f708b9017e2b9856d0af2017a066c3c1019900562c18014838714ac46041bb8aea1a120dbc25d047900ce06e80328363085448541ad8506182a0d5c43110a1067e2c0858e810312a4040419d8ae219a20cdc28b081e15420ccc1e7036106062da85671821038e0718427097105fe1c78275072905c60dc8c8081f30b1c07c866080b3100c06f805b050208540728059009e00cc0068599193e308c04b845c8147028c425416f894e16d20b6c8510792030c0a4c4a50291018e0e9806282d705342dd4169868216da0b0c4a31219057e15e866e82bb128c60e415b97d630f40888c2a82a306e4324860f0ac613420a3c08709e104be1968686825b141c4e4412389822642022c5930089047e1be83ac82370f5c266897e81ab20a441088228137035404d404980922f62089c22f0a6d03d607a8d4c8213078419e86ec81fb0afc4168380815720c428589b4808316640f28bf10dda04a42d785790ada15dc22e845f0156102c0bf83a901861f5c141806b0082088a07dc52d19bd03be0128c4d0485033e09282c71a69029629982a90abd028e16d8c3c81430afc08882dc8083012c0208140813f0afc396409d8a6a09a2041c08316922d041248b44812f15c42bc82f680572cd459b85a91665002e01584870015023e2968535011d025606c8094811b14d437b40878aee15bc17a408381062e641268b828107093c1258b7e80ef339c64c8ce91389018603080c3003e0eba027c06f191a013a03ac0f901f613ac276857a80c70a2c112405f994a091202ec21909d232341d7405386ee17f2021c5ef00dd00ce10a81ad00dd00a629885588033210c1968810802b12f427340098e7a31a2001c12d0b3a1172000c2a9054a000c004843d0ace15b40008a53002a0be4396805d02e203bc10780190ad2159c289873106ae13e200cc2a50006002400a8a450002294c52b859f03fa20ba00ac0090006000452982a9054a10f42b3856d05560a6c02f80150aaa295c0b388b5041e30bc0ad40158002000c00482a9054a0054155829b0a66006403180328033294c2be856b03b6329c03c80291486050409180190dea30ba019c0090006000415282a90a66155c5298a4f0ace15ac0198083147a04c422f83e9133d00ce2be844508961cc451f818d026228f40d584670e810006004800305520a9421e85670ada14cc09d8137147a0be417b805f02e603bc021800100a600cc527405380c6144c2ab4033888a00cc51f40438ace15b409b82f900be12dc20181d08067113423784b314a900262be82a505520c1409a813f00ee0aa4152807500b615a42b3856d05560a6c29982470a860be417b8053065605cc077803d0086323413384ef09f61554004819902be0c7c30584a706fd002601e80090afa12e424e889d0916022c01982d5010e2a2c1b98a90810f15f400082d5010e1784457408788960dcc57f4009956e2a04558800914ed01de09f8135054a0aac154806f002600f403a85670ada14cc17c812303b62f3c0314075854a0aac64140538082014a033c07707a218ca02ccbcf00260392029c57d03460732027c013075d011624e85b4805305740224019810e060432c400380060a94154809c8013112c02c40038012033c152808d012e095c0e1857d025e0a6c29985430032)) (q (ReplayFast.packedGroup 6 0xe410d410d8072076207ec03902d9028e01c80a281eb00e407a40fb8072146a07cc0390b55010601c804081ef00e407e40538072014a004c039001103ae01c87d681cf00e442540e380721a32067c0390355032e01c8808818700e4161408f80720432044c0390e79020601c858c80cb00e406140278072009a02fc03900be00d400080650a6211fc08d87110b661b8c2538081030e062406140658ee6017e02f8035020e054201ac035127201944c481391326037c3f7800080cb00d40008939132612546a180ca806b019408d86730069019601a8771000100d6067811b019e03ec067877301f21cc4000808f08fe26ac4d4814d0b0a141c4018035046e269c03283870112347a01ac11d18c600d421b8394819f0004067805f01c603dc24387a90f4e1e1468984950b0a119c6a185a10ede19dc33f83030bfe186c3b28ccb06ca0682071c05f02a1017602e8944819f00a402fc099000100a624387a28003000402f8029019d02e624189888053264c2988c5f11420c340738938800302e40cb811b007202e402f80cf0a622f342d288810ace05bc000818f00510006067805f017214c42d281590002317c0cb80eb0e6211bc07c847f134e217c452822f03722b744058ab68173033c02f853118be041c071847f017224f2083c4950301033e06789790412057c08340cf82a2033c0afc1910ee5056601c8cb307be159c0b785b7031e0d120aac485126d054624384850f35053e2be83de8273120c3ce411d8a5a0f14379854c8237121c23f87a0820311fc49e40fb88fe265a07bc4870f3d03ce220815080bf017c4c980d101c711fc4d540d19326063424387a880bf034402f8991032e038a068c05f13220344071c47f135103464a28307007a240a05fc4870f4d017e07180bf01d6141c079810100be128c39880f7130e16142d086770c2a034466788fa81a3034415e857d1996181442e898f045e135418c81b305b20cac3bc40f788fe265c217858501ee333c47f40f78a0e168433b815f097612fc07d89a680bf00e402f84630e6203dc2ca8cb5199a0624488405f9736017c47d80d10afa332c302885d131e08bc1068cc71319017e283847f11fe161c02f8cc7134904060798101090e11fc3d0893d060e23fc5f680b8820324e44c4830711f6120c3ce8bed01bd03ce0cb80f312720c1c01e88fa81e703cc2338cc90b2e165440f830711f903ce07580bf0afe121c24a8507007a03cc02f8cc7060e2502079c18d0edd038e3b980e312f2046c0c8820881c71dcc079811b01c6118c24a8b9b017e03ac0808507090a23e42c3805f198e2602071c49501c5046e0678107820e24e2071ccc901c615c437a410792f2264c10480df13262fb406540f3890a260a067c10101e612140678936820312144c240f3890e12143cd8937060e2fb447c40bf931602fc07c898b090e06443d140bf936624fc07980be81f311fc4d140f3927e26cc4c584870f460c1c5f6890081d703cc49580eb0322121c3be40f3924a24bc495830711d200f4075c47f1259039e62f85a51142159c181816911f500065e38567000200fc36781a501ce091414385b681cf00e45e3800102021b3c2b485670a6216dc0e182390ab6176c2da40e5817e24fa06fc30d1141037647984d481b70c3445440d186062282067c30d113d032e18388fa819305fc2a640bf861a229a05cc30d1149027601c84ca8117042c03ac039057501c601c81bf0b1a132410b406f8a56156202fc4bd1a8219dc324815f087613da02dc36d071501662968c5e80ab0d3c26b403980723364387404f8a62317a01cc197007101362f0853e807f024c04e40398dfa00e438b83070de200fc2438694807f063405c403980722fb434f84870e1900e601c86fc807b165c66440398db21c5a01bc53318bd00d602687be8067084c08e4031850e017a014c3451889004639a886f08ce2192007c4eb09da013c0828031001e00cc06f8011007e01bc07281e503be00e407985a30ab10046018800f0066037c1d584ed009e041409a813f00b2004400e800d00f202cc01b40118062003c1d5813f006604d401480df09da016c01e801100d6078c0ef8034807b07a464e8876802300c4007803301be01bc0088105027e04d402c802911ce0b740f5828906d20c12014c13f006604d402c80df009e12d4014864e807301e401c40338756013c02d855d01ba0854140806f001a326c276804f0aba00cc02d80dd07560a0410a806f001a030c0678cc7027e00f2021c7f90622223a01ec1ad10ed003e0188bcf075a030405780bf0816003c5ea8478801f013c2ae821500de003c019803d02aa155c12d8c87056100f62ae855703160ac2018c043075a102c01e805b00d6077c0188079004e174402a40678a8a152c5d3405597aa2f3c4d780d317fe177a021c03100b600f403581df00f2009c03681e30756010a018c03d03be078c0f2821500da01ac027810500b600c41d68039004e010e0a780c2807301f40b3826101061b1c3688303060e1b1408386c8806f016c09a813f006a01f40b3826101061b2a01ac027018610d40ba845c806300f40ef821500d607c427589af009e0414201840708160eac5eb80e7027204fc01880750afa168c25c852104d21cc43328a7f156e0b540e84031827e04e409a840b080e100c1f68031080e) (ReplayFast.packedGroup 6 0x21b2119c757090e2152118c0b918d6027c0f088531aae31e20f5c40f03d502561c38094845f24a423f892682f302f41208178845b122c62a40958be602542a6414d829a10dc1e5847a81ff03fc6978a0c840327ec501853b13fd03be26480ef040103fe50a88d71421008606680ff0041085e01080690046085a0ffc1ff1401087639984670e75086e36e8665045108660668127004d085e1e580c4842b080c0bf81850bea0622100c3c3187100b60168201019d08461de8384841f1b0424286c28173062c05c4201878e01920fcc20103f10276291852500fe0272106c41d138107d60fa8990841730f408042098dd632fa100c9bd0401081e29c842a80cf019c5de8ba50a922eda100c9b9138d07fe24387dc83f31ba44e141f79a7e26420fac46702be26720a3c46708c612140a3897a83db1e64243895e83d7192432b8cbd0fce0d32015c02b008b01140fa81e9832a0192075c28f01f603aa0bbc5830b0a258a0a5c177182a0f040a5802683c7000445841df80f2029c05982b704c9032e1c380ca81db14cc03e807901da09920edc485127107660ec894b0902254a0ecc47f090a25320e8c8a308ce22820d1c1a3117a11a445f41cf911211fc44541c98f1e121c4aa415582aa24e2065c1b30069023666e80cb011900d601a803e81170b040454031863a00c207bc57d01ed03f621880fc815702ac23584690f75070e4b781bb88fe25620d8c1970f5906b614b8224826304042cd82bf03ca0be40988bea835727fc24387da816302cc05841a99342119c4ca41a78eaa28d2073c32d0dbd030e4a884870f150086061802080cf019c0fc407591b611fc461402181ce008403a408b811631ba0d2c1a508fe121c3e941a593e2120c3e04005800a121c35a4181830209443e14181890e12244e8417f82fe06020d1c46b08ce233206dc0db08d616420bac32102e906863f284871415066e3d987b0831f25cc23f895e831306243e484850f710626243848913ad061e6be84870d4d050e1608bdb16ea0c8a09cc143090e04e20b9c173034e20da0c2c1850f4906064e984890f8905fe24384850f6905ce243847f0e99059e41c84870e9d05460d181ec82930a8c036822a810f021c3008768814b10d4052414798820dec0b9405180a2277424289f0827704ec25c4143906612243a44139890a1d1a09bca0708fe28ba095c4870e85047e235846713b1037e092834905e5036e4fc846913d902ae6ad87bc814b1674095409b828201b46834077861a054202fc45110ad015e20f841700c900ae2cb835300bd00a606d8940801f003c0148bed005500a60078028805700ac072400f801e13fc03b805717da22a203bc00f09fe263424387a480af003c01584ff061a2502028c47f0902273a021c14318f1009618688d08027009400981ca8057065c03b84fb0056319c0c58050805b10c40a4402b801e037c09c8828801f010c0cb80430316010c03b800f00560cf419f81670326015c032402b80ee010c27d800f02ce051c0f4802d05f6107c015402d823e01dc02184fb0b12166c0bf81c9001e333c2028417080602ac016838f09de15d436988190352203202bc4170f59003e03b804309f6003c1b3855c80a314c43d6400f8086065c021807706d20abc14f8167001e00ae0c18064801f010c27d8077014a047c2cd817f0392062c66781670aae051c298809b015600b41c78057001e13bc42d813100a1003e20583a7001e00aa028c85b024204d402840578b3604dc237885b00ad05fe15f8c3d11ee0bd20a3c59b028d05d617289ee82df049417940a3868e0d24032404380860afc2be859b09f605bc0f380a3098a0df427740a382ce028a0b7c2bf0afa166c0b384fb09e613c41be84c7014505a62be8ce3085901261f1804907cd04b64cc84671315014602880fa8087047c096830d008500ae406802b040e2062016c99b0a1600b2096c1db1025047e096811e82af14c43c3411f83ca13ec0dd84f3023e2f542058474823f07942cd81f709e213cc2b4811e810f121c3b5407780ee0844043812d83ca13ec08ac1f70e59021e03b8211010e05a40f2859b02da059c27d81cf02b203ec4354087822a02ec043815703ca166c27d816e810f04b40b48d150322021a096c169025a2fb408a81ce825b344c0b4411587b205a2043c07702d2141c108812d09f626a44ce81e51322166c1678577010e0be419581150459057e2ce846d0252057a0b9c49104a905be0b6816f037603120b7cbd509e505a60b487a3090e25da0b6c2cb10f505a60b6819102d105b65f680e482d3268c0b2c47f1315041e2cb834b020d05660e380a082a3228423f88a48173065c05c411b82a20562080c1010236058e4d5847f1325046e068810182c6040405cc11b090e02e208dc11b0f39058e0cb810102c60c1c3c284871271058e080876f090e23ea0afc49103fd04060c5818d0202063447d847f11fd00a6014898a825b00044da812d138d04061838101127104e628289ac820f01c432a40ad8f46120c4d14099815a2f4a02fc49f0b7100d60cd8cdc8003026401a800100be26240c5813881bf142c27f882a813300d404c818b02350266000803500bf125469c403580be24e44c980df006a15f46088773000200d402f810712f202641044159841225e201cc039042d01a601c8068823b))) (q (q (ReplayFast.packedGroup 6 0x14d40408045002e012406683470151012614b81e50b3605b4086822300d603ec060401780f614d404081e9011e02bc05e82c7002e0efc2b58048817b0d6c36a80f080f702f406f812505e6067403d4075882a220a022c1e500ea011207fc5110a66001406b80f7801603ba060c0c10dcd032e035808881330264329407586a605ba01ac025010a168433b867d0c92170c065807501ee320427b847f03660e1c01a88dc819719dc3248675061a032c23f896d12c212f4640842f05a60cca065c67d0b8619dc32489570196256a07bc8c71186032e64080cb09ed03c6440801700c903be039830d010d0016005800481d301f40f940c9878a14b406440e7829a03ba071c53918ea081c0f5868a81c319240d3847f197e21b40dc88ca81a7034c4f040dd81c2331206dc0571119035e20d870b02ad034e2428a0a818f077439640c5830e030e1888138817f1c142338702816f2504447817100bd029615080a5045608941b480d304c207bc19a8d0a814b0a842978d6a805b007c016402380460292056c00b0fed00ce01985148107145404140ab916e0e2446140a38e8212140e6409b83b20c340cd409586a20784376408b801a038a042cbc1061a068a034c069062205ea034c6d7061e1afa012c5850b0600940bb4005830e0c340024059918a088a029c8b9090a231a027c085018d00f640f830d03a1006642188171076006463f883e8077079c0cc82e30daa049462c40278002002c4218467108d008603480f6800f130c003401182160444013400b82020afc63d808b001602e42be8101057e166c0f282f502b205b401e8c3d016206fc03480ea8017013c0108101187a06fc62b82c1007615f4005860502d5002e008800b0042040461e81bf0076035c0e38069002e0254010810117d6315c61e8059037e050c62981e105e604cc288821a8043014c010405980b200ea010c0110076026c0e38020809f013c01d409b85be044401d80110041022e008800a807700ec00887ae8077063401d405397da040201dc1fd0023004462b8100802304c4008857d02020afc01d808b01ae2f6c6378be1037e071c078802702f2026c2ce83830caa014c1a380a30a62015c1f140a382022fb401d81010116026c2ce8c6f17b60afc5f080f101ae071c0df80270afa0e0c62087ac813700442be8c1102022fb40808011011600ec15f8bdb037e05e46378be101e2035c0e380270afa01a41c787ad0136154c2108419014601940b482f3026625aa04dcbe10276322c2388493070a15bc32a8095832a028a040c00d0101022e008804f0202022c04a8230811704045f680b90202003c01d820b036602543d6819f011604b440f81a9083a32fc3238185028e27d429e88751255022e080803b0416025400881c7037e022c1d98beb1236043c034409582022fb4080803d0f59022e0c08203030a054c0c44081803e0e54443407b9aae214c23b403b829e0046098803b08c6040415f857d02b2004406b8bdb011606fc034807b0b3a0df4246407b80f604040088bdb037e05645f680d700d206cc04580ad0076003c05c80ab078211d4096841d0352006c2458327197d006e4c88467133900460808bed015a00ec05c8231041606cc008801b00fe02c410e8095018a1b540e9812d07f61c52008c07b041606fc0d980ad020208c40cf8bed0172056401d8069013602040668011018a0ecc20e81a9025a003c10481471a5d026e0d98bed0172118c00782bf021604846168141013604b420e81a9020a0bcc19585b103e902b6080803b08c600f40b0873080f701ec06b808b189a02e40808bed00f62f6c00081b3015706241018185030e05fc10a836311b102764b4846712bd004606d8175178202ac4f48011051a2364244811f139d01ee0808159041606fc5f5810b015a01ec03e80e903f60272056c15917da085a04ac72508ce1cda01dc10117da00ea038ccb50295016e25e84e4807704c408081590076035c5ed81bf00d202e4637810b00b606cc045800f057e15f404a859d02be01c40d280ad0c72160c26a40958afa067c2d086770c9202540d580bf1902281a04ac19f0b4219d44fa867d0b86025410181c9078211d424580b70fbe34c43ec40958b4219d431e86770c92134461b84d509ae12ec0c28387078211d41c2860509160e6c502844f1441016e5ed80d7057e15f4083403b826202e404a8101001e0b840f882d10462067c2d0867513ea00ec0bf80bf142a281c4ad8933065a336c650848b18aa03fa01dc19f0b4219d44fa867d0b8600ec0e4805b016f121c100854f10cd016e3ef80e70efd00ee0cf85a10cea27d433e85c30ca219dc32480b7090e122406e811303420c4c06189570c26111c25e84f70aca00ec02d84e2834318fc66d8235045a0612089c649034207b40c4886d09ee08d45e18387081e153206ec233047224d406e8930816f067c2d0867513ea19f42e186510cee08ec08980e70626030c3c880b70c22111c25e853b066230040ea84e481cf039c31f8cdb030a08b43f041138cae19240d081ed03121d8c27b8bc302260e1c207854d0fd108ee11982390f061e0406ec53b0a9d02560988101007a04040078095015a069431c858301b902560808159001e1eb405681a51ae619dc324809509ed08d607f854f046a215211cc927090e1dea11ac8690c7e) (ReplayFast.packedGroup 6 0x12ec0088033090e1d42008c5f3036e171a000cbed0016003c2d0867513ea0afc000857d17b6319405080cd0216004400a85130032121c3a2401982ae006200ac0eb01f600ea003cbed000e0c440394007801605ca002c7930006003c01e8015000a00942d086770c9202dc18688a1090e06343b24005802a002401581e50036223c001800f007a01d433b863b0c92001400380f300bd001e010800f007a166c0018859037213540038958800b001426b401b8006003c01e80750cfa170c0f2859b061a009c00d805f00ba078c1468bc3090e094c20787651156039c06440278a1e055a00dc30d059a06bc427854f0a72001c45540158012000c0078015007a00942d086770c9201dc05b401583ca0004077800f0006166c01e80150042006c26a8007038500862c08d6c8037005440781b9008d001600284ce802b00f403a867513ea19dc1868399000e08dc0e788a5025e0382003c52d000d002602c8bed00160312002c561061a06e416a844310b1000e05c800900fa0014001800b002a14d466081de802b000c0048001016231ac0118c3d0366002c00780150232083c18880bf09aa1c2200ac0030012000405880b3187a002c0a886d511010026001857d002a304405c8003001e2fac61e81c1001215f4025810b002a2d8429a81b30042006a011c0010016012200dc001033e006c26a89b701ba26fa00dc001033e009c40f801b041a07e40718cbf06c6199a00ac0b9001e000c5f58c3d038200245f681b30002002c02080030afa0f7c007800317d630f40e0800902162fb40d9804b00420004005819f002a168433b864909ae048c06a80dd0622076c4c04015801600e2002c00319960012004c10b00960afc2be80ad01ea03e2002c00317da1eb2001c005032e000c00b818b0009000e0018005001e07c41508923005200242cd81e50176244c08188c503660cf408a84d9048e1cc42378045172a09145ce811709aa16042c28a1f08fe27b2004c003000a0a840c189230b12003c0188023001203a4115803703ee0e3c0298123006a2ec416a813d16b900262c481f71246003c0d980350a6a1d4c09b81c50366042409482a10052060c1b08247001e12f42c18cc509aa19dc33e86490ca2134c1c3802d045200bc0e98009012e216c00a819307360844032402d82521674036810500ca05b40ce86f9005a0ef4400402f8656160c22281f1001e08a40e982ef002a016c1cd83fd005e295c598811d04e215d41488c6d0c06122c317804c806f04240c98036806b07dc035812300a9008e00280310212000c0c18589006a14d43a98023029200de6668064804700140188183001e06cc01180dd0316069201ac0050062000c01a818b014900d6007892300d6060c0d980230b4219dc3248c3700a1008e084812908c6008c0c98035020a05040c58a38806b04a4396819d11ce12343f983a500c100c60018005006a14d4007873108de00c201ac2a10e62003c237858908460e3c5d88067024500a60ee81bd044900163c9802903ca000c08a8004805b043401f4005805a0634016802903ca166c002402d8006003c02c846f040a2f1a014c02d02be1e4c014853300060a942ac40298f260094001800f007a000403a86770cfa192432885c3006a06cc02e82d7005214ec02d80631a6d00d602e8c37005100c659385a4805b1d740f880ef0006091c007802d079e024c3938bc7164e29cc09f804f14ad00b601a802d02ba049a016c03501de1c9c094859d0006003c000806b0b4219dc32480310366052401b80fd019e1cac0168796807f1cb40658226806f07840d640358eba0094001800f010a03bc01a82a500b200fc0d9803709aa22ac18681bb1a3900de152806e8063135c64080310156121469d403581de003c01a809a8063253c45b4003806200dc0014041807206242c084d5030100e6061881e80672564188883c804f000404e8311004d000e019819700061e4a019c0410062043c0208039006501262c0858512d20c44423403997d60afc16c81c10afa166c025810b01f600e2020c0030062010429980490eba0aa46868183067a015c2ad4049800601240514041998601a2019c0030a2500c60018514802f05cc1878086800700c4001850f0a66063406b811a800700c40cb85110062005c0f2859d08da04a437685af178a1174001849903ae0102018c017006200cc686833f067a330c0c98065199a0122019c031002e144405d81e512460a842ce81290e5a05b437c82c9009214d43a980331a9e00fc04882188067144408683a9006501260c5811a806301ec0188049054a084c005803f01dd00c600b804900f6143c00580ed02ba0a9429a808104d2098c048803081031cb4164856d0b3a05b42d781c50102154c04640318dda1cb40448c4d0061020610980990dd901ee00b8129009214d428881e518ba0b8a035c5810b06034a00bc017031601ac00b800b007a063403d8093079e07c4123846f178e29bc0278a5280f7088410f803e80d7005c0c5800b00b30164186815480b3227c24288a08093002c04d40458a5e001a00bc0171246065c02285350092166c0f280bb02da01ac02c81bd038a086202cc2a103ca14d4111826300b200c409a82e280d707942cd8006809314d40c185110e3e330c19e80da808b06c400bc0ff0b36079407b8005800a)) (q (ReplayFast.packedGroup 3 0xf940a28428800b0004005817d0dfd000605c80010006001404f800b02b50016002815f000100163ae800102be03bc0c6800100121c9c0028077002600440c740138006003c37d86770c92185405b81e50dda16bc396832b045e0ae42f0831b0916010a008c095199a022c03840098002057c04d40058592031a000c009000a008c5f68001103e002c0098011090e1e12008c00f0b4219dc324800b0006216428081b50d62255c0198387098617cc2a6801101b2197463240138256205a000c00500160004188882308ce2092000c00517da002c1888023001e168433b86490012001c00180010366004c69084d509a2) (q (ReplayFast.packedGroup 2 0x594000c00300020342001c1630003000405980a700f2003403e801d0006003c00281cb000e30f403480090322046c66082b30105001e0018001001a007400281cb187a005c0c5800680131aec18786c4800f0004002800700d100160048197000900260008005001a02d4053807f00f2007c0c5811b072a) (ReplayFast.packedGroup 1 0x10100062fb400180b9001600040b3800506220722001c003000e00040724003832e000a003c0011365001600081fe8007000c00089a28007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17736 : (runProg 6 (evenMask 217) (s17736,get4 s17736 0) p17736).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h64 h76 h80 h94 h100 h106 h109 h114 h119 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s17736 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5081,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u28 Z981 28),(R (R (R Z5777 u106 106) u114 114) u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,(R u71 Z2007 71),Z3534⟩,⟨⟨Z247,Z5320,Z247,Z247⟩,⟨(R u71 Z1161 71),Z6178,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u62 (R u46 Z2362 46) 62),Z3866⟩,⟨⟨Z459,(R (R (R Z5448 u36 36) u100 100) u114 114),Z459,Z459⟩,⟨(R u28 Z1396 28),Z6606,(R u28 Z1396 28),(R u28 Z1396 28)⟩,Z2670,(R Z4430 u106 106)⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R (R Z5658 u36 36) u100 100),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R u65 Z1703 65),Z7518,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z3019 57),Z4974⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5127 u36 36) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1015,Z5807,Z1015,Z1015⟩,Z2076,Z3635⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5353 u36 36) u100 100) u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1219,Z6278,Z1219,Z1219⟩,(R u109 Z2438 109),Z4080⟩,⟨⟨(R u76 Z522 76),Z5505,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1490,Z6678,Z1490,Z1490⟩,(R (R Z2766 u119 119) u125 125),(R Z4564 u106 106)⟩,⟨⟨(R u1 Z823 1),(R (R Z5679 u36 36) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1789 u36 36),Z7723,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R (R Z3092 u58 58) u64 64),(R (R Z4995 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5155 u106 106) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1072,Z5966,Z1072,Z1072⟩,(R u46 Z2154 46),Z3722⟩,⟨⟨(R u71 Z332 71),(R (R Z5376 u106 106) u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1268 121),Z6406,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u57 Z2518 57),Z4148⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z5593 u36 36) u100 100),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1586,Z6957,Z1586,Z1586⟩,Z2850,(R Z4668 u124 124)⟩,⟨⟨Z895,(R (R (R Z5703 u36 36) u100 100) u124 124),Z895,Z895⟩,(R u109 Z1902 109),Z3328,(R Z5016 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5258 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1123 u94 94),Z6054,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2241,Z3823⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5405 u114 114),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1341,Z6486,Z1341,Z1341⟩,Z2632,Z4280⟩,⟨⟨Z705,Z5618,Z705,Z705⟩,⟨Z1606,Z7179,Z1606,Z1606⟩,(R u57 Z2945 57),(R Z4935 u124 124)⟩,⟨⟨Z948,Z5746,Z948,Z948⟩,Z1963,Z3413,Z5047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5087,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z987 28),(R (R Z5781 u106 106) u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,(R u71 Z2018 71),Z3550⟩,⟨⟨Z288,(R Z5330 u106 106),Z288,Z288⟩,⟨(R u71 Z1172 71),Z6198,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u62 (R u46 Z2368 46) 62),Z3881⟩,⟨⟨(R u76 Z467 76),(R Z5464 u106 106),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u28 Z1403 28),Z6622,(R u28 Z1403 28),(R u28 Z1403 28)⟩,Z2679,Z4456⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R (R (R Z5665 u36 36) u100 100) u106 106),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1729,Z7553,Z1729,Z1729⟩,(R u57 Z3029 57),(R Z4981 u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5132 u36 36) u100 100) u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1021 u92 92),(R Z5840 u114 114),(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R Z2081 u100 100),Z3647⟩,⟨⟨(R u71 Z319 71),(R (R Z5358 u36 36) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1223,Z6354,Z1223,Z1223⟩,(R u109 Z2443 109),Z4096⟩,⟨⟨(R u76 Z529 76),Z5514,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6698 u119 119),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R Z2771 u119 119) u125 125),(R Z4576 u106 106)⟩,⟨⟨(R u65 Z851 65),(R (R Z5690 u36 36) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1805,Z7730,Z1805,Z1805⟩,Z3231,(R (R (R Z5000 u36 36) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5176 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,Z5986,Z1077,Z1077⟩,Z2196,Z3776⟩,⟨⟨(R u7 Z337 7),(R (R Z5380 u106 106) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),Z6426,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u121 Z2550 121),Z4204⟩,⟨⟨(R u109 Z629 109),(R (R Z5597 u36 36) u100 100),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1591,Z6990,Z1591,Z1591⟩,Z2888,(R Z4911 u106 106)⟩,⟨⟨(R Z912 u114 114),(R (R (R Z5707 u36 36) u100 100) u124 124),(R Z912 u114 114),(R Z912 u114 114)⟩,(R u109 Z1911 109),Z3353,(R Z5020 u106 106)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z5272 u106 106),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1128 u94 94),Z6074,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2248,Z3829⟩,⟨⟨(R u1 Z389 1),(R (R Z5419 u36 36) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1347 28),Z6514,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2649,(R Z4306 u124 124)⟩,⟨⟨(R u7 Z722 7),Z5624,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z7262,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,(R u121 Z2951 121),(R Z4942 u106 106)⟩,⟨⟨Z961,(R Z5758 u106 106),Z961,Z961⟩,(R Z1975 u110 110),Z3427,Z5053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5105 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z999,(R Z5785 u106 106),Z999,Z999⟩,(R Z2053 u36 36),Z3581⟩,⟨⟨Z292,Z5341,Z292,Z292⟩,⟨Z1204,Z6218,Z1204,Z1204⟩,(R u109 Z2428 109),Z3885⟩,⟨⟨(R u76 Z480 76),(R Z5470 u106 106),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 Z1412 28),Z6646,(R u28 Z1412 28),(R u28 Z1412 28)⟩,(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R Z4488 u36 36) u100 100)⟩,⟨⟨(R u80 Z800 80),(R (R (R Z5669 u36 36) u100 100) u106 106),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z7563 u119 119),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,(R u57 Z3034 57),Z4986⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5137 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1038,(R Z5845 u124 124),Z1038,Z1038⟩,(R u121 (R u109 Z2121 109) 121),Z3663⟩,⟨⟨(R u71 Z324 71),(R (R Z5362 u36 36) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1229,Z6374,Z1229,Z1229⟩,Z2459,Z4108⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z5546 u106 106),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1568,Z6837,Z1568,Z1568⟩,(R u126 Z2812 126),(R Z4586 u106 106)⟩,⟨⟨Z859,(R (R (R Z5695 u36 36) u100 100) u114 114),Z859,Z859⟩,⟨(R Z1816 u100 100),Z7813,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R (R Z3235 u61 61) u64 64),Z5007⟩⟩,⟨⟨⟨Z87,Z5218,Z87,Z87⟩,⟨(R (R Z1098 u30 30) u54 54),Z6010,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2212,Z3784⟩,⟨⟨(R u7 Z344 7),Z5385,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1288,Z6442,Z1288,Z1288⟩,(R (R Z2582 u54 54) u58 58),(R Z4248 u124 124)⟩,⟨⟨(R u109 Z641 109),(R Z5608 u106 106),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1597,Z7032,Z1597,Z1597⟩,(R (R Z2904 u54 54) u64 64),Z4917⟩,⟨⟨(R Z916 u114 114),(R Z5713 u106 106),(R Z916 u114 114),(R Z916 u114 114)⟩,Z1925,Z3372,(R Z5027 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5296 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),Z6090,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u109 Z2336 109),Z3837⟩,⟨⟨(R u65 Z418 65),Z5434,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1384,(R Z6530 u119 119),Z1384,Z1384⟩,(R Z2661 u119 119),(R Z4330 u106 106)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5636 u124 124),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u1 Z1672 1),Z7290,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2956 121),Z4955⟩,⟨⟨Z970,(R Z5769 u106 106),Z970,Z970⟩,(R u7 Z1984 7),Z3488,Z5058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5118,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1006,(R Z5796 u114 114),Z1006,Z1006⟩,Z2064,Z3613⟩,⟨⟨Z296,(R Z5346 u114 114),Z296,Z296⟩,⟨Z1210,Z6238,Z1210,Z1210⟩,Z2433,Z4068⟩,⟨⟨(R Z515 u12 12),(R Z5488 u114 114),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6662,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R Z2740 u54 54) u61 61),(R (R (R Z4508 u36 36) u100 100) u124 124)⟩,⟨⟨(R u80 Z808 80),(R (R (R Z5674 u36 36) u100 100) u114 114),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R (R (R Z1764 u100 100) u106 106) u114 114),Z7641,(R (R (R Z1764 u100 100) u106 106) u114 114),(R (R (R Z1764 u100 100) u106 106) u114 114)⟩,(R u121 Z3058 121),Z4990⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5151 u106 106) u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1053,(R Z5868 u124 124),Z1053,Z1053⟩,(R u121 (R u109 Z2128 109) 121),Z3696⟩,⟨⟨(R u71 Z328 71),Z5370,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1235,Z6390,Z1235,Z1235⟩,(R (R Z2501 u110 110) u128 128),Z4120⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R (R (R Z5588 u36 36) u100 100) u106 106),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1582,Z6913,Z1582,Z1582⟩,Z2827,(R Z4614 u124 124)⟩,⟨⟨Z882,(R (R Z5699 u36 36) u100 100),Z882,Z882⟩,⟨(R Z1895 u45 45),(R Z7845 u119 119),(R Z1895 u45 45),(R Z1895 u45 45)⟩,(R (R Z3260 u125 125) u128 128),Z5011⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5237 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,(R Z6026 u119 119),Z1105,Z1105⟩,Z2233,Z3805⟩,⟨⟨(R u71 Z364 71),(R Z5397 u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1336 u92 92) u94 94),Z6462,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,Z2613,(R (R Z4266 u36 36) u100 100)⟩,⟨⟨Z657,(R Z5613 u106 106),Z657,Z657⟩,⟨Z1602,Z7126,Z1602,Z1602⟩,(R (R Z2926 u119 119) u128 128),Z4924⟩,⟨⟨Z941,Z5718,Z941,Z941⟩,(R u46 Z1942 46),Z3382,(R Z5042 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5315 u36 36) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),Z6142,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R (R u109 Z2345 109) u110 110) u125 125),Z3860⟩,⟨⟨(R u65 Z430 65),(R (R Z5443 u36 36) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1391 u92 92),Z6586,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R Z2665 u119 119),(R Z4384 u106 106)⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5653 u36 36) u100 100) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),Z7388,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2963 121),Z4965⟩,⟨⟨Z976,(R Z5773 u106 106),Z976,Z976⟩,(R u7 Z1993 7),Z3505,(R (R Z5076 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5082 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u28 Z984 28),(R (R Z5778 u106 106) u114 114),(R u28 Z984 28),(R u28 Z984 28)⟩,(R u71 Z2010 71),Z3545⟩,⟨⟨Z268,(R Z5321 u114 114),Z268,Z268⟩,⟨(R u71 Z1163 71),Z6182,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u62 (R u46 Z2364 46) 62),Z3868⟩,⟨⟨Z460,(R (R Z5451 u36 36) u100 100),Z460,Z460⟩,⟨(R u28 Z1398 28),Z6610,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2671,(R Z4432 u106 106)⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R (R Z5660 u36 36) u100 100),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R u65 Z1704 65),Z7520,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z3020 57),Z4978⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5128 u36 36) u100 100) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1017 u92 92),Z5810,(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R Z2077 u100 100),Z3642⟩,⟨⟨(R u7 Z314 7),(R (R Z5354 u36 36) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1220,Z6286,Z1220,Z1220⟩,(R u109 Z2439 109),(R Z4082 u106 106)⟩,⟨⟨(R u76 Z523 76),(R Z5506 u124 124),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6682,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R Z2767 u119 119) u125 125),(R (R Z4566 u106 106) u114 114)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5687 u36 36) u100 100) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1790 u36 36),Z7725,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u126 Z3204 126),(R (R (R Z4996 u36 36) u100 100) u114 114)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5156 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1074,Z5974,Z1074,Z1074⟩,(R Z2160 u58 58),Z3756⟩,⟨⟨(R u71 Z333 71),(R Z5377 u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1270 121),Z6414,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u121 Z2544 121),(R Z4152 u106 106)⟩,⟨⟨Z599,(R (R Z5594 u36 36) u100 100),Z599,Z599⟩,⟨Z1588,Z6978,Z1588,Z1588⟩,Z2878,Z4908⟩,⟨⟨Z901,(R (R Z5704 u36 36) u100 100),Z901,Z901⟩,Z1903,Z3335,(R Z5017 u106 106)⟩⟩,⟨⟨⟨Z141,(R Z5268 u106 106),Z141,Z141⟩,⟨(R Z1124 u94 94),Z6058,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2242,Z3824⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5410 u124 124),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u28 Z1342 28),(R Z6490 u119 119),(R u28 Z1342 28),(R u28 Z1342 28)⟩,Z2634,(R Z4290 u114 114)⟩,⟨⟨(R u7 Z716 7),Z5620,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u28 Z1611 28),Z7185,(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R u57 Z2946 57),Z4936⟩,⟨⟨Z950,(R Z5754 u106 106),Z950,Z950⟩,(R Z1971 u110 110),Z3415,(R Z5049 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5089,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u28 Z988 28),(R Z5782 u106 106),(R u28 Z988 28),(R u28 Z988 28)⟩,(R u71 Z2021 71),Z3551⟩,⟨⟨Z289,Z5333,Z289,Z289⟩,⟨Z1182,Z6202,Z1182,Z1182⟩,Z2401,Z3882⟩,⟨⟨(R u76 Z469 76),(R Z5466 u106 106),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u28 Z1405 28),(R Z6626 u119 119),(R u28 Z1405 28),(R u28 Z1405 28)⟩,Z2681,(R Z4462 u124 124)⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R (R (R (R Z5666 u36 36) u100 100) u106 106) u114 114),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R Z1734 u36 36),Z7557,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u57 Z3030 57),Z4982⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5133 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1022 u92 92),(R (R Z5841 u114 114) u124 124),(R Z1022 u92 92),(R Z1022 u92 92)⟩,(R Z2082 u100 100),Z3649⟩,⟨⟨(R u71 Z320 71),(R (R Z5359 u36 36) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1224,Z6358,Z1224,Z1224⟩,Z2444,(R Z4098 u114 114)⟩,⟨⟨Z535,(R (R (R Z5522 u36 36) u100 100) u106 106),Z535,Z535⟩,⟨Z1553,(R Z6710 u119 119),Z1553,Z1553⟩,(R u126 Z2800 126),(R Z4580 u106 106)⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5691 u36 36) u100 100) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1808,Z7772,Z1808,Z1808⟩,(R (R Z3232 u61 61) u64 64),(R Z5002 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5192 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,Z5994,Z1079,Z1079⟩,Z2198,Z3778⟩,⟨⟨(R u7 Z338 7),(R Z5381 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),Z6430,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u121 Z2551 121),(R (R Z4208 u36 36) u100 100)⟩,⟨⟨(R u109 Z632 109),(R Z5598 u106 106),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1592,Z7012,Z1592,Z1592⟩,Z2897,Z4912⟩,⟨⟨(R Z913 u114 114),(R Z5710 u106 106),(R Z913 u114 114),(R Z913 u114 114)⟩,(R u109 Z1914 109),Z3355,Z5022⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z5275 u106 106) u124 124),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1129,Z6078,Z1129,Z1129⟩,Z2254,Z3830⟩,⟨⟨(R u1 Z392 1),Z5430,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1349 28),Z6518,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2655,(R Z4308 u124 124)⟩,⟨⟨(R u7 Z723 7),(R Z5632 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,Z7270,Z1659,Z1659⟩,(R u121 Z2952 121),Z4945⟩,⟨⟨Z964,(R (R Z5759 u106 106) u124 124),Z964,Z964⟩,(R Z1976 u110 110),Z3428,(R Z5054 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5115 u36 36) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1000,(R (R Z5786 u106 106) u124 124),Z1000,Z1000⟩,(R Z2055 u36 36),Z3582⟩,⟨⟨Z293,(R Z5342 u106 106),Z293,Z293⟩,⟨Z1205,Z6222,Z1205,Z1205⟩,(R u109 Z2429 109),Z4056⟩,⟨⟨(R Z491 u106 106),(R (R Z5471 u106 106) u124 124),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u28 (R Z1415 u12 12) 28),(R Z6650 u119 119),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R (R Z4492 u36 36) u100 100) u114 114)⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R (R (R (R Z5670 u36 36) u100 100) u106 106) u124 124),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R (R Z1761 u100 100) u114 114),Z7586,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u121 Z3055 121),Z4987⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5138 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1044,(R Z5848 u124 124),Z1044,Z1044⟩,(R u121 Z2123 121),Z3689⟩,⟨⟨(R u71 Z325 71),(R Z5363 u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1231,Z6378,Z1231,Z1231⟩,(R u80 Z2487 80),Z4112⟩,⟨⟨(R u76 Z574 76),(R Z5548 u106 106),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1574,Z6852,Z1574,Z1574⟩,(R u126 Z2813 126),(R Z4588 u106 106)⟩,⟨⟨Z864,(R (R (R (R Z5696 u36 36) u100 100) u114 114) u124 124),Z864,Z864⟩,⟨Z1871,(R Z7814 u119 119),Z1871,Z1871⟩,Z3256,Z5008⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5219,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6014,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2220,Z3789⟩,⟨⟨(R u71 Z361 71),Z5387,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1290 28),(R Z6446 u119 119),(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R Z2584 u58 58),Z4254⟩,⟨⟨(R u109 Z644 109),(R Z5610 u106 106),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1598,(R Z7033 u119 119),Z1598,Z1598⟩,Z2916,(R Z4919 u124 124)⟩,⟨⟨Z917,(R Z5714 u106 106),Z917,Z917⟩,Z1928,Z3373,Z5037⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5311,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),Z6094,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u109 Z2339 109),Z3854⟩,⟨⟨(R u65 Z421 65),Z5436,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1388 u92 92),Z6570,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R Z2662 u119 119),(R Z4332 u106 106)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5637,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1689 65),Z7316,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2957 121),(R Z4956 u106 106)⟩,⟨⟨(R u28 Z972 28),(R Z5770 u106 106),(R u28 Z972 28),(R u28 Z972 28)⟩,(R u7 Z1986 7),Z3498,Z5073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5120,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1008,Z5799,Z1008,Z1008⟩,Z2070,Z3619⟩,⟨⟨Z297,(R Z5350 u124 124),Z297,Z297⟩,⟨Z1212,Z6242,Z1212,Z1212⟩,Z2434,Z4070⟩,⟨⟨(R Z517 u12 12),(R Z5492 u124 124),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6666,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R Z2741 u54 54) u61 61),(R Z4516 u106 106)⟩,⟨⟨Z811,(R (R Z5676 u36 36) u100 100),Z811,Z811⟩,⟨Z1765,(R Z7659 u119 119),Z1765,Z1765⟩,(R u121 Z3059 121),(R (R Z4991 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5152 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1054,Z5954,Z1054,Z1054⟩,(R u46 Z2141 46),Z3708⟩,⟨⟨(R u71 Z329 71),(R Z5371 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1239 57),Z6394,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2507,Z4124⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R (R Z5589 u36 36) u100 100),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1583,Z6915,Z1583,Z1583⟩,Z2830,Z4620⟩,⟨⟨Z885,(R (R (R Z5700 u36 36) u100 100) u124 124),Z885,Z885⟩,⟨(R Z1897 u45 45),Z7849,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R (R (R Z3261 u119 119) u125 125) u128 128),(R Z5012 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5240,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1106,Z6030,Z1106,Z1106⟩,Z2236,Z3806⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z5398,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R Z1337 u92 92) u94 94),Z6474,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,Z2619,(R (R Z4268 u36 36) u100 100)⟩,⟨⟨(R u80 Z680 80),(R Z5614 u106 106),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1603,Z7148,Z1603,Z1603⟩,(R (R Z2928 u119 119) u128 128),(R (R Z4925 u36 36) u100 100)⟩,⟨⟨Z942,(R Z5732 u114 114),Z942,Z942⟩,Z1951,Z3385,(R Z5044 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5316,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),Z6146,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R (R u109 Z2346 109) u110 110) u125 125),Z3861⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5444 u36 36) u100 100) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1392 u92 92),Z6594,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2666,Z4396⟩,⟨⟨(R u71 Z746 71),(R (R Z5654 u36 36) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),Z7393,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R u121 Z2964 121) u125 125),Z4966⟩,⟨⟨(R u28 Z978 28),(R (R Z5774 u106 106) u114 114),(R u28 Z978 28),(R u28 Z978 28)⟩,(R u7 Z1995 7),Z3517,Z5077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5085,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u28 Z985 28),(R Z5779 u106 106),(R u28 Z985 28),(R u28 Z985 28)⟩,(R u71 Z2012 71),Z3546⟩,⟨⟨Z269,Z5324,Z269,Z269⟩,⟨(R u71 Z1167 71),Z6186,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u62 (R u46 Z2365 46) 62),Z3875⟩,⟨⟨(R Z461 u12 12),(R (R (R Z5452 u36 36) u100 100) u124 124),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 Z1399 28),Z6614,(R u28 Z1399 28),(R u28 Z1399 28)⟩,Z2675,Z4436⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R (R (R Z5661 u36 36) u100 100) u124 124),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1706,Z7535,Z1706,Z1706⟩,(R u57 Z3021 57),(R (R Z4979 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5129 u36 36) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1018 u92 92),(R Z5838 u114 114),(R Z1018 u92 92),(R Z1018 u92 92)⟩,(R Z2078 u100 100),Z3644⟩,⟨⟨(R u7 Z317 7),(R (R Z5356 u36 36) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1221,(R Z6290 u119 119),Z1221,Z1221⟩,(R u109 Z2440 109),(R Z4084 u106 106)⟩,⟨⟨(R u76 Z525 76),(R (R Z5509 u36 36) u100 100),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6686 u119 119),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R (R Z2769 u119 119) u125 125),(R Z4572 u106 106)⟩,⟨⟨(R u65 Z843 65),(R (R Z5688 u36 36) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1802,Z7728,Z1802,Z1802⟩,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R Z4997 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5163 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1075,Z5978,Z1075,Z1075⟩,Z2189,Z3763⟩,⟨⟨Z334,(R Z5378 u106 106),Z334,Z334⟩,⟨(R u121 Z1271 121),Z6418,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u121 Z2547 121),Z4192⟩,⟨⟨Z602,(R (R Z5595 u36 36) u100 100),Z602,Z602⟩,⟨Z1589,Z6980,Z1589,Z1589⟩,Z2884,(R (R Z4909 u36 36) u100 100)⟩,⟨⟨Z902,(R (R (R Z5705 u36 36) u100 100) u124 124),Z902,Z902⟩,(R u109 Z1905 109),Z3351,(R Z5018 u106 106)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5270 u106 106),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1126 u94 94),Z6066,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2243,Z3826⟩,⟨⟨(R u71 Z370 71),(R Z5415 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 Z1344 28),Z6502,(R u28 Z1344 28),(R u28 Z1344 28)⟩,Z2635,Z4296⟩,⟨⟨(R u7 Z719 7),Z5622,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z7186,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4940 u36 36) u100 100)⟩,⟨⟨Z952,(R (R Z5755 u106 106) u114 114),Z952,Z952⟩,(R Z1972 u110 110),Z3422,Z5050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5092 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u28 Z990 28),(R Z5783 u106 106),(R u28 Z990 28),(R u28 Z990 28)⟩,(R Z2024 u119 119),Z3563⟩,⟨⟨Z290,(R Z5338 u124 124),Z290,Z290⟩,⟨Z1197,Z6206,Z1197,Z1197⟩,Z2407,Z3883⟩,⟨⟨(R u76 Z477 76),(R (R Z5467 u106 106) u114 114),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u28 Z1407 28),Z6634,(R u28 Z1407 28),(R u28 Z1407 28)⟩,Z2684,(R (R (R Z4474 u36 36) u100 100) u106 106)⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R (R (R Z5667 u36 36) u100 100) u106 106),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R Z1735 u36 36),Z7561,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u57 Z3031 57),Z4984⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5135 u36 36) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,(R Z5842 u114 114),Z1023,Z1023⟩,Z2083,Z3651⟩,⟨⟨(R u71 Z321 71),(R (R Z5360 u36 36) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1226,Z6366,Z1226,Z1226⟩,Z2452,Z4104⟩,⟨⟨Z538,(R (R Z5525 u36 36) u100 100),Z538,Z538⟩,⟨Z1557,Z6807,Z1557,Z1557⟩,(R u126 Z2806 126),(R (R Z4582 u106 106) u124 124)⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5693 u36 36) u100 100) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1813 u100 100),Z7792,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R (R Z3233 u61 61) u64 64),Z5005⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5196 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,Z5998,Z1082,Z1082⟩,Z2207,Z3780⟩,⟨⟨(R u7 Z340 7),Z5383,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1279 121),Z6434,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2576,(R Z4214 u106 106)⟩,⟨⟨(R u109 Z635 109),Z5601,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1594,Z7023,Z1594,Z1594⟩,(R (R Z2899 u54 54) u64 64),Z4914⟩,⟨⟨(R Z914 u114 114),(R (R Z5711 u106 106) u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,Z1920,Z3357,(R Z5023 u114 114)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z5276 u106 106),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u7 Z1132 7),Z6082,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u76 Z2275 76),Z3833⟩,⟨⟨(R u1 Z398 1),(R (R Z5431 u36 36) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,Z6522,Z1358,Z1358⟩,Z2659,Z4310⟩,⟨⟨(R u7 Z725 7),Z5633,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),Z7283,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2953 121),(R Z4950 u124 124)⟩,⟨⟨Z966,(R Z5760 u106 106),Z966,Z966⟩,Z1977,Z3430,Z5055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5116,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1002,(R Z5787 u106 106),Z1002,Z1002⟩,Z2058,Z3591⟩,⟨⟨Z294,Z5343,Z294,Z294⟩,⟨Z1207,Z6226,Z1207,Z1207⟩,(R u109 Z2430 109),Z4062⟩,⟨⟨Z493,(R Z5472 u106 106),Z493,Z493⟩,⟨Z1447,Z6654,Z1447,Z1447⟩,(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R Z4504 u36 36) u100 100)⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R (R (R Z5671 u36 36) u100 100) u106 106),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),Z7628,(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,(R u121 Z3056 121),Z4988⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5148 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1046,Z5849,Z1046,Z1046⟩,(R u121 Z2125 121),Z3690⟩,⟨⟨(R u71 Z326 71),Z5366,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1232,Z6382,Z1232,Z1232⟩,(R u80 Z2489 80),(R Z4114 u124 124)⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z5550 u106 106),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1580,Z6878,Z1580,Z1580⟩,(R u126 Z2818 126),Z4594⟩,⟨⟨Z877,(R (R (R Z5697 u36 36) u100 100) u114 114),Z877,Z877⟩,⟨(R Z1893 u45 45),Z7838,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R (R (R Z3258 u119 119) u125 125) u128 128),Z5009⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5225 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6018,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2222,Z3801⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z5388 u124 124),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u28 Z1302 28),Z6450,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R (R Z2585 u54 54) u58 58),Z4262⟩,⟨⟨Z646,(R (R Z5611 u106 106) u114 114),Z646,Z646⟩,⟨Z1600,Z7051,Z1600,Z1600⟩,Z2923,Z4922⟩,⟨⟨Z938,(R (R Z5715 u106 106) u124 124),Z938,Z938⟩,Z1931,Z3375,Z5038⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5313,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),(R Z6098 u119 119),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R (R u109 Z2342 109) u110 110) u125 125),Z3858⟩,⟨⟨(R u65 Z422 65),(R Z5437 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1389 u92 92),Z6578,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2663,(R Z4362 u124 124)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5650 u124 124),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1692 65),Z7367,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2961 121),Z4957⟩,⟨⟨Z973,(R Z5771 u106 106),Z973,Z973⟩,(R u7 Z1987 7),Z3500,Z5074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5125 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1009,(R Z5800 u124 124),Z1009,Z1009⟩,Z2071,Z3620⟩,⟨⟨(R u7 Z304 7),Z5351,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1215,Z6258,Z1215,Z1215⟩,Z2435,Z4072⟩,⟨⟨Z519,(R Z5494 u114 114),Z519,Z519⟩,⟨Z1484,(R Z6670 u119 119),Z1484,Z1484⟩,(R (R Z2744 u54 54) u61 61),(R Z4554 u106 106)⟩,⟨⟨(R u1 Z814 1),(R (R Z5677 u36 36) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1787 u36 36),Z7683,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u121 Z3060 121),(R (R (R Z4992 u36 36) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5153 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1060,Z5958,Z1060,Z1060⟩,(R u46 Z2149 46),Z3716⟩,⟨⟨(R u71 Z330 71),(R Z5373 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1248 57),(R Z6398 u119 119),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u57 Z2509 57),Z4128⟩,⟨⟨(R u76 Z587 76),(R (R Z5591 u36 36) u100 100),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1584,Z6928,Z1584,Z1584⟩,Z2836,(R Z4650 u114 114)⟩,⟨⟨Z891,(R (R Z5701 u36 36) u100 100),Z891,Z891⟩,⟨Z1898,(R Z7851 u119 119),Z1898,Z1898⟩,(R (R Z3263 u119 119) u125 125),(R Z5014 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5248 u36 36) u100 100) u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,Z6046,Z1108,Z1108⟩,Z2238,Z3809⟩,⟨⟨(R u71 Z366 71),Z5400,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1339 u94 94),Z6478,(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2620,(R Z4274 u106 106)⟩,⟨⟨(R u80 Z689 80),(R (R Z5615 u106 106) u124 124),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1604,Z7150,Z1604,Z1604⟩,(R (R Z2929 u119 119) u128 128),Z4926⟩,⟨⟨Z945,Z5733,Z945,Z945⟩,Z1954,Z3388,(R (R Z5045 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5317 u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),Z6150,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R u109 Z2347 109) u125 125),Z3862⟩,⟨⟨Z436,(R (R Z5445 u36 36) u100 100),Z436,Z436⟩,⟨Z1393,(R Z6598 u119 119),Z1393,Z1393⟩,Z2667,(R (R Z4422 u36 36) u100 100)⟩,⟨⟨(R u71 Z748 71),(R (R Z5656 u36 36) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1700 65),Z7508,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 (R u121 Z2998 121) 126),(R (R Z4967 u36 36) u100 100)⟩,⟨⟨(R u28 Z979 28),(R (R Z5775 u106 106) u114 114),(R u28 Z979 28),(R u28 Z979 28)⟩,(R u7 Z1996 7),Z3519,(R Z5078 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5086 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z986,(R Z5780 u106 106),Z986,Z986⟩,(R u71 Z2016 71),Z3547⟩,⟨⟨Z270,(R Z5325 u124 124),Z270,Z270⟩,⟨(R u71 Z1169 71),Z6190,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u62 (R u46 Z2367 46) 62),Z3880⟩,⟨⟨(R Z462 u12 12),(R Z5454 u106 106),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u28 Z1401 28),Z6618,(R u28 Z1401 28),(R u28 Z1401 28)⟩,Z2677,Z4444⟩,⟨⟨(R u80 Z794 80),(R (R (R Z5663 u36 36) u100 100) u106 106),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1712,Z7542,Z1712,Z1712⟩,(R u57 Z3022 57),Z4980⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5131 u36 36) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1020 u92 92),(R Z5839 u114 114),(R Z1020 u92 92),(R Z1020 u92 92)⟩,(R Z2079 u100 100),Z3645⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5357 u36 36) u100 100) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1222,Z6350,Z1222,Z1222⟩,(R u109 Z2441 109),Z4094⟩,⟨⟨(R u76 Z526 76),(R Z5511 u106 106),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6694,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R Z2770 u125 125),(R Z4574 u106 106)⟩,⟨⟨(R u65 Z849 65),(R (R Z5689 u36 36) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1803,(R Z7729 u119 119),Z1803,Z1803⟩,Z3211,(R (R Z4999 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5164,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,Z5982,Z1076,Z1076⟩,Z2194,Z3775⟩,⟨⟨(R u7 Z335 7),(R Z5379 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1274 121),Z6422,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u121 Z2548 121),Z4196⟩,⟨⟨(R Z621 u45 45),(R (R (R Z5596 u36 36) u100 100) u124 124),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1590,Z6988,Z1590,Z1590⟩,Z2885,Z4910⟩,⟨⟨Z904,(R (R Z5706 u36 36) u100 100),Z904,Z904⟩,(R u109 Z1908 109),Z3352,(R (R Z5019 u106 106) u124 124)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z5271 u106 106) u114 114),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1127 u94 94),Z6070,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2245,Z3828⟩,⟨⟨Z387,(R Z5417 u124 124),Z387,Z387⟩,⟨(R u28 Z1346 28),Z6506,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2637,Z4298⟩,⟨⟨(R u7 Z720 7),(R Z5623 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u80 Z1640 80),Z7246,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u121 Z2949 121),Z4941⟩,⟨⟨Z958,(R Z5756 u106 106),Z958,Z958⟩,(R Z1974 u110 110),Z3425,(R Z5052 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5100 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z997,(R (R Z5784 u106 106) u124 124),Z997,Z997⟩,Z2030,Z3564⟩,⟨⟨Z291,(R (R Z5340 u36 36) u100 100),Z291,Z291⟩,⟨Z1203,Z6214,Z1203,Z1203⟩,Z2408,Z3884⟩,⟨⟨(R u76 Z478 76),(R Z5469 u106 106),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1409 28),Z6638,(R u28 Z1409 28),(R u28 Z1409 28)⟩,Z2699,(R (R Z4486 u36 36) u100 100)⟩,⟨⟨(R u80 Z798 80),(R (R (R Z5668 u36 36) u100 100) u106 106),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R (R (R Z1759 u100 100) u106 106) u114 114),Z7562,(R (R (R Z1759 u100 100) u106 106) u114 114),(R (R (R Z1759 u100 100) u106 106) u114 114)⟩,(R u57 Z3032 57),(R Z4985 u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5136 u36 36) u100 100) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1032,Z5844,Z1032,Z1032⟩,(R u57 Z2086 57),Z3661⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5361 u36 36) u100 100) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1228,Z6370,Z1228,Z1228⟩,Z2454,Z4106⟩,⟨⟨Z545,(R (R (R Z5530 u36 36) u100 100) u124 124),Z545,Z545⟩,⟨Z1566,Z6816,Z1566,Z1566⟩,(R u126 Z2807 126),(R (R Z4584 u106 106) u124 124)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5694 u36 36) u100 100) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1814 u100 100),Z7812,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R Z3234 u61 61) u64 64),(R Z5006 u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5198 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,Z6002,Z1088,Z1088⟩,Z2210,Z3783⟩,⟨⟨(R u7 Z341 7),(R Z5384 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1280 121),Z6438,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2581 u54 54) u58 58),(R Z4216 u106 106)⟩,⟨⟨(R u109 Z638 109),Z5603,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1595,Z7027,Z1595,Z1595⟩,(R (R Z2900 u54 54) u64 64),(R Z4915 u114 114)⟩,⟨⟨(R Z915 u114 114),(R Z5712 u106 106),(R Z915 u114 114),(R Z915 u114 114)⟩,Z1924,Z3359,Z5024⟩⟩,⟨⟨⟨(R Z190 u100 100),Z5278,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u7 Z1135 7),Z6086,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R (R Z2289 u100 100) u106 106) u124 124),Z3835⟩,⟨⟨(R u65 Z415 65),(R Z5433 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1378,Z6526,Z1378,Z1378⟩,(R Z2660 u119 119),Z4318⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5634,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u1 Z1666 1),Z7285,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2955 121),(R (R Z4954 u36 36) u100 100)⟩,⟨⟨Z969,(R (R Z5768 u106 106) u114 114),Z969,Z969⟩,(R u7 Z1981 7),Z3441,(R Z5056 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5117 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1003,(R (R Z5788 u106 106) u124 124),Z1003,Z1003⟩,Z2059,Z3611⟩,⟨⟨Z295,Z5345,Z295,Z295⟩,⟨Z1209,(R Z6230 u119 119),Z1209,Z1209⟩,Z2432,Z4064⟩,⟨⟨(R Z514 u12 12),(R Z5479 u124 124),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1461,Z6658,Z1461,Z1461⟩,Z2735,(R (R (R Z4506 u36 36) u100 100) u124 124)⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R (R Z5673 u36 36) u100 100),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R (R Z1763 u106 106) u114 114),Z7639,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,(R u121 Z3057 121),(R Z4989 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5150 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1051,(R Z5852 u124 124),Z1051,Z1051⟩,(R u121 (R u109 Z2126 109) 121),Z3691⟩,⟨⟨(R u71 Z327 71),Z5368,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1233,Z6386,Z1233,Z1233⟩,(R u80 Z2498 80),(R Z4116 u124 124)⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R (R Z5587 u36 36) u100 100),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1581,(R Z6880 u119 119),Z1581,Z1581⟩,Z2826,Z4604⟩,⟨⟨Z879,(R (R Z5698 u36 36) u100 100),Z879,Z879⟩,⟨Z1894,Z7844,Z1894,Z1894⟩,(R (R (R Z3259 u119 119) u125 125) u128 128),(R Z5010 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5235 u36 36) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,Z6022,Z1103,Z1103⟩,Z2224,Z3803⟩,⟨⟨(R u71 Z363 71),Z5389,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6458,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R (R Z2586 u54 54) u58 58),Z4264⟩,⟨⟨Z652,(R Z5612 u106 106),Z652,Z652⟩,⟨Z1601,Z7091,Z1601,Z1601⟩,(R (R Z2925 u119 119) u128 128),Z4923⟩,⟨⟨Z940,(R Z5716 u106 106),Z940,Z940⟩,Z1937,Z3380,(R Z5040 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5314,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),Z6114,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R (R u109 Z2344 109) u110 110) u125 125),Z3859⟩,⟨⟨(R u65 Z424 65),(R Z5441 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1390 u92 92),Z6582,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R Z2664 u119 119),Z4366⟩,⟨⟨(R u71 Z742 71),(R Z5652 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),Z7373,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2962 121),Z4959⟩,⟨⟨(R u28 Z975 28),(R (R Z5772 u106 106) u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,(R u7 Z1992 7),Z3503,Z5075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5126,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1012,Z5801,Z1012,Z1012⟩,Z2072,Z3633⟩,⟨⟨(R u7 Z305 7),(R (R Z5352 u36 36) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1217,Z6266,Z1217,Z1217⟩,Z2437,(R (R Z4074 u36 36) u100 100)⟩,⟨⟨(R u76 Z520 76),Z5502,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1487,Z6674,Z1487,Z1487⟩,Z2751,(R Z4562 u106 106)⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5678 u36 36) u100 100) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1788 u36 36),Z7708,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u28 Z3091 28),(R (R Z4993 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5154 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1070,Z5962,Z1070,Z1070⟩,Z2151,Z3719⟩,⟨⟨(R u71 Z331 71),(R Z5375 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1265 121),Z6402,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u57 Z2512 57),Z4140⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R (R Z5592 u36 36) u100 100) u114 114),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1585,Z6955,Z1585,Z1585⟩,Z2849,(R Z4666 u124 124)⟩,⟨⟨Z892,(R (R Z5702 u36 36) u100 100),Z892,Z892⟩,(R u109 Z1899 109),Z3326,(R (R Z5015 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5251 u36 36) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,Z6050,Z1114,Z1114⟩,Z2239,Z3818⟩,⟨⟨(R u71 Z367 71),(R Z5401 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1340 u92 92) u94 94),Z6482,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,Z2623,Z4278⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5616 u106 106),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1605,Z7168,Z1605,Z1605⟩,(R Z2930 u128 128),(R Z4927 u106 106)⟩,⟨⟨Z947,(R Z5736 u124 124),Z947,Z947⟩,Z1957,Z3390,(R Z5046 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5318,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),Z6154,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u62 (R u46 Z2360 46) 62),Z3864⟩,⟨⟨Z440,(R (R Z5447 u36 36) u100 100),Z440,Z440⟩,⟨(R u28 Z1395 28),Z6602,(R u28 Z1395 28),(R u28 Z1395 28)⟩,Z2668,(R (R Z4424 u36 36) u100 100)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5657 u36 36) u100 100) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),Z7510,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z3018,(R Z4973 u114 114)⟩,⟨⟨Z980,(R (R Z5776 u106 106) u114 114),Z980,Z980⟩,(R u7 Z1997 7),Z3528,Z5079⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17736 ok17736)
