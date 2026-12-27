import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s33519 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375481) (lf 90117) (lf 90117)) (node (lf 4228112407) (lf 8043600165833586163756) (lf 4228112407) (lf 4228112407)) (node (lf 13356277897) (lf 1053965465221382240) (lf 13356277897) (lf 13356277897)) (node (lf 61030076604459) (lf 7969930263337716285448) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 614411) (lf 112159246549068) (lf 614411) (lf 614411)) (node (lf 32438613270563) (lf 918833287546896436) (lf 32438613270563) (lf 32438613270563)) (node (lf 5302214727) (lf 666609718919331852) (lf 5302214727) (lf 5302214727)) (node (lf 9224480056518695862450) (lf 8781397859094644441110) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161191059) (lf 8043618169236979400728) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 100063612010550) (lf 3959857203) (lf 3959857203)) (node (lf 52232641470535) (lf 1130494776941264932) (lf 52232641470535) (lf 52232641470535)) (node (lf 3211535) (lf 8781587035567761784900) (lf 3211535) (lf 3211535))) (node (node (lf 1677893641) (lf 810733701544968220) (lf 1677893641) (lf 1677893641)) (node (lf 1126004372998013082) (lf 8265105231896812109908) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832804045) (lf 1103500669249847366) (lf 14832804045) (lf 14832804045)) (lf 3211591))) (node (node (node (lf 1597573) (lf 702645113813434392) (lf 1597573) (lf 1597573)) (node (lf 15100813465) (lf 918828890037256236) (lf 15100813465) (lf 15100813465)) (node (lf 1777801) (lf 128650377511014) (lf 1777801) (lf 1777801)) (node (lf 9224444022773874507946) (lf 7453151215494289850380) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 774704907479523460) (lf 14630469639) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1053937981860438178) (lf 117659824472116) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 8781650092566125297862) (lf 1130512367516958732) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577642678) (lf 8781397861293667696666) (lf 16577642678) (lf 16577642678))) (node (node (lf 117108257235091) (lf 8265096191712208519192) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094074901) (lf 116560715481146) (lf 4094074901) (lf 4094074901)) (node (lf 9076798002144061571222) (lf 134701314867238) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326235)) (node (node (lf 972865490711134356) (lf 837755300651417628) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 17248542881) (lf 1053958868151599188) (lf 17248542881) (lf 17248542881)) (node (lf 123160269340878) (lf 5460866824533992112136) (lf 123160269340878) (lf 123160269340878)) (lf 3342673))) (node (node (node (lf 4630814725) (lf 85770967482396) (lf 4630814725) (lf 4630814725)) (node (lf 15235113123) (lf 119858310889516) (lf 15235113123) (lf 15235113123)) (node (lf 129207314800843) (lf 1103458883646619656) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407344681134) (lf 8191102043237306908684) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 81605370723245044590002182) (lf 7822122132363240767512) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 95119165653132) (lf 1053941276905127988) (lf 95119165653132) (lf 95119165653132)) (node (lf 5839167571) (lf 1130514567077117972) (lf 5839167571) (lf 5839167571)) (node (lf 2105589) (lf 7010528451209908797478) (lf 2105589) (lf 2105589))) (node (node (lf 7822230220957885309074) (lf 1008889886260592664) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105015642841239) (lf 1053944575440011322) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564384981) (lf 1130514568553513002) (lf 14564384981) (lf 14564384981)) (lf 3309867)) (node (node (lf 102265051635858) (lf 963856088875843612) (lf 102265051635858) (lf 102265051635858)) (node (lf 15235342531) (lf 8634085150467459645526) (lf 15235342531) (lf 15235342531)) (node (lf 123709890896033) (lf 5903633718300100444168) (lf 123709890896033) (lf 123709890896033)) (lf 3342687))) (node (node (node (lf 1237127) (lf 954862086109429812) (lf 1237127) (lf 1237127)) (node (lf 56628540137507) (lf 7896026217641687826484) (lf 56628540137507) (lf 56628540137507)) (node (lf 114912724082829) (lf 134699301601288) (lf 114912724082829) (lf 114912724082829)) (node (lf 111830139851395718072385586) (lf 8781541973183208931348) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3288604689) (lf 94568200896536) (lf 3288604689) (lf 3288604689)) (node (lf 11745452199) (lf 954863183406465078) (lf 11745452199) (lf 11745452199)) (node (lf 12544308434414017740820) (lf 1130525562327777302) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3318163) (lf 7969849217236121141290) (lf 3318163) (lf 3318163))) (node (node (lf 118209782161559) (lf 6641602571436743295004) (lf 118209782161559) (lf 118209782161559)) (node (lf 171527438237720) (lf 981896877006602316) (lf 171527438237720) (lf 171527438237720)) (node (lf 121510733373595) (lf 138003205521456) (lf 121510733373595) (lf 121510733373595)) (lf 3211577)) (node (node (lf 86322065875085) (lf 128653330300956) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747289221) (lf 123159932829786) (lf 117111747289221) (lf 117111747289221)) (node (lf 55531981545509) (lf 8191075019440519381000) (lf 55531981545509) (lf 55531981545509)) (lf 3441003)))) (node (node (node (node (lf 286727) (lf 3473785) (lf 286727) (lf 286727)) (node (lf 53328528793629) (lf 819749698234925100) (lf 53328528793629) (lf 53328528793629)) (node (lf 1777863) (lf 128657893703776) (lf 1777863) (lf 1777863)) (node (lf 131407546245291) (lf 8781623031379431981064) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 42334217805837) (lf 116557293060180) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 8043735278220454035508) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 720652914045222924) (lf 7449731143) (lf 7449731143)) (node (lf 958549) (lf 7453340372176197894166) (lf 958549) (lf 958549))) (node (node (lf 12013756563) (lf 8633913979596758794264) (lf 12013756563) (lf 12013756563)) (node (lf 12282405043) (lf 1053942375879884854) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881991) (lf 137999715532836) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326223) (lf 8191327255104513048646) (lf 3326223) (lf 3326223))) (node (node (lf 5972959257) (lf 98966515908636) (lf 5972959257) (lf 5972959257)) (node (lf 4094124061) (lf 963886876006727764) (lf 4094124061) (lf 4094124061)) (node (lf 53332690034775) (lf 1130525565817438282) (lf 53332690034775) (lf 53332690034775)) (lf 3342663))) (node (node (node (lf 1335443) (lf 963853892201398296) (lf 1335443) (lf 1335443)) (node (lf 2617548835) (lf 954857685714108460) (lf 2617548835) (lf 2617548835)) (node (lf 99739700883462732043010058) (lf 917606) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130307833036972) (lf 8781316788803793485836) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 918828892453707908) (lf 9060614244) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1417261) (lf 119858847760436) (lf 1417261) (lf 1417261)) (node (lf 62128917192721) (lf 972854493581082636) (lf 62128917192721) (lf 62128917192721)) (node (lf 1007723) (lf 8191327230915257237530) (lf 1007723) (lf 1007723))) (node (node (lf 86321931657349) (lf 954846691403137048) (lf 86321931657349) (lf 86321931657349)) (node (lf 134152566751396) (lf 981886980865081402) (lf 134152566751396) (lf 134152566751396)) (node (lf 1777753) (lf 1130512369261789222) (lf 1777753) (lf 1777753)) (lf 3178785)) (node (node (lf 1269787) (lf 8633995046589074866204) (lf 1269787) (lf 1269787)) (node (lf 17181425824) (lf 1053958868151615572) (lf 17181425824) (lf 17181425824)) (node (lf 53332690018337) (lf 630578717843881992) (lf 53332690018337) (lf 53332690018337)) (lf 3473749))) (node (node (node (lf 11074117765) (lf 10470088732) (lf 11074117765) (lf 11074117765)) (node (lf 55528894341157) (lf 1053936877919043628) (lf 55528894341157) (lf 55528894341157)) (node (lf 1053962173398221003) (lf 1130484879457419272) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 202317723467824) (lf 936825693676109836) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1433735) (lf 702645112806801432) (lf 1433735) (lf 1433735)) (node (lf 129753983254668) (lf 12080578612) (lf 129753983254668) (lf 129753983254668)) (node (lf 14698586323) (lf 1130534358286712852) (lf 14698586323) (lf 14698586323)) (node (lf 2007261) (lf 7969849215037097885734) (lf 2007261) (lf 2007261))) (node (node (lf 1237015) (lf 83570400722968) (lf 1237015) (lf 1237015)) (node (lf 135802505322647) (lf 12483231802) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101272277) (lf 1103500667370799146) (lf 15101272277) (lf 15101272277)) (lf 3178801)) (node (node (lf 119859250946194) (lf 981870487519576092) (lf 119859250946194) (lf 119859250946194)) (node (lf 1613893) (lf 117654590095446) (lf 1613893) (lf 1613893)) (node (lf 8302034753247350751392) (lf 7231799291609604079624) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3514795))) (node (node (node (lf 9739988966106397196292) (lf 12080021511) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144912193109417990) (lf 819754096281436212) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 130305886822541) (lf 1103490769484300296) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007251) (lf 8781650059574266019860) (lf 2007251) (lf 2007251))) (node (node (lf 10805715085) (lf 8043591147639215128600) (lf 10805715085) (lf 10805715085)) (node (lf 16040452263) (lf 963870382527004726) (lf 16040452263) (lf 16040452263)) (node (lf 117112149942421) (lf 1130496975293464602) (lf 117112149942421) (lf 117112149942421)) (node (lf 3514795) (lf 8781650071668893925418) (lf 3514795) (lf 3514795))) (node (node (lf 7896026202252887867526) (lf 774704904525938716) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1531963) (lf 112158239916108) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675210) (lf 138004682096688) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3359035)) (node (node (lf 720662262378037388) (lf 6862999537914772619308) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12027664488512300269574) (lf 1053962166686498906) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1603345245796859940) (lf 8191102041038283653128) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3260783)))) (node (node (node (node (lf 548875) (lf 3375485) (lf 548875) (lf 548875)) (node (lf 10625756950164884652048) (lf 8264979109117012951084) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1712325) (lf 128649974825060) (lf 1712325) (lf 1712325)) (node (lf 131407411962059) (lf 5903624713299868942348) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 112709673787525) (lf 1008923973335646294) (lf 112709673787525) (lf 112709673787525)) (node (lf 129204361732267) (lf 954862085102796852) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966989007) (lf 738667312957390860) (lf 14966989007) (lf 14966989007)) (node (lf 2023543) (lf 7674728322658879438870) (lf 2023543) (lf 2023543))) (node (node (lf 46731190509587) (lf 8265060162915189489688) (lf 46731190509587) (lf 46731190509587)) (node (lf 12550856883) (lf 12214796342) (lf 12550856883) (lf 12550856883)) (node (lf 135804250415255) (lf 1130514568150859812) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227927) (lf 8781650096957661364312) (lf 3227927) (lf 3227927))) (node (node (lf 88520954929289) (lf 100066027552796) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564735) (lf 119860995244116) (lf 1564735) (lf 1564735)) (node (lf 12913148743045081579550) (lf 1130525566220091472) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3260747))) (node (node (node (lf 1089541) (lf 1053925884748972056) (lf 1089541) (lf 1089541)) (node (lf 11208532131) (lf 116559775957036) (lf 11208532131) (lf 11208532131)) (node (lf 113813212455107) (lf 15704457322) (lf 113813212455107) (lf 113813212455107)) (node (lf 110620845065368920025317422) (lf 7231799293808627335180) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 385041) (lf 128650377510919) (lf 385041) (lf 385041)) (node (lf 33538124898341) (lf 123157382692916) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027448525) (lf 1130488178797658132) (lf 14027448525) (lf 14027448525)) (node (lf 2056411) (lf 8781623044573571514400) (lf 2056411) (lf 2056411))) (node (node (lf 117108257235077) (lf 963853889852588056) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 1053944574500438074) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 1103500667102363686) (lf 66526963769431) (lf 66526963769431)) (lf 3162407)) (node (node (lf 85231410240267290920763402) (lf 8265096193911231774748) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033730115) (lf 1053958869091172436) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457315872) (lf 7969624018563054534664) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3424599))) (node (node (node (lf 13221798021) (lf 981879282806915079) (lf 13221798021) (lf 13221798021)) (node (lf 12148056227) (lf 94566053888044) (lf 12148056227) (lf 12148056227)) (node (lf 44535388921925) (lf 1103469878763061256) (lf 44535388921925) (lf 44535388921925)) (node (lf 974931) (lf 8781623033578455236620) (lf 974931) (lf 974931))) (node (node (lf 1187857) (lf 6862963498122637312024) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 102266795671606) (lf 4228259887) (lf 4228259887)) (node (lf 14430134467) (lf 1130494776001740822) (lf 14430134467) (lf 14430134467)) (node (lf 3162371) (lf 7969930279830390702118) (lf 3162371) (lf 3162371))) (node (node (lf 47832447049751) (lf 83570400739352) (lf 47832447049751) (lf 47832447049751)) (node (lf 1107989974220161174) (lf 8634031101774372962380) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1008925627905638552) (lf 138001863180336) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3309873)) (node (node (lf 33537319477275) (lf 1008892086491807772) (lf 33537319477275) (lf 33537319477275)) (node (lf 11953868503918561476612) (lf 117655798071382) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9445746396616225063072) (lf 7969669054559328321544) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3457381))) (node (node (node (lf 1188963496839159814) (lf 963870384875814966) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 12282355879) (lf 7896044232040197341236) (lf 12282355879) (lf 12282355879)) (node (lf 8707854109071898132620) (lf 1130517864806744072) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023635) (lf 8191075027137100775446) (lf 2023635) (lf 2023635))) (node (node (lf 14027071633) (lf 810731503327019032) (lf 14027071633) (lf 14027071633)) (node (lf 62125695672337) (lf 981884782378696758) (lf 62125695672337) (lf 62125695672337)) (node (lf 9003002018649834406036) (lf 1130514567479771162) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3260681) (lf 1071975465952673840) (lf 3260681) (lf 3260681))) (node (node (lf 1677910037) (lf 774704905868115996) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550665770) (lf 13691043916) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956382669815962) (lf 1130517868833275972) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162431)) (node (node (lf 990879889489035404) (lf 8264952087519248678956) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 98531217821735768159698950) (lf 1053962167626055770) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 65428391780423) (lf 7453367386077380771848) (lf 65428391780423) (lf 65428391780423)) (lf 3408241)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 837764096207568940) (lf 10805813393) (lf 10805813393)) (node (lf 1613961) (lf 15704342628) (lf 1613961) (lf 1613961)) (node (lf 9224444023324234498250) (lf 666609713886167052) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 95118293049477) (lf 14362402902) (lf 95118293049477) (lf 95118293049477)) (node (lf 102816082649251) (lf 963869283149594676) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040714443) (lf 1103475376589717516) (lf 16040714443) (lf 16040714443)) (node (lf 7986798679) (lf 8781587010278994346006) (lf 7986798679) (lf 7986798679))) (node (node (lf 46732801187861) (lf 918817894384107544) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824083) (lf 7896161328929044070458) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068439) (lf 1103500666968145956) (lf 135804653068439) (lf 135804653068439)) (lf 3195163)) (node (node (lf 119307817394325) (lf 837755299309240348) (lf 119307817394325) (lf 119307817394325)) (node (lf 12819325111) (lf 1008922872280514644) (lf 12819325111) (lf 12819325111)) (node (lf 122610245099727) (lf 1103512765085892696) (lf 122610245099727) (lf 122610245099727)) (lf 3457357))) (node (node (node (lf 4630585349) (lf 10200743947) (lf 4630585349) (lf 4630585349)) (node (lf 11476983971) (lf 963864886311043116) (lf 11476983971) (lf 11476983971)) (node (lf 129206375243971) (lf 134703328747588) (lf 129206375243971) (lf 129206375243971)) (node (lf 16040935598) (lf 6272586616372495335436) (lf 16040935598) (lf 16040935598))) (node (node (lf 253959) (lf 983051) (lf 253959) (lf 253959)) (node (lf 11068316684945203691532) (lf 1053941275965571124) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14027432081) (lf 1130496974890811412) (lf 14027432081) (lf 14027432081)) (node (lf 208915397509180) (lf 972867685371478052) (lf 208915397509180) (lf 208915397509180))) (node (node (lf 117110136348821) (lf 8634058094784834912280) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228309015) (lf 102262098411578) (lf 4228309015) (lf 4228309015)) (node (lf 53332287332377) (lf 134701583302698) (lf 53332287332377) (lf 53332287332377)) (lf 3309863)) (node (node (lf 102814874558611) (lf 954848890426392604) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161584323) (lf 14228062292) (lf 14161584323) (lf 14161584323)) (node (lf 123710025179345) (lf 5903624711100845686792) (lf 123710025179345) (lf 123710025179345)) (lf 3473755))) (node (node (node (lf 188423) (lf 94567060602924) (lf 188423) (lf 188423)) (node (lf 12148056197) (lf 94566053969964) (lf 12148056197) (lf 12148056197)) (node (lf 1495239061920104460) (lf 1103473177297993736) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1007667) (lf 7969714097152671875092) (lf 1007667) (lf 1007667))) (node (node (lf 5435957261) (lf 774702705502683160) (lf 5435957261) (lf 5435957261)) (node (lf 7449468971) (lf 112162400469046) (lf 7449468971) (lf 7449468971)) (node (lf 46734814781461) (lf 1130512368188047382) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227907) (lf 8781623047872106397734) (lf 3227907) (lf 3227907))) (node (node (lf 84023517546408279848181766) (lf 128653061865496) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3691421721) (lf 8265105227498765598796) (lf 3691421721) (lf 3691421721)) (node (lf 12765696389844703002698) (lf 134704133701680) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3473717)) (node (node (lf 10478020867438799912972) (lf 85769960849436) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 117111747289283) (lf 117655798153302) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181492323) (lf 7969687068957837836296) (lf 7181492323) (lf 7181492323)) (lf 3424615))) (node (node (node (lf 1253513) (lf 12214255627) (lf 1253513) (lf 1253513)) (node (lf 1368201) (lf 837768494254080052) (lf 1368201) (lf 1368201)) (node (lf 5436465227) (lf 1103512759717183496) (lf 5436465227) (lf 5436465227)) (node (lf 2056371) (lf 6272640665065582018582) (lf 2056371) (lf 2056371))) (node (node (lf 1812127763) (lf 8264961083723387158552) (lf 1812127763) (lf 1812127763)) (node (lf 11216124826914795126800) (lf 1008906380142968886) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1761367) (lf 1130496975696117792) (lf 1761367) (lf 1761367)) (node (lf 3244301) (lf 8191327250706466537534) (lf 3244301) (lf 3244301))) (node (node (lf 1677910025) (lf 7527082315773431414812) (lf 1677910025) (lf 1677910025)) (node (lf 105015911276699) (lf 112158240014412) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853149) (lf 1103512763743715396) (lf 14832853149) (lf 14832853149)) (lf 3350935)) (node (node (lf 6375612447) (lf 810742498980167724) (lf 6375612447) (lf 6375612447)) (node (lf 963883583311200390) (lf 14630715482) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13208400242012121219142) (lf 8781541966586139164680) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3359091))))) (node (node (node (node (node (lf 155653) (lf 3408249) (lf 155653) (lf 155653)) (node (lf 6375596055) (lf 819749696892747820) (lf 6375596055) (lf 6375596055)) (node (lf 14564335815) (lf 123153356210272) (lf 14564335815) (lf 14564335815)) (node (lf 13355992209000575549514) (lf 8191291192222633558024) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 1155085) (lf 112159246565452) (lf 1155085) (lf 1155085)) (node (lf 58827831877675) (lf 918833288083767348) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 1130484879725854732) (lf 6375989323) (lf 6375989323)) (node (lf 2007157) (lf 765694403246637078) (lf 2007157) (lf 2007157))) (node (node (lf 10403111059) (lf 8264979098121896673304) (lf 10403111059) (lf 10403111059)) (node (lf 3959873587) (lf 12214632502) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 1103475378200330276) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244303) (lf 8191327254005001420868) (lf 3244303) (lf 3244303))) (node (node (lf 5972893717) (lf 810733701679185948) (lf 5972893717) (lf 5972893717)) (node (lf 1126002723126591642) (lf 963886875201421396) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14832803997) (lf 1103512763877933126) (lf 14832803997) (lf 14832803997)) (lf 3227975))) (node (node (node (lf 1204359) (lf 774702707851493400) (lf 1204359) (lf 1204359)) (node (lf 15100813457) (lf 112161729380396) (lf 15100813457) (lf 15100813457)) (node (lf 972891882010476680) (lf 128650914381926) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15906726093) (lf 7674512144379207122956) (lf 15906726093) (lf 15906726093))) (node (node (lf 918820095555379332) (lf 14630838362) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1053944579064430763) (lf 8265123228703135580212) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1712209) (lf 1130514566540247052) (lf 1712209) (lf 1712209)) (node (lf 8121147481) (lf 8191120065332397817882) (lf 8121147481) (lf 8121147481))) (node (node (lf 99516339626131) (lf 954846690597830680) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557072917) (lf 8265105217603160948794) (lf 3557072917) (lf 3557072917)) (node (lf 9076770979996205891734) (lf 137999849750566) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3440925)) (node (node (lf 972861642219094152) (lf 102265050841116) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1556640) (lf 116555749556308) (lf 1556640) (lf 1556640)) (node (lf 122610177982670) (lf 5534653800828964536328) (lf 122610177982670) (lf 122610177982670)) (lf 3375445))) (node (node (node (lf 9463472261) (lf 85770967498780) (lf 9463472261) (lf 9463472261)) (node (lf 8338730055520019054755) (lf 8634085127377715462188) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129207314768067) (lf 630578722877046792) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856716849) (lf 8781397853597086302220) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187975) (lf 8264843990133075312664) (lf 1187975) (lf 1187975)) (node (lf 129753983303844) (lf 128654940913716) (lf 129753983303844) (lf 129753983303844)) (node (lf 6107603027) (lf 1130517865612050452) (lf 6107603027) (lf 6107603027)) (node (lf 2105581) (lf 972868784883105830) (lf 2105581) (lf 2105581))) (node (node (lf 7822230218758660702340) (lf 1008889886931681304) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 100617327796375) (lf 128655343566906) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441764505) (lf 1103496269324222506) (lf 119311441764505) (lf 119311441764505)) (lf 3391789)) (node (node (lf 119857237680274) (lf 963856089010061340) (lf 119857237680274) (lf 119857237680274)) (node (lf 14161633475) (lf 1008923971792142422) (lf 14161633475) (lf 14161633475)) (node (lf 123709622460577) (lf 6124994647185017716744) (lf 123709622460577) (lf 123709622460577)) (lf 3408225))) (node (node (node (lf 1368199) (lf 963869285364187188) (lf 1368199) (lf 1368199)) (node (lf 56628540203047) (lf 8043600170231632674868) (lf 56628540203047) (lf 56628540203047)) (node (lf 130305886871749) (lf 137997836484616) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023669) (lf 7674755343157132083220) (lf 2023669) (lf 2023669))) (node (node (lf 5436088337) (lf 6862999526919656341528) (lf 5436088337) (lf 5436088337)) (node (lf 12819226795) (lf 954863184077553718) (lf 12819226795) (lf 12819226795)) (node (lf 12544308436063486509076) (lf 1130534358420930582) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3326211) (lf 8191237167718802685994) (lf 3326211) (lf 3326211))) (node (node (lf 118209782145171) (lf 7527046286976412385308) (lf 118209782145171) (lf 118209782145171)) (node (lf 171531867439156) (lf 1008918474234003532) (lf 171531867439156) (lf 171531867439156)) (node (lf 122610245066955) (lf 134705073340464) (lf 122610245066955) (lf 122610245066955)) (lf 3277113)) (node (node (lf 88521223348365) (lf 85769960947740) (lf 88521223348365) (lf 88521223348365)) (node (lf 954875284410613892) (lf 119854284439642) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1603345245797105732) (lf 6272631650169745866760) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3457387)))) (node (node (node (node (lf 548871) (lf 3506553) (lf 548871) (lf 548871)) (node (lf 53328528777241) (lf 100067101294636) (lf 53328528777241) (lf 53328528777241)) (node (lf 14564253833) (lf 123153356292192) (lf 14564253833) (lf 14564253833)) (node (lf 130307900334283) (lf 8781650052977196253192) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 80999653353768227677749252) (lf 116557293076564) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884532267570048622602) (lf 8265096207105371308084) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449862223) (lf 720652914447876108) (lf 7449862223) (lf 7449862223)) (node (lf 958517) (lf 7969849206241004863510) (lf 958517) (lf 958517))) (node (node (lf 14161240211) (lf 837753101628162072) (lf 14161240211) (lf 14161240211)) (node (lf 12550840499) (lf 128655075131446) (lf 12550840499) (lf 12550840499)) (node (lf 135804653084887) (lf 1103489671851704356) (lf 135804653084887) (lf 135804653084887)) (node (lf 3277077) (lf 8191327257303536304202) (lf 3277077) (lf 3277077))) (node (node (lf 5972893705) (lf 6863008536317934354460) (lf 5972893705) (lf 5972893705)) (node (lf 4094074925) (lf 963886876543598676) (lf 4094074925) (lf 4094074925)) (node (lf 105784551419033653416149022) (lf 1130534361910591562) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162443))) (node (node (node (lf 1597587) (lf 981868290710913048) (lf 1597587) (lf 1597587)) (node (lf 2885984291) (lf 8634031084182186917932) (lf 2885984291) (lf 2885984291)) (node (lf 99740291179273090748661770) (lf 983142) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 6051207673089068548108) (lf 1957999) (lf 1957999))) (node (node (lf 139275) (lf 819207) (lf 139275) (lf 139275)) (node (lf 26941055131685) (lf 1008905279289163828) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632502292496) (lf 1130525561656688652) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1007707) (lf 8781650062872800903194) (lf 1007707) (lf 1007707))) (node (node (lf 99516339658901) (lf 954846691940007960) (lf 99516339658901) (lf 99516339658901)) (node (lf 134152566751380) (lf 981886981401952314) (lf 134152566751380) (lf 134152566751380)) (node (lf 53332287348821) (lf 1130514568285077542) (lf 53332287348821) (lf 53332287348821)) (lf 3244321)) (node (node (lf 32437673631771) (lf 918820093944234012) (lf 32437673631771) (lf 32437673631771)) (node (lf 2097312) (lf 116556286443604) (lf 2097312) (lf 2097312)) (node (lf 53332689952801) (lf 7231754255613330292744) (lf 53332689952801) (lf 53332689952801)) (lf 3490133))) (node (node (node (lf 13221601413) (lf 10469212171) (lf 13221601413) (lf 13221601413)) (node (lf 55528357404677) (lf 94565517000748) (lf 55528357404677) (lf 55528357404677)) (node (lf 1053962173263995074) (lf 1103464381204840456) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 974965) (lf 972854491231944716) (lf 974965) (lf 974965))) (node (node (lf 1695879) (lf 85772107743256) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 7527109351664846848054) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 1130488178931875862) (lf 14295916739) (lf 14295916739)) (node (lf 1941725) (lf 8781505954281794551846) (lf 1941725) (lf 1941725))) (node (node (lf 30238650343447) (lf 83570937593880) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968320663) (lf 7896161338824648720460) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622493337) (lf 1130525563669954602) (lf 123709622493337) (lf 123709622493337)) (lf 3211569)) (node (node (lf 1286173) (lf 981870488190664732) (lf 1286173) (lf 1286173)) (node (lf 55531042021443) (lf 117655798054998) (lf 55531042021443) (lf 55531042021443)) (node (lf 9445746397716005191840) (lf 7305586267904576503816) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3375461))) (node (node (node (lf 9739988966106397196292) (lf 12080701492) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 88859811120685952352403462) (lf 100067638165556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854109071898132676) (lf 1103492968507588616) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007219) (lf 6272586621870053474326) (lf 2007219) (lf 2007219))) (node (node (lf 14026940557) (lf 8264952076524132401176) (lf 14026940557) (lf 14026940557)) (node (lf 16040583343) (lf 963870383869182006) (lf 16040583343) (lf 16040583343)) (node (lf 121510599237781) (lf 134700509560858) (lf 121510599237781) (lf 121510599237781)) (node (lf 3178761) (lf 972881979022753840) (lf 3178761) (lf 3178761))) (node (node (lf 963870386017198214) (lf 774704904660156444) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 33539064422427) (lf 13691027532) (lf 33539064422427) (lf 33539064422427)) (node (lf 9224371956933029675162) (lf 1103490773510832196) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3391803)) (node (node (lf 990879889489084564) (lf 7527082324569524437036) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12027736546106338197510) (lf 119854284456026) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029808365639) (lf 765686706665242632) (lf 61029808365639) (lf 61029808365639)) (lf 3285391)))) (node (node (node (node (lf 286739) (lf 3391869) (lf 286739) (lf 286739)) (node (lf 10625756950164884619280) (lf 837764095402262572) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14027366537) (lf 8053899364) (lf 14027366537) (lf 14027366537)) (node (lf 131407411962027) (lf 6051198665889813790732) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 95118293082253) (lf 117656804687958) (lf 95118293082253) (lf 95118293082253)) (node (lf 102815948431523) (lf 116560312827956) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040730831) (lf 1130493675819008012) (lf 16040730831) (lf 16040730831)) (node (lf 8121147495) (lf 7969885235038023893014) (lf 8121147495) (lf 8121147495))) (node (node (lf 29139004497941) (lf 918817893578801176) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388643) (lf 918836585410691130) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631495) (lf 1103496268921569316) (lf 122609976631495) (lf 122609976631495)) (lf 3277079)) (node (node (lf 119307817394327) (lf 7822257242551085383708) (lf 119307817394327) (lf 119307817394327)) (node (lf 11732412989545260630046) (lf 1008922871475208276) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123710025195735) (lf 1130534362313244752) (lf 123710025195735) (lf 123710025195735)) (lf 3342667))) (node (node (node (lf 872488965) (lf 83571944390680) (lf 872488965) (lf 872488965)) (node (lf 11476967587) (lf 8043744281021662281772) (lf 11476967587) (lf 11476967587)) (node (lf 120410416455883) (lf 983152) (lf 120410416455883) (lf 120410416455883)) (node (lf 13503521126143666798638) (lf 7453160222693544607756) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 647185) (lf 128651921129578) (lf 647185) (lf 647185)) (node (lf 24741897609229) (lf 98963563511860) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085573325) (lf 738671711003901972) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056379) (lf 8191102056431446442020) (lf 2056379) (lf 2056379))) (node (node (lf 117110136316053) (lf 8634040080386325397528) (lf 117110136316053) (lf 117110136316053)) (node (lf 3691405351) (lf 102262635266106) (lf 3691405351) (lf 3691405351)) (node (lf 53332287348761) (lf 1130525563401519142) (lf 53332287348761) (lf 53332287348761)) (lf 3211559)) (node (node (lf 85232590831888008332066826) (lf 954848889621086236) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033746499) (lf 128657088397396) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457250336) (lf 8190984947447971807240) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3359067))) (node (node (node (lf 7231862348606289805445) (lf 981879285827190828) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 99517413499043) (lf 11543560236) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535388921869) (lf 1130491476527284232) (lf 44535388921869) (lf 44535388921869)) (node (lf 974899) (lf 8781650055176219508748) (lf 974899) (lf 974899))) (node (node (lf 1140957193) (lf 7822194189957278826520) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 918834386387435574) (lf 7449485359) (lf 7449485359)) (node (lf 14430134419) (lf 1130496975025029142) (lf 14430134419) (lf 14430134419)) (node (lf 3187075) (lf 8191291208715307974694) (lf 3187075) (lf 3187075))) (node (node (lf 84022336846697872777953286) (lf 83570937610264) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1107986125593821334) (lf 954875278705459276) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1794139) (lf 134703462531120) (lf 1794139) (lf 1794139)) (lf 3326257)) (node (node (lf 15944730714125) (lf 123155772080156) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953940561512599404548) (lf 14362132566) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1859683) (lf 8191029983444245594120) (lf 1859683) (lf 1859683)) (lf 3506533))) (node (node (node (lf 1122437) (lf 100064618643510) (lf 1122437) (lf 1122437)) (node (lf 819750800901554310) (lf 8264979113515059462196) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8707854107422429315212) (lf 1103500665089097736) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023603) (lf 6272631657866327261206) (lf 2023603) (lf 2023603))) (node (node (lf 936836693155217544) (lf 810731503863889944) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1369121227842879504) (lf 119858981978166) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 9002984002601856041108) (lf 1130517866014703642) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293449) (lf 1071978764487606320) (lf 3293449) (lf 3293449))) (node (node (lf 18143619768329) (lf 94568469331996) (lf 18143619768329) (lf 18143619768329)) (node (lf 94905178124558541550665754) (lf 1053954470507790412) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101305051) (lf 1103500669115629636) (lf 15101305051) (lf 15101305051)) (lf 3244351)) (node (node (lf 2214846491) (lf 810742497637990444) (lf 2214846491) (lf 2214846491)) (node (lf 13893165251) (lf 128657491050586) (lf 13893165251) (lf 13893165251)) (node (lf 65428391780391) (lf 7674728314962298044424) (lf 65428391780391) (lf 65428391780391)) (lf 3441009)))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (node (lf 15100813469) (lf 837764096744439852) (lf 15100813469) (lf 15100813469)) (node (lf 1777873) (lf 8053981284) (lf 1777873) (lf 1777873)) (node (lf 9224444023324234498218) (lf 7010429357724455305228) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 112710479093893) (lf 14362001419) (lf 112710479093893) (lf 112710479093893)) (node (lf 129205167055019) (lf 8634040095779488186420) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966972615) (lf 1130496974353940492) (lf 14966972615) (lf 14966972615)) (node (lf 7986798647) (lf 8191327228716233981974) (lf 7986798647) (lf 7986798647))) (node (node (lf 83417800140907063963435012) (lf 918817894920978456) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1482805) (lf 8265096210403906191418) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 1130525563267301412) (lf 135804116066455) (lf 135804116066455)) (lf 3244315)) (node (node (lf 119307817394313) (lf 837755299443458076) (lf 119307817394313) (lf 119307817394313)) (node (lf 12819325103) (lf 1008922872817385556) (lf 12819325103) (lf 12819325103)) (node (lf 1008928926708973774) (lf 1130534362850115672) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3490125))) (node (node (node (lf 1409392645) (lf 810733703893778460) (lf 1409392645) (lf 1409392645)) (node (lf 12013854883) (lf 117659287601196) (lf 12013854883) (lf 12013854883)) (node (lf 129207314784459) (lf 138001997799494) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407344681134) (lf 7453178237092054122508) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 385055) (lf 6346382606463792283672) (lf 385055) (lf 385055)) (node (lf 11068316686594672459788) (lf 98963563528244) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 15101206673) (lf 134700106907668) (lf 15101206673) (lf 15101206673)) (node (lf 2105595) (lf 8191327236412815376420) (lf 2105595) (lf 2105595))) (node (node (lf 117110136283269) (lf 981868289704280088) (lf 117110136283269) (lf 117110136283269)) (node (lf 3691307031) (lf 102262635282490) (lf 3691307031) (lf 3691307031)) (node (lf 66526426865689) (lf 138000118186026) (lf 66526426865689) (lf 66526426865689)) (lf 3326247)) (node (node (lf 120407060603027) (lf 954848890963263516) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235326147) (lf 981902374564741206) (lf 15235326147) (lf 15235326147)) (node (lf 123710025179297) (lf 7969660047360073564168) (lf 123710025179297) (lf 123710025179297)) (lf 3490139))) (node (node (node (lf 319495) (lf 11543085063) (lf 319495) (lf 319495)) (node (lf 99517413499013) (lf 11543642156) (lf 99517413499013) (lf 99517413499013)) (node (lf 1495237412451287052) (lf 1130494775062216712) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 811091) (lf 8781388850795878055956) (lf 811091) (lf 811091))) (node (node (lf 2214731785) (lf 774702705636900888) (lf 2214731785) (lf 2214731785)) (node (lf 4228243495) (lf 7896161326730020814902) (lf 4228243495) (lf 4228243495)) (node (lf 48933972254741) (lf 1130514567211335702) (lf 48933972254741) (lf 48933972254741)) (node (lf 3252619) (lf 8781650069469870669862) (lf 3252619) (lf 3252619))) (node (node (lf 84023517546408279781031942) (lf 83570937692184) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8120623157) (lf 963882478497087564) (lf 8120623157) (lf 8120623157)) (node (lf 12765696389844703002650) (lf 114357464334384) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3506485)) (node (node (lf 88521223397525) (lf 10469802012) (lf 88521223397525) (lf 88521223397525)) (node (lf 14295867589) (lf 14362214486) (lf 14295867589) (lf 14295867589)) (node (lf 15772442819) (lf 8781343808202534502408) (lf 15772442819) (lf 15772442819)) (lf 3457383))) (node (node (node (lf 106507) (lf 102263641899066) (lf 106507) (lf 106507)) (node (lf 1351817) (lf 837768494790950964) (lf 1351817) (lf 1351817)) (node (lf 5436465223) (lf 1130534357481406472) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 7453232285785140805654) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 8633895965198249279512) (lf 10134659219) (lf 10134659219)) (node (lf 1369155862660497424) (lf 123157516910646) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 52232775721031) (lf 137999447097376) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260685) (lf 8781623061066245931070) (lf 3260685) (lf 3260685))) (node (node (lf 48929945346057) (lf 7822230220953321111580) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015911211163) (lf 13691125836) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305045) (lf 1130534361507938372) (lf 15101305045) (lf 15101305045)) (lf 3547567)) (node (node (lf 2080595991) (lf 98967589650476) (lf 2080595991) (lf 2080595991)) (node (lf 14027382981) (lf 123152148234336) (lf 14027382981) (lf 14027382981)) (node (lf 13208400242012121219110) (lf 7674755336560062316552) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3391859))))) (node (node (node (node (node (lf 286725) (lf 3424633) (lf 286725) (lf 286725)) (node (lf 6375858207) (lf 819749697026965548) (lf 6375858207) (lf 6375858207)) (node (lf 1712327) (lf 15033221216) (lf 1712327) (lf 1712327)) (node (lf 13355992209000575549482) (lf 8781587002582412951560) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 24740957921293) (lf 963886877550231636) (lf 24740957921293) (lf 24740957921293)) (node (lf 58827831894059) (lf 112162266251316) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731147) (lf 1130485979237498892) (lf 7449731147) (lf 7449731147)) (node (lf 991349) (lf 8191120063133374562326) (lf 991349) (lf 991349))) (node (node (lf 12013723795) (lf 837753100285984792) (lf 12013723795) (lf 12013723795)) (node (lf 3691405347) (lf 1053942375477198902) (lf 3691405347) (lf 3691405347)) (node (lf 103367511432038939215151126) (lf 1130496975964553252) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260687) (lf 8781650085962545086532) (lf 3260687) (lf 3260687))) (node (node (lf 2214797321) (lf 810733702350274588) (lf 2214797321) (lf 2214797321)) (node (lf 4094124085) (lf 963886875335639124) (lf 4094124085) (lf 4094124085)) (node (lf 14832738461) (lf 1130534361642156102) (lf 14832738461) (lf 14832738461)) (lf 3260743))) (node (node (node (lf 1335431) (lf 810731504870522904) (lf 1335431) (lf 1335431)) (node (lf 1008894837687255184) (lf 7896161321232462676012) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1663051) (lf 15704342630) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 7969660049559096819724) (lf 15906726061) (lf 15906726061))) (node (node (lf 918828891648401540) (lf 15033491552) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1053944578930204834) (lf 8634058110177997701172) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 62128917192783) (lf 936825696562053132) (lf 62128917192783) (lf 62128917192783)) (node (lf 1693419988264583256) (lf 8191291202118238208026) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 117108525670547) (lf 954846690732048408) (lf 117108525670547) (lf 117108525670547)) (node (lf 93091568025196665124454420) (lf 963872582892437562) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061472918) (lf 1103489671985922086) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3490077)) (node (node (lf 972865490711134344) (lf 7822338307344378200092) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 2097342) (lf 116556286427220) (lf 2097342) (lf 2097342)) (node (lf 1843297) (lf 6051162634893771505672) (lf 1843297) (lf 1843297)) (lf 3391829))) (node (node (node (lf 10000343173) (lf 85770967580700) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 1008900882584829996) (lf 1351717) (lf 1351717)) (node (lf 981897982156300482) (lf 1130480481410842632) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 202317723713616) (lf 7969759128750899150860) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1433745) (lf 702645111464624152) (lf 1433745) (lf 1433745)) (node (lf 129753983303820) (lf 98964100481076) (lf 129753983303820) (lf 129753983303820)) (node (lf 6107619411) (lf 972858891627593748) (lf 6107619411) (lf 6107619411)) (node (lf 2105565) (lf 999890383049981990) (lf 2105565) (lf 2105565))) (node (node (lf 7822230220957683957892) (lf 1008889887468552216) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015642742935) (lf 102262635364410) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272279) (lf 936842189236469802) (lf 15101272279) (lf 15101272279)) (lf 3457325)) (node (node (lf 119859250954395) (lf 963856090218020892) (lf 119859250954395) (lf 119859250954395)) (node (lf 15235375299) (lf 1008923972329013334) (lf 15235375299) (lf 15235375299)) (node (lf 141302345375905) (lf 6272568599774962565128) (lf 141302345375905) (lf 141302345375905)) (lf 3440993))) (node (node (node (lf 1630343) (lf 98965107015732) (lf 1630343) (lf 1630343)) (node (lf 10846928735012479320070) (lf 8633895980591412068404) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 112713566560397) (lf 1103486371437723656) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056437) (lf 8191327227616722354196) (lf 2056437) (lf 2056437))) (node (node (lf 5436219409) (lf 7822230218754297856024) (lf 5436219409) (lf 5436219409)) (node (lf 16040452267) (lf 954863184614424630) (lf 16040452267) (lf 16040452267)) (node (lf 119311307530389) (lf 1130493676758532122) (lf 119311307530389) (lf 119311307530389)) (node (lf 3350935) (lf 8191327239711350259754) (lf 3350935) (lf 3350935))) (node (node (lf 819738705199775878) (lf 7822194192156302082076) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 171531867439128) (lf 1008918474770874444) (lf 171531867439128) (lf 171531867439128)) (node (lf 122610245066907) (lf 138003608223792) (lf 122610245066907) (lf 122610245066907)) (lf 3309881)) (node (node (lf 121506840682645) (lf 10469900316) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630279) (lf 119854821310554) (lf 1630279) (lf 1630279)) (node (lf 1603345245797105700) (lf 738665108900970504) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3162479)))) (node (node (node (node (lf 155659) (lf 3187075) (lf 155659) (lf 155659)) (node (lf 53328528777233) (lf 7822257251347178405932) (lf 53328528777233) (lf 53328528777233)) (node (lf 1630345) (lf 15033303136) (lf 1630345) (lf 1630345)) (node (lf 130307900334251) (lf 5534689831825006821388) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 81000833945388945089052676) (lf 116557293224020) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884532267569981440010) (lf 954862083760619572) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448523) (lf 1130491476795719692) (lf 14027448523) (lf 14027448523)) (node (lf 2007253) (lf 8781505945485701529622) (lf 2007253) (lf 2007253))) (node (node (lf 7748434236364146507923) (lf 102264782405656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170915) (lf 100063612108854) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881943) (lf 1103490771363348516) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162391) (lf 8191327260602071187536) (lf 3162391) (lf 3162391))) (node (node (lf 88520954929301) (lf 7896026204447548293148) (lf 88520954929301) (lf 88520954929301)) (node (lf 4094074909) (lf 117661971955796) (lf 4094074909) (lf 4094074909)) (node (lf 12913153249393756454942) (lf 1103500669920936016) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3195211))) (node (node (node (lf 1597603) (lf 83571944226840) (lf 1597603) (lf 1597603)) (node (lf 3422855203) (lf 954857686519414828) (lf 3422855203) (lf 3422855203)) (node (lf 99740291233317385855918090) (lf 128650914431082) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856929895) (lf 6272568601973985820684) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 139271) (lf 1106020) (lf 139271) (lf 139271)) (node (lf 33538393350187) (lf 8634085131775761973300) (lf 33538393350187) (lf 33538393350187)) (node (lf 12396716465226540220432) (lf 1130534357749841932) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1007675) (lf 8781532972581023940640) (lf 1007675) (lf 1007675))) (node (node (lf 117108525703317) (lf 116558433779736) (lf 117108525703317) (lf 117108525703317)) (node (lf 1098977826827436180) (lf 119859250413626) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526426882133) (lf 936839990213214246) (lf 66526426882133) (lf 66526426882133)) (lf 3277089)) (node (node (lf 50031738724379) (lf 112160655638556) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 14227914836) (lf 1597507) (lf 1597507)) (node (lf 53332287299617) (lf 7453115184498247565320) (lf 53332287299617) (lf 53332287299617)) (lf 3539285))) (node (node (node (lf 11074183301) (lf 954857688062918700) (lf 11074183301) (lf 11074183301)) (node (lf 10773132750418740527108) (lf 94566053871660) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1053962173398212802) (lf 1103466580228128776) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1007735) (lf 7969849200743446724620) (lf 1007735) (lf 1007735))) (node (node (lf 1695919) (lf 6641602569237720039448) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 8264979114614571089974) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 1103472078725873686) (lf 14295916691) (lf 14295916691)) (node (lf 1153058959936815324) (lf 8191264187117543702566) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 47830836387863) (lf 10201366552) (lf 47830836387863) (lf 47830836387863)) (node (lf 855784546461073558) (lf 8265096220299510841420) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14564368537) (lf 1130534359763107882) (lf 14564368537) (lf 14564368537)) (lf 3244337)) (node (node (lf 18143888236565) (lf 981870488727535644) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042086981) (lf 14362116182) (lf 55531042086981) (lf 55531042086981)) (node (lf 9445746397716005126304) (lf 7453160220494521352200) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3391845))) (node (node (node (lf 1188959098322862084) (lf 12080021515) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11745419427) (lf 7527109350565335220276) (lf 11745419427) (lf 11745419427)) (node (lf 8117504253868195217548) (lf 1130514566271811592) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056439) (lf 7674566193072293806102) (lf 2056439) (lf 2056439))) (node (node (lf 10805715081) (lf 810731502521712664) (lf 10805715081) (lf 10805715081)) (node (lf 1071961176664260774) (lf 117659958689846) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510330671253) (lf 137999044444186) (lf 121510330671253) (lf 121510330671253)) (node (lf 3211529) (lf 972886377069330480) (lf 3211529) (lf 3211529))) (node (node (lf 963870385950048390) (lf 8633850931400998748188) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 34638576050203) (lf 1053954470105104460) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029609626) (lf 1130512371275055172) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3440955)) (node (node (lf 990879889489084556) (lf 7822230229749414133804) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12027736550504384708614) (lf 119854821326938) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 61029808365607) (lf 7969759126551875895304) (lf 61029808365607) (lf 61029808365607)) (lf 3309935)))) (node (node (node (node (lf 548883) (lf 3416479) (lf 548883) (lf 548883)) (node (lf 10805813401) (lf 837764095536480300) (lf 10805813401) (lf 10805813401)) (node (lf 1777861) (lf 835684) (lf 1777861) (lf 1777861)) (node (lf 131407411765419) (lf 6124985642184786214924) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 112710479126669) (lf 117656804851798) (lf 112710479126669) (lf 112710479126669)) (node (lf 129204227498147) (lf 8265105214304626065460) (lf 129204227498147) (lf 129204227498147)) (node (lf 13893198023) (lf 747674512212148236) (lf 13893198023) (lf 13893198023)) (node (lf 8121147479) (lf 7674755344256643710998) (lf 8121147479) (lf 8121147479))) (node (node (lf 46731190542357) (lf 918817893713018904) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388627) (lf 918836586618650682) (lf 12282388627) (lf 12282388627)) (node (lf 135804653068487) (lf 936838890701586468) (lf 135804653068487) (lf 135804653068487)) (lf 3293463)) (node (node (lf 119307280507017) (lf 7896044218846057807900) (lf 119307280507017) (lf 119307280507017)) (node (lf 1432179319744348190) (lf 1008922871609426004) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 123710025195727) (lf 1103503968992739416) (lf 123710025195727) (lf 123710025195727)) (lf 3391821))) (node (node (node (lf 1409359877) (lf 10200743943) (lf 1409359877) (lf 1409359877)) (node (lf 12013838499) (lf 8265105209906579554348) (lf 12013838499) (lf 12013838499)) (node (lf 129206509478091) (lf 137999850315814) (lf 129206509478091) (lf 129206509478091)) (node (lf 13503516619794991923246) (lf 7674521151578461880332) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 253963) (lf 1106032) (lf 253963) (lf 253963)) (node (lf 33538393350181) (lf 98964100382772) (lf 33538393350181) (lf 33538393350181)) (node (lf 15101206735) (lf 1130493676355878932) (lf 15101206735) (lf 15101206735)) (node (lf 1007677) (lf 7969759141945038684196) (lf 1007677) (lf 1007677))) (node (node (lf 99516339626117) (lf 963853891194765336) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691405335) (lf 12483067962) (lf 3691405335) (lf 3691405335)) (node (lf 66526426882073) (lf 1103512761730449446) (lf 66526426882073) (lf 66526426882073)) (lf 3227943)) (node (node (lf 85232590957988797898440714) (lf 954848889755303964) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 13356277955) (lf 116556286525524) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401054597152) (lf 8781280757807751200776) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3391835))) (node (node (node (lf 1105927) (lf 94567060504620) (lf 1105927) (lf 1105927)) (node (lf 12148121765) (lf 1053936878858616876) (lf 12148121765) (lf 12148121765)) (node (lf 42336231399437) (lf 1103472077786349576) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007715) (lf 5903633724897170210836) (lf 1007715) (lf 1007715))) (node (node (lf 2214731789) (lf 7895981166252251250712) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 918834387058524214) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 134700241125398) (lf 14698569923) (lf 14698569923)) (node (lf 3195139) (lf 8781587019075087368230) (lf 3195139) (lf 3195139))) (node (node (lf 84023517438318590189256710) (lf 10201382936) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1107989974220062870) (lf 954875279242330188) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 52232909840411) (lf 138001997414448) (lf 52232909840411) (lf 52232909840411)) (lf 3391797)) (node (node (lf 10478020867438799962132) (lf 1053928081826021404) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 13758931139) (lf 1053959968602800214) (lf 13758931139) (lf 13758931139)) (node (lf 6913040483) (lf 8781325793804024987656) (lf 6913040483) (lf 6913040483)) (lf 3539301))) (node (node (node (lf 10268844169) (lf 100064618659894) (lf 10268844169) (lf 10268844169)) (node (lf 11208532105) (lf 837768493448773684) (lf 11208532105) (lf 11208532105)) (node (lf 8707854109071898083468) (lf 1103503963624030216) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056419) (lf 738672805482364950) (lf 2056419) (lf 2056419))) (node (node (lf 1204243) (lf 98966247473176) (lf 1204243) (lf 1204243)) (node (lf 1369155862660497452) (lf 1008906378800791606) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 9003002017000365523092) (lf 1130525562596212762) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326217) (lf 7969885257028256448574) (lf 3326217) (lf 3326217))) (node (node (lf 2214797335) (lf 6715425576528734748700) (lf 2214797335) (lf 2214797335)) (node (lf 94905178115550791936065562) (lf 1053954471044661324) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14832853205) (lf 1130522266879852612) (lf 14832853205) (lf 14832853205)) (lf 3277119)) (node (node (lf 2214846487) (lf 810742497772208172) (lf 2214846487) (lf 2214846487)) (node (lf 14430036163) (lf 119854821408858) (lf 14430036163) (lf 14430036163)) (node (lf 61029808136231) (lf 7969885227341442498568) (lf 61029808136231) (lf 61029808136231)) (lf 3457393)))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 1204357) (lf 1204357)) (node (lf 10805780625) (lf 102266124582956) (lf 10805780625) (lf 10805780625)) (node (lf 14564335753) (lf 917604) (lf 14564335753) (lf 14564335753)) (node (lf 9224444023324234301610) (lf 7231790286609372577804) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552835717) (lf 119855827943514) (lf 112711552835717) (lf 112711552835717)) (node (lf 129205167022243) (lf 963869283820683316) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040714439) (lf 134699570036748) (lf 16040714439) (lf 16040714439)) (node (lf 7986667575) (lf 8781623039076013375510) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321931657363) (lf 112160387203096) (lf 86321931657363) (lf 86321931657363)) (node (lf 3557187621) (lf 954865382295502906) (lf 3557187621) (lf 3557187621)) (node (lf 9076798002144061571270) (lf 1130534359360454692) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3277083)) (node (node (lf 720660063086346376) (lf 8633913981795782049820) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12819292335) (lf 123159530176596) (lf 12819292335) (lf 12819292335)) (node (lf 123160269373654) (lf 1103512765488545886) (lf 123160269373654) (lf 123160269373654)) (lf 3178833))) (node (node (node (lf 2483134469) (lf 954848891969896476) (lf 2483134469) (lf 2483134469)) (node (lf 15235080355) (lf 8634058105779951190060) (lf 15235080355) (lf 15235080355)) (node (lf 120410416439491) (lf 134704134053968) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407344681134) (lf 7010501415318493364236) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 647199) (lf 6641530511643681980440) (lf 647199) (lf 647199)) (node (lf 95119232770189) (lf 98964100399156) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229322190992) (lf 137998641790996) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056429) (lf 8781623046772594769956) (lf 2056429) (lf 2056429))) (node (node (lf 6641530511650192507012) (lf 119856968712216) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 34638307581975) (lf 12483084346) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769369) (lf 1103489672254357546) (lf 66526963769369) (lf 66526963769369)) (lf 3162411)) (node (node (lf 120409073885339) (lf 116558702215196) (lf 120409073885339) (lf 120409073885339)) (node (lf 13624729795) (lf 119861129461846) (lf 13624729795) (lf 13624729795)) (node (lf 123710025113761) (lf 8781316786604770230280) (lf 123710025113761) (lf 123710025113761)) (lf 3277151))) (node (node (node (lf 581639) (lf 11543830572) (lf 581639) (lf 581639)) (node (lf 810742502000967812) (lf 11543707692) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1495239061920055308) (lf 1103475376321282056) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 811059) (lf 1071938082557001748) (lf 811059) (lf 811059))) (node (node (lf 3288473609) (lf 8633850929201975492632) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 8265096208204882935862) (lf 7449468967) (lf 7449468967)) (node (lf 12544308436063486623812) (lf 1130517865746268182) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3260675) (lf 936842186350526506) (lf 3260675) (lf 3260675))) (node (node (lf 100615582834835) (lf 10201464856) (lf 100615582834835) (lf 100615582834835)) (node (lf 8120623129) (lf 117661435084876) (lf 8120623129) (lf 8120623129)) (node (lf 12765696388194831515674) (lf 138002668585008) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3522869)) (node (node (lf 88521223397517) (lf 10469818396) (lf 88521223397517) (lf 88521223397517)) (node (lf 13758931077) (lf 14362280022) (lf 13758931077) (lf 13758931077)) (node (lf 15772442787) (lf 7674566185375712411656) (lf 15772442787) (lf 15772442787)) (lf 3359083))) (node (node (node (lf 221195) (lf 102263641915450) (lf 221195) (lf 221195)) (node (lf 11141415048) (lf 102266661453876) (lf 11141415048) (lf 11141415048)) (node (lf 6376005711) (lf 666609718516678668) (lf 6376005711) (lf 6376005711)) (node (lf 1859763) (lf 7969741119849947774998) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 819738703118647320) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 100062404050998) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 1130514567882424352) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293453) (lf 8781650082664010203198) (lf 3293453) (lf 3293453))) (node (node (lf 5972893719) (lf 7896017197248293535772) (lf 5972893719) (lf 5972893719)) (node (lf 1126004372998078634) (lf 13691191372) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101305037) (lf 1130514570432561222) (lf 15101305037) (lf 15101305037)) (lf 3195205)) (node (node (lf 4228112411) (lf 7822239236948668891180) (lf 4228112411) (lf 4228112411)) (node (lf 14564253893) (lf 123153356193888) (lf 14564253893) (lf 14564253893)) (node (lf 13208400238163494748198) (lf 7969903241739952013320) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3424627))))) (node (node (node (node (node (lf 548869) (lf 3449251) (lf 548869) (lf 548869)) (node (lf 1318945) (lf 8633895976193365557292) (lf 1318945) (lf 1318945)) (node (lf 14027382921) (lf 1053965466160939104) (lf 14027382921) (lf 14027382921)) (node (lf 13355992207350703931434) (lf 8191327221019652587528) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 24740957888517) (lf 1008922873824018516) (lf 24740957888517) (lf 24740957888517)) (node (lf 90067113590792198824411146) (lf 7896161325630509187124) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989319) (lf 1130488178260787212) (lf 6375989319) (lf 6375989319)) (node (lf 958565) (lf 8781415873493153955862) (lf 958565) (lf 958565))) (node (node (lf 14161207443) (lf 837753100420202520) (lf 14161207443) (lf 14161207443)) (node (lf 3691405331) (lf 12214648886) (lf 3691405331) (lf 3691405331)) (node (lf 119311441748119) (lf 134701180649508) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293455) (lf 7969930297422576746566) (lf 3293455) (lf 3293455))) (node (node (lf 48930482233353) (lf 810733702887145500) (lf 48930482233353) (lf 48930482233353)) (node (lf 4094124077) (lf 8634040113371674230868) (lf 4094124077) (lf 4094124077)) (node (lf 1826911) (lf 1130517869235929162) (lf 1826911) (lf 1826911)) (lf 3293511))) (node (node (node (lf 1597575) (lf 954846692946640920) (lf 1597575) (lf 1597575)) (node (lf 1335331) (lf 8265096202707324796972) (lf 1335331) (lf 1335331)) (node (lf 58829979623499) (lf 8053981286) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906480301) (lf 8191020978444014092300) (lf 15906480301) (lf 15906480301))) (node (node (lf 918828892453732493) (lf 9060532324) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1053944579064422562) (lf 981883682867068980) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 62128917192781) (lf 1130517865075179532) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056315) (lf 8781587012478017601562) (lf 2056315) (lf 2056315))) (node (node (lf 117110136283283) (lf 8634031073187070640152) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517816152213) (lf 117660227125306) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798001593970114710) (lf 1130511269750145062) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3522845)) (node (node (lf 972865490711117960) (lf 918820092736274460) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 17181425824) (lf 14227898452) (lf 17181425824) (lf 17181425824)) (node (lf 53332690018385) (lf 6272523563778688778248) (lf 53332690018385) (lf 53332690018385)) (lf 3424597))) (node (node (node (lf 10000375941) (lf 10469212167) (lf 10000375941) (lf 10000375941)) (node (lf 55528357404707) (lf 123156845821996) (lf 55528357404707) (lf 55528357404707)) (node (lf 1053955576194228418) (lf 1103463281693196296) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 202317723713584) (lf 855760899175481356) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1695889) (lf 702645112269930520) (lf 1695889) (lf 1695889)) (node (lf 1062944631225090188) (lf 12080513076) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430150867) (lf 1130525562193559572) (lf 14430150867) (lf 14430150867)) (node (lf 2007277) (lf 7453340380972290916390) (lf 2007277) (lf 2007277))) (node (node (lf 7822230220957885309060) (lf 123155503644696) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135802505322663) (lf 12483166266) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384921) (lf 1130517867088445482) (lf 14564384921) (lf 14564384921)) (lf 3522861)) (node (node (lf 981886983818403986) (lf 117658213859356) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8338874188302428700867) (lf 123159664394326) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9445746397716005191888) (lf 675614714117668872) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3490145))) (node (node (node (lf 1122313) (lf 98965107032116) (lf 1122313) (lf 1122313)) (node (lf 10847144907794593103878) (lf 819754095744565300) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724033677) (lf 1103489669972656136) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007267) (lf 8781623037976501747732) (lf 2007267) (lf 2007267))) (node (node (lf 9731940489) (lf 7896017195049270280216) (lf 9731940489) (lf 9731940489)) (node (lf 12819226791) (lf 116560447045686) (lf 12819226791) (lf 12819226791)) (node (lf 121510330785989) (lf 1130494776270176282) (lf 121510330785989) (lf 121510330785989)) (node (lf 3482023) (lf 8781623050071129653290) (lf 3482023) (lf 3482023))) (node (node (lf 963853893275631750) (lf 8043555121041219354652) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 171531867422744) (lf 123158993305676) (lf 171531867422744) (lf 171531867422744)) (node (lf 122610245001371) (lf 134706147213360) (lf 122610245001371) (lf 122610245001371)) (lf 3326265)) (node (node (lf 121506572181645) (lf 10469965852) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630687883331) (lf 14630551642) (lf 56630687883331) (lf 56630687883331)) (node (lf 13134604253569890156580) (lf 7969741112153366380552) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3244399)))) (node (node (node (node (lf 286731) (lf 3219847) (lf 286731) (lf 286731)) (node (lf 10625473221738958618640) (lf 8043618180232095678508) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14564335813) (lf 15033368672) (lf 14564335813) (lf 14564335813)) (node (lf 130307900137643) (lf 5682263784414951669772) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 81000834017446539126980612) (lf 14228185172) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102816082665643) (lf 954862084565925940) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448519) (lf 1103472078054785036) (lf 14027448519) (lf 14027448519)) (node (lf 2007221) (lf 7453367393773962166294) (lf 2007221) (lf 2007221))) (node (node (lf 1220629) (lf 7822338305145354944536) (lf 1220629) (lf 1220629)) (node (lf 12148170899) (lf 12214730806) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 1130512369127571492) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211543) (lf 8781623070961850581072) (lf 3211543) (lf 3211543))) (node (node (lf 84122774184073) (lf 819740902141902876) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094009373) (lf 981901275053113428) (lf 4094009373) (lf 4094009373)) (node (lf 12913153249393488019486) (lf 1130522267685158992) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3244363))) (node (node (node (lf 873787397950718084) (lf 83571944243224) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2886000675) (lf 954857687056285740) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385788735498) (lf 15704391786) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076833871) (lf 675616913140924428) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 253969) (lf 1106022) (lf 253969) (lf 253969)) (node (lf 26941055131661) (lf 1008905280631341108) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396716473473078771728) (lf 1130485979774369812) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2056427) (lf 8191327234213792120864) (lf 2056427) (lf 2056427))) (node (node (lf 99516071190661) (lf 8265105198911463276568) (lf 99516071190661) (lf 99516071190661)) (node (lf 134152566636692) (lf 123157785346106) (lf 134152566636692) (lf 134152566636692)) (node (lf 48934106603545) (lf 1130517866820010022) (lf 48934106603545) (lf 48934106603545)) (lf 3195173)) (node (node (lf 50031738740763) (lf 7896161312436369653788) (lf 50031738740763) (lf 50031738740763)) (node (lf 4765294659) (lf 1053958868554301524) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457315920) (lf 7674476113383164837896) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359063))) (node (node (node (lf 13221666949) (lf 963864887317676076) (lf 13221666949) (lf 13221666949)) (node (lf 11611185315) (lf 11543543852) (lf 11611185315) (lf 11611185315)) (node (lf 1679437) (lf 1130488177992351752) (lf 1679437) (lf 1679437)) (node (lf 974947) (lf 8191327223218675843084) (lf 974947) (lf 974947))) (node (node (lf 113261375783046) (lf 6715389545532692463640) (lf 113261375783046) (lf 113261375783046)) (node (lf 3288719399) (lf 837769594302578742) (lf 3288719399) (lf 3288719399)) (node (lf 14698602707) (lf 1130493676490096662) (lf 14698602707) (lf 14698602707)) (node (lf 2105569) (lf 8781559997477323096102) (lf 2105569) (lf 2105569))) (node (node (lf 47832447000599) (lf 1053925882802782232) (lf 47832447000599) (lf 47832447000599)) (node (lf 1107989974220161190) (lf 954875277900152908) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101272217) (lf 134703328297008) (lf 15101272217) (lf 15101272217)) (lf 3260721)) (node (node (lf 18143888236557) (lf 119857237147676) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042021381) (lf 1053959967663243350) (lf 55531042021381) (lf 55531042021381)) (node (lf 9445746397715736690848) (lf 7674521149379438624776) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3424613))) (node (node (node (lf 1188963496369373188) (lf 954863182198259719) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12282290339) (lf 7822257255745224917044) (lf 12282290339) (lf 12282290339)) (node (lf 8707800064226900869260) (lf 1103496267042521096) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023651) (lf 7969714098252183502870) (lf 2023651) (lf 2023651))) (node (node (lf 14026940553) (lf 8633886957998994522136) (lf 14026940553) (lf 14026940553)) (node (lf 62125695688749) (lf 8634058111277509328950) (lf 62125695688749) (lf 62125695688749)) (node (lf 9003002018649834406084) (lf 1130512368456482842) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3227913) (lf 999917870841004080) (lf 3227913) (lf 3227913))) (node (node (lf 1253401) (lf 774704905331245084) (lf 1253401) (lf 1253401)) (node (lf 32439015923739) (lf 112158239932492) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224362949183415074970) (lf 1103496271069052996) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3506491)) (node (node (lf 990878240020267148) (lf 7896017206044386557996) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027736550504854511622) (lf 1053962167089184858) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 56631493189671) (lf 972852292208689160) (lf 56631493189671) (lf 56631493189671)) (lf 3375473)))) (node (node (node (node (lf 548899) (lf 3441021) (lf 548899) (lf 548899)) (node (lf 123705863938201) (lf 8633913990591875072044) (lf 123705863938201) (lf 123705863938201)) (node (lf 14564237449) (lf 128650914381924) (lf 14564237449) (lf 14564237449)) (node (lf 129207851638955) (lf 6272559594774731063308) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 112711552868493) (lf 14362001415) (lf 112711552868493) (lf 112711552868493)) (node (lf 129205167038635) (lf 963869283015376948) (lf 129205167038635) (lf 129205167038635)) (node (lf 14966972619) (lf 1130494775330652172) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 8191291199919214952470) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801155093) (lf 8633995044390051610648) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550824099) (lf 112162668904506) (lf 12550824099) (lf 12550824099)) (node (lf 122609976533143) (lf 1130517866685792292) (lf 122609976533143) (lf 122609976533143)) (lf 3326231)) (node (node (lf 88520954912905) (lf 8264979100320919928860) (lf 88520954912905) (lf 88520954912905)) (node (lf 11732412989545260630046) (lf 8634085149367948017748) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123710025162959) (lf 1130525566756962392) (lf 123710025162959) (lf 123710025162959)) (lf 3440973))) (node (node (node (lf 2483101701) (lf 10201653272) (lf 2483101701) (lf 2483101701)) (node (lf 15235063971) (lf 8634040091381441675308) (lf 15235063971) (lf 15235063971)) (node (lf 120410282221763) (lf 16442679344) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040935630) (lf 7969669056758351577100) (lf 16040935630) (lf 16040935630))) (node (node (lf 385035) (lf 1106040) (lf 385035) (lf 385035)) (node (lf 26941055082509) (lf 12080414772) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206733) (lf 1130494775867523092) (lf 15101206733) (lf 15101206733)) (node (lf 958525) (lf 855774093315014692) (lf 958525) (lf 958525))) (node (node (lf 117108525670533) (lf 117657945423896) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228309031) (lf 1053944574500454458) (lf 4228309031) (lf 4228309031)) (node (lf 66526963769429) (lf 1130534359494672422) (lf 66526963769429) (lf 66526963769429)) (lf 3260711)) (node (node (lf 85232590957989897410068490) (lf 8634031075386093895708) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624713411) (lf 14227996756) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212065) (lf 5534689829625983565832) (lf 123710025212065) (lf 123710025212065)) (lf 3440987))) (node (node (node (lf 73735) (lf 94567060521004) (lf 73735) (lf 73735)) (node (lf 11611185285) (lf 128654404042796) (lf 11611185285) (lf 11611185285)) (node (lf 44535388872717) (lf 1130493675550572552) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007699) (lf 7969669061156398088212) (lf 1007699) (lf 1007699))) (node (node (lf 3288473613) (lf 8264916047727113371672) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 918834387595395126) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 137998776008726) (lf 14698569875) (lf 14698569875)) (node (lf 3219847) (lf 8191327237512327004198) (lf 3219847) (lf 3219847))) (node (node (lf 84023517546404981246148614) (lf 1053925883742339096) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653868811560468630) (lf 116561923440716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 50033349713947) (lf 138002265882672) (lf 50033349713947) (lf 50033349713947)) (lf 3424565)) (node (node (lf 10478020865789331144716) (lf 85769423978524) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 14295802051) (lf 128657222615126) (lf 14295802051) (lf 14295802051)) (node (lf 7181475939) (lf 6272586614173472079880) (lf 7181475939) (lf 7181475939)) (lf 3359079))) (node (node (node (lf 1187977) (lf 12214919222) (lf 1187977) (lf 1187977)) (node (lf 1368229) (lf 837768493582991412) (lf 1368229) (lf 1368229)) (node (lf 1695823) (lf 1130525561388253192) (lf 1695823) (lf 1695823)) (node (lf 2056403) (lf 8191093041535610290198) (lf 2056403) (lf 2056403))) (node (node (lf 1812111379) (lf 7822239225953552613400) (lf 1812111379) (lf 1812111379)) (node (lf 11216124826914795126800) (lf 8634085132875273601078) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9003002018649834291348) (lf 1130534358689366042) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3195149) (lf 8191246185913173721150) (lf 3195149) (lf 3195149))) (node (node (lf 48930482233367) (lf 6862999529118679597084) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015911276715) (lf 128656551526476) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832853197) (lf 1130525565414785092) (lf 14832853197) (lf 14832853197)) (lf 3309887)) (node (node (lf 4228128799) (lf 8633886968994110799916) (lf 4228128799) (lf 4228128799)) (node (lf 14430101703) (lf 14630649946) (lf 14430101703) (lf 14430101703)) (node (lf 65427854647335) (lf 8191246156226359771144) (lf 65427854647335) (lf 65427854647335)) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 123705863905425) (lf 8633995055385167888428) (lf 123705863905425) (lf 123705863905425)) (node (lf 1712265) (lf 983140) (lf 1712265) (lf 1712265)) (node (lf 9224435015574619766954) (lf 7305577262904345001996) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 112711552966797) (lf 1053962166686400519) (lf 112711552966797) (lf 112711552966797)) (node (lf 837765199746654370) (lf 963869284357554228) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 16040845519) (lf 137998104920076) (lf 16040845519) (lf 16040845519)) (node (lf 16577650871) (lf 8191102050933888303130) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516071190675) (lf 7896161310237346398232) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094074917) (lf 954865383637680186) (lf 4094074917) (lf 4094074917)) (node (lf 8191327264458147414166) (lf 1130496976098770982) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293467)) (node (node (lf 7969714099905612644488) (lf 837755300114546716) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015844192430) (lf 116555078467668) (lf 105015844192430) (lf 105015844192430)) (node (lf 123160269373646) (lf 1130534363252768862) (lf 123160269373646) (lf 123160269373646)) (lf 3244369))) (node (node (node (lf 4630683653) (lf 963856091224653852) (lf 4630683653) (lf 4630683653)) (node (lf 12013887651) (lf 981879284820557868) (lf 12013887651) (lf 12013887651)) (node (lf 129206509461699) (lf 138003608412254) (lf 129206509461699) (lf 129206509461699)) (node (lf 16040706222) (lf 7969732107153134878732) (lf 16040706222) (lf 16040706222))) (node (node (lf 647215) (lf 6862891440528599253016) (lf 647215) (lf 647215)) (node (lf 130303739125925) (lf 12080431156) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728595) (lf 1130512368053829652) (lf 1728595) (lf 1728595)) (node (lf 2056413) (lf 8781650068370359042084) (lf 2056413) (lf 2056413))) (node (node (lf 7822122132367603810436) (lf 1008889886126374936) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015642841255) (lf 1053944574903140410) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709622509781) (lf 1130512369530224682) (lf 123709622509781) (lf 123709622509781)) (lf 3195179)) (node (node (lf 120409073868947) (lf 8265105201110486532124) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161600707) (lf 1008923970986836054) (lf 14161600707) (lf 14161600707)) (node (lf 123709890961569) (lf 5682272789415183171592) (lf 123709890961569) (lf 123709890961569)) (lf 3318163))) (node (node (node (lf 1122439) (lf 11543085067) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 6863008549512073887796) (lf 1368103) (lf 1368103)) (node (lf 114912724082885) (lf 1130496974085505032) (lf 114912724082885) (lf 114912724082885)) (node (lf 679987) (lf 8781505944386189901844) (lf 679987) (lf 679987))) (node (node (lf 5435957257) (lf 774702706844860440) (lf 5435957257) (lf 5435957257)) (node (lf 7449600047) (lf 954863183272247350) (lf 7449600047) (lf 7449600047)) (node (lf 12544308436063486623764) (lf 1103500666028621846) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3285391) (lf 972870983906361386) (lf 3285391) (lf 3285391))) (node (node (lf 118207768879251) (lf 10201530392) (lf 118207768879251) (lf 118207768879251)) (node (lf 8120606745) (lf 981896875664425036) (lf 8120606745) (lf 8120606745)) (node (lf 122610379350171) (lf 134704670638128) (lf 122610379350171) (lf 122610379350171)) (lf 3178809)) (node (node (lf 121506840682651) (lf 1053928082765594652) (lf 121506840682651) (lf 121506840682651)) (node (lf 14295801989) (lf 1008926170144309338) (lf 14295801989) (lf 14295801989)) (node (lf 128658095751330) (lf 7969714090555602108424) (lf 128658095751330) (lf 128658095751330)) (lf 3391851))) (node (node (node (lf 352267) (lf 12483354682) (lf 352267) (lf 352267)) (node (lf 1400875) (lf 8265060178308352278580) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 1103463281961631756) (lf 7449747535) (lf 7449747535)) (node (lf 1728691) (lf 8191102048734865047574) (lf 1728691) (lf 1728691))) (node (node (lf 12013707411) (lf 100065759117336) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 100063075139638) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 1130534359092019232) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162383) (lf 8191291225207982391364) (lf 3162383) (lf 3162383))) (node (node (lf 2214797333) (lf 8264952078723155656732) (lf 2214797333) (lf 2214797333)) (node (lf 1126004372998078618) (lf 8043744303011894837332) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101304989) (lf 1130517868967493702) (lf 15101304989) (lf 15101304989)) (lf 3162439)) (node (node (lf 6375596059) (lf 7896026213243641315372) (lf 6375596059) (lf 6375596059)) (node (lf 1630405) (lf 15033204832) (lf 1630405) (lf 1630405)) (node (lf 1925227) (lf 8191264170624869285896) (lf 1925227) (lf 1925227)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p33519 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x362c6cf84791f61002e7e386790cca02d405c8d4d1f6e35a41578cad0556347402480a103c60cac05282cd00fe1afc35e86b1001635ec6c585551b3e3cac6c9846b1e5e13e47d385171b093e9e23c83b300ba0fa43bf86d30dd601c420c8c7a9e5f1ac410d859c9af7113c35886af1eb611942308d851af6364c02e847b075e06d46cf84970b3e168c2d284f91e5d3d46406877e836b11ec02e81ff01821bfc38186d30db61e743c184ab0b120fa2005cd69055e32b40f18cc901ee0b341558d1d009201fc35886af0016362c7ad84611b0a364c02e847b036a367c0ff81b31203030438c880f0e0106d635786b1092e1134016825c801735a41578cad03c6332407b844f059a01fc35886af1f86364c23c800b1f4e367c48087910dbe1c740da8283042a24e2480c07f0d661ac4216842905060ecc4808d85042e3d42005c1b30e321c7436b86df0e021e44060800b08513f0e22786b11e56119c6cf8d7b1f4207fc7e14fc79ad2039406e8d93083e31ea7e2c6b306620cec1cf82e71a6d3f0e1d881b308521c743f587909f7f03847df4faf81823ebc3834fc180b609941078731101a1ca27dfc20f018208443944fbd8d661ac40e24fb78d760eaa7d9c6790cda01840318353019128f607d8164941f054c13288538e261fac39b485181ba0a160a98069039f1c340e6c80d0dd502d605c8d4d0d621acc7d98a0f0d5e28f4142885310a202d403f86770cda3ef47db80c5019a0e746b481cf039a364c67f8f2b1b3e3e847cf80dd18f6064420e816b080e14727dec6bb0756338c7de80b91a9a1ac43598fb3141e1abc51e828510a6214405a807f0cee19b46b481cf1b263cac0788d9f019e123c6c285270a0628ca7dec6b11f660b9c1ce8d37067628027d9c0b50172353403f86b30d621abc42d8a1d14ae0a147db80c5019a0b9c1ce8d371ad2282c0e781cd1b2633fc7958d9f1f660cec6714fbb903e1fe27dcc0e11f3d3ede05c8d4d0d6628743578a57050a216c03f80b51ad2073c6c9885d0d761ac433b866d07563cac0788d9f019e3e842478f9f1b0a3edc67185270a0628ea05cc6b30d5e02e27dbc0d100c235a40e780d701ba364c6568c7b0086033c25880a49f673e8435886af019a0b2c17381ab1a6e35a467b805b1f3e15540e780d71f66362a7dac46108913ece2248d9308c232b27cdc0f501f23e6a7d8cf2b1b253ebe1328fad8dc21ce27d5c2e706a51f7e40a87de92cf1ce406086e10e0d06ae35986b11f4902e617182a2816b35a435981ab073e0cc405d80b5015e1aec35886af05e60eac3a4874b0da61b5c398877f0dee259c1518fa71a9a367c24884971b26362c05c8d37068a338c0fd8cf7038a076c0ee8cc9195a114c01d808e817302ec05c8fa9845e09924b3c331017a02ec05c86b112ce33dc0fd81ff19c6367c1a285a31a6e13e428b82651b0a005c1f449678d623ea47d3859f1b3d06ae35880cd05ce0b8c7d38d371ad235346cf822f0b3e02ec05a80af0d623ea41798cf70e9207cc3698cff0e7a086c14381af0356259a7d4c6b30d6207140e4821b020633fc0fa8ce29f4f1acc358820303fe338c67b8fa5820607227cfc2f30e9f03043a48211901a1bfa0e7c6b10d5e039417987490da61bfc060847908f63e7a0e6c6b30d62038417987490e9e1b4c36f86ff0e5a03047d08d9f0b3e169410881cb039a071467b41cd839607340e78cc9195a3e8e02380a09f431ac4357848709063e7e6c28f5b1b15032635980c9073d3e7635987f5818a0e7a373c6e70fe93e6e67b8f998d661ac40e44f978cf219b41a94f958d1a0f6c2c084ee847b08ec11e86809ee316147b84f93843a0eaa374c6e910153e4610383aa9f1f082c2d84f8d80ea08740d24f8b82c20d4a7c4c09508e93e1e1e484749f0b06b40ea4755902a1d527c1c12b1f031a3c7c04f7d8d123df27c0c30906553d0634684c70a86160c09684f08eaf1ae47a087569eff0d6c4f94f7d8982137a3fec7fd0cc11c8e39187a7900e1e9a7bdc0f107551dbe3dd87c90edd3de63d187b3903e1eca7bbc6610f6e201c3fe47af903e1eba7bac8070ead3dce014802b0bbd3dc610c809503d93dbe34e8533029e14127b6c2e3053d3dae17082a09ed3188c2bb843b08d53d9e35285af1ecb201440387c4846b08d411983829ec70dfc1c182331ec30b8c1504f5f8a2e144c0864f5d8af60892292c3bd0a493d6e24a83bd08993d6634783289eaf063407d813c9eab1cc4406874887071acc1c14f53818e167a7a8c49b0a2e166a3b8c80d0ee13d3e06382249e9b1e147a5c7eb0e253d2618583289e8f032c0174f458d0e17a47a1c6b90f9e3d064038816846f08d411b86809e7f125c2264f3d893e033a79dc57d08e13ce6337867b0a413cde248859a98ef154c7958c769e6b03ec09f4f338afa11d2798c6af0d662d0a797c3e909561dfc796c80d0f39149624a84448a3f1494338851e8b8b17142e086cc98ef31b42aa8c768b6f089436785b70d99117e1db845e9e5716f4248859e88bf117c794c48d08893c9e2c286cc9e4b1564791c6b90f663c8640f88109e3f08e414f4f1d90061f3640a87cc9e371ae43a287f710313c6625a84bb019d2f0e08581c297132e245cc852d17852e26298853717113c5e26584cd005d3c5611c82e104e53c4e3558589098a1562352c6850d49) (ReplayFast.packedGroup 6 0x5ac2878d6081ab1bdc65680b91a76327c01d8d230016035406c80d319f63574631827b193e19e433283291a120acc3878d550bea28144fa833b06b2335c0c888da8e1f327c35f86bd0d621abc7ad83fb1aae3544239860108aa287a37bc03b00161bdc6ae8d23195a02e469d822f05ba016c19882650e6a1b6c38187330dae1e3464f807b146e19e4336870f0182035467d891706a528de35886af090a12246ab8f5b1aa9245e0d58ced00c232b405c8d3b193e01ec3588f2b01e235947d0874b891612342478d571aaa18041d98555085d1c3e3588f97035633b40ff81f31aca3cac67d46f79a4632b405c8d3b045e0b7402d833104ca1cd436d8703193e01ec06c847f01823e5c0d58ced03fe359416cc07b08fe1ce437087870e661b5c3c6803d092e126c6ab8d550c02114c1d9842a807b11fc02d86b10b4613e428b8d550bea0fba01dc00b0d7e1af435d86b30d621abc173870f195a32e451b839f068a0eac01d8c9f19ae34dc1018fbd03b6359410a821b197a3cac2cf81711aba125c6ab84710c02114c48b403b8d760eac05782d900fe018c3588c87055e0bcc3a4874b0da61b5c39e86f7007a3cac0788c57019e3ef40ed848d0396022c002803b05121804660403d94b6190c66e81fb04ee33cc68b8fbd039600f2643c6bb07561ac464281fb0406321c6558fbd03b63cac10a8c83194e05c4321895c946f002c65c82d900fe1c3c65680b905ce018c35986b11f6e0e7c19883451b363cbc6428a370556324c13a8c450e2211fc2458ca71e5632aa51bcc8500b20b6403f86b10d5e19dc3368c71194e3cac0788cab019e12342478ca31942149c3008503146d3cbe358800908ee11fc24580cf01e2088c2cf8d909b370b6403f86b1193e335c7978f2b1aba11fc6cd4f2f99ae0b6403f8d650916366e6c9827918c5364e02c803301a636160bc8210801301fc15780d7001132e63878cad0172002c69d8c9b19723edc06b807b05a60b9c3598d85073e0cc41a28cd300121c4415b8c5f04ea341265cc70f195a02e464d8d3b05ce002c35f86bd0d661ac41cf83451f6e334c68e82031f7a076c6a58215043632e4795859f02e2351c24b864308e2350422989189b0b1ac423f848b1a8e3cac6a5471180b203740bc80c10dfe1c0c36986db0dd61c446bdc0690006054a638c0e508fe31c26b4c2f9018100f606b803d19ff022c17986f719eb203c3a54ce5891a033a63dcc7b0181330e3ff871099631c44657c7ff0e0531ee3828f4b02a51c3e13b870e98e3030432182f98e0e0be43a8c6e10ea1315e62b8cf50406332a62bc1fb03fe3382624c00707d5002616986b10d5e0bcc7cf87490012016402e86d319a6336439e8f5b0512180466d4a0f80fa01fc674485181ca0374638470f85ce283c031800b0d7a1aec35986790cca0b0c63d839f06620d1419480b50756033c7e18cb510a21c3c4fd83230cf219dc0868cbd195e32c416981fb00fa11dc02c80f91f3e039406e8c570cee19d46248cc30086123424780a51e8e119c1e3470f99ca33fc387485190a233fc68e82ab1a6f33b40fd8cd69a3b33a40fd8cd299ff333c0fd8ce490a31af416186bb075632d433c8665065233fc4288ce50e1f01f43874cff99da342466b8cbd01f2315a65ac1e31f45315e02c832302e20d840a9870d0ebd21461558ce919a6016407c8c57014200c402380431972214462f4c5783c6085465c832302e223d2387c4770d7a0b0c33c86771a12333c6728d0500b203e462b80a50142113c0f1810d196a3d1c0b883ad0862054c688870f0c021b5c67bc78d0855315e02c8031008e010c65a8c5710a305c4428470d901a1c32664c059006e036c0b9821180d2030410886ea8e3b1fac38e4c7b85ce1acc137839e941f1acc3578c7a80171af435986af0016332450782e7058631ee11c82a6941f332468e8d370452016c00582a90d7a1acc50780af017635a416182e31e5e0e7a507cd691992347469b82291af6002c15486bd0d661ac435786790cee19b416782c305c60a9c01280291f3233dc03e8d8519c6038407280dd19fe364c63d8f2b083a0e7c0678353091e283c28e81669b0b1acc17186af054e00946bd8477019d338e167805b1f3d07360e68730941f016c0b7819119c63e6c19d81fb141d35360fd8152999336146cd8cff1f8633dc6648331001635a413d8c7b01ba015c15e8d4d059a01fc6bd82a9073a3ecc7d880cf0da611dc3988f9f1f5207ec69b834519c53f0e0ee8fbc9f6303747d3c74905e533266c2800b1ad209ec63d80dd00ae366c67f82bd1a9a0b3415486b301920e7c1738d37045e0bcc3a4874d0da61b6c39886ef04ca0cec6718fa702ca03ec6648035030201a27d3c05702de0634034803519913e861ce80ce9e5f0cc41798f5504c9367e40687309b37081c7db4d8b901e1c626c2c00b195b1af435986af058a0b241718cac9af7002c35e86b30d5e031405a82c5059232b611982a6816b1aec07483aa801702e46a680b51f6e35a41578cad01d202e46a68fb71ad202d41578cad0556347402480a103c633240ee8cf71af6072c0054d7b830606046cd842118f5002e05a80b91a9a3edc6b482af195a0aac68e80490142078c66480a5059a01fc35880f71f8e002c671805903f63f140a9870f0e221b5c36d87190e0606cc0608d7b1f42)) (q (ReplayFast.packedGroup 6 0x3de38781ab05a603dc24286010c621f9c36d87350e9634cc3bfc05b01691d2e35886af11622fbc05a87138aaa339a07bc2af05560aa403f870f0d5e1ac47ad81ab05a6328c6788d2b1a22362402d80b50092122c0ff87330e6a1b5c36d87190e061f9c060863101ca0a0c07b8d868e1f126c38740f78d5e1ac47ad81ab19e20b4c075848f01421c3c0e58d89091607fc06081b101c203dc67e8cb5198102b635780ad0506309237bc04b014910b635986af05c60a8c4fa8cac8193010c05040ad8d662cf2055c03b083a002c01e82d3015632b405c80ad1936347c69f80d70912032462f841f1a8e190c3a540c98066104c03682670dd6005c369877f07d502b60d580ab195a00ec005803d05a602b406486f7085a0abc529442d883a325c6508c45016a122420940c98d62038406e80d7191a311479580c8815b02b407280d7194d02ae01d81ab007a002c05589f5141e25442168851015910b621686e1891a1c4a216c2d30d621abc370842d01c203746298c4f18da31dc3008be88dc312142448d7c885b107435986b10d5e10b46948cef1afa02d43008735166e2fa436d81af140910b650f80b50e72104c3708c6d0f0e10b250fc6b30d621abc6738d2b0c020ecc59b8be907d606bc372c78901821b9438444138e621ce436986e10dd61e1c2094951807627d420e81ab001600f41698d1f1a7e317c24480dd12a203ac50f80cd0e2635041d983eb0efe1e1c36986e10dd61ce4036800504cd287e0d58ce9141e0184359839f019e0cc424882691a961cd40ff86db140b1c0c06049f58d661abc17182a3057a09f24a8c85105a61acc3588a0f19d234fc6a38c5f0912190c5f58b39035e030437f87030da61b6c37587830827312403640ab807606ac005803d01ce01e405586f7083e104c61449178ffe1e0a3a5c07912a219e4332827b0652309c1af8aba8827107403082d30d661abc33b866d0c8635fc6a3848905c6108420982a70a3a00a40b346f7883e02b236fc0b507d60be639c87bf0f0d02b603f841d05a602b417c80b50e621cd436986db0e921c0c36f86431afe33cc6c8848903fe030236fc6b30d5e308459c828305ed0be603f82d30d661abc6978ce71a6611fc32181ff18422ce4060828305f1107602d805d1a5102b603f82d30d661ac435780ad08fe190c6108beb16720a0c17b87490da61bfc39880c1016a06bc67340ad8d6234bc6bf80b509121b7a055c0e70076002c01e82d30d6202b405980e101ca02ac20e841f1a5e35fc05a86df8e721b843c383eb07de0ecc27c8d87092e168a20ec0610d62104c2488f2b019e0b8c67c441380c21acc6a38d2f1afe0b8c1cf80cf0662125c1348d870e720ecc370878707d502ae07280ad05a61acc35780c9082602ac20f8d471a5e0b8c1338227054d032607280c90827107c6c840c981ca02b416980ab016a107c69740b5845e099a055c0e5016602b439c86e10f0e02ac20f8d7e81570fac1f783af09f602ac209841d1ae902ae6b884171b1d00f601d800b1a46016c16e8a37019202d436f8a1f1a7608bc055841f1aba038c67d8191007a359437b82670e721b843c3840d1aaa0fac1f783af09f6354420b8d608def17d42068d54807b06ac03082dd00b619e401e87870dc21ce437b8267066217d40b2816b1aaa03ec7af403d946e016c01e849b092e35546ab85f5085b0ecc1f540ab9a46287c69d822f035633b406880ab05ba016c3588c6301b6037c67d8d5d1e5609f46b28049085a1b5c39982670bea10146aa442d946e1cfc3c6874b0e26355c3008555051210b4154844f01491c4e35886af1f691b7e05a80af0192002c01d8d2305ba016c66b8a1f1a7608bc48b8c6301b633ec7e1833b19da099407c87370dbe1c4c0bc8152922f00ec691800b0192287c69d822f19ae02d405782dd00b61acc35886790cda0d4c7db833b073e3f0c13280cd19da1cdc07c86df0e26054c0ad817d09f235842d1840b1aca140c6aa40d58766140c1f840b5819200ec691800b140a287c69d80b5019a245c06a89f4922f08bc16e805b0d621abc0d58ced122e099c2fa8d551eb6355c300870f1aca321e2aa8bf28e1f1ac43874917835633b451b82dd00b61ac439a87390db61b8438187870182245c0ff8cfb1aca3cac01e8d5c816b00ec691800b0192287c69d822f140a28dc16e805b0d661ac435786790cda0e7c1988fb3016a0d4c13280cf03561cd467686db0e0603040ff8d650936125c6aa8d570bea180459b81af17d1287e51b8d2305ba016c35986af05c60a8c15e839f054e0cc4113827d04ca1ce43708419081a1e1c6a88d55075e17d41f54a058d661abc03e807f19da34ec7cc82e300520a9a4faccd7146e0b7402d80c10e061b6c39a833b0def016c35986af04ca3ea41138d3b05b30b8c15340d5922e34dc7e18cfa8193002c51b803b1a460b7402d86b30d6232b464f80b900f634ec37b80d5019203041cf80cd122e33ec16c8cd71a6e080c7de8d6511b7086c2cf42d9845e0b7402d86b10356236c6768d5503fe17d46b282671e560b646ae491783e607d467681ab19ad236e35881ab19da07fc6b2870f8a2e168a064c0c9045e01ec16e805b0d621abc37f87010e061b4c36b86db0dd61cfc39a8fa904ce17d46aa8f5b1aae180414482b31a1209ec631833b006601a466b816f0316) (ReplayFast.packedGroup 6 0x1ac47ad86790cda0d4c15182e3016a34fa151c6b3073d06be0d58d40815b0bc4055800b007a0b4c01d86af0cf219b403f83531f6e3e740568cdb1a560164117833b1f521ccc36b873f05120aa415582af1a22328c65a80490142330410a8556815b00ec0558fb701ee0334336867906a63e7413f807f001600f416986b10d5e3d6c0568cd1035e34a4140827b09120a8c62d40ad8d5e1ac47ad80ac816b17d419d8b04815b0b4c1948cd90bea02b405a43298cda19e41a9833b065110b635886af1eb6112465084611afd0bd6144873d0da63e9a178c2f100161214055803d00761ac435786790cda0d4c7db8f9d01ee0334171842d19a6180417a8009190a3f0c66585eb05520aac66780490142086c2cf8ce10aaa119c57745eb8c020b4c45880b488cf1ac435786790cca08540f1893906560d6455242f5801602ac01d8fb701ee0b8c2168cd30c0200f435784671f8632b417a8c8488cf02bc00580ab00763edc07b82e3085a334c30082f1090a020401e82d30d62332c62b8f2b08ce3372216c03b01563edc07b82e3019a19b433c835305e200f400586b10d5e10b40fd8203067617ac68e8c570c023cac6798643161117ae35886af1f323ef407e821b042a167c6a58cc70c02155e0b888fa88cf190c2f9442d807602ac7db80f705c619b433c8353040e0bc402d800b090a1094040803d05a61ac4357833b0e2210b462f860100123ea45778c450e6a3f0c36d8c4f0e06254442880c0885b3edc07b82e30cda19e41a98f9d1f66109435e867504f60b0c121841d04f60204169841f065218046828c9b1a8e0adc638441d8cf219dc33a8fc3008632d4052810d005e0f5420683c686531abc58542f18016121404080ab007a0b4c01d86790cda33440d58d1f0c020d4c7db8f9d01ee03340d78281054609ec62d42a380b203740bc80c11f3e364c37f82a9192e1b4c65a86eb196e00d403442818d6207ec1018ce71a66236c7de41af9a3e1af435786790cca0b0c680827d06520aac4fb8a0706b20c8c46e8197196d06ae17180f78d6619e43368353073d02ae01e803b00161afc35e86bb0d661abc33c86770cda199403080ab01ee0b8c15182a7085a119c656801f0052093c0738f59019e0eac0c8841f083210840b384ef0a3a050c24b846b03560a042fa8d011a5e349c0d78cb68503343c6bf8d6d197e06be321845106462a020d5cd2b0bea35f207bc0ab0356002c01e82d300761ac43578a0f01ee155c2f582f11a563d6c20e8d2909120a2c140862d0d661ac45fb8b47050606bc6b44281807600f4145800b0c5e0a02145c0e501ae34bc3708c968503002c01d86af0d623d6c6948489083a00f4169828105ee1d24369828b17dd0a0635786b11eb610743598bef167e0a042f8462f8d5e190c69786e1195a325c17ac2af14ad0bc6005803b035602ac2ab85eb01ee283c01e82d30d621abc02d82f51eb61c3c1788d8905520aac157848b03fe3444651827b009231b406e80c10dfe1c0c36986db0e921cd47d483311f3a3edc0508cb5042a0bec660862d0302256217ac00b0bea08bc01e82d31afa1a9c31782890e7a1b4c3a482f505e6190c06b8d7f0dc23282317c00b0bea00f435986b10c5e18b43f386e1195a32845208a1d01ae1c623f3c03d0d661ac46bf8bf7168e039438cc1af19c51a9e00585f5007a0b4c35982ab055e343c650827b0dc235fc428847f0c8617cc1418b468be708bc02d86b10d5e2fbc2f8ca1f0da617b63a482fa8bd71ac43578ce719e217d47ad8cee8aaf03dc0d580ab007a00ec00586af0c02155c67385f519de30bc321840519e5155e00580f7015600ec2f686010e3234cc3878d290be217ac61a86010d661abc4fa85570d4e0dac5a1428b8dfe1cf4144828b045606bc68080c104f6037462d45ed801603dc30080ab007a17cc2f685f50fce22c415689f50aae2aec353c6a7146e0dbc7984abb98761c3c61f4a378cc21ae479087f8943f1bfc39e80c1035e0a324fac6b10d5e2fca4a8cc7718a522c62f685f30c021af435886af0d4e295c5f98f31058609542ab836f048a2b0c60c868b0bca227e3308fbb0f951f9e00580f70c021c6635886af190d03de0d58a0f0156002c01e82d300761ac43578d1f19d2016c2fa8d3f1eb61c3c3f38d411a9612140ff855501821bfc369874905f618b45f940ab8356002c01e82d300761ac435780ab1eb61c3c07b84671a3e352c6748d41091602043f3805b0e1e352c0ff8f9f0e1e352c2aa81ff0102016c38c80c10fcf039406e8d47080e317a38cc2a90102016c38087030dae1b6c38c878d0e6a09a413383310026005c7ce81b30852072c2278089014e326a233c40d085903de055870f0356002c01e82d3007603dc1788601016a339c2338d32816b01fc02d822f016a0a243998713901e1cfa233c00b007600f405580f705e2180435886af0aaa2fa2178c07f0e1e1abc3588f5b035633c46958d8903fe122c67180e501ba361c2038c6c81ef01fc38786af0d623d6c0d582d305520aac15780f70c860bc42338cf11a5636240ff805b016a122c4b34631995e1cd2233c6b10d5e121430084670c62016c389889e8c63121430086310db61cd405a84051a5d1d2e10d83aa8c631f9c31a446780fe32ac68d8d331b22012402d80eb014a02d422784670e6635dc36b83b119ed))) (q (q (ReplayFast.packedGroup 6 0xb6c4fb40d5890603523f6c5831eb91fae3598f628e7b07d439e408f80f6023a036c05700d901be02b806e8c0f1aa430346058d521812301c6a90c05156635585588bcf1a1c2f341b180fa06c2132c05b04c90a2603f8288836701f40d941b780fa06da1f6c05d07d90fae02e83ea811701ec045442b810210aa1f4c05d07d10fc602e83f087df01741f7426b80b609aa133c05b04cd09a602d826882b701640ad415580b205520abc05902ad056602c815882a701640a94429810210a2046c07b01190c96345832489c71a2427144e18d12138226fc68909bd0a3603f828c885f020421743718d5a0dc22aec6ab0ab9156e355855a86eb1ab41ba43738d5a0dca26ec68909b917a634385e88bc71a1c2f145e58d0e17923f2c8070ff91f6640387d88f63201c3d847cf900e1f3a3f1c81510251e5640a87948e8720543a146d98ffe1b623e4c80d0ff51b4640686d08f1720343f2477b901a1e2a3aec77b0eb91d1e3bd87468e4f1dec39347c78f921f1a3ddc7c90f751eae3e487aa8f371f243cd47258f921c923eec7f70fc51f6e3fb87da8f331fdc3cc47d18fee1f42330c81f0cc11f5e40f87dc8f83207c3eb47798ef21f023d0c7790f411efe3df87ec8ecb1efc3b247bd8fd61ef23b1c7eb0ec51cb63f5872c8dab203c36a477d901e1df2397c80f0e5d1ae640e86b8902f206c35c481390261ae2408c8110d711fe640c86b88dc7205c35c46618ff2198200cc6e300311b7636e80188db31b6400c46d58daa0062368c6d1003101a606d805700d1324e1b681fd05ae0e4a584c05b1611323607c80591a991b6e35586da865b1a3c196461b8d5e186a139c06304e50dfe359837e89e31a34278456b8d6215aa30fc6af0c3d15b6358856c8adf1ac42b745698d6215a20b2c06102c905ae030816a82db01840b6416980c205a20b3c06102cd13de34684f689e71a3427944ef8d1a13ba27ac68d09e91876357861c8c431abc31046198d5e1862195c68f06550cbe347832e87031acc1c0437d8d660df22b8c6b10ae1321e3478f48990b018c78a428b85d60a2a055c2cd00fe0bd2034c0ab00d128f6030818d147931de2ed802e8e8b1fdc3a24c7180c206440b24c6d8c4e0b0a631c6cf07491cfe67a873e8e3316f479b407181ba01c21cbc719072d317e2dd822487f301941fc477399861dca62dc59f0b42133c2b747778f7e1dda3c4c0dd0f111cd616d805b0e69315e36283a498a705e40fd828586760a1239ac1fd06da3ea41cb87350ffe1dca627c337067239ea3c9c7790f25312601583e2988b00b41f14c3f81f6148a3c1c18904251c1602d878281831c140604c3b8a9e174261ac41908d5308624780ce97df1244067470b8fd61c2a5f5c05704212fa632184ac968f16ec2914b3f80fe002a59ccf510dd5254602b8950966f190c17d4639819a18e2458c3b3116118c631880c096130b547d44b058f021e36407878c8f070cdc13547038096028a37fc0c119620552035c0c10dfe1c0c40687ff0dd61e0c035800707d12a0606086ff0e0620343ff86eb0f062a041f44aef868a0e7a4fbc1fd00fa27da55dc5a509552a06003806c943f12442d14a0f867a0a124fbc0f913eb0cf400549678972033a047c033011d254617d8f551f5124e606086ff101a1e7425648fb85d618f246dc2e5054d1c2638480c091631804217420f8b56083a428c03d0f3d201615582f28d4f05cc35347fb8dfe0302377c6ef0ffe1d3417d47e780ae01c23dac0c10dfe2034375806c8a03140451b47a592ce099a3c4c17905091c6638c80c08eeb20543fd86608ed71e74255474180ae1d023b4c03d0e991d0601b80688e7b05cc06d82cf05091ce602b806a8e63015c01c806a850b015c39887bf0e720994009800505091cc602b86f30e2a35ea318c63104d11c6e06083950e331c14387c7eb0ee91c1e661871a8e031efc3a046fd80c214340b346f984660b12374c7790f111b8638080c0841f03042578f2d0dfd02ae055820e8dbf00f437c428786da0a1a36dc4c50b12156a36bc58917fd1b4e03f82868d7b20543b546a780ae036c0fa820f02a6330c39546758e821efc37e466584720b8415346418d72200c40a88128c5f149c0c9851c8be71ba43d545f1902a1ed22f6c807100917ae38380c08aaf20543d24467835e10b635d83a4883b0eac194c0e919690bc624e8640854703c4145c493019d0a0624f859e835f002417581ae8193039c06441af8d5e18e20d5c80d0e7903de2dc8522815b1ffc39a40ab8e5600f63ff86ee807705cc107400b80b20304658815a801300ec005803d01560bc40568d2b0d5e1ac47ad8d290912334402c828b05a63edc07b80cd05c60a0468f800900fe325c06086e10dfe34bc36986430bd902b605680ab001600f4169803b0d621abc33c866d00b60d4c07b80cd05c606bc7ad844d075a06ac66c8cd3091217d436f41ab8d5e1ac47ad833b03560a8c69f41ab80b60b4c7d487310da61d240d580e501ae10b4151c5f5160d06be01d80ab1f6e03dc171866d0cf20d4c7ce8fb300b602b4178800b007a0b4c35e867519b606bc19d822f04ca1cc436987490356037406b8c6d194609ec1618243083906ae16986b305e60a0c56840b5903e1da2056c0ab007602b405a81ab19a502d605682f1015600ec00581af016a06ac68f40b58d5e) (ReplayFast.packedGroup 6 0x9aa836c20102b541ae2bb84331a4541a62a285c71ff63c62546c7f90fba180a3dcc7dd0f7123b64768a8d118a045c4d94a8d8226046449148ed91da260408a8a8c90c320844138119104920ee430883b022e20f2430c11502262182833c8030f9a178a823c089071e411a832c6b30d99418e34986a4a0c3131c82fc69f0d0141762eb85e2a0b7196c26c85e6a0b31b2c82bc1ed03d6011c0525055887611ca829c79b0fa511763fc879908b9414634f851ca09f1b14361843508e141362eb87cb0fae180a825c62d0bb2180a824c627013e0b12823c1d90e461382624c01d1891411602580a89d231f3c3f94e8d871e4072740ce8d066e3a0271ac5d50d0e28da718ce911c6a11447184e9188a611547485043883213ba820c4a7103d40fe7fb85b0a07b0f342f1503b8f56137281cc58508e140de2a684f0a06b01e40d250338fa21d62818c10f03dd40be2bd853f1eb93ade35c872703ad391e15982ab1c8d38f671e82af1d6d40b62eb85e4a05714e4814c4c309bd409e260852f09bd1eb63ae87aca04b1fe43738644a0471fe43e885e2a0431f743024d919b2218121b8c6ad070e0dc23b2c7650de51b7e267856e811f00cc39c86df011d17ce2f984de9d133a24371501f9f76137280ec6850d4a200c80dc7cd0fc619542f2437185060dc211fc23f04821a0280cc68104820e0a80bc5f10f8616c280ac48107660fc4582842ea02716ec2d046d180b608a43685011890a0ecc2fa83f087df17d41f7500f81f21bfa806c447089a15dc7e4500b8102120c3e4412f825e0cba2c7c5a70b1d40261bd81c088c715f423186cca00f08cc14f500587ea00ba7fdc0611ff53c562678f14a007175c2f3500188a6114470e4d2f9a5e0fa27ffce2502f638327fec6210c4611127fdc0650a3d3fe607880e91c4519d615786748da701340a14675811619d43694ff78f8e205a7fac2e3019d3fce311861a9fe31b543764fef9baa18046e646ff80b21bfa7f6c051005d3fae06380c50c793fa6313809705891cfe16682f30e7e1b4a144c2cd04560aac1444fe7820605b27f2c37b1ed93f8e1cc831106f93f862c2809f03e13f7e53e838b14393f7611083aa9fb70ce473e4fd98baa17927ebc4c10a56137a7eac2551eb13f4e095832a9fa30f5c0174fcf82660caa7e6c57b1ac13f2e2bd84ee9f93133c2b5414781fa07020a0c147003a05027e3c4c91f293f1626484ee9f8703ac25e4fc18f9e1f827dec0eb01493eee3d588169f6f15d426484f09f6b088436785d09f6716041ed84f49f63155c3e685e30cb613727d7c4c909e93ea6185832c9f4f0c2c1954fa18d3e149a7cec3091e993e6e34f83509f33131c2794f978d9e171a7b1c079034d181e3fc87dd0c0d3d7626384f09eab15242774f4d8d3e05841a84f498d9e1a3c3664f3d852e0e0a79bc7a70ed93cc6367821b074d3cbe2bb843b0ad13cb62bc8f149e431a7c0b085430a413c560de856a9d8f1edc744c7a709bd39ee39386b89c9309546434d9b84aa33fa6c9c13709e936463eb88109b1f14dc26f84dd021e0f240f88475040e128c2da4d89899215a26c3c12d09e135fe2a485c69afb0a5c30d4d7b90220c0405a83748c8319043524d77852e0df26bac30b06f935c618083749adb020403d8d289ad317b43f04d29894e1162627cd29189e0cec7634d658bae181a6b0c6cf0d991576261855c9abb0b8c1bd839e9aaf016c3c389171f5a281400782669aab020424287c89aa303a40674d4d8aee15ba6a5c0df01a603747244d4787d62ce40364d4181e22fba06ac0590a0603547a6815a9a7f0b441c94d3b807234de06e806c9a6715fc0f84d2f96721ce2695c043014534a66278e889a4f040c6384d238b32133c2b44d1f8206070268ec62708e5346e19c81528b9f153c2e4c5cf0d8a172268bc0fd03b60702688c1c1038a042c2b44d0f80fa016c16d81fd1f5d342601b806c98ef177463b4d058bbe1a021e0c33d19250efe1e083bf0d01340637483e8839b07341324cff86123d6267ec49b07f11d5e3ab832499f7367c67a4cf98dea1e842574cf78c46187a67ac337161133ce03080ce99e3034c019873899df0db40fe81b099db04fc0a380ff1eb133a62a084c71f29339e2d684aa99c70ebc1f44ce181f605b2665c06105150dc6665837099bb005c1f54cdb893e331a38cc5530e3133661a483410d01335e1758f3c99a712442d04caf995e2c22668c33b1919333e1808370999702d44084cc98a06056a663c2eb0c7d330636183aa8e17048c128802e8dbb1c2c36e4cbf876a0fe265ec23704b932e67d686f30fcd32de066839e996b18941614cb181f60592657c7370ec60d82656cf430bcd32ae17580ce815708bc0554ca78f661562651c70d19190bd615782cd00fe203c00282f4994318941624c35883e30d264fc1810e71326e17988150e99325e0788224839f073c39c43bb87760ee434049f783fe1f224a8c739039e3232458c3a10d99207e40b87c70b5d20760b787e686ab059c34f834e869b0d343398354903709a440cc2f907d51c3e3878c92902b00f4036407180ae01c2409c0e11f8106d603e81b485eb0b3417a480f80f633fa3d2c05b0f4918c602d8630901b0b3c4a8441380ba104a403c1f519910a1e03f82868fff037c25547fd85a20bea3fdc0811161164624585908fef)) (q (ReplayFast.packedGroup 6 0xe0c7b0837ea3530e341c58968a34f3c7435251a586224182320c6850c81468e3718f750f9e0c948ce85e6a3430d6456b519f86b62b62163c293058d46761e4810f09e9466e2ba84c900a2013427a51998d162e9c8be8a30a32f0e6c1d25195898a28928c9d05d207740ec3e951918986463e2608bba9f1316147c4518d8716205a8c5c35b1605462608b84dea30f0f3480f5185821e0c92793c6b31e4d460e10385c8a3030f347d8517f86b6282a8bec38b049245228bdc0e9014145e608a88f4a2ef1f3c7ec46078d52181a8bac27f1ac9456e8ad87d2a2e70f942fc5171899e414280fc689203d45be1ad8990a2db3f8c1cc9052a1df0e6c067465f8cbe0c92829cf6b219d024604890ee88b7116c82985e680930124054516b8442172a303c3cd0d12205c37186070f361f3c22d82b3217d41d61e19074977f14b429b8bbea2d31f3c85f5167837a4194334856aa2cb0c441cc837e9e37022478d82b8a2c701240515161a0660c928afc48d0b8d457607580a2a2b71eac2715159878a177a8abc35b161545561c689daa2a70e641d251519f76138a841c3cd2105453e1de8495088d45361db8422a29714b44df4bc18a5a2f028a4c6a90bae451e7a185e4951b1aa42eb8a8ca19b433428f5145818e11328a1d04b1ad2418a8a0c6950d2e2bb289fc8f5227b0d74535513b86be253289cc44d091a11d289bc5b11ecb3d9435251358386031c015844c9b2716041f08d92a2670d6c57f47e18fc21f3c82e513181fa04f2897c6850d0e2ad2896c58107b63e5427a854d027944ae10a8fe0a25307240f7512789a200ba892c4e309ba0c8c82d512382c234ba3f7c7d70fdd363e2c288031016155c3e38d8ea243138488fc7ab0fa544761c689e0a23719ec337851ca2330d4488bc1030385197e32f84de9ef33c4c7bc8fd6a22b0e344f351139cf60762888c5d52045443e3ef87f10c89443608c81171195442e01783192213134c3405107898615747bc84dc9f43134c0b18fa09273039449c51058a6e138a862d0c5034935c61c28d70a20718b45d651018d4a1a5455050ff897203ca87ec9e302322ed287dc7e50fc143e634286891521265e1c2838d132d2bde603835b15ed268e1c2838d134529e64c2838914f13f067e085e4a1ef200c35250f5840e0e8a879c6870c0d43c607e8144923f14c448f50ef897243b61ee8474a1d70e141c689928c0f1aa43034d7b870a35ea303c5d70c0d35ee3568d7aa1d31a5c5354a7594ea0e244c050e78a6e14ac54f50e58d522b0a723c5370a7223ca045c2d101151c2e12c870a901f035c40746e5890e1b9271ece471c792cde0728b368b1f11f42c740d58406035217ac0d705e91e261678788901b03744064f8587123e1264fc035193d428631290a0a0fb07fc83e50558aee4152830c68d20c10fbe24483ee9a37080468d47fd81c21ff23fdc4810ff516461028590a1bf15ec7aa50db8af2436a856c479215942262c290889e2b15e478a4f1f85c23c7a86cd0d921be0292871c449088e13241db84f4a1c3064c7a750df803e008415080cd088d43762fa8412a1b706f42b650d9818a031c150802d088d435e17280cea1ab129c2d750d38d161ab41c287f8a1a3092415c50cf86220d3a866d0511479432e2a084ee9a5f151c28f406b80d600040088d2e9ffb3ff430d50c98cfe0d4a863c30b06fd43160b58ce1034d430e07580a68ddb126417286150c75104e3768412a0df08bc83750c1809a051285fc3cd200542f61c6838f13f136ee4308dd102e236ea85dc57b09e142e634c8695185536de430817d1293060c6db4919929224641e68928a16f3f642f285d716d92dbe5d583cd16dd06c608581b0a16b16b42574d2b81ce34aa859c4c90ad542c629b901ca15f23fc47a835b12bd42b61d88451085142ae1c1839e9ed708e47b542db85b60cdc31850a9892e159c2cf50a78c46176c21c8618a14b00d406e8738a14701841a58343047a1a041e2802e8c7308c413946378c7218da850c2970585427e02580a09caf36ec0bc8e56912314bc299853517351b9603e805d09f607fc3728ce2910f224444385311109224629b852d11212bbe2fa8aeea13b16140f8509b8b0213d284cc1dd0145425e26184dc9fef3fdc2da50958ace070a849c33d0e7937ee11482648eff08bc3d242d585aa1dfa6d7cdfb08aa36ba83fc1bd20fd42463c289171e9628140068154a11f19ec3378522a11b17542f1508b88761862844c627013e11d2843c3b30851403e0fd900e9a8f09242f446ed802e00146a343d380721ce41e9877d0dd942163758f5107d1420e26084dca103032c03280610b4242042cf4df780ca018402f8e071ba613fc6fb5081899e148a6e0c17d1b8139560ba8db69b7337040b88db890c306140c081791ca9214e135885302b520ee41d88609cdb018c030830906a53776030805f1cda373c0ba8ddc9cdb06140bc8e6c9a7f07dc69f428582f20a12209c41304cd41fe188837e95df0b741334815828604f42c184ee8e0320543cf46758042009c0168f1709e515961738aee850f0edc22241b18aca0722045c36d055e022c0d88003002619d2045c71f0e3a1c0437d8287000a022a83ec555036d19d61668674a0f707ec07c815aa0f303a40ee80a0a0ef134483ac3c50d0141ce0c68166a0e3159c292506f85aa) (q (ReplayFast.packedGroup 6 0x1fbe3d8855d23e61fbc56481a917ba154c2628bf08fdf154c3f583830b3a2f745648a5d16223dac2c4824902da3acc19d8e768f6309042ae87b1004a2a9c3f7905315e11fbe27c835923bd00960de87eb1ec20e0c7b580248f6309045fc874589923cb22aed20102350f3e2a08f5c860f094412c802e82370904342855d0a6e1d14183903102360e641e78bf321f61f8c40888030f66418c8ed43cf823645940d48fe31ed60e6429b83cf1482130c829834d23b228ec0a486910f610f3e08d916503523f8c7b583990a6e1a148be8aa90986414c1a691d923fe2a840a486910a09046e3f790310a6e1a140e585d7212e45f4554886910da29ac6dd84c30d2e200c40091930cc2155c1e583cf02350c1e3a28241037a45941c187eb1ec23dac01283070fdf2c2c1ad8ac2860f3cb425f827f037a45941208685212e45f453587ef060d425e8bf89fa8e8b1574120922b202e3f4c3a28b0b06ba25623a2d0171fa614dc3a28c87048a40b478e87d30d2e1eac91488fe8e8b24f41ae8af28abb09045d9855d23322a4a2aecbb31fa6405c4968ae70a7a1a5c9268f1c8483307c607855d14b900960de8383048200b42bc8f15099e16642b780251ee2111a2aecbb90aba1d1418882fd0cfe1a1c91088b7159230c484b838b049206f42bc856f0d72441c3ae8b7d064a491c08b90ae8e8b2ee42ae8745212f1a1c9108ac918622fe41c582490bae130c35c86e30eba1e9c90e895f042a425c9048b10a12f0bfc879832517ba043c7b1c5471ec51d1691081bd0af245941c1827f15922c441c587449f171a7c7c5455d8aba303a80bc30b1fa647cc8f7455d977248ac2ae47a3879a456c85f455d861630c45fc8f590fd6157419581db07451576122830b1fa6257c84b8b7d116e0e6c4b3832b035216140f091f10f521e8c3e887b32006405c2ae51f1821e04ac815895ea3df3f8c1cc8f6b235a1a7c9014a9786b62a5a7e0c6871f821f8c40891490fe21f5c32382ab0c093f067e087f10f9a1f7c81682b10c091f863f0860497e347bc34391f10bae29545f8925587163c8a8f8d257071647c492a8a08a4af1b8c40b90f30f761b6c5785255a1e61eda883c6870d52441a78ec6a51e3a40b2497c53b0a5a24ba196c7cd0aae40b419684de8a0b14142ad4ca7994e1f2a929c0c10f7a162a8f9c02923e5494604d909ca48f15e40de8437248e46e2911d22318191d1612482ff0e8943ce17f869d0fc93dde10a83aa8db306a40f5430795421a7456185d710da21a487286870aa606f479684bf0cfe13241c18f61152609fc113852b203e43cc4088a37079a0f2c1e787d7060e181436c84850f1e10a235bca4f07162ada19ac6b70d6a2a8453584c50db61a7419a8f76a38b14ac84150178792109423647efa02e1fbc87dd1c51585405e563838b14b51fbe2eb86b70d6a1fbc1c58a5314161a6c31682ff21f618123f7c9fb157e18b47e087ef0c093c4e80b8f12865b043c122832ca49f129c7fb50978a72425a926c2451eb13f062eb8647055a0ad47e086049e473c8c36d46058bae181280cc6b320323d820c7c18f08453cb62bc81bd1e5a4836906856ea4971aa47a1905ca4931d1c3ea52478252026c0f750218ff2175c810524587e60f1a8bac3db23b945a60a7869d098a1ec62c486db0a0b1ec428249678962259a3dcc7b90c05441e8b486e2a12f109c1e69097220e1ea40d487dd22ea0e0a921c68722f949061df83f8a47f1a1c8a4523d879a425c88f85e8a4771484291849b0b3d48e60f581ed008e050a91bc0c70b4148ae0de922aa46b13441fa83c6a4670c2c7e95229a45240aa918c497089148be2688680a45b1234224522b86161fac64352199e464862914c10f0655489e90b9225809607ba911c62d180948863548c30a43f125c22346dd8d521f8a182c4a30b0e16ba08dc35d09be0c1c18286dd0235487608b902aa4371b2c90b52198986156a90bc1eb03de03a405252158ca2407a818c6a920612b8634b869315c1484e5ce853d125936ee87486a49b6f36dc6dd52118922483e219846aa41b125c2d04299a3720df2012c02504860a64067520b80c2017c0d1520987320e8a467c35b119d481e34b8693160d480e1cc816706993dbe54d88ef14ca480c2628f6ea40b1764316860494c31a5c34a8a60a4072a942c48a9aa40304e419551ff955247f62c48aa0a3f747ec4758535152947ee29e853111cd47e67f3819ca3ef46e41bf51f591be14cc51c51f383723d828f8ca3f0db628e28dcc317063200ba7adcf5b237147be35586a917e144e689c8472a3db0d6c43b51eb898e160c86551e9898e432a8f3c35f11c147961af90aea3c70d7c48e51e186be25628efc93b1e822eea8eec583025a153427b51dba2ca3f8c0d48f6b0db6433c34f8bcea3b30e6486751d7897e13ba8eac4970b3d474e1ad8af2a3a30d6c57d51ad862246b2829c3991fc61a7c82950318d562fca3a2c68b0dc61fe47ba8745064a0ae40419030a39f129c0448458a39b022464851cb84923d128e4c399074d471e105903ea38b0e2c52b47b18f621eda8e1c3b707b6112a8e0c1a922c946fe34b8b0aa37b3dac1a651bb83b6070a8dcc1650a4d469635991a4a3470e2c12491a2a36f176460951b59eea46ce32e8324a3630e2c52e51af871625c28d6d05306f946ae0f084f49ec3) (ReplayFast.packedGroup 6 0x14f45a64edf8b263f2275cd1f514893ad635686a916852cb635586ad165939460dc812303dd392e35891d69c7f38fc76f8e4b05663ae2722c2af1ca138fe71f82ab056e391271fce3f055e3ad28edcebb1c9e0adc77751d78a22417a76ec1bb1db9417e267905ea39708cc1524e579cae06040b88dd0a37b040c0b248ef977623bc5ea51a3876e00ba508c38b070a28428ccc387070a27ea667c385199d46561e18444a32719fc195518f82ce0d4a87cc68b21f13f4e33e908f1fa60cac0918164a1f743ec52e500f8a06403a8bed1ff15610d561aa834ca21315e4884515789a60432884c4d7037644248a7d21f0add44262bc8f230ad6111c0dd8f46971f1d148c78b8ea20f0d4c0838680a1f730c41418b48a1cf1a7c88450e3824600ba865c30d061e00ba288c3132195141e28885070d0143662678f22a1970c5401750bf914a228c2c48898a12f160c78b802f024a13c2829c09f207140de0b0834ca02f04ac1974fd18cfe0d3a6bdc68b1af53ef690386a49edf24f42c4893680d701740354f5b81fe04043404f3f862a0d3a68ec5851a393c8e2bc85689e2b024c0f64edd89ae15aa759c69317a539de14b90489b7747b44354c3b998e0e8a2bfc57f1ac124ce1c591ca924f249c296853b12652896512852d0a762352512ca250a6a234a493cb870a6a249a55ccfc715712fc65178a390a5e237a587c1650a452bde34b8b0e95833f9c0f54ab98afe0f6c25b8f9509ee132c55c86c308ea11ac0f18f3f0b912ae62bf85d10b8e078c79f846c954b06f42b74a9794a2092455e4a6584922a0a530c5d70c0523be2138b5a91d31aa45d948b3860e3d6244fca5904922b1242ec6cf0e950aee92482ba9063031c2d147e5913e3f623dbc4b718751ebe26191948e8b130c2628b8a8d6f18b47e0418f8b0613c2012c02517fe00940c78c188abb06f48b2418f804a15740c7831106160ad2303ca9715d115762ae90530c0d15760c78685004a1574303901722ca06a43548bcd17ce1adc7914607804a063c15a8025031e3f4c581835d12991576012818f037a459491582b5a3162ada120c5311705063e60f8025804a0c2c188818f04822bdc55642418f6e063c012830b1561063e0128319062e19fc0c782410b060ad429484f109de04b409b855d0a7a0f5c41891b88abb22cc7e842b5804a063c15a8607031e30c215ac241031e00941858ac10aba0ad41858aa50b0619fc3a28757825a40da2aec0250616063c56082410cfe3cb415acf4105690906012818f04821574303c31122ad1576012818f06162b0a15ac8e911dd063e3db87af031e3d042ae418f9572009418582b5031e2ae4012831106160bf42eb86a90d0e2aa45358a9309861a5c3ba88031b75157655c802506160c4489f42b1a4623d6a0c7c7af1572009418882fd0cfe06f42bc8f150ade16640c78a65021e0ac47a085790aba09241c583250eb21f4480183c921950ac6188830b1e8244fa0c7c1bd0af2009433f856f0f5e3c542cc8587157219cc15886070a5214f429b9081125a085492381eb03da111c8a78129076e148c7de818e8c0f06f42bc867f0ade1094354831106160c64303821503d6043c8bf82fd0d0e09241c587568c0f48e410382190c0e16c43e187df1aca09fc1c0839b10ba033a303c6a90d0e0e2c81f42b1804a0c2c4fd802515720c2c15882b58a6e2a4a158c02506160c4455c913f0af206f410a81eb0252043c0f6867f0ade1094185886b1526491c5428fbd21b22b1c30387a3094e0ac415a8edc8f5f1ebc3dbc02515720c441859243212d1ebe012830b0cfe3cb45f883111572175c35482fd0d0e2aa42c18a611542131489f87e5025a08543db87ae97e3009455c831106160bf45f885d70d5229843438aa1152613043ba90f697e714c451d4ab997e6090401282fd0cfe29742c18ab897e700941858ac89573175c354868723452a6e05281ec94cb160c27a81ef08ca438a08dc215074500960128c0902360094343917d148d298e2968bc68f630f248eb45058a6a251a19ac3d909e9046e08d802515623f4c4a3901706ba2bea08dc025155e48041204025804a1ec4282853d0a620cd408d924314763d0447045058a0a009619a80250f62046c5318f4123c1298e52b86ab0d0e0e2c1ad88170f762f5c36d91c11615233e469835d13f915761af88ce8a0b0cd43d8855d023614147a0835f20a642ba282c11b0b060cd401287b10aba298c096821503d606a49218a3b0b12131434a90970a0a0e647f181492379298e19a87b12486479a19ac7b1066a14f42ae811b14c63d0447a4a638a622a82474c35d20a6299219ac55d066a2b0a3d7c6d90db51d163a2906315711d1654d8553100620042f887af0db647047b74335804a1ec42ae811b0e8a160c10a812d03d606a47a08553066a0e647f191ad1ed647fc5508691069a13140a48504866b47f453085d70d562a842628505066a19023a2d1f323de157489f87b0804b1d1482988e90e8a00948e987b091d31d14829855d0e8a009408d8f4111d21ec41ae8a628e8b046c3a287b117e614c45de4bf38aba1ec408d8745155229045f98bbd04921a5478e4bf18a62439c5434b7f8a6214dc5bf47ef8a6214dc51247b18aba09043d890531e822c444af835915911ec63d8855d0fde45940d486ab0d0e2f74564925514b9))))) (q (q (q (ReplayFast.packedGroup 6 0x1a343478a911256044c4dd52e18a6e14ec4a052df9376045c4c349438a6e14ec4a152dd82ca4b6e014827295571a3c29b811915554b66331866900c2019429152d788e20f8a96ac215034d4b4e08b895a970b254c08b8abc95330fdc24f851c93871a3434789c3153204645c252d18d1a2e245ec49bf8d1a1a3c4df8a9502322e02431c68d0d1e221441f811910c52656346868f14e2265408c8b189edf3dbc4a3473f81ca1cfa1bac30105060dd293cc62d24f2412a1e1c3c30ac61132967cf5b005d441e3468353220e41840b352cd828e3532965cfb121ed4b2602380a8a58f03b41125239a47200ba86dc43b21b54b1602b805900ba372a952d2a50e814b0e26392c18d3e05842914f678d2a16247b352778d960b12914c58324ed010e02192289e43131c7904ca78986175c1e685e3084e329a95fd02f0af614fc95ec04f09dd4aee07e81010ad54ae62c184f49fa319c47e852b78912437295ac0d300d94ace2c084f68b97171c07885caa5631a243f14819891208a41d78818a55f05d40c281891ba14ab60148f6ca55700a409e52a9847e0a7a688c37b1a214a9e11f8f6ca54b1da417952a38a9242ea950c24920390dce2a581a686070c0c1b94e5582fe081c4308e549c730d141d1474f80fe01f471c473f85a61d3c59b422b84560aac39f4ecb8c020bd2760cec10c023b2a94fc10302cd2fee5fd8b9f0a6e304a94ec495077a0fe294dc309009a0caa94ccd5707d64a5e00880170f4916be245847f0b5d18d62458634a52b0e9436182c2a52710ec6a6529181f605a28afc59522be15a2947c16103494a362c485b0a5170144622825ca51311e42565287a19600bc08f832aa03b1a1c80e864f0c9a451a942c1330a9a13ca93fc67b0ad615bc1e2921e97e319fc339852091a72fc446b853711a549ee5178a450a72237a5f8c53d0a76289a512ca2517e149e62288644a4bf0e1c92f52779e2e13ba93ac4430ad149ce2698522a4c7175c3e887dd24c61792887d10f0c053f0e02891a288c311847e1476f8ede156a810c6872041499e6a0848f0a3947b614d828f004942fe0788ce497d303945f447b580ae1ed2859c0e505ee12b43d087529bef0cec5844dbb890e338a6c3c0ef00be2fba664c2e1019d323624083b307d1228e08190949133080c66448958aea42ca43fc6f10e71212644c88b71092009c43586950a52018c8f691d910fe1ab41c2864090ef0cec4a84849914a018402f8849034621dc44a88370a66395a43bc06100be068c43b88290a7a395a43bc06100be068c2988e57106d212644c88a5109214c445b4849a4e6226443580cb0b42009c452806300c2361c6fb8ed71d36323419d883710ee04b41a991d924fe212433f927710fe3aa40d688a29b0f361c41b835f116d361e85f857501961684264856b00c6008c09681c123b247b445b4c8d8a6605e474d476d891208a440c4027916e21ac013928480ab109430c40279b0e1db46dd927b10d622dc0139267004e1a4444c92790f56202c352402782de032c2d0867101860194031806100be01540138023003615347ca8ed71d36381c784883b088a028c0e18f0b1c9e3aa404083b3090200cc06981fb0e721bac7a8870d0f920fac1318c8c9b0f229445b8dbb0a62226241dc5831b0d1db643588a5116e36ec41d876d0a6214f4443882924fe49d2942c35f106d49fe030805f00464a141cc927e8edb20ec0d4886b116e4a1c348839123da0e6443f927d0eda17b4352483b9b7620ec8b286a0907736ec45b927b01961684338856b0aea15e4443883b0046006c0a2886b114a018402f819d24ee081c2d887c30aae49e444c5287a3da4a160318061069920ee011801b028a20ec2a88e64a50709247ec5281835a1b6a93fc1c1042a04b42a6819e8eaf160c3ab527d86020e141b9527b9b7622646dd90bf0b0e21ac45b8671114a018c030853106b60d7c43b8837069a22bc1cc92770a9a49e43d5880b20c549e6452806100be15444478fd7021e04640ce8215109149de030805f0046006c0d181a5042a345c0a285750ad549d61ad88708c7717fc31d4dbb916e1a7c6dd526780c2017c011801b24cd49ce030805f0046006c0a28143042a0692933c1a524ce068a938c38f1e8549be34f8e6ca4db19f43378352a4d71ab41808660a4d31ab432042fd85fa1982933c21502893fc67f8806ca4cb13042f9c5f30d49498e302824504fe0b0a930c0a3059135f63128d7c966f0b4c59b478986761e2268ec09f1a392a962bc8aa4a0ab188c82a4edf8ae63b7a76ec5791db93f162ba8fc4a25f1a2c897507381f641ca63dc05918f542463678fdc90270b3c409446f80b24242236c46f0d9611b217cc5f520220be413448198bea2064577525f8d0e1f8a80dc6872035497608a8e88a4b71a5429a86a4a4b30c3c19552578d5a0e243f147238986045426f87231f0945ae2a5916aa4ab01e40b085470345492604982c8a48f058c1a952398a22439a918c15d06a548be3388673021948ae8dc802f023a06e426991e0a453039c052408b81ae022a8ffc57923fd47e68fc81e8a40719f43378350a40309bc12151ff9a46033a8fec219075547d626484cd039147ce0f881ed01fa1b4a8f8c31503914426884802ea3df00bc0dc91f689a313441e351e182be04328efc69f245d3ace85c8eb2a3af) (ReplayFast.packedGroup 6 0x369c6f182b71bd5265612a9016911b04840af854303451b4e01584d50382353235ed1a720b912a610d82930531086e01781bf23ed085e21985950ad106d618c86d283370e3c3f141818b5607e4109403f807e05c636083aa807f1d2c346868f0336085c4e18995007e2a444798171030204544c381b51b1a108463741b58d821a3c10d8aaf0952129c0da8c7301da1af41d241b58d1e2a0c36486c70cd21024210841518c2312c6348c67211211d428683af13f2077463a82ef189a15ac0da8aa6807f1d2c0cd89c314ce0c841038683043600fc6c68c3d084231bc0c08ff7128900fe0cd89c314ce086410d86c1074a22343a5821706460c844ca86670d061b1c35e84090842105401f8aa3129621ac8a48957086a033c7fa8adb85d6186a551c6c1074a0604630864318f22a6624c8cc6911b1a344198117111900fe0cd89c3132a1b24363846b10d606046338c6b007e31a2435c945094e246a35ec6630cd2357c96c86bd0c8621ac0674a67a5c6045c08c88c89387066c3468a6713862ed408c821513c5270e10b85470e96085c3608d8d1abe4b643218d99043a270c1d246bd819a36346af86430d79299e3478ac893870bac66b80cf093a18ba10bc19b0d1e2a7c3468b8b022e4ba449a8217178a0c8c1908bcb040e1d2c5e8901b1fb21f0c3e885b10b0e2c923c0caa3152100fe23d868f007e0ebc1f487810efa1144541891b022e0f424cac68d0d1e2b149698bb4931b3f642fd824504be09f2435ca991b31218e3b48b368c5f198c334862e8d7b4b646558d9887df0d7c49b419b87de085443185470336064c0b786c1074a0e443a586630cd61a3420489c320c6200c35e886b064626341cc8353132a09dc667927d1a0e344c6868ccd18aa0b340fd80e508f601aa435c68f1541218e1f78215043a1b041d2874b1b1a357c431886b01ca198c334807918e6327c3798751166e36641758cd7019e0fdc28e486b87de1a3c36083a50e96357c6c680e515421d2c087868d06b6263403c8399073a31cc0d18c9f0aca1bac3798d311b3e1d441678b0904ca0bcc6a4822705520a7a1f7c74b15b61d2c43586c1074a1a3c0b8818106be0d7466f8c7301da2a84331866907de103428e43ef80c2357c6c6868f19ae145c6cc8d810c862cdc533874d068a245c1f78d3090d71d2c4358b950d1e0d7c89e486b8d820e941ce8adb03020d7c3478ac70d921a34363868f10d62adc54981151312086406784150842319c6378c61079a190c5428c79093211aa56dc68f11ea0c84191901d129926361ad8adb023208544c64bbb8812149a5cac68f215d2a8e1e68a8294ff0fdc29149bf8ace166a498c0df01ba35623a5c5290d92198c3608669137e2a8c53f874b022e257c29b8b95177624c449f851d194f10142e34bbb972a29fc4df8aa309b61d2c08b895f0a6e24dc29486c90cc61b0434186690a3a10145dd85c7170625025caca7f137e2a8c3a5811712be14dc3418947126e25342c9893d12aa1aac5c1474b8d1e2b243478e470d8214ec3a588ea97070c841918b7fa2ee1b8a53fc9bf030629fa556c2971fc52a8e0c189bf0d1e2a8c47a4aab86463f62551c9bf1196046453fc68d1259273636486c1172a033a4dfc529021e01e496a81a3034e087469e89bf139a1b043638277190a0e9416182e719e635bc13949cd937e043c294807903461b041a283a4937f14a403c810f25aa218c0d3821d0442199c36086c70d1e26fc06683a504fa43bc1ce82e305d6091430d8eb5139a29fc29b89d302322ac253fd2eb13cd2736346868f1526353c57349bf8a5201e408792d510c6069c69e821d0442198c3468669019e09f49338423079201444e683b7092e0f8c28e8433137d273603c827d0d820e940878529034e087496a88630346033c36486630cd22734691856f1fce476468f49cd80f214a469e810f25aa068c0d38221043a499c21180510792091443186670cc61b1c3478669222e26fc92a851d02be0e7c2c38cd7046a186401783d516fe273429b89d31556046453f8aad194e2a8a4e6c68f159204644e64b7fa0621a343478a9316fe1a345d34b7f86423d124dfc68d0d061a3c4df92e9138614dc5bf89af17062a1c355838d2221499e294868d24ce26fc9748537171935be36486630d1a1b1c334801f005200b4050816d0a3a499c24b92d7084534f6087852900f2069c10e81a30d8234f41d2834505ce09cc679802907ee05b269ec40507fe043c2948079034e088496a88630d921a3434186c70d1e34f496889bf253a4ba44e1853708d626bc5c18a8716960e342ea8323094e179461e8f429a7b10141ff810f0a5201e40d3821d04424b5433386c10d1a1b1c347925507ee0e9413e8ff521de331c122861b1d6a34f46a78a931592136c29b8d7924462ab26a7c32106b64b9a69ec68d1a7a136c5734d3d98ce35bc6928d791a9e34f4321880ca5cf4b9c26d8f4518714b9e34692e717612ce659c806ea5db11941f151678a2e4a7261cc68f156a04644ec4bbb87fe30e2592c6c90d821a0c36390d30ff22c94355916717754ba634792e890c74b6443152eb8d1a1a3c56481191771273634689df13b227344dd8ca713554ba654f868d171604644e252e78d1a1a0c8a48ba4a4cf4b64331866924ce033a972c49d0a392e562cb9068924b2e5429e8924a5c7)) (q (ReplayFast.packedGroup 6 0x4a9606e82d1254a0e4c15482ab1c2e0da478f52d79e961bc43f352d384ee384a968c1791b41398e0ba8e109b4b11f43da47858f7a1e12693c1791c190fee1fd8e1c9a1f12741fc418185d2128c13c82771b4238646a58e13006e0bc470f913d0de21cb46388da5093e38447138185030131c6174863e85e300dc25183ff05e238742ff913d0dd606ac3bd82891c2e1bb4710895708f20ec421542f185d20bc2429c3b307d508a619c8e0c8033103470f80191c3638648bb82791c2a398c714827b1c26107c20c83371bf6388c70e873b08f60ebc3748d0f07d1006613c827b1c2a384c11480191c320b3c6fd873b0dd2398c71482eb1f0a343c67184191c3906462018e228033384c1988e1500b60cec7068d2718e2064470780f502d61064206841f00fa13e470e8e1f1c46010423d83af1a020062009c20100b20cf44298a05001602b4009826a90a700340078852a5130b9c3a68e149273190c49c517983ea07dc886ce0d068a386a403c057100e1f2470681f303ee383c70d83451fcd439e0b781731fd705947064fa1859a0aac9524e7b89f2140c8bc414985ce320c63f8029021205248738272829303d4014814909f20b9c0318273066244340ab87171e961ba43788e7b1c3e3e8466b8feb0c2232347104e7b893a033c03b80d11cf54436706817d02f2389484ac4211b4134ce3868c8506620d14706817902b1228e03b80f28e6b145c713420f88fa083a207c2851c2902de2ff82a680d334cc45140679c4e019c27d8e25032638440fc8d9f00ea0cc402b80d100d2386c1a28e1524f61f24007826480d307e43b8807502ba0cc40b7805701a201a40ca8e1880d301f405b80011c1e0e4c034836903960702033ce2700ea3d4410e8e1100ce069c0b780d107d2001c1d787391c3a1bc43968735081e388a39ac1f902de16ac109419583ee0b443e440bf80fe0b5c502407580c205bc1988477032a368439a8075212a387c24480bf221a38a284ac06102c2065439a80751b4202cc23b816f06624a7465f8e211c3a121439880cf1c521bac17482e51b3e385465ccb091c2d1cd60b087351972388a39ac47702c2100c70f8487212a389a0cac1950e6949ee1678e18a12b16e42d047358322425471187351c36101c70f84891f0a0bac714509582c232e203ac161212a01d40d350959ff232e623d881388f2387c94e8e208e6b1cd407781a68e6b1cd40d340bf816602fc23b84891c52033c1728e17045e32e413247359c220574030816f066202f423b84071c3e120424384891c42389c71480cf05d20b9470a8e171c3208bc4098735039642547074fed87763fb23a0c063190631fc3a087391c2600c41188039005e0eec70e4ce782de062c37e8e248f1f038c10383b300ba11e4040805f1c3245dc673878f0f3e28140fb81f903ea07cc70d8e271c1a383c081927b1b1a38940ca86fca4f711e43218e2919ae3fac2ff842f0aa6445c6998280a4cf0d1470a4ce7a2ee245c64684f9015a339c0fb81f503e6386c7068e0f1fce0cc41a28e151bf609ec7094ce7a2ee0174040847901c61f243ce842101c611e4712926719cd45de1679176a4cf10648004da580ba3864072803700da1bac7a88d9f1b4a385416782291fe209947148331093e12647138e212016323410181ff09f238347f38e0e9b4b3864072803700da1bac7a884770dde38a424f84991c4e38840408c8d09f2140c27d8e0d1c4a064c96e929f068a383c70d81fd1b4945e60b68e0c9f0b121c7c28e26a2ef09e470a4e639cc610641d78e1c9a1f13e48bb91791a1e38328bcc4ff2291343e0768191253e05ac6798e0f06620bac17282e9083e386470d8e171c2a388c072822f1a1d45de24f8e2709f645262108e24a27b037c036510d9c2a0ba406743c3892e0f0a3bfc07f0efd42d620f8e228e9b40d43a68b36a06b17d42448917015a0fac80bc01715dd3fc60728fef85ba4ada7c2c47b1b0e388a763ce1101e607dc66b8e1a9cf71f9c6d04a0f9c1a3ffc5074e75840e07d40f98e0d1c1e42744514e6f843a0592377ce1905a6039495b8e150c8609dc70980370dde01b2731c27904f638543b68e129cab17d41d7848907e12d1e23f80df0c8633e43f348c3968e149a049c09303e120ee278883b028d230646088c30a6e2322723cf591f02013409f4e2f8a7614f45c94ddf927e2364491894b0a6e38fa289c547206908f62898515047937066e08ddf02f239ba6e0c18b1b8138ae2ea85fc81b729745238537146100ee06d803a9bd737ac15982ab1c5d37ae71582af1ce9234e469927a9bcb34f4496451b8a361a026f1c5111f3536e634f85209b5316142354da7807225424abc9571cc61154711495788ae11447104927924e255c60385391761369616887b48e03037c3808c449b1b11ec85a4aaf80fe2aba6b7c47f095d352602381448097012c3468d489a9f013c0a24d49876e4bb2622c45125112146346801f188912be06f84af10a21ce200ac6ff08de00541f4455f8abe071269ed10d22f22622686c245214115662618ec70ab1333608481c090c3218472a8db8989b08841d14c3d894e16d25e8c4c10a5a137a5e5c4c3022a137a5cac0571fe12c9673d8f848f73109c3dc8558955f0b5c63d4a8d8d0e2a324e1c9c315472a8c6d282ab1b512a8e15782b31bc9299e7f78dc49387) (ReplayFast.packedGroup 6 0x7a606682e31c2e08bc577836f1c3d02be05980cd018a040c70780b10056008c05781ff03e607f47138e111c36335c00c82e71c52368470a836f256e387a059c1031c1e00ac0f482a31c3e02cc0ff8e2706df145c1fc40b38546387c0598e210206383c03e810501624a742878f5f07fe10142068e251c4e387471187ff1b410a8e1b78e29004607a406780d1054638540818e0f016217d424485011c2207cc94c450181a20dae00c92b71b4102ce1b78e29090a008c0f480cf01a202cc70d82a31c2a016c0818e0f00fa041405880f506d6387c28081631ebe0e7c713836903fe240483e450186d6387c0f4802b07f10dae1b78e29054638542fa836a86df07a431f436b804607a406780d1054638540818e0f0162120494c81f31c2200642098da083d30a8c70a81e90c6a385c23b805b0206383c03e80b106d6387c24d8495093a389c7108e2903fe15546aa86010e121bac3c9859086d70a8c70a81e90c6a385c117847700b6040c707807d016203d463e8c810b1e38a424f84991c4e38840ff80c1140a1e9438e89170bde17dc83e8c8d06d60dbc280458f845e11dc0818e0f01622bbc2fa873b0efe1ba40ff87051c4e0ecc24b8e2083d30a8c081810725b2163c7118491091a15c40f4900d1b4107a670792d91c46123471084911c4e1554714801903d200647088e1525b2388c2478e1f0bea272410684b517bd18d623b82a31c2a040c70780b10c6a07fc0f98e271c22127c24d80191c52387c86e8da08c6b11dc1518e1500b6040c707807d016203042f58a050e121c747d689170f2602dc7148635092a387c2fa90170e0b11dc1f546358206383c03e80b108ee0a8c70a805b01821c743848793016e38a4502891701ea00a47108705054e0da483e86348e0b3884714847700fa02c402d87090f26281401e89170bfe16442aa86359c4e126c70f85f510a5164623b842f07660ec470f8e1d08020ff46d0858da4ce1f9a05bc47701ea00a424e849f0932387c7138e210aaa41f41d980b681670a8c70a805b0206383c03e8105016203d4014839103fa02cc2c785910e3a18d423b849d093e12643848e1f1c4e38843c9855520fa0ecc1b6858d085d18d631f80b28c23113422385770ad5146e68786110a35184e28b8d0e8b2302cc0818e0f03fa01f405882a31c2a016c2c780c108ee18fa2c7c02301a24b6406784931c4502ce0818e0f03fa0e441518e15020a02c407a8023005238a42c780d125b2033c711848f0922123470f8e271c4217d42aa859109f6389405987e90f2218d43fd858d8bfe1c3c70b40b3a5b2388c2488e27091a38842aa80b30e3a1ef40d9858d0396169410690e11c21164680887850b21163e71481031c1e07f41518e1500b601f4058871b0bd603045028fad0f7a245c30984f90b1e387c2fa83f1002e1c122c7c4f90206383c0fe80230a2e143c7138e250b22163c2a985551c4638844b385248c27040c707807d016207f41518e1500b61c6c38487930bd61efc39b8e270c2617d470f929d080a38841ff8e230aaa42b470e4613816218d42ff86128e6f0a8c70a805b0206383c03e80b103fa1c6c50289170bd63eb40158cfd1c3e17d419b826b99ba09aa38dc1050206122c24484851c4e387c7108f5f2539184e0818e0f07220a8c70a810500521c3c70b83370c251c3e1bf82a68c2741bc3878736872717ac3bb8c9285471c6c70f92db02c6040c707810700460a8c06892d9019e388c24684911c4215c47138555177a13ec20d8e2485471c6c70f805d0206383c96d83451c3607f40828107190631fc1a58681066201f405892f31c520a8c711847b0bd61ddc0fe80b10052324c1c98e1706d2184c46d42a38206383c96d8331068a386c38d8e1f25e638a401182a31c714bce02e81fd00fa02c424485eb0eee07f40588394a5df09e4450c6ef1b411c6e0818e0f25b60d1470d81fd020e058c198807d016200ac94e83f91c4211dc247849b1c46389c2b892d90aaa228438d500d81ba386205bc42f06d202da058c02905964034058827282b722640a9815b1c4e13e427f85a11c4a16ec7314d8d9c463fe40778e111b4205cc3f340b18662403405d80b101ea38641688e1b068a38346c6927b84f236826c6c1791b19073e01b81cf02a5403693d8e148c231264308900ca4cf062c712458b8b4e11f496c87a10ef212ac227852507fe154c70e92ef0b1512be70c92e71b42015c2d3847d25b200e43989267095e00f470d92ef0c8602fc71492f18dda385a977c5a725b2081470d818b0e621bd43d092ed1c32499e24a80390b4e11f42578643198e38a23ffc0570b4e11f496c87c90f3a1ffc976844f077a1254292855324a613e41fc420f83f2083a763c05900b6499c7064d8da5ae054a16fc47f05be28123c1c7790dd238742d692d91ade387c02e847b1b1a338c32184fb1c52389c3768cdb1c2e386c03f81f7032a1ca43c14d6f8b5a4b646b78e2708fa07e4255844f0a4a154c94e84f90b1535be70e85ad081a3b1c6d08e290072061c3218d6e9d8f16b410392d90946019420683ff1b4238740c387310de21cb47638212a5db4b642518e2112ae11e425552eb8e76367c37486eb07d6001c037446f88de0fa2974c1771c494b9e1ff8e1ca5b3037c07192d8a5c708fc15352dd81c2037496cce1100323682402c2cd1009))) (q (q (ReplayFast.packedGroup 6 0x127c13980cf0662002c0fa82011c22386c0a482230b4101ae077806a821305e43f340ef84f236840ab86ef1c3d030603581571c3e03049778e28818302bc70680ef029a053c05f8e2701aa055c70f8059016203d40db849f01823d2c0ad40efa4f6055c70f80af1c1a13fc71284f900d602fc71380d5016203d4014810901de07d470882290dde38a2114c49f202505ae24b89be821302fc71380b31c1e00ac04080011c421ce424b8567088a1bd42cd844f0f422aea077cc7b066209ca035c0bf1c4e03540598e0f02ae387c0578e0d00b202c40118e231a82124470880cf03ea03bc6d0817300d613e427f8e250b72166c2b38e2101021f243758d8c80d7055c70f80b100d5035601180d125b2033c2488e22817f02fc08483310052035470a810b85ce09ca084c0d51c2a02fc17380af1c1a080c0ab8e1f0a0602cc707810b021202c407a8029190631fc280800b00fe020470b8e2106f619941398617068e1a0205fc5011c36055c70f80f5015e38340b588991986035470a82030a0602cc707810900b202c4014800b017e385c17082731f36226a06ac0d51c3106de0598e0f005600a403f80811c2e06dc71040d5815e383410181571c3e140c05880f525ba03546d080191c220a14714822906db05d437f4229805201fc0408e171c4208a430a88da850b4b740578e0d0406055c70f8503016217d405b42298166383c0ab8e1f015e383407a836906f6386c19e88990ee634fa06ad2dd01a906de24c8615054e06fc22640d5815e38340588203050902de6ab929707e102ce0578e0d0782385419d8e1901660f0470a81571c3e02bc7068023016e11dc23d8f85019e3fe46d0873d1c2102de70c80b71c364b7406a8e29015e38340fd807d02ae387c05880f50016140c07bccdb1c4d02de05992dd01aa38a41e08e15015e38340fd807d02ae387c02c80b1004600a407b86e10fee0e4c1cb8d8b0f1a13e42818e1706d2389c05b82a7019e17fc30a8e21076610bc2a9883081ef055c70f80af1c1a008c23b847b019e388c0778ff91b42424c70840b3a5ba035471483c11c2a02bc0d4922f1c1a07ec0ab8e1f01ea033417582e51c36385c19e836d01660e4c0db848708f6154c7138e230b460a0426980f681ab0f0470a80af1c1a07ec0ab8e1f016217d424480d51c324b7428d833d0452386a06ac1571c3e0f0470a85f5015e38342c7833b01a9163e0578e0d0782385419d851b82ae387c24480af1c1a07ec058807d00b21c2437485eb1f5a0f0470a85f504d503560ab8e1f015e383407a802301a24b640678e230922123471380d51c410f0628081a90a3602bc70683c105c20b9c70b8e1b06720e4a1e0c3c11c5201f40578e0d03f602c402c81a90a3603047a581571c3e03d4014827306620c54977800b1132043471184f909fe389c26b8e25092216e42cd43c180fa02bc70681fb016201640d4851b01823d2c0ab8e1f01ea00a4174827306620f0228dc1571c3e02bc011802908ee12242438e291c4e0ba413980cf062a043426b84d31061140696e8e18872f02bc706807d03f602c402c8396872702bc706807d03f602c402c839287832264713849f02b508a61718e191c2e4b743bf415782ae07a62028e2282af00ac0ab83f9015e383425192d903d2389c28482291b423ffc1e080bd040207ec70d8e0f1c320ffc70e87310dea1e8420584ad089e41c44ab440b8c86336c714440780724b6438084ad1c42113c83843c18056055c1fc81e91c4e142405782291b423ffc96c84f91c1a03d40aad2d702a908a6015815707f207a471385091c4a13e40578e0d01ea006420082291c2238740fa85ad02aa1c5c3d087791c3235bc97641e9a5b202bc706820308fa07a42068da083d300ac0ab83f909f202bc70680b101ea0f040aa81e90dfd0f060578d2682af055c19880af1c1a00a40668273067638520abc0af1c1a02c407a815708ee126c24a848f1c4e3884711820301024b6400584fd054710247124157815e055c7a586f10546368470c836f1ffe0ff469d8e1c86df4b743f342a382ae1c5c3d08019080e10042058e111c46387471285ad25da1e0c70c422b845601b2146cd37045700141324157815e3834015822b040607d47138e11003236841fc80af1c1a03d427c85091ffe055a115c0af1c1a03d40a992d10453006420592e91c2107a67a5800110fd05ae0578228820f09cc1fc833109f241ea059c71f0eee0f02057c0b101ea00ac6418c7f020604140838e0f00fa02cc057816b1c520bac17282e91c32386c70b8e1525ba0db402d81e91c3e184c713851b1c4241f4241890083d302cc0b58e2905d238541758e1b05ca385c67a80b302d638a41748e1500b6040c70782eb1c360b9470b836d045e386496e80af019a01f405880f500561ccc05687131b16281414681b7090217fc0f4416b82d638620f4c553089a38820b5c16b1c2a040c70780b305ce386c1708e1706da4b7411592d282d74b740f48e27091605ac6d082a305b7103470f42a38e9a42d20b5c0af00b6040c707807d0162281448b85eb1f5a0a8c70f85f515de18c400b800506620fc410884f902de05aa151c0af0206383c03e80b10f6a00e497341e98e36016c96e80af0166040c707807d016200ac2f58fad03d2386c05781031c1e01f405980cd00560dbc70f85f505b5) (ReplayFast.packedGroup 6 0x3832057c47b0022368470c80191c2a0b3c96e800b0402383405782650e76367c3758d370fce001c0b7816709f23402057c019066e3852018c011036e368200cc0b105d238a470c80af1c46190c23f82e11c2e01fc1738e1b0596018c96e80111b4203bc709823103e6387c08380111b42015c00582051b4a1f24018879d003107ce00888a0836f218c89e4107820e389a057c0b11c320b8470b807f05ce386c1748e2905964b740088da1080a104470f8e1d09120ebc01c806d0f6a1bac10281fd03ee3d440578e271c1e38441f48e210b7a13e40b541818f1618ca077c0370556326a058c06301de388c6728e21030202c470f418181de388c0318c20816303bc711806301622fbc71340b1890202040778e231c324b740088da1018238a416980b10f6a00dc96940b180223684005814d040a080c70d8e0d01620594375881c81df03bc70f80111b421bbc0c08e2881df386496e80111b4209dc0838e131c4e00dc23e81b71c52190c07782a2836f38640088da104ee0bc470941778946255c38083b1227a18b4375877b085505668738e1081df169c67c913c80bb1cd47064019805e0ed41de8e1d188a388200ac3690381004616d8e1922ee0174706841f1c46006470892d9229211ec0fa817709fe03bc008801481df05dc077405d80ba42d2034d2dd0425017603480191c22002c6418c7f00ba07e40fb81f31c4e386c70785170a32387c3c78e21092e39d42b3844503920de483b406980323844206841f1c3e388c3c78e2100d2017602e8e1880d338440fc81f31c4e383c24b8069137d017616d8421003238443c78e2108f601748bb92d91c4a16b40c48279042638543958729206a1f24714807f25e103be0fa84ff08dd02fe70f8e15059e017496c847700161d347148499093e38847138081076602fc2f587c9140a3eb4375891707d239ec27d833101de389205fc00b03f2080c7088e0d003202fc6d08c8d0f0e1ba47d686f50fce08ac0b781b6829b080c102910c820f102424d8057190631fc70c814d07f213e428b823d1c1a3ffc1b786eb0dea00f438687a105be09cc08383311c1e056405e82011c36102c20392e685bf4b6417382e105d2386c70b8e29040201fc16f414d876a387401c83bd1c42126c96c806d0e02190c71482e902990da61b48d3e86d73e8470b42d5818e31c2144c0d100d90a1600584f909fe38341a2816c84d70b3c96e800b007a02b43f3828d02de3ffc0dbc33102c906ae70e803908161c04710815b8dea1e8429482cf25ba4a741ff84f91c3a162c71385171c1a055c70d840b0f1202f40fd84071c1d055e7068201141d053637a87a10dd61dec23c83ff1c3a40041d88be9085618ec71441499c2e402470740d599e63832060c41b1c32389406084930c7d030696e82eb05ca0ba470d8e171c2a0cdc5848d9f0dd6107c6d0818b0fcd02fe00584f909f6059c0c98e24816306ac05f80b11c2d02fe2428e1904720b9c04092dd04ee32141a28ec71c1a1f240fd8e0f06f63f9415380b38c4a0b22058c6011c320a2496940af876612147a883eb0bea385464684f900ba020413b8e190dde384c96e8e230f92201c70884a31ff21dec7a88063040a389c2488cc91c2e32343fd84f90e3101ae0fc900a8027384487a8477198d002e01581571c3e02cc707800b08ee121c240847b1c4e38847118567088a12dc854400b802602fc713800b1c5206dc06a806b015e383405880f5018238440fa836c8183055c70f800b1c5202fc71380191b4202bc70680b100b201ac00980d5036e2a041008cdb1c35002e00980bf1c4e055c70f800b1c2a17d406a806b015e383405880b703ea0dac708401380d6002c70a81571c3e02bc70680b1018214040a48e290bea004c70d82e31c32385c94482d51c461cec37490111caa388422f8e1c829301ac0058e15015e383405880f505d60b9470d8e1704020cf459f40c180d6002c70a80bf1c4e02cc70780af1c1a02c407a85671c42020428080c11c520bac70d820113e9030628080b31c1e02fc71385671c42154c035800b1c2a055c70f80af1c1a02c42fa8013202a386c30082e31c2d01ae28081571c3e02bc70684ff1c4a13e40058e15017e389c058806b03ea384400c82291b424adc714406b815e38340058e150676055c70f80af1c1a13fc71284f9017e389c05880f500d6030471481b70452398c63d40ef84564252060c06b001638540ab8e1f015e383402c80b10bea03045028917015a09aa060c0bf1c4e02cc70780230102388424b85671062033a035c0bf1c4e02cc70780cd00d6020471085670b4501ae0058e15015e383402c80b1140a02b40358e2905ca32e2035c1571c3e02c42fa8268801702fc713800b05c2385c1748e2900fe02c470c92dd015e383402c82e71c36080438487930182033407a806b1c220db427c85a2818302cc70781571c3e154c2b387fb1c4101ae00582e11c2e01fc0588e1925ba02bc706805905ce386c10087090f260ba471480cd017e389c0598e0f02ae387c03584f909fe38942dd816b0b3638842a987fa80d700646d0800b1c324b740578e0d05ce386c10082e11c2e01fc1748e29018a02fc71380b31c1e055c70f80b101ea1bfc0b78fff18be1bbc0dd8f2b1c45002e05f8e270166383c0578e0d016203d4011802901aa03040358e29036e)) (q (ReplayFast.packedGroup 6 0x647068e1b040200446d08057001e03446c28001802a386c00c8e0d001e030c0088da1001601fc0408001001a385c71080311c2608cc7e18e1d00ba1bac38681791a35017600780d10022368400581570e723fe40ac40319c3600446d080191c1a05e40088da1001a00647068201001e034419c81ce802b00647068e1b0402003c06880c30022368400583310062385402e807f0102003470b8e210472005470e8fc31c26019c7fc8e1102e6073a033c00b00fe385c11c80811c42003c0618fc31c2601f4707800d00020cc400c8e0d040203440088da1094603cc0e78fff00ce1bac386906d09f20ff470f88991c4e16ec0b5406780223684144800e802b386402e807d1c1e003419880191c1a080400780111b42002c0338ff91c2205cc0a986a70e2a072c3bb801480cf0cc400c8e0d00223684033870d02f2054a033c0111b421bac0ab405d8032383410080111b420cc43888e188063006412f834c8033006402e8e1f0a2e389c2878e250022368470c80311c2a003c068826b0e561e7c0338e2308fa169c25583ff20023874710815b02ad019e00c805d1c3e145c713850f1c4a38640088da1001e03c4708818703f216a4034405d9c3200c470a82cf003213e402e86eb1ea2367c03380bf04ce005c1f64067803213e402e86eb1ea238640188e15059e00440078d9f0016388c079847b07d2005c13283311cdd01760088da1001e0344005805d103a059202ec0111b4238640188e15003213e400780d106620174713850d0b19017616780111b42003c243805d03f238447fc913d051a001c680873a80bb003c06880111b42015c05b80bf00ea388a018ce19003213e400780d10022368402b800b00ba059434f83450686386c16880671c3e00c4375874119ce06147138e11090e05347fc80759502000489e40319c3201743b8800b02ca0d1470d82d1066209dc70980311c4a1bf4713814d072900c60088da1006e0cc4007818b05aa4a94714917900623fe470840678022368470c800b00ba05941a28e1b0686006434f8331001e034428785171c4a389c0c5814d0e821bac3b892a525a5017600c816102de00446d08e19001e034413b8c8506d6384a00cc00f01a200446d0800b02da059c0b780191c3e386402e8e15068a0d2c1a18e1b0e821bac3b8806725a605bc198800f018e00446d092a522f2384410f85a080bb006470f800b02da059c0b7800f01a2031c0088da100ba02fc079821f0fce1bac2d0806680bb386416780111b42006470f800b02da059c03a800f01a2104a00cc00b001e004400c80c101e6100c00cc00b02ce003c00880191ff2069a00cc0110946002c0b3800f043a03ca007c0111b42002c70c80af1c3e052c711800f0032126c24e8e271c5207e41018e111c1a035402e80c11c4a169c5a340d5801e02bc70f80190936389c1018e0d00223684005816f0316059c2878e248033003c0a58e23015e387c03280191c2a38640088da101de383410082031c36389c7fa8cd71c2e38a4321817701aa20320bbc0af1c3e006470a800f01de38341008e1b00ca3fd470b81910dd6367c6fb40ef80ba052c71180ef015e387c0328e190032385416780111b42002c0b68167066205bc0c886eb1b3e2c2413282691c2e001494e8cbf019e388470e82e502ee38a20c8c0111b420dbc70c405d80ba386c007814b1c4602bc70f80111b42386400c8e1525ba064470682031c4e14247128fff0fce0ffc0d541918296388c07780af1c3e006470a8e1925ba00446d0850f0a2e3894713818b0b4e12bc1358e210f3e12ac1ff900080bb003c0578e1f0402081402e400f8296388c07780af1c3e019470c80191c2a0b3c0088da125ba064470b81b71c3a00e40ab87b50dd602040078d9f1c42099424a8ff5066e386a0dbc0af07fe387a0c8c0ef1c32006470a82cf0022368496e805700fe28140088da11c32006470a814b1c4600f40ab8e1d015e387c1fe826a82af00e489e414f83ea38420a5c0af01ef101470f40ef815e387c0f4814b1c4e386400c8e15059e4b740088da101de03dc0ab8e1b015e387c032847f19ae38a20a5ce190032385416792dd0022368407780f702ae386c0578e1f00ca11f424584831c4638a471082eb19c903de0578e1f01ee389c23e819081ef02bc70f8509032202bc40940ef815e387c03280111b42386400c8e15001603bc0b281670662145c713847d0916120c7118e291c4233941728e171612367c3758d3b07f503be0578e1f00ca00446d08e190032385496e800b02de01d40b685171c4e11f424584831c4638a47108ce50fce332c17286eb1c3633ec70b40d58662002c0b7814b1fd503060c98166817f17d405840af815e388c70c80191c2a0b3c0088da125ba4adc058c0c11c5102be1f28e190032385416780111b424b747f880bf08f638a40578e1705ca033c0308e0d0162035404086ed1c41035602b87c9140a1ed454086eb015a00143f3814f04c902c610080ef1c3502be00c8e150022368470c8ff11c520f9405f80af1c360bac05880d501df080c07b40b180323854117807f08f600446d08e19059e4b7402b800b0f92281454086eb015a13e43f3826502de053c05840af80323854117807f08f600446d08e19059e4b7402b800b015e1f245028a810dd602b427c87e704ca05bc19e80b182ce) (q (ReplayFast.packedGroup 6 0x19ac33c867f25c518c68998ab28c2b29e41c2838d133d184e1c6838914e117de082816c8bd7265c2f5897e8bdf07042b745eb932e0e2453945b98d3a2c42209c121026200ba145c0f105150b7e16f841282070c5408145ad886e1b4a2d4c6931c550dce11083728b4f15cc8af459b88fe2fa22c8c5491571022e0fe808a8903120484344078a9a101a1d9c6cf07650cd62c08334842f15cc10b458f80664ad22c6c5432585118624684608b1713ec6dd456180c633222adc5751b1108160f182048a3701ec3a74519898e4afa284c487201d14063548fc085f30b7417c44af8d521ada256c68b21e5122e358905e890b15f43db447d8aee4842237c6190c3e127486b446581d21c0a22fc0e92131113609e8141009e3f121b6c2dd06d910be33890c888570f3429b92ca885317548e2911f2079104e01286271e4d103e349864083a31b6c0e8928c88171904352865520cd101e09883df09e50ff63448e8887f7174c2f143f187ae13ba1f6c49f0c790fa626190290ab6043c36c43c18d1249721dac38f0dc50ece2bd916a8763088c2e84397879a130408a9046872b042c642837c8727179481982f286eb30ac619862d18610dbe68d870719dd0db624485f510350dae8ff8441019d0da621d92cd09ae04fc027804720a90d2e5c6853b126d0d0e30f861905ca18fa19ec58109dd099e1338deb1c590bce180838506490bc6085827c85c3010c0ce42df8c463c9a16dc39906223d3216ac5a501b50b362ea86930c8a1fc43f987cd0fb22632163c47b09590aee12487cd0eaa46cc2f242a3850635c2146cdb920a2058c8024289871e0e2450d42858d124542135cdf308a637c2134ce311d1d099e0418deb1ce60adc741426581d2029a12dc6cf20c9094e2928f29084508f689e847b210908e60f6804703d508be141920484571b8c32a85e284530404893421f84e20e7481b421387122c92108c04722b908160748201808e028a0fbd1a5162d07d6311908a83e700b414f82a505ca429a0f4c5370c81077e15d85e483a7129c3224187826a061a081c39922ca040c1a841cf87c2426a0dbc6c508e906ce94d8cfe835719443268e8883230c247c5418784b63ea20c2c57b0ba1060601580210279045e0c08115022e26120c0c9b902262a3a0bbca59148a129c51041579122055c29d853d170105ce970892482b7125c06741579122055c5e24159896e3cca0abc8910a722e2a0a9c6c3074905362c48bda829703f40e14109871e4072077c153128a24ac2958934811f06a41a6806302963e6c1d1827704f209c485f80ef19fe315c0e181c5005603f408483a50d861b3c1128f4f01a244d407484452142113c23a841507b600447b781571c0e393c8ed808e81df052c1d1834d00c6480c13890bf04de09e413b8f9b03520cc4798821903ba077c0ed8f812152033c1d2847709321b0c164814d004a06e42ff843f005e014c20a83df00223dbc0ab8f0d1e2203bc777415791a6055c0a9c153125e24820abc93b11e624ac1c5801882a714dc48f414f921e244429b891a829b10940e48f1f005603d430d844b22720f2420a91c3029a00446ef88e11c7e249c82e87cb0fae359471e82011bd505360088ddf11c238fc493905d0f961f5c6b28e3d1bd62a8c6a58aae82970c448f84149829239c40bc8de0829306140ba8dd282130e8c1888f9b074a1b3c083cf4f0b4103de338867f06a103be1698643166e06043a440d59912322c88940c18baa191474885e2817f4abc6e040bd86020e341248375050643440e983248177150c7ae40b7871e3c6a058c3db256502be2969082815b0e1c539409395820672046c625052e187a03ac43b19ed01a612982c680cf188c313802480bb1b14361846b08e600ee07580a0806303f48dd40198d561a2490c40158c4e414a009c67d0cde0d3a008ce5702fa062c4a4400788fa0364229855503661c8438e87930df610a4003808c801f18dc31f84990c3d002e04d91ee8007119437b40018022000c000800f1c3203cc16980b08007000470c82d11c360b3470b82d31c520b3c70a80bb003238340088da10006387c00586eb1a6613e414285031c4a08a4713400b801e00446d080191c1a0344084400380020b4470d82cd1c2e0b3c70a80bb0032383400780d1018e00446d0800b190631fc642833f068e49040bc84f90e8234cc37540018032383400780d10022368400080bd0006004c7fc40038002004400780f3000603da009c40f0006387c0088da108fa041a001c00f08f612247fc80131c51000600c8e0d002236840bc80191c1a000c000814e801b02cc3324001801e000c00c8e0d03f6383c000800d1c2a386406880111b42002c00a8e171f424b4a00ac2192011000e000800d1c2a005400c8e0d001e03440088da100ae0844001803718f6384c1988030802b003c0058c8318fe01fc040807d1c2e3884707823906f640247f28665039218942b088b1012500360088da1003238340bc80010032383400780d10022368402b8c7d190238640c886eb0de21bcc006872d0ea2384417981f500761f241c7807d1d6d00366cf870d00323834007800b043237dc66881488003386400780d10022368402b80191c1a386c1008001140a02b43e486eb001a385419e828c801b00540088da1001a00dc70980318462003c0628272801b) (ReplayFast.packedGroup 6 0x21640088833104620b441088630211019600d80270d9e0eac2e185bd1ff61704110885d00be018c13e824510fe018445b84110d0a13bc7e2842f0186019440187cd104a032c1c788551fb2215a065c7e320361aac44e40c3904620bc416882b10423f641c787cf113101961ae925b10e1009e00d80cb01862294013841b0822221425e8853044a33a44144027803622dc452805f00c609f412284a300c2106c01380650b5616d410392af034a20da2d5c8a500c2017c29e85370ee2209c2c381a5040e16ca032c7c30f8a1f342f686a50a6e22247ec888a8037006c01188b70d9e0194031806100be09f446d885d004e0eac122879d10b20cac7d3867f0ce6230c43186a510061f342ab88250b561c447ec887c8fe7188c2be8f488b5720b444485ab11251e7636783a500ca017c2a4881d0846336c1e488ad0bd21f4440486a5116a20dc030805f031605f46e38dd50c86373a00dc023116e0194031805f114a006c21183c904fa091401387f307b61e7441e853d106d20f6030805f0d4a200c40587cd0f8e17a4454882d11024abc61e47f3914a1fcc41e8827111214f441fd1a70bd120f6030805f0a6e1a9440187cd0aae1374271865b021e179c008882c804f1a4473680268fe721fc452806100be21cc0d181a5021e081c3f98537220a1ea43d587d110161a94831864f0bce229a3f9c889109a222c41e838f203a1a4c3b88587114a44dc29b888e803710542948023116e018c02f801b10e6151c43f827d048a1fcc41f88930212213a3f9c2450a8e153443985290d2a1a9440187cd0aae209442187f310823e02421c5290d2a1a9440185570a9a3e9c420c10f17a2223a412c8411fb2210a3f9c6a510061f3412287f310fa3f6443d47f38e221fca00dc529104a150402f88a5004622dc0618063003621fc13e8853048a089405083ab0d861b1423a8eb3106e1a944228ddd1006129c3e688811fb2220a412c5290aa222dc02f802324de009c35288030f9a018c13e8245115a3f6445740278d2e1a4c43a4023916e245c031806100be008c00d827d048a21944338fd90d261f4440486a50a52009c41280110a7a04f442e88a4922f22dc1af8916804f236c0134917922e236c41b4917804e20da42cc02300361b3c42e8916908b0914422887f10b23a3445449179fba04fa414c06500c2017c05f8fc5084620cc414882b094614c47b3491188223f12480c4c30781236e2a788da90e7018402f821510e521fe031805f10fd236e030805f04420692431c863105214b441348c78aea3eba450cd9f0dd634da44dc5530889226635586e291230f247e248878d7219542f34849813e189c1644027804e019403088490a8e420469748858a9a04cc905487f84aa09f2439c12b0339218e29d85351109214e09c9193257120762bd8d7e903718b4322481383ea19ec797480d89923eca403c2191e291ffe14e8382809f013c91247fb8d0e44423a3d1a913e60e3c4c040bd8f961f5405a87470eba02f23fbc4c917851fce356887310aa224c34e83870c811fbe1c3838912e11fa67b6861a8f7f15343cec13324163f3c33f87bf0f391f6630c861f05ca4aa2319c2e30c651f261c78f4485c33f9c170479d880e4a1c1eb879c8f7f0c347e747bd8b0613da39fc62d0e9e19122d5c11517a111fe3f78a350a5a289a006c00d0581020623f873e80f701ec0408e3a8ac7158c24b919480ff01fc03e8ea280d716ac035417582ea3dba3dccf070c863bb23dbc6870d122e923dac5490af613da284cf1709e911761e6845c82af477c91c40ef82ae03ba27fc07d0a1113f627f850309fa3bd227fcef709fe3be23d6c41309e51e963d587068f271ac43c9479d9e2e4a123c9c6810f1f135c26a802e84d338c4134878f1c651e4636283aa8f1f115c74a41598c4e05623c6c10121811e2e2ec862d0f711e1e67e84228f0b1aac888408d811a12646be478387120e144c3477f8d5a2d223bdcb8918162f642958bb48ef3321413e417b8c4a177414a861a82ab05ec0aa4777852e32823b9c255065d1dc62948ffb110d1dae03e89f680d711e4071806b0ed50de61bc8ccc81a7034c95b476f8eaa47a436584c70d1a1abc30f823f246a104a3aac5db0bba104a3a7c4510c050c167b483051e5d1d368318d692409011602f8045259d1d06365861c8e7b0d14085473b899e148239bc5db0886188239ac6cb0c3d165622085948e67045c463811911e11cc633d860b0add1cb61c78a0c8e5711fc49c4729a3ce27ea29ccbb90a72303a2cac5730b2a15b2390c681065604047f6448189022c14646455f879a456c81e41b18362051c2af84f08e3f11c484f846a8e3b0a542ee92008e3701e42114719899a04f235bc4cd0d6d1c5e2a680b08e2b177412147138a9a3f1a388c68724ad1c3e343924a8e13129c32447078a6e40a2289c1610a2508f61d7823c8e0b144401785dd20c11c064e9853713791bfe24c84448dfb34f46f289bd02262a4a0a2c02b0042051237dc16302191bd60d684c30ede0c0a2aac5110de9120e03e85550906494a37bc24f04ae00ba37ac69f1f56378a377c4c71f951ba637492df022a044c54846e99256232408c88f28dc30d7c4a346d99e0a3ab42d58f008da714ec8eb46b7813a04f2353c665058118f613e8c85058118ee695827c8c6b1eb419246338ce6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcb650b838912d90bf62eb84c105fa0cb24d4c9a9105a26da0cbcfd50ee6392412a8c6d0cca18cc13e819707452a3e31380970591111e5478447028e2aca661c205075532fe64d90de997b01e40494307930a0c1c19741cf861a26140e788669057174c33e924d0bc9194632086510d2e23fc573882b132132e6958892c95bf1904328869715bd220e433888295bf3d641958245021e40741fe8ade995719fc26684cb085d326e1ef83d7130a210c95148d1870a0d7c4684a2d8126161464d4a1993720e3c5164a13825a160c0f5496992d226641c78a1292d30e1c1c48968933f3924012490591b20e1c482496f9432267c1c3896e94330e241c78a18812708540494c9b842a47e40ce80a51fce3e4c3629216921f243c29a8b4a9107220c014842e93d3153c110807921891dbe2a4876e92ef15247e28fc70992169c17083d7088d16ae2d58fa6825f096409749618a9e3ed2242c6cf0442121247cc9e912c20e1c4bb48f791f214dc29e88f6980314dc6004c938b424aea646c11917a1322e54a89fb071e262254ac38d071625ca4e0c5370a5a2a524d9c9b317a22702574c6950d2e2ba2644c1a701f60692641c5411f3132061ed847498ff0f7c02684f698fb210c1f8813d005e0f5c28443f18a9a13c42a683f108252efe8148bd117792e1e6ba91ed019d2d1e64282c295fb14dc2988b8694c72d1c29b8a6295a7007c12792608807100c1e34a158ca21a5c3498ae1142a2b4a120cbbf048128568c38afc91f323e429d8adc93372e9c29d894c92d7266c4b583891429266e1c78387133531ee35488e90a6e302263bcba70a6e2ffa638cbad0a6e3012592ce2f1649317e1bc81470655214e09c8853065631161ef83d710cd30868cc8fde981719fc1878b0e97df2bec29b8ae697d33d64197813510cd2f7e062822493d30e3c1c489e897b715347e24bd98d522c2a59fcb3f05852f1e07482c485c32a3c7db41f18b063d04096821503e20b840f54b9981d6458a05dc543098e1604084841301750a8e0d682a289bb195c26e4635871a18d25c9c5730bdd2e367ad813e9287250c5cc853d12512e2e3498a529713031406684bc97033dec25e4b1b8a6e14b45ac4a7f8a8e29fa58ccb190a622c6a5a3cb9d0a622e324d8d14b13612cfe8b182c488fb11f42d048c5918a244c04488d8930315347db89811f892cde1c781d4964b24fc29b8922960b0f5c4384ac1a53e0d3255dcabf06be255255cca53070e2cf2559c895092e2a3a557d073069906162a5822103092a8e2a681a0951f13242ba85ef01fa15ba540c9db149e02245b54a799ede0d7c8be4a738d1a1ac4264868094e30f7c0294a278ad21b243404a0f83260d4a120c2411725261609d8984941b27dc27884ef07b2104a4fbc5810996210c20983e109ed27d604a80ce93e74af427848e791ce239429a8a8691cf14b429d88e686970d2c2968535125914162828bc70a7a24da282c5310a0925262648948939b0f5c01743b1908a0ec406749c986220e6488c9164937f1ab492f47058d5e1c124cbc54500f20884947498d8b2645c24c2c127005d0f0626083c093030f5c209497f862a48c24b3c079025a153496a4957824a00ba4a4c68d0d62466c65e4939824a1422497c6a9183118d626081190c6a137a493c30719fd088e11183aa924b0c2c7ac82590fd63e9c490c0fd027d247e4398298922f1fd411246ef8a7e1bba39dc5930e75236e2be85d09187110c30c476f82721dbc85d48b7813e16140f648b5847e0a9206ac08901a922ce3439022915f0f240878f98907f0f2441f48ad835a45a2454c24905e5229e42a82c0914b1f2c3eb860488af09a40bc806380c636bc22884571b591dbe09c91928037006c3b74509803614223c9c01b0f251e3e00d878e82af006c0ab47ad80361eb23aac01b0ea91c1600d87048e43006c39046f780361bda209c01b0825155600d855488df006c237436b80360daa145c01b0515056e00d815a8453006c114428d80360a32005c01b0015227600d8fc29127006c655488f8036378a445c01b139912a600d84a88437006c10d48898036442a442c01b24510a6600d82989107006c94348818036442243fc01b23dd21f600d922a90f7006c8d148758036392a439c01b21dd21c600d909690cf006c865451180361442432c01b12cd0c1e00d830690c7006c8dc4859803647da42bc01b1fe9215600d8d50909f006c6a0470b80361c2a426c01b19ad033e00d80ce908b006c78c402f803600ba421c01b1e2d210610381d8907b17046be47e58baa1a643f2439384920e4a41bc01b1fc2422485f8d1c905f0f34417882c90670f34215882f8c9e194481d85e2905b460487b482b8a760f02181c1ad17963cdc18148299012418a413c1190be52096411837b2525208e311843b19b61872410cf2f21b619ec2bb843b00ea34442b647c580361e3c93a802e8f3b170434047718aea49fc2e0c01b18ed16ce2a18fb68b57047c217c01b11650f4600d8251060e176c3c942dd8d563c92135c01b1a9200bc78b810987b20cf2069c20503c604f40a081011f29032e1bd81c48187006c09a90e280cb03ec0b3406384d636aa030c2dd01a5017e1d783d0804f193432b85f2804713041fe401b8046006c031806100be21fc13e8245004e1b3c42e83ab0442170c2de8ffb00ca) (ReplayFast.packedGroup 6 0x3ad431b80a51c7e2384467837502ee3c3a467d1411f7a233c1ae88031002281c50182fd13fd1ebe0778551021e16743d78f6d03e60e8c19b80a5040e241c5048aeb15e22be42c491da920f2cb42ce8fbd1006202c2ab87c71352476c0a68a15070e2b2c61e8acc8f5f03bc2a8810f0f5e16146c484390862331c483837514ba3bc477382ab1d79241e5968fbd1006155c69f8b290be60e1c156890718b70d7456842ad9de20ab477347af81de15440528e3f0f5d302e7ac8cff026a01cc210883297d33d641978cff026a01cc33f8c87085e33b43628c45084213ba59dc9db149e2dac8e78bfe943b25cc5278711143928ce5d88c230abe305a484c8dd070e2422240cdaf186104d67ac8cff061a19fc197810f190e09f40858c851afa09cc1d1815318ae0b0c4298be9026a033417482070902076c0f18b3b0aa203bc2d08e3f0ad61ebe52e85f3a282233c2f984c10f5e28ca59dc30f0ed23ad431986730cf219fc60583f51066149c29484150b0e316c23a84251b6a0dd46198c31167617648878b7d094e303a59dcc03167629441c3903e9b6b481c7de913710061f7c5ff8c0924462982158c0cf086210f41584907921218b44834b2994b630345db83870e0e2ca25acc9a9070e2b42510c46d08ae2d641ba8b7514422da42808b7896b314d429e8b58977719cc33f8bba9b6334fc4b7832d228625aa6d7ca8d183d36b62808c1e97772eec2904c0b8ce6106c2028c0a9b5718b44ac4da592de25a419684af12d5368e0f288b09b43188c6a04b4f804219f4339867f09a2149c854859f0af210dc90b49239246115c5a74d518c4a3542579cad113222bcc47f872315cd1fbe91f8c1e85131fbc14489a09b23481c6c6cd650c81128625080ce9b1711ac23686c30c4e10726c4c3a302a60ca423a4d338d0a34cc7de4d85942a481c6b24d7f9e9e32dc1d14d7d821635241394481947a49640b2444b9b6238046fe8df508a61202158c2b10056112a143c287068535c621f83c69adf04ac96a428b87560a2c1d24d698d1e052c80c4d65865a3c744b44d578062431a6aac30b02963d82680d0070c3e0e7c0a94cfb9a0233ec6e684531b4502060be8def1bb238240fd808095af11b41418a1b189e180619d8600943711b456b845711f90a0e13489ab162a28845b08283035a39aa46fc2a1232e0a92456c8df147e282450d8a45147222b44b84d5182a60eac1028377058135265ef83a288933f14277833d08921b147a783aa8dcb160423942f98872220a0c5c8731eda224c31040d780c2062c17c817d1b8e372c6df8dc91ba6368c16780d70dc90be66fa8dd11c12381c6fe850306760be20c5cde702fa370a030cd49031605e47498e9d00c238da6a4c18b02f239f20ffcd4b0fcd01ee03d8ec51d9a37a47208e9f1cfe3b6c229805703f607fa43bced31c063bfc7528e971a9600e443b4d41801e186a64bc43f0c311da62e0861a8b8b171464b42fb859e0bea39ccf59061a33e2300cec106723a043008e78866f1ce419d83371d151ce67ed8ec885f7037417d87690e7134fe8a086409a770cb475a8650924346fc320473f93be2f5439f8bb083673e040d9892122c934ce40185570bda138c39686e299470d84657875f1b8a328c6eb4d278d1e0c2c3c94d1b8656068c187816c8ecb1d941b34c539c0a3b547538e991a96314a27fd04d20590f661b3876507b103666da8dd51bb638146fc8e0b01b213fa019c03500660002688c33b195d343e6f68e090c0237f2680ce0102fa373a67dc17d0676379a67cc2f10749327e347813f061e04047b984670d0110be1d5891707490f666a58cf1193e0002111c6cf0445073e2c08cab067a13c41ec8127039e10ba67ac62d17a505360a68c0c99df0e7c5ef83aa99cf19f41e34ce58b7e3d225e2c95f181e082c4f349c5926a2f1410589c4829b05345fb4cdd996e168266bcf590656013479a430387120c0a39fc4c116861ab41c483fc822b04542afc5d50abd17e68a1873f0c5a17e2665c8310b912ace03c84b7156522562648895076e15ba664c437170706ec0174b4d835619025a5c6950a62190253fc22914fd2ace2118627253a11aa543c3c9150d285650a86408457200c2f687cd045519262c3918289c31f342ab85e30cb613820fcc4a703a630f486a86490b5e0b4c0fc8fbe950f150c263833c94032d342988b4a938327045438531151527f609689b708251ec694e84228cc31aa42eb85e30f6219824eac62710ca11aa0cdc6a9033526de18b82931363052c1c148958992453c44a48e591ca14dc47549418cb617ca48ac941094e24524d7d08910f600524d4c9fd205228024cec1250ded24a608a802725611cce4d489d4822f1ccc08b8928906719cc60583f510cd17e624085f8839f19fc0e745ab861616aa3f9c68b24d51ede29b88328b731a542dc42bb87160aea0c2c6cf03091cc635787f280fb1b2c398407b80fa01ea319c6850f6d0dde1bb86328bef0d042fb433589960cd2444c68b17051cae3548d9084571a1c11542138d5a084a325c6b3111106ae32581aa86df0c2472341ff85a61caa07cc0f906dd0656354902081c303840ca400783fe001a41dd1f5107502e605c92a6932726c429b8531135d25b60958a2c8e5b25b41c4872c92db264c1c3896482d34a4492c8168865b0cb41c783871339)) (q (ReplayFast.packedGroup 6 0xe941d186bb040e28f434085271056161c15cd13717fd09e6347804504b209441148327022a048c2e086af0d021a4438583f510a6043c12a824504f232c465b8f6d198e3fcc2cf851f0a522cb47de8a1510061f344a08a4f070e2cd213cc3f50746054c51e82790a3e167c1408c9684f30e8c294820718ae2cb40878245082a106c7de8d891006202c50a87cd0aae1f1c13c8b5905720d7448a8fd912090ae62da835d120624fc4df88d684f328647ec8c28829f48342b54115808a0c9c12882590d1e053c183813f020203f435081150f261afc7b983830c2e15bc2b886c5020e0eaa08ac14f008a0c9c12c8307027e03f435080ef0202094412a868f08b61acc6aa8383171a185c13c811514b909e634786a10d662e342e9813f01fa0c9c1c1827f0fd20e6c077810f048a0ae41e48278857303bc15c891780ba219420e846c88b7053c183804504b21a84347842f0d762e340778551008a09446be816904aa0c6c22d89171eda241c456c27b017d116e02280ef0aa209446be816908b51afe6bf842f0d8a324a1e2c33715e50c1e0a78045064e094412a868f1956049c18383d7078a13bc7e286a10d8a1afc21786810bb635a21e2c127008a094418383d71956053c193810f04aa096429484eb0d422b5c4568a73078a15a4083923719a602846c580d4915b1a84193868f15e204d42ce86a1085e22b435d8681078a176c02e863706ea472c0248ef31dd20abc7294ad7829e1a842758529024e0114128830707ae32ac193825504b2091456b8a73078a15a42c38cd31b1626a256bc68f15ae2bc6359879d1ad12b5e2178b2d0d761a042ed8d90959b05244af49018d5602da150c3a31aea1fa40838bdf0f8a0a823f4cd570745053e022832704a2095412c8229029e0da409f892501fa0e0c13f80fd0fd2297408a85398a72257a08ac11525262fe44f3895f17721aac480411593ce30ac4af8c1f177204545be47e9848a481c3f488d3164a23dc380835d071e24b485889468fd303f4087824505724a4c3f44a19974640a45f14a078882348a480c38f12011fa69038fbd10061f342ab89410fd22e9a3a1cb791836309c2af8bb48573043c12292071f7a200c3e6874312822a044ed8a4f071e0ae24a0cfd90bca25045d649cb8f9a19424d4c2451f7a200c40587cd0f8e20ac328894f97fe43545b540d594ba279c5e28b7d071e0352460c3cd17691fa68148be68ca330a47ec8c1c8c233ef440185570f2a1f343088b3b0bca3f6432d84df175918467de88030aae296c3088a1520361aac5f14611871e286481489ca86d3011412c82510452049c18383d70a82253c1fa8fc50d8a0eac7a781758b3e43320a7c04504b2094421786c5129e04fc12a832719ae26a430892bb01fa08a42b7842500561aec361810f048a1a3c13d814f06d2177c7ad86910a2a05d41e484230946171405f895f0ca21fa459281731b560b32328ceb51aca3ef465c880282eb3ad40ba865110d70a247a28c1e8ca3250c47b817315961f2c1ae87d7209625620baceb502e9053e022827b04b2094421786c5129e04fc12a832719ae26a430892bb01fa08a42b7802b0d86312490f814f211e108c5c490071a81053e022825504a210bc362894f04b204fc1938cd71352184495d80fd045215bc2128d7d0c661aec122868f0a2a2e340a783a108b6234c32882890efe1b8c3e7882b183d194647b8acb0f9e0d74380890d0d5a0ed222dc63304aa1db419b89690ca22c020a7c5d3008a095413d8633048a02fc4ff88d3029e23041c780890fd2116c3bf894b125621ac22e445b964a116c1e6892c8fd3250c4ad4611885e35fc1148d7d027e03f401586c50d8609ec2cf851f1e720ffc2028a0700ba36243088cc70fd1281e596802b0c66091402484450686472c31b8a07159a234c0628da5073e1b8c3e78acb15ae30c2566cb2d005618cc62484bd088a187450388d31b4a1b8c3e78acb186240b460f4acb964a3f640b94a07965a3614618837514360a0c19d8ed8935310bc02282510d8a253c1938cd704b204fc35d82550d1e14a44d492bb0a162e344ffc63304aa1db44b48651183d26a61148d7f085e1b0c362813f0b3e2cb4294802b048a105420d84090a4e19bc4ff80c517be02841d18475198e3db47fe89a893ff0914803839f13fe0ca41d149ff965a14a420a841b0c7e11d4222861d135336143f7c2890fde30c24a7c127060e0f5c8f449078b3a3dbc74d8ee51a223b5a45acbed20522eaa3dccf1d1fb2253a328c6510f5f1ab459a476d84aa0914415876d0fa21ad420f476d9056406c3e888030ff23ef43bf441f90121fe47de8288881b0e3c4f342799f7a200c3e685570bce079e2718ba682eb34cc14482851e8a2e9209acc0f17f216245ee40458f5e1a3c1978f590cf219cc33e830d19fe04d402283ad00e619fc0878c87084209e420f8419081a20cc1e38169084a22d44298849119e0b2416181e703c6078437683a302ea33742b5417581de16740ba876d0f72303c5fc8bdd1ef22ee23b6cf091dae1db475d47b9829a3dbc3dc835d06da3b443218ec282eb167474e8f1102ea3ac2467c6c31aa122d62178ced0d8a13ba3d7cbe910a63d643398c0b01de154467f81690c661a3c19786790cfa0c3409a804500e601dc33f8c8704f2107c20c840d078e1ebc2218437116a) (ReplayFast.packedGroup 6 0x19c40878251048a1a3c183839d1eda317c1ca86cb0aea350400783bf86da16741d6c13506ea3c420bcc12700860454022825504a214a41d681790cde1a441df84e089cb10e467b44e18b3a0914183839d1eda368431b8339085b0dd409a90fb1dd10efe2d68926829b053402243ad89ca13ac294812700860454087804504b20954128868f015205e4336866f0d220c1c1ce8f6d18be0e560a780d5848a03541038f4f1162331c3148621084a0db409a8bf917ba3c4c607436d965a0da635288030f9a19044b48fd912d503561d586c31a82035419ccb2d1b190c1e0b3827984ee0d320bcc045008604540a6c32702ce030a08ac043008a0c9c34f836919ae030e13b8352811714ec4a34043808a0964128811504f2010c045878f1e59022e022825504a204540618043064e0e5413c81690272096434787e9073600942ed86b3075a1a841df83bb20ea022c03388651b51022e07785510b3a0094359810f011607940ed88b1070618240a68e9b1e120db476b414d81de05347b7408b87561b0c362861f06860dec0638a9a808709e40228251022a030c19382590d1e010c35885790f1e053c68b83a319ba1a8483a8f22808709e40b481150272011412a82510186072c193810f0d1e0c6c2ce830701de1a8402183d503e6022c0858cb7120e331c0049075115a078c0a68eef1e16393c7888ecb1dc9053609a8fbd1006155c1ae8bbf15cd022e1d283390d7641d2021c68f008a0944193811504aa030c09c827902d20c1c0a686a101de048c18d81790116042c7b68cb70392241c663800905ea18a46d183ab017e1b1402181ec85eb176c310408b8d4204e4077859d02d2030c0e58327021e1a3c0a983a3085a076c0f183bf05ca18dc152808b1d1613f47758ee11c9a3bec67a82f4811703bc2ce8b2d011604d47b785f315be0e1c62d408b9dca3bbc754808b1c9d0b962ed82e482f3119c83a414d8d4203bc2ce83ad029a3a6c6cb83bf07763c240bc90750672042c65b8ed7198e0db619d836d1e210ce62c281530746078c23941799e0624640bc827b1c0d0c1e13c81150272154213cc04504aa094408a80c304b208a413c8025060e110c5524307822a09e4359804504aa0c9c12880c3004a176c347825904521a04348812302ca0e541fa8139021e09143f483070a3e161c2cf8f530502475424890a70c42186426880a506f6416410383390a7223dc565835d0fa624f449687a5128d0ce61e4833908322c444af8b7d00c233ea19ccfbd226e200c5ff84e117390c1e01285db07ea14a420a84d1084a10e421f830710e601dc10c841b0e8603cc2af808316fa34a43cb87cf0f4e1afa183cfbd10061f342ab894117ce2ffc5d3902b129909e6022825504a2045406183f50272048c13c857902ca0ce41838fd30a3e16642da863706ea0a9429c90fb1dcd0c1e2bc86b104b2095412882290272048c0618327021e1a3c294830718660dd42b386df1e46078468b850b07560eec3618a5d08e6149e6d685268acf0dd431b8c330a521ac40879077086e0edc285855f1f92345c1d1839f14ba2e2436c8527183e12bc5b7452794662dd219cc115024609e40b2804504b2095412880c307ea04e4122868f0a4e3f4c28f833911ee0d744968537128d0ce62bc85990b6a161c90383f51f7a200c40587cd0f8e159c26883c907aa17a44a783388acf161c2bc86b1084a10dc2b386290c020e7c45880c5153518061d182071b6916d622183430dbe1b0c68b83aa8a4f15e4358825904aa094411481390246030c19382450d1e14a418385270dbe3c8c0f08d170b0e142c1d5879307761b0c23989a88a4f14a47de88090dce200c75a9207086e0ce41e8842b09fe116c49044ff8c5a305222dcb31070e2922215c64516d6129c5ff43d18f9a3c7485b918117650ce66068bb7183a10ac78e8b72860f0964128868f07a2142c3e24279808a0954128811501860fd409c83071fa609e422d83a303c614e422d84ff0c6e0dd41528ef11dce0ce47228a0888b732c465b845a86730e8c77d8a3d06723a7227fc4ff1a020314066818b02a60d0a27fc43f1962116e2cf851e84f30c1c08a8139008a18cc12a825101860fd47e98b2d048a09e422d88d3128605cc47b8b2515961f2c3e7835d0fae13fc21284d107924444257890889ff412c48486e288b70fd40878fbd10061f342ab87df08b613441e485e909c6307458e8a29173e08bc5d0445b821e109422d4307808a096412a82510452045406183f50272048c193810f048a1a3c29483070c0232c47b68cb7198e1c2c27f859f0a4e19bc2da470b8bb6186c31086c31f2222d2300c52904520fd40878245074a054c1d186bb040e078c51e86010cde240c61984ff09a20f5438544ff86ea109460f84ff1861240e12288b505cb186430f82e51a0122d621c8c330e17157c5be8c3d0f861f342ab86be8abf2e6c5b28bfd0abe300a35fc8b50d7e3f644a546bf916a3f645f28bfd20562e92300c681077641dc29385c10b3e0a047958375054a30c4066827304f6286c62786011d010c1e294804504aa094408a80c307ea04e4087824504f23ef440187cd060e19bc22d84250b6b1054268445b9f7a200c2ab87cd240e2cb43208b2912822ae48a18c18860f0114128920704b208a408a80c307ea0c9c1838cb1196e167c29343078d1e))) (q (q (ReplayFast.packedGroup 6 0x18cc12a805900c6266c41587d1119623841c787f880c7004412882b113fd016622b801104a20ac44ff853b16ad001e18380110d9e0e94156825904a20ac409f80fd064e09547b683ab21560b9c1118cb711261074233802b19ae1a3c00384b70822171479484050c52062c02c80d712bd016628f8b2d0022094415886330696481c12a83030c81001e18380110d9e0e94156825904a20ac409f80fd064e09547b690ab05ce0b2c1118cb7112603d4015841d19ae09142d285c70d9615f46248445054218741fc8c9f09f21a440318a5d14360dd4618828300b2314c19d8ecf1d4201ec721800703f602142414063965a0c3419c891d00c609a46a581ff02aa1bac0fd82031b3e3a8c6fb8e9e861b115c6c6853b0e5a248c91f8b50860f0044156825105621b3c12c813f064e09541d58633083a119c0808cd70d1e14a42a284150b8616fc3508f49193e1a043058731060e257c22b876d16d10c1e00882ad04b2094415886cf027e03f4193825507561514350868f0202119c34085bf0b7615ac59685290c662b7c181c76d12d10bb614482b9965a0a145dc42b18af6326c6558f54855b0044367868f1eb219fc33c86730cfa0c3465f885d171a01cc0bcccff0e71049e093893a827314ec487412792561bd448540f993ce0c0c5a440cd94c246dc3014045965a36c2021c54510650046021832b061e011412a8f8104b2219c33e8fa704a203340b480f91eda32dc6638139024e214c0778551048a09ec008830712bd04e6021832b01f20de47d38f81008a095412c82511eda042c0668cdd02d219fc18d842f0d8a15ac09c84f101de241c0b2c27b002104e62a884150a1103e60218f81019a05a41958673061e011412a825910ce19f433c867f1f4e094434781390396214c2a880ef02ca0ef41f98179054a18dc1d18c570432033c2d082ed0ad209d40e480111ede3be47728e9b01f23aa20bcc1530fb105961d1815318ae081c10c8165054a18dc15680ef0aa209cc0678371066e0294894843d078e15a41e48587048a09ec0bc801111f90596172844308720294894413980863e04066816906560c3c022867f1f4e09446a4813904e60e8c62b82070382041c278856b01de0f1209cc043019a0cac33f8551188a315c27a40cd80860cac187804504aa3e0412c88671f4e094441983f50272033465b8165082a2d3a093c4e50e6e1da40e4921a819b0114128825504b2010c7c0832b1f4e219c1878833027219cc1fa867d0cfe03341528637024e0ab613b82ec82f3481c7de88030f9a17a415c412787ea0e8c20a821905621342066c67d024e03340b28153169e21ec1a141398a520fd433e824502723db465b8cc702f21da43618cee827314a41fa8245027205e60bc828906ea10542688425090106be81f8c0e82f33ad46c841399a92049e14f81531a81048e6188b7d17721e8c60f40d597f22df460f923d1771010e02180d502460e6483f87e882470114087804301aa048c09c81270aa203bc0a68167055a09541ce892706e205e4022825501aa010c09c8551073a048c49383710c52059c0d780ef021e0914347830702e615e445888ac86e30f5443282a1253a0fcc4fa846c860f3acc35288030f9a1ee44a642ad84b2170413cc25504a23db41ce8259048a35043658927039e16740e48173026a3a6c754827704f607ec7778ed70f12381a0e7c73719b61f120b9ceb30d4a200c2ab87cd177e25045d3414d84ee2abc1d14127829a0114128825900860354093839d04aa3db434f81390c660c9c08782450d1e06bc13c81cf0cf6177c1fa83bb051a161c15084a310ca361c15688d30a723ad44a18173164a2b2c16687d10c5a1fe41c38b42855b18dc12a8eb50c660c1c52e855f06ea0ab2183c63704aa3ad43198245060e0dc460c8bff182a293c31682ad855a207a1b8c255048a20ac80e87d110522ae2183cc2f183a2edc3d18b7a854309ec21141cf808a049c1288259008606bc19381ce84f30114093825104b2010c06a8123035e0c9c34785c102ad0536022825104b2010c06a8123024e0e7412a869f02720c9c0878245035e053406141cf8d1e055a0a6c52907221a3c286850f0a0e17048ac863721b207240a68f7110ca12820a6c633029a05e63a183750a4e29720a6c14d0ca61a4c5298b3d06e230920a6ceb50d4a190440188090f9a1b9c4158651085613fc22d412780861a7c022832704ee0d3a08ac5db0ed23d1c31f40d580860114193810f04aa094412281270366335c08a855101de05341ce8f6d01aa1b2c13b83530cde1a446a0800f02f215dc1df41799d6a36343a1837514ba36b439f40d5808a09540218127036609441938cd706de03f40808115029a3db41ce80ef0aa2043c12c82450d1e053c2ce817906a619b4337869101aa368431b83390759035605480d482f309dc022414d84f20112093c043029a0e64655839500860e64093804504b20954128854109d60a820a6c179039e05e40938043022a0cc4022825904aa0944054814d0ce219b43378307072a0e747b68c5f06920d1c27086cb09da350400785750b3a1b14365804504aa1a3c18d844907561fb42e280d100ee28847b7887700f632bc6518ee31d0a369c75144e1939a13ba1cac127124e0f5c62b84ee860f010c08a812702f2011412a825901520534348866f0cda) (ReplayFast.packedGroup 6 0xc2c2d5802b1f4e48cc724812f03860e0c1bf82e301aa035e1ea82f9122d0356004830b000e48cc2d5802b03860e0c13f87bf0c66321c1228e4900f6001c00492331c9204bc18585ab07ea1a3c2ed86af1f4e00b411486810d221efc0878c87048a18443528425100613443e68557079202de2f481e6810300247d3810f190e091400385ab0bb600b49198e4906161abc3df812f0d1e14a42a3819907460e6c35084151a4e41d448b817301a901ee52e8bf916fa24044f34045979a1b5c5f34009800e00247c0811f19fe0944097802f008a002467f82511f02366c03d8f6d029901ee003800919fe011403d85db0f7e3e0408f810f04a209147c18d9b025e01e403e86c30d96054c7c983ab073a073c0c680cf165a0fcc21f82f50926108c1e4827910d6264c12087c908fd01f62ed84e50c3e35041de83b71712108a03dc00700123e0408f8cff04a204bc017800700123e040cc8cff04a2366c2ed83ab07461b0c7b6839d1a81011600380091f02047c67f825106123e0c6cd86af025e1a3c34f85471f3a087c0b081c11eda055c33d811500fa48ea004c007025e01e40048995042a04ac7b18a2c8013001c03c8009008a346c0048045000e1efc19782450ee604bc441802b005a14a404086cb0c46054c66e87c5165a01ea040c5290012011400387bf065e1dcc097888305ca0be41728443165a091403dc0d522820da2022c32b0ce619fc1978773000e04bc441802d1ec60fd42a3851d043a01141d28f6d196e213439b859e808b1b0c0224009800e04bc44185db005a01e4004825500f63e4c1d283ab1eda32dc0cc84e51702062c1de914c80f7002403d832704aa001c09788830d5e1a3c36182e50d4241d203dc255000e04bc441802b005a0fd41148547008a1b0c365815307563db465b81cf02e9011612a8007025e220c2ed802d00f20b9417c83b700890026003807900121894031cb4704f900260038079001205e202ccb2d1a660bb2004cf590ce619fc003812f1106176c01686af00f21a3c36187d905f20ef41db8009002201162118b8900870a7c6a0401183320e8a004c6c30bb600b47b6861b05d6003a003c01104461a3c00387731f020cbc1958fa704a2096433c80430562219c42e81690142002402c83d50b5a12dc2368425077a0a846318529072201144af8bf9162203e45dc405990ba091436786290d9a0164031816512bd018e75a91410696363202cc6cf0b7e0eaa004c0070ee6004419782591f023e9c195885d04a20ac40218867061e19fc367873100c6002452e895f0756081c02c400986960022031c443172500268a0824506d9001e008885d000e0cc4156832704aa0944122810f0022088c367868f0636107409180b711be035c1b7863319ae04041d2839d019e2114031857d042e049c46d8f97040e0fb40ad8597001211b47b98721068e02041ba83630ebe367c09c807b02fa43ec74341399db22c24773408186960202093c00701ae0dbc00882230d9e0ab41d2839d019e040403182170afa113c4228251024602dc12a841d048a043c294854501020a24093846d07920ae2093c477073a211475a83310d9e169418d84970b9a081c1b187670f42049c1ba86330ff2409437384ab01ca191a093cbb512b6278c5fa87231689020675a8eb31b19018e00380d706de004436782ad074a0e744228223019e0404319825102460954122810f1892049c2d382a107ee126c2e4820701020d2c031412780220ab41288007024602dc12a86290d9e0e9431b83ab00123392091c2b1036502de0088731000e0ab412a825104461b3c05b80d706de31241d2839d1eda033c42282a10936127424a87410b8d035e00882ad04a20ac205bc2ad04aa00443988007048a043c11186cf0a5215242a2836f0c6603f41d2839d019e16541d5820700c6020652e805900f7232448582131275018e759836c800f004442e82ad04f6001a030c10f024501665ee8b7d183e2ee41cb89e6800f0044156825105620954003892504b204fc07e8223064e0dfc43985950e6231241c1829b108a1acc01586cf083a335c34783ab00b2018c030895f08ae2df2031c60d00c63d6c2cb86a080c3481c3478011055a096412882b1027e00ac0038255124a03f419383830e623124111837f10e6165436783ab00b218cc122829b108a09fc20e8cd7021e096c2df82a107ee11bc030834b0d4a200c3e68557105626cc491891311b2009c05b40638d96183483486a11eb5018622b825105620954492873104461a3c12d85bf05420fdc23781390d4a200c3e68557105626cc4918bcb16bd016630782530b7e096a003c2ad04b2004412882b1027e040407e83270d1e119c0038edf0ae61a847a48c9f00fa1a02003c30700220ab412882b10d9e0e9412c813f01fa0c9c12a8f6d075642ac17382cb044632dc449841d08ce00ac66b82450d1e001c2de805907920f8c1ff84630e62018c1ba8c3118a6257c962851b00c202045334063965a018c4ac8d91133648fc6d288e080c72cb403080630a761cb47a2899a80c7343c69d40598022088c36783a5055a095420e84670d1e0eac00385b7196e168c2de8587165a0c1c12c8251056204fc19383910202335c1508515193e1a04398860b00b20a2450d806308ae049c464406393562d545b086f51629016600882510562)) (q (ReplayFast.packedGroup 6 0x179c80185d5184507fe33892a283fb1ab43548b4083f729543878a4c83e7231c20a8fb683cf0f7c46341d78c3618742ed8444839f00bc11480fb0a41071e2a392c0838304cc7c041b38d4a200c2ab87cd1e3a3f645e78b6d21062ea20cbcac106fd035e3c780d683230b4c7dc418b8b82230c017417d8ce2410a0bcc6ad0cae2c5c0978b2082eb1a543498bc882e717542fd4169893e0d0a01dc03b08d505963d8846a82ab2c642968537164504fe3558bf8827340a427183cd16c104be1e69121207904ae48e892d0f6e251a091c65709be0362079c0f3019d047e338866f078d045633f8ce682171fe4142901f0fa2416a080c5db03e6139207cc0c5018e18fa06fcbb722062eca06cc6ab1721035e22183c681ab0ef41f98342819b34ac3bc40b7896e188c799407d8cae137c496407b804e2d32030c687228d01768c883fc80b32e041504011926a2514495894b12a610a448d40098d561ab45954007800e424400380110616321c7d3800907323d340a6400980b20024008899f000e392409785ab190e3e9c015830b0fd6070c02e87bf190e09147d3922106ea01ec03e8060810329541c789de80fb103406d405980b2001c00880091c9204bc4cf85ab190e00ac18587eb03861efc01686850d42349c03e8993048211fc63d9271105501f600387bf001200444cf8e49190e04bc2d58fa700560c2c3f581c300b2481c01686a11a4e043c35288030f9a155c415892f136634fc1c78a4e80b3001c00880091c9204bc4cf85ab190e3e9c015830b0fd6070c02e87bf048a0164910837500f601f452e838f13be14044ec407d94b20e3c4f1407b8c661fe43e886e700f603345fe81d316d101ee616923f1835017621b83d5020201748cb4059800e004490387bf0b560fd42a38e490012267c03c805918f601ec06d838f0e0101ee00380790f7e0024008899f1c92151c2d583f50c66481c02c830b190e1fac0d48fa7021e09143fc86b90fa21c9c06687011502075a02ccfa7021e321c12280b70d4a0f2440188090846272c37384a30c8a0f4449784ff0c821ccc1c78a488023001c0088f831b3604bc67f82511f02047c03e80d70012016403d82890f7e043c1228eb506ea02043bd80d481af16b401740d581021d0a03ec01100b201ec09a859d001233fc6cd91cb0662001c0b7831b0c6e0dd47748277195e3b6a03dc059000e004467f82450012366c7c187bf1d663ad4531836880b3001c0088cff04ee0642008c01104aa01f406a4011800e0024097888300f200446b780590b5a1efc75a807b01ae0356003812f110600b402c878f00f200446b7802b04fa042c06a40d78012001c097888300f200446b780590b5a1efc75a807d00f7091403d828918660dd4040c6330ff21f4440887d7204a03340bb8b33182608bc60b407b9d6a481c6c6807b0101033691f8f45216e3f641e68ba881033ad460e896f022a48fc7a283cd175d01f6003812f11060fd403c801100b200b43c7832f1eb219cc29182f100f9016600380110f7e01e46b780091d6a016412282550fde481c6c6812700f701ec3198eb510221fe43eb87d101022fec06d8c19045e2cd2040d23f17663f646004059800e04bc441802d00f20bc47ac832f000e002402c8197119e0b2403fc205074501660038079001204bc44180111eb219f4339867f065e043c3df8d6f02de02042ce802d054a18dc01581c70c663ad402c877b14c60a2409a837500fe3afc24090251dd23bf47558e0b08f20b5c0fe803701be2faa02cc59d0c6e18cc75a841f00b21f6c1d683c91d6a45046d88d8d1a7e1a9421289690e5a25ac4b7832d100620041e385e105fa33d48b9408187ea148c03eca3d074501ee6d280da8023001c0978883005600b40048eb50f7e01e40b7831b0a52151c31980810f1e00441228255019a16b4024807d051230cc3fc86e701ae337462f8cb711f605b42b8856b084a0ef43628b8106ea297403d864705de043c1ec80d881af001c00882550a8e03340978883010200b43c7802b01ab315c0e0814e8103001c2a3801104aa0204066c12f00f225b2040c0070012004412a812f110600b415282450a8e16742948637085a01f675a91411b190046003812f110600b403c82f1002101ee3198eb5083e1f746d88375019a1cfa008c00700220cba004c007025e1a3c3578009061616ac6438fa7005a176c03d839902ae053203dc009000e16ac2ed802d025e01f4091807a80fb020400480070b56176c0168fa7025e01e4114807b088603e403e837b0ade15c43658cdb0c3101f6015802d00fa1b2c0e7407b8012001c18585ab025e3e9c06a8c87048a00ac9198e490f7e070c1c1837f04fe0b8c06b863300f618cc63880db0e020e3c0958537172224045ab412b97fe2e745f08b67079a1e12093cbb70a6e303208acb630a6e2d4a06ac009000e16ac2ed802d025e035408a81238d42349a08ac0d5010200247d3810f190e09140038e490f7e01e40b7831b0b3a43141948173026a393c70387650b1d04061ea891681ab02040048fa7021e321c12280070b56176c01692331c920c2c35787bf025e01e40b7868f063613e411483f50d021a4406a8553088613441e483d50152104422581ff0de21d8c1b380b78d4a200c3e68557016d03e6185837d05360e8c62b821d140e033a06ac009000e) (q (ReplayFast.packedGroup 6 0xc3e05382ed01be1a1480e824914b6291c4b9885b10be04bc1af820911c20d6c50581910fc6287436e86ab1fc6295c520829d130106463e187f10e12074c2d7819085db037c00380a715622a144c48ac7025e081c10588f505da1aac3268aa90d4a08ac1e48bda85db001c3208b4b21d2144c550412f8d0a493c61e864d1ec9037e06f80a718ee04ba006c27d05920b04006815306f64592097c0df025e455409780df13b62e9c0d8c11900f504be06f8127800e2ada06fc3d905da029c0d8830f024e0e344e9853721d626944dc80792142129c4da80df0599049e05381b1061e0f6417681270e02298c638812f06de2d5a097c07904fa1a140978b9d094e0b3406f90a10c4a02cc59082c301061ab464286b91112144c3938840825f175415c8119025d0c3e0d88007014e11241958537061d11260d883d9014e0bb4342835b08921fe43e880db04923f6463844498caa196406d8bef14c6092492a85e5021e45820d8c3d9014e11241c681b1135911260038449203a11fc5ab832300f511fe23f8bad081e1ab447490a1164111fe1e682fc88930f8c1c6838b065620bc4b143e3a03a092422243d9800e029c1d9cab115261edc54242ed85da44ec17680a702570d7c09542ed800e2adc00380a707621a8c17643b1800e2a4c4178a8486e70e5c40188f5152624a44c442ed91ca1b4c29e8448836320bc4de4185a202262453e87111005029e05384e5132e06141108cff028b01e42a78c89034e353c0a28c4d073a2114176418584421b3c8e4868d030a0ecc2a581b1092201e40d28373191204c41ec85a30ac61ac43b88cd9189905e6320901d0caa0c8c0bc40a789ca33fc36780a7074a088c1d58399073a143c25a83b1061b0c341af830d08b61b3c2838447103a25dc2c3893712ba24744aa8959127a13143c5430d956e23d47598685015e111c75a8ac3061a18541b1853524b61af440188090dce1402186c6410a6a2a82057c685061a239c1b191011006155c1ab80af08fd0ec625a86cf074a15142cb83f70b8e147c36585650c760b22053c4e519fe1a141d883e3014e0d7c19388e1119624744a68249011232443718f750f9e0c1e1248d4700c20f2432e91850f69029e05384e519fe1a1428d83270a2a496c2f683068a37139467f83b107c6029c47a89fb154210cc34a85350c82152465443b1814e139467f83b106be0c9c283c6fd125a0d2c03d43b191ce141c186c8e722022adc1158a93079a2a12053c4e519fe073c0a0830d11da2adc1af88c50002088c053430d89ca33fc0e783b106560cb4193882f06190ec62728cff039e050434283b106be255437e892d11c224741248cb305710ec654988f5150a0f3429d82fc861b0d7c18641cf8a9215ec367869f0dde14647ae83d7027a00a407d81cf0aaa165c1d8451593de0e3c4be4307860e2622287c857114d117e22f8a74825f195c097450786561d1c417830c8a031f7c23f9279157d13f60a086410dfa3312275c68d0d623edc7e2844d07920fec7ad44e5a122001c18444e385ce09f2056ca11015913862ba889485f3176c27241098996042200dc01b05f1137635787d889a31f5444344ab87fe16321e0c52f078109ae023826a88bb1a1c3f2420f8d121172071c0e3041d12863588a2681a7011c0694497904a208224ac2770d4d0c3e18789d2890741748468c24890322f41c488e288ff25e492b8a6c88c703a442b445f871a0e144cc445b871a0e1445f444b9196495c48644478d1a111a224ca8b11d614ec41644478d5e18947e643e3a08a430c13292c9014e231c1f14445948e288c3db8a30886726240448a84885f1a7c0b184d3247510b616c82c28857131c2a187ac85fb1a1417e88030d4a193490a42fd8aae0bf2214c4c9118e345c0a7441fa23a2b0a170c2e11f6e3f141db8446883b15ec8b287f7217627cc89843ad899215d41d6440d95860e145a143ed8d660c441cc91ad032e19bc830419786220e647f18f6b032d0f8e367857b0b9a174429f883087b3152c1d9818505c2287a1e8c4c70a861a7c0b0923a878b0e6416c43bf971619021ddca9511f10eb641d814e872f418c55d4395842a4a3a1bcc3991fc60a7410d4371859211941d5436f8a6e2d9a1b6d24906d60a4416143699456290c50b838503d102b605689f0841b08341048f9e86c7184c4be435792f6495c5374339871a0e144c543378a9a1eb2197c35b17dd0cb6193853b06570cac1c6838b12c90cae4f6838f12f50c361868978864f0c9c1c6838b11750c9e466838f11790c3e1c7838d13e10c361c7838d13d50c2e8e88ab08613479489f43078d6a0ed41c689fa860705b40d141f5887607d41a180f909261c7a17ec4dd0fc5022e29b808a85af1abc3ce428587760b5a100c86508e903260648329251d03ae10080eb084504361428eb881970d5c065810c85f3150c7cc419f9a56117c0cf42f5886a033a178c8a520590bbe5e18f6085db1e1c2e742e588da10cc06742d7846e341213cc27916c90a0e1418ae4859719ec30c428385062baa15cc3cd22210ac62628e34855b2f045cb42a597aa301c2958bb0850b0a1429e853111a90a1646b853514690a0e2958af884f314ac5ad426997be0ea212ccb9b079a2d9212ac78f086e353479181e119a640e2128c687195908be13782710085085e4608b788407) (ReplayFast.packedGroup 6 0x106c84442279aba4122106c0cf10ca483a0fcd0a71fe60a740174129825249420f4cc3504f9077e04a90fe83a3239429d853d151506c640587c710121b9c40187951ada07e205dc583098e47ac2a089f307ae0236106887e811302245b8401b800e023405d835b0362006c11881df061506c604680bb06b6006c097c309152614dc242830a811b02ec1ad869700361a1c1848989011a424418586a5100604bc352880b0f8e200c2f881cd15521aac0e88640811b02ec1ad869700361a1c1848a9313121a94401808d025f2b0c78e819b048a089c4fd408d81761a5c1ad82310d4a200c097830b0f9a0c2400d8623017a0a5c03182f91fd2091412b85e5123e174c04640bd8c461a9440587c7191607a435580bd155104be05d835b0d2e29f44c486ad0712190205dc01b04620b4c097801b03620c245358991071a407416682450c4e42841618bd90526190405d9140836329ac4c88ae7071a06c2097c231003604bc169cafb17de14c46748aec825f0b4c184812f0462006c5358afb15a21ab48698b4b0c821f44576864f150e178a169c12f14d626445688ae70d5a04645a642cd94d64a8450542318612121400d42278c4e018a10dc5810a9a28320e6cfc70a920732106c29d053107d625b857d07b620742a490df0f6a17441e1832908d9077e29881de83a307440efcce9154102f605e857703e9018e03c8062825f0ce409741cd8876188c67483db08fa156a05ec67b0bb61774182849707ba086a044cc050f6e2eb200dc007003501264d392571625006e024801b233d015605e902c80932a1400dc2cd00aa0d7c1ad838d01460914184909115f61edc91f901d15ce2c2c294853100f22bb4263888d080e170400d824f0dee0fc41eb83f5246a1b14150843f061d006e57d87b715ce0e340518245203a14c457684c7080e01e4294804914160974044822704622c1c00d85d5188632540ef80dd0fce0b3c0e6405580aa0bb41c480a321d221b44348ab10766322c1848a7d04ae093c4218ac7041a14a4298807907e22a843628c57111a3e4c1d588730dee0fdc1eb867508461244866420d871e1a94404880b0dce1f1c0e98709187a16bc169820c80ab0bb405182450d0a2ac41d98309247e40742988ac30a522a8403c84c7111a101c2e08055049e1bdc1f883d707ea48d436282a1091a0c3e7c984bc80ab131c2038abf00aa2b1a176d09106110b368b78988842309bc7c5420589561bba0fbc03900dd04be52f838912e9037e2f5853d08b61202053c2490d5a0182051c0a70146037c5ff89db025e14a429e8531129a2f340038ab7231606462558fc507a104be0038ab7071a2dac5ff8c1d06b62c0c60a812f040e103c35692091669028e053819101be001c1028a85135a2d9c5b8838d0a7a14c42ea891d16ba01e4263888d0146101c5118249248601841ad8b770d5a2b642e081f6840b064406f82ed061e14c41668205071a0e2c4e380a312e508160c8830f0a620bb406f832b04221ab435480a3164e42845eb40a380f2131c203820504fa18f464280a305861b0c7c9421186560bb403c827d04be0b340c8830f0a620d6c1088bd3160e08162899255040a0032195c2cd03220c3c29882ed014e14a406f801b0d560dbc253837b07ca28ec1958bbc87cb1aac263840701520f645208fc5095645fa1ecc24923990dee3558973139e09247e284111a290dbe35589e514b62fdc195c24901123f148228c9080371a141ad88170f360cac6148a5313ba2f4c5839243239e12ac34f8c25084a006a195c6e30f9e44447ec83c904923f1451d83d114150b360c8830f0a620bb429480df0d1a001c3428ac713122afc55084a700f2131c4468407059a27ec1c78054859b001c166827d0c5618b42338ac30c4a02cc2e082c30c32028c64290a31f190156253898913f602a421984af1586170402a86ab194a24445544055894e444440b902507921e6c31591e9239e1b2c02a430f85da029c0c8852901be001c4e98ab1180a0e342ea830f00f209f412f837b04231a4c0c885290422037a187c9d3071a291c124808900c2324435590451f8a2f82176c0a7032214a406f80070d0a1414115853d11ea25744aa88cb094e17541c682ed061e1ab4354890d21422562187d111204a0f2431691e91f3225643628cc301650bb6465838d11c2092404480611922430c68a422b8dc22ac2108c6850dc61f3c40887c1222216a47ec83c907ca0c742118e35097e13cc277821104131b2c16440eb81d602ca0c8c19104120e341c589a312e642844f0835b06be0c7c4c888cb1e3a0e641888f4d1d6508260c88007014e2b1c5588a8513120e2453e82090d86054c1d58399040e43a47b28c3c8413001c0c88989071e27ec1c48a7d21422b0c56382c304fe1d3455f419181be029c176830f0322478c10486ad0d522c5c8508b7684132d9c34287f906b619045a587d115b2193c5ae85e30a8622441e84191861e0aa405382ed01be0cac1b781910c9a1a9411583c917b62cb48509030832305bc34287f9102e1f8c3208b4b0f321b9c3e38693240e0f64614812f208235b4104858703223c8444b43d993ca211c42581f886df0dbc1bdc6ad0d522cbc8508c0886df103c602432b800e1a14370830906be25744658839106a04bc1038209074606441cc844a861f0bb418792a11445))))) (q (q (q (ReplayFast.packedGroup 6 0x56c0d986e3064601f2006c513001a09dc079400d843e49540b080790d3e003413e809d10aa09bc53f4117873a033a02fc049015e017c08b86cf074a0e6475980070d0e0d2c35288030aae048c1b9818506ad048e003804900be02bc08b86cf074a0e641a58eb306be116c091842109f9045e31380071d6603bc35288030fbe155c2a884fd02b6055c55f8245058609fc54981cf022e23c48138a9c839f48145618aad030b0d8c69e8bd082b70c7c0d9405f815e01e40b78eb30c4e113c024800705521a1c198815b0d4a200c40487cd0fb6048c1b087610ebe1df43978f5102ae091454782c304fa158412f8477030a1ad455f85d5211a17f4020805f19c60934260822d0ee906163208185155a43920abc6a510061f347ec901b1e3a260c1c48ac3155a29da091c6a51006155c31381b3048a0c7c1918a8f04fa1904205827102460f240ab41b38aae1f347ec85e52036196c1c6832109be26d20adc0af090a012453141578aee083206fc15b10aa3cea057c0490146093c12b8277015e1a7c07991d901be088c36783a508ce0e742a280cf1116165c1fb828d2236053633f815681bf053400380df039d0536051824501164072057c007029a424436783a5073202bc1af845b0a0d053675980a3048a001c0be814d155a06cc4c9838d13810536003814d039f268c1d8417d94c640720a6c5eb132614c430940f38d3e001c92a897f218101260248053039e09ec0be852908121054210841b0a823acc079827d04de160c4218509024a00bc0a681e307560e8c36183990859078e0f181db22ca12520a6c6250b8202cc92482c3078e078c21f8857074503ce1228f1d04ee093c1228583000e0ce44218509029a0e741cc806524da0f1c19e814f087a10a40f080f2867b00ac0e48807019e407421f840c82fb01242c1817d0d3e47ac26383cf08320ffc1eb81250a461bdc006827d03c638e20bec04904f6014c2c1833d050e09bc186817d04f90cf60248053049e0a1a18ac6710cde13bc12183c904fe1f82029c09904ae01cc1ef813700a50c36014831304de463a143cb05110909ee03c91dd0a9a1d5c1ef83d7099a0c344384049839e001c02485810c4e33a41ed827b1f8e132420d8475013a0a1c89642f58586199413e427b80920f8c313858107b633a40e780070b3a29e413d82c9151e0b0c04e82a10842106c13e846b04e209bc2848c7d01fa459417a866485433e5438c80b084f70f8c313858107b633a4759868d000e0914127825704f614244218c7d08ce053407d833d073a22c4294841b0402052478e846b012e0bd44ac4049839e001c051824f04ae09dc024857518fa0c54143869f248d0a1e2ba84c903e603f40a74049814609ec12b824f039e001c22480490d3e1504263828709de0f3c1ff8c3f02790a1e26385410d8a0eac7a7859f051901260e780a304f6112412280071d6629e414385290d4a3c74401880b0bda1f1c3e684330d0e3f64371841f155a01242f590d50c290a1e051827b08ce3acc2248257049e091414383e507920fe42f442879d66028c12b824f048a1a3436586c518ae0eac1ce83991e9e21542e2927705b2210c15083c9050e174c2f383f98fa2202428286a48543001c15084f303020fe2224c0a304ae093c2a683d106930cdc1a4844590860fc21a4c68d0d961b1462b84e709da3e4c1cc81a3167e17dc1a4815d05ae0b6219bc54d04ae093c1f286cb0d8a315c7c98399167e0b6442b8843066e176c06a8d70886740c45568b2c87cb210c27743e38b020f6c03c854d0e2e13bc084812113ee0c3637b826f04f9073e003854907c6217484883e5083a073c18643e58a9215ec0038ce907b63e54058815915661ada1f1c549082212dc86f86710cee19ec33f800710ba424422380a31732107424a91068787188c21c83d51b510e3e2c2809b21d90dee0dc838286df08cc12e416982d218621b4c439005d0ce6127825712721bda195c00702290ab657e82ac861f15e476e87c485a710e41ea85db2469022e0459212839712e47c4412d813e188c1649049052200541ed8d1d106e10e44ce4015813e188c1648585002a47ca08ac01b10ba0c2400d8215022a04b47a082d31425045608a83b3022a05bc195835b03962bdc571882d15a9072e1ad919f039620bc56e41cb8036072c3db8ae110de06c43524115822a006c113c2150b0a027c0f6822707450456184801b10ba006c08a81f1022a0cac187432f8dc646d4030432b865e0eca187c11505f311141d9838b07c50b4e7f38aa2822b0c2408a91750035045618484850036045410a8308822b0c2400d858505a60454097c1b9023a07aa08ac2d307460e6c00d8129025e04542e0862307aa00bc14e8d4083f3161484e81ed023a072208ac309003604bc2c2812905a604540f581b90b8207e41768c3a822b0b4c00d8129025e1614311811d0b8207e417682f9011a10e423981e106fe035408a42f9803616141cd80cf012a0802176c623086a124c6d442d38036161416983a3003604a40978623023a32dc3fa8cc710ae1da2097c3090036161409782d39ec632f2097c309021e006c01283a3073e0b9c176812f06b60b4a176c01b004a3ad403c827d240e3ef412288031e3a2b0c15d836883bf01dc0ef42cd8b0a11a48d540158432412414880cf086a12c400a4231882a) (ReplayFast.packedGroup 6 0x108a0adc0070175055e0ab858d07ea00ba095c1210262104c37b85110e390446127871c821b1a1c7a2911106462af2079c24501b100ee2c0803b0dc9036e5ad8b65162a26ac9408b6081b31a1c3fc87d11fb2074455e40bd800e2f6c05dc3c9004d022e4f38ac914ba0f645be408784922972013c687004e4444528407b832a30c2024c4c9029d009e343893322222af2006c00700f600340458027009221741968687010e02ec1af8189030614ec4f680d912f62a2440b82130e4a29bc8e08b368177009c47a804900f621740458027010e003419687290dfa24f412486ab03a102b62b9885d0d9e1a7c2c98edf099e1cec2e585a71a3e33cc13891d8810f01242b9808b004e01ec29486cf0696164c653898c80f702b40458027001a021c1af807a815b2174024408b804e0124006808b10ba1b3c29480ad07b60a840588047016e07d2056c17d0a5215ec0518c7f04ba00a4186813d03fd022e043835f0092009c006885d02fa022c1dd8aa1017a29f2045c57b0d1a096c1cc8152810f0034013872902b623d2024c0070092009c0458049004e003404380ad00f71bf45498c8b00f5021e0438ab10092021c0958027001a2a4c1d981b30d56130c05d83991fc6009403391ed053a0e5c6c7800b10ca0f0a05dc00d1842036a043c027001a02b2024c02701760124558853d11e9012605d80870092009c006835f064e1ca41af82490a52141449e86ab126622bc0e840bb804e00340568ab1001a009c0438049015a23d434389891552322c10586ab203a40fc12280f314f102b60ad8728810f009c0068583017614a4043810d098e3d7427789f3024a066c1e48027001a04341eb870507da05e2043c0bb0092009c00680870a52160c8fd84c71eba13bc4f9812507920f5c38283ed15861c3c1c380ad0a7a238a043c583004e0d7c1c582490a52141449e8f5d0d56021a05dc027001a1ca40248027001a056c088839922ca00941cb81a9100617c45548ab10db602ec5504111801a30840884049899215d4024852913e63edc013800d02c21134014825d1f8e028a0b0c0490a523f141e48fb7004e00342ae8161021a05540bc819b919a14f44f8417986be234438788dc82c30124006855d0a523f141e48fb7004e141461081550e1e3ad44998ac280930034095802702c21ca46748049100613242ba868702f226240cd81cd15850586013800d0256028c122894923361a4412e8029027a20fc4634155824a04dc34f855d099215d434687050b82110c36f84dd03b6330206bc5a107e6035a095c55d004e003461087290223056c53e86ad01b7103c55f4027800e009a064cb1b1401009e8488026817b1a549344087821e0742042c24903a1009e0e4800d0256009c04282db14c5021605e868714c6087c0ab829f02c21a7c1dd852902de0cc40e780db165a1c0403c9255040e205c08780c924761c940ec878d166e021c04289c312a2099a05eca630a52017e0b0821f099e4b046dc8f8d0936033a013c12b039205bc0068331004e0b6c1dd901d00be2a4c436886913f60d844c48a7d05fa092c12387610d5a0f2c36a81111699017e80e815b00be0c8c0d58a30804f04ac0e4800d004e322c759864105f21aa402f8ab1152602f4561405f82b6017c518402782560034013412b801a0724095852902aa07e46458079041a00c48b28205038100c688b81a50062068a106cbf3148d08163438b2d0ff21f441248fd917a614c460241f98a5205543898981014608cc7f183ac83c7466c1b7412b801a05540e481e3191607e45588aa102562aa20fcc00d0392078c64581b302b61aac1df41e382aa322c0fc8ab115422d2c80e90e5048a078a0fccc8b02b6291c51d8b4b203a1aa41228a5703c7073405141d18d0e0cba0e4c85d12ce08540e481cf8a26298a0e4c0af042a00344b39209004f308480e81c102b60c8c51d8a31004e008a0e0cab1154229f43568b4a836729040ad8aa8830b12dc2be862308d602dc212808305ba19240ec417d8a3240bc09e802904ba03ca0bcc7cd057646746a3415b87164a820abc313042105566748f4103821a7c10280a312920f420a1c62308763da425883430cf6334c797412b8d562d2a091c7690c3e126444940f399d2028a06fc25720d6071406f86f70a22134c37d40df88620f544ea408987ae1bda03ec49d0845012635291010d2a0fba009c1c904aa00ba006c0070092003403e869f10ba02bc0448585013e2124824824f04ae09dc09691d905b23cfc0098143135e1bdc8948411086e48d2057c0790a8e0e5203ec00d0092001c03e885d1d6603bc1cb88030f9a02244248245025a3c74561835f0f710226003812b076501f6006804900f221747bb811b042a1b0c1cc807d013e08c4424904903be3f8409481f91912093c42b82551e8d01f600383b3073201f475986a510061f340bc831f1fb2022203ec39900f214a40aa81a5070a38e413e824502f9017e320901d0646009a006c049015e017c00680df09f201f407940df8c4e088c367854501bd03ce00381d115262b1c003839710063ec41e4880b0f8e202437387db0fbe155c07985d50d2608ac69e870709be2aa42fc84bf060a2b0a079c007157d01f6003862700fa14a404582230d9e037e2be84b7074a0eac2e3839d0b2e037a03ec35f0d0e0e5c40185ed0aae)) (q (ReplayFast.packedGroup 6 0x26010800d009201942c08623039a00241cc9165222e023c901861907b60d0c249846a801307340048ce901ad019603280490042003403983110732459462b91170fee052c0a992031f36023c27884f50b3a04d41a184171e9e2b32039c06500920084006812d01e6131c34f868d01721504217923b06820d1416b825700e609f205cc4c70d3e1abc34680b90a8210bc91d834119b20b5c2ed89f300e60f7c36582530c3a331c14092e4825b0034010804900ca03cc62b815681e7002406bc1350d0e303c4f3895f17ba14cc8e3406580420124006806507321dfc06b869f0d0e1b8c3e780070a8213aa06bc77f0aea1abc346803102ca051c7db88c7082e056c31288b1010321844af4065804201242ba800d02ae001c343806506223f8c8b28d77037e078c0d481f3089a043c96485290116205c39283a3040e03640ea889f01022742032c031028e07ca024c00d00421a34024869f098e066c029c54103120a1a024c68d009201941cc839d0d0e014c1378347067e035c0c482d7050e049420a92b881af04d409f88170f8e160c8fa8843026e0f7c11c87bd040e06ca029c687027e1b8c3e780d700a6044442180f282230c4c08840f3850e105495c810f024a03cc2e0802f00ee05a406740d7800e297456492831855013e2c18137009e4ae2032c0d719d2035c3118049027e001c3438135025a0f6c40b87c70746081c03280f7069a480c6c980d5011a08ba0aac4351b51035e2c1815700921a1c09f88170f8e04d40a983a3040e035c0298065069a09bc0d9828680cb160c0b38065099a06cc27840d7827e035c8b2929f03b603dc0ad92b881af055406b9203045d06ce29485b1181d062609b83df257105a621f83d72489035e2c18fa502ce019426680d682ab160c1a68fd11f4a019406bd2272571012606b839d09921a342c180490d3e281c1b5819b198e47f4361815506da201c8cd81bb031505562c18155079d01261ce85830092060c0dd85c102d218946a08295061e336c0c541698306160c02481bb0b820e740b484410886033c017826f031105a62c180490ab605a436183ab03b607ca0c4c00723fa01dc361818881af160c0ab858302ca01241a69203030606ec06b416190ba1b3c8a9897680ab297461889e7159201545a4414f87b633a4264855d02c209bc1a6839d10ca053c21481e103be0b920d5c623018e10d4259871e834f0f7404d905483371abc189826f046e08fc38a40d58c46035421c83c6832b2a9c5f68b2b147e17541c940d784de00bc18783d701ad06266a081e304f9060e09b81e682fb47f41d2839d06d5059694f803082c3231c26485751b260494017843704aa156c2b782cd19a611b20abc541098e47a44f983d7111e058c3824145821221c41f0813709ed018634c82b0804301844cb802100c20884003885d028901561248054817b17541284061800e003403080bd07323f8c13f80eb155a046c1ba8ac902570c7c1c682f113bd03ae00691b1159102f6003800d159202be1c28b48814f1e0c53d838d134101c65d58a91145e2c7c2ea80a680c3008402f800d015e303c0038071000e0034564800d185602f4556922100c102f63bf80618d0e1b8c3d385d500c20c8c7eb8bdc815f00345dc405f80f2001c10f80af24aa144c2a3821d00be10bc0678d4f07ee448c427842280e300346078bb918562b242ea80bd07920f3403880eb16f901c634386e300c21e9c0384129842a04a205ec68717ba297429582490179045e3438a8314f61ab415c410b84920182038c249064601c2075c13f0286488206dc63513cd02f608586550cae40ec2f340a980c20c8c1fe406f8d0e1fe437187d10f4e423403740818d0e3fdc9278a6502ed01c67eb8a3880df2eac8928abc80872df41e68bb88043424401040318aea0122010c021001a05bc19883650ec61bc44b3803107c60484098816f008618dc1ba807902ae01bc09a859d1de601c4705406f8a9a260417082931fc5010e3aa812b0c4a153403c83d701aa0cdc0754031801a05bc19883650ec61bc4018804302de18dc1ba8ce900f21c4c1ed81350b3a3c140fb8e0a8087259c0108131015200c4090800d02de0cc41b287630de2488431b837500f2055c03781350b3a010a037c54d000e15d44c082e1017a0c4c1378fe322da02040f18314806300844b380310c4616040908131000e33a42a680791f2a0f6c63e81650ce219fc13784b10972045c1a7403192ce008409880a9001a1d54090810f02de0cc41b287630de21a1c2a6807902ae058409f8135006216748b2828910221ecc06d806f01e609bc11786cb07e103ce00380f304f901be0878007099613a412980d9004e01040378db308aa37fa0bcc6c5074d05862a68981075a00b41bc4021804200340b7833106ca1d8c378816f0a9a01e492a863706ea3edc2ce81351c163bcc8528e688087382c6788e5280431c5c4b380210c4a153403c9255034e068c10e8ad30086057612b8348808702cc13e8465068a315c27b402192ce00342a680791f6e00c40d39165043a0994144854d1f6e002403c81a302ba001c0b0802104ba1704016823300860f2427b82530e69010e0038026804301e42a6801f0042101c63f805104a619ec36582770c32010c1758fd082c33edc53885c102b613dc33a86cb04a60d0c30c846f0926) (ReplayFast.packedGroup 6 0x17c0518c1e80bf153403c824f02b9004e0249091002a01240098049002a0f8c0008bcd0002017c1208c1e80bf42e40008c1f174e004493240138b0a027c3138215023604a41648fe103da0e64127811d0025017625b857d103a07d40d585a2802b005402ad0910091005600a802780022ffa00ac001002a00cc0104015804e00040248a4f156e0e2c00a892f16962f3200ac00102ea0e2c5e685310d4a200c2ab8b4b002a1ebc7f1855d053a276c4c08c8d174d012600080208067151c0c8805e804f000460f402180422ada011c5d90e5500864a6835f183d00563558be68023276c55b8119174d003685e91ae801728bc08c89708013109416e4001800e0034564800900160044006838500020e645a44001871a0c841c2831f0552008400683a316920c447f1916504fe0dd431b812b0372076c0ee83551cba397c72d800105a209d440780331b790046003800d1592002c0068009155a02ba005c009000e03aa004c00910ba00243678021000e0034343800b074a0e441cc877f00221ba4223881102c202d44f38ac90226242c49d81ad24f90046006800900161b3c1d283990efe0eac1038391000e1a1c40b86e310221c947ba80b516922b241798ccf048a09fc160808303b2279a005c00d000e0084005805522da1a7c0cb400b801a008400480070016043c3748011205e0e648b2929f01ee4a8a008c0070dd2043c3bf80bb0f69002e00486cf22a60034003800900220084343877f0dc63dd4024800b0a8a02b4343877f102e1c9401380d9032a0f2454b84c3010e045c0c289868017005406c824900150056479898707822a7a005ca25001500460108009000e00342a4841d15921a1c3bf86e30f9e3dd41838a5c8017008c51c40098016003400a92210d0e1b8c3e7801100120084003853900de01941e48007021e01c45c2805d00f615e4824809f1092347411981ef04ae3322038ca9115562eaa032cbb9000e01bc1e680d9048a21245be404995222c7c4548a2e802b003401080090016005400381410d0e18dc374922106ea036429c806f1cce10242108217008240942a88e611b7a13e411e401580160034008837524421a1c3fc862724c630c2008c00b001a0122005c0110d3e00240108007001a1a1c032800b099e15740be86c30d82066c3bf80150dc61f3c29c806f16de1e047ec824506460db403840158aba001c00a92930202069c5c1400b80120084003800d0d0e04fc00586e30f9e14e4037807316de01ee555878080e704fc34388170f5604e45dc40718d0e1b8c3e780d9152e42340438780801700240068021000e002c5dc805d970a175409f810d09b613640548ac8801700240088065001a001c0108015027e017405d8fe3053a0a6c1cc85850c460b4c005820080cb00440048021001a0194038807301022ab43bf8625000e1ba40a0807a81030e7455684cf0d3e41ac94980cf1a3e33340618a8e80e701c4556877f07463d3c5ef80070dd201ca038c007099e1a7c038831107323f8c14d90cf02060d4414e8c5702a6281c31f80cf03160e8c07680e901e20e9404886c10916185c2b4850d0a2e108c13b83c90116009a038c0070dd2133c34f80710aee10ec79780810bde4ab44114071800e1a1c3bf86e30f9e01c406c8a970baa40f45be4081a526347c666835080cb00240108011001a04fc03280070dd21a7c4e4814100ba189403dc0d9048a02cc1618d2b00f609f41d18345010101ee5ef8f4f08c601ce1d286c10c4a1abc00380d9048a02cc07485b719e62eec7cd406580ca188c003869f13920504169807302220eac1d186c5073a0714432807b019e10d482780df03d202741a2833f22ae00ba03dc097114501ce09f80070dd20172032cf4f17be001c374869f1392050431f90a700ca1a7c1128fe9151e095c13b86f70a22134c0b180ca80cb04fc02ec687102e1eac0ca80710a7240a2008c01100ba157400680090efe01943438021001a1b8c3e788170f5603bc003806f16de1e047ec832317723df45ee40658042002402e80110aba00343bf80ef000e050c1e4806e80bb003401080090aa2001c374814101de017472c8065138a3314011406592562e6c10589ba80bb00847a78bdf040e00240778551000e050400686e90022041c02e8cc50d0e01bc10b8259249e2df202ec63f1025004600480210aa203bc003800d0d0e2e3c032859d026a04fc0398eaf00ba1a1c40b87ab01de01bc008878123122ee202ec13f0b0a205c3d587bb17720fa402e817f127501ce10380ef026a04fc34381ae80cb1544077800702821ba42ce81351cc900c68b08fd88013003400480311fc609fc030c37500f500c6004800d006201940308ce900c90186003800d03fa1a1c1ba86e30f9e0184264880d259a10945468c3080cb07f434383750fc620443f887d7186230cc6158b7d0bae1c3c3a7881a8063003400481fd0042001c34385830dc61f3c018806519d201866188ac917ba2fe4615902d063a0182032cce9101a05940a74031801200340fe86870dc61f3c01080310d0e01948f583c90905019609a8c0f12be30cc5ee8b7d0a664102018c1fd0d0e1b8c3e7868d030600c48f583c907ae0fec43a403180620594024806503e6345c0f08cc1058a0b2411983c480cb0d340a983a30cca0774162404994ba30c461984af1855))) (q (q (ReplayFast.packedGroup 6 0x3072090cc69093a31e208fcc5918d217d463c41138bae044a076c1bd0af203b440380ce81930c5c3ff40878192021a082c05912bd03fe22f864081fb2ba432040df800e0084088407780ee037a071c07701c503de03b8b9481df01dc36840e980ee281206dc273190a08ec85540d995922f7406d8bb881a72fe406980071551034e00091d2819b033415982b71a71033668182af1a0d02f615f806e81771dec31680e8815b00844af40898636040a03fc623086a0bb430c407780ee000443c835b117101de003886c80c31a1c35c4059800e0082029c5850c4636a423a809b06d10086010835906ba040a010c16f01ed0056003806107be0f2402c800100420cac6158053002a0f3c09e80ff01fa01dc79e80a70efe1fea03bc015079e001c02c806107be014c09e80fd01fe0004010832b079233a42708077136209fc1ba807f065630ac3e5908c80ff1f5c0664077985642340539221225e3d0a00ac053000200841958c2b00c2001c1ef83d7079215d409f8077048a00540178157014e02f203bc6c50d96014c0308ce906e1005603085750d96014c0008021065630ac00383c919d2091403f868d098e0004674854108ce016403083d7000e008419580530d961b142bd857509da02b433982450792022400a82030f961f5c03b8375017609fc066c605186102ee0098383237a36dc4af4089848a022461540ad848a00a40568153050a03340828bf11ea62cfa056cc2b079201fe03f8089814e04fc05e407f852e2cfc05d80c703ad014e03f854100c20f7c1eb8ce900a602244384053800200841958061185602b42638541031e04941eb83c900b20dd41ff908d161e1f2c339866f0f82014c37b817304be090c13f87e1186101fe2638541031e160c674805301b21894503817b198e01fc069402180b2001c01040d9800e01841ef83d700b233a4270888101d6076c66080d38df20b22066c2d904d20a9a030d1e91906018402691eb00b2131c37785411f8a119c674868d000e060440a80fb01f21e440ae80d301b2094c4af845701dd01868f486cb23d633a400082c3019a0b2202cc06123d21b2c674854119062f6c02c812902421b142639285080e3d04000806307561bdc7ab83f5023e148a094d22d0a4a1c6a02cc06119d22f6c02c8089805a022202cc0610856018464191e90eaa04a41fa86c50dde1504674805900c247a436580a38002018a044c6250bba0222030c12b014601847a08ce900021b1431283ab08ca004c3bb8291073d028e051817902570f5c2638407079e048401780610c4a3d046748295017605ea051c0610c4a0f5c26384071e8233a42328c57079e048465082c9046600ba044c29502c501866748f41011204ac0b280a30f7e029c94a827f00c2307a095c5411e8233a4044816507ae131c2038859053212a488b829313fa11140cf8208811305941eb84c7080e022414c823318ae1112044c46707ae131c20385410d1a022411b802f0826057c0b081a281133d042a0812b0112057c09081c5245d02f605e8c1e82cb3d04674800102ce05a465b816482d30f5c1ff816702d204cc2a083d7098e101c7a08413052626dc16186c302ea3d5c1d541758a3e16647c9887282d3131c2038001079e1b2c1618d5d06ee0b8c1cf829323c200ba0b3c3d7098e101c7a08001083205d40b3902f0b66167c65b888d02d105d61ff8d2f02be02220b4c157005d059e1eb81210ded05963fa870310ae0b020b1c61b0dfe187a0b0c401082e49ca0aed2c70f21056e2dc8bdc82af070c11a4153805200747b9864a81ab0f5406a414f849200c20a2c14b028a04020a5c0070002052c298830a8297000419580070c0d051600089e882873acc320414180e630aa09ccaf906562bd2096ca0306562822085c5d5021504ae2648f9505c104a62658168823b160c0a2410d8d26043208dc67f05dd045e34384d0822b00043184081806e22840404113951a409422888b280a7131c029407b8d16463202ec3db19d212dc86f854900ba01ec2648fa30652332a024c04914110446088854d12bd04462a68100815302a4534410d8d322f72083c87306f901260248b008207001c5644101800e03e6000830881ef03dc000810081ef03e407b4101a27e29a207cc00106be2c4207bc00111fd03ce0008007215d03be00091a1150501762a48fc700b903b6147839b0701028689c80a1228a00ea075c04701fa078409e409981320b12074c2ad054903865cd800115ba0d6c0038a8a815b1a4c05640df8ffa03843a440d98d9607942e240d78d0e2042065c0010229030e87e8ac4817703e459f40b98c4e21941c789ae815f21cc04640ad8d362c42054c98f02322b9204bc491019d005e00f92aa800b12242fa92eb15de005c0028b3907d50246586811515fd002e00589f8811f0864067408b826e210a006c00d217a261a043c27916a902061678dfa80f71b0c0db407380020caa038c13506560112037c233000e0972032c87306fd017e345838d0ff101563169262809309240038a68806715240584027896e320200ac7ed0f210006003800080272f1c59f400180aa00040198048800301248488001183a0054009804902de00040138bcd0002017c0008c1f174e22ac55b8b6b21721a9426088270361017e120852b17490056024801504f6004c02480150002) (ReplayFast.packedGroup 6 0xea014c00119d2450403986850042034c35581450d4a17b400381010e2e086c4db87470dc5008606f8fc68037001433d814c802712c40aa401180ba00ca007c5dd00520a7406480750385001609f80050022003c13e812b048a24c40b787e70de21d8c009807300021a3c15a40138d8242447bb816f18560d9c1b28c1f05fe4454018803f09f21a343478c0f1772006c06c4011801e198c335868f18b200840088c47025605c40c68c4b06a600d2008c12b00260044010800f18b2198c335868f141e064c625803586760242009c0210026319c3468c7309b61d2c5da84f90289004608780210026319c008800f18b20b3c02d800518de31440718c75006a114463580370846459c0d040378026043c010800518de003c62c805b00220b3c62880e318ea00d4633845118d61a3c56386c90d1a151c2a7816b03d643f40398036806b00840028c6f001e316402d8011059e31440718c750d921b04346803518d2102463981a10ba2145c3bd403580420014637800f18b2016c00882cf01c631d4072847b058e01dc3cf8c65206a336c63c40218026319c008800f18b20b3c02d800518de1b043218c79004231ac228803518a201ac63a8cdb075100d601a8c4702560014637801318ce008463584510d8e1b2423580110c8631e4360868d007e3e4c84883a509f2224c66d8087024231d463985030326312a01ac12b000a004c0088c6f0c8631e43608f93074a05c4449819900f90086008800518de190c63c86c115320e92009c0050d921b1c0098021082a00d4639803d08e10086008802100a2004c6208041000a31bc3468039049e011422784531892227463540458d8e004c0028c6f002203940108c4100a201040078c59059e0bdc3a987a100720b14859859b08f231e43768c6a80830aa4157806f18b900f609580011882001463780110d1a1b1c3218c790dda0b1462e82af05aa424401e8a44806b0084095800518de1a341ff8c6908f610546398013188200440078c59059e1b04363868f10a23124945889d05520b14635845321663e4c84883a502e2190c42b808718f2127c3174013825600d40028c6f009631ac23c802100a200440078c59059e1b043638041057a0114859844f00250116010800500a2010415e804b0d8e199c30f801118de190c31b8c7880273ddc0098170806b008402882a900890086007827c802300443608f7702550046008800518c2003c690893102ae0084375870d0d1a1a3c13e804d218243c407d8ceb19a23352008ccbb0d1a1a3c0958001002201b406180a900ae00040028d590d1a00d4252909101c1015e02b868d00021a3c0548005001e348461b803f066609f4260824508ba30aa02bc68d18722e9201acc61006a001449880210dd6015c0078d21007e0cec27c8cd502da3f9c615802b01ea33ac13182610ed603dc6b183e719fa354a036c6c11eed006e295874a80231b047bb868d00021a3c00d8010806f1a343478ac7174604644eb40218d1e0082007c005001e00dc6ac893104ee344c68480010de632143a888051a8500de13b8001190a00dc36382c3000a1b2433386c10d1e04ac67c83a502e208747bb9091003e00a4091917b007a00340bb8f8703f500f6096868f06563dfa01bc2770002321401e8036808b04ac020c6c102e23ddc8bd403d8d8e321416186c119f20e940b8801f04da41e406d400f800a31bc63086670d8e09dc62a8001190a317416182ab007a31e4174800e807b190c01cca590196292a010c0210fcd00de0668c9d191e0aac64c40058836199c331866b0d8e19a4002848f091a124c24884b50942186428e8037028a04d41ba8d9c806f001424886630cd619a4333848d094212d4247851d0d8e124c30c8d991b2a0dd40658044800b01b401c80050cc619a40208d19082210146b980371a620b9c095815d0972025c28e8070806f00dc6af8d370dd63d446c083af007a037402b86630cd20b3c040881901de0cc46cc80f519b6365428e848702da03a4671815119bd0106202804080e30b9c03881a501e2033a038c73d068a00a46708302808301043608b810072001427188648083001401c8cc7097601042718096808312ec03680390cce198c36386690a3a215c422861b05ce01040a280dd06ea359a036c039080a01c4663840500e201b463980390cce198c34686c70cd231e408f82e70002057464284b70972186c04b851d017501c66348c730cce198c33586c70cd212342498491096212d4635861918ea1474250814b09f623ba036cc730d1a04ac0a0909117f5010631b80050cc619a420884050836010428e806d0dd63d440388375028a36047f78d3080e3360c6cc8d790b163672020c15318ce010462a40398d820e92002c0390822319c3478021080a35ac13b8d25000a057c6bc403984ee04ac84880010d820eac0af86670cc619ac36386690072123c24684910c3218bc250841b00e236546ce814506e900e609586c11eee00043478021075603c41d284a30cce1b1c42b815d10e6186c2278eb5080a00e41ba832b022a04a427f8c1080731a0c3478d6718f234d46c180dd00720bec1d783d30656029c812415f8d820a2a0aec12b0d8242445c041578d1e00820a9c039006e342a09fc079025504f609a8073008904ae34780f9804203e44af40cb8d1e032a094cc190c5a)) (q (ReplayFast.packedGroup 6 0x943ae8f75022e01dc009805e805f00b491980288023001c07c885d001a009410a802f0d5600ac007838b002100be04480810086032411c887c80270224010804f002500ae00680328027160c04480430192255c90b400f800e00b2002c089001d000e8b2800d004a032400180c7004e07ac11c905700260014114802900e621f2002c00d004a1a8403885c1005e00141dc807e804f08540144003a2ca00340128027001e023c0f681eb0472043c034842508c2000c04a80e70142226c01583bd076e108c2948053014605b42ac814901e607c491990f900ae0134028838b05b9014e02c854701e5000e0648003014a019418c805280d300340128027011e0034012823900d201c6097802880d317041a140138cfe01cc431400f801e1acc009400f810200340128027001e023404b8091093e0b2a013d1ed07060e0433e8ada801f0204006802500860324359808f03da07ac11c887f10c600bc1c18027010a03ec0978857246e024407980e70c2e003c28580be8087021c04580908023007c085806c801b217400680890102010c023809f002222dc0f78069042a0e84004837f036a2122021c00d01020224036801f089e012405c8071006a016c05e80c1084a02a4021400d801a00d4038c01f1cee011c0368049017201c43f887cd1a1a3f62038c29700e21894322862b013220f2006c06d0082007c06180470c4e01240348055005a1ea4004803d001a487407940c3884e02f62ff801f00da175402480b900b6443a05dc427008d02e602484a70081025e0448081012d01a63138585013e061c7288069135e12c425c8b8710ae412205bd091005102c61248032815f00b408c8038815b01f40d480908153008404840a7804201f427840a38082162401840a18aa6167a04dc56b01a5025e2b680d2812315bc069408d8882034a045c44301a502260de80d2810f1354069408589ae034a040c57901a501f62ba80d280ef1a1c44c401b8cee006a03ac68716fd01ce2ed80d480770c0417f803a80e30c641bd401f803e307a006c01f001901be00f82828017007c005406d803e30aa021c01f008501ae00f80a680bf007c12c405d803e1dfa02dc01f06e9015e00f874480a3007c548404d803e28ba025c01f1489012600f8c32808f007c5be4045803e2d22020c01f181d00fe00f8b10807b007c5dc403b803e2b3a01cc01f13cd00de00f8a38806b007c6184033803e2972018c01f17b900b600f8ac88053007c08240279dba034a010c4c901a5007603c821525aa06742a38a2d003a05b200fc01f06b601cc093401f800201cc5814017863603e2006c1030d6600346078bb9183e007c2958bdd05b6005c3548627071a2ee408c8b1105fe01843ae8325048a018a00fc1031772007c08781192256279a00fc6a90d6600345dc8c0f003e1f4c3e887ab20523f5c0698bdd20d6017c07689e6803f189c81682450145005e11389e6801b189c2be800c800b001416b4013800a15fa008c00505bd003e0028f5a801b00146b04009801a0024080400d811202b4004c00f001a002401080d300021604674854d0e2e04cc08780110c4e188c1dd8013077644bc355881710221eec05a8017004e0744042801f00921a7451c40279562261c53d9281153d007e37187cf10220744042804914aa0bfc3304017982e2ad44ec8b3305462932009c0d30d5601cc0a280fc80230044000801300e6462a008c0130e2e04cc0078021001a1a141ed8131002200ec2128009077616042a684ef097e034c674917d05b9004e38b81331592008400683db0e2e04c4008803b084a002409983bb0b02153427784bf01a61a2c16e800f004233a409a40118b020f6c10d854d09de12fc38b8133001a002401080d30d5600046748011002601cc8a0814501fd004e89780d30d56056c0538c31183e175c51b8ac906022d22008c00f19d2000401083db0e2e04cc2c0854d09de19ec25f800d00120a5467b8425027a44bc0698011014e0b72008c0730569003e0098011001d004e36186270c4607d2008c4b70b022582007c0330b02009c0238549001a001c150400d90a60f6c8ee80f880130084004800d001e0f6c03381cb0b0213d419a867b099a004c2848017013e00440124017a272023414e8122802716041ed84f50cfe0cd403381cb071e026c2589139019e0a6c083400f87b600240068021024a04dc007811d011600bc009809f004a10e41e185c10805004e00483db001a019c010800f026e04943728369004a02e403391ed0589003e09b83db00ce072c2c0802d001e44e4008c013015d003e04f81e101920092006c00907b647742c88033096e1dbc05b812500a603ac064400980420f6c00485490066004486f81090c4e05644db84cd001e09aa004c02101a61aac67480090c4e003403981450286001c3a3400d8012189c0108ce901a604d4014895f183e1a1c006801f0a52005c058400d800e003200fc6ab0fc61f0c6078f8f13cd005e0048623005200841ed86270b0213bc33f811b1362007c00b80bd190d00a60108ce900020024311862701a61aac1ed85810a9a1c5c09984ef225e003425f86e3183e2b245ee8c311622175c2564009804233a40148135000e44bc00480ac801f04ec2c08985001e26dc05040098b020f6c01080d30a9a1c5c098821b09de26dc25f800d0012) (q (ReplayFast.packedGroup 5 0xb4006806d003e1754086912f0002205c03a80d70ff21e6c1228051059232d4022808304fe1fcc22c8d7b097e131421280ac8003001c00280090016011c05c805d0002000c029400b800a00b400f806d0032002a006c005003e01b40038625003200b4005c0330216008c355810f00b2015a002c00f002e0114002838d009e002a002c68b003a1ae43ae8001002a002c006831b004a0c9412280048017007400d80b7001a1a2c18d8c8b0096004c7dd800a803b006c01986590d6a003418d8025000a091419287590fa2007c7ec806c803700bc01e800d007200741548013071602dc3458119003601ec1da87ab1eea000432f832505fe01ba00dc0b70cb20c943ad87ab0036010200ec045002f00a484880410052003434583850d5a1ae43ae83010636005c01280430065005e34583850d5a205c3d580170037003418d802a802f0e14356868b00921fe400b8627003e01b403a8055048a00d45478c6d0592018c1488295019e027400d83f7038d005e006868b070a1ab435c875d0636005c122802505e5005e0238049003e1a2c1c286ad094e409402d86ad016600f4041820e8017003418d804d00163f5c01b400d803a0034022868b003a003402e83850d721d7418d8017048a0bcc087800101f2085403c8f630f22024a00bc01d001a009c00b821500f2330417a4027803a1a2c006805d070a204405a8cb504fe333c1c880270745007618d800300ba00fc07c831b0032007c030875d0006000401d9185003900fe058801e8043008403e854d014e13bc1eb8147007d015e08880a680a70a5c31285ff05522cfc3bb90a1018a03445cc86391ab634b40558d4480a31f4468685e4809f003401c4005816e001201fc091243e026a002cc8721420014016402b806200f40128fd6800b1a2c0068039071a012401a86dd0fe2010402d800504fe31b40e980468027000c0008013001e1a2c18d8c8b00661b8c7ba802b007e0bfc021c325005f092400f40138056003c036831b1916004c00f402b801e004418d8025815e00f200ac2ff007d004600380150022043c011c06d003e00640098033021600b200ccc210006322a009c6590066053c0164011802a15042638f99031e3d7400f83c900fa1aac0038c8b0ff601b2002c06d006a016c011400390ba00ac008802f0716004c2c28067000a000c05181a90032002401e4013800200fc00f802b005e09241c5800d0002013c3ad87ab1eea010c42e802b005e0e2c008800d004a007c018804700ee4714009803c8087217400680010272007c015802f04920e2c021804f85fe0d6419280f3021e0072021c85d003e00ac124838b001a) (ReplayFast.packedGroup 2 0x148001006a1aa4003805b0006007c89780050092044c0234005800e0014005802d071a013a002c0030002016c0028035000e007c4b3802100d602ec546400380120012000c0b7000e00b4000838d070a00e400180448003001c00280090016011c05c80110062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33519 : (runProg 6 (evenMask 217) (s33519,get4 s33519 0) p33519).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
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
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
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
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h46 h54 h63 h64 h69 h79 h84 h88 h94 h96 h100 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s33519 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3858,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z722 7),Z5214,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1848 100),(R Z5843 u115 115),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2735,Z6874,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4530 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1028,(R Z5370 u120 120),Z1028,Z1028⟩,⟨(R u7 Z1990 7),Z6031,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2964 121),Z7226,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4818,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),(R (R Z5497 u114 114) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2200,Z6352,Z2200,Z2200⟩,⟨Z3384,Z7811,Z3384,Z3384⟩⟩,⟨⟨(R u28 Z560 28),(R Z4946 u114 114),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1497 u94 94),Z5754,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u126 Z2391 126),Z6638,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3974,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z803 96),(R Z5266 u124 124),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R (R Z5863 u115 115) u120 120),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨Z2771,Z6895,Z2771,Z2771⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4645 u63 63) u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1072 u69 69),(R (R Z5389 u63 63) u127 127),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2024,Z6076,Z2024,Z2024⟩,⟨(R (R (R Z3069 u115 115) u124 124) u127 127),Z7331,(R (R (R Z3069 u115 115) u124 124) u127 127),(R (R (R Z3069 u115 115) u124 124) u127 127)⟩⟩,⟨⟨Z470,Z4861,Z470,Z470⟩,⟨(R u28 Z1300 28),(R (R Z5550 u63 63) u127 127),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2238,(R Z6406 u88 88),Z2238,Z2238⟩,Z3449⟩,⟨⟨(R Z595 u92 92),(R Z4977 u124 124),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u96 Z1642 96),(R Z5775 u114 114),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6713,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4098 u114 114),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z856 65),(R (R Z5291 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1911,Z5954,Z1911,Z1911⟩,⟨(R (R Z2877 u115 115) u127 127),Z6968,(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),Z4741,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5413 u124 124),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u57 Z2086 57),Z6148,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3200 126),Z7569,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z489,(R Z4884 u115 115),Z489,Z489⟩,⟨Z1379,(R Z5582 u124 124),Z1379,Z1379⟩,⟨(R u100 Z2270 100),Z6472,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3524⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5023 u114 114),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u65 Z1701 65),Z5798,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2495,Z6749,Z2495,Z2495⟩,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4274,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z932,Z5318,Z932,Z932⟩,⟨Z1954,(R Z5986 u88 88),Z1954,Z1954⟩,⟨(R u57 Z2948 57),Z7157,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4783 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),(R Z5468 u115 115),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2161 u46 46),Z6224,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3326,Z7656,Z3326,Z3326⟩⟩,⟨⟨Z529,Z4921,Z529,Z529⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),(R Z5730 u124 124),(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨Z2330,(R Z6520 u88 88),Z2330,Z2330⟩,Z3582⟩,⟨⟨Z683,(R (R Z5053 u63 63) u127 127),Z683,Z683⟩,⟨Z1756,(R (R Z5822 u63 63) u127 127),Z1756,Z1756⟩,⟨Z2570,Z6790,Z2570,Z2570⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3862,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z762,(R Z5220 u124 124),Z762,Z762⟩,⟨(R u116 (R u100 Z1852 100) 116),(R (R Z5849 u63 63) u127 127),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨Z2749,Z6880,Z2749,Z2749⟩⟩,⟨⟨Z267,(R Z4566 u114 114),Z267,Z267⟩,⟨Z1046,Z5374,Z1046,Z1046⟩,⟨(R u7 Z1996 7),Z6041,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7259,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4822,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1265 121),(R Z5503 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2220,(R Z6360 u88 88),Z2220,Z2220⟩,⟨Z3390,Z7827,Z3390,Z3390⟩⟩,⟨⟨(R u28 Z565 28),(R (R Z4951 u63 63) u127 127),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u62 Z1510 62),(R Z5758 u120 120),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2402,Z6664,Z2402,Z2402⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4014,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z814 1),(R Z5271 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1893,(R (R (R (R Z5867 u63 63) u115 115) u120 120) u127 127),Z1893,Z1893⟩,⟨(R (R Z2821 u114 114) u120 120),Z6900,(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4682 u114 114) u120 120),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1076,(R (R Z5396 u63 63) u127 127),Z1076,Z1076⟩,⟨Z2050,Z6087,Z2050,Z2050⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7392,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z477,(R Z4865 u120 120),Z477,Z477⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5563 u120 120),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2242,Z6424,Z2242,Z2242⟩,Z3469⟩,⟨⟨Z599,Z5008,Z599,Z599⟩,⟨(R u96 (R (R Z1656 u88 88) u94 94) 96),(R Z5779 u115 115),(R u96 (R (R Z1656 u88 88) u94 94) 96),(R u96 (R (R Z1656 u88 88) u94 94) 96)⟩,⟨Z2461,(R Z6720 u88 88),Z2461,Z2461⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4118 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z882,(R Z5299 u114 114),Z882,Z882⟩,⟨(R Z1921 u69 69),Z5960,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6987 u88 88),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4749 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R (R Z5417 u63 63) u124 124) u127 127),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u121 Z2115 121),Z6168,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3205 126),Z7601,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z493,(R (R Z4891 u114 114) u120 120),Z493,Z493⟩,⟨Z1386,(R (R (R Z5586 u63 63) u124 124) u127 127),Z1386,Z1386⟩,⟨(R u100 Z2279 100),Z6478,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3545⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5031 u115 115),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1712,(R (R Z5802 u114 114) u115 115),Z1712,Z1712⟩,⟨Z2502,Z6756,Z2502,Z2502⟩,Z3763⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4309 u63 63) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z942 u20 20),(R Z5325 u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1969,Z6002,Z1969,Z1969⟩,⟨(R u121 Z2952 121),Z7171,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4791,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),(R Z5475 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2171,Z6248,Z2171,Z2171⟩,⟨Z3337,Z7686,Z3337,Z3337⟩⟩,⟨⟨Z543,(R Z4931 u114 114),Z543,Z543⟩,⟨Z1447,(R (R Z5741 u114 114) u124 124),Z1447,Z1447⟩,⟨Z2342,(R Z6532 u88 88),Z2342,Z2342⟩,Z3589⟩,⟨⟨(R Z699 u94 94),Z5194,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1787 u36 36),(R Z5828 u115 115),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6815,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3873,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z782 u32 32),Z5228,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R (R Z5853 u114 114) u115 115),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨Z2757,Z6886,Z2757,Z2757⟩⟩,⟨⟨Z286,Z4594,Z286,Z286⟩,⟨Z1053,(R Z5380 u124 124),Z1053,Z1053⟩,⟨(R u71 Z2012 71),Z6047,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3018,Z7267,Z3018,Z3018⟩⟩,⟨⟨Z447,Z4852,Z447,Z447⟩,⟨(R u121 Z1274 121),(R (R (R Z5508 u63 63) u124 124) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2225,Z6380,Z2225,Z2225⟩,⟨Z3425,Z7850,Z3425,Z3425⟩⟩,⟨⟨Z577,(R (R Z4965 u63 63) u127 127),Z577,Z577⟩,⟨Z1553,(R (R Z5767 u63 63) u127 127),Z1553,Z1553⟩,⟨(R Z2427 u63 63),Z6680,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3666⟩⟩,⟨⟨⟨Z35,Z4034,Z35,Z35⟩,⟨(R u65 Z840 65),(R (R Z5276 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1898,(R (R (R Z5871 u63 63) u124 124) u127 127),Z1898,Z1898⟩,⟨Z2848,Z6909,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z305 7),(R Z4709 u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1081,(R (R Z5402 u63 63) u127 127),Z1081,Z1081⟩,⟨(R u100 Z2057 100),Z6108,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7485,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z481,(R Z4870 u114 114),Z481,Z481⟩,⟨Z1341,(R Z5573 u114 114),Z1341,Z1341⟩,⟨Z2248,Z6434,Z2248,Z2248⟩,Z3498⟩,⟨⟨Z620,Z5014,Z620,Z620⟩,⟨(R u1 Z1666 1),(R Z5784 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6727,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4221,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z892 84),(R (R Z5305 u115 115) u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1925,Z5970,Z1925,Z1925⟩,⟨(R u57 Z2940 57),Z7033,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z334,Z4770,Z334,Z334⟩,⟨(R u7 Z1137 7),(R (R Z5430 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2123 121),Z6184,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3317,Z7623,Z3317,Z3317⟩⟩,⟨⟨Z512,(R (R Z4895 u115 115) u120 120),Z512,Z512⟩,⟨(R Z1390 u92 92),Z5713,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2291 u124 124),(R Z6504 u88 88),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3550⟩,⟨⟨Z655,(R Z5040 u124 124),Z655,Z655⟩,⟨(R Z1734 u36 36),(R (R Z5809 u115 115) u124 124),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2506,Z6760,Z2506,Z2506⟩,Z3780⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4334,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z948 84),Z5331,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1974,Z6012,Z1974,Z1974⟩,⟨(R u121 Z2956 121),Z7199,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4796 u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1198,(R Z5486 u124 124),Z1198,Z1198⟩,⟨Z2185,Z6272,Z2185,Z2185⟩,⟨Z3355,(R Z7729 u88 88),Z3355,Z3355⟩⟩,⟨⟨(R u28 Z549 28),(R Z4935 u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1469,(R (R (R Z5746 u63 63) u115 115) u127 127),Z1469,Z1469⟩,⟨Z2347,Z6612,Z2347,Z2347⟩,Z3606⟩,⟨⟨(R Z704 u94 94),Z5201,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1791,(R Z5833 u124 124),Z1791,Z1791⟩,⟨Z2630,Z6857,Z2630,Z2630⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u96 Z798 96),(R Z5232 u120 120),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R (R (R Z5859 u63 63) u114 114) u127 127),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨Z2766,(R Z6890 u88 88),Z2766,Z2766⟩⟩,⟨⟨Z290,(R (R Z4618 u63 63) u127 127),Z290,Z290⟩,⟨Z1060,(R Z5385 u115 115),Z1060,Z1060⟩,⟨(R u71 Z2019 71),Z6054,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3032 57),Z7286,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z459,(R Z4856 u120 120),Z459,Z459⟩,⟨(R u121 Z1280 121),Z5542,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2234,Z6386,Z2234,Z2234⟩,Z3443⟩,⟨⟨Z585,(R Z4973 u114 114),Z585,Z585⟩,⟨(R u96 Z1580 96),(R Z5771 u120 120),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2438,Z6698,Z2438,Z2438⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4047 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z849 65),(R Z5283 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1903,Z5923,Z1903,Z1903⟩,⟨(R (R (R Z2873 u115 115) u120 120) u127 127),Z6920,(R (R (R Z2873 u115 115) u120 120) u127 127),(R (R (R Z2873 u115 115) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z311 7),(R (R (R Z4731 u63 63) u124 124) u127 127),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R Z1101 u54 54),(R Z5408 u115 115),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u100 Z2069 100),Z6124,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R Z7518 u88 88),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨Z485,Z4879,Z485,Z485⟩,⟨(R u28 Z1347 28),(R (R Z5578 u115 115) u120 120),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2255,(R Z6450 u88 88),Z2255,Z2255⟩,Z3505⟩,⟨⟨Z631,(R Z5018 u120 120),Z631,Z631⟩,⟨(R u65 Z1694 65),(R (R (R Z5788 u63 63) u124 124) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2485,Z6733,Z2485,Z2485⟩,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4242 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z904 84),(R (R Z5310 u120 120) u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5978,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2944 57),Z7078,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4778 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),(R (R Z5463 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2145,Z6208,Z2145,Z2145⟩,⟨Z3321,Z7629,Z3321,Z3321⟩⟩,⟨⟨Z518,(R (R Z4900 u63 63) u127 127),Z518,Z518⟩,⟨(R u28 Z1397 28),Z5718,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R Z2316 u46 46),(R Z6514 u88 88),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3568⟩,⟨⟨(R Z678 u46 46),(R (R Z5045 u114 114) u124 124),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1743,(R (R Z5814 u120 120) u124 124),Z1743,Z1743⟩,⟨(R u57 Z2518 57),Z6775,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3787⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R (R Z4367 u63 63) u127 127),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5337 u120 120),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u7 Z1981 7),Z6026,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2960 121),Z7215,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4806,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1206 u32 32),(R Z5492 u124 124),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2189,Z6304,Z2189,Z2189⟩,⟨Z3375,Z7791,Z3375,Z3375⟩⟩,⟨⟨(R u28 Z554 28),Z4941,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1485,(R (R Z5750 u120 120) u124 124),Z1485,Z1485⟩,⟨(R u126 Z2384 126),Z6626,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3613⟩,⟨⟨(R u7 Z714 7),(R Z5206 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1817 u115 115),(R (R (R Z5837 u63 63) u124 124) u127 127),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R Z2634 u52 52),Z6868,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3859,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z723 7),(R Z5216 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1849 100),(R (R Z5845 u115 115) u124 124),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2740 u54 54),Z6875,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨Z247,(R Z4534 u115 115),Z247,Z247⟩,⟨Z1032,(R Z5371 u124 124),Z1032,Z1032⟩,⟨(R u7 Z1992 7),Z6032,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2965,(R Z7227 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z424 65),Z4819,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),(R (R (R Z5498 u63 63) u114 114) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,Z6354,Z2207,Z2207⟩,⟨Z3385,Z7812,Z3385,Z3385⟩⟩,⟨⟨(R u28 Z562 28),(R Z4947 u115 115),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1498 u94 94),(R Z5755 u114 114),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u126 Z2393 126),Z6650,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3982,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 Z804 96),(R (R Z5267 u63 63) u127 127),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u100 Z1866 100),(R (R Z5864 u115 115) u124 124),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u126 Z2806 126),Z6896,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4646 u63 63) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1073 u69 69),Z5390,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2030,Z6080,Z2030,Z2030⟩,⟨(R u28 Z3081 28),Z7340,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z472,(R Z4862 u114 114),Z472,Z472⟩,⟨(R u28 Z1302 28),Z5552,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2239,(R Z6408 u88 88),Z2239,Z2239⟩,Z3454⟩,⟨⟨(R Z596 u92 92),(R (R Z4978 u63 63) u127 127),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u96 (R (R (R Z1653 u88 88) u92 92) u94 94) 96),(R (R Z5776 u114 114) u120 120),(R u96 (R (R (R Z1653 u88 88) u92 92) u94 94) 96),(R u96 (R (R (R Z1653 u88 88) u92 92) u94 94) 96)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6714,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4102 u115 115),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z859,Z5294,Z859,Z859⟩,⟨Z1914,Z5955,Z1914,Z1914⟩,⟨Z2888,Z6970,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z319 71),Z4744,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1124 u88 88) u94 94),(R (R Z5414 u63 63) u127 127),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u57 Z2089 57),Z6152,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3201 126),(R Z7584 u88 88),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z490,(R Z4886 u120 120),Z490,Z490⟩,⟨Z1381,(R (R Z5583 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2272,Z6474,Z2272,Z2272⟩,Z3528⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5024 u115 115),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u65 Z1703 65),(R Z5799 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2498,Z6751,Z2498,Z2498⟩,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4278,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,Z5319,Z935,Z935⟩,⟨Z1956,(R Z5988 u88 88),Z1956,Z1956⟩,⟨(R u121 Z2949 121),Z7158,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4785,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1169 71),(R Z5470 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2162 u46 46),Z6232,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3327,Z7664,Z3327,Z3327⟩⟩,⟨⟨Z535,Z4926,Z535,Z535⟩,⟨(R (R u28 (R Z1416 u20 20) 28) u32 32),(R Z5735 u120 120),(R (R u28 (R Z1416 u20 20) 28) u32 32),(R (R u28 (R Z1416 u20 20) 28) u32 32)⟩,⟨Z2332,(R Z6522 u88 88),Z2332,Z2332⟩,Z3585⟩,⟨⟨Z689,(R (R Z5054 u120 120) u124 124),Z689,Z689⟩,⟨(R Z1763 u114 114),(R (R Z5825 u114 114) u120 120),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6794,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3863,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z771,(R (R Z5221 u63 63) u127 127),Z771,Z771⟩,⟨(R u100 Z1853 100),(R (R Z5850 u120 120) u124 124),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2751,Z6882,Z2751,Z2751⟩⟩,⟨⟨Z268,(R Z4570 u115 115),Z268,Z268⟩,⟨Z1047,Z5375,Z1047,Z1047⟩,⟨(R u7 Z1997 7),Z6043,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7261,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4824 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1268 121),(R (R Z5505 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2221,Z6370,Z2221,Z2221⟩,⟨Z3417,Z7837,Z3417,Z3417⟩⟩,⟨⟨(R u28 Z566 28),Z4952,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u62 Z1518 62),(R Z5759 u124 124),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2423,Z6672,Z2423,Z2423⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4018,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z817 1),Z5273,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1894,(R (R (R (R Z5868 u63 63) u115 115) u124 124) u127 127),Z1894,Z1894⟩,⟨Z2825,Z6903,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4689 u63 63) u114 114) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1077,(R Z5397 u114 114),Z1077,Z1077⟩,⟨(R Z2052 u36 36),Z6092,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7396,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z478,(R Z4866 u124 124),Z478,Z478⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5564 u124 124),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2243,Z6428,Z2243,Z2243⟩,Z3471⟩,⟨⟨Z602,(R Z5010 u124 124),Z602,Z602⟩,⟨(R u96 (R (R (R Z1658 u88 88) u92 92) u94 94) 96),(R (R Z5781 u115 115) u124 124),(R u96 (R (R (R Z1658 u88 88) u92 92) u94 94) 96),(R u96 (R (R (R Z1658 u88 88) u92 92) u94 94) 96)⟩,⟨Z2463,Z6723,Z2463,Z2463⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4119 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z883,(R (R Z5300 u114 114) u120 120),Z883,Z883⟩,⟨(R Z1922 u69 69),Z5962,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u57 Z2933 57),(R Z6988 u88 88),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4750 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1129,Z5420,Z1129,Z1129⟩,⟨(R u121 Z2117 121),Z6172,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3207 126),Z7604,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z499,(R (R Z4892 u114 114) u124 124),Z499,Z499⟩,⟨Z1387,Z5708,Z1387,Z1387⟩,⟨Z2281,Z6484,Z2281,Z2281⟩,Z3546⟩,⟨⟨Z652,(R Z5033 u120 120),Z652,Z652⟩,⟨Z1720,(R (R Z5805 u114 114) u124 124),Z1720,Z1720⟩,⟨Z2503,Z6757,Z2503,Z2503⟩,Z3775⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4310 u63 63) u127 127),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z943,(R (R Z5326 u63 63) u127 127),Z943,Z943⟩,⟨Z1971,Z6006,Z1971,Z1971⟩,⟨(R u121 Z2953 121),Z7176,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4792,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1175 71),(R Z5479 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2175,(R Z6250 u88 88),Z2175,Z2175⟩,⟨Z3351,(R Z7701 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R Z544 u79 79),(R Z4932 u115 115),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1455,(R (R (R Z5742 u63 63) u114 114) u127 127),Z1455,Z1455⟩,⟨Z2344,Z6602,Z2344,Z2344⟩,Z3591⟩,⟨⟨(R Z701 u94 94),Z5197,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1788 u36 36),(R (R Z5829 u115 115) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2625,(R Z6818 u88 88),Z2625,Z2625⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3874,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z783 u32 32),(R Z5229 u114 114),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1857 100),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2758,Z6887,Z2758,Z2758⟩⟩,⟨⟨Z287,(R Z4598 u114 114),Z287,Z287⟩,⟨Z1054,(R (R Z5381 u63 63) u127 127),Z1054,Z1054⟩,⟨(R u71 Z2013 71),Z6048,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3020 57),Z7274,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z452,(R Z4853 u114 114),Z452,Z452⟩,⟨(R u121 Z1276 121),(R Z5537 u115 115),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2226,Z6382,Z2226,Z2226⟩,Z3427⟩,⟨⟨Z579,Z4969,Z579,Z579⟩,⟨(R Z1574 u32 32),(R Z5768 u114 114),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2428,Z6688,Z2428,Z2428⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4042 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z843 65),Z5277,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1899,(R (R (R (R Z5872 u63 63) u120 120) u124 124) u127 127),Z1899,Z1899⟩,⟨(R Z2849 u63 63),Z6911,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4714 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1082,(R (R Z5405 u114 114) u120 120),Z1082,Z1082⟩,⟨Z2058,Z6115,Z2058,Z2058⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7498,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z482,Z4872,Z482,Z482⟩,⟨(R u28 Z1343 28),(R (R Z5575 u114 114) u124 124),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2249,Z6440,Z2249,Z2249⟩,Z3500⟩,⟨⟨Z621,(R Z5015 u114 114),Z621,Z621⟩,⟨(R u1 Z1672 1),(R (R Z5785 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6728,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3733⟩⟩,⟨⟨⟨Z87,Z4222,Z87,Z87⟩,⟨Z895,(R (R (R Z5306 u63 63) u115 115) u127 127),Z895,Z895⟩,⟨Z1928,Z5972,Z1928,Z1928⟩,⟨(R u57 Z2941 57),Z7035,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4774,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),(R Z5459 u115 115),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2125 121),Z6188,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3318,Z7624,Z3318,Z3318⟩⟩,⟨⟨Z514,(R (R Z4896 u115 115) u124 124),Z514,Z514⟩,⟨(R Z1391 u92 92),(R Z5714 u120 120),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2295,(R Z6506 u88 88),Z2295,Z2295⟩,Z3551⟩,⟨⟨Z657,(R (R Z5041 u63 63) u127 127),Z657,Z657⟩,⟨(R Z1735 u36 36),(R (R (R Z5810 u63 63) u115 115) u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2507,Z6761,Z2507,Z2507⟩,Z3782⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4346 u114 114),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R Z969 u115 115),Z5333,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1975,Z6014,Z1975,Z1975⟩,⟨(R u121 Z2957 121),Z7203,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z386 u88 88),(R Z4797 u124 124),(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5487 u63 63) u127 127),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2186,Z6276,Z2186,Z2186⟩,⟨Z3357,(R Z7731 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z551,(R (R Z4936 u63 63) u127 127),Z551,Z551⟩,⟨Z1470,(R Z5747 u120 120),Z1470,Z1470⟩,⟨(R u126 Z2377 126),Z6614,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3609⟩,⟨⟨(R u7 Z707 7),(R Z5202 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1792 100),(R (R Z5834 u63 63) u127 127),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2631,Z6858,Z2631,Z2631⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u96 Z800 96),(R Z5233 u124 124),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R (R (R Z5860 u114 114) u120 120) u124 124),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨Z2767,Z6892,Z2767,Z2767⟩⟩,⟨⟨Z291,(R (R Z4619 u63 63) u127 127),Z291,Z291⟩,⟨Z1064,Z5386,Z1064,Z1064⟩,⟨(R u71 Z2021 71),Z6056,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3033 57),Z7287,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z461,(R Z4857 u124 124),Z461,Z461⟩,⟨Z1288,Z5544,Z1288,Z1288⟩,⟨Z2235,Z6392,Z2235,Z2235⟩,Z3445⟩,⟨⟨Z590,(R Z4974 u115 115),Z590,Z590⟩,⟨(R u96 Z1581 96),(R Z5772 u124 124),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2449 u79 79),Z6700,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4058,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z851 65),(R (R Z5284 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1905,Z5926,Z1905,Z1905⟩,⟨(R (R Z2874 u115 115) u120 120),Z6926,(R (R Z2874 u115 115) u120 120),(R (R Z2874 u115 115) u120 120)⟩⟩,⟨⟨(R u7 Z314 7),Z4734,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1102 u54 54),(R (R Z5409 u115 115) u120 120),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u100 Z2074 100),(R Z6126 u88 88),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u126 Z3195 126),Z7561,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z486,(R Z4881 u124 124),Z486,Z486⟩,⟨(R u28 Z1349 28),(R (R Z5579 u115 115) u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2258,(R Z6452 u88 88),Z2258,Z2258⟩,Z3506⟩,⟨⟨Z632,(R Z5019 u124 124),Z632,Z632⟩,⟨(R u65 Z1695 65),(R Z5794 u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2487,Z6744,Z2487,Z2487⟩,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4249 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z907,(R (R (R Z5311 u63 63) u120 120) u127 127),Z907,Z907⟩,⟨(R (R Z1949 u46 46) u54 54),Z5980,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),Z7094,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4779 u115 115),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),Z5464,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2151,Z6212,Z2151,Z2151⟩,⟨Z3322,Z7631,Z3322,Z3322⟩⟩,⟨⟨Z519,(R (R Z4901 u120 120) u124 124),Z519,Z519⟩,⟨(R u28 Z1398 28),(R Z5723 u124 124),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2318 u46 46),(R Z6515 u88 88),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3569⟩,⟨⟨Z679,(R (R (R Z5046 u63 63) u114 114) u127 127),Z679,Z679⟩,⟨(R u100 Z1749 100),(R (R (R Z5815 u63 63) u120 120) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2550 121),Z6778,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4398 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5338 u124 124),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u7 Z1984 7),Z6028,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),Z7221,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4809,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5493 u63 63) u127 127),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2194,(R Z6308 u88 88),Z2194,Z2194⟩,⟨Z3376,Z7793,Z3376,Z3376⟩⟩,⟨⟨Z555,Z4942,Z555,Z555⟩,⟨Z1487,(R (R (R Z5751 u63 63) u120 120) u127 127),Z1487,Z1487⟩,⟨(R u126 Z2386 126),Z6628,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3620⟩,⟨⟨(R u7 Z716 7),(R (R Z5207 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1845 100),(R (R Z5838 u114 114) u115 115),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2635 u52 52),Z6869,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3860,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z725 7),(R Z5217 u115 115),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R (R (R Z5846 u63 63) u115 115) u127 127),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R Z2741 u54 54),Z6877,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨Z261,Z4554,Z261,Z261⟩,⟨Z1038,(R (R Z5372 u63 63) u127 127),Z1038,Z1038⟩,⟨(R u7 Z1993 7),Z6036,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7235,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4820 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1250 57),(R Z5499 u115 115),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2212,Z6356,Z2212,Z2212⟩,⟨Z3386,Z7816,Z3386,Z3386⟩⟩,⟨⟨(R u28 Z563 28),(R Z4949 u120 120),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u62 Z1507 62),(R Z5756 u115 115),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u126 Z2394 126),Z6652,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3986,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z806 u79 79),Z5268,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1871,(R (R (R Z5865 u63 63) u115 115) u127 127),Z1871,Z1871⟩,⟨(R u126 Z2807 126),Z6897,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4670 u63 63) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1074 u69 69),Z5393,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2038,Z6083,Z2038,Z2038⟩,⟨(R (R Z3092 u52 52) u64 64),Z7389,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z473,(R Z4863 u115 115),Z473,Z473⟩,⟨Z1313,(R Z5557 u124 124),Z1313,Z1313⟩,⟨Z2240,Z6418,Z2240,Z2240⟩,Z3456⟩,⟨⟨(R Z597 u92 92),Z5002,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u96 (R (R (R Z1654 u88 88) u92 92) u94 94) 96),(R (R Z5777 u114 114) u124 124),(R u96 (R (R (R Z1654 u88 88) u92 92) u94 94) 96),(R u96 (R (R (R Z1654 u88 88) u92 92) u94 94) 96)⟩,⟨Z2454,Z6717,Z2454,Z2454⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4110 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z864,(R Z5296 u124 124),Z864,Z864⟩,⟨(R Z1919 u69 69),Z5956,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6978,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4745 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z5415 u120 120) u124 124),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u57 Z2095 57),Z6155,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3202 126),(R Z7585 u88 88),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z491,(R Z4887 u124 124),Z491,Z491⟩,⟨Z1384,(R (R Z5584 u120 120) u124 124),Z1384,Z1384⟩,⟨(R u100 Z2273 100),Z6475,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3531⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5027 u124 124),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u65 Z1704 65),(R Z5800 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2500,Z6752,Z2500,Z2500⟩,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4290 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z938 u20 20),Z5323,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1957,Z5994,Z1957,Z1957⟩,⟨(R u121 Z2950 121),Z7167,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4789,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1171 71),(R Z5471 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2166,Z6240,Z2166,Z2166⟩,⟨Z3328,Z7682,Z3328,Z3328⟩⟩,⟨⟨(R Z540 u79 79),Z4927,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),(R Z5736 u124 124),(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨Z2334,(R Z6524 u88 88),Z2334,Z2334⟩,Z3586⟩,⟨⟨Z691,(R (R (R Z5055 u63 63) u120 120) u127 127),Z691,Z691⟩,⟨Z1765,(R (R Z5826 u114 114) u124 124),Z1765,Z1765⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z6795 u88 88),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z773,Z5225,Z773,Z773⟩,⟨(R u116 (R u100 Z1854 100) 116),(R (R (R Z5851 u63 63) u120 120) u127 127),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2752,Z6884,Z2752,Z2752⟩⟩,⟨⟨Z269,(R Z4582 u124 124),Z269,Z269⟩,⟨Z1049,(R Z5376 u114 114),Z1049,Z1049⟩,⟨(R u71 Z2007 71),Z6044,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7264,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z436,(R (R Z4825 u63 63) u127 127),Z436,Z436⟩,⟨(R u121 Z1270 121),(R (R Z5506 u120 120) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2222,Z6374,Z2222,Z2222⟩,⟨Z3422,Z7843,Z3422,Z3422⟩⟩,⟨⟨Z573,Z4957,Z573,Z573⟩,⟨(R u62 Z1519 62),(R (R Z5760 u63 63) u127 127),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2425 u63 63),Z6674,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4026 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z819 1),(R Z5274 u120 120),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1895,(R (R Z5869 u120 120) u124 124),Z1895,Z1895⟩,⟨Z2826,Z6905,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z303 7),(R (R (R Z4690 u63 63) u114 114) u127 127),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1078,Z5399,Z1078,Z1078⟩,⟨(R Z2053 u36 36),Z6100,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7467,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z479,(R (R Z4867 u63 63) u127 127),Z479,Z479⟩,⟨(R Z1339 u94 94),(R (R Z5565 u63 63) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2245,Z6431,Z2245,Z2245⟩,Z3472⟩,⟨⟨Z609,(R (R Z5011 u63 63) u127 127),Z609,Z609⟩,⟨Z1659,(R (R (R Z5782 u63 63) u115 115) u127 127),Z1659,Z1659⟩,⟨Z2472,Z6725,Z2472,Z2472⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4214,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z885 u20 20),(R (R Z5301 u114 114) u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1923 u69 69),Z5966,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u57 Z2938 57),Z7005,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4768,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),Z5424,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),Z6178,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7620,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z500,(R (R (R Z4893 u63 63) u114 114) u127 127),Z500,Z500⟩,⟨(R Z1388 u92 92),Z5710,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u100 Z2283 100),Z6492,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3547⟩,⟨⟨Z653,(R Z5034 u124 124),Z653,Z653⟩,⟨Z1729,(R (R (R Z5806 u63 63) u114 114) u127 127),Z1729,Z1729⟩,⟨Z2504,Z6758,Z2504,Z2504⟩,Z3776⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4311 u63 63) u127 127),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z944 84),Z5329,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1972,Z6008,Z1972,Z1972⟩,⟨(R u121 Z2954 121),Z7197,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4793 u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1177 u88 88),(R (R Z5480 u63 63) u127 127),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2180,(R Z6252 u88 88),Z2180,Z2180⟩,⟨Z3352,(R Z7714 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R Z545 u79 79),Z4933,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1461,(R Z5743 u115 115),Z1461,Z1461⟩,⟨Z2345,Z6604,Z2345,Z2345⟩,Z3593⟩,⟨⟨(R Z702 u94 94),Z5198,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1789 u36 36),(R (R Z5830 u115 115) u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2626,Z6825,Z2626,Z2626⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3875,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u96 Z796 96),(R Z5230 u115 115),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R (R (R (R Z5856 u63 63) u114 114) u115 115) u127 127),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨Z2761,Z6888,Z2761,Z2761⟩⟩,⟨⟨Z288,(R Z4614 u124 124),Z288,Z288⟩,⟨Z1056,Z5383,Z1056,Z1056⟩,⟨(R u71 Z2016 71),Z6051,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3021 57),Z7278,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z453,(R Z4854 u115 115),Z453,Z453⟩,⟨(R u121 Z1277 121),(R Z5540 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2232,Z6383,Z2232,Z2232⟩,Z3428⟩,⟨⟨Z581,Z4970,Z581,Z581⟩,⟨(R (R Z1578 u32 32) u63 63),(R Z5769 u115 115),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2429,Z6690,Z2429,Z2429⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4045 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z845 65),Z5278,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1900,Z5902,Z1900,Z1900⟩,⟨(R Z2851 u63 63),Z6912,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4726 u63 63) u120 120) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1087,(R (R Z5406 u114 114) u124 124),Z1087,Z1087⟩,⟨(R u100 Z2061 100),Z6116,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u62 Z3183 62),Z7508,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z483,(R Z4874 u124 124),Z483,Z483⟩,⟨(R u28 Z1344 28),(R (R (R Z5576 u63 63) u114 114) u127 127),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2252,Z6446,Z2252,Z2252⟩,Z3501⟩,⟨⟨Z624,(R Z5016 u115 115),Z624,Z624⟩,⟨(R u65 Z1689 65),(R (R Z5786 u120 120) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6730,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3735⟩⟩,⟨⟨⟨Z88,(R Z4230 u114 114),Z88,Z88⟩,⟨(R u84 Z901 84),(R Z5308 u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1931,Z5974,Z1931,Z1931⟩,⟨(R u57 Z2942 57),Z7038,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4775,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),(R Z5461 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),(R Z6190 u88 88),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3319,Z7626,Z3319,Z3319⟩⟩,⟨⟨Z515,(R (R (R Z4897 u63 63) u115 115) u127 127),Z515,Z515⟩,⟨(R Z1392 u92 92),(R Z5715 u124 124),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2310,(R Z6508 u88 88),Z2310,Z2310⟩,Z3564⟩,⟨⟨(R Z675 u46 46),(R Z5043 u114 114),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u100 Z1739 100),(R Z5812 u124 124),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u57 Z2509 57),Z6763,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3783⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4350 u115 115),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u84 Z999 84),(R Z5334 u114 114),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1976,Z6018,Z1976,Z1976⟩,⟨(R u121 Z2958 121),(R Z7204 u88 88),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z387,(R (R Z4798 u63 63) u127 127),Z387,Z387⟩,⟨(R (R Z1204 u20 20) u32 32),(R Z5488 u114 114),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2187,Z6284,Z2187,Z2187⟩,⟨Z3359,Z7778,Z3359,Z3359⟩⟩,⟨⟨(R u28 Z552 28),Z4937,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1472,(R Z5748 u124 124),Z1472,Z1472⟩,⟨(R u126 Z2380 126),Z6616,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3610⟩,⟨⟨(R u7 Z710 7),(R Z5203 u115 115),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1793 100),(R (R Z5835 u120 120) u124 124),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2632,Z6865,Z2632,Z2632⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z801 96),(R (R Z5234 u63 63) u127 127),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u100 Z1862 100),(R (R (R (R Z5861 u63 63) u114 114) u120 120) u127 127),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2769,Z6893,Z2769,Z2769⟩⟩,⟨⟨Z292,(R Z4626 u114 114),Z292,Z292⟩,⟨Z1067,(R Z5387 u120 120),Z1067,Z1067⟩,⟨(R u71 Z2022 71),(R Z6058 u88 88),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3034 57),Z7289,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z467,(R (R Z4858 u63 63) u127 127),Z467,Z467⟩,⟨(R u28 Z1290 28),(R Z5545 u114 114),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2236,Z6400,Z2236,Z2236⟩,Z3446⟩,⟨⟨(R Z593 u92 92),Z4975,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u96 Z1584 96),(R (R Z5773 u63 63) u127 127),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6706,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4082,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z853 65),Z5288,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1908,Z5935,Z1908,Z1908⟩,⟨(R (R Z2875 u120 120) u127 127),Z6950,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z315 7),Z4735,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1108,(R (R Z5410 u115 115) u124 124),Z1108,Z1108⟩,⟨(R Z2080 u120 120),(R Z6128 u88 88),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3197 126),Z7563,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z487,(R (R Z4882 u63 63) u127 127),Z487,Z487⟩,⟨Z1358,(R (R (R Z5580 u63 63) u115 115) u127 127),Z1358,Z1358⟩,⟨Z2261,Z6462,Z2261,Z2261⟩,Z3517⟩,⟨⟨Z635,(R (R Z5020 u63 63) u127 127),Z635,Z635⟩,⟨(R u65 Z1698 65),(R (R Z5795 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2489,Z6747,Z2489,Z2489⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4250 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z915 u114 114),(R (R (R Z5312 u63 63) u124 124) u127 127),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5982,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2946 57),(R Z7127 u88 88),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4780,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),Z5466,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2157 u46 46),Z6216,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3323,(R Z7638 u88 88),Z3323,Z3323⟩⟩,⟨⟨Z522,(R (R (R Z4902 u63 63) u120 120) u127 127),Z522,Z522⟩,⟨(R u28 Z1404 28),(R (R Z5724 u63 63) u127 127),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R Z2320 u46 46),(R Z6516 u88 88),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3570⟩,⟨⟨Z680,(R (R (R Z5050 u63 63) u115 115) u127 127),Z680,Z680⟩,⟨(R u100 Z1751 100),(R (R (R Z5816 u63 63) u124 124) u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2551 121),Z6788,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4402 u115 115),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R u84 Z1017 84) u88 88) u92 92),(R (R Z5339 u63 63) u127 127),(R (R (R u84 Z1017 84) u88 88) u92 92),(R (R (R u84 Z1017 84) u88 88) u92 92)⟩,⟨(R u7 Z1986 7),Z6029,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2962 121),Z7223,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4811 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,(R (R Z5494 u114 114) u115 115),Z1235,Z1235⟩,⟨Z2196,Z6328,Z2196,Z2196⟩,⟨Z3378,Z7795,Z3378,Z3378⟩⟩,⟨⟨(R u28 Z556 28),Z4943,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1495 u94 94),(R (R (R Z5752 u63 63) u124 124) u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u126 Z2388 126),Z6632,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3633⟩,⟨⟨(R u7 Z719 7),Z5212,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1846 100),(R (R Z5841 u114 114) u124 124),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2637 u52 52),Z6870,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3861,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z758,Z5218,Z758,Z758⟩,⟨(R u100 Z1851 100),(R Z5848 u124 124),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2744 u54 54),Z6878,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨Z264,Z4562,Z264,Z264⟩,⟨Z1044,Z5373,Z1044,Z1044⟩,⟨(R u7 Z1995 7),Z6040,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7237,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4821 u115 115),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1251 57),(R (R (R Z5502 u63 63) u115 115) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2219,(R Z6358 u88 88),Z2219,Z2219⟩,⟨Z3388,Z7823,Z3388,Z3388⟩⟩,⟨⟨Z564,(R Z4950 u124 124),Z564,Z564⟩,⟨(R u62 Z1509 62),Z5757,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2401,Z6656,Z2401,Z2401⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4010,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z811,Z5270,Z811,Z811⟩,⟨Z1879,(R (R (R Z5866 u115 115) u120 120) u124 124),Z1879,Z1879⟩,⟨(R u126 Z2818 126),Z6898,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z4674 u114 114) u115 115),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1075 u69 69),(R Z5395 u124 124),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2044,Z6084,Z2044,Z2044⟩,⟨Z3124,Z7391,Z3124,Z3124⟩⟩,⟨⟨Z476,Z4864,Z476,Z476⟩,⟨Z1322,(R (R Z5558 u63 63) u127 127),Z1322,Z1322⟩,⟨Z2241,Z6420,Z2241,Z2241⟩,Z3458⟩,⟨⟨(R Z598 u92 92),(R Z5007 u115 115),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),(R (R (R Z5778 u63 63) u114 114) u127 127),(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨Z2459,Z6719,Z2459,Z2459⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4117 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z871,(R (R Z5297 u63 63) u127 127),Z871,Z871⟩,⟨(R Z1920 u69 69),Z5958,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6983 u88 88),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4748 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1127 u94 94),(R (R (R Z5416 u63 63) u120 120) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2112 121),Z6160,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3204 126),Z7599,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z492,(R (R Z4888 u63 63) u127 127),Z492,Z492⟩,⟨Z1385,(R (R (R Z5585 u63 63) u120 120) u127 127),Z1385,Z1385⟩,⟨(R u100 Z2277 100),Z6476,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3534⟩,⟨⟨(R Z650 u69 69),(R (R Z5028 u63 63) u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1706,(R (R Z5801 u63 63) u127 127),Z1706,Z1706⟩,⟨Z2501,(R Z6753 u88 88),Z2501,Z2501⟩,Z3762⟩⟩,⟨⟨⟨Z141,(R Z4294 u115 115),Z141,Z141⟩,⟨(R Z940 u20 20),(R Z5324 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1963,Z5998,Z1963,Z1963⟩,⟨(R u121 Z2951 121),Z7169,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4790,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),(R (R Z5472 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2167,Z6244,Z2167,Z2167⟩,⟨Z3335,Z7684,Z3335,Z3335⟩⟩,⟨⟨(R Z541 u79 79),Z4929,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R u28 (R Z1420 u20 20) 28) u32 32),(R (R Z5737 u63 63) u127 127),(R (R u28 (R Z1420 u20 20) 28) u32 32),(R (R u28 (R Z1420 u20 20) 28) u32 32)⟩,⟨Z2336,(R Z6530 u88 88),Z2336,Z2336⟩,Z3587⟩,⟨⟨Z696,(R (R (R Z5056 u63 63) u124 124) u127 127),Z696,Z696⟩,⟨Z1779,(R (R (R Z5827 u63 63) u114 114) u127 127),Z1779,Z1779⟩,⟨(R Z2585 u54 54),Z6814,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3868,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z779 u32 32),Z5227,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u100 Z1855 100),(R (R (R Z5852 u63 63) u124 124) u127 127),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2755,Z6885,Z2755,Z2755⟩⟩,⟨⟨Z270,(R (R Z4586 u63 63) u127 127),Z270,Z270⟩,⟨Z1051,(R Z5379 u120 120),Z1051,Z1051⟩,⟨(R u71 Z2010 71),Z6046,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7266,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z440,Z4849,Z440,Z440⟩,⟨(R u121 Z1271 121),(R (R (R Z5507 u63 63) u120 120) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2224,Z6376,Z2224,Z2224⟩,⟨Z3424,Z7845,Z3424,Z3424⟩⟩,⟨⟨Z574,(R Z4964 u124 124),Z574,Z574⟩,⟨(R u62 Z1520 62),(R Z5766 u124 124),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2426 u63 63),Z6676,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3665⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4030 u115 115),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z823 1),(R Z5275 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1897,(R (R (R Z5870 u63 63) u120 120) u127 127),Z1897,Z1897⟩,⟨Z2837,(R Z6906 u88 88),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4706 u63 63) u115 115) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1079,(R Z5401 u124 124),Z1079,Z1079⟩,⟨(R Z2055 u36 36),Z6104,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7483,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z480,Z4869,Z480,Z480⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5571 u63 63) u127 127),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2246,Z6432,Z2246,Z2246⟩,Z3489⟩,⟨⟨Z615,Z5012,Z615,Z615⟩,⟨(R u1 Z1663 1),(R Z5783 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6726,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4218,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z891 84),(R (R (R Z5302 u63 63) u114 114) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1924,Z5968,Z1924,Z1924⟩,⟨(R u57 Z2939 57),Z7031,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z4769,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R u7 Z1135 7),(R Z5429 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2121 121),Z6180,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u96 Z3306 96) 126),Z7622,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨Z503,(R Z4894 u115 115),Z503,Z503⟩,⟨(R Z1389 u92 92),(R Z5711 u114 114),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u100 Z2286 100),(R Z6502 u88 88),(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3548⟩,⟨⟨Z654,(R (R Z5035 u63 63) u127 127),Z654,Z654⟩,⟨Z1732,(R Z5807 u115 115),Z1732,Z1732⟩,⟨Z2505,Z6759,Z2505,Z2505⟩,Z3778⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4329,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z945 84),Z5330,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1973,Z6010,Z1973,Z1973⟩,⟨(R u121 Z2955 121),Z7198,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4795,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1186,Z5484,Z1186,Z1186⟩,⟨Z2183,Z6268,Z2183,Z2183⟩,⟨Z3353,(R Z7727 u88 88),Z3353,Z3353⟩⟩,⟨⟨Z546,(R Z4934 u120 120),Z546,Z546⟩,⟨Z1464,(R (R Z5745 u115 115) u124 124),Z1464,Z1464⟩,⟨Z2346,Z6610,Z2346,Z2346⟩,Z3595⟩,⟨⟨(R Z703 u94 94),Z5199,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1790 u36 36),(R Z5832 u120 120),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2629,(R Z6835 u88 88),Z2629,Z2629⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3876,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z797,Z5231,Z797,Z797⟩,⟨(R u100 Z1859 100),(R (R Z5858 u114 114) u124 124),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2764,Z6889,Z2764,Z2764⟩⟩,⟨⟨Z289,(R (R Z4617 u63 63) u127 127),Z289,Z289⟩,⟨Z1058,(R Z5384 u114 114),Z1058,Z1058⟩,⟨(R u71 Z2018 71),Z6052,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),Z7284,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z456,Z4855,Z456,Z456⟩,⟨(R u121 Z1279 121),(R (R Z5541 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2233,Z6384,Z2233,Z2233⟩,Z3430⟩,⟨⟨Z583,Z4972,Z583,Z583⟩,⟨(R Z1579 u63 63),Z5770,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2432,Z6692,Z2432,Z2432⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4046 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z847 65),Z5281,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1902,(R Z5911 u88 88),Z1902,Z1902⟩,⟨(R (R (R Z2872 u115 115) u120 120) u127 127),Z6913,(R (R (R Z2872 u115 115) u120 120) u127 127),(R (R (R Z2872 u115 115) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4730 u63 63) u124 124) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1088,(R (R (R Z5407 u63 63) u114 114) u127 127),Z1088,Z1088⟩,⟨(R u100 Z2067 100),Z6120,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u62 Z3190 62),(R Z7513 u88 88),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z484,(R (R Z4875 u63 63) u127 127),Z484,Z484⟩,⟨(R u28 Z1346 28),(R Z5577 u115 115),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2254,Z6448,Z2254,Z2254⟩,Z3503⟩,⟨⟨Z625,Z5017,Z625,Z625⟩,⟨(R u65 Z1692 65),(R (R (R Z5787 u63 63) u120 120) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2484,Z6731,Z2484,Z2484⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4234 u115 115),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z902 84),(R (R Z5309 u63 63) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1937,Z5976,Z1937,Z1937⟩,⟨(R u57 Z2943 57),Z7049,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4777,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),(R Z5462 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),(R Z6192 u88 88),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3320,Z7627,Z3320,Z3320⟩⟩,⟨⟨Z517,(R Z4899 u124 124),Z517,Z517⟩,⟨Z1393,(R (R Z5716 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2313,(R Z6512 u88 88),Z2313,Z2313⟩,Z3566⟩,⟨⟨(R Z677 u46 46),(R (R Z5044 u114 114) u120 120),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u100 Z1740 100),(R (R Z5813 u63 63) u127 127),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u57 Z2512 57),Z6767,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3784⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R (R Z4366 u63 63) u127 127),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5335 u115 115),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1977,Z6020,Z1977,Z1977⟩,⟨(R u121 Z2959 121),Z7212,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4803,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1205 u20 20),Z5490,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2188,Z6292,Z2188,Z2188⟩,⟨Z3373,Z7779,Z3373,Z3373⟩⟩,⟨⟨Z553,Z4938,Z553,Z553⟩,⟨Z1484,(R (R Z5749 u63 63) u127 127),Z1484,Z1484⟩,⟨(R u126 Z2382 126),Z6620,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3611⟩,⟨⟨(R u7 Z713 7),Z5204,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1796 100),(R (R (R Z5836 u63 63) u120 120) u127 127),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2633,Z6866,Z2633,Z2633⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z802,Z5264,Z802,Z802⟩,⟨(R u116 (R u100 Z1863 100) 116),(R (R (R (R Z5862 u63 63) u114 114) u124 124) u127 127),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨Z2770,Z6894,Z2770,Z2770⟩⟩,⟨⟨Z293,Z4633,Z293,Z293⟩,⟨(R Z1070 u69 69),(R Z5388 u124 124),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2023 71),(R Z6060 u88 88),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3060 121),Z7329,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z469,Z4859,Z469,Z469⟩,⟨(R u28 Z1299 28),(R Z5549 u124 124),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2237,Z6404,Z2237,Z2237⟩,Z3447⟩,⟨⟨Z594,(R Z4976 u120 120),Z594,Z594⟩,⟨(R (R Z1605 u79 79) u127 127),(R (R Z5774 u114 114) u115 115),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6708,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4086,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z854 65),(R Z5290 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1909,Z5942,Z1909,Z1909⟩,⟨(R (R (R Z2876 u115 115) u120 120) u127 127),Z6955,(R (R (R Z2876 u115 115) u120 120) u127 127),(R (R (R Z2876 u115 115) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z316 7),Z4737,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1109,(R (R (R Z5411 u63 63) u115 115) u127 127),Z1109,Z1109⟩,⟨Z2083,Z6144,Z2083,Z2083⟩,⟨(R u126 Z3198 126),Z7565,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z488,(R Z4883 u114 114),Z488,Z488⟩,⟨Z1378,(R Z5581 u120 120),Z1378,Z1378⟩,⟨Z2269,Z6468,Z2269,Z2269⟩,Z3519⟩,⟨⟨Z644,Z5022,Z644,Z644⟩,⟨(R u65 Z1700 65),(R Z5796 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2493,Z6748,Z2493,Z2493⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4251 u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z917,Z5313,Z917,Z917⟩,⟨Z1951,Z5984,Z1951,Z1951⟩,⟨(R u57 Z2947 57),Z7144,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4782 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),(R Z5467 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2159 u46 46),Z6218,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3324,(R Z7639 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z523,(R (R (R Z4903 u63 63) u124 124) u127 127),Z523,Z523⟩,⟨(R u28 Z1410 28),(R Z5726 u114 114),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2325,(R Z6518 u88 88),Z2325,Z2325⟩,Z3581⟩,⟨⟨Z682,(R Z5052 u124 124),Z682,Z682⟩,⟨(R u100 Z1753 100),(R Z5818 u115 115),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2556 u114 114) u115 115),Z6789,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4418 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,Z5366,Z1023,Z1023⟩,⟨(R u7 Z1987 7),Z6030,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2963 121),Z7224,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4812 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),(R (R Z5496 u114 114) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,Z6348,Z2198,Z2198⟩,⟨Z3382,Z7809,Z3382,Z3382⟩⟩,⟨⟨(R u28 Z558 28),Z4945,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1496 u94 94),Z5753,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u126 Z2390 126),Z6636,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3642⟩,⟨⟨(R u7 Z720 7),Z5213,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R (R Z5842 u63 63) u114 114) u127 127),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2719,Z6871,Z2719,Z2719⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33519 ok33519)
