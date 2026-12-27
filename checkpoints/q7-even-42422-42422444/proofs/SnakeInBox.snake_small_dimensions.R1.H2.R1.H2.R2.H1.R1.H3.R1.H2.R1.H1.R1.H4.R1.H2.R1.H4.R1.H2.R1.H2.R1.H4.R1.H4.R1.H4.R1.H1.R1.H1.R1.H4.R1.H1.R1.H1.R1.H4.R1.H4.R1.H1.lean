import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s36200 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293511) (lf 828755799856988180) (lf 90117)) (node (lf 11476983971) (lf 1035951066443415563) (lf 11476983971) (lf 11476983971)) (node (lf 46734412161093) (lf 8412697181293080428596) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772442819) (lf 9150611997831264501844) (lf 15772442819) (lf 15772442819))) (node (node (lf 684626317392527492) (lf 3342703) (lf 972888580253368342) (lf 684626317392527492)) (node (lf 58827831894059) (lf 7527136356769936703512) (lf 58827831894059) (lf 58827831894059)) (node (lf 1495239061920104516) (lf 1053942375477067830) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1071986469458690218) (lf 1103478675661520916) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10134659219) (lf 94567060389932) (lf 972886382572257322) (lf 10134659219)) (node (lf 132503030849709) (lf 9150404810258172526636) (lf 132503030849709) (lf 132503030849709)) (node (lf 1080987069898670284) (lf 1053965465221333050) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1859795) (lf 7453151213295266594824) (lf 1859795) (lf 1859795))) (node (node (lf 119309428007061) (lf 125351036928011) (lf 119309428007061) (lf 119309428007061)) (node (lf 12416639129) (lf 8043600170231632674868) (lf 12416639129) (lf 12416639129)) (node (lf 122610245066955) (lf 9150666030031676768320) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162383) (lf 8191246156226359771144) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597575) (lf 3490125) (lf 7305793440084505690132) (lf 1597575)) (node (lf 11611185315) (lf 1080992562489983082) (lf 11611185315) (lf 11611185315)) (node (lf 1026937276495052932) (lf 8855491096656953032756) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9003074083391570215076) (lf 1117019159478976598) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112711552868493) (lf 3449251) (lf 7305676355290286866468) (lf 112711552868493)) (node (lf 3020251173) (lf 7822338305145354944536) (lf 3020251173) (lf 3020251173)) (node (lf 130306155323533) (lf 918839882200645690) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856929895) (lf 1103478676869480486) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10182981044251920580612) (lf 819754091852234763) (lf 8191291214212866113584) (lf 10182981044251920580612)) (node (lf 3959857203) (lf 864785692227010604) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 1008911876090298432) (lf 14698569875) (lf 14698569875)) (node (lf 16712130791) (lf 8781325793804024987656) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220749) (lf 1053947873035026443) (lf 1220749) (lf 1220749)) (node (lf 3959775259) (lf 1053941275965210676) (lf 3959775259) (lf 3959775259)) (node (lf 1810645) (lf 119852807929928) (lf 1810645) (lf 1810645)) (node (lf 3424537) (lf 7231790286609372577804) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 7674584207470803320854) (lf 2483200005)) (node (lf 56628540137507) (lf 9150359763266782461976) (lf 56628540137507) (lf 56628540137507)) (node (lf 1035941177349128326) (lf 7527136373262611120182) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143526567) (lf 9150612004428334268512) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695883) (lf 128651921014795) (lf 972870989140803622) (lf 1695883)) (node (lf 1062946280693907596) (lf 8412724187497681911832) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449731147) (lf 126450682888250) (lf 7449731147) (lf 7449731147)) (node (lf 16040943847) (lf 134704134553680) (lf 16040943847) (lf 16040943847))) (node (node (lf 30238247673875) (lf 1026919677798285323) (lf 936859785516154954) (lf 30238247673875)) (node (lf 101716973625493) (lf 1080958476085690412) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406036) (lf 8043735284817523802176) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16376496348) (lf 972868788104249352) (lf 16376496348) (lf 16376496348))) (node (node (lf 10671579287) (lf 128651921014856) (lf 10671579287) (lf 10671579287)) (node (lf 106115691372703) (lf 98961818452020) (lf 106115691372703) (lf 106115691372703)) (node (lf 1008928926708908190) (lf 1080990361923141704) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309863) (lf 7305658327697637818380) (lf 3309863) (lf 3309863)))) (node (node (node (lf 319495) (lf 3424613) (lf 909828289865531414) (lf 319495)) (node (lf 12416589991) (lf 819738699897421848) (lf 12416589991) (lf 12416589991)) (node (lf 120410282221763) (lf 1080963973643829302) (lf 120410282221763) (lf 120410282221763)) (node (lf 136355549855972) (lf 134702523547656) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1187981) (lf 1080947482513244184) (lf 7453376409769309945894) (lf 1187981)) (node (lf 12819243183) (lf 810742496698466348) (lf 12819243183) (lf 12819243183)) (node (lf 62127843434569) (lf 1053958868151468090) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175177905) (lf 6493884492663606050824) (lf 16175177905) (lf 16175177905))) (node (node (lf 13745439023113) (lf 1035927978913873974) (lf 8781541999571487998020) (lf 13745439023113)) (node (lf 105015642742935) (lf 8486484153190006341676) (lf 105015642742935) (lf 105015642742935)) (node (lf 136904298930329) (lf 8486484164185122619456) (lf 136904298930329) (lf 136904298930329)) (node (lf 3318163) (lf 909828288926007304) (lf 3318163) (lf 3318163))) (node (node (lf 1843345) (lf 116554004594699) (lf 1843345) (lf 1843345)) (node (lf 4765294659) (lf 9150503893848021368884) (lf 4765294659) (lf 4765294659)) (node (lf 15101272273) (lf 8412724216084984234060) (lf 15101272273) (lf 15101272273)) (node (lf 3506487) (lf 7674737324360576057356) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 286731) (lf 3457353) (lf 7674638249566820237332) (lf 286731)) (node (lf 15235113123) (lf 1117015860944044043) (lf 15235113123) (lf 15235113123)) (node (lf 97926090784102505085681668) (lf 9150566944242804670516) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 195719848542276) (lf 9150666041026793046100) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 352267) (lf 3457393) (lf 828753601236353050) (lf 352267)) (node (lf 90068884532267569981440010) (lf 8412580072309605793816) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724082885) (lf 8855419040162426601526) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177963) (lf 1103472078725873686) (lf 16175177963) (lf 16175177963))) (node (node (lf 12013723795) (lf 1008900880973791243) (lf 936849889374634032) (lf 12013723795)) (node (lf 11879686289) (lf 954857684640153644) (lf 11879686289) (lf 11879686289)) (node (lf 1080987069898670224) (lf 1053967664244621370) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2040053) (lf 5682272789415183171592) (lf 2040053) (lf 2040053))) (node (node (lf 1269787) (lf 131950724382778) (lf 1269787) (lf 1269787)) (node (lf 106115288703129) (lf 8633895980591412068404) (lf 106115288703129) (lf 106115288703129)) (node (lf 999920078253867162) (lf 1026932871938015304) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293455) (lf 972891877848776712) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335443) (lf 3293521) (lf 7674737328758622568468) (lf 1335443)) (node (lf 125906229436579) (lf 6715389545532692463640) (lf 125906229436579) (lf 125906229436579)) (node (lf 47833655337027) (lf 100060390441014) (lf 47833655337027) (lf 47833655337027)) (node (lf 61029808136231) (lf 8486511200076538052698) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7527046280383705464964) (lf 3187075) (lf 936849888569327652) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 8855355973274968883224) (lf 26941055082509) (lf 26941055082509)) (node (lf 8117504253868195217548) (lf 1008911876090232890) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 61030076833839) (lf 1103496269055787046) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14295408787) (lf 864790088797028363) (lf 118760007991358) (lf 14295408787)) (node (lf 12148170915) (lf 8486367059599694495788) (lf 12148170915) (lf 12148170915)) (node (lf 186922681647124) (lf 1080969471201968192) (lf 186922681647124) (lf 186922681647124)) (node (lf 16577781943) (lf 972862191034384392) (lf 16577781943) (lf 16577781943))) (node (node (lf 120956615032972) (lf 112155286896651) (lf 120956615032972) (lf 120956615032972)) (node (lf 532539) (lf 7527136372163099492404) (lf 532539) (lf 532539)) (node (lf 53332690001999) (lf 1035947767908483144) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244315) (lf 972858892767887372) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10000343173) (lf 3490139) (lf 7305658333195195957270) (lf 10000343173)) (node (lf 10847144912192639614982) (lf 810731500642664472) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120437257) (lf 8265006136212335362102) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805189808295) (lf 9150621013826612281444) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433759) (lf 810731505138958360) (lf 882806693175001126) (lf 1433759)) (node (lf 3288719403) (lf 8855464059666025971736) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 954875276826345530) (lf 14027448523) (lf 14027448523)) (node (lf 16040911023) (lf 1103496271069052996) (lf 16040911023) (lf 16040911023))) (node (node (lf 47832447000599) (lf 1053941277911760948) (lf 1071971072872398928) (lf 47832447000599)) (node (lf 1098979476296204436) (lf 9150503889449974857772) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 52232641470487) (lf 8634031095177303195712) (lf 52232641470487) (lf 52232641470487)) (node (lf 16040845503) (lf 7305676339897124077576) (lf 16040845503) (lf 16040845503))) (node (node (lf 14966579351) (lf 136348502523976) (lf 14966579351) (lf 14966579351)) (node (lf 12819292335) (lf 1035926877187407924) (lf 12819292335) (lf 12819292335)) (node (lf 23623114846) (lf 954875276960628812) (lf 23623114846) (lf 23623114846)) (node (lf 3244331) (lf 828759097855049740) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1368199) (lf 3408231) (lf 1071957876451164182) (lf 1368199)) (node (lf 1368201) (lf 83567716024344) (lf 1368201) (lf 1368201)) (node (lf 129207314800843) (lf 8486421108292781178934) (lf 129207314800843) (lf 129207314800843)) (node (lf 1630363545429098538) (lf 1103492968507588616) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 11879456905) (lf 819749699241558060) (lf 972891879862042662) (lf 11879456905)) (node (lf 16040452267) (lf 8486313016404165951532) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192777) (lf 123151745466426) (lf 62128917192777) (lf 62128917192777)) (node (lf 974931) (lf 7453115184498247565320) (lf 974931) (lf 974931))) (node (node (lf 153933305774088) (lf 4832313355) (lf 1071975471724216388) (lf 153933305774088)) (node (lf 9076653869361651925158) (lf 8634103141776224976940) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136354006204568) (lf 8486511185782886891584) (lf 136354006204568) (lf 136354006204568)) (node (lf 3547567) (lf 1071957875511640072) (lf 3547567) (lf 3547567))) (node (node (lf 15101075601) (lf 1117009264881107028) (lf 15101075601) (lf 15101075601)) (node (lf 13356277955) (lf 8486457135990288580660) (lf 13356277955) (lf 13356277955)) (node (lf 7181475939) (lf 9150611993433217990732) (lf 7181475939) (lf 7181475939)) (node (lf 3244351) (lf 7231799298206673846292) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 909828289731313684) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 1080989263955099748) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182403) (lf 8855446060660679245876) (lf 125908377182403) (lf 125908377182403)) (node (lf 195719848296484) (lf 1117012562409111638) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1400971) (lf 3391859) (lf 909828290133966874) (lf 1400971)) (node (lf 8633859947400709554314) (lf 9150449835259330035736) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121509793849541) (lf 8486529194683838267446) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175177957) (lf 1103473179177041956) (lf 16175177957) (lf 16175177957))) (node (node (lf 7748434236364146507923) (lf 1035922479140667403) (lf 972881984928333872) (lf 7748434236364146507923)) (node (lf 132503030833297) (lf 1026915279751823404) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107603027) (lf 1117019159478976570) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 6493929528659879837704) (lf 2023543) (lf 2023543))) (node (node (lf 85232590957989897410068490) (lf 105557948629003) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136901614280857) (lf 98960878813236) (lf 136901614280857) (lf 136901614280857)) (node (lf 15101305051) (lf 116554004594760) (lf 15101305051) (lf 15101305051)) (node (lf 3227925) (lf 5534689831825006821388) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1089541) (lf 3424597) (lf 972891878654083092) (lf 1089541)) (node (lf 12148056197) (lf 7527046284777389129752) (lf 12148056197) (lf 12148056197)) (node (lf 98530627489893313900199942) (lf 981884780365168694) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13208400238163494748198) (lf 8855464095949909688410) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 81605370723245044590002182) (lf 83571943604235) (lf 7305793448880598712356) (lf 81605370723245044590002182)) (node (lf 130304007577771) (lf 8634031073187070640152) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898083468) (lf 1080969471201902650) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13503516619794991923246) (lf 134702523875376) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 99516071190661) (lf 918833285130780683) (lf 118760410644548) (lf 99516071190661)) (node (lf 819754100241744018) (lf 918828887084433452) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 119311307530437) (lf 8043699256020504772672) (lf 119311307530437) (lf 119311307530437)) (node (lf 25233924214) (lf 7674584199774221926408) (lf 25233924214) (lf 25233924214))) (node (node (lf 6375596059) (lf 9060401224) (lf 6375596059) (lf 6375596059)) (node (lf 532525) (lf 8265006135112823734324) (lf 532525) (lf 532525)) (node (lf 12913153249393756454942) (lf 1026943867054456904) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178789) (lf 7231799293808627335180) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074117765) (lf 3375457) (lf 7305676347593705472022) (lf 11074117765)) (node (lf 15503515811) (lf 8043591147639215128600) (lf 15503515811) (lf 15503515811)) (node (lf 1663051) (lf 8855301946572114755638) (lf 1663051) (lf 1663051)) (node (lf 1892581) (lf 9150666050922397696102) (lf 1892581) (lf 1892581))) (node (node (lf 1187857) (lf 83571943997464) (lf 118759605190694) (lf 1187857)) (node (lf 3154468903) (lf 9150638986443679940632) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 1026932871938015290) (lf 13893198023) (lf 13893198023)) (node (lf 202317723713616) (lf 134704671572042) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 84023517546408279781031942) (lf 1116991672695062580) (lf 7305793463174249873470) (lf 84023517546408279781031942)) (node (lf 65424633159703) (lf 8855392013067104190508) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 1008911876090413120) (lf 65426780905495) (lf 65426780905495)) (node (lf 15973728446) (lf 7305703361494888349704) (lf 15973728446) (lf 15973728446))) (node (node (lf 1843359) (lf 1026932874287022156) (lf 1843359) (lf 1843359)) (node (lf 4362592305) (lf 7822338320538517733428) (lf 4362592305) (lf 4362592305)) (node (lf 123710025212113) (lf 9150539935839179931724) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211569) (lf 909828289194442764) (lf 3211569) (lf 3211569)))) (node (node (node (lf 40133852274697) (lf 3441003) (lf 7453367393773962166294) (lf 40133852274697)) (node (lf 1515685) (lf 981868287690752024) (lf 1515685) (lf 1515685)) (node (lf 8634058124478226456714) (lf 954863182332723254) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407546245323) (lf 1103512759717183496) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 14027202705) (lf 864785690750451723) (lf 882806693443436586) (lf 14027202705)) (node (lf 1450033) (lf 819749694074175532) (lf 1450033) (lf 1450033)) (node (lf 101553901283135817486237712) (lf 131948912230458) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1666396739890462770) (lf 5534689829625983565832) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12416393367) (lf 116553870163979) (lf 972891882009526342) (lf 12416393367)) (node (lf 9076653868811560468630) (lf 9150638997438796218412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909840411) (lf 8634103152771341254720) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293449) (lf 7453367386077380771848) (lf 3293449) (lf 3293449))) (node (node (lf 2885984291) (lf 126452897726550) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 981883680853770292) (lf 13624729795) (lf 13624729795)) (node (lf 7181459523) (lf 1035944469373567060) (lf 7181459523) (lf 7181459523)) (node (lf 3547567) (lf 7305604288900155785236) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3375437) (lf 1071957876316946452) (lf 1335429)) (node (lf 10773348927599370608674) (lf 1080990363466727526) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 125908377182341) (lf 8855464075059188760628) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676933) (lf 1053967664244621398) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887797105876965343236) (lf 3252619) (lf 6272640672762163413028) (lf 9887797105876965343236)) (node (lf 1417261) (lf 1026904284635660312) (lf 1417261) (lf 1417261)) (node (lf 121510062301381) (lf 9150620988537844842550) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676909) (lf 1103496268921569316) (lf 15906676909) (lf 15906676909))) (node (node (lf 29138736029701) (lf 1116987274648551468) (lf 7674737344151785357360) (lf 29138736029701)) (node (lf 132504104607889) (lf 1116987273641410604) (lf 132504104607889) (lf 132504104607889)) (node (lf 14698586323) (lf 918839882200711232) (lf 14698586323) (lf 14698586323)) (node (lf 7986798679) (lf 7453160220494521352200) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269909) (lf 105562176667712) (lf 1269909) (lf 1269909)) (node (lf 16711622809) (lf 981883680853540916) (lf 16711622809) (lf 16711622809)) (node (lf 15101305045) (lf 1035944469373550664) (lf 15101305045) (lf 15101305045)) (node (lf 3227927) (lf 6272559594774731063308) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630585349) (lf 3359063) (lf 7305604289999667413014) (lf 4630585349)) (node (lf 125906229502117) (lf 8412490000317058220056) (lf 125906229502117) (lf 125906229502117)) (node (lf 113263053914246) (lf 1053942375476838454) (lf 113263053914246) (lf 113263053914246)) (node (lf 16040911015) (lf 9150666044325327929434) (lf 16040911015) (lf 16040911015))) (node (node (lf 1433745) (lf 9060401163) (lf 972886382169604132) (lf 1433745)) (node (lf 130304007577741) (lf 1026904284635775000) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376005711) (lf 5771952186) (lf 6376005711) (lf 6376005711)) (node (lf 132507192090799) (lf 134704671359024) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14295670933) (lf 981883680853491723) (lf 936857586492899398) (lf 14295670933)) (node (lf 3557072917) (lf 1008900880974020652) (lf 3557072917) (lf 3557072917)) (node (lf 121510599237781) (lf 8633995066380284166208) (lf 121510599237781) (lf 121510599237781)) (node (lf 1121531563521802424) (lf 828753600028393480) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1302683) (lf 125353386082376) (lf 1302683) (lf 1302683)) (node (lf 35738356211743) (lf 8855301945472603127860) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101321423) (lf 1053967664244621384) (lf 15101321423) (lf 15101321423)) (node (lf 3162407) (lf 972859992279531532) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221798021) (lf 3490145) (lf 972874286601994262) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 8633886957998994522136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385855918090) (lf 100061330079798) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16712081637) (lf 1103464381204840456) (lf 16712081637) (lf 16712081637))) (node (node (lf 3288473609) (lf 1008889888475185176) (lf 972881984257245222) (lf 3288473609)) (node (lf 7449468967) (lf 7084360466799689891884) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 116554004594746) (lf 16040714439) (lf 16040714439)) (node (lf 132507192107185) (lf 5534653800828964536328) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 819738705199775878) (lf 100064618414134) (lf 7453376426261984362564) (lf 819738705199775878)) (node (lf 105015777091735) (lf 1053936877918928940) (lf 105015777091735) (lf 105015777091735)) (node (lf 12618104422856248573974) (lf 1080969471202082880) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3195139) (lf 8191147077034557440008) (lf 3195139) (lf 3195139))) (node (node (lf 1253521) (lf 1080976069815566412) (lf 1253521) (lf 1253521)) (node (lf 12953575601) (lf 8412634130898297126964) (lf 12953575601) (lf 12953575601)) (node (lf 15101321425) (lf 8265123241897275113548) (lf 15101321425) (lf 15101321425)) (node (lf 3522869) (lf 1071957875780075532) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9740205143286557491204) (lf 3244399) (lf 7453376400973216923670) (lf 9740205143286557491204)) (node (lf 1515657) (lf 1053925882802421784) (lf 1515657) (lf 1515657)) (node (lf 44535388921925) (lf 8855392018564662329398) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411962027) (lf 1103478675124649996) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 3422724115) (lf 918828891312324652) (lf 1071957877793341482) (lf 3422724115)) (node (lf 11216124826914795126800) (lf 819749695953223724) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132505178595533) (lf 1080983764853276730) (lf 132505178595533) (lf 132505178595533)) (node (lf 2007219) (lf 6493920521460625080328) (lf 2007219) (lf 2007219))) (node (node (lf 10268876937) (lf 119852807700491) (lf 1071975471858434118) (lf 10268876937)) (node (lf 136901614297269) (lf 819754093060210740) (lf 136901614297269) (lf 136901614297269)) (node (lf 1558297154224209946) (lf 8855473088855513284672) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244301) (lf 8781532959386884407304) (lf 3244301) (lf 3244301))) (node (node (lf 6644097059) (lf 1035947767908483083) (lf 6644097059) (lf 6644097059)) (node (lf 15235375299) (lf 1053941275965440052) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 9150566961834990714964) (lf 15369789603) (lf 15369789603)) (node (lf 3162439) (lf 828753600833699860) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 828759098391920660) (lf 155653)) (node (lf 12013854883) (lf 1053965467167572064) (lf 12013854883) (lf 12013854883)) (node (lf 55530505183301) (lf 8486484157588052852788) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772442787) (lf 8634112170965712289876) (lf 15772442787) (lf 15772442787))) (node (node (lf 1138699) (lf 3375473) (lf 972891878788300822) (lf 1138699)) (node (lf 90067113590792198824411146) (lf 7822284261949826400280) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1495239061920104460) (lf 1080963973643943990) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1071986469458493610) (lf 134702523645972) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 12013707411) (lf 94563771711499) (lf 882806693846089776) (lf 12013707411)) (node (lf 16174686383) (lf 864785690750566444) (lf 16174686383) (lf 16174686383)) (node (lf 1008921229322190992) (lf 1080987063388209210) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1859763) (lf 7674512142180183867400) (lf 1859763) (lf 1859763))) (node (node (lf 14563877001) (lf 126450682773515) (lf 14563877001) (lf 14563877001)) (node (lf 16711622839) (lf 8264961099116549947444) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066907) (lf 954875276826345544) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211535) (lf 8781541966586139164680) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204363) (lf 3178833) (lf 7674728321559367811092) (lf 1204363)) (node (lf 12148056227) (lf 1080992560946429963) (lf 12148056227) (lf 12148056227)) (node (lf 8412670172895966150788) (lf 9150639001836842729524) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 1117021358502264918) (lf 1892455) (lf 1892455))) (node (node (lf 11610988677) (lf 3473785) (lf 972870989006585892) (lf 11610988677)) (node (lf 24741897609229) (lf 8265060162915189489688) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793800333) (lf 954868679756480570) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856929839) (lf 134702523793446) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10182981059645083369476) (lf 819754097556504628) (lf 1071975470382039088) (lf 10182981059645083369476)) (node (lf 3959873587) (lf 8043645201829859950636) (lf 3959873587) (lf 3959873587)) (node (lf 981901281160872082) (lf 1026926274868215872) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 16712130743) (lf 828747002958528520) (lf 16712130743) (lf 16712130743))) (node (node (lf 1810581) (lf 1116998269764829248) (lf 1810581) (lf 1810581)) (node (lf 34638576050203) (lf 1080962874132086836) (lf 34638576050203) (lf 34638576050203)) (node (lf 1810637) (lf 128649974693960) (lf 1810637) (lf 1810637)) (node (lf 3490073) (lf 7305577262904345001996) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 972867689532129302) (lf 4630683653)) (node (lf 56628540203047) (lf 6715425574329711493144) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453701) (lf 7822284278442500816950) (lf 44535120453701) (lf 44535120453701)) (node (lf 127008828350631) (lf 9150639026026098540640) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302663) (lf 136348502523915) (lf 828759099599880230) (lf 1302663)) (node (lf 1062944631225090188) (lf 8855446045267516456984) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6375989319) (lf 128649974579258) (lf 6375989319) (lf 6375989319)) (node (lf 16040943823) (lf 16443441336) (lf 16040943823) (lf 16040943823))) (node (node (lf 47830433718291) (lf 1026919680415924276) (lf 999910180299456586) (lf 47830433718291)) (node (lf 1098979476296319140) (lf 1116987273641525292) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9002984002601856041108) (lf 8265096213702441074752) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577847519) (lf 6494019600652427411464) (lf 16577847519) (lf 16577847519))) (node (node (lf 12819095707) (lf 128652189450312) (lf 12819095707) (lf 12819095707)) (node (lf 12953575607) (lf 981883680853655604) (lf 12953575607) (lf 12953575607)) (node (lf 1843297) (lf 1117019159478976584) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 828755799320117260) (lf 3326247) (lf 3326247)))) (node (node (node (lf 581639) (lf 3457381) (lf 936849887629803542) (lf 581639)) (node (lf 1450151) (lf 7822239225953552613400) (lf 1450151) (lf 1450151)) (node (lf 129206375243971) (lf 1116992771199664182) (lf 129206375243971) (lf 129206375243971)) (node (lf 1925227) (lf 1103486371437723656) (lf 1925227) (lf 1925227))) (node (node (lf 11879456909) (lf 1116976279532273688) (lf 7674737338654227218470) (lf 11879456909)) (node (lf 16040468655) (lf 8043591158634331406380) (lf 16040468655) (lf 16040468655)) (node (lf 53331750395977) (lf 1080980466318344250) (lf 53331750395977) (lf 53331750395977)) (node (lf 16174948529) (lf 828739306377019400) (lf 16174948529) (lf 16174948529))) (node (node (lf 153933305790484) (lf 1080963975187660854) (lf 972891881875308612) (lf 153933305790484)) (node (lf 135802505322663) (lf 8855419034664868462636) (lf 135802505322663) (lf 135802505322663)) (node (lf 136354476007636) (lf 8855419045659984740416) (lf 136354476007636) (lf 136354476007636)) (node (lf 3350935) (lf 936849886690279432) (lf 3350935) (lf 3350935))) (node (node (lf 1843393) (lf 1008922873824018516) (lf 1843393) (lf 1843393)) (node (lf 5033730115) (lf 8043735278220454035508) (lf 5033730115) (lf 5033730115)) (node (lf 1013431976714764496) (lf 9150593979034708475980) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522871) (lf 972886380558991372) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548875) (lf 3490121) (lf 855785094202769428) (lf 548875)) (node (lf 8338730055520019054755) (lf 1035953267681312868) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681079912863791333380) (lf 8412724202890844700724) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 195719848542244) (lf 1008926169741606998) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 614411) (lf 3482023) (lf 828755800259641370) (lf 614411)) (node (lf 129204361732267) (lf 8486367048604578218008) (lf 129204361732267) (lf 129204361732267)) (node (lf 121510062301387) (lf 9150566945342316298294) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906726117) (lf 134702523662358) (lf 15906726117) (lf 15906726117))) (node (node (lf 14161207443) (lf 1008900883859898412) (lf 118759605272624) (lf 14161207443)) (node (lf 16174686381) (lf 94563771826220) (lf 16174686381) (lf 16174686381)) (node (lf 1080987069898653840) (lf 1080989262411497530) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2007269) (lf 6051207670890045292552) (lf 2007269) (lf 2007269))) (node (node (lf 50031738740763) (lf 136347495383051) (lf 50031738740763) (lf 50031738740763)) (node (lf 136902151184565) (lf 8855256909476329340980) (lf 136902151184565) (lf 136902151184565)) (node (lf 999920078253801626) (lf 1035940071326974024) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326223) (lf 8191291192222633558024) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597587) (lf 3342673) (lf 972886381095862292) (lf 1597587)) (node (lf 12148121765) (lf 774702702684110872) (lf 12148121765) (lf 12148121765)) (node (lf 56629748359235) (lf 918834384642457654) (lf 56629748359235) (lf 56629748359235)) (node (lf 65427854647335) (lf 8855446081551400173658) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 253969) (lf 3219847) (lf 118759605174308) (lf 253969)) (node (lf 3288702989) (lf 9150503878454858579992) (lf 3288702989) (lf 3288702989)) (node (lf 8707800064226900869260) (lf 1026926274868150330) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110620845065368920025317422) (lf 134704671277094) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117110136283283) (lf 98965106786356) (lf 891820490707484740) (lf 117110136283283)) (node (lf 12148170899) (lf 8633941012189639344172) (lf 12148170899) (lf 12148170899)) (node (lf 1531270608053633044) (lf 1116998268757803072) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2039929) (lf 6272631650169745866760) (lf 2039929) (lf 2039929))) (node (node (lf 1302559) (lf 112159514787912) (lf 1302559) (lf 1302559)) (node (lf 483381) (lf 7822284277342989189172) (lf 483381) (lf 483381)) (node (lf 53332690001951) (lf 1053962166686400584) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277083) (lf 8191020978444014092300) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074084997) (lf 3162463) (lf 7674593214670058078230) (lf 11074084997)) (node (lf 10847144912193109417990) (lf 7527082313574408159256) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1477224663142154308) (lf 8412580088802280210486) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 9076870067985174806694) (lf 8855491123045232099428) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695903) (lf 819738704125280280) (lf 891813892429758502) (lf 1695903)) (node (lf 3288719399) (lf 9150611964845915668504) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 112155958018106) (lf 14027448519) (lf 14027448519)) (node (lf 8855513644349823500462) (lf 134704671522884) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 47832447049751) (lf 1053941275965161483) (lf 122060287705182) (lf 47832447049751)) (node (lf 1499191) (lf 954857684774584364) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 8855392024062220468288) (lf 47834326425623) (lf 47834326425623)) (node (lf 16510730462) (lf 972870987127537672) (lf 16510730462) (lf 16510730462))) (node (node (lf 14966841503) (lf 112159246434380) (lf 14966841503) (lf 14966841503)) (node (lf 12819292319) (lf 1053941275965325364) (lf 12819292319) (lf 12819292319)) (node (lf 193520556818512) (lf 8265096220299510841420) (lf 193520556818512) (lf 193520556818512)) (node (lf 3260715) (lf 972874285930905612) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1630343) (lf 3457383) (lf 7305766419586253045782) (lf 1630343)) (node (lf 12416589989) (lf 918817891968040984) (lf 12416589989) (lf 12416589989)) (node (lf 129207314768067) (lf 8633995060882726027318) (lf 129207314768067) (lf 129207314768067)) (node (lf 1630363545428901930) (lf 1103496267042521096) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 14026940553) (lf 819749699509993516) (lf 8191291208715307974694) (lf 14026940553)) (node (lf 12819226791) (lf 8633886968994110799916) (lf 12819226791) (lf 12819226791)) (node (lf 53331750363153) (lf 125351037157434) (lf 53331750363153) (lf 53331750363153)) (node (lf 811091) (lf 7674476113383164837896) (lf 811091) (lf 811091))) (node (node (lf 10268893333) (lf 9328721978) (lf 7674755370644922777670) (lf 10268893333)) (node (lf 9076653869361651925142) (lf 9150611975841031946284) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136354476007576) (lf 8634085138372831739968) (lf 136354476007576) (lf 136354476007576)) (node (lf 3178761) (lf 7305766411889671651336) (lf 3178761) (lf 3178761))) (node (node (lf 1008911880251703440) (lf 119855827861590) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 13624713411) (lf 8634031088580233429044) (lf 13624713411) (lf 13624713411)) (node (lf 6778806339) (lf 9150639015030982262860) (lf 6778806339) (lf 6778806339)) (node (lf 3309887) (lf 7305586274501646270484) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1106053) (lf 3260747) (lf 936849887495585812) (lf 1106053)) (node (lf 55528357404677) (lf 1080989262411497483) (lf 55528357404677) (lf 55528357404677)) (node (lf 125908377247941) (lf 9150593965840568942644) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676963) (lf 1026943867054456918) (lf 15906676963) (lf 15906676963))) (node (node (lf 1663115) (lf 3424627) (lf 936849887898239002) (lf 1663115)) (node (lf 1053937981860438154) (lf 918817891968155672) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 130305886871749) (lf 8634103147273783115830) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177933) (lf 1103478676735262756) (lf 16175177933) (lf 16175177933))) (node (node (lf 1220629) (lf 1035922481624170540) (lf 7305793455477668479024) (lf 1220629)) (node (lf 12953460881) (lf 1035922479140782124) (lf 12953460881) (lf 12953460881)) (node (lf 6107619411) (lf 1080992560946430010) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 828744803935240200) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698143899) (lf 918839882200645639) (lf 14698143899) (lf 14698143899)) (node (lf 12953526425) (lf 918833285130829876) (lf 12953526425) (lf 12953526425)) (node (lf 14832853205) (lf 981901273039798344) (lf 14832853205) (lf 14832853205)) (node (lf 3293461) (lf 5682263784414951669772) (lf 3293461) (lf 3293461)))) (node (node (node (lf 872488965) (lf 3473749) (lf 8191291198819703324692) (lf 872488965)) (node (lf 15369412773) (lf 7822194189957278826520) (lf 15369412773) (lf 15369412773)) (node (lf 98531217785703672605851654) (lf 1008906378532044854) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007367) (lf 9150612001129799385178) (lf 15504007367) (lf 15504007367))) (node (node (lf 1187979) (lf 100064618266635) (lf 7674728330355460833316) (lf 1187979)) (node (lf 95119232770189) (lf 8855392002071987912728) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 1116998268757737530) (lf 1695823) (lf 1695823)) (node (lf 132507192090855) (lf 1103489672657010736) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 117110136316053) (lf 954862082686615563) (lf 999906881764573252) (lf 117110136316053)) (node (lf 1482805) (lf 954857684640268332) (lf 1482805) (lf 1482805)) (node (lf 119311307530389) (lf 8265060184905422045248) (lf 119311307530389) (lf 119311307530389)) (node (lf 3080313) (lf 972867688592605192) (lf 3080313) (lf 3080313))) (node (node (lf 4228112407) (lf 9328836680) (lf 4228112407) (lf 4228112407)) (node (lf 434221) (lf 8412580087702768582708) (lf 434221) (lf 434221)) (node (lf 12913153249393488019486) (lf 1035951066443415624) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3195173) (lf 7305586270103599759372) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221601413) (lf 3408225) (lf 828759098526138390) (lf 13221601413)) (node (lf 12282355879) (lf 8264952076524132401176) (lf 12282355879) (lf 12282355879)) (node (lf 58829979623499) (lf 9150449851752004452406) (lf 58829979623499) (lf 58829979623499)) (node (lf 16712081639) (lf 9150666053121420951658) (lf 16712081639) (lf 16712081639))) (node (node (lf 1140957193) (lf 918817895927611416) (lf 999900283486847014) (lf 1140957193)) (node (lf 4228243499) (lf 9150666008041444212760) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 1053954470104891450) (lf 14966972619) (lf 14966972619)) (node (lf 202317723713584) (lf 134704671621200) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 100615582834835) (lf 1116991671687872523) (lf 972886383914434622) (lf 100615582834835)) (node (lf 11437512784544503578646) (lf 9150539918246993887276) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12618104422856248672326) (lf 1026926274868330560) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 135255903944894) (lf 7453277314084833198088) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 12953313433) (lf 1026932871938015243) (lf 12953313433) (lf 12953313433)) (node (lf 175926223028272) (lf 918833285802065972) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321437) (lf 981896874993303628) (lf 15101321437) (lf 15101321437)) (node (lf 3244337) (lf 936849886958714892) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9739988966106397196292) (lf 3457387) (lf 7674728322658879438870) (lf 9739988966106397196292)) (node (lf 1351817) (lf 1008889885857628184) (lf 1351817) (lf 1351817)) (node (lf 8634058123378647646346) (lf 8412670160794827784246) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407546245291) (lf 1103463281961631756) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1204243) (lf 94567060275244) (lf 891813892698193962) (lf 1204243)) (node (lf 62126769446957) (lf 7084369473998944649260) (lf 62126769446957) (lf 62126769446957)) (node (lf 101553901350691461298487312) (lf 136347495612474) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023669) (lf 5682263782215928414216) (lf 2023669) (lf 2023669))) (node (node (lf 14563877015) (lf 116557561364538) (lf 8191291226307494019142) (lf 14563877015)) (node (lf 106115288719541) (lf 9150666019036560490540) (lf 106115288719541) (lf 106115288719541)) (node (lf 50033349713947) (lf 8855464081656258527296) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326217) (lf 7674728314962298044424) (lf 3326217) (lf 3326217))) (node (node (lf 3422855203) (lf 126450683002891) (lf 3422855203) (lf 3422855203)) (node (lf 14161600707) (lf 1008905279020646452) (lf 14161600707) (lf 14161600707)) (node (lf 15504023779) (lf 1053958868151484500) (lf 15504023779) (lf 15504023779)) (node (lf 3195205) (lf 828752501322055700) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3391821) (lf 7305766418486741418004) (lf 1597573)) (node (lf 10773348923200854310916) (lf 1080990361923141643) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1026937276964839618) (lf 9150611980239078457396) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15906676901) (lf 1080989262411497558) (lf 15906676901) (lf 15906676901))) (node (node (lf 81000834017446539126980612) (lf 3375481) (lf 828753601907441700) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 1053925882802536472) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323589) (lf 8855491097756464660534) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906480301) (lf 134704671260708) (lf 15906480301) (lf 15906480301))) (node (node (lf 46730922074117) (lf 1116987273641295883) (lf 972886382974910512) (lf 46730922074117)) (node (lf 8855301943827497320592) (lf 864785691287486508) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14295916739) (lf 954868679756546112) (lf 14295916739) (lf 14295916739)) (node (lf 7986798647) (lf 7674521149379438624776) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269901) (lf 1026926274868150279) (lf 1269901) (lf 1269901)) (node (lf 9150449853405433594008) (lf 1008905279020417076) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15101305037) (lf 1053958868151468104) (lf 15101305037) (lf 15101305037)) (node (lf 3277079) (lf 6493920523659648335884) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409392645) (lf 3408215) (lf 6272631657866327261206) (lf 1409392645)) (node (lf 125906229436549) (lf 8486276976612030644248) (lf 125906229436549) (lf 125906229436549)) (node (lf 1035941177349128326) (lf 1080963973643714614) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781959) (lf 8486529217773582450784) (lf 16577781959) (lf 16577781959))) (node (node (lf 1695889) (lf 123154362793995) (lf 972891879727824932) (lf 1695889)) (node (lf 130303739076749) (lf 1116976278525362200) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747535) (lf 119852807815226) (lf 7449747535) (lf 7449747535)) (node (lf 16175194343) (lf 1103512762401538096) (lf 16175194343) (lf 16175194343))) (node (node (lf 117110136283269) (lf 981883684142137396) (lf 118760544862278) (lf 117110136283269)) (node (lf 1387137825643986964) (lf 1026915279751938092) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 119311307415701) (lf 8855355995265201438784) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007277) (lf 7231871349203642138632) (lf 2007277) (lf 2007277))) (node (node (lf 1302679) (lf 125353654517832) (lf 1302679) (lf 1302679)) (node (lf 34638576148527) (lf 9150449850652492824628) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101321375) (lf 1080989262411497544) (lf 15101321375) (lf 15101321375)) (node (lf 3211559) (lf 6272586616372495335436) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3514795) (lf 855785094336987158) (lf 1105927)) (node (lf 11879637157) (lf 8855247886883911794712) (lf 11879637157) (lf 11879637157)) (node (lf 99740291233317385788735498) (lf 1026920777310076982) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974501) (lf 1103472077786349576) (lf 1974501) (lf 1974501))) (node (node (lf 5435957257) (lf 1026904286984699928) (lf 7305793449980110340134) (lf 5435957257)) (node (lf 7449600047) (lf 810742495758942252) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 981901273039798330) (lf 16040845519) (lf 16040845519)) (node (lf 16175194321) (lf 6051162634893771505672) (lf 16175194321) (lf 16175194321))) (node (node (lf 819742003801809030) (lf 954863182198259719) (lf 7674737355146901635140) (lf 819742003801809030)) (node (lf 101717107859607) (lf 1080958476085805100) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904298930389) (lf 1116998268757917760) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227907) (lf 855785093397463048) (lf 3227907) (lf 3227907))) (node (node (lf 1581209) (lf 1080976068271767563) (lf 1581209) (lf 1581209)) (node (lf 12953526449) (lf 8486421107193269551156) (lf 12953526449) (lf 12953526449)) (node (lf 123709890961617) (lf 8412697194487219961932) (lf 123709890961617) (lf 123709890961617)) (node (lf 3359031) (lf 7305793435686459179020) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740205143287027277830) (lf 3260783) (lf 7674737329858134196246) (lf 9740205143287027277830)) (node (lf 828759099600830600) (lf 1080947480969297944) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535388921869) (lf 9150539923744552026166) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411765419) (lf 134702523580428) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1812127763) (lf 954857688062918700) (lf 7305793452179133595690) (lf 1812127763)) (node (lf 91882494649641645491191824) (lf 8412535047308448284716) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 132506252353741) (lf 1117012562409111610) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023651) (lf 828743704423596040) (lf 2023651) (lf 2023651))) (node (node (lf 12416393365) (lf 119856096297018) (lf 8191291228506517274698) (lf 12416393365)) (node (lf 12953526455) (lf 7527091336166825705524) (lf 12953526455) (lf 12953526455)) (node (lf 1558295504352788506) (lf 9150620994035402981440) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260685) (lf 7453376393276635529224) (lf 3260685) (lf 3260685))) (node (node (lf 11476967587) (lf 1080983766665396314) (lf 11476967587) (lf 11476967587)) (node (lf 8338874188302428700867) (lf 1080962874132316212) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772475619) (lf 8412724220483030745172) (lf 15772475619) (lf 15772475619)) (node (lf 3211591) (lf 7231871355800711905300) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 286725) (lf 3408201) (lf 7231916391796985692180) (lf 286725)) (node (lf 15235080355) (lf 1080987064931844192) (lf 15235080355) (lf 15235080355)) (node (lf 55531042054213) (lf 8634058110177997701172) (lf 55531042054213) (lf 55531042054213)) (node (lf 8634112179769926238370) (lf 9150621005030519259220) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 106507) (lf 3408241) (lf 8781587010278994346006) (lf 106507)) (node (lf 90068884478223274941366282) (lf 864774697110732824) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495237412451287052) (lf 1116992771199778870) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1062978719843958954) (lf 1103489670777962516) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 14161191059) (lf 94567328825388) (lf 891813893100847152) (lf 14161191059)) (node (lf 132504104607919) (lf 94562832302124) (lf 132504104607919) (lf 132504104607919)) (node (lf 1080978823360118928) (lf 1117015860944044090) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1728691) (lf 972858892499451912) (lf 1728691) (lf 1728691))) (node (node (lf 14564139161) (lf 128649974464523) (lf 14564139161) (lf 14564139161)) (node (lf 136901614297241) (lf 8412535051706494795828) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610245001371) (lf 112155958018120) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 7674755336560062316552) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335435) (lf 3211601) (lf 972885281584218132) (lf 1335435)) (node (lf 15369281699) (lf 1117024658043895920) (lf 15369281699) (lf 15369281699)) (node (lf 1026937276964839556) (lf 9150666023434607001652) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 61029808365607) (lf 1117024657037197398) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 13758472325) (lf 3506553) (lf 828759099465662500) (lf 13758472325)) (node (lf 3020251149) (lf 8412634115505134338072) (lf 3020251149) (lf 3020251149)) (node (lf 130305886822541) (lf 105558888153146) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856897103) (lf 1103489671985922086) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10268876947) (lf 98959939239947) (lf 891817192172601406) (lf 10268876947)) (node (lf 3959840787) (lf 8265006130714777223212) (lf 3959840787) (lf 3959840787)) (node (lf 1744981) (lf 1035933474257174592) (lf 1744981) (lf 1744981)) (node (lf 2023655) (lf 7231817306008113594376) (lf 2023655) (lf 2023655))) (node (node (lf 1810573) (lf 1116998270033264704) (lf 1810573) (lf 1810573)) (node (lf 32439015923739) (lf 1116991671687921716) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 136347495612488) (lf 1826911) (lf 1826911)) (node (lf 3162395) (lf 7453151215494289850380) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630814725) (lf 3440987) (lf 828753600967917590) (lf 4630814725)) (node (lf 10846928735012479320070) (lf 810731499703140376) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 40136939708425) (lf 864791189785149494) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805726941383) (lf 9150666047623862812768) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1433735) (lf 774702707851493400) (lf 7305703377987562766374) (lf 1433735)) (node (lf 1062946280693858444) (lf 8486529178191163850776) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731143) (lf 131948912115770) (lf 7449731143) (lf 7449731143)) (node (lf 16040943791) (lf 134704671473726) (lf 16040943791) (lf 16040943791))) (node (node (lf 30238650343447) (lf 1035926877187244043) (lf 118761215950928) (lf 30238650343447)) (node (lf 1098979476296319124) (lf 7822338316140471222316) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9003002017000365523092) (lf 8412670166292385923136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577847487) (lf 828755799051681800) (lf 16577847487) (lf 16577847487))) (node (node (lf 14966579355) (lf 131950455947336) (lf 14966579355) (lf 14966579355)) (node (lf 12953575599) (lf 1008905279020531764) (lf 12953575599) (lf 12953575599)) (node (lf 193520556818512) (lf 1117021358502264904) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162411) (lf 7453250294686092181516) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122439) (lf 3506533) (lf 118759605059606) (lf 1122439)) (node (lf 12416508041) (lf 8412535036313332006936) (lf 12416508041) (lf 12416508041)) (node (lf 129207314784459) (lf 7822338321638029361206) (lf 129207314784459) (lf 129207314784459)) (node (lf 61030076604459) (lf 1103489669972656136) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14026940557) (lf 810742494416699403) (lf 972886382303821862) (lf 14026940557)) (node (lf 11745452199) (lf 8264952087519248678956) (lf 11745452199) (lf 11745452199)) (node (lf 62127843418185) (lf 1117009263874179130) (lf 62127843418185) (lf 62127843418185)) (node (lf 1085498367919390896) (lf 7231754255613330292744) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1261021641035644936) (lf 105557411708939) (lf 8191291225207982391364) (lf 1261021641035644936)) (node (lf 135802505322647) (lf 9150593961442522431532) (lf 135802505322647) (lf 135802505322647)) (node (lf 123159866671256) (lf 9150566950839874437184) (lf 123159866671256) (lf 123159866671256)) (node (lf 3482023) (lf 118759604944904) (lf 3482023) (lf 3482023))) (node (node (lf 12953264273) (lf 1035944471588290644) (lf 12953264273) (lf 12953264273)) (node (lf 5033746499) (lf 8265096207105371308084) (lf 5033746499) (lf 5033746499)) (node (lf 1859683) (lf 8486529206778466173004) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 972891878117212172) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286739) (lf 3162443) (lf 882806691967041556) (lf 286739)) (node (lf 1351717) (lf 1035953265466703883) (lf 1351717) (lf 1351717)) (node (lf 117111747289283) (lf 8486511179185817124916) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603336999258325028) (lf 1026940568519524438) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1155211) (lf 3506545) (lf 882806692369694746) (lf 1155211)) (node (lf 129204227498147) (lf 8633941001194523066392) (lf 129204227498147) (lf 129204227498147)) (node (lf 130306155323595) (lf 8634085132875273601078) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726093) (lf 1103489670912180246) (lf 15906726093) (lf 15906726093))) (node (node (lf 12013756563) (lf 1026915282100977708) (lf 1071957878195994672) (lf 12013756563)) (node (lf 106114751766673) (lf 981879282807029804) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728595) (lf 1117018059967332410) (lf 1728595) (lf 1728595)) (node (lf 2007253) (lf 6124994647185017716744) (lf 2007253) (lf 2007253))) (node (node (lf 10404224882845061103626) (lf 136348770959418) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12416622745) (lf 9150404814656219037748) (lf 12416622745) (lf 12416622745)) (node (lf 990912328639266970) (lf 1053954470104891464) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178773) (lf 999917873659625480) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597603) (lf 3375445) (lf 8191246162823429537812) (lf 1597603)) (node (lf 11611185285) (lf 7084324427007554584600) (lf 11611185285) (lf 11611185285)) (node (lf 56630151028807) (lf 954863182198292534) (lf 56630151028807) (lf 56630151028807)) (node (lf 13208400242012121219142) (lf 8486529214475047567450) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 253963) (lf 3416479) (lf 7305766427282834440228) (lf 253963)) (node (lf 97318390292645) (lf 8412670144302153367576) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132620) (lf 1035933474257109050) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13503521126143666798638) (lf 1103512761730449446) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 12147957909) (lf 98960878764043) (lf 909834889216999492) (lf 12147957909)) (node (lf 12282388643) (lf 8855301941074556616748) (lf 12282388643) (lf 12282388643)) (node (lf 1531270608053633044) (lf 7822338327135587500096) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 25233924214) (lf 828752500516749320) (lf 25233924214) (lf 25233924214))) (node (node (lf 2080595991) (lf 116557292929096) (lf 2080595991) (lf 2080595991)) (node (lf 483373) (lf 864790090273521716) (lf 483373) (lf 483373)) (node (lf 52232909938719) (lf 1080983764853276744) (lf 52232909938719) (lf 52232909938719)) (node (lf 3293467) (lf 8781316788803793485836) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 972868789043773462) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 7822230218754297856024) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101424440460528091144) (lf 8486367065097252634678) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16175128805) (lf 9150639028225121796196) (lf 16175128805) (lf 16175128805))) (node (node (lf 1695919) (lf 83572212318232) (lf 909828290939273254) (lf 1695919)) (node (lf 4228259887) (lf 8634112137980363456536) (lf 4228259887) (lf 4228259887)) (node (lf 14966989007) (lf 981896874993221690) (lf 14966989007) (lf 14966989007)) (node (lf 1974385) (lf 1103496271203270726) (lf 1974385) (lf 1974385))) (node (node (lf 84022336846697872777953286) (lf 1053941278180196404) (lf 130856380727406) (lf 84022336846697872777953286)) (node (lf 30239992635415) (lf 8486457131592242069548) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232641372183) (lf 9150539929242110165056) (lf 52232641372183) (lf 52232641372183)) (node (lf 16510730430) (lf 828759097586614280) (lf 16510730430) (lf 16510730430))) (node (node (lf 1302681) (lf 1008918475777507404) (lf 1302681) (lf 1302681)) (node (lf 864796144030826654) (lf 1080962874132201524) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 23623114832) (lf 8412670172889455689804) (lf 23623114832) (lf 23623114832)) (node (lf 3309867) (lf 882806691430170636) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122313) (lf 3359083) (lf 972881983183503382) (lf 1122313)) (node (lf 1450149) (lf 954846689523875864) (lf 1450149) (lf 1450149)) (node (lf 8043708269824413548682) (lf 8855355989767643299894) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1630361895557480490) (lf 134704671031304) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1450129) (lf 94561892663307) (lf 828759099868315690) (lf 1450129)) (node (lf 16040452263) (lf 8855247897879028072492) (lf 16040452263) (lf 16040452263)) (node (lf 62127843385361) (lf 126450683002938) (lf 62127843385361) (lf 62127843385361)) (node (lf 811059) (lf 972854494452875272) (lf 811059) (lf 811059))) (node (node (lf 119307280507029) (lf 112155286781963) (lf 972888583474593862) (lf 119307280507029)) (node (lf 9076626847213796245654) (lf 8634112148975479734316) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1117015867454554264) (lf 8855446067257749012544) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3211529) (lf 972881982243979272) (lf 3211529) (lf 3211529))) (node (node (lf 1335331) (lf 123154362794070) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 8855392017465150701620) (lf 14161584323) (lf 14161584323)) (node (lf 7181492323) (lf 9150666036628746534988) (lf 7181492323) (lf 7181492323)) (node (lf 3350935) (lf 7674521155976508391444) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3293515) (lf 118759605043220) (lf 1138821)) (node (lf 55528894275589) (lf 1117018060974129252) (lf 55528894275589) (lf 55528894275589)) (node (lf 117111747289221) (lf 8486529193584326639668) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789637) (lf 1117015860944044118) (lf 15369789637) (lf 15369789637))) (node (node (lf 1155085) (lf 3473779) (lf 118759605092378) (lf 1155085)) (node (lf 1053936882281627786) (lf 83568655663128) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 112713566560397) (lf 8855464076158700388406) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177901) (lf 1103489671851704356) (lf 16175177901) (lf 16175177901))) (node (node (lf 29138736029715) (lf 1053936877918584843) (lf 7674728336952530599984) (lf 29138736029715)) (node (lf 16174817457) (lf 1053936877918699564) (lf 16174817457) (lf 16174817457)) (node (lf 5839151171) (lf 1117021358502264890) (lf 5839151171) (lf 5839151171)) (node (lf 8121147479) (lf 7231799291609604079624) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698111123) (lf 954868679756480519) (lf 14698111123) (lf 14698111123)) (node (lf 16711688377) (lf 954862082686664756) (lf 16711688377) (lf 16711688377)) (node (lf 14832853197) (lf 1008922871206674504) (lf 14832853197) (lf 14832853197)) (node (lf 3162391) (lf 6051198665889813790732) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1409359877) (lf 3490133) (lf 999917874464931860) (lf 1409359877)) (node (lf 15369281669) (lf 774702704563159064) (lf 15369281669) (lf 15369281669)) (node (lf 98531217821735768226848774) (lf 1026920777309962294) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504007335) (lf 8855473103149164445786) (lf 15504007335) (lf 15504007335))) (node (node (lf 1187975) (lf 9060286475) (lf 972885282657959972) (lf 1187975)) (node (lf 130303739125925) (lf 9150539907251877609496) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465227) (lf 112155286896698) (lf 5436465227) (lf 5436465227)) (node (lf 16175194347) (lf 1103490772168654896) (lf 16175194347) (lf 16175194347))) (node (node (lf 12147925125) (lf 98961818288135) (lf 1071964475802632260) (lf 12147925125)) (node (lf 3557187621) (lf 94563771940908) (lf 3557187621) (lf 3557187621)) (node (lf 117112149942421) (lf 8412634137495366893632) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130777) (lf 6272640657369000624136) (lf 16712130777) (lf 16712130777))) (node (node (lf 6375596055) (lf 119855827861576) (lf 6375596055) (lf 6375596055)) (node (lf 1564735) (lf 8486367063997741006900) (lf 1564735) (lf 1564735)) (node (lf 123710025195727) (lf 1117015860944044104) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227941) (lf 7453160222693544607756) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074183301) (lf 3440993) (lf 7305703369191469744150) (lf 11074183301)) (node (lf 15503581351) (lf 8412526029114077249560) (lf 15503581351) (lf 15503581351)) (node (lf 99739700883462732043010058) (lf 918834384642572342) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974503) (lf 1103458883646619656) (lf 1974503) (lf 1974503))) (node (node (lf 3288473613) (lf 954846692946640920) (lf 1071957877524906022) (lf 3288473613)) (node (lf 7449468971) (lf 6715425585324827770924) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 1080976068271767610) (lf 16040714443) (lf 16040714443)) (node (lf 202317723467824) (lf 134706148081774) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 6715326495144419672198) (lf 1116991672963498036) (lf 972888582937722942) (lf 6715326495144419672198)) (node (lf 11437512780695877238806) (lf 981879282807259180) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12618104422856248672278) (lf 1035933474257289280) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162371) (lf 7674638242969750470664) (lf 3162371) (lf 3162371))) (node (node (lf 15100797081) (lf 1035940073541779532) (lf 15100797081) (lf 15100797081)) (node (lf 106115691389105) (lf 8043699249423435006004) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025179345) (lf 1026932871938097228) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309873) (lf 118759604977676) (lf 3309873) (lf 3309873)))) (node (node (node (lf 79791760533807327459983364) (lf 3506539) (lf 972885281718435862) (lf 79791760533807327459983364)) (node (lf 1515697) (lf 1026904284635545624) (lf 1515697) (lf 1515697)) (node (lf 8634058124478159274122) (lf 8486457137089800208438) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 130307900137643) (lf 1103472078054785036) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1543675923) (lf 94562832187403) (lf 936849888971980842) (lf 1543675923)) (node (lf 62125695672337) (lf 819749695013699628) (lf 62125695672337) (lf 62125695672337)) (node (lf 101553901350691461298454544) (lf 1008926169741606970) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007267) (lf 6051198663690790535176) (lf 2007267) (lf 2007267))) (node (node (lf 119307280507017) (lf 5771837451) (lf 8781587036667273412678) (lf 119307280507017)) (node (lf 12416639157) (lf 819754092120686644) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154224275530) (lf 9150611986836148224064) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178765) (lf 972885280778911752) (lf 3178765) (lf 3178765))) (node (node (lf 2886000675) (lf 131950455947350) (lf 2886000675) (lf 2886000675)) (node (lf 15235342531) (lf 1026919677798563892) (lf 15235342531) (lf 15235342531)) (node (lf 15772459235) (lf 1080980466318360660) (lf 15772459235) (lf 15772459235)) (node (lf 3227973) (lf 7305649324896429572116) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204359) (lf 3440973) (lf 7674701299961603538964) (lf 1204359)) (node (lf 10773348927598900822020) (lf 1117019160485757030) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 954875284410613892) (lf 8855473082258443518004) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15369543845) (lf 1117018059967332438) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887797121270128132100) (lf 3408249) (lf 7305658340891777351716) (lf 9887797121270128132100)) (node (lf 3288703019) (lf 1080947480969412632) (lf 3288703019) (lf 3288703019)) (node (lf 114912724033677) (lf 9150666024534118629430) (lf 114912724033677) (lf 114912724033677)) (node (lf 8855504637150434525356) (lf 1103503965503078436) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 46732801155093) (lf 1116987274916986924) (lf 8191246178216592326704) (lf 46732801155093)) (node (lf 1466419) (lf 7527136367765052981292) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 105558888218688) (lf 14295916691) (lf 14295916691)) (node (lf 7986667575) (lf 972859992011096072) (lf 7986667575) (lf 7986667575))) (node (node (lf 1810587) (lf 1026926274868150283) (lf 1810587) (lf 1810587)) (node (lf 4228341803) (lf 1026919677798334516) (lf 4228341803) (lf 4228341803)) (node (lf 1843421) (lf 1080980466318344264) (lf 1843421) (lf 1843421)) (node (lf 3293463) (lf 828743704692031500) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483134469) (lf 3424599) (lf 828752501456273430) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 8633850929201975492632) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 126457193447558) (lf 1116992771199549494) (lf 126457193447558) (lf 126457193447558)) (node (lf 15503777959) (lf 8634103170363527299168) (lf 15503777959) (lf 15503777959))) (node (node (lf 1302667) (lf 125353386082315) (lf 8191291207615796346916) (lf 1302667)) (node (lf 792728653582860428) (lf 8486484142194890063896) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5302214727) (lf 123151745351738) (lf 5302214727) (lf 5302214727)) (node (lf 16175194319) (lf 134703329247300) (lf 16175194319) (lf 16175194319))) (node (node (lf 7822230218758660702340) (lf 1008905279020367883) (lf 999907981276201030) (lf 7822230218758660702340)) (node (lf 101716973740181) (lf 1035922479140896812) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510330671253) (lf 9150503900445091135552) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007261) (lf 7305658325498614562824) (lf 2007261) (lf 2007261))) (node (node (lf 1564831) (lf 126452897726536) (lf 1564831) (lf 1564831)) (node (lf 11732417495893667069982) (lf 918833285130944564) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14967070927) (lf 1117018059967332424) (lf 14967070927) (lf 14967070927)) (node (lf 3227943) (lf 972867688861040652) (lf 3227943) (lf 3227943)))) (node (node (node (lf 73735) (lf 3375461) (lf 882806692101259286) (lf 73735)) (node (lf 12416508069) (lf 9150395792063801491480) (lf 12416508069) (lf 12416508069)) (node (lf 120410416455883) (lf 1035927976699035702) (lf 120410416455883) (lf 120410416455883)) (node (lf 2040037) (lf 1103473177297993736) (lf 2040037) (lf 2040037))) (node (node (lf 5436219409) (lf 1035911486239457304) (lf 7674728331454972461094) (lf 5436219409)) (node (lf 11879702699) (lf 7527082324569524437036) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 1008922871206674490) (lf 1712209) (lf 1712209)) (node (lf 132507191877809) (lf 6124949611188743929864) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 819742003734659206) (lf 954863182198259723) (lf 972886384317087812) (lf 819742003734659206)) (node (lf 105015642841255) (lf 1116987273641639980) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709622493337) (lf 8265123235300205346880) (lf 123709622493337) (lf 123709622493337)) (node (lf 3260675) (lf 882806691161735176) (lf 3260675) (lf 3260675))) (node (node (lf 1843353) (lf 1080976070084001868) (lf 1843353) (lf 1843353)) (node (lf 106115624272048) (lf 8633995059783214399540) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101305049) (lf 8855419052257054507084) (lf 15101305049) (lf 15101305049)) (node (lf 3408183) (lf 7674728317161321299980) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10268778629) (lf 3285391) (lf 972886381230080022) (lf 10268778629)) (node (lf 1400875) (lf 1116976278525132824) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 1026920777310191670) (lf 42336231399437) (lf 42336231399437)) (node (lf 129207851638955) (lf 134704671064076) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3422740499) (lf 954857684640038923) (lf 972885283060613162) (lf 3422740499)) (node (lf 11216124835161333678096) (lf 8633895976193365557292) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 123709085556881) (lf 1026943867054456890) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023635) (lf 7231790284410349322248) (lf 2023635) (lf 2023635))) (node (node (lf 14563877013) (lf 123151745237003) (lf 999917878491463760) (lf 14563877013)) (node (lf 106115288719513) (lf 7822239241346715402292) (lf 106115288719513) (lf 106115288719513)) (node (lf 12765570287405265141786) (lf 8855491103254022799424) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293453) (lf 7674737322161552801800) (lf 3293453) (lf 3293453))) (node (node (lf 12013838499) (lf 1026943869403299936) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 1116991671688151092) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 8634103163766457532500) (lf 15504007363) (lf 15504007363)) (node (lf 3227975) (lf 7305658332095684329492) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 548869) (lf 3424585) (lf 7305703368091958116372) (lf 548869)) (node (lf 12013887651) (lf 1117015861950873696) (lf 12013887651) (lf 12013887651)) (node (lf 55531042086981) (lf 8855419039062914973748) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 9150639019429028773972) (lf 1876069) (lf 1876069))) (node (node (lf 221195) (lf 3441009) (lf 1071975468637208598) (lf 221195)) (node (lf 90068884532267570048622602) (lf 8265006119719660945432) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1495239061920055308) (lf 8265123229802647207990) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1071985919098699946) (lf 1103490770289606676) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10403111059) (lf 981879286095626284) (lf 909828291610361904) (lf 10403111059)) (node (lf 12953460909) (lf 918828887084318764) (lf 12953460909) (lf 12953460909)) (node (lf 8855446076609906966672) (lf 1035953265466703930) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1108019663920054450) (lf 8191020976244990836744) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 7969822186296669536392) (lf 131948912001035) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953526453) (lf 8486322028001467220020) (lf 12953526453) (lf 12953526453)) (node (lf 999920078253867210) (lf 981896874993221704) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260687) (lf 972888579313844232) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597579) (lf 3244369) (lf 7453376399873705295892) (lf 1597579)) (node (lf 99517413499043) (lf 6641602569237720039448) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630279) (lf 864791188308705334) (lf 1630279) (lf 1630279)) (node (lf 56631493189671) (lf 8412724223781565628506) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 13758734477) (lf 3539321) (lf 972874287541518372) (lf 13758734477)) (node (lf 3288703013) (lf 8633995044390051610648) (lf 3288703013) (lf 3288703013)) (node (lf 8707854109071898132676) (lf 981890277923356730) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856897071) (lf 1103490771497566246) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12147925139) (lf 98965375107124) (lf 936853188446388286) (lf 12147925139)) (node (lf 12282405043) (lf 8412580083304722071596) (lf 12282405043) (lf 12282405043)) (node (lf 186922681647172) (lf 1053947873035092032) (lf 186922681647172) (lf 186922681647172)) (node (lf 2023607) (lf 7674539163777948139528) (lf 2023607) (lf 2023607))) (node (node (lf 14832279693) (lf 112159246352456) (lf 14832279693) (lf 14832279693)) (node (lf 11584834533905444192282) (lf 864790089333997620) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 53332690034775) (lf 1026940568519524424) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195163) (lf 7674512144379207122956) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9463472261) (lf 3473755) (lf 7231871356900223533078) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 7084360455804573614104) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453641) (lf 8043645207327418089526) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805726941351) (lf 8855473108646722584676) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695879) (lf 810731504870522904) (lf 855785095410728998) (lf 1695879)) (node (lf 1433647) (lf 8634103130781108699160) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 136347495497786) (lf 7449862223) (lf 7449862223)) (node (lf 16040911055) (lf 1103490773510832196) (lf 16040911055) (lf 16040911055))) (node (node (lf 47830836387863) (lf 1035926879670681652) (lf 999913478834339920) (lf 47830836387863)) (node (lf 1098977826827436180) (lf 8633995055385167888428) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9003002018649834291348) (lf 8486457142587358347328) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577716415) (lf 7231889363602151653384) (lf 16577716415) (lf 16577716415))) (node (node (lf 12819095703) (lf 131948912115723) (lf 12819095703) (lf 12819095703)) (node (lf 12953575583) (lf 1026919677798449204) (lf 12953575583) (lf 12953575583)) (node (lf 193520556818512) (lf 1117024657037197384) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195179) (lf 972870987395973132) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1237127) (lf 3359079) (lf 999900282413105174) (lf 1237127)) (node (lf 1515687) (lf 864774695634288664) (lf 1515687) (lf 1515687)) (node (lf 129206509461699) (lf 8412634131997808754742) (lf 129206509461699) (lf 129206509461699)) (node (lf 1630363545429098570) (lf 1103490769484300296) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1187977) (lf 810742500255236140) (lf 8191246172719034187814) (lf 1187977)) (node (lf 12819226795) (lf 8412526040109193527340) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192781) (lf 119852807929914) (lf 62128917192781) (lf 62128917192781)) (node (lf 974947) (lf 7305541231908302716936) (lf 974947) (lf 974947))) (node (node (lf 153933305790472) (lf 9060286522) (lf 999917877686157380) (lf 153933305790472)) (node (lf 7010591510958326464662) (lf 8486529189186280128556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1117015867454554264) (lf 8412724209487914467392) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3514795) (lf 999900281473581064) (lf 3514795) (lf 3514795))) (node (node (lf 15101075609) (lf 1035944469373550603) (lf 15101075609) (lf 15101075609)) (node (lf 6644359235) (lf 8412670159695316156468) (lf 6644359235) (lf 6644359235)) (node (lf 6913040483) (lf 8634103159368411021388) (lf 6913040483) (lf 6913040483)) (node (lf 3522875) (lf 6051207677487115059220) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548899) (lf 3195211) (lf 891813891221798932) (lf 548899)) (node (lf 55528357404707) (lf 1053967664244621323) (lf 55528357404707) (lf 55528357404707)) (node (lf 125907840311491) (lf 8634085131775761973300) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603336999258325028) (lf 1080983764853276758) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1269899) (lf 3359091) (lf 891813891624452122) (lf 1269899)) (node (lf 783720904639398026) (lf 8855301930079440338968) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912724082829) (lf 9150593966940080570422) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726061) (lf 134704671146006) (lf 15906726061) (lf 15906726061))) (node (node (lf 14161240211) (lf 1026915279751708683) (lf 7305766433879904206896) (lf 14161240211)) (node (lf 132504104607917) (lf 1008900880973905964) (lf 132504104607917) (lf 132504104607917)) (node (lf 5839167571) (lf 1053968763756265530) (lf 5839167571) (lf 5839167571)) (node (lf 2007221) (lf 6272568599774962565128) (lf 2007221) (lf 2007221))) (node (node (lf 10404368998033136959498) (lf 105562176553024) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 16711622837) (lf 864790088797077556) (lf 16711622837) (lf 16711622837)) (node (lf 999919527894007962) (lf 1117004865827602504) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195157) (lf 1071975467697684488) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7158066364012550996100) (lf 3391829) (lf 7674755343157132083220) (lf 7158066364012550996100)) (node (lf 15369347237) (lf 774702703623634968) (lf 15369347237) (lf 15369347237)) (node (lf 56630687899719) (lf 100061329965110) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400242012121219110) (lf 8634103167064992415834) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 647199) (lf 3383707) (lf 972881984123027492) (lf 647199)) (node (lf 97318390292621) (lf 8486457120597125791768) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 1053947873035026490) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503521126143398363182) (lf 134704671309866) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14295441557) (lf 98965375221812) (lf 936856486981271620) (lf 14295441557)) (node (lf 12282388627) (lf 9150449846254446313516) (lf 12282388627) (lf 12282388627)) (node (lf 186922681532436) (lf 918839882871832640) (lf 186922681532436) (lf 186922681532436)) (node (lf 25233924214) (lf 7231862342004387381256) (lf 25233924214) (lf 25233924214))) (node (node (lf 4228112411) (lf 116557561364552) (lf 4228112411) (lf 4228112411)) (node (lf 532533) (lf 8043645206227906461748) (lf 532533) (lf 532533)) (node (lf 105784551419033653416149022) (lf 1117012562409111624) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326235) (lf 828744804203675660) (lf 3326235) (lf 3326235)))) (node (node (node (lf 10000375941) (lf 3342687) (lf 828755799991205910) (lf 10000375941)) (node (lf 12282290339) (lf 810731501582188568) (lf 12282290339) (lf 12282290339)) (node (lf 1477224663142137864) (lf 8633941017687197483062) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16711999717) (lf 9150666049822886068324) (lf 16711999717) (lf 16711999717))) (node (node (lf 7600842271574581133446) (lf 864774700399067160) (lf 936849888703545382) (lf 7600842271574581133446)) (node (lf 7449485359) (lf 9150620972045170425880) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 1008918473160097850) (lf 16040730831) (lf 16040730831)) (node (lf 62129856716849) (lf 134704671539270) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 84023517438318590189256710) (lf 1080962874132037643) (lf 1071978769453793374) (lf 84023517438318590189256710)) (node (lf 34638307581975) (lf 8634031084182186917932) (lf 34638307581975) (lf 34638307581975)) (node (lf 65427317907479) (lf 981890277923536960) (lf 65427317907479) (lf 65427317907479)) (node (lf 16510599358) (lf 7231916385199915925512) (lf 16510599358) (lf 16510599358))) (node (node (lf 1581215) (lf 1008918476045942860) (lf 1581215) (lf 1581215)) (node (lf 1581121) (lf 1116991671688036404) (lf 1581121) (lf 1581121)) (node (lf 123710025212121) (lf 8634031101774372962380) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178801) (lf 891813890684928012) (lf 3178801) (lf 3178801)))) (node (node (node (lf 40133852209157) (lf 3391851) (lf 7305793441184017317910) (lf 40133852209157)) (node (lf 12416491657) (lf 83568655548440) (lf 12416491657) (lf 12416491657)) (node (lf 8634004080183119200394) (lf 9150503894947532996662) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407546245347) (lf 1103503963624030216) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1712273) (lf 94567328596012) (lf 972874287944171562) (lf 1712273)) (node (lf 16040583343) (lf 9150395803058917769260) (lf 16040583343) (lf 16040583343)) (node (lf 101553310987325458780586000) (lf 128649974693946) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 679987) (lf 8190984947447971807240) (lf 679987) (lf 679987))) (node (node (lf 10268893321) (lf 112159514787898) (lf 8191264204709729747014) (lf 10268893321)) (node (lf 9076653869361651826838) (lf 8855473077860397006892) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 8486529200181396406336) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 7305793433487435923464) (lf 3227913) (lf 3227913))) (node (node (lf 2617548835) (lf 125353386082390) (lf 2617548835) (lf 2617548835)) (node (lf 15235326147) (lf 9150539922645040398388) (lf 15235326147) (lf 15235326147)) (node (lf 6913024067) (lf 1026937269984608340) (lf 6913024067) (lf 6913024067)) (node (lf 3522881) (lf 828747003763834900) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 999900282278887444) (lf 1204357)) (node (lf 10773132750418740527108) (lf 1053968763756265483) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907840311429) (lf 8634103146174271488052) (lf 125907840311429) (lf 125907840311429)) (node (lf 130307497681061) (lf 1035953265466703958) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 9887652990688889487364) (lf 3506547) (lf 972881983451938842) (lf 9887652990688889487364)) (node (lf 1053937981793255562) (lf 1008889885857742872) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 130305886871693) (lf 9150611981338590085174) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676941) (lf 1103490771363348516) (lf 15906676941) (lf 15906676941))) (node (node (lf 46730922074131) (lf 1080958476085461003) (lf 972885283463266352) (lf 46730922074131)) (node (lf 16174686353) (lf 1080958476085575724) (lf 16174686353) (lf 16174686353)) (node (lf 5839151123) (lf 1117024657037197370) (lf 5839151123) (lf 5839151123)) (node (lf 8121147447) (lf 7305586267904576503816) (lf 8121147447) (lf 8121147447))) (node (node (lf 981871590588432522) (lf 954868683447631936) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 136902151184537) (lf 98961818337332) (lf 136902151184537) (lf 136902151184537)) (node (lf 1810651) (lf 1026937269984591944) (lf 1810651) (lf 1810651)) (node (lf 3211543) (lf 6124985642184786214924) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483101701) (lf 3539285) (lf 828747003898052630) (lf 2483101701)) (node (lf 99517413499013) (lf 8043555118842196099096) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768159698950) (lf 1035927976698921014) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911047) (lf 9150639022727563657306) (lf 16040911047) (lf 16040911047))) (node (node (lf 1302673) (lf 112159246352395) (lf 7674737337554715590692) (lf 1302673)) (node (lf 130303739125901) (lf 981868287690981400) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465223) (lf 116553870278714) (lf 5436465223) (lf 5436465223)) (node (lf 132507192090831) (lf 1103496269726875696) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14295408773) (lf 98961818288139) (lf 909835988728627270) (lf 14295408773)) (node (lf 29140480991253) (lf 981879282807144492) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510599237829) (lf 8486421113790339317824) (lf 121510599237829) (lf 121510599237829)) (node (lf 16711884985) (lf 6494001586253917896712) (lf 16711884985) (lf 16711884985))) (node (node (lf 6375858207) (lf 123154362794056) (lf 6375858207) (lf 6375858207)) (node (lf 35738356244535) (lf 8633941016587685855284) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321435) (lf 1035953265466703944) (lf 15101321435) (lf 15101321435)) (node (lf 3309861) (lf 7674521151578461880332) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221666949) (lf 3473761) (lf 7674638250666331865110) (lf 13221666949)) (node (lf 15503646887) (lf 8486313005409049673752) (lf 15503646887) (lf 15503646887)) (node (lf 99740291179273090748661770) (lf 954863182198407222) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2040039) (lf 1103463281693196296) (lf 2040039) (lf 2040039))) (node (node (lf 5435957261) (lf 83571944112152) (lf 7305766428382346068006) (lf 5435957261)) (node (lf 4228243495) (lf 810742494819418156) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 1117004865827602490) (lf 14966972615) (lf 14966972615)) (node (lf 16175194349) (lf 5460866824533992112136) (lf 16175194349) (lf 16175194349))) (node (node (lf 711652314142883974) (lf 100064886734902) (lf 972891881472655422) (lf 711652314142883974)) (node (lf 105015777091751) (lf 1026915279752052780) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104419007622332438) (lf 1053947873035206720) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3187075) (lf 972874285662470152) (lf 3187075) (lf 3187075))) (node (node (lf 15101075615) (lf 1035940071326973963) (lf 15101075615) (lf 15101075615)) (node (lf 12953575609) (lf 8265060178308352278580) (lf 12953575609) (lf 12953575609)) (node (lf 15101321433) (lf 1117004865827684428) (lf 15101321433) (lf 15101321433)) (node (lf 3391797) (lf 999900281742016524) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740205138888510980100) (lf 3162479) (lf 8781532967083465801750) (lf 9740205138888510980100)) (node (lf 1450121) (lf 1035911484024504344) (lf 1450121) (lf 1450121)) (node (lf 1679437) (lf 8634031089679745056822) (lf 1679437) (lf 1679437)) (node (lf 131407411962059) (lf 1103473177566429196) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1812111379) (lf 918828887084204043) (lf 118759605223466) (lf 1812111379)) (node (lf 11215908654132681342992) (lf 7822239236948668891180) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709085573325) (lf 1026940568519524410) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007251) (lf 6124985639985762959368) (lf 2007251) (lf 2007251))) (node (node (lf 119309428007063) (lf 9328836666) (lf 999917877820375110) (lf 119309428007063)) (node (lf 101717107974297) (lf 7084369478396991160372) (lf 101717107974297) (lf 101717107974297)) (node (lf 1558297154224275482) (lf 8634112159970596012096) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195149) (lf 8191237149027105013768) (lf 3195149) (lf 3195149))) (node (node (lf 3422871587) (lf 136348502523990) (lf 3422871587) (lf 3422871587)) (node (lf 14161633475) (lf 1035926877187522612) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 1117009263874195540) (lf 15369789635) (lf 15369789635)) (node (lf 3342661) (lf 7674584206371291693076) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335431) (lf 3457357) (lf 972881983049285652) (lf 1335431)) (node (lf 10773348927599370608644) (lf 1117019159478976523) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1026932878448541828) (lf 9150620987438333214772) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130307497435301) (lf 1053968763756265558) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 11611021453) (lf 3424633) (lf 828755800930730020) (lf 11611021453)) (node (lf 26941055131661) (lf 1116976278525247512) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301325) (lf 105557948629050) (lf 121510062301325) (lf 121510062301325)) (node (lf 1957999) (lf 1103512761596231716) (lf 1957999) (lf 1957999))) (node (node (lf 10182836929063844724740) (lf 819754091852234759) (lf 972891880533131312) (lf 10182836929063844724740)) (node (lf 3691421747) (lf 7822284272944942678060) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 981890277923422272) (lf 14698569923) (lf 14698569923)) (node (lf 2040055) (lf 8191029983444245594120) (lf 2040055) (lf 2040055))) (node (node (lf 10403094669) (lf 1053947873035026439) (lf 10403094669) (lf 10403094669)) (node (lf 3959840795) (lf 1035926877187293236) (lf 3959840795) (lf 3959840795)) (node (lf 14832804045) (lf 1117009263874179144) (lf 14832804045) (lf 14832804045)) (node (lf 3326231) (lf 7010429357724455305228) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630618117) (lf 3490135) (lf 7305649325995941199894) (lf 4630618117)) (node (lf 1368103) (lf 8855211858086892765208) (lf 1368103) (lf 1368103)) (node (lf 126457663250566) (lf 864791188845625398) (lf 126457663250566) (lf 126457663250566)) (node (lf 131407143526599) (lf 8855464099248444571744) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433739) (lf 126452897726475) (lf 828755801064947750) (lf 1433739)) (node (lf 1062946280693907620) (lf 8855419023669752184856) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6375989323) (lf 125351037042746) (lf 6375989323) (lf 6375989323)) (node (lf 16175194287) (lf 134703463465030) (lf 16175194287) (lf 16175194287))) (node (node (lf 1237015) (lf 1008905281906409524) (lf 1071965575314260038) (lf 1237015)) (node (lf 99517816152213) (lf 1053936877918814252) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406084) (lf 954868679890862144) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1941725) (lf 7674593206973476683784) (lf 1941725) (lf 1941725))) (node (node (lf 1826975) (lf 126450682888203) (lf 1826975) (lf 1826975)) (node (lf 106115691372719) (lf 954862082686779444) (lf 106115691372719) (lf 106115691372719)) (node (lf 14967070879) (lf 1053968763756265544) (lf 14967070879) (lf 14967070879)) (node (lf 3260711) (lf 828753600296828940) (lf 3260711) (lf 3260711)))) (node (node (node (lf 188423) (lf 3391845) (lf 891813891356016662) (lf 188423)) (node (lf 1368229) (lf 7084369463003828371480) (lf 1368229) (lf 1368229)) (node (lf 129206509478091) (lf 1053942375476953142) (lf 129206509478091) (lf 129206509478091)) (node (lf 2040049) (lf 1103478674856214536) (lf 2040049) (lf 2040049))) (node (node (lf 9731940489) (lf 1053925884748972056) (lf 972885282792177702) (lf 9731940489)) (node (lf 11879702695) (lf 7822230229749414133804) (lf 11879702695) (lf 11879702695)) (node (lf 44535523156041) (lf 1026937269984591930) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175177937) (lf 6272523563778688778248) (lf 16175177937) (lf 16175177937))) (node (node (lf 1253401) (lf 1008906381149601846) (lf 8191246189211708604484) (lf 1253401)) (node (lf 105015642841239) (lf 8265123224305089069100) (lf 105015642841239) (lf 105015642841239)) (node (lf 136903762026649) (lf 8412697187890150195264) (lf 136903762026649) (lf 136903762026649)) (node (lf 3293443) (lf 891813890416492552) (lf 3293443) (lf 3293443))) (node (node (lf 1581201) (lf 116557292945492) (lf 1581201) (lf 1581201)) (node (lf 1597507) (lf 8855355988668131672116) (lf 1597507) (lf 1597507)) (node (lf 15101305041) (lf 9150566957436944203852) (lf 15101305041) (lf 15101305041)) (node (lf 3424567) (lf 972885281047347212) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10268844169) (lf 3309935) (lf 7674755344256643710998) (lf 10268844169)) (node (lf 58827831877675) (lf 864774696171208728) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388872717) (lf 1035927976699150390) (lf 44535388872717) (lf 44535388872717)) (node (lf 1071986469458690250) (lf 1103472078591655956) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 5570224147) (lf 954857688331354156) (lf 7674737340853250474026) (lf 5570224147)) (node (lf 11879702701) (lf 8855256905078282829868) (lf 11879702701) (lf 11879702701)) (node (lf 132505178579089) (lf 1035951066443415610) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023603) (lf 7305577260705321746440) (lf 2023603) (lf 2023603))) (node (node (lf 119307280490633) (lf 123154631229498) (lf 1071975472529522768) (lf 119307280490633)) (node (lf 136902151184567) (lf 819754093999734836) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610379350219) (lf 9150639008433912496192) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326221) (lf 972886380290555912) (lf 3326221) (lf 3326221))) (node (node (lf 15235063971) (lf 1035951068658057312) (lf 15235063971) (lf 15235063971)) (node (lf 55530236715075) (lf 8265123228703135580212) (lf 55530236715075) (lf 55530236715075)) (node (lf 15504007331) (lf 8855464092651374805076) (lf 15504007331) (lf 15504007331)) (node (lf 3260743) (lf 7674593213570546450452) (lf 3260743) (lf 3260743)))))))
set_option maxRecDepth 524288 in
private def p36200 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21343be80968f8f491c3e351cd8bb2473296bc15f243b011c032921ca5ab187420f443b803a00ac21d47ab810e1eaa969c6db25a3178428452cf8bba1d02220c06b08814b3607785088f5706443d58288a5231cdc2b552858d1e0b023e5c6b50ea11eae3e587aa8fd703bc28247e9909a1faa3e0d2850f811ef63de88990fd1205e3f688168f4b22a43d2522585960354912829f252149de00892770f814b2e04781c525854b26015801708414b1e0dd80ce82a7054c088526fa4de0a228d0c0912341487e02691ac816302c4367921ea58b135c325424780c2091a040c06501011e1e3c380b0a58703c4960c4cd019d374e2a68dd28eb700443ad8778a57f496404d52bd8606033a95dc44725731b3c27852b78ff21daa8f0c05d23c121a6316889110d14a5e1f29296a487490c05852b185a248923fdc7fb101f22ac4074471812611c2922c0ed019d1e0602e80b10f0222a43b58077000a48a23fec0b1248a053a3c2c0b10f021e1445488990ed61ff4958843088eb024c23a52b580d20b7c06752b3889213ba955c1af010e4aaa958c00700ed4abe10b83af05ed4ab61a79234a55703ec1a79266a53f4a7c23a52a9814e12c2953c0330135478617e91e124494a8e25a805d07ca4a8a952c05d2547111c21952a1904613c294fc021019d1efe3df80b0a53b0384067478b8f1602c23adc8990eb54a6e29d8564a53302c43c088a90ed601da94bc66508b54a563b78826a5271e04058521fa43e0bf2914d229048d224645688910de14a4604b9279a4f21f02946c05d25194a3e3b787d280f7017403d528d806e01ca926c05d111148d602e924d109a1f04122800d000a48d2926c05d0ee21e749265243a486092a916c011016248b43ac528b909a1f32944c0cd0a114a1e03381c902ad1fd644c87f490071fb44015285909a1eb292cd25901611e0e3c180b0a46f0e8c058923703194a0e02e80d3012e01d4940c76f0ef115de28985a70aed0a0e0448282a4ff0ebc93ec3a9174121f61d583af195d1f9645687e48f9721f43e5527b90561fb43bf5279909a1df23b0c761105549de426875ea4eb144490d47678ece20d28efc50b0b91210e4568842913f228444f47898f1202c2417c8ad105d1f163e291df05ed096e12d8368a4e713ec372478f8f1e22ac3b65271899e033a937c0b1245a1f1a936c1cb019d49ae0fa8629049949a644c87bc8edf22643b7526180c24982933c05f016249140a8526581de17840f552638f8e491c17c5261806a01ca3bbc8ab0eed488691082f8a45f1bc4917885ca4a7022403081f524a60a143dd925f91561f1a921d2430f7949760309252a4b702c404c92598f0222a43ba523f8bc2140a3dcc0d505520be23b1c047009206a23b0c0b10ec61e2a3abc7b90f821d5c3b0876b100248fa92bc785016148fe91f8076a4ab22643fe525383ea091a928c3e50a9a10da927c0cf0046055a0bcc04902f14936039800302990bee17d80b0a497025c17b92498eee491e45587d0a4834904058479991321e62922c799248722643c252418f0e47640a642fb8f120bec3eac7610fa948fe00384328f2b22a43ca488980e602c4444876aa47b21f43d55233a4661ee291dc1ad029948e645487b88f4f22ac3d347f991521fe291bc7a7245b22ac3c147bfa45a1e223cdc79b10fa1efa91ac14d00e61e54919c8a90ed548c6455878ea45f22bc44752278122489a916c24524571d843e0486f915a21ba914c7c101621d843c4522785ce0a4a912c1f50489488e17b92218162487e3e7888991521e023b2c7651111487606f8080832f023c0cb47e38d761d323b4c4e923d908163b487e28407080c1028706a43714a490cc8350e621d9e3b388a4a42f1c4c39647d7915a1f5a909c70f2425485638c842f0aa5484e1938344a4232c9c1d48b10a41f1c8c384837f0e711f6e45787daa41b171441788ad10a5482e0a48352a4131c241ca87389127224c378520789fe1b92418c8a11061481638f874ca407043438347a38ece1e8a900c82d108322bc42051ff908222bc44d51fd8aa647ee4168839915e20e2182c319060a033a8fcc6d70e8147de014802b0c0947d638e81490aa947ce37a91a2a3e30b9c14751ef8d1a165423284a6a3db1cb48f5c5c50a17227c45088548a03140405d850aa3d3143c29351e7802e00ac20e51e59fbe0aa488b51e389ae472a8d9c3f1236547863dc91df91521f3a8eec0b70176170221cc06b087105e603280e702f202028edc7ff23b321f43cd463b887618ce319863b0e0d475e06080c7005d07fe0fe81ff0e0d475603584d10871474e39b81850ad9471603280ef2389474626d80cea39f166c25651cd899a472e0df85c0a393039c8e3c065238b060c04051c382fa15b2425c8a9109547062cd84b0a37f1a6c3a051bd8e121c7c39c51bb8bb246e62668508a36f1c7c8dac7250cc146ce04984d108d946c62ef8740a35f01ac1f4843aa35b01940758080a357132c21c51a9847608a401751a78d36469637b91a38b461d028d0c2e90525467e100828ea33b114c335519b8e5e182c8ccc89d10bf22b442f51978dee465634d91938b361d028c8c4530af5463e38a8730a31b1c5c3984b519a960ec45a8518b8a361474017518984020b9412c51878b4e144c2ba518589c646028c1c4e509d2378a8c0c42f0895) (ReplayFast.packedGroup 6 0x4e749728a0ca75b022c04289bf890613944df53aba72628042db85190b0e1c343a7874b05de135436586710e814ea6043808b0af6144c4f953a7810e022c2c8859913f24e2c4f34983874e260a9c9d3a7272625163a0870f128a0eac4c153a7810e022c04285a10b2e168c4f389f913ae4e2c423881f0906138c4df53a5861e1b929c9d3931436244634a8910a74707ec1485393a7264e7a9d0c08b010a4e429cfd39f141a1a64488539fa73a285c3478910a73b022c044938ca727022c042887510424e4c9cdc69b122324441d68982a7330e1c1a45397913e21c29cac30707b94e4e4eb939189ce120a9c7c5970e814e362f4866ca71714442bd538980c2200492a922b24ae0024123529d811a4a72960c5950b194ade21992b700ed476e0df80ef2581225e02f854d112e476c0a853878bf619fa9c2c0d508fa00fc92853838072111421992b700e94e0688d937f888a445a96cc10725b14df634d84aea6f706cc1a7814ca6f3035c01f847f01354cae345932aa4c70a6c0f892628f7f021c03082d7035e1efa9bbc1bd03d54dd60e38156a5c700dc03b517b8dba1422301c60325c545be2b785c08c8b191425c84c322d519168bd84b722dd18fe31f86450e0d4dce311843ea6e3181438346d98db20c6a9b7c59f26db1c343a0536b8b421d029b4c2e106354d9e393874a87eb0fd41f9870685a702241699236a4df022416983a324dd48ce9198246a6cb06943a0536390ee21142ba53618d7a1d2a9afc1ef251a48cc122535d864e0d0a9adc3e923554d6603381c7019d4d5e2ec81eaa6ab00cc224847f00ea4d4e9408098a6a31a34342534f8d861d2a1eac3d507994d36344934b8d6a1a0a985c2d103ea0224030925724d24c2a963c067258d4d2623b8098a68f0b5492b534583960f329a1c6930e814d060c285e1267f1cdc2b6533d874606bc0c652c385c2072c96151d18396474299dc0e901014ce61f08430a66f1fb43e153358eca223a973c1c700ce4b9a999c02b08714cc69528420a65f135c22051d185de4742996c4d7087d4cae2fa8684a65304040ab5327a6321422992c3e92647135c21c532188fe026298fc59f0a814c760b8815a8ebb053c8ec875c86df4c641b7531b8996140a1b7c0e106dd4c6636f8740a62f0fa421c5315805a107a989c7370ad14c463848740a61f15340a852a190b64a82986c02904791ab642686aca5ef4bdc1e6530b848a4c261a583cc8f9b03641648089053e00cc3e65307838e056a982c2bb0e814c0e2cf8740a60307fc11e52ff8ede01da97ec4d9235d4bee94b8740a5f3012c04052f785de1d2a97ac3e108654bce06683cca5e307ac2ce81a8a4c70b249318284a5df1a343a052ed8c3a1082975c83f0de121064208574a5bf0f3c1e652bf8ede01ca95dc0e5093a02a2959c61d25570fa421052a7853e0b24044924b000a1f12952c3ef07da1c1a94bc0510576129405452938362216a941c2cb24d7035401e82a92495494e077850286df142496f850486cf0d9c37f836e8f8b0b243e2524b810a492a912c0852449494604292bea4530184914524380c2490a31dc06b0c7547860248080915f037495d48ad859647823abc0630ead22ae06d92b29153022c94b48a185ae4aaa44cc06324d5225e25f9250912b02149414893896e4a92445c085254d2206168925280ef017403b407380ba01ca03cc05d00f101d602e8074831b021c0c6424580c2091204dc08501350276042809c850b0224142418f810e063a0c8c087032110ce0318432812f021404b44578116115a218c063086110de0318436886b018c21a424980c20922126c0610499092e030824a82a3017c0a8414f80be053a0a6c05f02991156045845488b3022c22c4099810a026243fc4e709010a26044828888b7022c22d428781120a1a43bc8a1112520f6450883c900f228440347df91421f7a3d0c8a10f4121864508860903722b440d47b591321ed23c8c8990f21216e45492928eab22a43aa480d915221da3f8c8a910191fbe3f887ee8fcf1fc43f347d98fe21f6242cc85b10b1212642d8848907f216c41f483590b620d2410c85b1041202e42d880a90e7222c439486b911621aa40fc88b103d2026445880890c7222c431475f915e1d7a436c8af10d9219e45788668fdb1fb4440484f8fda213a415c7ed10551fde3f687f6909b213443f47b7909a1eda3acc8ab0eb11fce45587f28f6722ac3d946f1912e1bc2447c8950de11d7e44786f080231d7c008475d8eba00423acc75900211d563aa8010a5630184958523b81f6017c91d51f1812247c28f1c5d723c546ae03591aaa37703bc8dd446d812611b2054c08d01510d1e387834688df024c2374473812611ca12cc06904b10a5e0488296851f0244147429181220a42149c0910525467e048919e852b024414a45418e1a15020aac06702a90576033815c82af019c0ab46218e1618822a3c70d0a8d150e38685428a7f1c3429f45458e1a15121a2c70f06890d26387834886871c3c1a147398e121ce221ec06b087910fe035843ea3ab0fc48ea52e9809a47228c4c06923114b9e17792708f8b1f1414252e58d2e1d02971c601005d4b86080815980ce0562930c0d924c14b7e25091b0a5bb1d0434b838704794b6e0dd815b80ce056a96cc067037605bc0aa52478d360afa3e6c2850f9a)) (q (ReplayFast.packedGroup 6 0x44d47b48445227d519679c90c9088a432aa31d0bf219a199486a546190c2221a919c97b0c2543d604680910d3208e4161497b811a0244183897784560af24abc22b069124762af87388c27184c4bd898d12ae1c5c39781e312fe229442c90f5123a25da87ac1e30b9225fa4c4d23300ed25ee309892303c6197c477898912fe0304059896b0a1213a404680911fa643d414f82a3221209b4854491d8b4a169c7d8897a91f320e42aa461383c623e4309891c8fc71c943f1545f85523f0aa2dc4e50da13ec6049808f0b2e162a337c66f1f6e11e47d8466f88f611f483946139246030405e871f0e72517c2e0874b28c21c24049808d0046009404785a103521d04a2d85330a7604e436b84a906621c1c33786130d39517ea2f8738a8c3076c2b2545f83b6510c2b2545d87ca48b2a2dc0c10166516636d8508a8af1b7c28448f9875a23e2a27c59b289d514604980912656023401380150d1a515aa26c69f0ea14d2e344934aa8831bc44aac8350a4d242e348874091ff168c25648f9924623ac4aa88f911fd241e2c8944c91f31c5c0f1890b11f21444a2c8597120d23e6049808d011e1cc444e88a5105e21642948527022617340d485a311f211fc23c8fd092ab1684046808f035204e4a2d4923872a2554a28944112460e1ca2dc3ab11cd5166049808f0a1a14442c68906a89f1a4ca275457884212ba491c307011a024416082bd0d1e1a64106838712461cbc44e885f07562534a1d894292471c5c4915441a8a223bc1ca89552882255aa2ac08d01220c3ca1f5441a8820834a2a81130682249c18f833b0fb2229c8c65455811a024404781a907b6514e39f82c0a8a30eb41c383b3124d513e049808d09f612b2a26c093011e16dc2c5509988a6199a81dd03b069e4262a25c4530ae951262888528a887024c04785932885482e38e920a92ab25544c6491d875a2472a23c5e904fe5116229866c92ab0e1c4aa54438a321632a20c08d01220f6c15e543f8d2a0b02a1ec091011a50f29a5c09301224d2aa1ec307058150ee2f4860aa87308ac16142058e2e0d4c3988205114d50de28484ac92470eac491495587562552a1ac6b50dc950ce02980a8a8631b9c3758552840f081c1048706a85f02241648788a85b01840f78754a857022c25f885a842f07bc10b413182620d22a14c0e3055e02a2a13c663052150960769423837a033aa10c59b09261d02a0fc0ed283b06fc067541ba26211248a2541989b210faa0bc6e309961412a0ac2dd055a504e0fd828ea82306f4170940f87b20f32a06c3db07ae443a5b3c3b116cd502e3089409a3321cbaa03c05926612746a0389a7080a2742a03c407080226e25a7cd4907622d3a9cbd3970cd1501636994038eca228aa00cb89075e313a9ffc0ef01c23e9a931c66524c54ff6019847b01314fee2b88454a7f3112483a53f780aa04f29fac66508ad06360d680fb03194afe95f8778a7e74a0404b534981a600cc2ec93490a054fc604882e7019d4fbe3c78120a7db128405486950a0d3f9e01b80391fce4a5c7f453eb821a065a9f4c7590ed91ff602f87fca7cf17f49f2c7290e0d1ef63de83bc8f8f0b2417b87c705054f8e16481f105360a129f0d24905f14f7e36782fca7bb0704083815ca78713449e153db83860b9c1e642b98572038c05453d983461d029ebc5e70c154f562878528a7a70e3c1a253d187224f3e0968344a79b08ac1a153cb8b4215029e4c5990e814f1e3448740a78b0e5c39c53c387e211029e0c6091f8b218443844259f8a121220dc41b003610929dfc49508494ef607280a8a7771c0c31053b98b2614642a053b78e5619829dac82f10be18243758526a75b14642a253ab8e161d029d4c239068d4e9e1198348a73f104c310539b8e1e1d029c9c5f50cfd4b962ca84650b0d3f164368818943f214c2e24a1b8b9a285e2858730941b1a3c3a04a01913a1cc24c1c70b25c9251609b8544922317e42fb802e917f149c1fe84b109ba17323f3c8bf128a1f9c4238873273d22fe9c9859d140119ae04580890cd51f9e3f393931402260c45f808313f21d2c379891093f31afc35e89e693e71afc06749e783c2074406749118fce4e4c50093a712221d024ebc139068d26fe09785409307021c04585a50b6e27e44f985130af91f9e50d939314024e9c045808501124ea44fc85b72736275c3f3858b0b0e1bf43a7874b0d3e260c50b866b10ea20844df498383860bbc45f808b010a022436189450ce64a747e247e7a736275c9d589e7272628042db87e713061d2c33889449307022c04286f30e221c7c50f8731113a206c2428407141a1a2c3a047e78116022450b87e70d3e135433586cb10e20bbc44f874f0e221c7c3988a1e8fcf021c04580890e961d44388871f076a287c9d687e70e622274437866d0dda260a9d7c23306854eb6453872ca7374e4c50085b72736161c9d793ad0e954ebe9c98a010b6e4e6c2c3846508ba1b2c177874f275b1bcc388871f275e287a9cdd393140216dc37e874f0e960bbc9cd846508ba1b2a9cdd393140216dc37e874f0e960bbc34f850d2756279c0458089275a285c365866b099e21c4418852707fa4e6c25353ad8dee4bba9d5d393140216dc50d870d0a32161c9d587110e3e287c397889d10364eb44eb93af88ca285c9d793b390e24ec644f872ca75f) (q (ReplayFast.packedGroup 6 0x44ec033905f09d6171c0b0803501ea546c3b69231024214942b1551b80ca01ac7af803500ce417c0b08072942313a427194dd2a2a2844a8f81852a3554961388ff4aa474afc04c5521894a1d02a8dc449018e030c0358ecf29d245742e0951b27721654a798740aa3f2844a8a844929ba171c06380c300d6019c2b594e920fa40ac2e081612772238c46b88d52a3b1ccc3b391e89423545422494dd09c613a42e3806b02f6068c2b58ecf22ba1d04a8c8a112a37008400989d90cb6107aa8cc70b0e821a5c34889d8944b18643a04a218e82107c508c6931442289450885e929021ccaa8bc4650cfd5456a6e806500d63dfc0c2806b29ba01947bf85c70ad54aa634d92a8a9fb14642e054dd89d253f4a6e551387ae07aaa88c66104ea09c43118f4f1e5e543e0f794a6aa1b171c2b1550b830214ec2b65507830a07aaa7ec443088e171c06380c300ca53f47ba8f5d1eee541c2e085c70a32164c2a29509830215aa4e2c0c700422712a83c0650886111c2b18f74aa0b0f9422a54fd8042004ca7e865b084153f6a7380c701861c34a7e94e92a061702a78c06900ca3d040338f1d0e4e1d0c392874729c653c47b655038b261d02a7ed4e70a6e4db24a8c91912a2084450a49d5939610bc4ea54f98e82539e01080130d26186420f54dd8b8e28948efd1df0e65534e06180b5297f057c0f549c58d261a2423749b980ca021404588b71dc612547b0496391721ff22e3c0c3016a171ca6e94e70e6e258c4dc855f03d526e603580650042004c4dc8f5f297e53d24dcc0650042004c223844329f926d6a7a8f5e934f53e44af4963a9ba1cd439b85c712c623444db855f2a06219444689b709ba008400986570cbe19744e2842109ce26e44d3496392c626d4a6952b7801e001495b4a218d261a34510550390b21722205c03900ea102c3f9876caa03179c30449c18a1e48524dcc9b9018e030c0348065137a4f5c106827b05e21b4c34f86a113821d2c8f785c0a9ff112483754e783b625842e3865f29ce2342a7ed4bf1eb953ee2ca939aa9ef01947ae54af80d652bc2238449204152be03580651dfe110c77e4961a9ba1cdca578960a9a724aca64c3ab12cd2586a6e87370b8e534c4b08963088e1124035806720be44ac0b0853b201d258ea6e94d30e6e171c38480c70186019c4db89591362052432e89b920ce170428c85930e82258ca6489a709ce197c4e254c99256019ca64869b207a084447949638e8204e406280670042004c00f85450692107c115868d12ce23cc14889c104fe413a4b0c96112b253ec4d84961a9ba1cdc2e3806b00ca53dc27494fd29f6258c3298961085e3d7aa7dc14929f553f632f89f4a9f7537439b806700ca3c4aa7bc95f29ee27b2a7cc4e912c553de033806502923c4a0a0c145028248b2a7ac447089244aaa79c0210026186421054d3a9a65372a78c34f12c153be34c8740a9db111c89e54eb823a14baa74c06b00ca3e342239176a9cf236427488e0a9bb537406180b5299a46f2a72d28d0ed6090c42d54dd873246f24dac72306f226d29c1c3e12705171e2e3839929b9538e03580651f1e18a47bf54e1a51e0be28bfc06b00ce420c8b8834f0c52455c3a4917ea9bb537406180b503d5537e3f98408a9bb0e542e3c5c72379536e06380b50a1245f2a6cc68b08dd535e0b09062a9ab14e43a05457818e02d4a2b54d382be1592a68c0b5018e533e28485030b464c62a66c39503d5532ea6487408b8f1cdc2e354c98026007c34b869b0479531ea5991f4918f233c1d788c6a98b1a4c981478f82421e3c03954c389321d02a58c7410b42168c20e45c78b8e52c406380c3016a01ac03380650cae197c284906322723d8ca608161202614ec89781eb088a52bc4d8814912b1530646e88d1085e235a2e3d4b10b8d52f634c823913a34eec1a149b580d2019c193836c8b8f030c05a80210026195c32f865d084207aca5780c7016a1424035806900ce01948319139219e3d8c89789d1088a26b44db8959137a26d42e3871b069a189c288887710a952c638f855f073252c406380c30b8202d40108013297a197c28489d1297f197421049d180ca3d8c0359139018e03148978445135a195c32e89bd13a218a48f786cb229152f606380b500d2433c32f8508a97751c450f54b98e324bac90a54b78a1e4854a5ac5c5296720e442854b18e96451ca2cc0c7016a5162a57c06900ce0f0c1b354ad8a1e52ac8fd91f4a95704749ea54a985964e22a53c2cb24511d5e3ab8246a94b07040ba8156a94707bca50c2d9048d527e27792ffa5fe209aa4ec4b508f2115420487f51021526e8eb8440a933136422054978bf61a1aa4ac49529270fac23654918e4e1d322c1c583032d523e2b88190a91b06b407d8150a917017c0da878887f30fe4383416b82d6055aa44c2d10499521e02b841e910318a4045866503ea48a412388810f860bd43f686aaa90b1c3c8df548389aa19dc1fc846e908f21cc423524f80ce493aa40c89d10be1822a3fc6bb28fb1c943a548378e460e0c39c47d9880a14bc419883710c61f6430786ed067551ee20294798bd218221bbc377242551de39383c30e9d51d62018608a8e706f49f85471880a4ed2a37c82110c94f062f493c10ccd51b6195812b068d51ae35085ed0ccd51a634d80a70581519e0898348a26b) (ReplayFast.packedGroup 6 0x152e2228447018e02d403586550a12549ca858271216503fe0fc81690b8e281c035806901fe111c45d89e313fe27b438a872d113a228c42f876509d61c94325869f0d761b4450240ff92a207e40b485c7140e183403380651f1a3c7407f853513c627fc4f6854b0aa253c439683fd0e1a01ac034889d1146217c40484eb089e192c38386bb0d820c745028a03112213942f489cd082627f24f1c42f13d903fe06380b500ca03fc7ba859f0886140c7c4495183f205a406380b500d201944f1902d1e8225447ba8443080a3e2498189fc92a305a42e38a0713c60ff44a853038a12516432694e313fd40b60b485c7140e07e422289e312a350c439948bb888a111c06380b500d2458c86f9535260614220fcc169018e02d4035806512a207e44f1950d1efe4574224840522e240b44fe41f9aa821834a7e85390e1a25440b4812f03f227f448595290b8e281c06380b50a12281439988a30eca54dc50280c7016a142427289cd0d2e068425841f991b254a403885c7140e22ec06380c3016a01ac03480672a8614245028733113a228c42f87652a6e112427090db20de182413a85e703f2444ca5381eb03660f5c8a85537818602d4035806921c61b54138953703d606841e79538aa5301aca7a9528aa87171c503865513fe1c4c2f3872d113a217ca3a93431399550630694fd0b8e01ac03295091ebd53f603580651efe254406380c3016a01ac8bb915d089245c4281859f29fa14fa4a8c1690c1a01ac4a8853b1e0e44ec13890b904ea446ca9fc0c3016a01ac0bd81eb03420f3c9418fe292a3171c4a8806b0042004c21086970ac644ec0bd8e82a05b196c2844951818e02d428180210026107429d841f12a22732783c06b00d243924a8c06b0cb6281427291708c1b05a40358021002625447839029295e40b430689cd083e1394a9f460da05a25440358f072052403c8158737295e3a1c0348ffd018602d4306856d0a6e09c413a81eb1fea401c1e792830e8212947d1460d82d2254403580651dfe3c1c814900f20561cdc8168a071176112406d94af00d23ff402d815f2a82104c4f6860d13f9550603591d3205554fe32d8a04a05b2544035902b0bae40b2a18c89d105e14ba306c7150e5a227444d885f107250c42a9860d0a2a145c01b81ef27d24a32a9ec06b205652bc0108013083a107c2ae88d309ca196c4704f0780d6254481685d91e0d407698c85049e0f05a44a884dd018e02d428485030cb619544fe89ff0b8e281c389872d1146226c404883908960ff420289e30b3e1514286921513d925464a8844502d23c1c80e8e8529a14c0e314865513fd407622380c3016a01a40338fed20263ffc818930303d60f5c1bd901d069e257a981c3932a0d3c1e4a884471e0e17642eb9030a06b008400990338ca21082783d0350bc240ca4a8c0651e0e254498185c70ad63c12981c065260554ee03280691dee0b2c77cc2751df107de0fc81f70ebd52a6396875f11354c0e2eb8f0492a3019477d81851e0913ae1fe85e50c2a18244fe416980ca170c27589510b8e05a47818efb1e0a061406380b50a06515c0328e57260505a62e185c712a213ac035806502d23df47af94572a763dfa3d0d4a9086d189e39988e282d325442e384eb0b9621543d08169113e189c399817d11c5189e4a885c709d6031c05a80651f121424a2c8626aa7706042b6870d29a952fe29c93189d070074009813d143b1c3c8d1462780d201947c78f410c521954a5f41419016229207fc0c70186019429f85190b823e3207ec2cb00b61e0c3c494a70eb248ac315862701fa03fc122875f0282226c39688e292a33a0c4a8953b1439542e2e381810ada14e4386950b2a7a4c647eec0691fb954f606380b500d214247eed0dd04ea541c0d09115079e4a0c7ee553b8b8e5422a9cd2831fc154de2e381810ada14e438680c7016a01ac99390b6943b13ac8f58a1ca9b7203c3dd52ad85ae4ab250ec9511d0613ac06380b500d22874a6d850921d209c485d803703de09d488f80d9059654c4039935f0ed645fc91c8246aa6301a487482cb018602d40af81eb03420f3c9358fe4943b54c42e38655143a10bc4fb5535a2c651648b4553192a213ac06380b500d645c4767850903464c62a97c6550a115496a2b8740a6074c0c2b654bfa3d628724a8ce8309d6171c06380b500d6254481485090a06515c03590290dc6401ca5f820d23d6549424f8fa3058a0aa448c552580d640a47439318a97f01aca9249519d0613ac0108013088a3a14a689023206254bc29b94bf083e25447fbc2711fed254681885c72a0e46fc8f5838712a1541e06180b52a0d52fe0348fff0b8e030c05a8607082618747fb803703de54c414c821b0f6a1ecc3e9876d04ea402406c82cb05ee01cc1e794beaa6302d400980a91f4e54c4154953384ea4022a98c91923d747ac399552f888a3a14a68950d20613a1601080130e1a1c2c2108e84aa5700cc4444e8389d6031c05a806b2a56404c8078e830a12140c222900d2a5b126498c552b89d654ac0be9528aa5713ac06380b500d63b0c89d9145088a140ca2b94c3226154a62e3806b0ada14ec38694d12a4f44e4a8fc445225d4bb6010801325d92846a54800b086d13ae2e3806b00ca53745088f5f29ea44ec275900f2a3714ec2b144eb942201aca6e80651ebe)))) (q (q (ReplayFast.packedGroup 6 0x22c76b84951e01213e032953b00ce3bc40da805b0b671e2c2d7c84f0b65126610e844703f20194a9d817b0e6e03fc0338ef10a9a06d40348ef709860084009842109321b3427686610c4609c49c48ef5086e07bc0059228893314dc98194f913e908760fc930307fa05ec07f806b0042004c24c895120521cdc10e85c309d2138c8e985372a32288210ec06b00ca3bfc803873700ce3fac0da84b901b601a47fe805b0042004c2d78a0324ae1e2c3b787b524d220ac10e841f08ee13cc36686610c4609c412381ef1fe90876303861d1fea00dc0f7928d043a09140af833306960d3c1cd83d7203516be2b7806b00ca3bfc803873700ce3fac0da84b901b64c0c2d2805b030a3fc492b878b24d2213c2d785690ad616642988587284201ac0338feb00d23ff401080132a7a4b540a48ff5204f07bc1224ff180d602140438fa303363fc2803c06900d63ff41658275200d280e063806b010a022c7d19495204d25460fc817b0042004c4a8449982f612642ed902a828305042254499818e02d42818499205507e69818a03130605ec035806503f214ec818cefb201e111c80941f9940607e2782d3030e81280e39f8021002605ec29b841d2606468a0bdc17b0b3a280a502c7670a4d280e501817b018e02d42d18502940705ec0d18f0482f703fc2d2806900ce0194a978a030c1a3c14502903109863d5c7c48f1d1e820374165854d117209c4a458f33245607bc122834f1eda178c06180b502f6544a818c06b00ca3dfa502c60d140a01ac78385a5223609c485c85e32a7d281630685a500d2019c22390e92106447c13895472176178ca984a0380ce40c4aa48a03088a550c8b68a0520e945b607f8a032a5e40c4a8d844522da06d42229543018e02d402d93190a0a11dc815937f01b2551c0378271216a0dbca7e8fdea2db01a481590de940701ac03490e500d6019c83e952f206201ac50193811d6a260a501c0ff036a40c4aa480c7018a02d4035805b003e0b2c76791b1213a457498c836f140614149be8fe322da1a3425f8291270a552e14f9100aa93031c05a806b0a1255247679318aa93031c05a8509088a550c98c55478986016c0da854d1172000e06c82cb10b61ff43b5800300e5546e07f80c7016a546c284945900d601a4033913b20ca43448a6854d0c5219544f8551ba06201aca8d503180ca40c47b255259cda5492818d52f01fe031c06280b500d6019c0328013003e39b47ab8f7f1e3a153498c85052a6a1a6c34684a12862240414890311dd954d60328e6d0e8140c696e8f2aa0574c0c4c14f0580d63c14815844720613c160328f04aa5f019413a8f650c1a031c05a806b0dc61424a8dd13b0c1a1114aa19131140b42748d8460d80d6546c89d854b888e4512216cecd08923b1a07fc60d01fe152c2168a05088e1114a9795352a8e09d48a25547888e1114a9795431306551613a9130aa5f54bc8b385d122c554d62168a050c1a03fc2a59534aa7307d49145535888a550ca9c9534aa874c0c7655539888a1d0484e85d922cd54d6222844700d2019c02d8021002643a47699163228a420c88f874104e203640bd86192176107c01b84770d3612947f282a92a6a53f2502c60d01fe152c2168a051e0e01ac033805b0042004c89d907d22e23b3c22480db22ba54bc13890b902f600dc3a0861904ea107c88d847728421a6c25282cb22da3f8c25a9538aa830b4492e4a0581fe152c2ec8a04a13b031c05a849b29ce14127e0c0d900d601a484e8fc1006e0aa495f888a940b01ac8bb442d8a9603fc306806b00ca28142168f7eaa730aa4a9bd53524a110b6a8d806500d2019c02d8021002639b478e8f411f12110c7ba952f04e23ccc0f7817b0e82186413a841f1eae11dc252869b01ba0b2c776803d055210b4a9ac8c5028e2402a97c021002614f4a94c59b0839546e0328f64940b03fc2a585d9140954363d987d0a77b004c9de950b8d2a1d02a7ec2cb03de0aa4216d251013610b43bc94e3a4d2091a79ac06900ca0b2c1648f349dbf0314032801f05320a3c7958edb05363b7a795c29f05523caaa18c9f513320bcc480536d8d821d32981c02100261c343858420940b01947c64983818e02d498c8741093614122a5c0ff0bc2260c30680650042004c50293031f163d9c22181810a963dda981c5d701fd2206168806511013de625b806500b645cc7a3808905a2216c3ba930326da5444440c6d7138a1b847bc8f7111023d3a9b6c0c7016a019401080130d2e1a6430d80a908de3cbc7728f71054611ec04d53038d121a2ca885173818a019400f917305221a2434586752a22022c7b851738d321a5415b9511010a3b928afc01d00261c3c8af5165a7360074009936d0279457e386813ca0671cdc0c08568a05b19ec14b4a059306019403580ff0bae3e024fec2751ea1260e07f89fd1305280e06380b50dbe123428249fd888a11242f0806b0bae45ca4c1c60d01fe175c01080131306111c4f1817d0a9714ec210854b0839278e2f09164930701ac010801322be44f44a8c53b084210740c0854b8d2e3a0a0fcc021002610844c1841c82d31a5c8d140ff82d207e407f89e313fd03fe07f85c70c1a546c30681f901fe152c06380b500ca25447ae84432a5e3d8a4e6c0c7016a54ba4a8c0ff0b8e5424306454b8042004c2a5853b2065) (ReplayFast.packedGroup 6 0x1ac034806700ca016c7308efb1ebe3ce47898f5d098606d42a683e128b21b8c89a8f4d0c5210dc40189cd1dc6069c98c4181800607e4035806503023d7c7ae84431ec506060fc8003117a05ec0c0849925211f362218f3e8b5f3bac2218ee489e73d3c2218f548933000c0fc817b01fe0314035806700ca016c00f85c3093223743e6859d0b5e3dbc78b8eff0bc21d040da8f7d034212e47738085007e035c23f82751ea20b2c27992510d9e0a6414f8f831e9219cc14845af8b3a1f340338065098616bc77e8f15036a17843a08f7303421cdc772808501ae3de48b9803d1e8e3cbc440861b2a2116be2f084430986170c032805b117a23040da854d03423bac13a8f550b5e273604282cb01aa1e2a46ec00303f205ec03580651ebe3d7422185e11ec5230e06380b509424ef4282454985961522460c06700ca3c542218f1a917b0194a578f028f9b019400e80130e1e1c3472b818102791916a0186d08a930b447a14499800607e40bd806b00d2019479e8f3b0886178479f400382f601ac0348003093211242a490cb1ffa438c0c085e111b91526001817b00d6152432287cd0bb622f475f8740917b176c03588bd1d0e1d0245ec18122c91f36322854903f205ec3e688b7818e02d4281818523a623748d2884f8b4615123e6c00300d63afca6846458a921264224800303f205ec0359139205210b40c087370e8214e42ce856c8a931264224800300d619142a481f503de1f3413890b68f9b031c06280b500d6007c36f850504e21a6c34682912141191624c844903f205ec03586e12a4d153e3b580728a9305ec39b827104ea1264224800302f601ac37090b7223212642248067000601ac0bd86e120f600e407f85a5018e008406c82cb0a92153c3118651048e1eec91587770dae522c25f84c70c8a45d4338846f08ee125c7f087618552026a370c5e128ad1b5e46188bd08061ccc45b889d0d1a21bc9ce88c08a93031405a806b0026007c36f86890d261a5436b89c50a91153e06380c5016a01ac0108013003e198434b868b0d32141423786cb0a930a44054916b22ea43fc2a78fe08933000c0fc817b01fe01ac034806722564084763906f21b606d424c915b01b612e439b87610bba1d042a4884f04ea1b8488982cb0f9a0914123834f0c46454433083d70d3250c2427c06b00d2213c86d454981fe07e4001806b2256408424c915b0972036c033906f036a01a486d8549029209d488982cb0f9a0914427c1ef04e242c23e6c06b00d2436c165805b24d2495c04281a11fb51b86035806921b6031405a8013003e1b8434486930d2a1b5c4e29113052202a48b0915921f63f6c0fa854f8cca1f322a4c1f9000601ac033906f01fe15242a7817b2256408424c876122b6177476387410e6e12e40da818100d2436c062801f11c61cb444d81f7109e1a2434a86d7138a237c148916122b2199487d484f916201ac06d806921b6238413a84e52226234ca5386970c4619823b0c7372a11126603581f9000644ac0bd9021018e02d43b0850328ae01ac0c08ec729aa3a0a07ec8a30e65000e0fc817b00d6111c24c80030bc2549a001c00300e2111c22280ff098607e40bd806900ce213c83990dd036a153439b88b904e209d407e484f89321d862f0817a8933000c0af8499088e11140fc817b0ec2213c8af88dd1fba42cc0d183412995237606380b511ba14223b0c06b2a4e3af4a6840038932111c22280ff098607e40bd80c7016a01ac034806500b61d840da854d139a549c86485e10a1251643719135220618a406c8a110005273607f817b03f2111422384990ec201a44e681811ff609d4aa39004939b03fc0bd81f9088a111c24c876112a3153446b48dda2be1cdca5f856c909f3a14a6890228ec3031c05a806720ba41cc7f492d10302019c034904709f61b6c83b8629139a237224cc447088a07e407f80c7016a019c3b0849911ae53042a690730caa141224cc17b03f2111422384990ec2213c39b85690a72457c06380b500ce254480e907294430d2c921495180e205ec3b0884f0e6e15ac223844501fe130c0fc8069036a153445c827104ea178486e80fda16644540f780fc909f111c0fc817b018e02d4035923f2a4d1d860bd81f9088a111c24c815f0302111c22281f901fe031c05a806b00d2019ca93905d21921414aa386e322051266742902308571784a6840fd81fa10aca5341f9802600840fc841f0c3205ec20e821d8a6e3c120fcc1f902f6087429d9032843b03fc10e817b03f212643b089510a9a0ff439b884f089e20244518a038e6627da427c17b03f21cdc07f821d09321d844a8854d036a130c0348275109e280c24e84951ffe4024817808b07ca03f2501c5e11f4d213e23b8951036a09d42f0884f2011254603385e11fd91d8624c821d260603fc03387610a9a53447f64761893203fc10e84c303f24c0c0bd806900ce1d8439b94d11fda3ffc0da89511f4e125481783e504ea402404580fd8596036402d800324ae057c037925501fa10dc006824124cd254698194d108ee54cc427c0d3006601a47ff805b29fa3fda3b0c06526063c0c84e94c2893303fc10e84c303f205ec0338065088e3bc42a6849908261d842e191d28ec301944a8953b00ce3bc40da847700b6213c27980dd1df113ce3b084f2909f13b44274951810a)) (q (ReplayFast.packedGroup 6 0x3fc223806720c603d403490cf0eda48c43b580352282022c1f2942d215216cc976442d82421db43bb876b101a000c01a80ff018e031405a806900ce007c1b7842d208a41947d785e10a061424a2c847709121b3437190690136418482984c50c520b3c35586650532198c148904e885b4c0c06380b5085a1784281952d0a1110b603280ff0006044c033818729a217644a8914a856706d42a6814e824303fc2238445226244bc2f080ff088a01a48648447225e1dc43ea876b101a48e406380c5016a01ac032801f0a12516436686e3226a440c2628629059e0be492e86ab0532509c87840ff818e02d403580ff02423afc21682b329ea44e42f094ce856710b4001806700d6048482f80ff02c200d43d6913901b6153c09080ff0006019c035905f02c203d401a842d0f5a44e406d878f0bae44f40da84b90fd2177475f82b3220a0f643ce8740856701ac03490cb00ca016c00f82f10596216c044808521e63f3c13d82b323e11e3e09080ff0006019c035905f02c203d401a842d0f5a44e406d88810a4a1e3a440c0210026108432e85628fd3019c035905f00d2432c02d8367224a0b5c1a788b324811eb6033806b20be031c05a805b0bc20dbc281850928b23f3c24486e3227e0214069913700e6441416784c10ed61db442d8777036a4d2489e442d80d644ec090c06b04ea10b4090911a89bf1ddc04c4121885a048400180ff006a01ac010801309be058407a8f0724c21db491887b304e242e40f785b30842181c153821a8daf008400984e18b66107226fc06b00ce41f21b7d303018e06941b7442d8242000c07f8275006a01ac033873704e210b40b0807120aa40fc3f4906b09be3ecc270819b01ee40e226fc06700d601a40b09049030a00d415481ef059649ac26f83cf0ef21ed49348217048a0ccc1a5839a89c3019c035806920920b2c981842b20f602d402d801303361b5c81c87ad247a021c0d787d50f0e138425a82f920f20a6424a80a88daf019c035806920920b2c06380c500b6007c0cd9039010e06bc99e818f20a215bca4a828f20f20a6415b84b524460f3c36b47e980ce01ac034904904e240fc0f782cb2606008400983d70fd20d2c12287bb0eee137c7d986d70c3217be252841e89bf0aa404b442d81fe000c13a806b02421cdc0c2803500ce10b406d80730ed61e5426f85ef20aa03d49bd940d221e541c3f485d70696447436cc1b50299137e035827104ea00d403480672092431407a806700d601a482480db030a22c402d80730ed61e5436c90d7059a06cc42d84df096a234c7e0849521c11b66033806b00d241241eb87e92a0e0d2c2eb814d036a439a2f7c0db11c622c401a806b00ce0b2c930876b0eda1dc43ca92390f661f5413886d906961c5c39688a310d61fa444081ef048e22e483580f5285a17bc31693df0d9e0ec417c48b9a4720b2c0f78247116201ac033805b069e22e431685ef0bce50b410d80f7055240e40cd8fb291734f7c25d83b910b522060358067207e42b407a937a8fd3031406186df87ae0f3236cc8cb06f60dd4463442d81fe01ac090930308561cdc0c288e307fa09d403490e32232112c16580d91012228c138872d216e1c5c9af412181fe000c03586df0db21cdc0c2856b01fe01ac00186df0db210b42ee874103c603fc03580030dbe1b642ee8737030a1fa40b088e301ea00d408988cf0e66226c440883911aa04842a2878d0a1a1c1446b87950e2a154c0da814d069622de1cd8271068d2206399889d10be22041d888c491031a6434788db28f6237a3f4c06b00ce53fc83d46df84ea01ac08980c7018a02d400f87e908564e0444085df0a8e22dc46186df0a0a1a5c34d868d052222e448688fb080a457245cc06b2a963f8a45bc8810bbe01ac3f48740910301aca6887e98e1a4d04767479d818a02d4010801329ce0c6c34d8699083d1b668ae844922e11b5e96795068b67149409044ed8a6e107224cc5950959054624f931881ff01ac03280031ebe03fc0a843bd811207d43ac415180d601947bf80671e2e03d424c9507079e019403580671e2e0f5c7b581b300d23cf41ed8f5105960d3c0a8879d0fd20ef224cc06500d63dfc2e185e10bae3df47c088b913fa019403580671e2e06d425c80691e7a016c16580dd0b6503fe032806b01fe3dfa0c0c02100261664a9440ff80ca01ac0c08f7d01fe019c78b80691e7a3d7c73380c70042004c24c8149028e17742eb8f8109721cdc3a086d90d361a6434a868f083e11bc7b78f7b0dae11e413a866113b23d4431184ed0596490a36cc4b900d201ac0328f3d018a02d444088b705960b5c16c8f51281a1b647c148b7916e01a403580651e7a031402d801f24ae49a4958828f1e9122de062806b00ca007c044808b1e923dec33a82909103031405a806b00ca004c06b80dd1dce3d44054869307b60c6a24cc49900ca01ac07f8f5f262616642ad806500d606047be8e670e82220446984e511c2539c4e28f6f08f23dea440c8e30e2a01ac03280c5003e1a5c34d868d11b6231446f82910bd23d24150919a8933019403581851ebd07e62cd9342830303fc032806b0bc23dfa0bdc7010a8903fe032806b1ebe03fc0c28f7e81ff019403580c3016a3dfca66856a800705ec0fc84990302000ca2b88b68007031c24c80b50302142400181f901fe) (q (ReplayFast.packedGroup 6 0x48ac12344eb8baa45ba216c7090ac50ef61de878287a70a0c945942e86a30d2c9ed414d80d201943e68f3a82431ccc2888a048187000c07a804101fe01a4090844702c2030c8748275223e036493082cb0ed61e5491c827121764d7c0f78247056645fc8be40c3829a030c2ec80030242058407f844500d2437c8b395452a8e4dfa0a6c0c30bbe03fc09084452a86260a061c0030242058407f804101860d442a6814c86a303fc061812100060584223803501ea010403485c711c60f4c8748393134609d488f926106a21db21e9c4452a865342061c0ff02421114aa180c7016a030c281850907a654b445d43d381fe048439988a510b2111c1e9854d0b95030e07f8121088e11148b180030226031c061802100260f4c217854d0aa245f439685c1114a4ee442c84210b8a19444ff43d3824203fc22389ed06fb1ccc156c8a510b217320a6c9f70732235a090c121008203fc0018065055a3e2422184b71eea10b41e984eb06fa03d4032805b029a49043cb8085011600049188eed1f0e125436b437d86fa01941568f89018600740da81ad29d23ca42db819687a7000c0908065055a3e2407f80691e820d3c7b6837d08863dd40c085e329e21d24089806b03ba5304a9a864b29e61c042a0437d808203fc156800301ea04840328f89096e0df406280c309da3db4984804101fe0ab40328f89000603d409084b706fa13ac06180b507a607ac216805b248206d4a8a838112bd10b603480651e820b2c21644eb80ca13aa276c06507a601a47a0805b05ae0d3c0d9924109d70374216c2751ead0f4e04280871dda066c794437d80d201947a0805b07b60f5c7ab8f6d059603741a781b3248222c41be88b2855b019407f80b502420ab406385030b4654921a8d231075e047a156c0650bb23e342a681dd11ad04860328e6d01fe000c08980c3016a057c0908f7508863e2415681eb0bbe17642a38f8d0a9a277c2008405139605a44f742ad83c65342090c0650006057c73680691e82010408980c3016a008400981211f120ab40f583d71eda0d3ca58806900ce1cfca7994e70a82269c37e870506e10ab600181130082019473680691e82019c0108013003e060415683db07ae3d5c7b68741069e53cc30c8541083e1bf43829197094a0dc496e8edf11d10ab60c080ff00ca000c089804102423e2425b80691e82016c01080132a6a09d4a7994e70c323d5c2a0841f059603748d38477094a50c47768147010a00ec92d412180ca39b484e91b1213a031c05a83508083000c032812100820ab40b08f64855b010403390648083000c090806501fe019c0208f131d161114223905d07a6535a020c0030242057c07f80c3016a01940b082ad008215347b385d703d625842b542ad80ca398407f94f7088610ac7b1404180d20194090800302c23ce473083d31ec60ab479681ef0082008400984eb083a107c29b8619085913ae090800302c211dc4dc80f501fe019402d85a3085a12942498ee31ec2035c04c83e50eb50f4e06380b50dc217841a8d4c30a050ab60328121000605841a88ee3010a01040348f3901fe016c0108013096e035c30e92ed083e11dc15694d30bae156c7b3899913ee02640da87330eea229c42d87ef05960b5c1e942ad80260084090800302c2187420f847725da14dc03283511dc6035c07f84b7008201a479c80f5018a007c1e7842d0d361a3424982911ec209b47a2854907ca0ab47a6829f0fa20bda216c0650242000c0b08e610e810d4603281210006058473080b506a1010603281210006058473080b50076010c0208ee31eba3cb41a8c42d25f5048607f800300ce01940908f1301ea13b47b184b706a206d42a684eb1e9a1e3c306879d00ca048400180671e2603d42768f6301fe110c7ae87930f2e48c40348f391cc2016c2d994f325da3cb40f7875907ca3d84440c4910e8116ce03280671e2603d42d947e98aba235a306c065024213b43068f6301fe110c7ae8e610042004c3d6c41d083e14dc512479d8f261e5c918812100ca03fc2768f6308863d7400180671e2603d400089b908ee1b5a275c06500ce3c4c0348f39059603744b143518242019407f84ed1ec6110c7ae860d00d23ce403580671ece175ca6e835112be0d9c3a487471ed20db431487030c9627fa1a8c5c7140e01947b380671e2601a479c806b069e0d447ad872d113a1d243a3885f1ed218a44ff84eb0c951e4e090806501fe13b47b184431eba183400180671e2603d40348f3900d64dec7ad82b31ece175ca6e85c7140e1d243a38f690c5227fc325870309d60db4431895f11460d44396478f808209b479644ed80ca04847b280c7016a1784281806502423d9473086e123450ab6042806900ca3ce4062805b003e203c3bb8759077a115c0f78f450cc63cb41488299055a026c06a8f4c89c306043a041218242036406980ff088e1114270910922060dbc7e444e18242034c07f8445018e02d427086e30a0a1424276849d0bc244c2276c5e11fa91386306806b01fe111ca93812101a63f4c216800300ce418c07a8069219e3b0401a826d215207bca9080b50042004c20f80a90dae181c14c87930f6e086a216c0210026128c2764121800600d4039876d024210b43c7800301fe111c033906301ea48c43bb80350042004c2708477092a02647e9478f8006) (ReplayFast.packedGroup 6 0x11023c9c47108de14641f585448f1f18a42d74579890615e4212476789b60ba4067457987661d9c2bc808b010a1e3c48b8691121e4e7443a8821090a100c47a478f8af2022c04286990d2a284c9ce88751042121420189c68ecf288c34a89148eb7139c2e246e1875e0eac4b24483884a120c1d586e10d1e2612370c3ab076623b22ffd4ab0ece463a2e5c5cb121e1a2c48a45cb8d321a3c507448387560ecc241869911d9120e1d583af0af2022c04280890b9619b443a88212742120c272897d03c626422e5c5e9130115e62bc86990d2e17fa2bcc57913a61a6c1d9890e8af315e42e586e10d261d5e1d989168dc3172c2ffc3b311ed172e34a869b13b515e62bc83b30b961a6c4d445cb91ea15e61d985790d1e1a3447b4579876615e434d8915273a17a44388875113e218442c947b0c120ebc47e83fd11e2172c48d83950bfe156c484860d89d217322ffc73f0c19172e3978715120515e61d5896c884b15e421288e50b9624c434b868d128217fc4a546278ab61ce22e5c42511ca24b42e5894f0af21b844a084030c4d1b860458085125a172c4a784e509062064436868b129651ac36bc6510fcd189e045808509ca120c40e8861054e1842212c92d0116021434c868f0d3625044a58931080610949ce460d8a7e1bf439c45ffa73a17a443882a710c2182a2e5c08b010a172a2bcc08b010a15e44a785cb8d121a4c348894b126225049ce88751042189c24245798bfe252c2e587e70af24e7432889408af3172c3f38087011621d44378849110a1b4c34f947d0b4a15e449c85b7127a1834498869b0dad172e2ff894b01161a842e5946a8daf2394315c3ad124917fe34689310d1625042ff8627880624b2306c4e727421b54410888c8bff1a3c4728085076224a4346893101161214410888d0daa139c0f1893c8bdf0f0ca4845cb90de221436945c78daa500c39945b38e0a0db22d7d2b70ead160e0fa94888aa30eac1d48a468a93143c2ab450b8b3215020c0c033030113ce087858289c307bc16b8244885714642c444298bfe00ba1b7c3e308f2115217ac6372931060606993f300e505369b383cc81ff1a3430084630cfd030e2ce950a80b7013404040418e26179ca40872e803f18a4a504003818e02d40348067000603fc020801f00b6030c01a8445088e413483a908306de09d47dc905901a60534281945908ee421c314827120861d8493c94a2829b016c00f80ff0186019c2239083088a41d484e8e8f2361030e03380651e39016e0338065003e010407f80690042004c061814d1cb23c34215950700b60f3c1ed8f1123a609c429b8f0b0e824a0c30c85ef1db1053606380b50042004c222814d0302140c3d6805a830311140a680c7016a168c99384450b460604222814d018e02d4993844700ce01a48258fb704e2541c13a9041079e4a0c82b4181829a548402d414d80ce4c0c74640c38bc2019c032801f008203fc010801300b6030c39b818504ea3c440c08619083e129434d82711db23c2c1548919118a05344804181803e03fc02d930309c1053638a872d114a1e8c0b340c381fe007c02d8041000600d4223873700ce01a48258181260600840098271208207bc13a905701b20b2c3a094e70c32107c3308477094a188c7db824724f21d8202dc067118211142239072803f03fc061801f029a1114223805b0bae0bd44f1405b818603fc0a6800302c2154402d42f5800605340b080ff0aa225420a6c003022603fc02080c30aa2007c9488737018e019401085690e1a16642a285190bc2175c17a8443096e3ddc0da854d08521d040a6868d07ca11d47b8442993d6110c06380650042272c2368f7108f615c42d7819b1e490bd62eb80c700ca00847c58f73036a130c2a683e113d605344e5846d1f0a15c423e8f27033616ba0a6c14d00ca1d0434982750d2e1a6c4fa84f30cc2240431182f50f41016e02d856a843b1a5c3859192803f152402080c30e6e007c981855101fe000c21582710b66058481a8429043a142c313442982c222c401a80f500d2175c3f484290a9a43ac85e942d0ed6498413a91208b670104061930308561cdc00f83fd0aa203fc032844f1012228c2d985d71f16153450145b3a60610ac13880651e6201a479f87370042004c2b695070a6e1d0413a83cf0c323d54941841f094a3baa2a4c04101861cdc98185510a9216cc2b685370e82539c30c86608b67030c00f83fd000605842278809114601a402093030856019479f873701fe175c7c5854d13e227dc315872c8a931544a6080fe877b1444293421d8b9a2362062c8530b99016e4a885c6803f154406180412522007c07f8447018601040c085d700b612dc981806900ca1cdc138874129ce1294249861904ea198476e8eef1db63b847748623036a07bc06e82cb011648a202dc1810042004c20f93031449007e07f85510186000c07a80410076087494880210026007c20f865b0ca2275427289f5085e286200fc5d701ae025425b844709ba031400f8477239e1a6c3468291010a01a4032805b04e209d42d98f371eb23d4c7a18549036a0f941de45b380ca016c79a8f2b2a6d08762e580c30082154410e85b28b97031c01080130926536420f45b3a60653cc01080950b66004c440841c8b6753cc0108013083a13748e7933e8aa3030c0c2804089db))))) (q (q (q (ReplayFast.packedGroup 6 0x50ea83bc85f105e50ec83b8528a1bb100c02050d7876228f2862c71d063e1bc285ec6bf216f077c067484190822172811c71d2045421e1bc9086a0a31d7c42e943a9d17231c82885c08af715ec74550b381264a7a1cbc5a1072d42c618f871d10ed42b6405886490c3218442a506f80aa4c321cbc3970dfa41ba850cb63180d42761d98b6ea10f04e41a25077822608341a348d38bd21b4c14e82a711a641aa7a8c3af1ea1183e1fe860ea0af415c5dc506f825e157c2a0506b8bd219a282bc3b31659415627494ba923313a4a388918a0a3481426d88c6a09316f422e858aa08f0ec45ab4f07a716211e42386668a4700b42914a258a5a2544a3c4a23943e3c1a50cca23075e2862511ca251765281e5038a229e0f3c1c5d34b6987622da2591cb23175d287e1d78a1ea0832194405844e8a5f044c297503fa54a107a81ccb1d07662ea22bbc5130aed3c961d88a388aef169c7928576a06b101c1de903392a21842777c4071ddd40ae2728480a0531c64811c50f28813e0638a8f80a04316942aa501d89ce173280dcd5707622d62804c00311e5401e0658502a00b1a7c2d28a109fff03341748ffa9ffb136c2e04ffb8b821d427fbd4c70b893fd6392874c9fe3032c2834f139e26461a4efc9df0ae93fb620084e3241a0ef27f5c85911193fa67c68fe780a606a27f0c5130b4e47d27eec45328d53f6e17986d29107219c4414fd789a611ba7e2c40123d13f0608e94489f731444229840109c6149c240881f10653ede38b921907793ece20083bc9f5f047454f4f8d835203840544f8b8a22464277ac019005a10722f9c70b0be64f9276cd3970e5d3a3676c8e8c975735341d78bee941f283c77a8baa9f0f1c5c3898c749f0b18a4a534f83811a024c05980c1286d3e062f686a11d053df600188d09ef7055c1b34f798bf208943104f7789ce13a45de4f7388e23dc626984d514213a167428adc9edf17b435086689ed71c5c38a8b7e9eb30ec456a4f5595c20ec45d64f5389ca19127a8caed07622ee27a7c4db23953d2605980bd03d53d1e047808d03513d0e3988f3f8e2e1c546224f0d8b423c3429f4f3d835203840f54f2988a63ca24f7c9ef095d3cee26484749e6f12bc072850885230b741484f3589b61d32798c0cd0b813cbe34f886f2339242e385890a9e5b104c795c3eb08dd3ca62d389df230d36b627384e31b593c9e8a1913308fa3f5a5b1c3b316c515ee1d983af164906260c4857a9e4b211441e91f49e37154c789c83d1089281e1d78a0686070c0c13d4e8d9d1a2eea786c545025e15aa785c4e30b893c1e1d98b1a9e0b0ecc5944f03885e052482f4efd80b23bee02a85449df31a549d24ef7a81251e277ac3b115bd288e5118aea9ddf2554a3c4eeb880a51ec4aac95510c93ba62888ee78a1e384248bc407122d27d64fa872c9dcb2ed41d88ae89dc310142934edf875e346276cc3af1db13a2e7458bb09dbb0c7ca544edb880e4ed276cc3b3165d2c8e1d98b229d1b0ec45774e8b87622b92743c3af1acd281650288649d0b0ec45d44e83885e1cc4451886b0c59395e2f387132335329e18f871b0ebd2ede18a83dc964f1ca41b64a2587662c9a511c3b1176d287e1d88ada94330ec45734a17862a1b92509c3172579284638f874a87f30fdc1fc4a0f875e0ecc58f4a0787662caa502c8350a5d240626489009407101c8f449ff845e0afa4fec5110a1e38324dbc003136d27de43e88f693eb2274421918693e31c8432549ef88ea132425849ed942e17224f5c5a70ed123064f588c0928b167c20a894493d70ebc1d58c9e93c7000c4e4498f8006263a4efc843143d23ee1d588fa93b700ac00d813c93b30ea45cc49d5814e274e45f8732939b0ea45cf48f197360ea45d848e991d20eac47849cb875632a24e3c3af138b0eac65349b990e64e324d4c3af1a95269e1d78d5e93470ebc6ba45c78f9a0bc426e85c693331cb444e88bf10be1bac305820d11b1264608e927493070c2c162497d90da220a4b1c4dd0f9907360e680ce917f168c44e88a5105e216445f49618bda1c4ca54495f8e4a17cc3254951906a21924a7c7250c95252e38993b328d524f644e8732923721bc48cc8850da1245e288938b2402149a48ad3b51139243e02c8420921b506c7b24909a3fe1cba481c27107b9240626a86e491fb486429748fb875e32ca47bd27d176d23d618682c491e30ebc65148e9972a0ea45d548e3819207aa470c42f0c59237e43b88710cd9237620291e891b710e432548d9860e0b1246bc1e70ad123560dc80ce91a73f1430548cf800626b2100c20105ca0a5a465c3ab19e5231e38f874e918b0c2416248c3800624aa460cba707522e4245ec0db293d22ee01a8fe69173016496a42d3835e0b4a459c1af24dd22c606a924a915f018491247c581121f12456c3e32939225e0da88969153035495340eb81d64782453c4bb115d226606c88ac8a931c542a44761807a1d8244ac1b1291d222e07293ec842f00dc10b488181ae4c8243ac0f1282d20861709424903b035c9aa47ef897a22a23f4c2d511311f46019889486df12d41b747cd8b464aa23d6c59b28a105ae0dd816a872f0e5c48e47a1820e52923abc387274d15e6069888a89e71a2c9c941c5838a13ca1bbc12d06ed120e172919e884b109424185790d121a3c3ab479d8caa) (ReplayFast.packedGroup 6 0x18c78b528fa51e4a32a81c70d2a05554e38a85a723d94ece02393b2908314442f484070c12114c4205409a81251eaaa8c0570a7d47f68f4850f23f9512e289944aa55f1eec93487b30fa64abaaa7c5a10a8955361ba935c8d671acc9c3478f898a1e3aaa5c0d300ed552636584db0e9d551e1748296aa8b0e8c6725543899610faa9fd3c50e9d1bbe3778556877f07241df9490a807500c36a553d8f6e1df29e4c70d279154ee013841eaa6f03ec0c75535840e0a3aa99c4d3292554c610391f0a51f4a3c17b552f87ca12f42195529806601d2a93c7170e2a3162a8dc0172a35549601580170d1a1a2c20f552187562c5a0e4c1c902b53eee04480871f7502c616780b08f8f07c414d87c6aa3700ac20f5519805a00ac19892a4aa2b0224164829b2445544631181ef048d542607381bb03d5541e0dd8f3c8383041c0e054ff809204f2a7ec0e703d553e60ad8159016e005c04054f78016003c91454f387d63f5aa53c68b294d53c626386b0a9d3487413d54e78d2a0afaa72c5910b6e1622a55c82f2955538606c94e100ed537625a84f0a9b30eac58354d780b208f2a6ac5a50b0d534e09c9212a9a3165c98854cf89a611b2a66c1392771428e38790a2a9971a3498854c989ca100c36894610c11421e1939086a98f197434e46b792021adc33f526d89fe49b20a0c1410e59530e2358586a9830dcc90954bf86e64d72a5dc0dd0972488aa28c5e910c621cca28860a9237246c33354b180b23ef295cc0dd25710a1e06e866505aa12d4043878324be0e84143529980ba4a62a57c63d235d4e9e0c793a700e952a625e83e508610826149828f041219fa987c1b5261d529e2fa8680a94b1ad4340442b8b2610aaa50c55f237920164178804a25343441a79128a93f036403b549d87020d9a121c2430c5d5256228867e937f16844df48c39186000ca64548f8cf611baa44c50f0aa523e647c918ea807500c3975481a1961534869545f8e061bec1b65459863a1d7a9f4d3e900ed5146835820d04fa0afaa1bc6b509e550c61038296a4ef07bc93b84e0a47f029c91f50498b2a41229cfc697273d1d8606a8760a3ff165c8ff416b820205aa920c06129c912ae02f9240895312ac39f84a8a85f112401c8074a7a34af49e8542d8e3e1d2c17788c6a84f1c34a12c5691d85508661c83ab17111b2639286c90e991ce638f85610e71506e1958344a82f03bc93853f3a7e6078c627540d841a18429f9c3a918714fb60f493c493e71af44f953e788ba161a9f2d3c50e9a1d3c1ee93df85c6507a9e2c3c7078a033a9ded0151eca058483248f5813e23d2941d10b21563f5494190d086e3023404984ae86d70dac12e8370a767037c05453a78f4e1db29d2c03b115d191e3238706a72f1324281529f88324a7a9c9c5190a3a065a9c2c5a11e8e04bc7a448e38172238a9afc1b9032d4c3602b813ca1df02d4063850297ff2f941de8bfea1db0b0c1628301052d429e11d930ca1470c9c9f346b98d724e143724ad787522b5a84fc4110a3615127e5d0ed28be427a7e3d0f722160a7c7ea4fbd81264d7a151cfbd21de3f2c15190a69f7b3ef414d82a91f8d3ef67de829f214547fe0ca91fea70b0b741718680a00f02dc80341c18382055a440c03f11014dfe0e0810702a94d9e0e18196a2eb38448ba8e22a6bf0fac017535587660eac5875349819a0a3a0a7c0f5029d4d0618782c4a67f10046da533d85ce0a5a993c3f708d94c861b6937506d144d62cb8521032a44d47eb858ca26b165c912858908de06548eb4ee7a26a3b9c6fc531383261622986d1a9257a049c1a253098a324892981c36d25f7042c38352dda21642ac14d90f6a5ab1a1435c828ea59f049c01752bd86520cac017529f88224a7a954c32d25514aee02992baa5530cbc01752a7899a140a94fc13924f54a460df8f3ca4fb138c2e6527ba8da0d1c194802ea4f3149c1de850f1c1549d609c834891ff029c47f526f825a0d22930c4e5230149761988706a4b7165c0c9858c820b1c8c92541038206041438352518176032c0f5524b865e0da20e6c1d90399441e883847b1f9148fe2d1937ca44b165c2c3520d86420c7c61948b383ea22ca8e7c4e3239d47fe2908588a3cb13a46d68d86a39f10048b151b18d1e469e2ce8740a34b027c18682c0a33f147c23751678046459a8cec3b31185466e6278a8d0292355a8ccc5e928e905962228164a32f09f4228866ca2ff0fa421e517d8bd2199a859c4d5216545d62298dd6a2e714442878e0ea0af05248324f519ea2415a8b6d10f068545ae288850f1a9d45462039150a1c7101c8715167802a04f47a351658a261d7a470c6a111c11f6608e87d8a2bf479485a50518e3a17a4108831f20a1456e2b093c4a2b348bc9eb5151880a363a8a1c4072285417639b905ca29705248385143880a361a4fcc9f90e9544d628885131bed234e35088d2885317f42145125905a14a2890c5a50ea144762068544a2330ebc59051158d3e1d2a07ec0fd0c1523e647c889aa22715ac2a0510f844608c401744b18d2612c2882c7150e2e31f2881c3af170943fe93d84eea1f71fc43ba40fd90c603f2879c29b20d5234e469888510be21bca1d90f1854241aa1e9c2c907a543ae06e86cf059e488276ec7171db9439e1d98b5ca1c71c74a204f43913a3d0a870c72d2332)) (q (ReplayFast.packedGroup 6 0x572c0dc81bd1dae3e4c7cf808705ae1e02b05c0db2c05582631193731f46032c21f5373a6e64b4c7d384b72bae3e5cae581b9037e06f476b8f931f563e7c06d854d1141581e7d2862327854b4e9699602a6e706ec7c852d3819602dc9b98fa925a63eb2b02c0d92c07572c76b55ffa62e3e8aaefd5df1f3d4dce7d4848500ba06ec0dc81bf037a3e447c98fab1f3e575c7ce8f972c0609d4aff82db010e06ac065878b11421fb42a686af26e63e8a242c4c509821212b01c0cb016e1b3413a8f9b0d9e4b447d3560184ca3b5aaffc0d91f3557ce06c95f2abfb0b3caf9426184c23e72afdd3171f4157e606d9298abc700dcaf155f7830a3ea21c0c3811f394b1e07692c6abeb12d41f18456abe7098c7cd426584ca3e72af8cf9b2bdf09d47ce548d85de0bd426c8027019d0936126879b29194bee08492faabdb3e949e18fa2abd705547c852df85920a6c96f928eabd3153492755e78d9e0be2af2c3d51f39578e7ce825d1f29573e3318296917322e47ca55bd888e3e9c2ea8fa8aae718dc9e152d9896e12d4242c4851f454a8e08381568f7f07bc16580dd09b613547d587bf1f4920060ba8fa88f7f022c25b8063086a1efc40092552456495c12281b503620d2c7c892d91f25002e21a80631f36037401b80770ed648e40058f97059607bc91082451f5a0d2c26d84d51f563e94a1581b50362573c7c8400b886a3e6c06e803700ee1dcc415876b0ff212cc00586232bb23eb426d84d51f563e9404594a90a9a3e447d481732ae607041b08f931f3e06bcade400b896603749518fa509aa3eb4367800b09e94eb607393ff1dae10d401b95e0a49f05747c8400d801a09123dfc3e5097a52a421987bf1f5a18a41348f968f7f578c9278f9103761efa927c54d1f523eac0c192e90bae472c2b291ad8b424eb23dfc0e702de055c0e0815b249e005c7c9834b05c60bbc17482ed235a3e6c7cf8f991f2e3e9c06e81f50f7d578e06584db1f5615347d48f910306055c00b91c8abc3036c03b4435888e110c76b8fa925d23e821f3c29b05f10d6e1ad8f9c8017111c2628893254610d40058fa50b560f9c7d5556789a6559aaefc3571f3954e60449538abbb4f6c7c955338496490c91c80010a9d4cde9108988a543003c00f522181ba0b64223878ea1d70b2c0309229244207b40fa829923e23e624c4ced7117309bc7ce4879a3aa3e8a40cc00100122622242d1d51f490f9e25b848510f2203492a882308664ae41ef800f07c211dc1f38fa0890b0b3c36784b70d5d0f9e16786cf096e54cc7eb85850cc63e4c0d781ad1f3e3e441f38f970c521aac99b824687cf0d841e9d31d1f39002e1f08fa100160f7c16786cf01ba12dc031878b0f124a843f6928b08ee0f4c35586291f2e22e47ca93e31f32120c14c90ea87a70f941f083e7001e002c06e84b700c6121440c886d0cda0a7417d83a907a557667cd82cf01ba111c3c78f972bb2576e12e8f9cabb33e6c22382cf0d9e03747ca803700ee1dc43ea82f907620bf2aebc2671f3957560ad95d39f3a57460bb8fa8a63b06ac98e55cfa7ba3e4aae6c01f1f45572e13c8f9cab93033c4f99361099a1b927c4cf891eea111c8b14f89888611147c44b2f965e0ea458c55c78d2a0c2cacd4b8fab860eb41d88b8eab8b0ea458453138b2e4c4aae1c3af07660eac58155c19a8234b4a258d3e94cf168c25345518aa2299c1d78a44a05f5704817847d1f4d570623f84791f4956fe01c92feab7b0b3494c52ff81b64bfca6e55bb8b724d82ac5d58b1da54efe029870b0e1a4efaadcc47929ba1994412880f08ad537623c94dc9fe73fcc161557580a655d2adbc3eb0841127e072849f254d15fe1d78bc8892312442bf9532ab6b0064ad9c02d084156c609c85a11e8d56be0968f46ab5b0054012823d1fe650fa477c69711dd50e61ba9212924f0234048943891df167c209837091cf23bc47383ad124d23be1d583b311dd3fce00a80252b591f1e8098ff32006400406e87c6a50b02340489284ab5b0c2c11e484788a6211c2ba55ab8d36468aa4bc0930122525aa1fc08d012250fa805c161201556a606080bd2886156c2e0545d897a51727c1c6971f05569605f80bd0c260f324d2d5a51349569e0598015010156961d4898cab470dec49155a1805a00ac198460f8a1a1bac307954eab3f08ac937539f8d2a4c42858c51308a642c4438866682f7167c209817b273d16d622e85b50b0d4eae34c93aaab3b0244049932aab3708ac15f5599880e51e2acbc70b0dea1bcc384866104c6192aacac45122f95626ac48beeab27039c97c4e97888e3a5aac8c45f0cfd563e3258660a8ab5154309558d97f613a45e0558b888e3b3aac4c40717c1561e2c291caab0b036c06c8eb6ab0707bc1245581891e03942648504a45f48bc3044ebb85b20b2c75d557f83de55f61658246aaf709c47304e879d0e302aabcc5e7194d50be06d942eaaef11ec45e55758e161c34955557382aa00a412c5571875e314aab7cbfd023a2aea567cacf023a307a058c0dd016155b634785fb0d0155ae2cf94ca9db317b43508ed8aad31c349b5556787ee160423a556583be4f12ab1c36906da071c9818156aac30f0c9ca555fa76a280298ac019262955761d58a72aab71b042f753df89b64f7aaacc6c11421555e5948d7704fe32b2aaac05d00be) (q (ReplayFast.packedGroup 6 0x49a492f87a724ae0a240c884bd0cc60b9216fc26504aa3eb41768f9705d23e640fa82e31f3658141778f9f019a041c7c9810b0212098473986230c7e3e8c7eb87c1048d095613282551f360b7416f8f991f2e0d6c3dd84330c465502219c35b0f76099412a8f9b05be3e5c16e8f9903ea573413280cd08750d6e0838f9304ca09547cd82e11f3e0b747cc83a305be3e5c0fa8305019a0984079802b24be1e9c14481910cc61994172c56f08ea3e9212ac2e51f460d6c7cb8265019a00ac12a844085cb0d6c7cb95cb1dae01740838f9304ca0bac7cf82e51f32581407984c505a50efeb0286292a1e22e21adc02b06b6581418281071f26021c1308265019a00ac3c084391f4618a4921834b2ba90c1613280cd0172041c7c9810b021200ac00e80230f0206c40d78fab1f3e4744ae5882105d63eb476b8f9b1f2e0c147d192211f4e3ea40b983bf25a50c16739863a84cb00ac219826508723e8a132c3051f5a008c00e87810866033c1328f9704c20344ae593ff0c8710d43c78ed6860b008c00e87810866033c06886431f3e09947cb8061020e3e4c043810b0212098401580291ce61d143a487071f5606c433c8fa5097e50ac2b887890f161f3c91588170f0e0a5c7cc95392562188c1a586cb079a1b341e7830505fa3e6a3c3c6630bf6578a33cc6772bbd10ce1328f97144222cc7cc81f50966190c7cf8061020e3e4c043810b04c203cc3c087871f46135c26884d91f56163c7d28fad036215c4332878b08661eac98588170cf21d5c1d58c048f0f4a847d382651f2e28844598f99096601840838f93010e098407988011f5a136c26a8fab1f4a06c43c3923d07422252400c1f50966041c7c98261002e007c31487c32a72200c0d888011f560f942698fa4a54328844598f99096602ec3218f9f04ca3e5c0838f9304c2008c26592e7099a3e8c7d68fab0c5206c4a9c4a21ab963b5c06c95f09167190c7cf88b31f3a0d6498e48b3896609947cb8061020e3e4c0438261002e1e2492b878b2456495440b86471f5a22cc26884c91f463e9c31492a1100302ec4498ed710020202459c1071f26021c13084b304ca3e5c030878b102e191c014829708673e947d684b3010e0984030878b102e495c92a8789109a198c27986790ae23eac26b84cd1f463e9c31483e50d5610cc27284568cf312cc015801708b611641f18477083e3e82323c4b30052136426d84d51f463eac7d2857107ca191a321c2651f2e01840838f93010e09840798029035e190c32495d1247a19e425984d909b613543c58fa31f563e9440b8571112a0f941d18a2108b519e6ae8923d0c8619240838f9304ca3e5c0858109005239cc33c86230c7e3e8c7eb88b31f313f5e0d7826101e600ac0fa83a32a7255040c884bd0f7615bc7d2925f08ea198c14448b38d820a5a33cc02b0c86576432481071f2609947cb80610212042c011801d0f02033c7eb80f3005219e414b82d31f3119e60308e730cc61d0c3838679116557663218649020e3e4c0438261035e09947cb8061005604240858023003a1e040678fd70f16205cae8923d01e600a47d595d91f4a15c444a83a31f320a5c33195e388b60f9499755d99f265764aefc47508de16542c455d980c2198c33d88b391663e627ebcfd71f56130c997d4991f453f5e73994991f4612dc7d38fd7097a3e927ebd32f09fe1ad47eb55d18c8619240838f93035e09947cb8061010e042c08482611ce61e1cae884b7096a3e8c7d2863f2785574632181071f2606bc043826104ca3e5c03086490f0e008c00e8781096653c69ff80cea65f1b2c43dc67710271d0c3834649803a008c3c080d12c16033c2678fa68c87041c7c981af04ca3e5c13080f3003a008c01487811f5a190c068960b019e3e9c26584cd09923e8c7d58fa50c5215c4324887b102653c43f78a218cc60a5c7cc4649ac163e9c2668fab09923e942b8923d031d190e7d68649020e3e4c0438261035e09947cb80612bb21e24426802b14423eac3218629087a3e8a321c26129e2198c3214a21abb200ac9978fa31f3a2884ae881c8944309947cb8629020e3e4c0438261035e2882aecc4c5098257b2324c7250c91190e0838f93035e09947cb82610052190a324c6231f5a041c7c981af04ca3e5c085810904c200a473987070bf6190e14b8f992a7200ac1adc4bb098a3e9c8d58fa284cb0d6c132464184d2573c76b4265821604240148e7304b209947d182d18c86192438342659ce6042c084802904b20b647d681071f26098432082651dae57cc16881b11f5613347d395cf84c65762323d5cf08b50b4673982d904ca3b5c7d684c500c6021c16886468c835804011801d0f02033c0688e7302160424014825905b23eb42628063020e3e4c043826105a21904323d5e311111906011801d0f02033c0d88fab27fe18e6a0f95d885a31e040af815a84c30b1c3208fad00520b44130863904b1098616882611f360b34aef4641abfa0b4216cc6410c8d0b467cb82cb1f36008c16882d71f3e007441042d19f2e0b647d682d11f320b1c01486c3052d58363a586fb0cfd093616c854d0c5209329b9c4bb05b6495a938c2e324e14b4e0b992648f03580c3c092d31f4e4dcc7d180cb089257ea3c0d2d31f4e1e0425a8fa526e621e2b04c01b01011e069698fa72c165824aeb8f970356) (ReplayFast.packedGroup 6 0xb8c16e85c11f5a3e64314858329b60b620cac2fd1f4605c47c88fa900023e5c1268fab001e3e4c00e8023070206cc7cf95cb0bae1d2476b8fad032a476c7d392211f36507c1ec92512bee3e720cac5d7019a06548e5438180023e5c17e8fa307023e7c1d182e105ce0bbc7cd8f991f5a02240fa8f8487470f541df83a31f590f560b88f9107aa05241a583811f3e0bf47d1805f04c2495c3b7845b00023e5c0078f9302e23e4402f8261005254e49148f9903de47c49ed8f95282a0a641e792231f35116e217807b2c050f561c08f9f049a3eac1ea87491f590e0617e8fa302e23e440008f9700be09841a7838107aa3eb41df92570ede49a422d842f09c20b944c48f9488b7098400092431f2d0f560008f9705fa3e8c130862924860e8e17e8fa300023e5c314869f049a3eac0078f930056022404587e71f323e94269858508ea19f44a7438180023e5c1268fab001e3e4c17e8fa3005603341c0808901163e647d282e90b0a11d47d6867d0c52253c3f3438180023e5c0b88f9100be098492b926907023eb417492b11f310e0617e8fa304c218a412542d9801e3e4c17e8fa30ade16143f78fa4800300040a3c0cd049a3eac0078f930f023ea42eb81950b8100061268fab001e3e4c087810d02e23e4413080f3005239cc16f8001028e3eb416c83bf04b20d2c933836b83661d247cf4147874609a476b82fd2b9e3e8a000c3a305fa3e8c00086411f5900060b88f910002051c1268fab05be003c7c9810f021a0bf47d1805f04c2007401180290f0239cc16c83bf09b6096442d80cf0ed61d24393836b275a3e52000d60105fa3e8c0b88f911f520e8c1268fab05be0984079802900020f540d98f9f0e92116c05d824d1f56175c0078f93021e043401487811ce61d1c383863504b217bc1c081ea88b70bf47d187491f5a007401186388867134cac3400185fa3e8c223824d1f56003c7c9802b0f02022c0008fa500ea134c2c2846d0ee6170423b882b0b8613ba1eac05f09561e2c926834b1006001c12c862311250e8e1268fab003a008c8ed8fa685bf0074011878101a2582c06784cd1f4d0936126826babae3e5a126c3a31f360bf47d184331f5a18a416f81711f221e04126826b07a90b7e17e8fa302e23e4407982dd05c23e647cf834f05be4c3a219c3a31f3605c47c881b505fa3e8c2a6826101e61e041718649077e499c135c34b04d50efe014808901163e648168fa4832318a40c843a3ac0a09360b88f91036a0bf47d1854d04c200a40c886291f5a0934044808b1f323e94132c2e9205909360b88f9104c206d47ce82fd1f4615340078f93021a03cc3fe926702be3ea41a5834f0e6e3e7c1eb88b683234e24a7b8436801f06440078fad003a008c3c082e30c9249140078fad02e23e440d6808705fa3e8c02f82610966135426d84cf0f163e947d58fa710060f942a68435086106467cd81711f22575c7cb824d1f3a0d3c7cf834b03221e0436f424d9f36064417e8fa3003a008c3c0824d1f3609947cf9605001e3eb40b88f91035a021c17e8fa304c203cc933854d06b71d247d54265832258140078fad2bae3e5c0b88f91035a021c17e8fa300be0984014878104ca1e0c450835b101e15347cc8fab1f52191c14b86630cf63e941f2845b0ade175c2e0426585fa3e8c00e80230f02093625984b729e10646b02800f1f5a575c7cb81711f2206b417e8fa304c203cc01580cd05de0ba47cf8f99074609941ad8191097a15bc7d286c508e9003eaeb8f9702e23e440d682fd1f46098431484c5001e09347cd96050c7e0d3c33c8f9e849b003c06682fd1f46575c7cb81711f2206b4079878105ba0b847cc8f9f03ea0e8c1a7824d0fd218fc7d58fa90f76582c3d38fa709d60642007c2fd1f46575c7cb862902e23e443c08433001e58141ea8f9b04d70d3caf28f9e801f0bf47d184c52bae3e5c31481711f2206b4043805f04c21e243c5922b100618fc1358f9b077e007c76b800f000a10dc0a4888884d705c47c895d71f2e3e7417e8fa3098a06b4130808700be1e24915862904d6528c7ca463f85fa3e8c26281711f2206b413080872bae3e5c314924288670bf47d184c52bae3e5c31481711f2206b404382610696490c1eac2fd1f4605c47c880f3003a008c3c080d12c16033c7d384cd09923eac44b8fa486b705c47c88087035a03cc130805f246d0bf621982fd0c7a3e5a17ec1711f2200ac17e81b526463eaa17ec1711f220d6c1a78f9f04c210cc311863f0cf20d2c3c08f9d05fa0f547cd42fd85fa136499942fd84c2581431f84330c4654e47cc81711f220d6c1a78f9f06961e1c87582fd010e0f3caee47879f5a00ac36791ab1f4d0bf6b0290eb05fa0024a7187d28cf30b841738f9b1f325814a9c463f805612cc21c463b9f3e4fc47cc443b82e23e4400e80230f024b0c0788f9f256a0d3c7cb4433805610f21adc02b087a4ccc26b8fab02e23e4425981b509963e9cb05826109a23e94045805f0f1248ac311863d04963e5a172c2e500ed0c16a4f82e5800a091216fc79b0b0509963d4926903ea09561a7824482e300ac12a8fad05be4cbc7ce817104ca09547d682ed1f2e0b941748f9925620d2c3c0815a85cb099412a8fad05da3e5c03081071f260bbc7cf82e91f320e8c0fa82e31f36581418280cd010e0984079802b0f76)))) (q (q (ReplayFast.packedGroup 6 0x7d61fe940c83231bcc3a0415d875a2e6a0aac139068e0834aa783fd0c21051e11b813b068d051634d88fe821f0bbca1140078972035c23d8571031e1ebc91e88170ef611540038098815b15c46e9401d85c61b7418d400b87c64fd2004c0531f7900061358f9d00020b2c13a8f9a8003002c00092d927fd00060048f970002002c05c87811f3a0d5c36f400980023e741eb95cb1dae1e040568f9503de002c06880b90002043c3b59239048a0d2c00495ef1f364b7c7cc8247028e3e4400e93db248206b47c94009815a3e540f7810f0ed648e41228f9d0002002c06895cb1dae01740a2885b07ae0022087c0ad1f2a572c76b8037001602ec9ff818b077e57fc7d040ad84e23e72004c089010e00247cc8f9306a2091200ec1471f22002c06895cb1dae022404380ad1f323e4c1a892348003002c00e800b01a2572c76b805d028e3e447cf81b30002495c934885b0ed602ec0c88fa1021e3e5c1a792ad24860c140aa862300de0efc8d78fa2821f051c7c88f9f0366572c76b805d00160344000885b0ed606447d08f9d04ba043c7ca40019f3e051c7c8800b016a0004044808b00123e647d2815d1f2a07eca588fa103221dac91c82552bb63e5a0c8c00b2b963b5c0c593fe82bb022c7d281471f223e7c00595d71f2e0d3c27092390ed64eb443c410f801602ec0874155a7fe002a087d3ad295e3e8a00ec0ed1f35002e0058fa302aa007426b82fd1f5500760058fa32be2575c7cb8155021e3e440d98f9f0f0206b47c9808f00d606d47d591d11f5a00747d386cf27e23e64165960503221dc43ea83e71f3a09c47ca410f803a3e9c087800b1f4601acaf895d71f2e0b2cae58ed700021e040ae834b03221dac91c92b1048a092c7cc80050c4602449e191af019e3e947d082e907463eb20c8c01d1f4e002c7d195cb1dae062cafd4155803a3e9c087800b1f4657c4aeb8f970596572c76b960502aa3e8401c844925322064045960682ab002c7d183e900163e8c21c801d1f4e043c0058fa32be2575c7cb960509b213447d68fa50d9e022c21e862302aa43ac7cf418b80721124af0401d84c2002c7d1835b03223e947d6800b1f46132c3c0806b07a60b649f88f990cca575c7cb81f5021e57c416580012a821eec3e1925f101e1fb414486ab0d9a141423b84590ade062c00e43d383223e94045800b1f46132c087806b2be2575c7cb82cb2c0a1e041e9953902aa18ea1e9c00b1f460d6e311954282ab043caf895d71f2e0b2cae58ed72c0a017400087812452490c002834b069e22240aa8f9085b33e7c0db8fab265a1f8c8dd4191801621e2087c4851f5a002c7d180af8c6e5062005c0010f02002c057810f0321002e0008781086a0d2c927835b086a0f4c7cf95cb1dae57c4aeb8f970596002c7d382d92c0a16bc7d48781036a3eac7ce95bd030a544a0a2c34b00021e040af81452bd510d6aeb8f9700163e9c16c95f10596092c3e187ed06b609847d68fa900021e042188f91036a3eac8dd86cd0d5d10c60b9815686b7575c7cb800b1f4e0b64af882cb2b963b5cb0280010f0206440ae81570696057ca9942d98c520b620c8c00b1f4e064416cc2611f59064616c86232b963b5caf895d71f2e3e440058fa7059658143c0878f098a064400195390a9a3ea47cc8fab0baa13348dc93f10fc50b667c895f12bae3e5c16595cb1dae581402e82d91f5a18a426281910fce48a4921885b000a05242a742d9801609847d3400b884e57c4aeb8f970596572c76b96050f0248840058447096e3eb416c8f9901220ba406780671f220d6c45a805d10b6495c94c87850ed649a4002807b029209121adc1b3086a3e7a16cd5d71f2e572c76b95f124423eb4213800b08623e7c17782d9086a3e449ac808f1f2606c41ad4435836a0d6a16cd5d71f2e07d404484b72b963b5c22395f10596581402e80010f02216c92b87850ed649a403d824502be052416c4431abae3e5c0fa8089096e572c76b84472be20b2cb02805d00021e04218885b24ae1dac934807b048a057c1a782d88863572c76b84472be2575c7cb82cb2c0a00043c081b31f220f4c12292390ed601ec0af815687a706cc7c8834b07a50f5642686ae877f111caf043a389ba112481792ff07c65784350876b0fe2115a1c0c1ef006e578410d87b70ee105560af815486d720343e742e5896e110c97a400b9f463e5c1728f9500163eb4910960285cb0b2c031960b096600043c093371f5a135426d8fa51f56022c1f2843505fa1e2442d925724561dac92a84312bd20d2c172898885fb06d40a38f9080170bc406687810f7e002c76b42df8bea188216cc1571f2109867d4824d81de1b6c26792d0832b0fa417a41718a0a166c284414780021e04087d5d302ad043634782c4803b065c7c9400f81e249c2000ce7300560bf47d1800f1f26043408780010966131426184bd1f5a3eac7d2858510f611d2000c01d00461e041268fab028e00047d684db019e4ffc17e8fa3086a00047d6824d1f56572c76b81711f22098402f8195028e0b7c1df836b0f0900060a3824d1f5600740078f9305b23e6c9658fa705fa3e8c0008f9705be0984ae5864285b30bf47d180011f2e09347d58147003a008cae591db1dae48847d3419580023e5c1268fab05fa3e8c3c08fa9032a582cb0282df1f4e3e6c06685d50876) (ReplayFast.packedGroup 6 0xedc68b43f787ee428a088c701022119be33787851f6a11fc83f52ad89761b3c27a52a181da0f6418d5293837e178a4ffc5ed0d42211a48ec74f13fe178a1c2c3850e462472938c72f113a21bc575829b0cd13b663898ed8a4cf0ebc5e6524f8baa1402805c1b529753d6e8058f5aa493058444a524589aa523a3b3c0910ecd490e0439292a48302dc0658508a47b11e433352378c0211ac34350a5a3aa192a7e5c73f0d090a867e5829d0542429291ac74d27be1d3a914c3cd224d488604482c924ad03c607885088ff73ea43fd94a8a3eb4fb41ee4787a8ee0f0c1b98786a21f1c1428d851d221e275a502c407140a12124f7c0a70d3627ba8f2d1e9100a112a428c8510b8947461178260a35f179ca3a51a58e4e16dc3a7420b851a082a8c2c3c90d9145ee3bd864aa2bb144c2d394b8a26b179c88ec40528811ee63b092490f7144363609386a1f30054a9d50ed837a19f2875c08d0579430602c92b284430884116802e885307c40f790c08223044421441c3838619f2838c26304020af237cc6ff0df21c14a18504187563022817c5e9245d40b638694c49fff0ea46744fd98a263c6ca254dd989d213946ec4fd78872135c21e82f528f93eee06580cd01824aa41e648798bf621e24ffc0ef13fd095616b82549f5b06fc9ab4fab89764ae235bc6890d6d303e0148c0e980b03246024fa9897a54127d3c4792be92d962cc8b64912703c444945858b3616127d2c69b29f517460bf91e0893f174424f4b8f85322e3a00ec0f100393e8e0dd92d2886306ec2184fa18b3e44722dac5910b693e7e1c6959e9f3b0decab04f9b81a654a27ccc30f29cd3e5e019954a9f2b05bca844f938d1252927c8c69526811ace34486b29bbb02147dd4c23865e4c0a610c68925a9305e34a90ec91b71c5474147218e42236a607c017226930161e28ffe8d731a2435c4bf989961fba5f5d1d526b612b2006c79924d200349bd478980be06cc3c44bdd80a60fac24a841e97970ba433d93a2812f03549f080968b671bf42d943519f120d448ae49b5936a44e25c4c5990ab6178a47fc5e711fd299e203955e94b317142ba84dd08a2299a48ac9150e65260e28788be91ef0bc426e86d48c8b191447b494da15a46124a4c8330d3e1d9427549018bce280c4a88484916f1a54ab4488d876e2dca322c983181e2fe46ee8bdd116e169c602864518461694463888d179522de4c18c0f12023084273864518462fe42e28853105e22dc52c839717d63f145e548b79306303c4808c2109ce171442b876510aa20f43228c230e3e2fe4275869f0bde1d345c491f50a2630143228c231306303c4808c210e3e25244a68f90911b191461185972622260c6078901184237745ee871f1292253445b8699182e22347c8c4eb0d3e1d2c2de9564911b100c4c18c0f09ce2214446881b28e2216443f8beb0b8a114428c94d49bbb191461187090b46377276bc37b0f5d286e0a4816293130524841464597f21c544c18c0f120230843228bdd09ce286a322c645179624046108983181e2fe438a84e90ed2554c2d28c0513121d2a322cbf90e2a260c607890118421a7c5e584e90c89262637985951bb9240645b8695061e25244a68989180a165c3a086f70de63b5c2d29225120254fc3a588f5234a3e160fd95469daf260c45b869529a2308c76b8bf89eff16f49b0498997f2260c60785a71312260c76bcdd3181d39cea3a8403208137768df88b691ff23fc8f44dd38e2a27b26d6c14917431cdc831473987321ce25b9c32324152d962ad8540937f23fc46e455d8aba26fa58cc69b2ad12baea02872e9443110c45c452f87fa14ba322c6450e5927fe267810e9313197c611498383c623da47fc9510c1122e62f3862c86a30d448b848b795d60eb45d048b58b6e2842459c699060e27fa450d5b30479225e87c8fd9053e443244ac08500ba034ca954893899e45ea444c1ef0552035401e92ae90f716f49a748798d824e1c343868f090521363939320903308ac1a482c5102f069c9cd480d8b3e14fa400c53b0f011fbe2f092528fdb03b40f547e987562b6a3e7d5a107e904f602b853b23ce04f23e0c27b0f7f0bac12c437986f24d723dbc1e30ac9096e1e1825a8f5f1e1c3a747ab87562c6216fc68b05bd1e6e19188908f1f12dc278478b8e4a16e4363874a8f0f0f749ef874c8017130400547858cde41c23c0c05713b610823bdc3f508711dc617593448e8f2f1c5de8407177d1b7e1a093f68d5f1ad42f746ab8e4a1d3a33ed2f70e9d12fe25f93fa8cf3022ca2e464984fe3dba323c68f2621190e1c793cc8c831a54a81463f922208e4130463b87ea10f216cc2390e7e0b649dd83468c7347946d68ddc8c6b56345f945af8d1a545a2c2c6f3237d160e016828f052a0ba407f40eb82fe03aa2a7c38d24dd13ae27386d089c31a54116898289a31ad43a644aba57a0d1a242c4070c1111d620a884e88b752fc02a94c082c71ccc0b187a311491166115954c88771a6c162425b864e52fc1b9825b07b910d61d48d1e87cf2dcc5b284e716910f4e04984d328390e8e831901302c23d8a1adccf90756301a17ec2fd1ef50d5e167926a86a33e242248f7e860b17ec2fa866085fb098c1ee42d98822106429e927a85130cac09393a884d71a8436842618d321882125c1db1951055637f86fd02a9)) (q (ReplayFast.packedGroup 6 0x24264a58d9c886b004c33084351212101c4b38dab28f2219441a8a031b41259e0098661086a24241d489670756101c39289b108a6210488a93c09363000c39289c31b8a19143c392cf18bd259e2038d2708a64f0442089558d3e1694a3e49099b4e36e41d48d231b7636f400189bb0e4a0eac5e3878718b61c5c4aa89091f15255600189bb0e4a0eac5e3878718b61c5c22985110742078c6d884e713be1cb42d2889d1e5e1d2a390c0030e4a51f43c5874f05de279a21accc3197e32ec2888eee862737044f1401386261bdc37e87010e0a4d3c60b84352ab21b04886887900260fd426b8720886b4d3c21a8cb52432282a21ad34f1b66255498183130e024d3c60b89550e7e1a14048867f0d8636cc21a89668c870ea46944435936236cc321843492ab36cc8e0934f0626143499384070c8e45b46d489552a014c9e1898db30dee4c9a291c0290a4536ce6d98cb6a69f0c4c38287010dfa1bdc33086c1269e21e432583f506094d3e37e85810e954c9e1d68a0d16753d4e76d893c982f1bf49938581269d278e50689e291eb101c7a9431391ea195c47a8313182e486465a534187520eac68c838b177948661d683a907562cc468c92191779305e47a8313182e4d029abc3a90756346c1c58bbea68332dc981c3ad07520eac5998d1b177e48661ca822b23eb068c1a44c17982e101c8fa92191b5147d618988f5182e190e8b68db307521444203873d0e7e190c81a820d26ca2362321cd251182179c3218459063a30fc8d9c71b245d36ce9818cba982f0c4c47a8967197d26c6001871f072a077c9f249678e7e0eb41d483ab1676348c5e3838b045623640d3895691eb000c189873d0e7e198439285fb0d824434241874d0d0246cc26981cb27e20b9ca98894f25be095c47a83cc862726c4189865712ce282e65a8647182d259e8fa89671976191c505496788a24c0c9a084070c8e44a41de883310c6207ca80896703c636ca9a0c64725a94c0e65f8cc1080e5404432883507794bee2fd86c104ae253a189c9b10cc217ec8d986c1129e095c13387250126120c269874d0ee2072c18985c0a5db32fc6638c29259f1c5c53351439b2636a48a1921991fe36828faccb723830eb4804868f166540261d5939b177d370638789e587562f1a4d8c9b12012191c6e08647142a3df44f189e522db101c8b6519d875a2d028b6c3bd1066218ca808cc1075a2cf28a8c71f241144a68948b1b875a0ea458d5129960a0ec464f50ef8d862842189c00327ca0c4c8fa5009936219847bec5fb0d821a1a7a9c8ff197127c64de8cbe936326c44f88709240a19cc3a04dc1996a305e1d68b3093e326c44f84a159976282e1d68b3693e319844f4c72526d9279665b83ad1665278e96a8cbe93930ea468d49bd8752348a4dbccb507562ef24d8c2e713621cec34791b72a6926c698887410dea19fc3608660935b367c8a88dbc931f000c29094c3005d19de2c885b70e021bec2c3867711e5259e6e0887f1b15256638f85930ab624aa301c0030c0524ae00185b7120e2474479c5b70e952386001916c91a3165497748cf880e346a461c601299d120e360947c86231a4c8e04301881a2032063c003026a4b3a05ac003014e10ec18083110b4606a446a84f9028a117c22e8c1700524d7a035cf530e5901a697d8156802717ec3478687090627c2001c003131e004c461838b260601aa033c5ed11c1004e4c781e3131e004c1838067070e467480440678006004c4c783d926ae019c034836712b215ac0348067225101ae47983ad12cd01961f084088027230c495801300ca515c9b790ee80cb26dc032898f070e01a413d8233002613740358a1513d22724a3880c480d701944c7838700d209ec11989b709ba031c05a85090caa173442a889f10a620bc90b872d137a282c4f286e91dc1008611c82c4802724ac4c78013070e230a009c9ad119e01ac03380650042004c9ab856b11864ef41a4834511a21c1411983510a82167c20f49ad919e04e446148cf93c6233c9768113000626b44d8871524324f52495c1e3131d233e4c78003119e0e4c1c38f7d125617fc4d852ed80ce01949a092ed0ac6061a976d34100d601a403380650ada4ef4468827b25da0d429a0c06700ca4d0400188d1277a235c4c7537b8eb613ac88ac5a522294d86287879aa65f4cbc1a352c382724b0c4eb535d8272275c3828540a6b31a4c9cd535783b6263a981c98f00d201941839302937f10142f389bea68b0834a33534183ce263a99bc1392a9d4cce3508fdaa65f1c142a253238d3255a298ec22b13ad4c2e389930aa61f1a84322530b8d422baa21dc0a7087502ae0558074a60708ac13d5129a252419297fc1392a9e4bde3828344931f263c00183a912cd4bd634a939aa5cf17ec360894e9fcf015c7f343058e4a0c14360947d2646192a96fc25f2b1d4b663638660a5ab0eb459d52d38cfe1a141749534a5a30b9c37c52cba59632d42738cc4a597138c2748cd4871304cc1c48956a5871c14aa752b983924c1c46352b58b42151a91ec6a1247a1b42959c47b0af1235604788d4a4c71b3c06e92629f934acc7e980dd1f914ace06a80d722114ac61d58b08a55f0fa405d84388b0316042699326a1471b3c06e95b8922f114c48b507fa3161512290c5210a3e00ba7dad14d0d9e442a3c2cc9d1b02) (q (ReplayFast.packedGroup 6 0x221c38893b091af16dc46b85e2935f000c0f484dd09ee1b449e2944c92ab004c43b85b516363e944604877862616d400989c910ee36746c18d9f140236544d783ab177e26c42cb8c5723821c5c6cd872d0bd23bdc44e88a3114a21bc3b28859247a13ac3ad89551b3121de20d8a010a02277c6c78dc7135a21dc6da49df862616d400983ad07563d4c5988bbd0e1e165c3a0868f1b1a277c2878d849403078c4e4c5b513920c4c2da83a91a323d4c69549bb880e1a3c693947910ca20d44ccca031a390c4e2da88710625199e4de85b4862716d44f280130b6a0ea46918d891b7a36ec4dd89b118b61c5c3338db10e5a228c452876510b2165c275875b06261a7c2d28db928fa1a846db46678b6a0ea40f18d228b6b199c32f85b48ccf16d465b8cbf002633143338cb50b2a26645c889e307662c124f1c69b2621266665b8667196a53ec7d2868d1401230e20393b510a622143ad900509d5199e2038cb923d220cc431950113c516d600985b50cce1a4ca7d8b9107662cec5824667997e331c65b8f53196916d66638cbf0026199c65d85b5185251dc2d285b7197a374c65c45b58b2a32dc4b5871711862e441d98b050d361d0405385b5133232f22dac0030de61bdc2db85b503d254fa461ccb71186143c65c4cbb8cce331465b8cbf0026106c65a840725da51dc2db8501197a21de2b184e722c5199e4608c9f0026199c43b4c5987fa258c2e646679f4a199a43bccb7196a4bb41d884591609004e009865f10ed315637f8703065213448f88f92978f0eac5e746b388a21aca59dd5ab0de60c2c21d946903f62cec5e1c2972a8e0b9c3a64b3b800656ac185943f28d21bd437986930d6a134435b828b0dca49b43a54189814e48fc0d48451031115d61d78bc6802721dc0098575198a270c8ce4a0b8b46532a4e1c7092b5515d64e1801310ee282c2ba87e9875a1fa22bac8770aea076c1c587b72379282e5058cbe95b70ecc5c84a0b8b46532c500ccc3160a234c4f1c6571981270e43b87092b56004a4dcd5ab163521de0098877196e1aee1d683ab16661aec5df490980060f0c76b489f92ce331a43bc575002621dc484889f12cf0eb41d58b430d762f3a44fc0130aea21dc48483ad0756227c59b86bb1785227e1d583ad0026144444f8adb0d36029c0f189d31789227e44f825b8e4e096a44fc70f0a220eb444f89170e2e56ac59f85e91385245ead58af49213331c65d851111862e441d98b050d36029c4e981e31979230e4b589b118521c5c44f8cc3070e43849a2921a913f1a3450e4877802632fc438c3ad07562cec5e386bb8e1e56aa2bac0130aea1aea40cc69b014e0b0a2bacb1b0d3615d235dc013193e15d434d866787622c122baca1d11810e861738209182e54c2009c3a10cbe004a21ad34d11863e4a1d0c0130742361c65a8d83086a346432a86bb0a2236246c78d8b0bce1c4c2ba8d8d0cce1a7c2f7890918a91aee4d58323064231544d88bbc8ccf21dc3af887110ba41aca1d827d04fe08347cc8b308aeb363c6c587131b12179c28886af0d76315221ac3a919690e8600983a1086a19542ba91430aea199c40c8d9b1b3e3664389889f0bde315c19189670bd2114c43b888f10e2218c336944727ae09f4599820d1f31227e6cd85e908a61a7c8be887112ce282c42348198a223bbc2038dbf11fe368a333c66712ce1abc62b8d9f1b32179c7c386bb8f36227490b46678d5e101c28886671b86318c2f383232365199e35785110cce4b3c62e4667880e179c38988ff245e0c8c62c45759b4e365c6de8511103236e422986671b6e1aeca3f85ef0b4a316c2ba8845113e4632333c5111b7a17b438986670d3e17bc4e18c5a8ccf114c42386670b4a21c4a3b88770646316a40cc689075a0eac59d8bc7061e0e1c40c43a58bd2114c2888407122e280ca208833074a26e247ac453278110d61d089c90026195421a840711ea349447f8d1c91eb0ea41d04435937a0e860098cbf196e32ec66384070a220e8421a8cc308a623d4660947f0b4a0ef49008574886b32dc3578fb718510e8665d8cb70a22101c1d08cc31dde32da1d0ccbb196e0ef446088350e1e229490b918d198230a439285fb0d660c9c60b87068027000c21a80130742361c65a8d8d075234646c185111b1217a44d5871f075a0eac9a087af16622ef41e18c550646195c6c5871b12ae1d7c0899124886b004c1d08a01086a278c6c98dab0bd20eb41d483ab166e347c5e1838b140a044c4ab4a0b90ee1694191947718ad278e1d084351b22278c6ce8453002628047b983a926ae346c0f18501141636526c8c43500260e845008d9b07520eac6938645071646f481a820d24de1eda21ac013074228047b98d971b72000c6d384531b7626ec38f83a90756348c5e3838b13621ebc62d83c5086a36dc6c8878b13cd36466dd85011b62282e2739140886b17b438d84349403330c65f8cb71976278e2038453108240149e043a180260e846c38d8f196a36346c18d890a22277e2f489ab07520eac68c8bbd1362315438b89c38f3628024d8c0030e4e1e1a484c32312c110d6350851128d63c1c438839f10ed0e860098435196e000c6c98d9b1b2e367c22989091b321c941d48d1b135e0eac5df878718ae0c8c38b83a112cf144c6c843a18bd2114c44786f110e621249c683a12321) (ReplayFast.packedGroup 6 0x124c2c68753239603348eb84db04061d341eb92a125051d4ea3b87530e9e0f1495082a316862cd459b8b392a4e2d925c4c01302aa0c140d08388929f4d9c0cb892f8b761d3a1c4c1e307121684386874103c6146428e8787094a32ec95a4787a6be06a21c4c5a11a550c1600983890b421c343a0869d0f0e146428d8c170cc221e418247879712004c0aa8787025e15ac09c8f0d21f224bc8db89f0925f23440aa47879976151e2d093b90a82151c28e851b26be360a1c4d1b7002624bc28c8787025e0e245c481550ad63e744f8492f80261e1c09b8389171205546c28701125e21dc0ef894f12d71d3c7a7874c929f27cc4b584d70e921984128894e92d74b643a5492f925e25aa6c2c0130f0e04bc1c48b891b0a0552497c3ab125d36162b589f128ee3d3c2f747879712055400985a10f0e1bf4695ccbb0a8132fe98493668f0f05540098b890f0e4ee465dc1db0ad51e1e0aa81db1712004c3c38cb58ad64ad23c3c0130b423d1c3c381a92a364d7a3c3c38902aa004c38680a3083e2344a8c438982aa004c2d08b8902720e2465a87870dfa444a65ac56b29991e1e00981390b4232d40d481b926be4fac3c3946c996b004c0aa81390b421c343a082bb27312e260f1815493cb279465f4b658b4e27b247bc8f70f9925f613f86a11ede25f47ed49f18b421c342a0853f026e2186a8c841e87231c7c508942d197619f20aac1551181071638f891d142105560aa80130b421c3409c90870e822d941c889f11712169494881c50a8a0ff44304945ab6204e44a28fa113724f4a430d1292b561a3c65a83a91a5234646908d270eb62184a3c4cb5998a330c65a8cbd28f2218480e4b898e3e43b44634391872252825b2c1390b42156c5b2935d256a146c02c841f093612945c481c5035105560098155270a34ac4604d839fce107a56dcadb160934ae0aa80130b4204e462d854122523e7c2b54753a342489c3a94d1f8cfa33060de874e9363013499d489fa6fe541a0aac15511811deead0877a882b1c04382917a82ab27c400981392b62105444f80130e9e1d4437f87110d3e05544eb886310be228c442822b0e5e34ac6e38fdb1685105600984152b6204e444fc5a118b6175c2a04415802604e4a1c84148f0f56c409c85a10e1a56ac11b8227207e000a20ac0130b421c343a095b1027227c462d8545082a1e1ca3e8cc11a3e1a7220ac1390b4215141fe95b11f4210540de89b10cfa0834388940b113d347e2d0870d0e8256c43469525262a47c43c3874b0dfe1bec4eb8b310d0d1e1e3a282ef0f0e19f2660c22b0d1e0d1c37f874b0cfa0bbc65dc0cb0d95000e001907e8ecf000c3b348d58006235265bc00327c9148600185208223000c088491d8006247262dc003221d30a600192348443000c1104b7980063eea3d7c0030f5d284e0018a1285b3000c16c44ab800612aa31fc0030c7d0f4e00183d2967f000ca46400980060022598c0032961003e001800e821f000c0874b1b80065722500c003216d2446001891093f3000ca9f49f380064f124f3c003282d277e00193d09393000c4f941cd800607324dec0031f7926ee00190a69373000c95e49b380064a7a4d8c00324f526be00192a89333000c85e4967800651ca4aac003283d245e00193f09043000c410490980064a7246bc00313cd230e00191da917f000c8d440cf8006033a017c003005d21de001918a8cef09b437245b5a1021cdc83043139a560ebc5e7425b8b6e53948cf858a80270c4c32f801304b61654189869316764e6c3f485b484b70c4c2da801304b6165c1d690090d2a2cca12dc013062619dc43885b510ee22fc1d687e916862cc459f8b3504b6101c2f4850f0e2a2bd41919440917f004c18986770b6a078c2b1859708361a5497a87411d960eac3a34877a5aa165c97a89e490e3000c2cb934b278e1bcc7bf956509a11aee4cc8d188cef19dc58d85b48cef004c2da83130d7626f42cb869525ea1d0420d85630cee3b2a35dc3130b6a004c35d80c316351aee00189070b6e1bcc4fc4677880e3b7c3a346438d6a16dc47986770f961bf43938f9327b65392189c5b50c861aec321831310ee282c00981e30b2a278c2da83ad10e21fa459f838b04b646f457a8323166a17a4287871d0aca1d7c937885d041a50ea43bc64306261c244dc85b48ccf179c38c91588c87190c189866703b615948a8466783c6190e2da86670c851e1e00180cb13cd199e33383130b6a004c3c385b70752346c68c88c31a411e1e33383130b6a004c508869f0f0e1c241d48b1b1a36346469084070b2e1d043478d270bd21824a3084ea8f0f164438483a916361d0468d89bb1a310c4e2da887712ce21dc2da801306260eb41d58b411f4a2f3227bc27d05e251a2189c877062616d400984f712aa22fc2d2878691a31c9c484478780060eb41d586bb11ae234439389ed0e2a26cc3c38bc091a3549c1d6872d113a22949da885907fa171426e91ef11a21f343f448d18e1e3e944d78916917f51dc1d683ab0d7622fc38b8af51f4a2de245fc3ad0756235c396889d11a21fa434d88be91a31c3c7d2891711a226be59f85e90f36143c59a48d796723e945e248bf814e165444e88bf10be4ed428686eb07fa161c30587cd08ba083407882c489ef000c00988770b2a16dc483895503d2235c27b89af2a7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x309c1d68af295af570c5c78ad715b136f658f83ad194536ee1d68ca08f8f0c8c3e34db98e2a1c5c63f4db78cb602b26d9cd9315d108a61148876917f168409c909f26ba150428e88be9b63114c9c84dab8466153a6d4c411065204ea61dcb8b075630ea4a7c94f032616dc33e4b179b520ea41d88b169b532cb41d68cb09b4f0ef46034da196ea0ecc5784d89a4220ec46c44d9d87622bea588c3ab07662c426ccd1031895365e0648f309b2b0f2435f949094d30eac5344d8d8a3a36322aec55d1e192ba657483ad173d364e1d983ab162536466c88ba395da0eb45d14d91876654826c6c235044a00ba010c6990041339e119954c89ff0eac67344f989fe13e4067492f8e4e0f2c4974a6195b629826c5c3af1dc92ca659483ad195936261d68caa9b0f0ea41d88b1297ef0ebc5fb4d858b221d026c1c67f0d0211b4016828e841308243414d2b8092151265fc3c9019d2c161d88b0e86b30c9c1ac815702020d1209dc13b1609316eaa88540982f0eac6524b91875e2a3a5c4d47709b617ba5b2c3a919c52d0e1d58a7a935326a45f64b3996720ebc59fc3a917452ce665883ab17712cde1d78bfa960b04ac017492b8b2224aa573ca55075e2a221e0c3c102ad2b6e1d78a9987522e7254acb9d075a2b9a530ccab07562eca4f8c3ab1a1526de7da9144928b11ac33f491dab62316a285c1392b62316c28548df8d26287245dcc5b0a811fee09c87e88a8f151c05380b08fd30e1c4ab466f8b365212268c5a3031110d68529386815b02b432f8434840f081c14a43a18d6a1a241d084d0892f51fc0e587e286330c6490344358ff610d43f480ad116e004a21ac0ad092e004c33784348ff719bc24b80ad002622dc58283b3172210d60ed84348f8f09fc46f466f83c6125a332c7e915b5125e00980ad116e44a221ac70d0b4204e43a086930ad6151a1d0c3a10869124e2ad91508857242415e43d9aa921d321c4c5132af10c1639f82c4857724743a5428183960a0490241cb83963cc41e642818e3e1d24aa480c91d1508de2a2932f0a3a146c11b8227005d055617f8309019d05363a881bd029902b60aa8305015a4542058c5a12772150428e8786815b02c418281550026168405689e30e3e14ec50581df039e06640d08281237656a42548f71072a32da140ca11285a231c21590b30ea6133c25440b180260554182871f015a0a042d08f470ab6278c5058477072e1c343a083cf0a4a077c0e783310576143438085190a3a14c49c980691d161e1c1e183d7244e1d4c24b84a1243a12cc24983a307b2478c3a49555071219947918f4d1ed2021c0d680b08ccb036c59b90192006403480886cf2b7d0e261c48f151e2e3c4478c8f211e1e0f9485143d9802605541828397015a282c2d089e30e3e0a0415d850d0ab6073c28c8e8b07860f5c249851d0f0e487438687410942125c0ef87530e0201a49c985310a3611dc2928a110d8e52641ec44939532292454a8a611536414451743d98746124c3378f671eba0f647798eff0cca3c021ecc0431e460f647b0466f81b62cdc80890171fde403c332c5710a9a1fea249c3891de23c5478f8f091e32010c1ecc57111590e2645d80db00ee1db43f9905d081201941f1907886630f6461442bb8026055418285a11e8e077c056870d0e82553c25281a909261c7c0e78a0b072a32dc2de878727d61c1c32b91f685030e2c97b8944815b004c0568139060a1c7c0aa81e3039e0a0490791bd13e20f5c28c8e8a85030a040aa81e30a020c1438f8013015a06840ef81390a7656a41ca8cb71ee226dc143c287057611ec23c8fcc857744b423f8fd0850305540f18501060a004c2d080ad02d605e40d08199039e077c09c870d0e82284446383d707b246f429d8533167e5554140869d0d861d4a140c013085650b438f83cf0e1a0a6432394311ee60af46ee825f136e19bc79381b505020a1e7e9914108fa44ba140d10729760b2c16490be815b004c0aa8305072e1684198851d0a321e1c90e85470a62146c380855b0a023d1c3868741079e14940ef81cf08624d7c74583c507ae0f644f992ff1ee20a041d180ad23c61d24143869d01521a1c00c828e850f555414c80a305760adc01781ed071219947b48f231ec23d147a681ad050d199606d8b372022400480190190cca1f121c4d06120a641a481e9263209d02b60098155072e48742808f71096616847a3870d0e820f3c2928a1109b21b0caaa869d0532028c15d82b7005e07b40568388850329a41d58a48815b02b414080d901b64422140cb3720221f1c80090172006404c04587c50502402a056cf631ece3d7c7b08f5d08f202b47914b3781ea00d403b816127dd0e26aaa905320ce418c81e9037209e03740d895148663553ca8d93150a8e156c2d08f470e1a077c1c481a909261c7c9af85bd11aa27cc65b86c9240a0dfc1c586c52a320cc49b844938e3e1c3450889f91ee21b0c3638b3723ee480a1c4c1cf03be1c7c3a08bdd00a64a5c0cd858d083e3a2c95283c307ae0d24ad0430582aa004c2d0870d0e820c148df868d07122e2424985350dfa077c59c9567237612a259cd4770e9e1d2c30992d913e52cde65f874e892746dc2494753878656944f9449380261c340aa8305071204dc09c85a1237e4c040cc8b89025e04a40f187410d1a0f3c2b58f0d081a) (ReplayFast.packedGroup 6 0x188c2768119075e351454494ab1aa5046608c873289db1ccc44e8355875e352454694ab1aad0cd62ce91670e2e1ccc44e886f10be1cac1cd8645042a29545fa905703921c8210ac5e928f250ec8cc940907fa083407c8bd083e707cc5c88a4b203a294a0f9c14903e62fea102d2e1113d07ce5e9901d17e5058e1d48a44802319540084123875e01161d98af28023194400886e90e66188c056804514c204661d78f3f113a21bc42f889b0bd251e4a1d9199273a085456b83fd041a0cd407c889118822a0469789931e2901163998f6b02320114530411982322e1452a8a1b17e90466399889d10de217c2f49479287646641fe820d15ae046407c8bd31436292a07cc819232e48fa022c113113620e444e886f10be14942f4947928764e741ff83fd008a553c286875f03e603e4091878d0eaa017c0318557126904665c585c716f5004632886e90c8a1ccc44d87db113a217c31180ad075e3cfc8cd8d71151a313c1ff831f06aa058c08983390232183c0fb8010822b28f457e8b59111a2c52008c73311361f6c79f919b151a313c4d0899f040a0d5408a801105ae13b21ffc3ff0bd618222e3c5c708751ba637481db0a9d0f0612b836d242604041e083688dd325cc374854f070e258c39586f90ad226544cb88ad0ca237044cd83ad19d6415c61a499b96ae415c57d4997932e0eb46168a6d20ae33624cbcb4b15ee415c5194995932a0eb453c8cef20ae30e24caca3d15fa415c5ac49638a9e1cac09c95b10b4214742a088c583c615aa456c6070d4602b237cd2e128360562374c54f060e08ac21d86510e561be4056454f80261ba40c98dab06ee153c6c48ad9041a1c5c87046e99f3e004a351d4090dd23baa2f8cdbd0b530ec4ae24013918a1164617822b0ca2004c311872b0e5a227444d882f1072265c2b385a90d46359c6a98a89189626744cd85f11ae2351465581491fc2044c08d81170646357c11d8597113e410a351c5a90026188c3288459132e30bc396889d10de217c44d86a3115a51e4a1d939d0bd2142c0228ca318862a0c4ca8f16915b30bc396889d0ca216ac7c346a388b230bc396889d0ca234fc2d5d471015916a6009865108b2265c617872d114a216444d8839113a20bc1d485a919fa337c53a8c3519d647a428781490aae173422180ac8b530ea4617872d114a21643d1889b10722274437885f12c626cca3c943b273a01142858cdd14da30b40a48fe113da17340b385a50b5216ac22488ad2bf251fc8be86a31e9d142e2f4850a93670ea46808f871ea64ed462c8cd292c70ea442f8cef19b233a4a3c8edb07fa17344b18cca932f1cac09c856b0a8d004e00988c5832623144b9c729064e095c1ba921306d20db40939374918b23143288d8892df56c44d948c5985e1cb444d87db113a2b6477b90e10bd20ff410692c3118a25bc1d68ca30a1632924b7cb0916424d8458148c5985e3bdc1fe90e1041a4b0c2f4872d11361f6c44e8ad907620ea45848b0b0a17143ca2c90768327064c59583ad195d064e1d883a91629004e387919508b230bc328850b118a1cb444e889b108620e44cb859d12e6064c009896f075234d2009cc2f0e5a2274417801308023f141de8e0c932f30bc2f48996985f1c5438b8f3f075230ba4cbc72d113a226c42188390b3a064c4b98a6712de0ea4620916b0f3525be4b78c2b14d63c4466549738b3a064c4b983a9132e361c2d2872092e725cc616497b92f61ba438a87171dd631c2462d3f30e2e1cb444e8f87002620bca3888c51bcd3e1e67083a91a91142e28595b10bae1c827bfcf311ed309d421d4f4f99c60ea46a5497b8e5a227442f8ef728e246646dd83a91a5923167e28e18882b1bf420a40a18d36028446247fb880a100c6328aa10292372237cc387060e25ec32887fb0836078c2b686f89e6308ac9e683291e613c661628f1905853cc640c843b1e330bfc14b49778e0a0cf478c46f9a79a1c0c382895704562bc409a86f90caa41c431e826907f656041a846f9a79a08ac13d921d010225dc05c86f89e5f4a94211c05708453c9e3638cb69b7710142018cc8963b36ec58e41f583ea4bfa790c50909513c7e118805706913c667d084749e2f0c8c3cd8f158a2e08ea45dd5b1117511d6194813b08ea26e2788c50f1e2125ce66c8cdb14da25cc2898f11829240843904b09963e2c245a5888d14651bbe0a486ef24153c3e6f98149156114761c387050a3a146c4704adf9e0a2b7c1d68b949e0b0ecc9584d8b9b163b967828ee48bff17fc60c4f09875e2e2a783c3fd09a1384e16488b095cf2b9c395839b075e2fd4560d2db20ad17c66a993d51a8914567098ac11ace223467e423b8fb60524905835503de0b5c12387bb0eb217c428a875e83271e2c39285b704b6064c33e422982724b0caa7823b04513c060d4925111a937fe2db87208bff37fc56485ff1c353bfe2d38fd89de71334267874a9de3101ca8e4edfa2e6149a5c8cb9114b52cde59b8d589daf2fd41d78d52939b27345da4e8b87560ebc6564ddd8e2e1c4c6484dc399ee169c67544e1814613826c3d5c11a912ca66c38b289b731c4c6dc4dc194ea0eb451c48bb827222ea6dfc3ad195136866d083ad07562b52578cb110462088c5784b1186860d2409a89b895e3031c4dc8344952b2c4454a4ad995b20ec41d48af095b3)) (q (ReplayFast.packedGroup 6 0x9ac317824105061f2450d81670ede00d4af041179e7e0044396889d10be045c6218c3f28f6312c3288c3f188a3cfc39688a310d6247c626411780221cac79f872d113a15a442f81170a9e0e6c32880ad02ca2b0469f947b1aa50596541947b1511045e008872b1e7e1cb444e856911461d94435885f022e347469f8d5528f617b46a98165066608cc32d8d5904d61a8449a862d2156111c13c8f3282cb3cfc396889d10be3474a3d8d530e560e6c5d6865b076627b4590411780223cfc396889b1072228c435811715062a2c53f850f023717b44b0842f0c620d342a4411780223cfc396889b113a0814387872b0ad222943d188390fb6228c435882f02922b0413a826704e21bbc4b1850f0a92018c4b987e71a4a3f1469b843b02ca044c08b811b068e32b4aab8705063a1bfc1958b730476081c0ac903a82cb059429549739e7e1cb444e85ed085e1e6c64f49639a8e352c0338d1a8ddf196c0a4872d113620e43ed889d10be1bbc2a489631a4a51ec6b74963885e02b2377c1491a8a351c68d85e90ddd0816395856907362b045418a8b148e143c10249358bda048c76c86a1261609ac0f8927101ba0bdca86821892431c3c8d34325875e2e1a121c91d266d08162f68ca6824717b43548242802300446dc872d11461d94435872b040a048c61f8c5d18be02b444f839b064a2bd4999865b18c10c96117865b046f08fc6304123840a00446dc872d114621ac11b896312e6048c1928c45123f019c32d8c50864b08144b18973002236e439688a310d608dc09183af16fe019c32d8b8a824736e43968935024617b4451886b113a217c5bf8921123e2e1456a842f11b650ec1ff820f042618c43548b75048a1eec3ac8517064a224249ac5ed1b721cb4451876510d62274437885f126a25dc1d78c4b23322cec620497790de217c5c2943b28f2466410683fd01f22dea49acdb912de50eca3c9199041a0ff407c893492e7081411b940092c7081411b8011170e0ebc62642378b4200446dc872d114621ac44e885f0e56247409c889f2a9e15041fe856b27e651e4625896f12e63672102c205046e288c44f80ac846f08140088db9046e268456b872d113620e43ed889d10be247409c889f2a9e0ff4a3c8a891ade354c0a485ed0ddf10bc5408e82846f08dc1028ad6846f08dc4b185ed040a00446dc872d113a217c44d891d0272227caa783fd28f2411c21788db0d3e3c9441c87db02921bbc4ca855892c708dc10280111b721cb46c5889d10be247409c889f2a9e0ff4a3c8b66846f08140088db90e5a226c3ed8a07123a04e4aa783fd133e08dc44fc233113d08de0208b68840b16840088db90e5a228c435870d0e5608dc4b18d271a4a347453f89770736267434a8204933b02b4694822f047d25de115889f0159258e11b80111b721cb44b18db7114621ac6dc872b015a08bc44f839b0aff15fc11f926692c702b4117889f24fd08de45b872b002236e43968977134208dc1cd889b1072228c435899d063e258c4b0850d13da019c2178513151e358c0a485590b4a489498991ff23aa055c82f49ed9ab213dc5104963802236e439688a310d625dc4d0872b046e3a2c4ce42378b42228c435889d10be56c409c822b12e608dc44f83fd28f2258a4d0cdb90e5a226c41c87db151a466c6ab8d77085e1bbc2ab8559076a1bac2d2944d1d0525de45b8976840b1cac8d3820493372fd48cc8bd2840b15ac102905692ef1cac0088db90e5a227442f88a310d61d9444d87db107226844bb89ed147a0ebc4cd4a3d93da1cac0088db90e5a227442f88a310d61d9444d87db107226844bb839b154a2cdc27b8a3c954b17b444d88390fb610bc46d814915031bbc2ac869f132928f65108b3689ef3b6427b930a944317b439688a30eca21ac350826b047e18b4035820d045e110ca058dd493db1cac0088db90e5a227442f88a310d61d9444d87db107226844bb89ed075e295a4f6c9ed00221cac6dc872d113a217c451886b0eca226c3ed8839134225dc44683af173d27b639580111b721cb444e885f114621ac3b2889b0fb620e44d08bf712ef56c448e8139263a08ac4b9954f12ae227c1fe897728f226ec4f68067085e342c56483b70ddd27b670d8dd50d42516a4ddcac51c2e223468349a18e5626844b9927e93670afc162918929d125ce2d0891d027225cc88949a1802236e4396927f11361f6c4518809002256c448e8139263a08acaa78957113e0ff44bb899f0082379c70c92611c95267e70f8acd111a343a4cecbad176a019c5dc499b94b6019c527499795c2019c5764995876a44824c9caa51baa3f846ed49738d2a4f2211fc5ed1db21a84985827d0c5e0bc415e823f29d1051ea3685eb04c21c0c0a3496f992a3244649806718f924d6636893518d1258e6b78d7300ce354a49ac6a1144209aa23ac70508e922fe4838dfe86331a4c18c48ad81ba4ab244fc96f045356c41144889ab6222fa188c4fb06211e362d0935c8eab0b84950472181de3eb237cc02b181d1ba628d8fa08cf30b2c444463f80c249da307c05d27d118260318678800f06c400345ff81b24a3a16cd0f505b117ae87a863e80cf1c6403345c793762c4208cc733113a04641aa44ed8e66229442c889d10de217c32282150bfe183460543358dd2004439585690ca202b419a8733113a) (q (ReplayFast.packedGroup 6 0x217c2d0812f0e5617a48708ef7233208341fe855d258646b4286851b15ae3b744f78ba884830ec41d78a26847f168445d42378dd6274a0fac1f524e9086e97f95b10822171a10bc13702522442109c7cd137a0512107cbe514ce2f5a0fbcbc523322f5a0f9c8f708750116295804516ed059e7018dcf235e366a0b2c4e5090d050e58f8d4b1a8e1924651412389d209aa08ccb1d07520ec458341178ada3b0a08ac6a109d5027669691991a3500f62748de080270c2c34a89b28023004401e809d002632048c7889d105e045456c823318ee317c7e28f7f18d50456009803d1902004463b918f113a143c6498edb18d62b64053869b13a64fcc6464013807a045480d8115013a004c6dc803d0e5a226c41c8011169e045c86b8db90e5a226c41c87db029222342a48cc3085e267a08bc013233635dc2a4842f1a4d045601e81151aae0ea46774115802200f404e80131b721cb444d87db022a08cc34c81230e5615a408b8a8d075229e208bc50f05321cb444d8839066605242a48ac104ea09e4133959b0dde3c748219059209a036401b82cb03ee085c3d887b324721db4123842f00ed0456008803d013a004c6dc872d11361f6c08c8123022e36e4396889b0fb60ec408a41178e5a045c44e4123956235246f9888d19c1046604e8013007a00440a181191c3e368c70c840500810466008803d013a004c0a18db90e5a22744178119153623745634119802200f404e801302861cac2b48db90e5a046444d87db113a22340a48122828736e4396889b10721f6c451886b1bfa2ac46f98d9b1c063c3c2178a811171048e1158123103210ec377827520c9048e6848edb19a5046644e8db91a92045e6bb8d571ae2179c287879b195d027601e8733113a19140088354807b00f456c8117013a004c6dc872d113a21bc417803d00221a6432d8143023207cc0b28c83024631fa0b2c2331f8a05947b48c6882cb143c4b0831d2752044c9ea414398ba3184091d30b1ede0bc413e959a822f045c04e80131b721cb4451886b113a217c01e801102ca048c056814328f636720a1cdb90e5a226c41c88a310d6227442f8a6312b625746388c7318ea2bdc87085e907fe236c2178213041e1aa431882450f761d6428b81430aad05966dc80ad12de502408c4123845620bc42f870f0d2a0c2c16280ad024651ec63e8fc50876319a091c69518e64664a288c650d3e0544372409d807a0044395811707361ccc4518765013a194432d81230a9e05947848733114621ac033832482cb317457a933318c1048e3288db90cb6181c39988a310d608bc34c8123190608fc63f41238e66228c4358db902461cac2b490ab053226cc13b82631eca434401b81ef04361ec491c8249204e17b435488da824708dc62e411998ae31c463a8f8118f1027608b8733113a217c008803d015a0904a3d8b8514ca52ac63e403d822e059401e8013013a046208dc50f0e2e046a08cd18d114621ac1d483b10232081c58b80671625046659e8a2f166a048c5a0409d822e04640b2803d0026027438b918d113a20bc1d4886f02cd07ce11983490a5e52f20b3c23302ce09d4144869900420afc051827d0bd60ff48f485270dd619a467686a119e1059e1a494bd02260ff447e409d807a004c0b293b6807b045c0b3865102ca4634451886b007a288c6c583af0762265a01ec0110e5615a408b839b02ce1944303816502324634117869921560be414c872b073646344528859113620e42b483af03e611dc0538fd5007a0274a9e821e83e71cac2b4839b1d86469c395839b0ad214040f9914520ca18d40ac94f90a92479c7c442f9914621ac38b857e82cf2b5c0b28011022e1c5c056872b0cc20cd41d784ec82cb196c0b281190e2e02b4a048d8882cb059418586950e1e030c009865b2b8e09f408c8117231a229442c889b0fb622744378717015a502428a89bb0bda19a434f85cd09ba1b920b2cad700221cac2b481170736196c761811909c205942d193190f9a56dc0a241658e560e6c2b4841b22621c5c3958569075e1d1ca048ae68233045c8c688a30eca2274437885f0e2e004439585690232004c317816702ca0524560827104f209d4133866105f22d441d8862d16990be619982990d32566c13e82f90ddf05640ad802901920a5a17cd04320b2413478e81ef0596085c06c87b10f6a48e43e982471db20be2317c62f002217c2317c119002208ac185865b0d2a248421d80ad231a229442c889b0fb625ec6e6927d0a2904660088119141d18b62f693330d422ccc7418b4a8233004408b872b073618b48c688a310d61c5c08c8651045e26a41d7823f17d1046631680110e560e6c8c6889d10de217c38b8661015a18bc3118119042918b600881170cb61cac1cd862f231a226c3ed889d10de1c5c316834d16120ea41d98b948c5b1c5c395839b0c5e18b477b462f8e5615a45568ac11bdd18b605683a91b75153e6418c7f26662be2295c3af1eb10d3687085e91dee0a0e10683fd01f109061d78b7c84770ebc5274207876208161d48b0a82cf37d46f885ed26663b649858b4b04fa0bc411592472b36372434c923d28f237ba0b2caaf156617b49998ed9261628cc13e82f10456491cacd8aa10d3248f4a3c8aac824705248c6889b0fb6223445287a311461d9443587170bda048c9998ed90d42) (ReplayFast.packedGroup 6 0x122e24586e48a9744ec2a58f648df3432c22390ce85d30ba414746ef8d021a0c04986028dd33ccc85d844721711aee02b84208d4707a44e4464d88361032245c48b272d19261e28b1a87033d04872844721d10a9615283808c63132c07845498bda1a844344001806a00cc000451d8f820f7223ac53b04921d5c34e440d936a1524a8f8f62849314ec20682488257167c28e880d0a821034095847511c118be0f786792af918b62a6913e8c1b1c0c1fd413b82760d122f5d32d283228421e0c3270e520f022bfd30703921d3a28bc5172261157632e80ac8aaf09fc5a9454f89c637b22a4d4f508863d722a3d4ed228d14be07785068a5744c448682732a86145e7b2844522751456202903311b9142e48c911520a9138627282f88827179c50242f988020a0e21791e484731c9c49541938e4e23ca0bdc43b10320b74a18409d8ad64ee2035cd33080e350a008c09d00d6064c640806b0326323438a872d050631ac008817b15b21a5c05382f9082505ee0358193191a1c54396828318d6004427082390d36029c0bd8413930631da141c06b03260a0c64d821519190bb61d586448507064c0358c810e2a1cb444e882f18be0a0c63b8fc518d6237ca104283832601ac45b823995fa0eb461c41f785da1d320c9c09d032601ac0088f9f15b1064e1418413032601ac56b850b0d2e08e40fb8c4484730ebc32d823883ef07dc62144138022064c28a828285f3104c2cf82f88a2b104c2cf8ad705f304bc91f87cd213e46b479d4283832601ac399889d10de217c6cc8ad70bd20a0ca3c419389c20be40c9450b98920ebc5c144e180d613845bb83ab184d064e0358ad900223e7c0c944f7985a30d47a98c2a89db2df47a98b7a8327064c03584e1875e0ea45ba419380d631046258f3f1dee100c61f406b80d6064c0088f9f09c201ac93f44e180d6004427081dd1ad5138603584e11afa1c5c39688a510b2183469344e180d600446ab81dd0d2a01ac38b8d6b0e5a138469c80a7116e260c6a444e180d622dc6a48f530cb635c2239d449077a044c78342c3812202341614229865208a2141c28328750b0634a8091011a3fcc16043ff9a9634a469d8fb31ac50ee620188ce869b0d341d48b0486fb4514371910a86ab34b41de8d30864b0eac6504207938a2eba07cc699016b1c2c9c7406b816a00446d5801100d602d407c8f9f0e2e1cbc44d889d0be23624285820685b333446758cf71b86512a114c6ff2a8e4b443a640f9802202d407c821b030a22220bdd5b102661ba423a93cf030a151a07cc0110e2e02d407c8f9f1b1103e677b822921c102d605a80f9043a05ec38b806b0e5e227441782d9064a3d5450f8a0f1f8a3a12192c0b501f2046e2ce93aa81f3046c07c817b016a0b6456b82398d2e0c9427b8651181a08e45e4432598222fec5f681f78a1e275208dc0f902f602d416c86510e2e07dc397889d105e0c948f4811b06aa3f145e6435586fa17b41aa437d8e5e228c3b2889d10de48f41aac21518190c965f98bd3042a2fea0fbcbe517a208545f6411b8e2e1cbc44d8839114621ac5e88bd3177a046c5ed417b813a0b6405a806b002203e40fb841311de1cac0978f0d02f61ba46c6421589ce0df20fbc3a917364b2c1be40f98cb602d653080b50e2e01ac397889d075e43841068ef707fa21bc2f4885f15ae03e410a8746816b027456b80b500d600440fb82d918160a2460c42d9875e01aa0a5c3b902960d4a144c0ad047313a41be41f78e2e4384106872f113a3bdc1d783fd0bd221bc42f812f01f246b405681f72332266c5ef89eb17a9076650986e4816b01ac0088ad70e2e02d410690e115b502d638b872f113a0ea409780b510be0ebc56d80ad23322e4a0a3c2d921ea08e40a393a9213e10644dc4189871a255a035c06b013b0774008406b80d61c5c008872d113a20bc421809d0512350c6a88d211f8a34cc287865b23d24f541fe8113069a168c0c487cd247e07646ae845d0a110a2604e871700d61cb4452885906aa0a2434b865b064a029c4e9850f1a3a18346ac4325864a0042144c011013a36ac38b806b0e5a229442c809d06aa0a2460b8bac85131c5c396889b1072228c435889d105e143c1448fc50236194469b42898e2e1cb4452885905122e9c326831f12c234921aacd1b0cb618346a5434d9b7e2c92192cdab15ad0be66d58010813b1c5c035832505f21cb444e882f013a351419acd531a463f1469a409d905e217c04e86a30d750c9638b872d113a350c6a88d670a1e17a43cd8ca885f31cb444d889d05f22b5c6c485f10a1632941d68b2085f31cb444e886f069a029c34d8d451aa6143c4e9424988ea0d12122c5a714b108a610683fd258501ae008812f00d64ad411488890cb6104c17c89cb176108a60088717025e01ac95a83fd1dee09246b3406b802204bc38b82491aa2091403585a1213e104c11491ad13de15ea035cd210e5a228c43585a1121635b40338d690e4a04bc84f93851a661404272806b0d3e0c946ae847308a606148a043258b4204bc84f870d0a321be48d684191fae00bc101895e848b34841228d66849300442d0812f0492427c48582f9082608a48d689ef15ad0be638b872d114a2164144927d0c1a34ea144cd29203a3462124c7170e5a229442c80ad048a362445b860d1ae5091638b872d113a)))) (q (q (ReplayFast.packedGroup 6 0x1a7c382868f124e03a41fe865b13660bc40aa8db90e5a2274451882f0eca496c369826486ab071c0c4c2750042069c9d54009838e08ac0958459002217d434782e913060ff432d89270e1e255c0c48147275209d413382791dea479c382802112f6002414584f30d86469c04f80cf0e6636e40ac889d11462294417876510b2496c39581470ada0044279869f051609941aa8aea87a31ed4444435591aa259c30483d106aa4074a2d8d2084cb0ffc76f8b64838f071c67381c711b609921dfc037077d09960e3823302560044174889f1dea479c13281350a4109961748233113e3bd434585f52b3a0d1c37f82650d0247c43a642658e1e0d1c37f870525a60fac13286c3271e26222ccc743299e19fa290c759137a0a3c36284f288d7107ca8d89bd11ed0fbe290846a86e3009c210837086b31bbc0488603128a00ba19fc6b50d1219dca0991f101724a9c3e5424387de18120e3c243064e16641bb833f0e52095c5938369038e0d6219fc243064e16641a1820d025624f442f8d8927ae2ca20a1c1431a91090e19f812b00221664387859d0e82160c2f88139048656c41a2952512c5160e2ce85b7120e47fc578802d0036263a173c7250d8217eca3e8ff5135216ec32583cd23aa0b9c7be433f8b3204ac008833f135604ac2d188bb0b0526a6360872509061dc43a6433f825600442cc89a90b4204e493a82432b620d1478f833e935314642c994430256004439585990e1e04e457894cd04860d1478f802d00561bfc4c785bd0ad607343629237126b54c43a64599936a0e34395895d136a16641ba89a90256004409c82432b624c54a8d8fe9129e1bfc4eb8231126a16dc4c749a9936a0e34395895d02560dd4008870f13410e8635a83a10e9517c60088d890be226844d449b5825636242f88915080a02b24d5cd890be226a67a9811893431a348c9499f9b8a363c2298dae8c13182486c81ef215d2676008892a93370ff40f949979afe0ea468a49959a1a0ea46ba49898656258c2368fca93074f0c97e867e92f71a3cacd49778d1a4dba4b9cd4d07523392304cf6d21b24444857901f20da455484b915301b200dc16580f5035a18224b7c5a325dd258e22080530f0d1d1e3a3891f22c5257e1c7838d12bb15ac11f492b92562cba10dc21b1dd908269e18209005a23da4adcab9085e2b1213fcd0d04fe2daa306c60d19ad24d649a8786867f0cfc115844186561e1c2208f8d126b02a405b819692570eb41d88cb28c1b0ea469e40138caa004a2abce070aae339210fc6fd0df60fea10cc7050c19001610c8005043d24866c083a91a2d22eead78f48802708ac7cf801285d308cc16f4213805a00ac1f782e90456084c449843a8b072bc43008583117523de30088f686370b8c18d446b88d60fea48fc91f12423802098c23102610ba6346935105d219fa490c401080a37a248fc403080a374248cc91916a522368c1888c92330eb4672490b95220ea453e48fda2ae3db4223915281d336a49d740498e1e012490e80e911c302e42e344419372160c4704209888252649e180cd041123de3448c210cfd23be06480b706351d5e21f93490ead238638188bb1371231691b8749131d22ee23193508fd3101c70447d39c1232747278d171c72394472987b38e360e922fecad115762b2c5558ab50a1e3bba024d2f9010201241a445c7857a0b1434794308a97024c0468287135514ae7ad905a893737ec2008de088eb100c2028b448783100c2028dca8717023404980b301823c821c3c44720bd086e3e98fe48257086c1c3812b0692076cac9421b82f204ae09583c10716076c10d87b7049356c412492fe8437078c1e081db071604ac29585652b62168409c92ff24ea086c1a2951b262a1cd4381813b2736077c94b87870fd209b423a83dd10f61eca1e0c12b03c632ea095c12b071646f2152d08327f23c7214ac501054904ae14a852b070e078c2e385a3025618742078f83162104ae2958295070e076c2e3866107823c7c919812b25561c3c05691a30936152a2e3c387052a1c3c2e386190c3a4f641a445c78f1a22ec20d448d9eae447c223911a854b231454f4295891a339c24688db091a0e1ca5e86130b8e006c01685fd0c0e2384119865105be274428e82950572098c7b29145215643dc7ea82a521a123861c385fd1219236e34b8a1c918b3694631888d131117f60f1848d070e14ac280869704662742246c1e3118a076c50e85a3290a14ac33083870782184c0568af1121a19842fe8387259a123426584cf0dfa1c1496f8342918b078c2958501015a0e1c486488d9b8e363c2738db48a57076c295865f11891e362d085a3083514ae29588db0cb6238409c878d111a1502470c65b0a564d6420d48db8a5616842d1865b083514ae29581db118a0e2c97f87b68a570e1c295870f2632242c48680ac919f0d44056452b83b616842ce85650cb6233c1c386550a5602b2467c38723e9223628d8059205a107a123d4a3048e0b2c8914889953a2a4c2738a9682773c7c04983eb02751f4e2238fe28f6b1ed456184e515451d5e8ea87568f9b4754a0c84f28df31be479c47c182c2417a246c501259a123426583fa827726e409d47b589c613a455447b3a3e2043c34347a3abf24a640698fd28eb30b7c4de932a8eaf50643434747a30637b470491cf1c89) (ReplayFast.packedGroup 6 0x339466b8c3d0a1e438a086c6c12ada120c7fa828b021902863c587250141049e093821304563da2093c375000a0024095812702760c744af89730c1a084c328812d132a265c20385e903120ea462990231ab506266799023187904d64b9860d080e3ba429391fb026904ee0938005071a00241098651263a19540d341359216050c1d48cf319f634147f08c3c824f00141ba8725071a0024095859d026a4eac0968127067a062411f827908ce0ffa093c009026a08ac09683750b3a4eac09580050f161c941a3931d024e253c12d89950276050e6298d3d1ab632cc6b28d7f1a9a1c741d2413b825600241c6890b025600241c6800506ea1c3c2ce8135275608ac096931d068e1c940938f2f0b3a1e2c392894f04b616749d589950f1611c4392857f132e0ea46798ce519f6335c61e8453080e452a09ac12b000a0dd432a870f234e0b9c328869c825b04d400240a18b6e164412d81c30d550016050838f000a0c9c391837728720de4093813a800b0014050838f025646f438f8249028604b40c48564828704ac050865f0e1e00142d192ef0722169432e95ab071e46f412480ad0bd61c7c7a38349068a2bc410681890396118410c83fd1b12184442e886510da20d442c81cd028623746a890551ab107362d488dd0b923ffa0e5c2810721031e274828281430014050821304563dfa050c0050e1e2684109812b0b4622ec1158f9f0142031a04fc6930d6a4d2c27c81d8809310bc82f403d9dd214b2009c4590425001601e8005013e116411593cd1f3e004c38286ff065201240fb827b05fe50441ec409f807a0014004870f0426197432f869d234e1d042d081cd013d04c6a1686ca813f084c32e870f007a197c34e87410f1a16849c78f73234e1c7c00291bd025615942f593cf02620ca4195821923ae027a0d3c41b015a14042b6874682731164495403d82720014387803d0d124d2c9c78af1005a004c62a81a70685004e22c8012807b04e401e8005001207d40e58f9f0445072e0fa8139007a001400481cb039b0ddc11141cb800a08a49e783290e061bfc382813103ea04e401e800902561c3c20d84170eae08c439f859725a6072c0498f710d8a0732118c3290e0604b445d82f107de277a114c1f5027200f4002800904470d5420b41f582720014004812b0cba08cc6738dab0ad624841a4850125c20a548c191448277097c99041398b3a1c3c0028583234e1a3c09c8127027604b4193884d04be553209dc0050b3a1c3c8d3868f0d164f1c01e8009025604ec1a186ff031246f4495413b800a106c0568661237a17ac13985e1081904e61a2834904620bc201ec00502561c3ca69927502724bfcad8891d113e16842a08223045608c41a2813b2a36103c056841f08d647244b186ff04524c2492792d3051a48dc462869f05d25284a6985a102724bfc7f493dd07fa49d4106803d03ea217c4428b1728b6046201ec03d04ca14ac5644265807a342c64a83b71ae500f601e83a304ca1b4201ec4e5007911b66fb8e05085e367a233c91f1359118e3f48dec84ff09fc726444189aa1d2a0e5ca110396481220bc41b015a158c2808746881f1c04300841f0a890d562b291bc867f4da49024265910a221c42f88070c22256c22541a787420cfc0d342598ab646f2114c5b723fe1c1437f835483ef09643df81f6834f1bec7c941898bae347a002c00504ca09c413a818925ea1a540d382c483130e3c330800503120992086c5bb079900160028271021a0994ae38229068d0ffe20d8569204a3dd42fe816125b641d20a3d1a1244e1d32086c12b00120dd41c7838d000a09c413283470e0a1bfc195814707fe09d4387810d0b2e03a479e81eb033623821ffc59d06aa4eac68f85a5082e0ffc207899718a632cc6bd8d3d1ab635943d98d4c882f37b43e98e24881f0ffc4cb83a919ae33ec4208ce487ff38046f48e331c9a392477489fe828f0e3c0a3866086670f341ec410da4a2027e8e58d1e800b09d413882650d1e043440b826504ea09c4086809f0e1e1a3c8d383470e06001497a86b5091619fa002c38f0cc20dd4132868f04e20d1c3818275021a028c94284ab00ae1c3c8d3809f0a0e0e3c19582e912f60a6413c8267071a002409583330c0e15b421f8159052a1ba41c0800503de1ec491c83ff12ce23f21ffc78504aa460c8414355929e5392178cf4708810ba644f8660842704ac109428d8ce624d2132c12b071e084e004892a838f006c00c86c50d860a3c236868482a31a04341860108d900260e3812b08b2004434780090bf61c94360815104c610d20a8c1c7045604ac22c80110d1e002432889270caa02b40a8834312ae1b0488685fb0e4a0b14ac08bdd009e26e41f8864b04d2103209ac6c10bf61c94347813482a3071c095845900221a3c00485fb0e4a1b0409ac267086900261328009038e04ac22c80110d1e08ac38786b506161b940a882c4818f029c21d881905fe0a341748135018e03fc2318213247d0ba62d18f0084cb071c22c870f0256004434791a70456002497a86b50616571c37282c50516401c24f83cd0ea103a62df931280af119c010c6c30cfd00263958661038e04ac22c80110d1e249c1748009081e105c4dc93cd04ea008425193aa801336ac09581c708b20044174822b00120d541a1832900ae0cac4de84f30d86)) (q (ReplayFast.packedGroup 6 0x82e399889d1db63c12097c733113a217c1059569041e1a3c32285e928f20ddc5bd871707fa168444e8b930f3614342a2812f1496044c50d8bd286ef1ccc44e885f041655a4107868f0c8a181c1a9d1990159083e17881670e66229442c81e31746083c80e8ae4841f059c39981e3114a21645d183ad203a2e6a105c60702ce1ccc44e81e309da1c5c107820b114a216480e85ab17a108ce1d994d8841307ec5e141678c0e059c38688b70b424f1c05686551b421c5c396889d10be08241d983f923325362104c64523320bc20b3c2090caa078ca2a81db0e56181c056841b0ada0ddc1da83c707de1c5c396889d1136217c3ed8233063e0d4c0b387fb28f1059e396889d105e217c0b3840514ce53ac55343ef8c0e13dc1d584ec878f1a5418a81df07430f1c1e289f316361bec35b42098c0e1cac0f18209015a19546d087170e5a227442f8233076611d4a3c83f88467217c322823328e22f421bbc7e3176e077c0e783770ea24a9c996827906a1082618a81db10e21a2432a86b5031202b4803841b0ada08241ff83c507de0e8437d86b71b050fbe37983ef23ba1d2a1ffc2131ff50fe65b691af168d0fbe37a8ec31d9e1adc13c85031f110f0634681c32b210ef61da89e8876f4c54a6b41d98e4e1b0412b81d8874b169424142ad89c60ab2026c04d23590e464b3842a871f10f4206415da6aa0572006c34f0019015e30080568603146c180438d8e4a3c9a1bcc00526010dde35e899885af097c838400d85ae003212ac255069e1ef21bac5910ad2178a1b3c4451d950d6637e9224851b44347be873b05190d56a219166865338ec72384eb1bc90b7e3b28cfd1a1613ac668420b84162f7a141c3ab199d09861d58cdc84674664acc8bbe84173d4c5f641658782126a0a9d5a107f1049604780930b1502d6206854a814719441aa932306aa1a6432d820b06ce045405a80050e5605941308f790e021c0c2fb83591e32028c2b18501087a049490e8232824b04940cd815282cb0d5434c865b041604540028ef51e3202541fe8733113a20bc40d8164841702d4393870b2b3a0b7c2fa83550506106420889af0e0e082c43b428386aa0d9c1ba82df016a0a0c1fe800506521cca1bac70b03950a0e2fa868b0e4e1c2c6ca82830d6a19fc3a584910b024eaca9a43678b3a4eac1aa4359804a023478c423386a223020b2cb390466059446040a38d3209842fc891101463c621aac115052908ce11983ab06930ea45d44345a8b640ac34f9494842f0eac662420b849e082a09dc701042e553a08ac13b016a04541e187270bde0b8c18a86512a910b162d08017026e1e1a15fc3490c8908fe0dd8366822b194409d80b5047e04ec0f18114847f1a6415f82c506f6076c90e823e822b196c002873311461d9408a8d90847f080413d41c7a4964a1c1b3413b816a04d6ace88d082430f0c39387ae816b1c2c05a85a1024102d60e38005016a08fc32d834501f230ec328813b075604d461b432b84fa3b6211fc70b0b3a0486a778344816b071c00282df07fa0d0c05a865b02421ccc11f83ab0655048663c812119110d160e380051b41071e38581c70d324dac1aa83590022071c34c83451166301414b8ef51ef10d660e386992ad20b7c1fe83450e2e00141aa865b0e5e0ca644e882f047e0eac195832886ab03e40e3c3450e2e00140e3865b0ca20bfe6c8872f11461d9408ac2ff07560ecc9aa8d93162a045458342ff8c8a0574178811515d10a560028ad6838f1a2c385938f2ad2071a11fc89d105e2ffc14a823f05fd02d634580b486930ecc18e4347875a2e621a2c34303c600421a1c70b067b1a2c8d3432b913a20bc195823f199a0ef4664432b99ea0ef466e432999f20ef4671432787562c3218ec3ab16290bfe6d38bec85e32b741d68b9285d32f945eb8bc508022ffa11fc8a30eca227440d823e82bb0574572429597a20ef45ea413b97062e2c5bd8b870c8a04ec5c042838d6a529a140c4e51eee2f12111c1d70d45074e0e981e5044507c696e90f72156442c0f887c484cb4a4c0ea856884b71c2c6c24233999247a466541c78d160b7c2fa8ef523ce08cc36281c7051e1d62124c2a91fc5007e0f78679003d08fe43f84eb08a21a7c2794233a94e13cc14780cd292508c605b8ff0845710048fe42298e2a23e2064c72701920f2c1ec4223ab3a070a10cc3cb197d084e26784cd0ea107d6233913083b317ec21a41cd9a7a35fc2298d6483971a3c9c741c38d8a1b0c067412d8e3a04b209acc31185604d461c413b8bda04ea0d3c50122890626344943482f70f14364414399aa342c7a98ce282771a8422984e7123504e64528859203904463818110826b114c4a541338b4e374a096d2eb1fc1049e0938c850e323262093c71b0e3a3882050c3d723961d3a009cc05282500262d189ee800b001432b80050e4a04b40098127001204ac38780a10b2e22ec578802d0056006c28f8655042608ac3288f9f026605ec11141338d821a3c1ac40a1814204cc0958009024e255c495412d825a00240958f9f125504b6004812b027202840098127000a00240958497134a2bc4096892b0ca23cc409a8994825b001400486510d8203fc0d340a192ba004e00980a10cde084a050c12b000a049c004821304564f34328831d021a028493a89950286265c1d485e919e6) (q (ReplayFast.packedGroup 6 0x44c2078c0f10a2e243426592cc81e33d9486881a701e2029ca6b81f481e3405401a85a308ee0d2c7ea82532156535c487869b00560fac3c39251259a126204bc7270052060407881790e4e19841a38d950ad602b428b8097116e1e02078c7270052032432f8369237a17ac082856510020f2c09b8129265200bca2f83fb1ee205e4056840d0a0203c44e1805504f5060639380c9030246f4761901506ce0d1c89d93cb04c5060606488d10ad604141e594fd019215ac1b485652a9e04141e585eb015a234412b951b02ae0df40cd865f0a0240c437c85a10696105c1c6826d053255a415a81811dc63d349d28f4483031404818818102c20e1c1d141818a020f440c08fd2882f1fb413d437d8b423cf212bc5a1020a197c4e1838d0eaa09ea129d58301a6137c3dd41f584f623bc3f640c984a6095c064872b0ad6198476182691eca1c9c05683470a2e44ec22391450db652443a5835d0796133495284f90b82106ca4393b88193032432f856b06fa22dc59d81f486fb197c12b8253049e09a404bc56b0e4e0d1c89d80ad0d9a3d9414790f70a2e111ca6b837d228a42ac14d82c9257600dc04b8fd4868f4cb4a0c874a83eb106c0fa426388da0d1c567842f2add032612b825311a219843848723082e02b48de85eb0aca09a4131825f0856140420685370a62494450685c701922422215c25713861982214c5471ecd10662678a10882f234456b41698e1605a20e3c7270786071ca3b41a78512069a208c679204d0d9e37e8366881f136c96243ff8102016c695413182622842110c22105790fe621d80a286ef0ddc47d8ba487df169ca5b43db8b4e211a1e3c42f04550f063918626877b17b4434428d8a0245c20ecc25703b21b04973873b28fa135c146413b8c2a04ea1c6c72300520da411e94d71df508fe4de84ac820b08fc082437787520eac5dd43718bba191a1b5c2cb11610d1e7d78bce86031ca401482570b3e15ac180834710ee00bc0808250820b04147bd404d826e0132119c40504650da6391870906cf1c043829562851b095c39381d925ce1b0434791d5082a0a321a9c403129a46ba128d31f083e150a080c32f020209421a3c01718b61c14990432d8a1e3baa18ec31d15de0eb45d2431d87661eaa17bc5c51fd61b42119c42f0e3247a48fe88330b4a21ac119874a80cf019c09142bf84221452145d1d517d612ba033c88300cd0a264468e450a9e371a12ac5a30351094612b8b2680ab015411e42338d3e22e2105c3cb09f1059e99e820106d1051e20284031a59051600a8370814b0244875402980520cb41279320814305140528005013a1cac050839b028d02860ee80a0828b0274008868d2ad20294050809d00221eb40e885e1028a117c46b8155051651a2052c09d0529028600280a5013a0284008868d0e5655a40b341f19d1627320b3c39b0ada051e76195aa82234a047cb40a582be029414c80a72b5604440c28e7b0302398403e91c882233b0c73e8279030239b2052c0a5013a25dc00840a58c0e02b404e8733113a51c450740a195ae0276002800280e316f49f3400380e2168c0a3870d237e078c0a380710e1a184c001809d0b464d0c30391b6813b25dc0ed8733113a21bc395874f0e9a1ebc34f84db0142027428c8199057e5654960400383be051c38680710c2627cc4bb92270b464d0c3aa83d7078a076c0e79569079e1cac0ad8733113a217c0b38725071a3bcc104874b09ae000c7e484a907fa1844a3c856b041a07c2001c7250b4602940d0819b094a044400182510c9508261e9844082cf01c40a3870d0b464d0c39586070cc1051e0388607028e059c2d1869b032250f41989469041210ea0a3c0710b46076c8b381df039e051c349831513920644324874c828f01c42d181db22ce077c0e7820b23e606440a381c307821d4c3a6414780e2168c0ed916704160644198874103c6073c3958147079e159c0ad8ec31d1e3ae475783d704e2099c1648ec51d363aac0d9842904a9082e0e781df00e2168c0ed916703c608cc303828907b61cac2b38733113a217c10580cf02f64eda105c68d019a084c149820b03360c74066845d05ed082e14e868d019a0a4c10986072092082c17b831d89520ff43089479041a1914151831c85ef0f4c859875084171294105429d89ae13643a842898e5646d43d7423380e2078c34681db079e0f5c3aa9227046606640cd872b0ace40547e38fd521ee442c01d8e128467077c3a984b300e2078c3aa83d703b60f3c119428381ba03647b142338d1a489c3958567260e419487b90952216017c0d6808905920a7491180d501ba3f542509144841f16f4363947c841709e446741678b46076c8b380ff83be073c34d80a7060e2364a34828b019e117c91f814513ce03fc4874143868e2b8a097c3671d9d01c6097816700e2078c14183ab0c0e0a2466a407180e204bc0b381432ad21a3c399889d03c6229442c820b203a0eac44e885f0c0e0d4c680420b90be0eac30383531a25050e0b3812f0e66227476d81e3114a21640a183ab203a33720a1c6070756050a038c12f0466059c303812f041655a434e81db1b4202b438b86630e6622741d9889b0fb6228c3b2880910be0f3c20191af2816083c272945b0282500c22784c5059e17fc03886b106d60bda107c31f147e2d6c84e83bd2415) (ReplayFast.packedGroup 6 0x3eac86a82f5219612dc03284ef21a214942e18564816f057c034808081370a94866406981aa02ec05b80b9121203b47df90c3050a01a43bc80b7017202ec4848fbf01ce3ce401980df01de433c06893792566026c86490cd08ee524a034c0691ff202dc05c80bb12123efc0738f3901aa125c3b78f9b02c2411408490d080d301a48698199211206c406a80e103fa02dc05c80bb12123efc04280e71e7200cc07690c301de433c03490d30972125c7cb87a30eda0b3416782c90eee431c86a90bf25a20a3c33d829925664332070c0b7017202ec4848fbf010a039c79c803301da430c07790cf00d2434c25c849701a2426c7cb87a305521db416782c90eee435485f92b30136126486640df8ade035424b80e11f7e039c79c90d1036e042482283bf2a6e037c84443bf897e1ea206fc0ed2186039c79c849701be06643e882ab82c23fe2084c109086106de03490d301aa06c40da81b721124114863835f27b90a7e23f90ff110104461f590cc80d3035438186ff016e3a8c0738f390222432414f815f00d2411486881610bae4a6c7fc429f816602ec05c8955218602dc4848fbf01ce3ce424b80df0fa1044605b80b9017624247df80e71e7202cc4aa90c301aa0444142c29905520a7c84d90bf03fa0a3a088c0ef219e11fc08840df81aa1bfc38280b91d460a6414f9535217d035607380e11f7e035479c80df016602ec05c89552186125c7cb876d0eee0aac2bc40df81c23ce47df8497097e11dc06a80e11f7e03bc867847b219a11fc86494f3016602ec05c89552186125c41380df09ce062410b40df88ee03847df80ef219e035423d90cd0b02125c75188ad21aa520c40940d581763a8c06f80d5219602bc21f84150c65035605b80b9017603bc86790d312123efc0738f39006603b48618497050a43341f884e701aa435416794e1219e11fc86490c305320aa414f909b217e01641df43f1850a433405b80b9017603bc86789091f7e039c79c80ed218612e41f8829905520a7c84d90bf17964e8c86a8663059e1b3c45386ad10510fc605b80b9017624247df80e71e72044624b81110af10a1607790cf01da430c05b80b9017624247df80e71e7212e424b83e508f60a1495987790eea49543f894a90b4e1152142c0ef219e11ec24b80b905320aa414f909b217e4e8c3318457097e204206fd0d301be432c0708fbf01ce0a1425190cc850b039c79c803307e203bc86784b9092e22f406ac0ed2186039c79c808500c603bc86784b9092e034405d80b708ee11fc24c90c9217e0fac164846f0cc603543e4925f25161dbc3c1948b1f3606c4822815f2546422206ac29f0592018c14293e303da426c59884bf01aa06c40da9089020e411224cc47708fe49141f590c887e34354262808500c603bc86784b9092e034416788ad104e208c3b7885b2486039c0da90891e7241147cd815f03810efe30e837c81c73ce41df909a81bf03bc86790d3093e12ac86683f109323efc06f80e31e72430c16782c9095a435485f8827248a1dbc24a84ae8933434c24f8499095643342628497095a209c25fc76f1f2d12ae07790cf097212ac4128777097d131607690c2897f03bc86780e11f7e220495790c8895f062c86444ab892e03bc86780d109de11ec23c8fbf2192038c86182cf0955127e24f80e11f7d12b624b80ef219e22b4ab990d4893f03bc86790d30972125c06880bb010a12b4822805f036a216c41184ef08fe127a256c0ef219e434c25c849701a202ec05c80b301ce4b1c79c90c3006601dc45e877308fe20ac86488ad0957065486a44a39e7200cc07790cf0972125cabb449ba3aa433224bc4970176126c24fd3172191126e07790cf089212660738f38892f03bc07386f8892342243d09044867f08bc051431b86360cfa245c25703d511d621d8f8528d111c648b87670e9911ae68883ab000a307a230d14f0c5a41a222ec61d08350a961f1847d097e43ec04c41598a764c32094c34b02be052439b812925b61172094c12922fe10f4aa1802b02b20a9222ec73720f91166298842087b7144c1ed444181124d1a001cc9d0006325217ec3c303ce0dec4688023017a0bf210bc2170881113e1cc94a086ff0dfc0904441800a2f3221ac43508810fe6183822f07f111060028bc0886b0eac65c4001888e0002215c78b125e4614067441781ea1b62000c00100e91046031808b097a495a1e5c2cb204d0e3604e8010870f3d847b385711e450df60fd800504790da63bd843880a30144445938e860302e405b83cc81ab035491042b5896a11e4455427f88861e3a131c7f106dd07fe29181fe84af06f40df88c684a73d2c880844521f9094692892cc83eb0b8490241378e3e04dc19941818e42177c15d4137819616ec0984129887e10f405d9608820b4ef40dd8157002e00ac0858251084104067e78ee3088e3f4a064c4c7098a44f204bc8d10192025c395856b21a2040405681050caa3d9492892cd228a243422393172275041639380ad0ad63d943308d95068e44ec22391450db6230c3a541018696487413b82731faa442c85580f18596104204bc0c911a21c9c0568029012e188c0ec86550cae15ac0d3830101e204043c089db29fe145c8d5890c81e33b0c86881a7015a1c9c1a5901501e248747ea8bc32b5600ec87b827f0aae22bc202910b1362))))) (q (q (q (ReplayFast.packedGroup 6 0xac7fc80f5219600ec866804b0f2e1e643d38411031e0b1c2b890d3037e242426d90d5059e0b5486182af217d012e0d684dd00563fe407a803b219a432c25e80630116001c15990d321a206fc9748f390df200d403a804b016e1daa054c6e30db602a2032c6070159010e3298562807743440218fbf0076132424787ee8077433c01d800701c243240328f39285e1dcc415876b0ff21dbc06d805d00863efc868806905ca037c822843102e603ac0dd815b002e422404380f3036206bc86990c707920f4a079c4b701c24324049806924ae0b1c06784d521aa110435382cf217e09fc86184772851037e25b90d101a2001c07090c900ca3ce4a17876b0f2a1dbc06d805d00d20acc86985d708660f4c84482c7010e06b492b40d180563fe407980f501a101960218fbf21a201a402391c68087025407090d1005601a400080f700864754a32404380d200ac86880e1012a3fe400080f71e724324021800700ca11dc06f40f78bc247140c1811081c70acc2a6879f10064ce2070c0e11f7e038c00040eb820e10c2071c0e321a103860298069092a50cc1f5841d26462f7206bc069037605bc070404f81a6548a000c02b1ff2000407a904501e610c486840018002434201dd1d52195000686780d700563fe401d800701d63ce400090cd257e4ff2000c0eb1e72433c06b802b1ff200ec04a800723aa432c37c8001009e1f42075d2e9219e00ac7fc803b000e432440e88811e721de43c890d101d609cc08f8339213503ae0158ff901ea03dc24840e3899212243f740df9e72001c864881d219e434426487ee809f1db491883b3023d00fe034931b254e5202019d42f252a0ad2015c03f02f200cc0cc81d103c64224027802b1e72034c02e8085219e037c05b84b7096a126c86540dfa19e3ce406980070eea1dac9fe8f9b219a475437c40b7835a001c3ca87a510b648ec0c682c707760d2c1e690c68153435416790c280cb3e6c0699352806700cc868817d0ac900ce01990d0809f05ac8224033806611dc02740338066433c29d90c90152149400380b702fe019205bc033219e14ec86480a90a4a001c03491e100cb3ce401c942f0eda1fcc032840921960f8c24d40a980d211242e88f38813708ec542404f8a76432401990cf0a4a001c034804f219617448ea8f39219a112401c942f08f20f8c04d404f8a76432429c8033219e110c0be804e8137537c3b6404f800e01a4549856b07a211fc7df804f273e02a2019c0690066026c98d8503254e432c26790d321a203aca3284350a9a2844822816d0ad5026e019853d01bd00ce86884770a4a001c075853b1e72432401c80332196519403287f70ee63e6c01fc1a11f7d00ce2658032800f001c8684033a05a4b32003c007219e17840af8ea3016e06640d1908901c6432498c803f1f7e065c79c803301a6001c86780692372142486984c90135038e00285e10a76200409e91c30d2e4c4205bc007219e17840cb8f391d463fe40b090451f46038c05b92532a5a4b3205bc1971e723fe40b090450376057c06080b681c7065c79c8ff902c2411400390cf007e057c03485e101da197c0718501020e09520cbc03f000e433c0af8069243e434407585e1238a044600b80e301db32d42b640e38bc2197c8dc85092482140426485a30352065c984856481c3020400b8156807f001c867803f094206947518740807f00fc0d28007219e037e75180d5a632140201fc007219e00ae2f090d0800f001c0af806903423fe401f8f3902c241140dd802b03d606ec046815f016f23440ad404b879e3ce406d8ea30e82014c0349297094a426ca1982b9056e430ca8a90be8057001c01f8f3921a2036c0cd9089034a00ac86584b700c601a475185d721a61d040d8804b2192014c94b84a5057202a407190c3056e1dbc91090be8097001c0cd908903423fe401f8f3921a2175c86981b10b86058482281bb006a00ac26e86f901ee021c86583e101b612dc03b9299117a183c3b982c708f24adc4158909219a13d426a86a721a900fe96b80068057001c0af921d000e00ac0d08ff880573ce401f90c902be058482290d103760424218802b1d46056c1b38449087a17cc056403f800e057c75181a11ff2058482290d1037604240ad83670c6645fa003c03f2192001c0659317016e012c8228007037e434c26e90cb0df2153421a404b807e43240af806900b5001e02580b7208a3a8c034815f007e432406a805b1e7205847fc9411218e06cc02f8fbf01ae06649ec908901f6037c86984b9000e0b4c86690bf0cea0b74158829281bf035c0428069264a432c25b82d3217e0b743b383d321aa433416d925927f90356822815f00d23a8ca2f80050e4e308c868805b02b20aac79c40b782be06ec0ab802302b607040b5806911a24bc2025c03f2192057c034805b007e432413d861d00b23ce40258fbf016e11dc23d8111083d02de01995e10eda1ddc06b8098809713740af80691d46016c79c86f904f60fa486090d10a6214ec7fc8161208a0424025403f9f7e035c0af806908fe00fc221844921963ce4139808104ee426c00d90c305521d8417a877d21aa1f5416795e6807f3efc01f8f3903161db43bb8880809718cc21e403f9f7e02dc00d804b007e426a068c431208900fe23f803f01ae057c13b90c30ec21de43bf87f51056) (ReplayFast.packedGroup 6 0x64c393802b0d9613542c38705125e08e42b091ff02ae12cc2f5873726423f24100825f057a531c2c885b70b0e1c144ac87090b8615bc23b821d095202b497493310852040401880990eea1fc442585b1036a16d47d4905e8193164408480c90e1247e445a40c983c604243218011020e16dc2c885c3000a11ac08881bd023e23cc09486fd0de6161ca7293c328220f3406682eb03ba066c1cd8001019207e498c86291e561e4c7e491391f9e44ac48f829e823f047c0884129800a078c32180110b6e164447986fd0de6161ca7293c327ba4f6ca0881dd0736066c0618461112e2d7208fc1bd03c6047a088c109120e16dc3a886bd0d7e235a084c1110b6e231c0844111837a078c088811f85de0f32088c5b714220426330810783c616dc2c881070b16161c0dc86fd0cf9041e0ee85b7020e078c3a888f30dfa53949ed94a702220424073821d2c1211ba084c1e30b6e041c3a888f30dfa5394508800507364f6ca53801108d64f7432d8591021217849de93ab14822a4453e8ad112fa2b4a084c5b7020e1d440f188f30dfa53949ed94a70222042479691ac822303340a641098b6e041c5088374820f196c26a81070d9619c412d41078b224eac2db942d0d8a078c4ce40f789ca46bc201946f090d03ce2de84d5261103ae9878c2481c73c4c7f040e1875601d206fc051076628aa06dc3af00eb00140284073aa32521a028c05114aa05a4031c06300a22952031c0630cb6296a031c07300c501a646e8951235d018e32e8a5c80a301a452e806300a101a62a8809d11922342031ca4900d2036c0318a4b080646bc432880b24c2293a031c0db0c461c7c3848075144e018c58c8a530a16293203ac0db0e3e01d4529850b149a55ac469864480eb293c03a84931499018e03191951495036e32f8a5a80c7295c031847714ba437419f8a5480c7295c38f870900c61a3c52283a9148e4824ab491a70ac9018e272864500c61a8448d94c908a6295407c8a5080e7292452580db11461d94a2d869f00e5036e8c78a4e80e7292c27280a30e161b5406f8a4701b619143508a570e4a1d2c2f785a514861c5c03987690d32469c52940df85e608bc51340db8686085452940d78bb2347a06acdc5085e388a069c42f0251034618f9028816f07a40eb817b0f16033a055c169067d02a605580a9014608bc6c840ab82d202a660c8bfb01522fb48c7889d105e23745e640a9816e3d440558c1901520cfa05bc0ab18320fe46c840ab97f602a45ef80ab0806085a055c0ab1822463c45288590e2a02a45ef8041016e30745e683a51e1502de77b86448157078c59c40a98e1a56ac5d140799b2a1a4c372820b292101d638f823280e7289c1d68a4480d3195c52b40638bd217b452a865114ad01460b18a468097016420f40478a2211ca021c02d003608f2010c68f004100fe002826117c900ee99481570216150a019c8d7005716dc47982ef0e9d001e38982fe80030004867803f006610e41f9843f008e00ac03490d10bc22fe4284884f0085000601d90cd008e43241f180011e72001c06d844908f201942054033808e43240008f39007e00ec86680070996135c86790d3089250bc01984350ed6169c1314047a1a200fc1f4843905ea45fc7518047021205cc96d83670c65011e01f84d721a6000479c935b219e036c86a84b300563fe401a803b219a022c0039045036a011c86182cf2499011e01f84d721a641140da80011e72036c86a80cb019a017401d90cd011600ac7fc8007008e1dac3b7879526e6105c863834b281d011e0008f3901b600ac7fc8035000e01ca01fc03f037600ec866802b1ff2001c0238f39006a43440b980d101d6056c844804b0bae178486990cf0df206c42b880db274d012e03481c703d5011e06b803f807e00068688183243a4ba401580691f7e03dc000403fa08a432c01d90cd00563fe40038f39006a011c01f80ab295100fe023805100563fe479c8035007e411407a803b219a432c1f284bd00c6022c00386f921a2093486a804b21a606d4159875d0f2e1e7c0f6880f1006115c21b866328c61aa43fe80d901a6430c7df82af0521012e0348ea3016e54b48dd404780a23ce401f90450076433486584bd0a9a434c86880470df210bc8dd91cd0d9a15bc12680a91f5243541ea8814808f175c0df802b1ff200d401d90cd21960f9425e8007008e433c06d80750ed61dcc3fc87f1105654bc7d48457009613c2023d0cb0076433400391cd008e15bc24e8fa91f7e20443b78f9a80a300ac7fc8f39006a00fc82280f50076433486584bd000e4324a3280e321a643442eb8051219e47342b78fa910221dbc03c4051837e00ec86684bd000e50bc06d876b0ee64e0c3f8882b1f4e0dbca6e804b8d4215bc7fe90d4808f01a405b403f80563fe482280f50076433486584bd000e01a475184770096433c01f90c908fa3efc046804728ca038c86984cd0bb2230c28391cb00a20c0a055c7ff100647643b980ab029d011e02391c521a100fe822804b219e11dc86580d5007e3efa05bc5d9254d00fe05b90d101a600ac7fc80f50076433425e808b000e01a42f08501254e00fc86981b501521ff206ad0450096433c23b8ea3034a43442f080d4809711dc01d90cd00d211ec23c8fbf219250cc0cd81a52112012c06d80b79e724ba4868404b835a)) (q (ReplayFast.packedGroup 6 0x2747a988e880770014474402d805a00145c7402d8e661cac04e83b3000a00b40a585ef0d3e2274451885f10de1d94369803b2ab6010c72b894711a1010e002809d0bde1a7c1d9872b005a052c4518765054e1b4a01dc64521e605ba016c09d076617bc34f80050d5e19142f4873301fa227443790f0804b073c500401f8cbe2edc0ef801f0d120c5401294550741009600f86892ad2078c3318315079e057c021856526ca442c7ea88a921ee0244468401f862a0f3c366815f0cbe196c00f8025005a0d2c0f18bb7007615b49de910b1eca0d7c1b08365000209ec44c90f703f6059a01dc1e302be23442b58105017a00ec9de402d82be197c00f80250caa196c18a81e325b64ef42b680ed205a22dc98a83b70a39009601281e3034600b4021c70d022d00b632d80ad0caa0c543a093190d261a54021851d005a4c541c7404380860edc1c7402580aa00945db40558e1a078c08b40258cb605e40d187410d2a015401288d082f306840d1831504f60d741b186550cb60f3c3a091f926321a4c0bc81e30ada3f54855910b06ae45320bcc24f02f2074429a88d10c7602d20e8c707048614fa0bcc53b0a661c1c0f6840d0159007e10082690002057c90e82730cbe0c54073805b0102006c3ce81790b4612c418886db0ad63f54855913b2216007c8a6417984e6057c073805b0cbe09a40bc921d1f220c541e781e301da0742100c15f0cbe09cc90e8269062a0f3c05d805b23c2078c076928283fb10bc78594b30ab107e62ca91be824717b499a812283eb1a4c93941ed87ea080c168860483d70eac19d8adf023a05aa0e8d3b32505072605c9288838f014403ac3ab00e906e630e9406836f45e48b484451f1d06c64108c28835f09d420641a9822201b20cdc0050295038e2bb80e30ae604b20cbc5bb1981064e4e480cf0e9a0b84372418f85c607d20c6c25724c905fe825862920f505f612b94fc82df50ec32240dfa7023d5a03ac00500ea00cc0f1855080eb05ac32f80df14f605bc53c816b0e3e1c2434795ab271e55a45358a7114da01d42888fed0802169429389490e9505be0be8a7714de05fc537816f031905fe53a817f14d605ac4e18a2b11a60ecc53d88df00a1063653d806700e905fe1a9807482fb195c0b5416f8cb205aa0b6c0050aa105ae53e800502d629d4466855111a202720b5ca7d000a01441d9855107f228aa0b1cb4300a1037e00280de82c30e0c08fc005012d03de07b8709232903de51a807501ee28cc08f8865106a237208fc4052a02195c51d40f780ea197c51f855b0cae20dc51d8a29063e03dc08f885d2a020ff440686fd075e4824516411f8e32179c0159165146d03de32b8a3b0e3210bc2f3855b1462100c272947510ba21943ed886710161c7c45c844d24121a943538a2d01ee047c44a407594d201d20adc42f22e1053e1f68458829b1c544fa40718b2a01c2093cdb9024d052e0548c24828307bc123413d8df6166208fc71d0295045608a8d230256279208ac0050ae904461d58032820317b484c406d81e6304c478806d1822196c6058101013903ce036865f182101b60368c0d0cae04f2036c115181601b44788c1301e60272036c709022220cc0ae806d0c8a1a3c5059569023d045608a865d1825045608888a3242d0446478815d0222304c079809d181605041178114828304444788c1301e602740b48c0a827b23c460980f3013a19446054111822201b45058644822304445eb815d00da19143478bc502531d9440f886328ea100c2f2834480db01b4079c0f311e1047e9c782e880db23c40ae806d1816047c609865111660cac606411f80da044632e8c0a80db2e0c36688f10c0e17a404e8c130e122fcc08f811117ae1c7c1cb80510afe05245e282810a02100c739908320e601b439b880107450446088815c823f2fcc01f832d1789011e4178843008d041e09a864482033e740ae40f3927e2342064c3d310f2103a019c0c91a0a00cc04cc005013232a41fc815c81931974019c005173600cc53983af049500ce0648d05197a001467e803317361ccc1d9889d161e20bc58c8100819300cc0028b9b19fa32f4079810714e64d5434d80c9041a029c46c40c997361c240648865106a0404088c59f237d040601f840529d50326a1d86111a021014ab5803e806703246828cfd000a25fc01983830202025a019c0c91a0a195c0194109823a2812064ccbd19fa00140648ccf173633f420183b300822c3c67f8f530e6600fc44e88b710be340ca3a919909ca1b9c6808141084e4bea019c107000a2e6c65e8a7319fe30cc67480d30065041e32e8cfd000a2e6c08083b313862c3a080ccbd0732181c66784030cbe340c28084e5225e528420d40c99736027406440f39952026600283af173500ce5398099006503261d78ca8806733a4619815f0292231c0e48033240902669068a73186633a40a483b5260e482c3f0883f013233a45088033997a02bc019905e813330cc674871d0b4a156465e8033885e195c67f402b917e241c2db8591013207840cc94e50b161bf401582090065026648380c90e4e00cc06481dd0132064c11c80f30ad1026606487270326241c04c86c3006502662c880c904721584393802b0bc246940c985b70cbe1b2c8ff84d50b16161c0cd870501321d541c182d7264102662c893110b6e) (q (ReplayFast.packedGroup 6 0x2e149058bf4812b00140f18191013a01c404a893d1036210c10083ab00660b646844021817628340e186f30dea1d2c2698020841f272477c4201840201b2104cc35173a33dc66f8a750e2e2642100cc01015219146d88bd8832300147ce88e711a1049626787ea81071d3418c89f280e300140ed808300e20824468809d220a1cb445288590b4a00ac2e481a881d31a3ca1e8191038627cc3a640838b2e0d52038c07103be020c7d889f313f21d4437e80e90385020e234835910f501c60418211041251dc04e80710dfa1bcc38887250e5a22744378597244a542c22883ab040101c6041821100e251dc04e82090e9e1d2c1078fb10249083e34f802b041e1af46ee872d11460eac16f412583be27ca038c595237e04940384083842251dc04e8209000a250c0418595237e01c637b86f300e21d3c3a589f3061a11d2041d477013a00141048b850e2e020c3968bf5113a20bc0028be717b23f140564083800a19141089477013a08243868641261202a4228894b182a1c94107808284230824a3b809d0417001454a42098e164e3c34b861b014508066858d0728d6342203cc6e30db601e20fdc3830782025a0f6ce0708d617b46e88e07288a37e20e8c6912ad106867e28216833f0d245c9419b80da4dec17841798dea1c2cac7402d805a1e220b5c02d2499059e016863e828f00b49164143805a543a094c02d24ad047e01682fa823316e423841118e6e1032082d4310a460a5a024c65f00920ebc02480f9800a2762024c049022204a40028b2301f2001408f8be281f302f400280f90232041432b8c03137e2fc2082c0bd020a1f6208cc1190179041605e82110cae2d844df8b5481f302f438f850b01f2456c08282bf16bd04a60888005214104460888117800a0d6a088c0490222045c05e8d410cae35844df8d4e822f012408b811f8756336a08cc657156e26fc55e4117817a1014024860703c6270c1ca8dd90a02106c8974111817a1c7c0028be3175e142c083c1e300d9041638f80bd0a16456c70540f98e3e02f40028be3175e142c8ad806c8093113c07c804900e903e60248005089e0142024c0f9009204140028143017a00148a8855b00da13a45f8893b02be1c7c1bf8b190afe2e042808dac820b001402489d9175d01260af80bd020a0964024810702224ae432b85eb075e353c6238f031ac104460af8607023d041e0af80b3091501260828259237a057c303804928ee56a40b04049820a03e427f815f2572096405e8107190e195c0a485eb009238a2083c15f2572041c0a483ab1861041e05e84e904b2418c280859f13c60242082c395070602f432b83af1a9e311c0698d6081f3181c4fd80f90ab6157c0b080f90abe2afc707855b1c56322495c8149020a140431c8ba0820b00146038b1916c503e68de8399237a0e0c05e8abf237a322432b8e3501a6383a079ccfb000a4102076c005040d02f650a80bd015602b2070c0b90176235a05ec55d1b5d02461d9832681171b7c1a0906e811342c45a440878e8619fa042c71f000a0c72041c15308dd00be070816a805b00bc00280f3005900be1d7802d81221ccc05e889d005a00bc041800501da024404e886f273a1abc082408381221cac4c383ab033500be017800507560244395865b029500be32d8986805b2274421881b017a0244043808b005a02740418299010a172c0028111025255a407c83ab005d0216437808b011219b47b7866b0dd61bb43f3869f0122027442187e5010e022c044872528fa1d342d283b50afa0e9c4bc80f91301020e041800511ca0eac476408387660014315402f92664e2c49c402d812202f4083802d017a041c08b889d10be041c017886f273a041434780832ad20eac421881b010e022c0428971271625e42cb814700664e4408c896c828f0eac045808710864e2c0158978810722744378107273a217c01781051086021c045808312664e2c49c802b0116021c4218933271624e42cb881b010a01b49c8893102334ed4053846507fa4df2041c68f2ad100be04180870116021422d8373297e5304113820d27ae182c3f385e5005e42440cf8fd0805f1ca4387810307ee00ba08bc607010e021404488ed0756239422d8373297e53041be8fc3033e422a083c0050222045c083811107560462094c70b02d2469c4b693a10065046609a8984822f02440448ed90dad044600280ec81fb169c8c385130e3210bc78d4091812203f2082c2ed130903f600286e1125203ce1d4892481db26041d58940817b25941d58005125102460f180ed012202f400280f3084a4544ab4856481e703cc49c83ab12f103ce8a8855f01e60eac08240f381e6211441e8831126e24b449985130b4e3b844e080fd128104160798845107a20c44b8897512d214442d38ee11382260407ec64f0fcd03ce043808b2716461c4f040ed9412001408880f2817b001405e4091800a024405ec9530756262a048c005084a5342035c38d00861c342d08a0d013a0d34035809d15b21c5c30380ad055a1cba035c09d0142046402185a10e1a28341c64043808602841c6809d005a01ac0488d2d163e310c68d83b90d1e1c5c27180410e62351c44e88a3103604a424086b31a950246050809d1ea634640a3891480d70274050806b122a00fa02acca5075600145d64043800a0ea41d780a11726) (ReplayFast.packedGroup 6 0x20b442483fd0a52044c26890e680131c7c392846b008e01c404380170e4e01d400483211879002638f872508d6011c038808700ea1c9c63d8c8b0b4e3b9c0028711112251049b1883b07fa11442a98427043e002418e40878bce17b47264075802e0c7c038871f1dce1c9423590c5106a01d48ae8df911ba38ca03ac0ad00e31c7c0238ee7002e1c9423587270e221bec34b856300e2367c21a8dc5017a318c6da85ed0b4e0c7c862812d288220d441f802f07fa4f542aa8621022604fc1398271030d01c638f80170e4a11ac393871100ea196c03840759dce01d470a8c8f1c8610bc18f854880eb3b9c03a8c851c460c7c091407589d2019c70383ef1c6d01c67298e45193a389471c85ed063e4572031c42f0df6169c07e8451010e45da02bcc851c3a0c7c89a404da2ba02b2023c6f312dd00662f3831f218a199c41a833927a9005e38f872508d600143798bfd17de00640a58047183624045f0801715de234c4b7864480971bec37e85af0e864b9200bc71f0e4a11ac0028bfd18361c9c5c68711002d011e002871f0032052c5f78bfd00da1c9423586fb010a08bc34c8621179e0ff406340198e3e001400c8bee804319141968bce80331c7c392846b000a196c60d85e717fa143c3938b8d0e222e94191911d0159005e5d283230a1e179c48086670f3651045f0820d110a266a009d1510cae005c2eb83950cbe1974280932d015a00648a880170bae15941ca8047060e005c8a880070cae175c32f8021265a14040268012808f001c8a880170cbe1974384869d0e8216842eb856480432e242f78121017e1b2a00cc3970306193200bca1122a2231c1eb824d28ee504432b80070cbe04c426c8013002e45440028183008d005e5089151118e0f5c12694772822195c38f8007000a057c32f8131018202ec7b884d90026487413992e901020a1c00c801700362f0c11082a1160e0eac56e40138e3e19740568709000a103498a951900961472003c0070cae001c01081e5002600ba010c7250d821d341eb9497090617ec0bd80c9196d004e00387250d821d341eb94970662120c0bd88c3031202dc0af80030041001e0018007072a0decad1839307ae11ac017812703be078c0e781c30e9a1d4437985a500e2018c4658007072a0dec001846b072600bc09381e307ae077cad181cf03861d3437987510b4a01c40318013075630f2009c00700060f5c0ef95a3039e070c3a687510026165c2de80e90109004e003839500060e4c017814906f611ac09381e307ae077cad181cf03861d3437987510b4a01c403186fb25b6472c02b8d97239a0a743478013231201d41d983e680eb05fc8424063800600145fe8b8d00c62f82038c68910e2015a031c00500da0524001814b09ce07f47fb8513017a072c18e404780ea018a003c04700e20014003802f003e1982038c0710e3e45440f482fd06e2175c30990ef13f101c638f8347008e02b48a8865f0e12001c00285010aca0134206931521f214dc4688331141a07dc1db827a809b48740738081009a0b12003c04703ce001c32f9151072e14040c180ad0bd61932003c04703ca079c33086b50d12285c003821324a5011e001865b026a1974235804703ce074c2808289294e13cc8a49189278600043149138808f1974001865b03c600862b581a680271d441e98686800f1a249a586af28220e82001c0030156000c0b481e303b6001c00180a3044a08d400983c32b4a011c106865b0041011e38580052ad2168443b861f0c2e1514081925c80430014399889d114622943b288590042066c05440218fae1cac0f5831f1b41004e00180070e9e169400291df00da0eac04c400783c6000c0b480a3000e01c400994a70e8a09b448140078006001c0e887270e4a01c400281691b4236cc0ae8adf004219141788047075a2e5c0998b98808f2b8c57084530299008604883ab063e0ecc28889611629001e39280051b66000c0b480068007073c0c8809d0416000c0f1819100e200140108047012a0f1477981df282214bc4f995ad0721025610985c10e9d011e0c881e303b6001438880210006137404e80710e5a226c41c81a923da370c1d58b8518022fd47f080628043000c26e8191013a078c58c80710e66227445288590b9a389c023803e8007078c038802112d601c40f18021023e3fec34f8191012a076c00281df013a1cac37987110e4a0c1cad5872d07ba2274451889b114a248c43787651072216410783290006389c6f081011c79047e0c881e3004202540ed800503be0274038872b018203fc10786f30e4a1cccad5889d11362294437883910b2000c7138e3f1bc238f47ee8e3a8007047c0018ac91c623f8470d411fa03a264c63340ff9e6a1d3a04ac68f2ad2078c0c8807103be4e5449181c301fe015e3a687511ff6015c09e40218532078c0c8872b079e076c0ef941107ae025434792852ad227cc0e184b300424b6c2b381a5033a442c8329095136e45347e4805f035a0b3c08f409587ae0644a0881df03b60f141da8005038e259c4f9890928a6515404a9166838f06440f181db000a0f5c0ef83b5013a01c4060820f012a082439592db0ace3b0cad583ab170a2fd482b8062812b00140ed819103c61ccc452885911361f6c04e80710e562c6404a856b016206640d481c7212a17246e183ab073e)))) (q (q (ReplayFast.packedGroup 6 0x1ccc451876514c22b5c59c899b1229015e399889d10be06a45308ad70c16029c11b4043800600140218005003206a40048733114a21644518765000600149bd8b38809b0014021403d807a012e055803e807b00fc0018005009600f459c404b807e000c0028b3b008f29844748f53008500f639988a30eca23a45308f53122a0ff401e820d03e6010e0cf83af064900f6399889d10be05bca1d887c803300f40018019007e1674021810d008d00f6002803d01c210ac00c859d007e011e9d593b6807b16740ee916680433d541d991188033002400c803f1b2a0024add865b000a0b0446b4019ab7600ac02186b526961a2400c874b02a216ec0f0847080331a3435a84fb03ea065c18b8192802f166c0a240098de6002401091b100120084379833d008e000c01e8005002e006450c8e851de23d52023c017007a0064392871f08d6011c0028be117fa306c0348bce808f1c7c01e80050e4a006400b846b17fa2f8432d814b09c22f3a01ec02100121bcc8d8803d007f000c14a403d804200f4004868b0de6469a01ec71f0042002437d91b70d6a1a2433f803d0b3613ec22f86b904ca027a01ec71f001200ac3928021236e1a2437d86b50cfe4f0c3938f93231200f4773846b003202b4233841b085e436c8f491610c4a20b4653804b00d231ba00bc017004100f638f800900563b9c392846b0042006439387110de6321470e831f0bce1d7c42e84851342375a010c0210e4e010c01f91b68043011c004802109f61a4ca278223142d00863938043007e02b4010871f0e4a11ac043800900563b9c00c871108ce012c01e922f063e0cdc28a8c848097325c0688e1c80431c7c3938043007e00640028020808f1c9c021803f001200ac38f8ee70e4a11ac00c80050e221bcc02386cd0096306c6048645177603ac1d88aef2b56562447a8be08097010c4d1804308d6021c015800500960c7c91784071d1a56ac0268dea8097010cab8404780121bcc0259195008d00f60158043080a00f4512882d194e4fca025c71f0e4e010c01f8019000a012c010cbfd0042306a025c0090e4e010c38f802b007e3b9c38880470096394c7278c9d08c60c7c817404b80121bcc06140478e3e00143938e8d0087000c008403f8012196c00c802b000a1c7c393872508d63b9c01f8e530296327471285ed194e20b402181a11bd900fe01f8043843a002201fc04700121c7c01f811b16e100fe38f80090056011c773872508d600143938711008600fc577404380961a842f6802b00ae0c7c44788731ede51ac13e917511660224021405782362c02025c02b009655c4026c5ed063e223c439807128d5012e002811b15dd011e004802b0e3e3b9c392846b000a1c9c38883b3171a302432285ed043a2f8422987c71749010e05e8e37085e0ef200cc71f0086006448c4043803200140018a0e807f046c00440198012046c004802b000a1c7c39387250e2200642358ee717de37dc63d8e010bce0c7c44886f1111e1f744248873008600fc5d58e0717de0c7c6fc81e70b0a00bc6e881ed241655148c840438e3e006448c403f80121bcc8d84019800600ea00bc0090de62682004c009000600ec00280090006006400b803f00da08540cf403f802e002400287110006006439883af0756328409c81a880331c9c00480430032000c00280a90cb62a645d9401980121c9c0218017075e1c9c0018f43000620bc19a80030cb60eac65840178e4e002400180110d1a012c02180050e22005c398889d114a20bc421885902d227f429383fd0032091476b40198e4e00240218003000a269c600401780121c9c001801100961c440028731113a20bc93c83fd0032001400480030df6005a00cc0431d0d005e8e8857a8013002400b86f303f2021200bc0090e3e1c942358727002e31ec6428c6f003232742708c62802f1c7c00b80471c8a378c70a803f0e4a11ac2708db4808f006400440178012005c00cc6f3010a1a549c74017808e005c38f872508d6013402b850f0756006468640578e3e005c1d58ce4809b1c9438f804d1ba2382427386fb010a47448bf856308da0a32026c047002e1c7c392846b009a47a4419880907560a248c08cc6809b1bec1fe91d10109011e00b871f1195002600b871f0e4a11ac39387110df63b9c00480471c2a37dc7088dd7086a100402b8fb90a4e388c419868b0cb6207c3b283451c49011e004871f0e4a11ac3938711008e31ec6478c8b18de169c1e38c62808f002438f872508d6011c031804d017a0d4c6ef404d8e3e1c9423580630bce181c0238017063e0132038c3af0399018e02380090e3e3b9c0318df91c0237442d3871f0e4a11ac3888d9f08da03f490a8eff08a220f4703943710aa1d6c7044063808e002438f872508d6018c05e8ddf09c60be2031c0170e3e018c1d58d0c80c71c7c00b80470b4e0c7c0048ee70e4a11ac388806300e217b46f58dc501aa08aa038c5a722ba267c9b140638e3e005c02385a7295a00bc004865b0d161c7c392846b000a158c3e685010512018c8a283930625011e00b80090e3e3b9c392846b0e2200fc6f180470bce17b47208e430cb6158c3e68db50a020a240ad4047863e4cfca2040098e3e005c392846b0e4e1c440238071010e01d4004803f1c82390c1968db480eb3b9c6fb8c851c220c7c65386f12882) (q (ReplayFast.packedGroup 6 0x21200bc0470ab615840488015004e569c21c8017083a04442ea85050dba284200bc69b02d2005a048c18f019e16ec042ca110e3e1d3c020869b2756043c50884cf09b201a613b855b08360444023405380561c7c0528069057a0c14029806b057650b42ad809121de0212048c0690e3e0af4029806b12ce1d3a035c5bb0231014e029855b005601a418280b9057a1c7c020868f0109014e0238739014a01a418291bd038a0e0c13c8657265a014c077835080d3167432f806b00d2156c2b0865d0122011c90e841b0222025632b85ea8123175407284190a0901ae052871f038a16ec2dc8909017211c440c806b0112022e8de871f0cae09e40238505068e0d42044d1bd07060e64029c0050e3e1974044841b010601cc02980b08113454438f82570cfa174c02091bd22a209c413a843b0cae45fc38f80d704ae19f42dc81e108e209e402386e904ce0e0432f868d094a04dc16380890546123410d862f24d619e41e580d3040902268a8816c810f03dc51c400b8016054a042c00b0209020e005886080f7002c0dc407980161f3a039c00b00e501de00581fe80eb002c1b4407180162832035c00b018501a600591be80cf002ca8c4065801656aa02bc00b26c901260058102808b002c101404380164c12020c00b0e8100d60058706804316540094011800a010c03581dd0016010c0508003006a01ac0238011005646c400983af004201141208e850a260524201804104520e946c54035800a011c0018043001601ac79f801123620284396889d10be40e42019501006a3b92016c00b1dfa0de2009c057005a012423b80128093078c0244063881a011a024c02d008e018c505865d0cae197c02481171c4e383471780671c59018e01680490cba376a02bc0ed075e03e201ac1d905cd00b6002803513b200b44e34035800a081c016c00301e500662018046801f1014023400b801609e4038800b04f2060c761400b80c60064016800b001e1cec05786e4805b015c00cc047006a169438587090e1a006420d812f005a1124222891f1d9a17548f58164805b011c385870d083604bc01a8709005a17542b1401980323b3c38687090ac6175c01a40198e161c3439d873d028a011c01a84470032175c386870b0e761cf40a28047088e10b400cced300161b6c76a8035099a1bcc384870d0032020c03c874d0ee21954755862908d500d600586f3006a1b6c3a5405780161954aa140358016003c39d86e50e121c3402380af00c6015c01a958a80c71c243868e6d1cc200d60c28568805b3b1c76484471cc9002e023803500c6002c007870b0de61c2438680651cd6397406e82cb00d2399420d847700ea09ec72d866103de188cabe862f0f761f0c934922b1caa203c4019575277e399c0bc8e69096e0f942088fa9086e39b42d68e6f0ad21d240bb8e63005a396203ac0652af501a6032957b0016019473584431cce1c2c38486610c6e39c425d86231cda00d406e80631cba003c386827b1cb6021c0a18e59036a39bc2eb91d280cb002c0328ed300d209c476040698e161c2400586610c46018c754800f2b0a00d43868e992afe48e43b5928d02be15a2032c03500c61c2c3868449088e01947528ea7083655d4860819508ee39dc7488ead059e1b3c3dc4065888e112403282711d7a1c348608ebe80cb00d4165844900c6002c007870b0e121c3413d866100d2019474a8e9b07d255d40ca9325010e1aec73a8e9f1d3a3a2473f84bb036a4922034c623088e112400795850e121c34abf92390ed64a340af80690ad23b2a034c15f0e121c3403485691d9d01a6386870b08361cf439d8068806b018c005800f0e161c243868eb71cbe3a84ac280350ed648e40238449088e3acc75a90c1032a19847498ebb2a2100d6007870b0e1a1c3c0c58eb300ea4b8c7cb807700f63a4c73c803502be3a04758808b13b6029c2114075801e062c759873d0e161c3439d844708363ad4034d5750515018e034863d00160224133806280cb3a5c74c406380ae011a02ec447008d002e0318e6d00ca018c74d807500c61c2c38480650cc2188c04286370c7a132c02e800f1d723b5475580d9059e050431787bb24d239f440780e52b0255d42828ed11d9611dc00584c11d5e04a40d58916810b011c007870b0e1a021474d407580c601d2044c2671cc1018e384870d00c5021e384870d02ee15a203ac07500d2188c032800f0e161c340238e9b1cda021675c8ecf088a3b2c20d849d1cfa3b0c31782671d5501d603486f30c6e1d32034c70b0e121982032c2710e121c3476180638bc2158a00ec445008d003e0328275001e1cf439d8063051655d48ea801d00d2129c2658155061618c40ea8070803b003c39d91d50e7a018c1459575003a129a031c70b0e1a106c13a8ebd008e003c43a827508923b02007c2751d7e09d402384471d8201a4371959700c6003a038c709284d018e0348062803b0074384870d04ea1b8c318807102be5092038c70903ba00ba00ec0690dc6565c007801d03ae224a034c0690e1e239a034c73b04da0b0a032c27504ee3982031c6f3019606c202bcec1088e3afa023c55d00ca011c002866501560452023ccc7000a2f1a021c003007b00145304019803200fc59d865b000600140234019808605a4001800511d200f40218019000600143468057041a) (ReplayFast.packedGroup 6 0xc0dd815f0382055c96d802302160cbc3918035228a004c2ad813b02c1004e0018723065e00d4005815f0aca175c2ee8013014e475406886152591002e005834b02be564c90e826904ee42a47e9800101e24422005c00301ce057c02692db2b26478490e808100b6418c8549013003600c4897805f01ea45142eb9147036a01ac005913880d70f84261826904ee00048848fc903de0b2c0a3404d82be039c0268031010101360268269000101368a280291f2a418c0af94fd037a449c92880e711c6235484980fb25d244bc02692f9215101361a7816707be0f8421c913880970e0c001403b805200ea023c00f11fd00ae056802a808b1c6c35085ed017a21a2014c1db0051010e03485a70e3202f4a5a9488807f19740014029800600a43db9150805b003c9da80c480573cdc2804029800645442d0855f03be00a41ff8081039e4e4c3b14029800645440ef87350cbe124c0148ef30a11007600e802a8053000c0149151005a1cdc32b87350256018c03c843c8053000c8a887350e6e197c32b802d0abe124c4688029002a008c01380c10716526c96680b4807b46e49968062805b000c2d093110006195c8a887350e6e168429d8f470a62157c0ef88d100b600b4198803c805b000c8a885a10a763d1c46886190e6a14c4095802d045a2c64041403d808a147200ec387003a034a017c67d01b24bcc8b740258cae000a00cc3af1515002e32b843c801300440354003800a02640328002800f47a440280328007001404c80070756010c0ed802f0032000c00585c30ace00247ce857f003e00140438077029214048414019800a02240034003800e0014044804303b6001c00280a10006001c1d5800b003e001480e814a800755a42d0802f10aa1f7c429886f0086001c00283ab01321a640388003003217a40128669073a3e7401e4025800a007c0a58043000e1a7c01285ef076a00f65b98076806702f402340258d3e1a84067874c8017001404e8005020e0eac003c0c90086078c0028007010a01d400f804d003200cc273800b013e03742f686a11066215c0ed802f004a00fc048801112361d6c22885a500d5009608e8fc1082602a49d580028017001c00c80750116007c026803309ce037c012885901c200fc2d080030bd200140428f9d03b601bc025802f01c600443ad85a5001500960bd8725000a021401e87e11f3a076c037804b005e482c1da80ff0049038600185e9000a0214501850f106a43147ce804a81bf022c01993ab1e5202a206ec76504d6027a003c0070085036607f916e81af14cc0cc80a700d5017602e87c1201d0356053838700ba034e89e908f0ae244da020c61d00820164002869b070a2282020c5a300810116022827a81a344bc7b1801d2271033e392809e810f01b4043814a814f029c8a0408987560222064c0050131029e8a38571212501ae053806a818f00440538540818706fc8b740bf899a45ba005c7250e9601ac363800a815b1b0c05680ab2c19011e2258046817b10bc02340138b12004a05dc58b002502e62c68012816f163c00940b188ca004a056c469002502ae2de80128153165c00940a78b26004a052c01f07b1028e00b817c810f139c04340a18756021a048c03301160f6c03a4067800a019c210401f8cbe001400f406f86420c7c025401f813a007c04c4043800a027200fc1e3116e196c34a81db005e15b403280910836015c18791170256007c02383cf05323e447ef826f04ba3dd486f806f06d5000e0018042813f000c235409d80060dda04cc0030639024600184668117000c679408980062ff2043c00317c102160018ba480ef000c5c640758006335a026c0031a2d012e0018c3c807f000c672403d8006263200cc0030031002e005846e8033345400282ec8023146400940038096000c01e803f0032004403a8047007e01dc347873311461d9444e881b10be0014026840328ea46bc2f281f1068a195459c4077808e1ccc44e885f000a01348cc89f6803301341068733113a217c00c861080eb0c1c05288d0809b000c02640118c0e0042026c04d00ca00fa035c587002501a62748046808734341d58005183500ae899912d0ae2423200bc02b0bae078c38f8d1f0e3e1d3c00b800507862b5a015c0890e72010c03491bd002e01dc023865f0cae0e0c13a809500a600ac267808500ea03940b8806a810b2dbc57f8b5b01a628fa015c043012a014c01591cd142101de0218085012a005c8a886cd011613f418d80470b361ce48de88370cba195c0358077010e23ac48980d31209021e39c91510e3e060203bc017000a021c028406b8086037c034871f00ea01dc046806b0389022e366804301221a7c50885b9012a022c077805281231b340218095008e014c09281b6810b0254029407780ee094c14d90b480ef01dc2228253053642e203bcf3305363d2a03ac0df00ea3ccc1548eec80eb457c22282492171010e13c91bc802f005c021806984e246f2029c351008d010e00b82730bc2025400b80530086166c023855b002e11740884053802e00ac38f855b00ee011c029811108360164964859b0d3608fa029c22f002f014c1848053002e09d48de401780a6005c2e78a110ab6166c2ed871f0e9e01d426c865d00d101d6002873f0586011c38f821900ea197420d8277035d005e00b80c10b72))) (q (ReplayFast.packedGroup 5 0x4c040801f0006026400b91bb0156018cada806703ee005402c8034805700ac06d800680570094009802b017a000c011815f0aca057c01180a3016a3d7c00080630a760172015c007004a000c015801f075e008c002806d182a0144017801b005a2fa2015c007004a0ebc00f800502be000c011802f016a0002003c055004a008c0188041004a0014005801f0006008c002800700360184028806b00de01a4000803307fa010c0154033806642b4a8040438712169c428402b8006007c0e492410102009401080a0800f007c002803b0a1e011c038807500b6010c034831f0002001c1fe8021008a01e2010c01f0a02008434680b100550106027804d0092006c023803a8063000c0af80570062007c0208069015a000202bc15f004a000c0118149003e02042b2801320be02f402b80010a0249040e489770141015e02b806900f500be0368069183900a6002809c802f00a40174003802e000a04ac095000502e60fd8002816b00a40c68002814700a40518002815b00a412840a980520c02053c257000502860148332813f00a4530409d80522b5a04dc02916f10266014867c812356a4001408b9ee2000a044ca110005021e4638002810b481400140838e46000a040c71f000501ee0148d6880f300a46b840558052015203bc0291a7501d60148d7280e300a46b3406f80522a22035c029151d01860148a8680bf00a45dc405b80522eca02bc0291af1013e0148c4c809b00a452f40498052312a020c02918a100e639b8002806f00a459640318052312200dc55f000500661cc8002801b00a49bb400b805207c2000c0030032008c2af801b001a000401880d100821172000c01b000209cc7b140018006013c8848049006e0004165801b0032008c2af800b0cae430421f932d225e12cc8a3803902d6008c00c81b50099003600d82730006013c006801b0032008c2af80050e6a195c32e843f00c601ecad0890e809f09b400d400d805212cc06580cd221248a4024803700020b2c03080230032002c0278129001a0132027c023003206cc026c17320c50126011801903060a0a01bc25f00370064011818300061c7c00c80230cae0d1c854855f1ec6018c01b801a806b06c413d40318032060c011d1bd0005006e00192e91ec6002c32e841b08ee006c0278fd28037129402b4019805200940099139000a002c028801b017a006200dc029000a002c04d40138bd6000a005c00502be002c00983a3228a006c8ea80d102b2200400187350c2a012200dc01300160e8c8a281a30036175c0cc80a70175006e014801300160e8c8a281a302be1594928853301ae066406180b88027) (q (ReplayFast.packedGroup 4 0x360048162800f005400f8009000e005c59f85c300d20044054800c802f000401d8017007e016c001802d00d9005e00f805f00d20056001806c802701a42e64011810202143a7869f0b4a0bda000c03f004a00a40038081000200540098003000a004403980c7014e005a008c5a1000e007c00180810a7e014c0088231002d000613c8000802b00e4000400980320002003c04b000300fc00080070052106a003c009000e008c002801b017100260008003003e008c0478015004e024c05980c10a1200fc0a78421003602440188439005d0006001801f0012023404980b301820e2c2848001050e273c03489dc80130254004806301de0094003800900c60074001801f043200f401a4009803a00240118175000e020c03e807f04d20864a2f85b306da022c1fd809a803b008c0048007010a02bc012801d00c605d4019401d810e000c00f80070106072492080bf00420292004c0410056008c04780270126030404895a7001210e400e40418006001c002803f012d00ae001802a806b133c044402980ca00a2019c269293900c600380052b4e025a003c023000e05cc96d8006805f035405b4007807e001a015c5650045001e040801f0006001c000924123760262003c02b000e000c00f8005075e18d2015c0230056006c0c180a7004a) (ReplayFast.packedGroup 2 0x280250016000c00f800700020ebc1d98065006d00060038003003e00fc4f88001001a000c00f80070bce002401d810900ed0036001801f0019000e0038003007e027a004c3af000d000e000803b001e5404432883529d6003ca80886510b2004c00480032ab9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36200 : (runProg 6 (evenMask 217) (s36200,get4 s36200 0) p36200).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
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
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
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
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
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
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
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
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h64 h78 h80 h84 h93 h100 h107 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s36200 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,(R Z7108 u28 28),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),Z4655,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1723,Z5391,Z1723,Z1723⟩,⟨(R u121 Z2550 121),Z5777,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R Z189 u100 100),Z3825,(R Z7279 u44 44),(R Z189 u100 100)⟩,⟨Z1038,Z4827,Z1038,Z1038⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5477 u107 107),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2767 u125 125),Z6126,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4218 u107 107),(R Z7669 u44 44),(R u65 Z415 65)⟩,⟨Z1212,Z5220,Z1212,Z1212⟩,⟨(R Z2077 u100 100),(R Z5568 u93 93),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u121 Z2961 121),Z6742,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z588,(R Z4399 u93 93),Z588,Z588⟩,⟨(R u84 Z1428 84),Z5319,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2332,Z5650,Z2332,Z2332⟩,⟨Z3382,Z6866,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3677,Z7145,(R u65 Z27 65)⟩,⟨(R u84 Z891 84),Z4710,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1762 u100 100),Z5412,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2611,(R Z5809 u107 107),Z2611,Z2611⟩⟩,⟨⟨Z289,Z3861,Z7505,Z289⟩,⟨(R u30 Z1081 30),Z4849,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z1966,(R Z5510 u93 93),Z1966,Z1966⟩,⟨Z2826,Z6406,Z2826,Z2826⟩⟩,⟨⟨(R Z462 u14 14),Z4255,Z7724,(R Z462 u14 14)⟩,⟨(R u57 Z1242 57),(R Z5238 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),(R Z5591 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3046 121),Z6763,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),Z4455,(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨(R u30 Z1455 30),(R Z5336 u93 93),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R (R Z5672 u100 100) u107 107),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3434,Z6893,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,Z7210,(R u1 Z43 1)⟩,⟨Z932,Z4782,Z932,Z932⟩,⟨(R Z1817 u107 107),Z5432,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2652,Z5841,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z326 71),Z3959,(R Z7574 u44 44),(R u71 Z326 71)⟩,⟨(R Z1126 u94 94),Z4883,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1993 7),(R (R Z5527 u93 93) u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z2862 127),(R Z6550 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z496,Z4291,(R Z7754 u28 28),Z496⟩,⟨Z1328,(R Z5255 u100 100),Z1328,Z1328⟩,⟨Z2185,Z5609,Z2185,Z2185⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z6814 u44 44),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4498 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1585,(R (R Z5354 u100 100) u107 107),Z1585,Z1585⟩,⟨(R Z2449 u107 107),(R Z5699 u100 100),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3505,Z6964,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3778,(R Z7251 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1001 84),(R Z4801 u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1902,(R Z5451 u100 100),Z1902,Z1902⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z5990 u28 28),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4038,Z7612,(R u80 (R u71 Z362 71) 80)⟩,⟨(R u71 Z1163 71),(R Z5199 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2036,(R Z5547 u93 93),Z2036,Z2036⟩,⟨(R u116 Z2917 116),Z6720,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z548,Z4350,Z7802,Z548⟩,⟨Z1384,Z5287,Z1384,Z1384⟩,⟨Z2287,Z5627,Z2287,Z2287⟩,⟨Z3326,(R Z6842 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u78 Z799 78) 80),(R Z4555 u107 107),(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨(R u1 Z1663 1),Z5371,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u80 Z2498 80),Z5732,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3578,Z7017,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3656,Z7123,(R u1 Z13 1)⟩,⟨(R u65 Z856 65),Z4667,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1734,Z5395,Z1734,Z1734⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5786,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3829,(R Z7322 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1049,Z4832,Z1049,Z1049⟩,⟨Z1951,Z5485,Z1951,Z1951⟩,⟨(R u126 Z2800 126),Z6178,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4227,(R Z7692 u28 28),(R u65 Z427 65)⟩,⟨(R u84 Z1220 84),(R Z5225 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2081 u100 100),(R Z5573 u93 93),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6748,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z599,(R Z4412 u93 93),Z599,Z599⟩,⟨Z1432,Z5323,Z1432,Z1432⟩,⟨(R Z2344 u125 125),(R Z5657 u100 100),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3388,(R Z6874 u44 44),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3694,Z7153,(R u65 Z31 65)⟩,⟨Z899,Z4769,Z899,Z899⟩,⟨Z1767,(R (R Z5419 u93 93) u100 100),Z1767,Z1767⟩,⟨Z2632,Z5818,Z2632,Z2632⟩⟩,⟨⟨Z296,Z3866,(R Z7526 u28 28),Z296⟩,⟨Z1088,Z4856,Z1088,Z1088⟩,⟨Z1972,(R Z5514 u93 93),Z1972,Z1972⟩,⟨Z2838,Z6430,Z2838,Z2838⟩⟩,⟨⟨(R u78 Z473 78),Z4263,(R (R Z7737 u28 28) u44 44),(R u78 Z473 78)⟩,⟨(R u121 Z1270 121),Z5242,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5595 u100 100),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3059 121),(R Z6775 u44 44),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4471 u100 100),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5341,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2406,(R Z5682 u100 100),Z2406,Z2406⟩,⟨Z3445,(R Z6897 u44 44),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,Z7220,(R u65 Z63 65)⟩,⟨(R Z941 u20 20),(R Z4787 u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1831,Z5436,Z1831,Z1831⟩,⟨Z2659,Z5855,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z330 71),Z3988,(R Z7589 u28 28),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),Z4891,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),(R Z5532 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 Z2869 127),Z6610,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z503,Z4298,(R Z7762 u28 28),Z503⟩,⟨(R Z1340 u94 94),Z5266,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2202,Z5613,Z2202,Z2202⟩,⟨(R u127 Z3257 127),Z6822,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4506 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u127 Z1597 127),(R Z5358 u100 100),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R Z5708 u107 107),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3521,(R Z6982 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3786,(R Z7256 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z4814 u93 93) u100 100),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1911,Z5459,Z1911,Z1911⟩,⟨(R (R Z2741 u54 54) u61 61),Z6006,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),Z4194,(R Z7623 u44 44),(R u71 Z366 71)⟩,⟨(R u71 Z1171 71),Z5203,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2047,(R (R Z5552 u93 93) u107 107),Z2047,Z2047⟩,⟨(R u57 Z2940 57),Z6725,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R (R Z4375 u93 93) u100 100),(R Z7814 u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1389,Z5299,Z1389,Z1389⟩,⟨(R (R Z2292 u100 100) u107 107),Z5633,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3339,(R Z6847 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u80 Z804 80),Z4582,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u65 Z1689 65),Z5377,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2512 57),Z5741,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3609,Z7045,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,(R Z7131 u28 28),(R u1 Z18 1)⟩,⟨Z882,Z4682,Z882,Z882⟩,⟨Z1746,Z5400,Z1746,Z1746⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5794 u107 107),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3835,(R Z7356 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1072,Z4836,Z1072,Z1072⟩,⟨Z1955,Z5494,Z1955,Z1955⟩,⟨(R u126 Z2809 126),Z6350,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z436,Z4235,(R Z7701 u44 44),Z436⟩,⟨Z1224,(R Z5229 u93 93),Z1224,Z1224⟩,⟨(R u57 Z2089 57),(R Z5579 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3018,Z6753,Z3018,Z3018⟩⟩,⟨⟨Z625,(R Z4423 u100 100),Z625,Z625⟩,⟨Z1436,(R (R Z5328 u93 93) u100 100),Z1436,Z1436⟩,⟨(R u126 Z2377 126),(R (R Z5663 u100 100) u107 107),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3415,Z6884,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z35,Z3710,(R Z7163 u44 44),Z35⟩,⟨(R u84 Z904 84),Z4773,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1787,(R Z5423 u93 93),Z1787,Z1787⟩,⟨(R Z2637 u52 52),Z5825,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z317 7),Z3895,Z7539,(R u7 Z317 7)⟩,⟨Z1106,Z4864,Z1106,Z1106⟩,⟨Z1976,(R Z5518 u93 93),Z1976,Z1976⟩,⟨(R Z2851 u63 63),(R Z6494 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z480,Z4271,(R (R Z7744 u28 28) u44 44),Z480⟩,⟨(R Z1282 u93 93),(R Z5247 u100 100),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2164,Z5600,Z2164,Z2164⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6801,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4478 u100 100) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5345,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2425 u63 63),(R Z5687 u100 100),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3488,Z6909,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3758,Z7231,(R u65 Z67 65)⟩,⟨(R u84 Z947 84),Z4791,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1871,Z5440,Z1871,Z1871⟩,⟨(R u116 (R u84 Z2696 84) 116),Z5866,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨Z334,(R Z4002 u100 100),(R (R Z7593 u28 28) u44 44),Z334⟩,⟨(R u7 Z1141 7),Z4899,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),(R Z5536 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6658 u44 44),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z519,Z4306,Z7769,Z519⟩,⟨Z1361,Z5274,Z1361,Z1361⟩,⟨Z2209,(R Z5618 u107 107),Z2209,Z2209⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6832,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z788 78) 80),Z4530,(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨(R u30 Z1608 30),Z5363,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2482,Z5715,Z2482,Z2482⟩,⟨Z3546,(R Z6995 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z159,Z3805,Z7266,Z159⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z4818 u93 93),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1921,(R Z5464 u107 107),Z1921,Z1921⟩,⟨Z2748,Z6026,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z370 71),Z4203,(R Z7644 u28 28),(R u71 Z370 71)⟩,⟨Z1182,(R Z5208 u93 93),Z1182,Z1182⟩,⟨Z2053,(R (R Z5556 u93 93) u107 107),Z2053,Z2053⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6731,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u80 Z578 80),(R Z4383 u93 93),(R Z7823 u44 44),(R u80 Z578 80)⟩,⟨Z1393,Z5308,Z1393,Z1393⟩,⟨Z2310,Z5639,Z2310,Z2310⟩,⟨Z3357,Z6857,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z817 1),(R Z4602 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),(R Z5382 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2524 57),(R Z5756 u107 107),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3620,Z7061,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3671,(R Z7136 u28 28),(R u65 Z22 65)⟩,⟨(R Z886 u20 20),Z4698,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1758,Z5405,Z1758,Z1758⟩,⟨(R u116 Z2598 116),(R Z5803 u107 107),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R Z269 u14 14),Z3854,Z7489,(R Z269 u14 14)⟩,⟨Z1076,(R Z4843 u100 100),Z1076,Z1076⟩,⟨Z1961,Z5501,Z1961,Z1961⟩,⟨(R u126 Z2816 126),Z6382,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z454,Z4246,Z7713,Z454⟩,⟨Z1228,(R Z5233 u93 93),Z1228,Z1228⟩,⟨(R u121 Z2115 121),(R Z5587 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3032 57),Z6758,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R Z4434 u107 107),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨(R u84 Z1440 84),(R Z5332 u93 93),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u126 Z2386 126),(R Z5667 u100 100),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3425,Z6889,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,Z7181,(R u1 Z39 1)⟩,⟨Z908,Z4778,Z908,Z908⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5427 u93 93),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u116 Z2646 116),Z5835,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z3939 u107 107),(R Z7548 u44 44),(R u71 Z321 71)⟩,⟨Z1118,(R Z4870 u107 107),Z1118,Z1118⟩,⟨(R u7 Z1986 7),(R (R (R Z5523 u93 93) u100 100) u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2855,(R Z6518 u44 44),Z2855,Z2855⟩⟩,⟨⟨(R u78 Z485 78),Z4283,(R Z7749 u28 28),(R u78 Z485 78)⟩,⟨(R u30 Z1305 30),(R Z5251 u100 100),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2175,Z5604,Z2175,Z2175⟩,⟨(R Z3120 u128 128),(R Z6808 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4490 u100 100),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1559,Z5349,Z1559,Z1559⟩,⟨(R u127 Z2435 127),(R Z5694 u100 100),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3498,(R Z6913 u44 44),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,(R Z7244 u44 44),(R u65 Z71 65)⟩,⟨Z969,Z4795,Z969,Z969⟩,⟨Z1895,(R (R Z5445 u100 100) u107 107),Z1895,Z1895⟩,⟨(R u116 Z2703 116),Z5962,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4022,(R Z7601 u44 44),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),Z5195,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),(R (R Z5542 u93 93) u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2908,Z6714,Z2908,Z2908⟩⟩,⟨⟨(R Z543 u107 107),(R Z4322 u100 100),Z7797,(R Z543 u107 107)⟩,⟨Z1373,(R Z5281 u107 107),Z1373,Z1373⟩,⟨(R Z2214 u44 44),(R Z5622 u107 107),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3319,Z6836,Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u78 Z795 78) 80),Z4542,(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨(R u80 Z1640 80),Z5367,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u80 Z2489 80),Z5725,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3570,(R Z7000 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3821,Z7272,(R Z165 u20 20)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z4822 u93 93),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1925,Z5470,Z1925,Z1925⟩,⟨Z2758,Z6058,Z2758,Z2758⟩⟩,⟨⟨(R u1 Z395 1),Z4212,(R Z7651 u28 28),(R u1 Z395 1)⟩,⟨(R Z1205 u20 20),(R Z5213 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2059,(R Z5563 u93 93),Z2059,Z2059⟩,⟨(R u121 Z2953 121),Z6737,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u80 Z583 80),(R Z4391 u93 93),(R Z7829 u44 44),(R u80 Z583 80)⟩,⟨Z1424,(R Z5315 u100 100),Z1424,Z1424⟩,⟨(R (R Z2319 u46 46) u61 61),Z5644,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3375,Z6862,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z827 1),Z4631,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1704 65),(R Z5386 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),Z5766,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3642,(R Z7097 u28 28),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R Z7118 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),Z4658,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1724,Z5392,Z1724,Z1724⟩,⟨(R u121 Z2551 121),Z5779,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z194,Z3826,(R Z7283 u44 44),Z194⟩,⟨Z1044,Z4828,Z1044,Z1044⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5478 u107 107),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2769 u125 125),(R Z6130 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4219 u107 107),(R Z7689 u28 28),(R u65 Z421 65)⟩,⟨(R u84 Z1215 84),(R Z5222 u93 93),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2078 u100 100),(R Z5569 u93 93),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z2962 121),Z6743,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u80 Z590 80),(R Z4403 u93 93),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u84 Z1429 84),Z5320,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2334,(R Z5653 u100 100),Z2334,Z2334⟩,⟨Z3384,Z6868,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3689,Z7147,(R u65 Z28 65)⟩,⟨(R u84 Z892 84),Z4711,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1763,Z5413,Z1763,Z1763⟩,⟨Z2613,(R Z5812 u107 107),Z2613,Z2613⟩⟩,⟨⟨(R u78 Z290 78),Z3862,(R Z7508 u44 44),(R u78 Z290 78)⟩,⟨Z1082,Z4852,Z1082,Z1082⟩,⟨Z1968,(R Z5511 u93 93),Z1968,Z1968⟩,⟨Z2829,(R Z6410 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R Z465 u14 14),Z4256,(R Z7729 u44 44),(R Z465 u14 14)⟩,⟨(R u57 Z1248 57),Z5239,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2131 u107 107),(R Z5592 u100 100),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z3048 121),(R Z6769 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u80 (R u78 Z691 78) 80),Z4462,(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,⟨Z1461,(R Z5337 u93 93),Z1461,Z1461⟩,⟨(R u126 (R u78 Z2394 78) 126),(R (R Z5676 u100 100) u107 107),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3437,Z6894,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R Z7211 u44 44),(R u1 Z44 1)⟩,⟨Z935,Z4784,Z935,Z935⟩,⟨Z1819,Z5433,Z1819,Z1819⟩,⟨Z2655,Z5848,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z327 71),Z3967,(R Z7578 u28 28),(R u71 Z327 71)⟩,⟨(R Z1127 u94 94),Z4886,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1995 7),(R (R Z5528 u93 93) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 Z2865 127),(R (R Z6554 u28 28) u44 44),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z497,Z4292,(R Z7756 u28 28),Z497⟩,⟨(R Z1336 u94 94),(R Z5256 u100 100),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2186,Z5610,Z2186,Z2186⟩,⟨(R u127 Z3254 127),Z6818,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4500 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u127 Z1586 127),(R Z5355 u100 100),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2454,(R Z5700 u100 100),Z2454,Z2454⟩,⟨Z3506,(R Z6972 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3780,(R Z7252 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z4803,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1903,(R Z5452 u100 100),Z1903,Z1903⟩,⟨Z2719,Z5994,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z363 71),Z4042,Z7613,(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),Z5200,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2041,(R Z5548 u93 93),Z2041,Z2041⟩,⟨(R u116 Z2923 116),(R Z6721 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z4358,(R Z7808 u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1385,Z5289,Z1385,Z1385⟩,⟨(R (R Z2289 u100 100) u107 107),Z5629,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3328,(R Z6843 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u78 Z800 78) 80),Z4562,(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨(R u1 Z1666 1),Z5374,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2501 u128 128),Z5736,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3579,(R Z7018 u44 44),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3658,(R Z7128 u28 28),(R u1 Z14 1)⟩,⟨Z859,Z4674,Z859,Z859⟩,⟨Z1735,Z5397,Z1735,Z1735⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5789 u107 107),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3830,(R Z7333 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1053,Z4833,Z1053,Z1053⟩,⟨Z1952,Z5486,Z1952,Z1952⟩,⟨(R u126 Z2803 126),(R Z6194 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4228,(R (R Z7693 u28 28) u44 44),(R u65 Z428 65)⟩,⟨(R u84 Z1221 84),(R (R Z5226 u93 93) u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2082 u100 100),(R Z5574 u93 93),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6750,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z615,(R Z4415 u93 93),Z615,Z615⟩,⟨Z1433,Z5324,Z1433,Z1433⟩,⟨(R Z2345 u125 125),(R Z5658 u100 100),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3390,Z6875,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3696,(R Z7154 u44 44),(R u65 Z32 65)⟩,⟨(R u84 Z901 84),(R Z4770 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1768,(R Z5420 u93 93),Z1768,Z1768⟩,⟨Z2633,Z5820,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z304 7),Z3868,(R (R Z7527 u28 28) u44 44),(R u7 Z304 7)⟩,⟨(R u30 Z1090 30),Z4857,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1973,(R Z5515 u93 93),Z1973,Z1973⟩,⟨Z2848,(R Z6434 u44 44),Z2848,Z2848⟩⟩,⟨⟨Z476,(R Z4266 u100 100),(R Z7741 u28 28),Z476⟩,⟨(R u121 Z1271 121),Z5243,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5596 u100 100),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3071,Z6794,Z3071,Z3071⟩⟩,⟨⟨Z705,(R Z4472 u100 100),Z705,Z705⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5342,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2408,(R Z5683 u100 100),Z2408,Z2408⟩,⟨Z3446,Z6898,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3750,Z7222,(R u65 Z64 65)⟩,⟨(R Z942 u20 20),Z4788,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5437,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2665,Z5857,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z331 71),Z3990,(R Z7590 u28 28),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),Z4892,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2010 71),(R (R Z5533 u93 93) u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2874,(R Z6614 u44 44),Z2874,Z2874⟩⟩,⟨⟨Z512,Z4299,(R (R Z7763 u28 28) u44 44),Z512⟩,⟨Z1341,(R Z5268 u107 107),Z1341,Z1341⟩,⟨Z2204,Z5614,Z2204,Z2204⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z6825 u44 44),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4518 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u127 Z1598 127),(R Z5359 u100 100),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),Z5710,(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3522,(R Z6988 u44 44),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3789,Z7258,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1007 84),(R Z4815 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1914,Z5460,Z1914,Z1914⟩,⟨(R (R Z2743 u54 54) u61 61),Z6010,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z367 71),Z4196,Z7624,(R u71 Z367 71)⟩,⟨(R u71 Z1172 71),Z5204,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2048,(R (R Z5553 u93 93) u107 107),Z2048,Z2048⟩,⟨(R u57 Z2945 57),Z6726,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u80 Z573 80),(R (R Z4376 u93 93) u100 100),Z7818,(R u80 Z573 80)⟩,⟨Z1390,Z5301,Z1390,Z1390⟩,⟨(R (R Z2293 u100 100) u107 107),Z5634,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3351,Z6849,Z3351,Z3351⟩⟩,⟨⟨(R u80 Z809 80),(R Z4590 u107 107),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u65 Z1692 65),Z5378,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2515 57),Z5748,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3611,Z7046,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3666,(R Z7132 u28 28),(R u65 Z19 65)⟩,⟨Z883,Z4683,Z883,Z883⟩,⟨Z1755,Z5401,Z1755,Z1755⟩,⟨(R u116 Z2587 116),(R Z5796 u107 107),(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3837,(R Z7357 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1073 u93 93),(R Z4838 u100 100),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1956,Z5495,Z1956,Z1956⟩,⟨(R u126 Z2812 126),Z6358,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z440,Z4236,Z7705,Z440⟩,⟨(R u84 Z1225 84),(R Z5230 u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2095 57),(R Z5581 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3020 57),(R Z6754 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z629 78),Z4425,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u84 Z1437 84),(R Z5329 u93 93),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u126 Z2380 126),(R Z5664 u100 100),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3418,Z6885,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3712,Z7164,(R u1 Z36 1)⟩,⟨(R u84 Z905 84),Z4774,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1788,(R Z5424 u93 93),Z1788,Z1788⟩,⟨(R u116 Z2642 116),Z5826,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3915,Z7541,(R u71 Z318 71)⟩,⟨Z1108,Z4865,Z1108,Z1108⟩,⟨Z1977,(R Z5519 u93 93),Z1977,Z1977⟩,⟨Z2852,Z6502,Z2852,Z2852⟩⟩,⟨⟨Z482,Z4275,(R Z7745 u28 28),Z482⟩,⟨Z1288,(R Z5248 u100 100),Z1288,Z1288⟩,⟨Z2166,Z5601,Z2166,Z2166⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z6802 u44 44),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4480 u100 100) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5346,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2426 u63 63),(R Z5688 u100 100),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3489,Z6910,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,(R Z7238 u28 28),(R u65 Z68 65)⟩,⟨(R u84 Z948 84),Z4792,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1879,Z5441,Z1879,Z1879⟩,⟨(R u116 Z2697 116),Z5869,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4006,(R Z7594 u28 28),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),Z4901,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),(R Z5538 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6674 u44 44),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z522,Z4307,(R Z7778 u44 44),Z522⟩,⟨(R Z1364 u28 28),Z5275,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2210 u44 44),(R Z5619 u107 107),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z6833,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u80 Z790 80),Z4531,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5364 u107 107),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u80 Z2484 80),(R Z5717 u107 107),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3547,(R Z6996 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3806,Z7267,(R Z162 u20 20)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z4819 u93 93),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1922,Z5467,Z1922,Z1922⟩,⟨Z2749,Z6030,Z2749,Z2749⟩⟩,⟨⟨Z387,(R Z4206 u100 100),(R Z7645 u28 28),Z387⟩,⟨Z1197,Z5209,Z1197,Z1197⟩,⟨Z2054,(R (R Z5557 u93 93) u107 107),Z2054,Z2054⟩,⟨(R u121 Z2949 121),Z6732,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u80 Z579 80),(R Z4384 u93 93),Z7824,(R u80 Z579 80)⟩,⟨Z1421,Z5310,Z1421,Z1421⟩,⟨Z2313,Z5640,Z2313,Z2313⟩,⟨Z3359,Z6858,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z819 1),(R Z4603 u107 107),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1700 65),(R Z5383 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2535 121),(R Z5757 u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3633,(R Z7085 u28 28),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3672,Z7138,(R u65 Z23 65)⟩,⟨(R Z887 u20 20),Z4699,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1759 u100 100),Z5406,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2599 116),(R Z5804 u107 107),(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z270,Z3858,(R Z7491 u28 28),Z270⟩,⟨Z1077,(R Z4845 u100 100),Z1077,Z1077⟩,⟨Z1962,Z5503,Z1962,Z1962⟩,⟨(R u126 Z2818 126),(R Z6386 u44 44),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z455,Z4247,(R Z7714 u44 44),Z455⟩,⟨Z1232,(R Z5235 u100 100),Z1232,Z1232⟩,⟨(R u121 Z2117 121),(R Z5588 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3033 57),Z6759,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),Z4445,(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨Z1443,(R Z5333 u93 93),Z1443,Z1443⟩,⟨(R u126 Z2388 126),(R Z5668 u100 100),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3427,Z6890,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3718,Z7203,(R u1 Z40 1)⟩,⟨Z910,Z4779,Z910,Z910⟩,⟨(R Z1814 u100 100),(R Z5428 u93 93),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2647 116),Z5838,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3947,(R Z7557 u44 44),(R u71 Z322 71)⟩,⟨Z1121,(R Z4874 u107 107),Z1121,Z1121⟩,⟨(R u7 Z1987 7),(R (R Z5524 u93 93) u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 Z2856 127),Z6530,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z486,Z4284,(R (R Z7750 u28 28) u44 44),Z486⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5252 u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2177,Z5605,Z2177,Z2177⟩,⟨(R u126 Z3204 126),Z6810,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4492 u100 100),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1564,Z5350,Z1564,Z1564⟩,⟨(R u127 Z2437 127),(R Z5695 u100 100),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3500,Z6920,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3763,(R Z7248 u28 28),Z88⟩,⟨(R u84 Z997 84),Z4796,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1897,(R Z5448 u100 100),Z1897,Z1897⟩,⟨(R u116 (R u84 Z2705 84) 116),Z5974,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u7 Z341 7),Z4026,Z7605,(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),(R Z5196 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),(R Z5543 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u116 Z2910 116),Z6717,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R Z544 u107 107),Z4329,Z7798,(R Z544 u107 107)⟩,⟨Z1375,(R Z5282 u107 107),Z1375,Z1375⟩,⟨Z2280,(R Z5623 u107 107),Z2280,Z2280⟩,⟨Z3321,(R Z6839 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u80 (R u78 Z796 78) 80),Z4543,(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨(R u80 Z1649 80),Z5368,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2491,Z5726,Z2491,Z2491⟩,⟨Z3572,Z7009,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3822,Z7273,(R Z166 u20 20)⟩,⟨(R u84 Z1017 84),(R Z4823 u93 93),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1928,Z5471,Z1928,Z1928⟩,⟨Z2761,(R Z6062 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u1 Z398 1),Z4214,Z7660,(R u1 Z398 1)⟩,⟨Z1206,Z5216,Z1206,Z1206⟩,⟨Z2070,(R Z5564 u93 93),Z2070,Z2070⟩,⟨(R u121 Z2955 121),(R Z6738 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u80 Z584 80),(R Z4392 u93 93),Z7834,(R u80 Z584 80)⟩,⟨(R u84 Z1425 84),Z5316,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5645,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3376,Z6863,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z843 65),Z4640,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1706,(R Z5387 u107 107),Z1706,Z1706⟩,⟨(R u121 Z2544 121),Z5768,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3644,Z7099,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3653,Z7120,(R u1 Z6 1)⟩,⟨(R u65 Z853 65),Z4662,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1726,Z5393,Z1726,Z1726⟩,⟨Z2556,Z5781,Z2556,Z2556⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3827,Z7286,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1046,(R Z4829 u107 107),Z1046,Z1046⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5479 u107 107),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2770 u125 125),Z6138,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4220 u107 107),(R Z7690 u28 28),(R u65 Z422 65)⟩,⟨Z1217,(R (R Z5223 u93 93) u100 100),Z1217,Z1217⟩,⟨(R Z2079 u100 100),(R Z5570 u93 93),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u121 Z2963 121),(R Z6744 u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u80 Z591 80),(R Z4407 u93 93),(R u80 Z591 80),(R u80 Z591 80)⟩,⟨Z1430,Z5321,Z1430,Z1430⟩,⟨Z2336,(R (R Z5654 u100 100) u107 107),Z2336,Z2336⟩,⟨Z3385,Z6869,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3690,(R Z7148 u44 44),(R u65 Z29 65)⟩,⟨(R u84 Z894 84),Z4722,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1764 u100 100),Z5415,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2626,(R Z5814 u107 107),Z2626,Z2626⟩⟩,⟨⟨(R u78 Z291 78),Z3863,(R Z7512 u28 28),(R u78 Z291 78)⟩,⟨(R u30 Z1084 30),Z4853,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z1969,(R (R Z5512 u93 93) u107 107),Z1969,Z1969⟩,⟨Z2831,Z6418,Z2831,Z2831⟩⟩,⟨⟨(R u78 Z467 78),(R Z4259 u93 93),(R Z7734 u28 28),(R u78 Z467 78)⟩,⟨(R u57 Z1254 57),Z5240,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2136,(R Z5593 u100 100),Z2136,Z2136⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6771,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u80 (R u78 Z693 78) 80),Z4464,(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨Z1464,(R Z5338 u93 93),Z1464,Z1464⟩,⟨Z2401,(R (R Z5678 u100 100) u107 107),Z2401,Z2401⟩,⟨Z3441,Z6895,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3737,(R Z7217 u28 28),(R u1 Z45 1)⟩,⟨(R Z938 u20 20),(R Z4785 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1822,(R Z5434 u107 107),Z1822,Z1822⟩,⟨Z2656,Z5850,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z328 71),Z3982,Z7581,(R u71 Z328 71)⟩,⟨(R Z1128 u94 94),Z4889,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1996 7),(R (R Z5529 u93 93) u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 Z2866 127),(R Z6586 u44 44),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z499,Z4295,(R (R Z7759 u28 28) u44 44),Z499⟩,⟨(R Z1337 u94 94),Z5258,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2187,Z5611,Z2187,Z2187⟩,⟨(R u127 Z3255 127),(R Z6819 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4502 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u127 Z1588 127),(R Z5356 u100 100),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z5703 u100 100),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3517,Z6976,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3782,(R (R Z7253 u28 28) u44 44),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1004 84),Z4807,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1905,Z5454,Z1905,Z1905⟩,⟨Z2735,Z5998,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z364 71),Z4191,(R Z7614 u44 44),(R u71 Z364 71)⟩,⟨(R u71 Z1167 71),Z5201,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2042,(R Z5549 u93 93),Z2042,Z2042⟩,⟨(R Z2928 u128 128),Z6723,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4371 u93 93),Z7809,(R (R Z570 u28 28) u44 44)⟩,⟨Z1386,Z5296,Z1386,Z1386⟩,⟨(R (R Z2290 u100 100) u107 107),Z5630,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3335,(R (R Z6844 u28 28) u44 44),Z3335,Z3335⟩⟩,⟨⟨(R u80 Z801 80),Z4570,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R u1 Z1672 1),Z5375,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2507,Z5738,Z2507,Z2507⟩,⟨Z3591,(R Z7027 u44 44),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3661,(R Z7129 u28 28),(R u1 Z15 1)⟩,⟨Z864,Z4675,Z864,Z864⟩,⟨Z1743,Z5398,Z1743,Z1743⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5790 u107 107),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3831,(R Z7354 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1056,Z4834,Z1056,Z1056⟩,⟨Z1953,Z5490,Z1953,Z1953⟩,⟨(R u126 Z2806 126),Z6202,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4230,(R Z7696 u28 28),(R u65 Z430 65)⟩,⟨Z1222,(R Z5227 u93 93),Z1222,Z1222⟩,⟨Z2083,(R Z5575 u93 93),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6751,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4416 u93 93),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u84 Z1434 84),Z5325,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2346 u125 125),(R Z5659 u100 100),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3412,(R Z6878 u44 44),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3707,Z7155,(R u65 Z33 65)⟩,⟨(R u84 Z902 84),Z4771,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1771,(R Z5421 u93 93),Z1771,Z1771⟩,⟨(R Z2634 u52 52),Z5823,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z308 7),Z3875,Z7532,(R u7 Z308 7)⟩,⟨Z1103,Z4862,Z1103,Z1103⟩,⟨Z1974,(R Z5516 u93 93),Z1974,Z1974⟩,⟨(R Z2849 u63 63),Z6446,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4267 u100 100),(R Z7742 u28 28),(R u78 Z478 78)⟩,⟨(R u121 Z1276 121),Z5244,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5598,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z6796 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4474 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5343 u107 107),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2414,(R Z5684 u100 100),Z2414,Z2414⟩,⟨Z3447,Z6900,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R Z7223 u44 44),(R u65 Z65 65)⟩,⟨Z943,Z4789,Z943,Z943⟩,⟨(R Z1841 u52 52),Z5438,(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨(R u116 Z2693 116),Z5858,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z332 71),(R Z3996 u93 93),(R Z7591 u28 28),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),Z4894,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2012 71),(R Z5534 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2878,Z6634,Z2878,Z2878⟩⟩,⟨⟨Z514,Z4300,(R (R Z7765 u28 28) u44 44),Z514⟩,⟨Z1355,Z5272,Z1355,Z1355⟩,⟨Z2207,Z5615,Z2207,Z2207⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z6829 u28 28),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z785 78) 80),Z4526,(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨(R Z1600 u93 93),(R Z5360 u100 100),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),Z5711,(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3524,(R Z6993 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z141,Z3801,(R Z7261 u44 44),Z141⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z4816 u93 93),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1919,Z5461,Z1919,Z1919⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6014 u44 44),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4199 u93 93),(R Z7633 u28 28),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u71 Z1174 71),Z5205,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2049,(R (R Z5554 u93 93) u107 107),Z2049,Z2049⟩,⟨(R u57 Z2946 57),(R Z6727 u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z576,(R Z4379 u93 93),(R Z7819 u44 44),Z576⟩,⟨Z1391,Z5303,Z1391,Z1391⟩,⟨(R Z2294 u100 100),Z5635,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3352,(R Z6852 u44 44),Z3352,Z3352⟩⟩,⟨⟨Z811,(R Z4594 u107 107),Z811,Z811⟩,⟨(R u65 Z1694 65),Z5379,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2518 57),Z5750,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3613,Z7048,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3668,(R (R Z7133 u28 28) u44 44),(R u65 Z20 65)⟩,⟨Z884,Z4686,Z884,Z884⟩,⟨Z1756,Z5403,Z1756,Z1756⟩,⟨(R u116 Z2589 116),(R Z5800 u107 107),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z247,Z3839,(R (R Z7358 u28 28) u44 44),Z247⟩,⟨(R Z1074 u93 93),(R (R Z4840 u100 100) u107 107),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1957,Z5496,Z1957,Z1957⟩,⟨(R u126 Z2813 126),Z6370,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z443,Z4239,Z7707,Z443⟩,⟨(R u84 Z1226 84),(R Z5231 u93 93),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u57 Z2097 57),(R Z5582 u93 93),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3021 57),Z6756,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4429,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u84 Z1438 84),(R Z5330 u93 93),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2382 126),(R Z5665 u100 100),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3422,Z6887,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3713,(R Z7167 u44 44),(R u1 Z37 1)⟩,⟨(R u84 Z906 84),(R Z4775 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1790,(R Z5425 u93 93),Z1790,Z1790⟩,⟨(R u116 Z2643 116),Z5829,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z319 71),(R Z3927 u100 100),(R Z7542 u44 44),(R u71 Z319 71)⟩,⟨Z1109,Z4866,Z1109,Z1109⟩,⟨(R u7 Z1981 7),(R (R Z5521 u93 93) u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 Z2853 127),Z6506,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u78 Z483 78),(R Z4277 u107 107),(R Z7747 u28 28),(R u78 Z483 78)⟩,⟨(R u30 Z1293 30),(R (R Z5249 u100 100) u107 107),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2171,Z5602,Z2171,Z2171⟩,⟨(R u116 Z3105 116),Z6806,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4482 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1553,Z5347,Z1553,Z1553⟩,⟨Z2429,(R Z5691 u100 100),Z2429,Z2429⟩,⟨Z3491,Z6911,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3760,Z7241,(R u65 Z69 65)⟩,⟨(R u84 Z950 84),Z4793,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1893,(R Z5443 u100 100),Z1893,Z1893⟩,⟨(R u116 (R u84 Z2699 84) 116),Z5954,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4010,(R Z7596 u28 28),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),Z5193,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),(R Z5539 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6698 u44 44),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z540,Z4308,(R Z7783 u44 44),Z540⟩,⟨(R Z1365 u28 28),(R Z5277 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2212 u44 44),(R Z5620 u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3317,Z6834,Z3317,Z3317⟩⟩,⟨⟨(R u80 Z791 80),Z4534,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1637,Z5365,Z1637,Z1637⟩,⟨Z2485,(R Z5719 u107 107),Z2485,Z2485⟩,⟨Z3550,(R (R Z6997 u28 28) u44 44),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z163,Z3808,(R Z7268 u44 44),Z163⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z4820 u93 93),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1923,Z5468,Z1923,Z1923⟩,⟨Z2755,Z6046,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z389 1),(R Z4207 u100 100),(R Z7647 u28 28),(R u1 Z389 1)⟩,⟨Z1198,(R Z5210 u100 100),Z1198,Z1198⟩,⟨Z2055,(R Z5559 u93 93),Z2055,Z2055⟩,⟨(R u121 Z2951 121),Z6734,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z581,(R (R Z4387 u93 93) u107 107),Z7826,Z581⟩,⟨(R u84 Z1422 84),(R Z5313 u93 93),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5641,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3372,(R Z6859 u44 44),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z823 1),(R Z4610 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1701 65),(R Z5384 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2538 121),(R Z5758 u107 107),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3635,Z7088,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3674,Z7140,(R u65 Z25 65)⟩,⟨(R Z888 u20 20),Z4702,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1760 u100 100),Z5409,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2602 116),(R Z5805 u107 107),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R Z272 u14 14),Z3859,Z7494,(R Z272 u14 14)⟩,⟨(R u30 Z1078 30),(R Z4846 u100 100),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1963,Z5506,Z1963,Z1963⟩,⟨Z2821,Z6390,Z2821,Z2821⟩⟩,⟨⟨Z456,Z4248,Z7715,Z456⟩,⟨Z1235,Z5236,Z1235,Z1235⟩,⟨(R u121 Z2119 121),(R (R Z5589 u100 100) u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3034 57),(R Z6760 u44 44),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u80 (R u78 Z682 78) 80),Z4447,(R u80 (R u78 Z682 78) 80),(R u80 (R u78 Z682 78) 80)⟩,⟨(R u30 Z1449 30),(R Z5334 u93 93),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z5669 u100 100),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3428,(R Z6891 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,(R Z7205 u28 28),(R u1 Z41 1)⟩,⟨Z915,Z4780,Z915,Z915⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5429 u93 93),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u116 Z2649 116),Z5839,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z324 71),Z3951,Z7558,(R u71 Z324 71)⟩,⟨(R Z1123 u94 94),Z4878,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1990 7),(R (R Z5525 u93 93) u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z2859 127),(R Z6538 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z490,Z4287,(R Z7751 u28 28),Z490⟩,⟨Z1317,(R Z5253 u100 100),Z1317,Z1317⟩,⟨Z2180,Z5606,Z2180,Z2180⟩,⟨(R u126 Z3205 126),Z6811,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4494 u100 100),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1578 u63 63),(R Z5352 u100 100),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u127 Z2441 127),(R Z5696 u100 100),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3501,(R Z6955 u44 44),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3775,(R Z7249 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z998 84),Z4797,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1899,(R Z5449 u100 100),Z1899,Z1899⟩,⟨(R u116 (R u84 Z2707 84) 116),Z5978,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 Z344 7),Z4030,Z7607,(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),Z5197,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,(R Z5544 u93 93),Z2030,Z2030⟩,⟨Z2914,Z6718,Z2914,Z2914⟩⟩,⟨⟨(R Z545 u107 107),Z4331,(R Z7799 u44 44),(R Z545 u107 107)⟩,⟨Z1378,(R Z5283 u107 107),Z1378,Z1378⟩,⟨Z2281,Z5625,Z2281,Z2281⟩,⟨Z3323,(R Z6840 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u78 Z797 78) 80),Z4544,(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5369,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u80 Z2493 80),Z5729,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3574,Z7011,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3823,(R Z7274 u44 44),(R u84 Z181 84)⟩,⟨Z1023,(R Z4824 u93 93),Z1023,Z1023⟩,⟨Z1931,(R Z5475 u107 107),Z1931,Z1931⟩,⟨Z2764,(R Z6086 u44 44),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z401 1),Z4215,(R Z7663 u44 44),(R u1 Z401 1)⟩,⟨(R Z1207 u20 20),Z5218,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2071,(R Z5566 u93 93),Z2071,Z2071⟩,⟨(R u121 Z2956 121),Z6740,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u80 Z585 80),(R Z4395 u93 93),(R Z7843 u44 44),(R u80 Z585 80)⟩,⟨Z1426,Z5317,Z1426,Z1426⟩,⟨(R Z2321 u61 61),Z5647,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3378,Z6864,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z845 65),Z4650,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,(R Z5388 u107 107),Z1712,Z1712⟩,⟨(R u121 Z2547 121),Z5775,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3645,Z7100,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3654,Z7121,(R u1 Z7 1)⟩,⟨(R u65 Z854 65),Z4666,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1729,Z5394,Z1729,Z1729⟩,⟨Z2560,Z5784,Z2560,Z2560⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3828,(R Z7289 u44 44),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1047,Z4831,Z1047,Z1047⟩,⟨(R (R Z1950 u46 46) u54 54),Z5481,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2771 u125 125),Z6142,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z4224,(R Z7691 u28 28),(R u65 Z424 65)⟩,⟨(R u84 Z1219 84),(R Z5224 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2080,(R Z5572 u93 93),Z2080,Z2080⟩,⟨(R (R u121 Z2964 121) u125 125),Z6745,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z596,(R Z4411 u93 93),Z596,Z596⟩,⟨(R u84 Z1431 84),Z5322,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2342 u125 125),(R Z5655 u100 100),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3386,(R Z6870 u44 44),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3691,Z7152,(R u65 Z30 65)⟩,⟨Z895,Z4768,Z895,Z895⟩,⟨Z1765,(R Z5418 u93 93),Z1765,Z1765⟩,⟨Z2629,Z5817,Z2629,Z2629⟩⟩,⟨⟨(R u78 Z293 78),Z3864,(R Z7518 u44 44),(R u78 Z293 78)⟩,⟨(R u30 Z1087 30),Z4855,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1971,(R Z5513 u93 93),Z1971,Z1971⟩,⟨Z2832,Z6422,Z2832,Z2832⟩⟩,⟨⟨(R u78 Z472 78),(R Z4260 u93 93),(R Z7736 u28 28),(R u78 Z472 78)⟩,⟨(R u121 Z1265 121),Z5241,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5594 u100 100),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6774,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4470 u100 100),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1473 u61 61),(R Z5340 u100 100),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2402,(R Z5681 u100 100),Z2402,Z2402⟩,⟨Z3443,Z6896,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3738,Z7219,(R u65 Z62 65)⟩,⟨(R Z940 u20 20),Z4786,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1825,Z5435,Z1825,Z1825⟩,⟨Z2657,Z5854,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z329 71),Z3986,(R Z7588 u28 28),(R u71 Z329 71)⟩,⟨Z1129,Z4890,Z1129,Z1129⟩,⟨(R u7 Z1997 7),(R (R Z5530 u93 93) u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 Z2868 127),Z6602,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z500,Z4296,(R Z7760 u28 28),Z500⟩,⟨(R Z1339 u94 94),Z5264,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2188,Z5612,Z2188,Z2188⟩,⟨(R u127 Z3256 127),Z6821,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4503 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u127 Z1589 127),(R Z5357 u100 100),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R (R Z2476 u16 16) u44 44) u46 46),(R Z5705 u100 100),(R (R (R Z2476 u16 16) u44 44) u46 46),(R (R (R Z2476 u16 16) u44 44) u46 46)⟩,⟨Z3519,(R Z6978 u44 44),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3784,(R Z7254 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z4813 u93 93),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1909,Z5458,Z1909,Z1909⟩,⟨(R (R Z2740 u54 54) u61 61),Z6002,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4192,Z7615,(R u80 (R u71 Z365 71) 80)⟩,⟨(R u71 Z1169 71),Z5202,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2044,(R (R Z5551 u93 93) u107 107),Z2044,Z2044⟩,⟨(R u57 Z2939 57),Z6724,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R (R Z4374 u93 93) u100 100),(R Z7812 u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨Z1388,Z5298,Z1388,Z1388⟩,⟨(R Z2291 u107 107),Z5632,(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3337,(R Z6845 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u80 Z803 80),Z4571,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u1 Z1675 1),Z5376,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2509 57),Z5739,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3596,Z7039,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3663,(R Z7130 u28 28),(R u1 Z17 1)⟩,⟨Z871,Z4679,Z871,Z871⟩,⟨Z1744,Z5399,Z1744,Z1744⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5793 u107 107),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3833,(R Z7355 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1070 u93 93),Z4835,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1954,Z5492,Z1954,Z1954⟩,⟨(R u126 Z2807 126),(R Z6218 u44 44),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4231,Z7698,(R u65 Z431 65)⟩,⟨Z1223,(R Z5228 u93 93),Z1223,Z1223⟩,⟨(R u57 Z2086 57),(R Z5577 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6752,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4422 u100 100),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u84 Z1435 84),(R Z5327 u93 93),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2347 u125 125),(R Z5661 u100 100),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3413,(R Z6880 u44 44),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3708,Z7158,(R u65 Z34 65)⟩,⟨(R u84 Z903 84),(R Z4772 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1773,(R (R Z5422 u93 93) u107 107),Z1773,Z1773⟩,⟨(R Z2635 u52 52),Z5824,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z315 7),Z3881,(R Z7535 u44 44),(R u7 Z315 7)⟩,⟨Z1105,Z4863,Z1105,Z1105⟩,⟨Z1975,(R Z5517 u93 93),Z1975,Z1975⟩,⟨(R Z2850 u63 63),(R Z6478 u44 44),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4268 u100 100),(R Z7743 u28 28),(R u78 Z479 78)⟩,⟨(R u121 Z1277 121),Z5245,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5599 u107 107),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6798,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4476 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5344,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2423,(R Z5685 u100 100),Z2423,Z2423⟩,⟨Z3449,(R Z6907 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3757,(R Z7228 u28 28),(R u65 Z66 65)⟩,⟨(R u84 Z945 84),(R Z4790 u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5439,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u116 Z2694 116),Z5860,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z333 71),Z3998,(R Z7592 u28 28),(R u71 Z333 71)⟩,⟨(R u7 Z1139 7),Z4896,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),(R Z5535 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2888,(R Z6638 u44 44),Z2888,Z2888⟩⟩,⟨⟨Z515,Z4303,(R Z7767 u28 28),Z515⟩,⟨Z1358,Z5273,Z1358,Z1358⟩,⟨Z2208,(R Z5617 u107 107),Z2208,Z2208⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6831,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z787 78) 80),Z4528,(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨Z1606,(R Z5361 u100 100),Z1606,Z1606⟩,⟨Z2481,Z5713,Z2481,Z2481⟩,⟨Z3545,(R Z6994 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z156,Z3803,Z7265,Z156⟩,⟨(R u84 Z1010 84),(R (R Z4817 u93 93) u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1920,Z5462,Z1920,Z1920⟩,⟨Z2746,Z6018,Z2746,Z2746⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4200 u93 93),(R Z7639 u44 44),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u71 Z1175 71),Z5206,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2052,(R (R Z5555 u93 93) u107 107),Z2052,Z2052⟩,⟨(R u57 Z2947 57),Z6728,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 Z577 80),(R Z4380 u93 93),Z7820,(R u80 Z577 80)⟩,⟨Z1392,Z5304,Z1392,Z1392⟩,⟨Z2295,Z5638,Z2295,Z2295⟩,⟨Z3353,Z6856,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z814 1),(R Z4598 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),Z5380,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2521 57),(R Z5755 u107 107),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3619,(R Z7058 u28 28),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R Z7134 u28 28),(R u65 Z21 65)⟩,⟨(R Z885 u20 20),Z4695,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1757,Z5404,Z1757,Z1757⟩,⟨Z2593,(R Z5802 u107 107),Z2593,Z2593⟩⟩,⟨⟨(R Z268 u14 14),Z3840,(R Z7366 u44 44),(R Z268 u14 14)⟩,⟨(R Z1075 u93 93),(R Z4842 u100 100),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1960,Z5497,Z1960,Z1960⟩,⟨(R u126 Z2815 126),Z6374,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z444,Z4243,(R Z7708 u44 44),Z444⟩,⟨(R u84 Z1227 84),(R Z5232 u93 93),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 Z2099 57),(R Z5584 u93 93),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3022 57),Z6757,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z651 u93 93),Z4432,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1439,(R (R Z5331 u93 93) u107 107),Z1439,Z1439⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z5666 u100 100),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3424,Z6888,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3715,(R Z7178 u28 28),(R u1 Z38 1)⟩,⟨Z907,Z4776,Z907,Z907⟩,⟨Z1791,(R Z5426 u93 93),Z1791,Z1791⟩,⟨(R u116 Z2645 116),Z5833,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z320 71),Z3931,Z7547,(R u71 Z320 71)⟩,⟨Z1112,(R Z4868 u107 107),Z1112,Z1112⟩,⟨(R u7 Z1984 7),(R (R Z5522 u93 93) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2854,Z6514,Z2854,Z2854⟩⟩,⟨⟨(R u78 Z484 78),(R Z4279 u107 107),(R Z7748 u28 28),(R u78 Z484 78)⟩,⟨Z1296,(R Z5250 u100 100),Z1296,Z1296⟩,⟨Z2173,Z5603,Z2173,Z2173⟩,⟨(R u116 Z3117 116),Z6807,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4486 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1554,Z5348,Z1554,Z1554⟩,⟨(R u127 Z2430 127),(R Z5693 u100 100),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3495,Z6912,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3761,Z7243,(R u65 Z70 65)⟩,⟨(R u84 Z952 84),Z4794,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1894,(R Z5444 u100 100),Z1894,Z1894⟩,⟨(R u116 (R u84 Z2701 84) 116),Z5958,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4014 u107 107),Z7598,(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),(R Z5194 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),(R Z5540 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u116 Z2905 116),Z6713,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4316 u93 93),(R Z7787 u44 44),(R Z541 u107 107)⟩,⟨Z1372,(R Z5279 u107 107),Z1372,Z1372⟩,⟨(R Z2213 u44 44),(R Z5621 u107 107),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3318,(R Z6835 u44 44),Z3318,Z3318⟩⟩,⟨⟨(R u80 Z794 80),Z4535,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u80 Z1638 80),Z5366,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u80 Z2487 80),(R Z5723 u107 107),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3564,(R Z6998 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3818,Z7271,(R Z164 u20 20)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z4821 u93 93),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1924,Z5469,Z1924,Z1924⟩,⟨Z2757,Z6050,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z392 1),Z4211,(R (R Z7648 u28 28) u44 44),(R u1 Z392 1)⟩,⟨(R Z1203 u20 20),Z5212,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2058,(R Z5560 u93 93),Z2058,Z2058⟩,⟨(R u121 Z2952 121),Z6735,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z582,(R (R Z4388 u93 93) u107 107),(R Z7827 u44 44),Z582⟩,⟨Z1423,Z5314,Z1423,Z1423⟩,⟨(R (R Z2318 u46 46) u61 61),Z5643,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3373,Z6860,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z825 1),(R Z4614 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1703 65),(R Z5385 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),(R Z5759 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3641,Z7090,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3675,(R Z7141 u44 44),(R u65 Z26 65)⟩,⟨(R Z890 u20 20),Z4703,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R Z1761 u100 100),Z5410,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2605,(R Z5807 u107 107),Z2605,Z2605⟩⟩,⟨⟨(R u78 Z287 78),Z3860,(R Z7502 u28 28),(R u78 Z287 78)⟩,⟨Z1079,(R Z4847 u100 100),Z1079,Z1079⟩,⟨Z1965,(R (R Z5509 u93 93) u100 100),Z1965,Z1965⟩,⟨Z2825,Z6398,Z2825,Z2825⟩⟩,⟨⟨(R Z461 u14 14),Z4253,(R Z7723 u44 44),(R Z461 u14 14)⟩,⟨(R u57 Z1239 57),Z5237,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),(R Z5590 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6761,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u78 Z683 78),Z4453,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u30 Z1453 30),(R Z5335 u93 93),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R u126 Z2391 126),(R Z5670 u100 100),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3430,Z6892,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3722,Z7208,(R u1 Z42 1)⟩,⟨Z917,Z4781,Z917,Z917⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5431 u100 100),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2651,Z5840,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z325 71),Z3955,(R Z7568 u28 28),(R u71 Z325 71)⟩,⟨(R Z1124 u94 94),Z4880,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1992 7),(R (R Z5526 u93 93) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 Z2860 127),(R Z6542 u28 28),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z493,Z4288,(R Z7753 u28 28),Z493⟩,⟨Z1322,(R Z5254 u100 100),Z1322,Z1322⟩,⟨Z2183,(R Z5608 u107 107),Z2183,Z2183⟩,⟨(R u126 Z3207 126),Z6813,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4495 u100 100),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1584,(R Z5353 u100 100),Z1584,Z1584⟩,⟨(R u127 Z2443 127),(R Z5698 u100 100),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3503,(R Z6961 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3776,(R Z7250 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z4800,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1900,(R Z5450 u100 100),Z1900,Z1900⟩,⟨(R u116 (R u84 Z2710 84) 116),Z5986,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4034,(R Z7608 u44 44),(R u71 Z361 71)⟩,⟨(R u71 Z1161 71),Z5198,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2031,(R Z5545 u93 93),Z2031,Z2031⟩,⟨(R u116 Z2916 116),Z6719,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z546,Z4342,Z7800,Z546⟩,⟨Z1379,Z5285,Z1379,Z1379⟩,⟨Z2284,Z5626,Z2284,Z2284⟩,⟨Z3325,(R Z6841 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u78 Z798 78) 80),(R Z4554 u107 107),(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨Z1659,Z5370,Z1659,Z1659⟩,⟨(R u80 Z2495 80),Z5730,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3575,(R Z7012 u44 44),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3824,Z7278,(R u84 Z184 84)⟩,⟨Z1032,(R Z4826 u100 100),Z1032,Z1032⟩,⟨Z1937,(R Z5476 u107 107),Z1937,Z1937⟩,⟨(R Z2766 u125 125),Z6114,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u1 Z402 1),Z4216,Z7668,(R u1 Z402 1)⟩,⟨(R u84 Z1209 84),Z5219,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2072,(R Z5567 u93 93),Z2072,Z2072⟩,⟨(R u121 Z2957 121),Z6741,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z587,(R Z4396 u93 93),(R Z7845 u44 44),Z587⟩,⟨Z1427,(R Z5318 u107 107),Z1427,Z1427⟩,⟨Z2323,Z5648,Z2323,Z2323⟩,⟨Z3380,(R Z6865 u44 44),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z847 65),Z4654,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1715,Z5390,Z1715,Z1715⟩,⟨(R u121 Z2548 121),Z5776,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3647,Z7102,Z3647,Z3647⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36200 ok36200)
