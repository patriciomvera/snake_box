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
private def s15262 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117012562409111624) (lf 57349) (lf 57349)) (lf 3288719403) (lf 122610245001371) (lf 3408249)) (node (node (lf 81000834017446539126980612) (lf 134704134553680) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 3959775259) (lf 1925227) (lf 7822230218754297856024)) (node (node (lf 47832447049751) (lf 7305793435686459179020) (lf 47832447049751) (lf 47832447049751)) (lf 4899512329) (lf 8121147495) (lf 1026915279751938092)) (node (lf 11476983971) (lf 62128917192781) (lf 3244331) (lf 1053947873035026490))) (node (node (node (lf 1597587) (lf 9150611997831264501844) (lf 1597587) (lf 1597587)) (lf 11215908654132681342992) (lf 53332690034775) (lf 94567060275244)) (node (node (lf 1695883) (lf 7305577260705321746440) (lf 1695883) (lf 1695883)) (lf 4765294659) (lf 15906726093) (lf 7822284261949826400280)) (node (node (lf 10268876937) (lf 1071957876451164182) (lf 10268876937) (lf 10268876937)) (lf 8634058124478159274122) (lf 16376496348) (lf 981883680853540916)) (node (lf 99517413499013) (lf 6107603027) (lf 3260743) (lf 123151745466426))) (node (node (node (lf 10000375941) (lf 1103475376321282056) (lf 10000375941) (lf 10000375941)) (lf 819754100241744018) (lf 1859683) (lf 112159514787912)) (node (node (lf 11879456909) (lf 6494019600652427411464) (lf 11879456909) (lf 11879456909)) (lf 55531042054213) (lf 16040943847) (lf 1026904284635775000)) (node (node (lf 2080595991) (lf 936849888703545382) (lf 2080595991) (lf 2080595991)) (lf 130305886871693) (lf 3211529) (lf 1026919677798449204)) (node (lf 1515697) (lf 5839052823) (lf 3391835) (lf 1053947873035092032))) (node (node (node (lf 79791760533807327459983364) (lf 1103478676735262756) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12416639157) (lf 1892455) (lf 6715389545532692463640)) (node (node (lf 14161240211) (lf 7453376393276635529224) (lf 14161240211) (lf 14161240211)) (lf 56630687899719) (lf 1666396739890462770) (lf 94562832302124)) (node (node (lf 1843359) (lf 1071978769453793374) (lf 1843359) (lf 1843359)) (lf 6375989323) (lf 3195157) (lf 9150593965840568942644)) (node (lf 26941055131661) (lf 5704851481) (lf 3441003) (lf 1026932871938015304)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035953265466703944) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 7449468971) (lf 990912328639266970) (lf 3187075)) (node (node (lf 13758472325) (lf 1103496271203270726) (lf 13758472325) (lf 13758472325)) (lf 532533) (lf 1630361895557480490) (lf 8412526029114077249560)) (node (node (lf 6715326495144419672198) (lf 828744804740546580) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 58829979623499) (lf 7986667575) (lf 954857684774584364)) (node (lf 55528894275619) (lf 101553901350691461298454544) (lf 3309873) (lf 5771952186))) (node (node (node (lf 1409359877) (lf 1117015860944044118) (lf 1409359877) (lf 1409359877)) (lf 11879686289) (lf 15101321435) (lf 1053936879865249836)) (node (node (lf 1695903) (lf 828744803935240200) (lf 1695903) (lf 1695903)) (lf 13356277955) (lf 15906676941) (lf 954846689523990552)) (node (node (lf 10404224882845061103626) (lf 828753601907441700) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 42336231399437) (lf 16510730462) (lf 864790089333997620)) (node (lf 10847144907794593103878) (lf 14295916691) (lf 3195211) (lf 1035951066443415610))) (node (node (node (lf 13221666949) (lf 1103489669972656136) (lf 13221666949) (lf 13221666949)) (lf 1098979476296319140) (lf 15772459235) (lf 123154362794056)) (node (node (lf 14026940553) (lf 7231916385199915925512) (lf 14026940553) (lf 14026940553)) (lf 97926681115943859833552900) (lf 8855513644349823500462) (lf 9150638986443679940632)) (node (node (lf 6375596055) (lf 1071957877793341482) (lf 6375596055) (lf 6375596055)) (lf 121510062301325) (lf 3326217) (lf 8265060178308352278580)) (node (lf 1400875) (lf 8120885333) (lf 3211615) (lf 8265096213702441074752))) (node (node (node (lf 684626317392527492) (lf 1103496268921569316) (lf 684626317392527492) (lf 684626317392527492)) (lf 16711622839) (lf 15504007367) (lf 774702704563159064)) (node (node (lf 83418980840614172431630340) (lf 8191291192222633558024) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 113263053914246) (lf 2007219) (lf 1053936877918699564)) (node (node (lf 1581201) (lf 8191291226307494019142) (lf 1581201) (lf 1581201)) (lf 7449862223) (lf 3326229) (lf 1008906378532044854)) (node (lf 26941055082509) (lf 8120967193) (lf 3375473) (lf 981901273039798344)))) (node (node (node (node (lf 1335429) (lf 1117021358502264904) (lf 1335429) (lf 1335429)) (lf 16040468655) (lf 1810651) (lf 774702707851493400)) (node (node (lf 385055) (lf 6493884492663606050824) (lf 385055) (lf 385055)) (lf 34638576148527) (lf 131407411962059) (lf 7822239225953552613400)) (node (node (lf 819742003734659206) (lf 6272631657866327261206) (lf 819742003734659206) (lf 819742003734659206)) (lf 129206375243971) (lf 2023655) (lf 1080958476085805100)) (node (lf 11611185315) (lf 1080987069898670284) (lf 3195205) (lf 126450682888250))) (node (node (node (lf 2483134469) (lf 9150612004428334268512) (lf 2483134469) (lf 2483134469)) (lf 8855301943827497320592) (lf 1008928926708908190) (lf 98965106901044)) (node (node (lf 1140957193) (lf 7305604282303086018568) (lf 1140957193) (lf 1140957193)) (lf 13624729795) (lf 1957999) (lf 1053925882802536472)) (node (node (lf 981871590588432522) (lf 7305793448880598712356) (lf 981871590588432522) (lf 981871590588432522)) (lf 114912724082885) (lf 3162371) (lf 8265006135112823734324)) (node (lf 11879637157) (lf 5704818709) (lf 3178833) (lf 1117021358502264890))) (node (node (node (lf 188423) (lf 1103503963624030216) (lf 188423) (lf 188423)) (lf 1499191) (lf 15772442819) (lf 1008922873824018516)) (node (node (lf 1543675923) (lf 891813890416492552) (lf 1543675923) (lf 1543675923)) (lf 117111747289221) (lf 202317723713584) (lf 810742495758942252)) (node (node (lf 1564831) (lf 7305793455477668479024) (lf 1564831) (lf 1564831)) (lf 8707854109071898132620) (lf 3260685) (lf 1008905279020646452)) (node (lf 129204227498147) (lf 6510272537) (lf 3375461) (lf 1053947873035206720))) (node (node (node (lf 614411) (lf 1103496269055787046) (lf 614411) (lf 614411)) (lf 16711622837) (lf 9076870067985174806694) (lf 8486276976612030644248)) (node (node (lf 12147957909) (lf 7305586270103599759372) (lf 12147957909) (lf 12147957909)) (lf 44535120453701) (lf 1859795) (lf 8265006130714777223212)) (node (lf 15101075601) (lf 16040730831) (lf 3277079) (lf 918834384642572342)) (node (lf 97318390243469) (lf 12691900407449651839000) (lf 3482023) (lf 1053958868151468104)))) (node (node (node (node (lf 1597575) (lf 1008922871206690900) (lf 1597575) (lf 1597575)) (lf 12819226791) (lf 14832804045) (lf 83571944112152)) (node (node (lf 1302673) (lf 8781280757807751200776) (lf 1302673) (lf 1302673)) (lf 12819292335) (lf 1062978719843958954) (lf 83568655548440)) (node (node (lf 1677910025) (lf 7305658333195195957270) (lf 1677910025) (lf 1677910025)) (lf 8043708269824413548682) (lf 136905708437688) (lf 819754093060210740)) (node (lf 12148121765) (lf 1080987069898670224) (lf 3342661) (lf 1008918473160097850))) (node (node (node (lf 9463472261) (lf 1103463281693196296) (lf 9463472261) (lf 9463472261)) (lf 3959873587) (lf 15101321437) (lf 123154631229498)) (node (node (lf 5435957257) (lf 7305649318299359805448) (lf 5435957257) (lf 5435957257)) (lf 15235375299) (lf 13503521126143666798638) (lf 8265096191712208519192)) (node (node (lf 1810581) (lf 855785095410728998) (lf 1810581) (lf 1810581)) (lf 121509793849541) (lf 3293443) (lf 954862082686779444)) (node (lf 1368201) (lf 9003002017000365523092) (lf 3342673) (lf 981890277923422272))) (node (node (node (lf 1237127) (lf 1103490769752735756) (lf 1237127) (lf 1237127)) (lf 135802505322647) (lf 195719848542244) (lf 131950455947350)) (node (node (lf 10403111059) (lf 7305793433487435923464) (lf 10403111059) (lf 10403111059)) (lf 1026932878448541828) (lf 16175177937) (lf 819749694074175532)) (node (node (lf 14966579355) (lf 936857586492899398) (lf 14966579355) (lf 14966579355)) (lf 5436465223) (lf 3211535) (lf 8412724202890844700724)) (node (lf 1053937981793255562) (lf 6510256201) (lf 3506533) (lf 9150639008433912496192))) (node (node (node (lf 1663115) (lf 1103496269726875696) (lf 1663115) (lf 1663115)) (lf 136902151184537) (lf 1974501) (lf 810731499703140376)) (node (node (lf 14295670933) (lf 7305703363693911605260) (lf 14295670933) (lf 14295670933)) (lf 44535120453641) (lf 2040053) (lf 954857684640268332)) (node (lf 2885984291) (lf 14966972615) (lf 3162407) (lf 105557948629050)) (node (lf 1062946280693907620) (lf 1558295504352788506) (lf 3473779) (lf 123151745466440))))) (node (node (node (node (node (lf 155653) (lf 1026943867054456904) (lf 155653) (lf 155653)) (lf 3288719399) (lf 999920078253867210) (lf 3424633)) (node (node (lf 11611021453) (lf 134706147819630) (lf 11611021453) (lf 11611021453)) (lf 532539) (lf 61030076604459) (lf 810731501582188568)) (node (node (lf 84022336846697872777953286) (lf 7453376395475658784780) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 5436416009) (lf 8121147447) (lf 1053936877918814252)) (node (lf 12013887651) (lf 101553310987325458780586000) (lf 3309867) (lf 1116998268757737530))) (node (node (node (lf 1597603) (lf 9150666041026793046100) (lf 1597603) (lf 1597603)) (lf 11216124826914795126800) (lf 12913153249393756520526) (lf 954857688062918700)) (node (node (lf 1302663) (lf 7674512142180183867400) (lf 1302663) (lf 1302663)) (lf 5033730115) (lf 15906726061) (lf 864774697110732824)) (node (node (lf 12416393365) (lf 7305793441184017317910) (lf 12416393365) (lf 12416393365)) (lf 1679437) (lf 16577847519) (lf 1008905279020417076)) (node (lf 125906229502117) (lf 6107619411) (lf 3342663) (lf 136347495612474))) (node (node (node (lf 11074117765) (lf 1103478674856214536) (lf 11074117765) (lf 11074117765)) (lf 3557072917) (lf 6913040483) (lf 116557292929096)) (node (node (lf 14026940557) (lf 7231889363602151653384) (lf 14026940557) (lf 14026940557)) (lf 55531042086981) (lf 16040943823) (lf 1116976278525362200)) (node (node (lf 4228112411) (lf 999900283486847014) (lf 4228112411) (lf 4228112411)) (lf 121510062301381) (lf 3227913) (lf 1053941275965325364)) (node (lf 1450121) (lf 52232641372183) (lf 3473755) (lf 1080969471201968192))) (node (node (node (lf 9740205138888510980100) (lf 134702523777060) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 101717107974297) (lf 65428391780423) (lf 7084324427007554584600)) (node (node (lf 1220629) (lf 7674737322161552801800) (lf 1220629) (lf 1220629)) (lf 98530627489893313900199942) (lf 2023669) (lf 954857684640153644)) (node (node (lf 15100797081) (lf 7674737355146901635140) (lf 15100797081) (lf 15100797081)) (lf 7449731147) (lf 3227925) (lf 9150620987438333214772)) (node (lf 3020251173) (lf 8120868889) (lf 3457387) (lf 1053954470104891464)))) (node (node (node (node (lf 1106053) (lf 1053967664244621384) (lf 1106053) (lf 1106053)) (lf 7449468967) (lf 15101305051) (lf 3219847)) (node (node (lf 13758734477) (lf 1103503967784779846) (lf 13758734477) (lf 13758734477)) (lf 532525) (lf 131407546245323) (lf 9150395792063801491480)) (node (node (lf 711652314142883974) (lf 828753600833699860) (lf 711652314142883974) (lf 711652314142883974)) (lf 99739700883462732043010058) (lf 2040055) (lf 8265096202707324796972)) (node (lf 55528894341157) (lf 123709085573325) (lf 3359031) (lf 119852807815226))) (node (node (node (lf 2483101701) (lf 1117018059967332438) (lf 2483101701) (lf 2483101701)) (lf 16174686381) (lf 15101321423) (lf 98965375107124)) (node (node (lf 1695919) (lf 7231799291609604079624) (lf 1695919) (lf 1695919)) (lf 13624713411) (lf 15906676909) (lf 83568655663128)) (node (node (lf 10404368998033136959498) (lf 7305658340891777351716) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 44535388872717) (lf 16510730430) (lf 7822284277342989189172)) (node (lf 15503515811) (lf 14698569923) (lf 3244363) (lf 1053965465221333050))) (node (node (node (lf 13221798021) (lf 1103490769484300296) (lf 13221798021) (lf 13221798021)) (lf 1098979476296319124) (lf 15369789635) (lf 125353654517832)) (node (node (lf 1450129) (lf 7305703361494888349704) (lf 1450129) (lf 1450129)) (lf 97926681115943860034904068) (lf 1974385) (lf 9150666008041444212760)) (node (node (lf 6375858207) (lf 7305793452179133595690) (lf 6375858207) (lf 6375858207)) (lf 130306155323533) (lf 3178765) (lf 954862082821095476)) (node (lf 58827831877675) (lf 5839167513) (lf 3244383) (lf 9150539929242110165056))) (node (node (node (lf 106507) (lf 1103478676869480486) (lf 106507) (lf 106507)) (lf 12953526453) (lf 16040911047) (lf 8043555118842196099096)) (node (node (lf 12147925139) (lf 6051207673089068548108) (lf 12147925139) (lf 12147925139)) (lf 126457193447558) (lf 2023651) (lf 1116987273641410604)) (node (lf 1843345) (lf 14027448523) (lf 3162391) (lf 864791188845625398)) (node (lf 3288702989) (lf 8120770585) (lf 3408241) (lf 1008922871206674504)))) (node (node (node (node (lf 1597573) (lf 9150539935839179931724) (lf 1597573) (lf 1597573)) (lf 11745452199) (lf 15101305045) (lf 810731505138958360)) (node (node (lf 81605370723245044590002182) (lf 7231754255613330292744) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 12953575607) (lf 131407411765419) (lf 819738700836945944)) (node (node (lf 1253401) (lf 6493992586751244533782) (lf 1253401) (lf 1253401)) (lf 129207314784459) (lf 2023607) (lf 1116987273641639980)) (node (lf 12148056227) (lf 1008921229322190992) (lf 3227973) (lf 128649974579258))) (node (node (node (lf 4630618117) (lf 9150621013826612281444) (lf 4630618117) (lf 4630618117)) (lf 1466419) (lf 1843297) (lf 1008905281906409524)) (node (node (lf 3288473613) (lf 6272631650169745866760) (lf 3288473613) (lf 3288473613)) (lf 14161600707) (lf 62129856929895) (lf 1116976278525247512)) (node (node (lf 1269909) (lf 7674737337554715590692) (lf 1269909) (lf 1269909)) (lf 121510062301387) (lf 3195139) (lf 8633941016587685855284)) (node (lf 1368229) (lf 121510330671253) (lf 3211601) (lf 918839882200711232))) (node (node (node (lf 319495) (lf 1103512759717183496) (lf 319495) (lf 319495)) (lf 34638307581975) (lf 15772442787) (lf 1080980467862077524)) (node (node (lf 1812111379) (lf 936849886690279432) (lf 1812111379) (lf 1812111379)) (lf 125908377182341) (lf 16175194349) (lf 7822230229749414133804)) (node (node (lf 1826975) (lf 7674737344151785357360) (lf 1826975) (lf 1826975)) (lf 8707854107422429315212) (lf 3293453) (lf 1053941275965440052)) (node (lf 783720904639398026) (lf 8120885321) (lf 3391845) (lf 1116998268757917760))) (node (node (node (lf 1155211) (lf 134702523875376) (lf 1155211) (lf 1155211)) (lf 136901614280857) (lf 1892581) (lf 8855211858086892765208)) (node (node (lf 14295441557) (lf 828753600296828940) (lf 14295441557) (lf 14295441557)) (lf 4899528773) (lf 1859763) (lf 8633941012189639344172)) (node (lf 1008911880251703440) (lf 13893198023) (lf 3162395) (lf 954863182198407222)) (node (lf 130304007577741) (lf 1794139) (lf 3359091) (lf 1080980466318344264)))) (node (node (node (node (lf 1204363) (lf 1053958868151484500) (lf 1204363) (lf 1204363)) (lf 16040452263) (lf 1810645) (lf 1008889888475185176)) (node (node (lf 1433745) (lf 5534689829625983565832) (lf 1433745) (lf 1433745)) (lf 864796144030826654) (lf 1071985919098699946) (lf 1008889885857628184)) (node (node (lf 1677893641) (lf 6494019608349008805910) (lf 1677893641) (lf 1677893641)) (lf 8634004080183119200394) (lf 2007277) (lf 864790088797077556)) (node (lf 15369347237) (lf 1080987069898653840) (lf 3162439) (lf 116554004594746))) (node (node (node (lf 10000343173) (lf 1103464381204840456) (lf 10000343173) (lf 10000343173)) (lf 12282405043) (lf 15101321425) (lf 105562176553024)) (node (node (lf 5436219409) (lf 828753600028393480) (lf 5436219409) (lf 5436219409)) (lf 1613893) (lf 16175194347) (lf 8634031073187070640152)) (node (node (lf 1810573) (lf 882806693175001126) (lf 1810573) (lf 1810573)) (lf 130305886871749) (lf 3318163) (lf 98961818452020)) (node (lf 1450149) (lf 1098999269653250196) (lf 3277145) (lf 1008911876090298432))) (node (node (node (lf 1368199) (lf 1103496267310956556) (lf 1368199) (lf 1368199)) (lf 9076653869361651925158) (lf 15906676933) (lf 136348502523990)) (node (node (lf 12013723795) (lf 7674728314962298044424) (lf 12013723795) (lf 12013723795)) (lf 1026937276495052932) (lf 132507057660081) (lf 7084369473998944649260)) (node (node (lf 12819095703) (lf 999907981276201030) (lf 12819095703) (lf 12819095703)) (lf 6376005711) (lf 3244303) (lf 8486511179185817124916)) (node (lf 1417261) (lf 8120967253) (lf 3359079) (lf 954875276826345544))) (node (node (node (lf 1155085) (lf 1103512762401538096) (lf 1155085) (lf 1155085)) (lf 16711622809) (lf 2040037) (lf 7084360455804573614104)) (node (node (lf 117110136283269) (lf 891813890684928012) (lf 117110136283269) (lf 117110136283269)) (lf 4899528713) (lf 2007269) (lf 94563771940908)) (node (lf 2886000675) (lf 16040714439) (lf 3211559) (lf 954868679756480570)) (node (lf 1062944631225090188) (lf 122610379350219) (lf 3506547) (lf 125351037157448))))) (node (node (node (node (node (lf 548869) (lf 1053965465221333064) (lf 548869) (lf 548869)) (lf 4228259887) (lf 999920078253867162) (lf 3449251)) (node (node (lf 112711552868493) (lf 1103490773510832196) (lf 112711552868493) (lf 112711552868493)) (lf 483381) (lf 1630363545429098570) (lf 8043591147639215128600)) (node (node (lf 84023517438318590189256710) (lf 7674737324360576057356) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12101424440460528091144) (lf 7986798679) (lf 1080958476085690412)) (node (lf 15235113123) (lf 101553901283135817486237712) (lf 3211569) (lf 112155286896698))) (node (node (node (lf 7158066364012550996100) (lf 1117012562409111638) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 11879702701) (lf 105784551419033653416149022) (lf 94567060389932)) (node (node (lf 1433735) (lf 8191020976244990836744) (lf 1433735) (lf 1433735)) (lf 5033746499) (lf 16175177933) (lf 8633941001194523066392)) (node (node (lf 828746454143238280) (lf 7674737329858134196246) (lf 828746454143238280) (lf 828746454143238280)) (lf 44535388921925) (lf 16577716415) (lf 1053941275965210676)) (node (lf 125906229436549) (lf 14698586323) (lf 3490121) (lf 1117012562409111610))) (node (node (node (lf 13221601413) (lf 134702523547656) (lf 13221601413) (lf 13221601413)) (lf 99517816152213) (lf 7181475939) (lf 116557561364552)) (node (node (lf 1187977) (lf 7305676339897124077576) (lf 1187977) (lf 1187977)) (lf 97926090784102505085681668) (lf 16040943791) (lf 8412724187497681911832)) (node (node (lf 6375596059) (lf 1071957877524906022) (lf 6375596059) (lf 6375596059)) (lf 130306155323589) (lf 3260681) (lf 1080962874132201524)) (node (lf 1515657) (lf 6510272597) (lf 3490139) (lf 1116998268757803072))) (node (node (node (lf 9740205143286557491204) (lf 1103489671851704356) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 12953526455) (lf 61029808136231) (lf 7527046284777389129752)) (node (node (lf 10182836929063844724740) (lf 8191246156226359771144) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 98531217785703672605851654) (lf 2007267) (lf 94563771826220)) (node (node (lf 1581209) (lf 8191246189211708604484) (lf 1581209) (lf 1581209)) (lf 6375989319) (lf 3277077) (lf 864791188308705334)) (node (lf 24741897609229) (lf 8120967241) (lf 3285391) (lf 1117004865827602504)))) (node (node (node (node (lf 1138821) (lf 1080989262411497544) (lf 1138821) (lf 1138821)) (lf 11879702699) (lf 14832853205) (lf 3416479)) (node (node (lf 7527046280383705464964) (lf 6051162634893771505672) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 434221) (lf 131407546245291) (lf 7084369463003828371480)) (node (node (lf 819738705199775878) (lf 7674737328758622568468) (lf 819738705199775878) (lf 819738705199775878)) (lf 99740291179273090748661770) (lf 16712130791) (lf 9150539918246993887276)) (node (lf 10773132750418740527108) (lf 132506252353741) (lf 3350935) (lf 123151745351738))) (node (node (node (lf 4630585349) (lf 1117024657037197398) (lf 4630585349) (lf 4630585349)) (lf 106114751766673) (lf 15101321375) (lf 98965106786356)) (node (node (lf 7600842271574581133446) (lf 7305586267904576503816) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 14161584323) (lf 15906480301) (lf 1008889885857742872)) (node (node (lf 14698143899) (lf 7305676355290286866468) (lf 14698143899) (lf 14698143899)) (lf 1495239061920104516) (lf 16510599358) (lf 864790090273521716)) (node (lf 15503646887) (lf 14698569875) (lf 3457357) (lf 1117015860944044090))) (node (node (node (lf 1105927) (lf 1103492968507588616) (lf 1105927) (lf 1105927)) (lf 1098977826827436180) (lf 15369789603) (lf 136348502523976)) (node (node (lf 1712273) (lf 7674638242969750470664) (lf 1712273) (lf 1712273)) (lf 117111747289283) (lf 62129856716849) (lf 810742494819418156)) (node (node (lf 1302683) (lf 936849889374634032) (lf 1302683) (lf 1302683)) (lf 130305886822541) (lf 3195149) (lf 8265096207105371308084)) (node (lf 90068884478223274941366282) (lf 6510272585) (lf 3318163) (lf 981890277923536960))) (node (node (node (lf 221195) (lf 134702523793446) (lf 221195) (lf 221195)) (lf 136902151184565) (lf 16577781959) (lf 8264916047727113371672)) (node (node (lf 14295408787) (lf 6272568601973985820684) (lf 14295408787) (lf 14295408787)) (lf 126457663250566) (lf 2023635) (lf 864785691287486508)) (node (lf 1843393) (lf 14027448519) (lf 3211543) (lf 864791189785149494)) (node (lf 97318390292621) (lf 12691792315561036808216) (lf 3441009) (lf 1026937269984591944)))) (node (node (node (node (lf 1204359) (lf 1117004865827684428) (lf 1204359) (lf 1204359)) (lf 12819226795) (lf 15101305037) (lf 83572212318232)) (node (node (lf 1187979) (lf 7305541231908302716936) (lf 1187979) (lf 1187979)) (lf 12953575599) (lf 1071986469458690250) (lf 864774695634288664)) (node (node (lf 13745439023113) (lf 7305649325995941199894) (lf 13745439023113) (lf 13745439023113)) (lf 129207314800843) (lf 2039929) (lf 9150593961442522431532)) (node (lf 99517413499043) (lf 1080978823360118928) (lf 3260741) (lf 131948912115770))) (node (node (node (lf 2483200005) (lf 9150639028225121796196) (lf 2483200005) (lf 2483200005)) (lf 3691421747) (lf 6510338129) (lf 9060286522)) (node (node (lf 5435957261) (lf 6493992579054663139336) (lf 5435957261) (lf 5435957261)) (lf 15235342531) (lf 62129856897103) (lf 9150503878454858579992)) (node (node (lf 1269901) (lf 828755801064947750) (lf 1269901) (lf 1269901)) (lf 130306155323595) (lf 3227907) (lf 9150449850652492824628)) (node (lf 1450151) (lf 1098999269653364932) (lf 3244369) (lf 954868679756546112))) (node (node (node (lf 581639) (lf 1103478675124649996) (lf 581639) (lf 581639)) (lf 11437512784544503578646) (lf 1876069) (lf 1117009264881107028)) (node (node (lf 1812127763) (lf 999900281473581064) (lf 1812127763) (lf 1812127763)) (lf 1026937276964839618) (lf 16175194321) (lf 8264952087519248678956)) (node (node (lf 10671579287) (lf 891820490707484740) (lf 10671579287) (lf 10671579287)) (lf 8707854109071898083468) (lf 3326221) (lf 1116991671688151092)) (node (lf 8633859947400709554314) (lf 5839069209) (lf 3424613) (lf 8634085138372831739968))) (node (node (node (lf 1269899) (lf 1103489672657010736) (lf 1269899) (lf 1269899)) (lf 12953526425) (lf 1974503) (lf 9150359763266782461976)) (node (node (lf 12147925125) (lf 7305658327697637818380) (lf 12147925125) (lf 12147925125)) (lf 40136939708425) (lf 1728691) (lf 9150449846254446313516)) (node (lf 1335331) (lf 14966972619) (lf 3195163) (lf 1026920777310076982)) (node (lf 130303739076749) (lf 52232909840411) (lf 3391859) (lf 1117009263874179144)))) (node (node (node (node (lf 1597579) (lf 1117009263874195540) (lf 1597579) (lf 1597579)) (lf 16040583343) (lf 1810637) (lf 810742500255236140)) (node (node (lf 1695889) (lf 828743704423596040) (lf 1695889) (lf 1695889)) (lf 12953575601) (lf 16175177963) (lf 1026904284635545624)) (node (node (lf 10268893333) (lf 891813891356016662) (lf 10268893333) (lf 10268893333)) (lf 8634058124478226456714) (lf 2007261) (lf 98960878813236)) (node (lf 12148056197) (lf 1728595) (lf 3211591) (lf 1008922871206674490))) (node (node (node (lf 11074084997) (lf 1103472077786349576) (lf 11074084997) (lf 11074084997)) (lf 12148170915) (lf 15101305041) (lf 954868683179196480)) (node (node (lf 9731940489) (lf 7305658325498614562824) (lf 9731940489) (lf 9731940489)) (lf 46734412161093) (lf 16175194319) (lf 9150539907251877609496)) (node (node (lf 14832279693) (lf 891813892429758502) (lf 14832279693) (lf 14832279693)) (lf 112713566560397) (lf 3482023) (lf 981883680853655604)) (node (lf 1515685) (lf 6376054855) (lf 3342681) (lf 1026926274868215872))) (node (node (node (lf 1630343) (lf 1103478675661520916) (lf 1630343) (lf 1630343)) (lf 9076626847213796245654) (lf 15369543845) (lf 1117015861950873696)) (node (node (lf 14161207443) (lf 8191237149027105013768) (lf 14161207443) (lf 14161207443)) (lf 8412670172895966150788) (lf 16174948529) (lf 819749695013699628)) (node (node (lf 14966579351) (lf 1071965575314260038) (lf 14966579351) (lf 14966579351)) (lf 7449747535) (lf 3293455) (lf 8634085131775761973300)) (node (lf 26941055131685) (lf 6510256153) (lf 3359083) (lf 981896874993221704))) (node (node (node (lf 9887652990688889487364) (lf 134703329247300) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 9150449853405433594008) (lf 2040049) (lf 810731500642664472)) (node (node (lf 7822230218758660702340) (lf 936849886958714892) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 5436416069) (lf 2007253) (lf 981879282807144492)) (node (lf 11476967587) (lf 16040845519) (lf 3227943) (lf 105558888153146)) (node (lf 1062946280693858444) (lf 122610245066955) (lf 3252619) (lf 136347495612488))))) (node (node (node (node (node (lf 548883) (lf 1117015860944044104) (lf 548883) (lf 548883)) (lf 7449485359) (lf 999920078253801626) (lf 3473785)) (node (node (lf 11610988677) (lf 1103496271069052996) (lf 11610988677) (lf 11610988677)) (lf 483373) (lf 1630363545429098538) (lf 8264952076524132401176)) (node (node (lf 84023517546404981246148614) (lf 8191246158425383026700) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1663051) (lf 7986798647) (lf 1116987273641525292)) (node (lf 1351717) (lf 101553901350691461298487312) (lf 3244337) (lf 116553870278714))) (node (node (node (lf 872488965) (lf 1026943867054456918) (lf 872488965) (lf 872488965)) (lf 12953460909) (lf 123710025195727) (lf 94567328825388)) (node (node (lf 1695879) (lf 8781316786604770230280) (lf 1695879) (lf 1695879)) (lf 5570617411) (lf 16175177901) (lf 9150449835259330035736)) (node (node (lf 1269787) (lf 828753601236353050) (lf 1269787) (lf 1269787)) (lf 44535388921869) (lf 16040845503) (lf 1116991671687921716)) (node (lf 8412526040113556504708) (lf 14295916739) (lf 3162443) (lf 1026943867054456890))) (node (node (node (lf 11074183301) (lf 1103486371437723656) (lf 11074183301) (lf 11074183301)) (lf 101716973625493) (lf 7181492323) (lf 9060401224)) (node (node (lf 11879456905) (lf 7674611221371986198536) (lf 11879456905) (lf 11879456905)) (lf 97926681079912863791333380) (lf 16040911055) (lf 9150593950447406153752)) (node (node (lf 4228112407) (lf 7674737338654227218470) (lf 4228112407) (lf 4228112407)) (lf 114912724033677) (lf 3293449) (lf 1116991671688036404)) (node (lf 828759099600830600) (lf 5839167561) (lf 3162463) (lf 954868679890862144))) (node (node (node (lf 9740205143287027277830) (lf 1103490771363348516) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 106115288719513) (lf 13208400242012121219142) (lf 7822194189957278826520)) (node (node (lf 10182981044251920580612) (lf 8781541966586139164680) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 98531217821735768226848774) (lf 2007251) (lf 1008900880973905964)) (node (node (lf 1843353) (lf 8781541999571487998020) (lf 1843353) (lf 1843353)) (lf 7449731143) (lf 3293461) (lf 100060390441014)) (node (lf 3288703013) (lf 6510157849) (lf 3309935) (lf 116554004594760)))) (node (node (node (node (lf 1204357) (lf 1117018059967332424) (lf 1204357) (lf 1204357)) (lf 12819243183) (lf 14832853197) (lf 3383707)) (node (node (lf 253969) (lf 6272523563778688778248) (lf 253969) (lf 253969)) (lf 35738356211743) (lf 130307900334283) (lf 819738699897421848)) (node (node (lf 819742003801809030) (lf 8191246162823429537812) (lf 819742003801809030) (lf 819742003801809030)) (lf 99740291233317385788735498) (lf 16712130743) (lf 1008900880974135340)) (node (lf 10773348923200854310916) (lf 123709085556881) (lf 3178821) (lf 125351037042746))) (node (node (node (lf 1409392645) (lf 9150612001129799385178) (lf 1409392645) (lf 1409392645)) (lf 12953460881) (lf 14967070879) (lf 98965375221812)) (node (node (lf 1187857) (lf 7674521149379438624776) (lf 1187857) (lf 1187857)) (lf 15235326147) (lf 8855504637150434525356) (lf 1026904284635660312)) (node (node (lf 14698111123) (lf 7305766427282834440228) (lf 14698111123) (lf 14698111123)) (lf 1495239061920055308) (lf 15973728446) (lf 8043645206227906461748)) (node (lf 8486322024707295297670) (lf 1744981) (lf 3490125) (lf 1117019159478976570))) (node (node (node (lf 73735) (lf 1103496267042521096) (lf 73735) (lf 73735)) (lf 1098979476296204436) (lf 15772475619) (lf 116557292945492)) (node (node (lf 14027202705) (lf 882806691161735176) (lf 14027202705) (lf 14027202705)) (lf 125908377182403) (lf 202317723713616) (lf 7084360466799689891884)) (node (node (lf 1302679) (lf 1071957878195994672) (lf 1302679) (lf 1302679)) (lf 8707854109071898132676) (lf 3244301) (lf 9150539922645040398388)) (node (lf 129204361732267) (lf 8120967255) (lf 3514795) (lf 1008911876090413120))) (node (node (node (lf 352267) (lf 1103489671985922086) (lf 352267) (lf 352267)) (lf 12416622745) (lf 15503777959) (lf 8412490000317058220056)) (node (node (lf 117110136283283) (lf 6493929530858903093260) (lf 117110136283283) (lf 117110136283283)) (lf 1035941177349128326) (lf 2023603) (lf 7822284272944942678060)) (node (lf 15101075609) (lf 14966989007) (lf 3227927) (lf 8265006136212335362102)) (node (lf 130303739125901) (lf 12691900407449786056728) (lf 3457393) (lf 1035944469373550664)))) (node (node (node (node (lf 1335431) (lf 9150611993433217990732) (lf 1335431) (lf 1335431)) (lf 16040452267) (lf 1843421) (lf 83571943997464)) (node (node (lf 1187975) (lf 7674476113383164837896) (lf 1187975) (lf 1187975)) (lf 12953575583) (lf 1071986469458690218) (lf 83567716024344)) (node (node (lf 1677910037) (lf 828753600967917590) (lf 1677910037) (lf 1677910037)) (lf 129207314768067) (lf 25233924214) (lf 819754092120686644)) (node (lf 125906229436579) (lf 8855446076609906966672) (lf 3293509) (lf 136347495497786))) (node (node (node (lf 4630683653) (lf 1103458883646619656) (lf 4630683653) (lf 4630683653)) (lf 3959857203) (lf 123710025212113) (lf 9328721978)) (node (node (lf 3288473609) (lf 7231862342004387381256) (lf 3288473609) (lf 3288473609)) (lf 14161633475) (lf 62129856897071) (lf 954846689658306584)) (node (node (lf 1220749) (lf 828759099599880230) (lf 1220749) (lf 1220749)) (lf 114912724082829) (lf 3260675) (lf 918833285130944564)) (node (lf 1515687) (lf 1098999269653364884) (lf 3293521) (lf 105558888218688))) (node (node (node (lf 1122439) (lf 134702523580428) (lf 1122439) (lf 1122439)) (lf 105015642841239) (lf 195719848542276) (lf 123154362794070)) (node (node (lf 10134659219) (lf 7305766411889671651336) (lf 10134659219) (lf 10134659219)) (lf 954875284410613892) (lf 132507191877809) (lf 9150395803058917769260)) (node (node (lf 12819095707) (lf 936856486981271620) (lf 12819095707) (lf 12819095707)) (lf 5436465227) (lf 3162383) (lf 9150566944242804670516)) (node (lf 1053936882281627786) (lf 8120885273) (lf 3457381) (lf 9150593972437638709312))) (node (node (node (lf 1400971) (lf 1103490772168654896) (lf 1400971) (lf 1400971)) (lf 16711688377) (lf 2040039) (lf 6715425574329711493144)) (node (node (lf 14295408773) (lf 828759097855049740) (lf 14295408773) (lf 14295408773)) (lf 5436416071) (lf 1108019663920054450) (lf 918828887084433452)) (node (lf 2617548835) (lf 16040714443) (lf 3195173) (lf 8486511180285328752694)) (node (lf 792728653582860428) (lf 1558297154224275530) (lf 3424627) (lf 119852807929928)))) (node (node (node (node (lf 1335443) (lf 9150593983432754987092) (lf 1335443) (lf 1335443)) (lf 62126769446957) (lf 1826911) (lf 94567328596012)) (node (node (lf 1302667) (lf 7231790284410349322248) (lf 1302667) (lf 1302667)) (lf 106115624272048) (lf 15906726117) (lf 1116976278525132824)) (node (node (lf 10268893321) (lf 909828289865531414) (lf 10268893321) (lf 10268893321)) (lf 8634058123378647646346) (lf 1941725) (lf 954862082686664756)) (node (lf 15369412773) (lf 5839167571) (lf 3227975) (lf 1117009263874179130))) (node (node (node (lf 13221568645) (lf 1103473177297993736) (lf 13221568645) (lf 13221568645)) (lf 12148170899) (lf 123709958095056) (lf 105562176667712)) (node (node (lf 1187981) (lf 8781397851398063046664) (lf 1187981) (lf 1187981)) (lf 55530505183301) (lf 16175194287) (lf 1008889885857857560)) (node (node (lf 120956615032972) (lf 909828290939273254) (lf 120956615032972) (lf 120956615032972)) (lf 121509793849485) (lf 3178761) (lf 1008905279020531764)) (node (lf 1351817) (lf 6376054807) (lf 3359067) (lf 1035933474257174592))) (node (node (node (lf 9739988966106397196292) (lf 1103490770423824406) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 106115288719541) (lf 9003074083391570215076) (lf 6641602569237720039448)) (node (node (lf 12013756563) (lf 8781532959386884407304) (lf 12013756563) (lf 12013756563)) (lf 1026937276964839556) (lf 1085498367919390896) (lf 864785690750566444)) (node (node (lf 14966841503) (lf 936859785516154954) (lf 14966841503) (lf 14966841503)) (lf 5302214727) (lf 3178773) (lf 8855446060660679245876)) (node (lf 3288703019) (lf 8120868937) (lf 3391851) (lf 1008918473160097864))) (node (node (node (lf 9887797105876965343236) (lf 134703463465030) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 3959840795) (lf 136355549855972) (lf 7527082313574408159256)) (node (node (lf 47830836387863) (lf 1071957875780075532) (lf 47830836387863) (lf 47830836387863)) (lf 44535120437257) (lf 2007221) (lf 1008900880974020652)) (node (lf 12013838499) (lf 62127843418185) (lf 3195179) (lf 1008911876090232890)) (node (lf 1433647) (lf 122610245066907) (lf 3375481) (lf 1026940568519524424))))))
set_option maxRecDepth 524288 in
private def p15262 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x28ee27d85209473068c1264a3789fe148251ac4a30a4111362c885b2889711342258024946705ac0b080ac946303e41264a2f81e60eda516c19f049128ae0be81d4945309ac1274a278c061782512c227053d288e2088520944311142444a1f87420fe24e3c073138d28762078408943715342ce49d182a603344e84a19889e1252172c02d05ea0b942d4806092a30bec180895084a712b41a94103828e094c0814a17816a00cc19580808aff07740bc857e942b00ac03144d789ae0e62509c3f30861284620c84fd0a41283e20d8520941b083c11842b58a2614a2159c2b5056613da1a7c415069d26be09d852083e707cc4d7424384860392505c23b0491282615481a4940f10ec0b94a05937201fa501c4a1093128062618528835301640d444db89b614824ffc0b1004e017a4fec15f053527ee2528520931b057c4c649f982160084002425984b2095c27b498d843a26324fbc37905d927d64f5839893e70de400249f18ae604aa4f7c32b00fd14de08285710a6d17ee4f585fa93db0db41c945fb817e17ea4f5c4d90a4127a6154800493cf008c16c49e589f214824f1c1050ad6157a4f0c01f034d17361d880e68973173425c49cf939e0a6a4efc54300c5277601e8068939f087429449c986da0bba4ddc0ab053526be1a5808c8c1f05cc20b813e8aff08042bf81cc8b7f16fc1fb460d8a86017a305c45d0c130aa416d4605855e0ab427b4043808607d41a6808c8bfb05142e745fb873227741ca45f980d626ba2fbc03b00d117c605d89ce844302e411045e780d626ea2f2c06b1391018e027806280bf013c02f4065809e0192030c04f00c104a60368128810301ac04041cd80de0732095c06d02550b9602a82e480fb01ac03e430d80e20c32171c05505c50b9e02a82e6820b0144082410780a2041a081c05102050c2e038830a80ff01ac03f430f80e20c3a2f1c6050bed175630285d48a6b17f429a45638bfa158a2e7c6090c1914c630485308b4f18242d345c58b9e17122d7c5cf0b5d16962e785a48bbb17c42f145ad8be216b22ebc5f10bad14e630785388bb7183c2ee45bd8c1e176a2c6c58d0b7916e62c685b88b3316342cc45cd8b9a179a2ddc5e50b7514ce30585328b23182c2c845778c1615da270c5fb09c117ce2fc84e08a7317cc27040098a72002229bc537001114d629a80088a6714cc00445318a6200224d3c0d500a2269a1cdc0770735069602e81a4930b03344c2431980f20c62046c0730119093627f824c863701e418d431f80f20c7a0d7c05b035d076603b81d883a701dc0e941d580ee07520c0c0770301075e03b81d6876f13f41db411180b20442085c0590215117e27d845e877713f41dd43b589fa0ed21dcc4fd0771092e27f824a849f13fc127424989fe092228cc4f90a310bae02e82ea85db0174176498f8562263a4b5c05b12d5043606b80590219161605b858493bb0d2c4bf49db8a4212a413581a6821f0164087410980b2053c08f8108931710ec4c549d98226268601c805713410bbe02e82ee93af12ec29749d5819a0e522b9c6090ae506a60a780ac80a7014c0d4406980ae01a24e9c039018a015c0b38068938b00244e2807c93a30dbc05649c5938a153a4d7c9af010115962f28564939f0be44e6c4cd070916a62cd853e8b13182c2d4420d80ee0834056431d80f20c72049c0930b120412110c2ff070506360c682890441272e04583549393009c04049c7817e02b24e2c5fd0a69155e04985570c1214fc03149c38a8616d2306c557012517d630685f509c126fe02789be9383150c2c34067809e019a4dfc02b00bd160e2e68582937b01640ae810a8b2717f42c945a38b1a168a4d7c9af012515662ac80929377013c058807d00c226e62a1854e936f0a24392c2830e4926d62dc858d0aa9170630685c08c071814301455d8aba024a0d8c1b104b515862b0860b0a8126ce1b880ac8afb17f42be45438bfa150a2c2c053136515fe2bf8585044526ce014805e8a9b182c2a649a389c2268c2e849b18c1615fa4d7c5570c12152a4d6c0b303d2088a4d5c039007604fa2adc55b0125167e2fe859e800700ec00149a98a9a161630585848adf17f42b745898ade17f42ad453b8a7616222b5c6090ad517be02f80930bde14fa4d3c141020515e630485788aeb182c2ba459b8c12166a4d2c60b0ac1268e30785f28bbf18342ef45ef8c12155a29ec53d0bdd268605e8068826301d4098499f89fe08ec125458b8c1e162a4cec4f904ee14622fbc5f709c1266e285852a8b7f183c2df49998b7e183c2ff44d389a614821cdc21503a50e461c8809d0735265e1bc898893030ac44c0432180f20dcc158832085d313fc1358248800b0174174400380ae0314090806880030014001800106b20bdc1e082e3020a26562d085718bca15c24c9c46908da13da4c8c0a1014e00924c7c05d06e60ba24c6c37d0159262e1b7898982a610c21c3c357070d171e30485c6930f13e42858518930b10ec1b783989307142c288847e930301e41b9831892ff10f4290497d80f20aac198836b063106961b682e8832f06940cb802492f7107429041818302074a4bcc51708b225de30085d38c1a174a4bac4e712e712b44b8c4150a4125be18483f892db0e9c1d4802492d7060410981ae8f9f1f3c1e783d30f751f3e3db83e50f9d) (q (ReplayFast.packedGroup 6 0x704556845b11960edc544820312ea128419d834d0cba07544708895028e231446b81e10a4e05ec31448398032002c2098ad28cbb015c02e88e31096038c052804d0016005c29081c1155a116c46583b7151202ec4ba832309420cec1a681d511c222544628357005e251a328c41513f518fe312805700ba0164456843b077e2392318c84b0a4118961e683d3154e197213ac1e90101048e17d82f3119d03fe07f8417024603fc0538097083a0e4a091c0ff0272228a07fc0ff04ea222c451841f087e048a13ac62505f61894328883900ba016413a885f0602225c49142758c4a046407f8651077e186413a826f0c7e0a243184839954a23341e683d304f61972328c62501fe017402c865105f624741df88cc8ca3189402e889a8c4b03fc02e80570c4a234442283bd05e6233c31e897f1199048e0918aa48c4b03fc41c88c70c4a048c32889ea8c4b029c052809700ba016402b800b002e0e5444f884b119622b41df8521095a12841a586250cb207544508894913f025c053839500ae0ef4179889f1596232402b80a50016005c29084ad09420d2c312865903aa224c450c9db1591227e4748abe9073017402b88a110720bcc55f889e919b029c04b83990cae132c1f28ab10cb5228e02e88a305f62432451c05d00ae228c45048c7814e025c02e80570382222c46388d1108a0bcc26d88cf112e0e62463c88b014e025c02e84dd0732226e17d887f0602255444bc63d12fd222e02e8ad10c370bec18189588c230c0444240ff81fe0bec44d861b01fe017402c80190016222c180830312c62564492888915aa06f408c8933024614840e0845b12a60b64256834d0c2207a4482488b8c36226c07f843b1115194e56183948c7b029c04b8345157a0e52306c63d043e194a015c0b700ba016c49588f5005607a430685e49117029c04b805d11160c04181896512d22b1c55440ff8c36226c02e805711ba2b4444b890f11c60bf446c805700ba06f445c8ad500b222b442588e3009a006400581230a42116c0e082d911960c8c19d834d095a02ec10188e1112a0d5c01881e90bf2184407f8624912f2b4402b805905ee0bcc45788db07822b5402b884f014a006400580170a42116c0e082d9119a0d3425684a10c4a231c44b4ad58032002c1d98ad3882a0b5a568c05d00ae234417b88d291bb226c30d843b11b92b3e17988ca959b129c2904acb80ba015c42582f310912b260f081e91165196632c863f043e1892562c4c10a5523a600c800b09fa13ec16d48dd80ba015c47282f705e623a446e8ac5158f0064005834307660b5a562c05700ba239417988dd05ee23a44288abf814e025c554c9eb0a420d141ca494783c217e2328c015001613fc27e80fc8c372afc553865d0c360f7c328461b957e2a9c32e889b07d603cc30d490f80ba016c5548946914b0c0c499489b9136017402b88a1114a2436181890c914b017444d890f08762afc553865d07a6195a44dc2fb1135228e17b88a29137015c452805911362afc17b83c1114610ec32b4abf88662afa4abc4ff12f517be01385ee85eb0bd44ab4ac388f20b62560c31309292afe55383e5079a196a4e5c4ad13952af600c800b094a116c16c4abb894a127418d4ab9955e234255bc02d00c20b1c2c88540956b110c22b4ab3850a18d2558c47d0cb12abe17c82ff12a9286e50d807e955b0064005845b05b52aae13d898685cb0a841724aa980ba016c02b82f7060622f2553c98704f62a9a4e0c9c104452a9e55180a3012e05ca552caa5154e195c1f38646954f0f441ea8648954b186c30b83cd0c312a8e13b898694eb029c04b8a749543025c0538399072610744f54a9f85420bcc17149df88360ed22c9c38313be16d21bdc357064a0c2c16285930b550bbe1bd82ee953b0cf454dc2ab06312a66069812a952f144c2954a95840e02cc2ad43ff87fe04c2463c1db03c20754463455d80a205242ae411d823a042a549c04905b12a4606e8110951f0ddc24882b90635170e2ee85c2951b18042e98456951714442944a89876e0eec1d382d8950f143c1348518950b111422b426384c6267a541c513052614b2540c2bf08ad29fe0a88a568b5f16bc2ec4a43888a290c2424a7d847e03bc12645ed8966111c2424483926a24fc24189448bab17542f64a7b80e601dc25581a303f529e60cc824e94ef0dfc2674a7589b20e62539c41d06a129c6205807900ea10a42034a6f86120fda536c44508b129ae0cc81fa94d312ec26f4185808a02320c1c183030a13da1b0c07106c2173a533c0cb14cb0544056433b882a0cec2904a63819629860a980ac944f0dec17649c589ba0db41ca497782a2083c14e829a917f11144bc48a792ee145a44cca27090d19de144867682f7014403884831132239c45f88a7016600bc0f082a502f603444e2457f890615fa52fc027064e01fa52ec04701f9296e241830c8253050406a81288c1b18342a74a59937201f22e6c0370b99295e03b82150159158618083b100c2158407340df81be04c2049c05101252956100817903ba0732529c15501b20442522c373148929460ab82150535293e0cc8248949b106c1db4a4b88260ed2524c3a50769291e24e852084f309e428c4a4585620bba521c45705bf17542f042d585aa004c16f4a418186023251fc4f308bd28f620683a5076d) (ReplayFast.packedGroup 6 0x208c36583cb10591aee3e983cb0d4d1ac635d83df07c61ac235bc3df07d61ada40dc81b07920f8c334481b8e120f5c33346bb90360f5c35d4335866a148235ec81d0d7a0f543fa48ab8d660f1c361448983921222336c1e903a91226183848885d70aa417545eb874614e20efc4b303bd16fe33683eb0dfd0d5615d835489a312c429444878326067401241e3936a0e0a0efc1df0bd6174c2ef8a6d03c6121a16fc5bf0ba1079e20d81e6808f011c4f041e784f213b451741df888a13440ef81e705be121e22284868b87287c242c5c30909229e30282d8865b0dfc19648a581520e4a451c4b1083e1eaa44cc37d0861207e05483968b3b26942ce4819808a04fa10fc21f09a11fe61ba831a8f9304fc05f808c8e9f0f6c1ef83e30d591cc644c85168da71cc4369872a8c7f18fc3e445f78bee1d1c3b083d90e9d17de3fc85f707ca1ce23fcc73f07be1d3231fc3e50f6918363fc860d0c7e228a07fc7f90c1a20ec35e80ff10391fe640c87f91149206640c881f07a61faa3fcc3c907be1fe2452c807078e20a2451c81d079a1fd2450c3cf0e75227e18e837506ee1eaa44dc4470966121a44bc3cf0d05222e33a83d10e25217e1be898890770fa41e783e50d55027e04a809f02e51afe35f83d707d61fe235fc6ad07a61afa41cc07500e604fa418c13f017e05ca301c37d0a550e76155831a86ab0e741da42d18bc2180c399408988320224168835490570f943fd4825914e2a12369c28b0da50e7e1d0839f10491c3e146870e8f57142c29447338a02145a398c289051a1bba394c831078a20aa392c2b106e60c6a0cdc19b03f1192600a86488e430dac21f471f8a1a11c2362c71f10060fac362471f87ca0fa435743f993320fe22f8c5f105120a143bc465d802a193231dc0150c75196e14287aa8c630a1431846598042004c07e462985061c82312c72305061cc22f4c625050a18a22edc5db0bd1195e28884708ca7180428b463f879e0f943f3463d80960b6a318c2890f0518b63928732845b08b40fe462985121dea312c71f05061caa311c00508e1186e11381fc88b3053405642df85be116230cc3d9078a1eda308c50b0a5918361ec83db078a1ff2114c22903f917ee00a862c8bef0f641ed87468be31ca4141871c8b2702e42c9437b85460dea2f3c06b1529179606485f68b0b0d742f84275806209d226cc0b513dd114606789c4841f083c533444d804e179a15ac3570569098e20e89ca823b053c08e41f3818607ca0acc0b10bc903860ac80e0842703c41314181842606021ffc31d06360e9415583b886c30df410b80ac86870a4c54b42ef850a0a0c33d41d5804e0752070c0e107fd0ad6151832506150a8623582ee83ab02c452c805e831f0ad414d4123894211441888494822b105c566410385fa0cac01980b506b20a840818a9f0b3a167c2c885b5058a0f741c1410385fa0cac01980b507960f44162844d070503fe1e583d107ae207a052c03f00d1005e2808443151a145a00ac015002e0bec02c805710760bdc17988af115618f405286251199038e25484fb12e1005e07f8117002a0f0400b861902ce195c1f2827b0cb5005e07f8017022e005402c805705f622a200bc88b00ae00540918057002e21140538097022a0d0c4fa8017002a03fc071805900ae040a08ac017002a03fc07180a7012e016402b8393020710ec09288d5077a1862052c8390a41010e0a483c30209005e17d8015802a03fc02c805d002e247408a887f00ae038c30d8125154210ec021895a802f005407f80a7012e017400c800b0382075400b811b0606254c329805d09b223e40588029064602942a0805e814b02c4014854d00fd005e0ea80ff002a00a402e8019001617ec08a80d1002e136448785850a8226942bb81bd114a05dc05282db08aa079c0c7404d866225f4015ca3d05ad005e2fd8115016e00a402e802b121e161429f85410ad615342bb81bd114a005c1818904802f05dc00c800b002e07a4191818f08aa0b62015c0a7012e0064005865306860cc41918115016e23a4014805f0a7e15042b5854d037a00ac1018017009a27ac4c2401780ba005c040827503b60784081839b1259013602e804d120e240c0a483608bf702dc014805d00b20c0c08d892500be15042a3854d0a76136447885fb064602040f481bd122917ee02c805d00b6246410180a7012e0064005839505b2132c22e822303d2245226cc8e9014e116e09d85fa8677116c1a682d88207017402c8915125e034408141d5802a03fc02e81d50382017407180a7012e254419d843d0776184426c8395095a05b432c860d078e188a306c3c70c19184619d843d00ba1844290433b80ba184455041d586060c044b1417b875e0b5a052c3af01cd028e1a489ea80870efc30c401581fe029400a83af0032002c02e80570762236416b8aad083a015c02e8630802b015c02e8059115a045c07181d5002a225402181351161010e07181d500ae017402c88ad022e03440a081050ada269400a889501ce00dc01a88d91172025c021805700ba212c4d7401580ae017402c88ad01a20054458814113c605ea00ac0a3002a04c20eaca3d0c9d029607f805700ba016445688d10c4a18fc47183bf05fa239405288d882f700bc07340a59072016c02e8057117a0164456884b01c6029400580170a42))) (q (q (ReplayFast.packedGroup 6 0x296a316c16d0c59119e2218466929f10a43d5419b8956089c0cd4949943a0e5421f48ff929223fc0f0894e8bdf01ac02780b10bdd135e1b884d6831b05dc0f480b300620632488c4c11432126c25181808d6f04f451b46ab8d560f4c35b46ab8d560f5c1f187e68d571aa41e486aa91db10641da48919222224447646d1850a1b4255ec219035d06c614981b0955b1d3c29646eb850a1baa24fc49f15591c263848acd157917d611c85f4959b0f1437d4abd8df21c261ec83cd0e11271601982c5138a01fa4cfcabd09e2267a48dc5110856131c294474f853e23e4295436386c61d3a488c07b112224440f4891a95970acc00249fd843227f252ec24714b92b260628a7e939f273c2964ac181a6158254ec4a313c928fe1388a4e8897112c0d1845e917b068c28f88bd147e0932530c49903f60ddc54e4a0b89422b020ebc02303a6075c10b81228faf09bc3eb44cf8702133a4a9c199141508ee25681fc836308ec4a9825f03620a7a484c2830f7122a603c837514c1227644e8909023622a244ec119022e2272224c44f089211fa563c4a7095a0e5245ec2cf05a60ecc45e445f8956117a561c1650efd2afe1438722957b0c4c5014a65834203ec12648af895a22ba52dc21d14c91d3e1518a5a805b00b417f874e956711ac5134ab186620e52556c44908bd2a9e15482a087330e5420a83989367128c0fe4523819e26ca27bc52309ed26ce10889b294d7004c034497b8172155a0adc15b022106a606581a892270d5c151830c91ab036c46a48ef899a088a475c46b1489069615981a4918f0ac40d248c181b2042a3a7c0b900c51ae6463874f07d60f9435c48b5850a1dea37ac6f505061baa459c4a704562a9a38dc6df050e0a2c38d4891912207940ee88ee912323ac0f089128dc70a0c371483b882220ea36fc289051a0a1436f469585de1a5414486788d43053c0854385864a0e12304c0b906060e244e1806087f70114304434981860d24465433986720fec4f1462b81f2106c41c40f181e220e230fc07300ee29aa30ec61f0c3a0a1c315461f850a0a3430f448590360a2c35043f7861212141fb488f895a25ea446c88f116622340ee8890916707840f288b4911f223c45981e91181272652289c906a12aa60cc87d6947712ac51d4aa7833207e2552c4fb09ca138c27c847f036a11c2550c9b902b12a5e238847e952b02e405b8878820f03440834a8d80ca16a62d4892495130cdc061836b0729268e1ef83e30cf9221e4d1845690f70c0418188868417082c101887a950b05dc029c20300a5286e0de8844872f10cc1cb4a0f816a24941938a1a920f051c46e48d78172241a466c3270b251ca6394888510fa0bec0e288488e530bcc180887f038a212a2fbc4f909fa18320c5c4ff09f213f42fb84fb119a062c39488208c1313ec27e86088e63111c259873084bb13f4507425b84b609740ad88d7021528961498a2493cf11dc35f86c6802300444f349bf816e26fa537c2850d3523e61be88f891e313043d54587807223c216fc3a1088a0b0c22b830905bd15de1d18a6e831b15ec2be85770b0e0632505c26114150d3e1c6834e8f9713b43e54a678162018a52cc4c906fa14b2524c21703b128be1b682ec943f10641dd4a1d819a10fa4fdc01d05b101f6013807c81ab035408249f581aa04aa4f7c18303a5278e1ba8a9a93c3060c1cd49db804e0182302c00f0c092736010800f0942127c16c415d82ba043a302c02105b109060118021048218124e5c46102ee014a4e2c5990aa923a606c88e881fb00ec07e49c185561fe2491c49f124526d64d081c6933f0c4c50e4405881610a42024721884e1c842014999816e2704031438586ae0e124c8c0f9133d0ae6278840508120ae43fc497586ea0c624b4c0f914791726212812b0aea17224b2c4a113c90c5e18b840292a7097c50549478096208a499c0bb1399155e0278556925f05241df88dc925b0d9454f492b86b20f0454f492586be0a94171456180521582491c449092d247625d849692330c1c24a4915883628ba2fdc5fb002a2aca487c493063524360c181d884a7022c1294275816609d2097c411025d04762068a4881af035c08e490785fe00b403049058a1614a410e861082e305c414b4903852e14ac296829f11f308445314297852e0a54056422d810608b247ac07300f20d4a478c0bd0119222e1b583928c7f17dc144863e814f05340984097812e029c1c946cd85061b3238ac88b0e29239616783a70771208e03c88e4825f04bc41148a581322292474c1550215136601984d882af055c09848e585560092470c28d050a1b9a46ec0d102090ade15b8318905b10441d6812f105a1fe4204482d882220b4202831b025e264241dc12d08091afe41d86be91af097446ac0dd09ed03ae075802491a308f411f8024919b1c1c38a83d90e19232e1b78392918f231c35483e90fd5231e1f183db0d5922f653e824d047a0092458c0f9049d1aee35086ba81db106c4b6802501da0eda457c08b14e51f5e078824e8f9713d412d463f8c7e1f143e583d90fad18fe31f83df07b61eea456c3df0f1122ae04e80a902e5094e20e8252905b10442014237846e08d43b44823875a10123e3c4170a411aee35d87ca8d431a841e486a107c61a8a350c7c707ae1a8235ec6bd11560f841e587fc8fa7) (ReplayFast.packedGroup 6 0x261a0afc015027208bc44f87ed1016002c3ff8309101a192c2858283050a1ef43a0826d03662ab43ba829502be202413f891b146509fe40683911006097e1c0895e82bf111c283815e845f1e4c3c787870f1608b6161830905be228c5214139802a04e43ee87e50f0a1f8c3ed87e1074211143208283050a1ecc39b81b30ee2140c2fa86528367002c289825e82bf12cc1d085ed0b86178413f85e28273005409c878700161fa43f887ed0fea0c240af87ef0a220a0c3da8645050a1ce412f87730472140c0d983a30fcd06ce22283090be613842ee85c514420a044b7415f8fe60b442f641398c76005423f805d02720a0c0af82c30a2206cc18482df09a2290a0d9c81107b605b4402415f85861f041848a4305be12c420f8a8a82730a0c3de880f02da0f6c401409780161444545891b0a5a0874519405d812e1e5a00ac05d09ce13b427884f5045a05c409c88f10982281c488801505660de42864139845a057c3c281390861057e116822f056e13ac02e84f1045a05c415b851f093201dc24a84c3045e06cc0af423385061f0a0d9c1b3045e08cc48442b78c4208b2117c22f0f0d08b602e84f509e213b4273847f098208b4488847105661122116c4ed077214a20b8c4ed056e0ee4500405d80ba11dc02e8171045a04e43c245fb85060a143d9826d0e6d04e61438283050a1bdc3d981390e6d08b602e8171045a17ea30dc283050a1ed413687388bf71e1c275c28705060a1437c87b50e7204e613b81990272093a116c05d045e08b418bc28315461ee2116c05d045a08ce2fd822f05060e841618aa30f7e17c42218a3f12a608cc3b58507110d08be3c5831704662a8c1178a3f0be108b60b8805d02be1e3a0d9c00b0a1609dc0b4890282bf147c1438283050a1c043de874104da066430d813d14f1017600581710a3a147c23f8511089e1304503805d0a56125c4c0837502be295c10a89e10cae06cc0d6822d053505c6310817088631e1454e84ea862f0e843c787910586110c4438507150e1d9a0b8c31708fe113c4c084c10cae06b40db851100f201741ba852b13fa057c0b884308c7720041e487f68c6b0a143a04317862e188654e85fa8c2f0a1c38245fb954608bc24dc28705061bb2117c6e105161de20b8c00b120608bc0b84317862e11fc248c44f0982126a18bc317092213e44cd848d0a4113ae14386f689230c5c23f85111589106614187b487130a0c3de4317842a0c5c28d84a3130627ba18bc9e50a42139424a84c108fd0b360058389062e009213cc40b085213c427584030922089a135c00b085229c42048227885214a20c0c6b30ff903ae13c8696812f1e241e4878680bb1304545405b859a23b202cc00b01ea03aa02bc8d50215005622784a30936060438f400b802a18ec00585fb04da016c31082870c69002e47b800b00ae29d4508809680af192402b865507b2193202bc64907ca0f6c3214019834607f2005c63b001609ac2fd400b8cba191c02e805900ae006400582270bf62274127824b0c2e13d40cf875d076e106416c465d8c8e03e42fd46478c8e197247bc16d0c75134620f84d08c9f03e451884f5076d089e0b2863a80b718ec02d8057044e193a448c40b148d22364468119112123261ac82e2903312ac12e480781f2123a11dc08b04751d3e04780608c9f06640e346478c8e0f7c1e9864e8c8f191c1e486428c7718ec00a82830c691cc656788c88dff129c51b4693889e130432b45fd80922062224c5110892130454589f308e106ce0d98a96898f131c23f415b842a056a247c41b077511661938158886f01d422c4427884e23f405d88f6884f02cc05a894c87fb0aa404e800487730ff41ba82b685cf0d9c17343ad88260eea1d5c96d07710e261d683ab00490d761ae84cd07110fde22384b307ed10262968933087d0d862808730862b0ddc48742e980ee0d82036c06d0bf90a7e1df80d4824f0a7c1ef83db0dfd04864c7847081fb0f2434940a1824e03f409080a109ca123c51140a1824e015c06280fd02421044050807914b6267c24b84a31356000c3e441218822101c20484f10a4e126a050c0a1062a101c204898d09e2126a07ec411018a015c03b8437062a109c2038409131a13c427a83a5075a0eac5058495094626ac3e48025024203f40be82e91155109e2058427080d1c2e29588f90a591c264ca80d480df01bc100855a8d671afc40383d10d650a7e384870a82e305c414f425f95060a4c12f874e890f13d41d383a9090e28c23fec6bf0d861ff41f38828944b110c5404a1d959611c24d4c275135226b2503c4c1143127ee00689fa8c1701cc0fb44e98096182a0adc4ef09d213d448640db81b6056a3abc2850ead244622789109267033450e491382a6281a390c40b0e4120b61ae8932803f007c41644d7864a244a067c0cf09ad10de02b8ac8869310dc1a4471b83b61c6a4edc26f15510d3e252834e84cb099451249638162276a497c02714cd24b608b892e923b0ef44964623893a2472286c50d0c4520b6007882c8d7b1aac35e4351931e28241a840d58282035203ec1e100f9238e02282ab067a0b6246dc36b1561236610b849314551d763ae82fb05ee0bcc46d475d8eba0c0417e88e28ebb258c18188d88ea72ae44ac4743894e0972316c7430c5a1d741e68752959b09945564a1d86e2)) (q (ReplayFast.packedGroup 6 0xf5c08685150df60a3424d410d8a2a0434184c1950d79043628a827d08be1224086830913461a02184c28908bd043628184fd092e0a24086868909561f1a086c5170c02177c2e08445104a25e415d8187091e292c08e83ab021a1a0c1d38685063e19fc2bb8309077e247a24bc289112e1a1a244c45f07d61454144849a88bf1a541f1845f116a1caa22fc3e907d613f422484ab0f8e1eea224c3eb00150ace13182b3115d07e611584a703f1111e14186e483f307e40fe896b13690c5e53e831708be13cc532409794e2025a1aec0bb06b901f6058807c82bf18ac0af42578836193a101c0cd1225007e010801e81b7095c06d418d8406063220cca61092d103e0a285c88813046c56043bb823615821c4ca7b07110c5e53d8316875708b42448252875305b435f429385260a2c37143a187421bcc143878087430a2c14186e885bb0fac1d041d983b2070411d422989da0eaa042c4ad010a08a20ecc199149e08f4116823b044a0762024c04905b90e861e986a2833b0674024824e86870f941f589e6827f04fc4558418812f10a404b42d9850e1dfa0c9c343033a064c16c41278516049a1a1c249049e03d414a42d980b20a5412542cf859e0a2c14186d8859f1d9414386da852f1b7c38d86cd0d9d0a4e37782870ef5099e48a818082bf106c07c88e50c9e0edc1d4815e825b067c3eb40ef859e08f407740f781ee04b421489ce84bf0a1434b4019895600620fac40b0a4103ee14586e681df03ec077802483570a4c0d541a18ed60a2438c4087810e022c06f41218ee60f8c347401582422862005c1f50342097c0058743002907d600580150e861b84146871d09fa106c07c8521094a021a0d5c51304ce0e820c7ca590a5505c628f81fc82d3102429441578a5e05440c7400b881e2a8c00540df883628f41db83a9014d002e00a840f0016037c079816d030103de0ab8131085a14b206fca4d083613f429083a50752029c1a6848e814f029c09f400b802a002c20d84fd0a4212bc06f83a5074e05c423f89110891037e00a808701f2277c4fd80df1306126206fc22f081d021e20d8a3d076e0eec1d483a7014e111a005c983002a021c1d2800b081e099424c4087802a021c07b800b099e103c06f84f103ea03ac0b481ab0a5a217c29541ab852e0b641bc852708fe06ac32b42d9898e14a20fac1f50c6d037e00a800b099e037c20741f5850a18ba06fc4991506217c1a14087802a106c06f8015147a00542478015083620e4043813f0c0a029a043c00b081e005427e808705b208bc120400b802a106c07c89690016037e27683b68017005407c841b03ea04fc0a680a701be002c53e41f5802a103c07c841b09fa14840fa8a28899f05b420744c38c6a1e3a24dc7470cfa0f5c39d421f901e1abc1eb87fa8397072c259889b0bb6087a24cc41b09fa0edc1da80f7090f090416c444b8a1610243d544478bfa0b6221bc8a10e7d10c64e781510a59103e0d085f0875713c427a8a1c834300540cac62b01f2106c20783b6801718ac07c841b09fa223c0d08195114e002c1d542e980160ba220cc00b086d10260058408881f002c24343a380161c2a1d0c00b15590e2600588bc862f002c22542d1801622a2161c00b128d0ade0058522852f002c14b42b38016208a076c00b01d90a5600588d08503002c53f420d8016083213cc00b14c509ce0058a56841f002c107426b8016271a119c00b146506c600589d0832f002c4c6415f8016065a056c00b01590096005802481d7002c4b64015802a11f40af405d897610a4113827913ae13b4289862314a2101200ac0eb02be06c400a840f050201740d9825e836303ac0af84f903620172075c0eb1546057a075c05d0466017400a80eb08520a0c3da86190f7503ae075815f00ba00543d584b104d613e4141849b0f6a1ecc3dd82c30822148425187c1088a115c2ea84ce845f144c117415f82be1832135c40b085209aa0afc16d00ba057c20c426b84d62524276872082bf0174141815e81d70e2402ec05d002a03ac1394281895a2792075c7870a160a043c683dd01d509ce02e8787002a0a043c685f107ba261c13986968503142c0b7c40b04d5005600a847d02dd09fe142874684db076452482150a5504e61448740802b05bc00a81390f2a077c30b4239883a25920efc4f9111d04e611c801502de077c09c825f850e1b4209cc16f036604e20efc78f083a25943c986e103be11dc3c8423982de13e444780148363223c24d416f802a06c43c38287050a1be40b78738845f002c1498acc836304e400a826d03620a1c142870702de1d1a0d8c015027208bc1368287050a06c437e816f0e7906c61428015036205b41ed873e836308e428981b0847313fc1d0828704be09fc11c8503111e1c0c22285390ba229b440d81870fad09fe44786dc84db1e5c1ed816d0f19097e2508956845f00543c78287050a1c043a0816f89fe223a09cc015027205ba116c4ad011607ea09cc49b095a04e20b7c0150ef204e4256828b0dc104e64ab85f0802b04e423e8014827304e4306816f0d7904e602e84190272057e3e283c90f6d04e6141805c802b005409c87850bf6261a00ac015027208bc18b813902be09b411687f306120054117889f0506186c3da816d0722097c3f5426d802a04e41178283050a1f0431681b384da) (ReplayFast.packedGroup 6 0x64043802108aa002c1f5869481f726e4497408788aa03ec0438021024d03ee22a800b06aa0f4c1f2870e81e3008410b80fc8043006401040c785a2031a010c13f004205940b6845502be097425180f107ca002a078c45501e2145c30080fb0cb503c609e80f081f708dc20d85d301f6140c28b82d30bfd057e0b2816d0d71008609f816d0a2a0a340b28020827f05b41aa40158a2613040d68014827b0d0c00540f591c203d202dc3a700b504be133860c8147281c248851b014504b6142879c824b0c7c1e488ac81f303e440c85150222049400c863e824f145431f4125882e28ec07cc11101f1048e53b832d09622462090c2850f2904460b283a8821b07241b040fb850a1da207cc019052d03d655f86d481e31404281877681df2a844ff409f89f607d2042c125029e044202cc099103d01060e884188043008438a4015889e005201dc49d14d1008e0c1826c804316fc1f483cf0cd1006600c847702ee008401180410332276c45886bb01de0a0c3d183cb0f3d0086137830880330064138898680330064010804103320762010c01909fe0a2c0208177083a027c0cc89db010a008200cc0f5003203e44a98199149e276c07884f509de08f401d8059038e08944bb818e81f3010400c898681e3254c07840f581ea065400c80f7930e183207ac01909fe1f1c251802302ee261c0fc40c786ee14a2041ca0d133501660d78abd024100660418059037a070400c86ff094e04f40fe401984e211fc041801900b1020e04181bd018e0164459810d0499031e0bb802304c209c41378083037a016412684f509de08fc07b80f5038213fc063841101f220c40b98135049d03d620b80f5147610c420f87d30d7603ec0918813102a0f2c35a412384620a0c3d282df0f3d03ee4108817105e20d4419839f07ed03de13881a308fd031e45589890861020e0e081bd00b2128c4d986b700b207040de89b3010613fc25187c7049a13cc06386ff0976079424a40c780b2128c27f87c704e2031c13780fe81eb03dc20240c782be11fa020c1770081028e24682b280b305dc138804183f2008e011817712a603f42518059089e14442608041036a0052020c023033205dc4a980fd09460164239861f08ea002c051824914f21304503844f0a2207f454488e300820a54158847103720632051c02302ee254c07e84a300b2113c28884c1036e005202cc0fb018e008c0bb895301fa128c0cc84ff097608ac26f80a303f90086045823b045a08940e8812701ea016409183110042094a093c41d027d03ee011895309fe05dc07e84a30f8e066406386ff097608ac45984df03fa073c4528349053614ba07cc42f1075031e28a847f025a05dc011895301fa067c07d81270946187c063851509fe03e2093c0230033070400c813d147503ee011817712a603f4251851509fe0b640d180f98f8e03fa00ec01d05b623d2053c515024e087a011c023055e264405381770909029e109802381f605dc07e82af09fe105c29081670046121407c88070c56092c4e680a68047105c2148a71025e064c0118013059903ee0bb80fb02ee03f41578969083603e445888070c56092c0ce81d68567278429542af832a05dc1378484851712844b8424581fa07e2118c7d905061ec210bc4a1142104c61a2897e814f04c402280a683f307e437a41d7848a0664098c23f014e075c3e4808d013204c20fcc28705161e0a078c47503f1027e078809e83f306644ed81f8833f067c24f40cf88d611fa010c02300420abc10b81990566033c11d4211842208c215ec2f5057a208210bc4a11406085c24a42bd857a0b0440b42f5857e0b0440940ef8d4e0a0c34f40c781de28b201dc4ff00762684063824f81360a4a0ebc29503ae13cc14a8311140500ee4ee80690076093a149c1f703fa128c48641b390361c341f0867482ef06cc0b2816d02ed060614988ba82ef060435f81768233046448b42cf92f6155c05888fc83cb079426f4293927a0be44a04217842e074a0f2c3331115068649488f303ca24d20c6c75303420bd4469417782ee0f9c1e686c282ef1b1c1ea882880a705dc0c6805284af0d1450842558786257210dc9f7144e1eaa0fdc47b0015068655782f1119d05be289816e824f0fac1e986c08243086c29540fd8242049c16780fd13b60684093828905061c5a0d0c1270ede0f3c3b64127824e0e8407e89db0342049c4db41a1824e03f43e883cf02ce1f520c3c07700e607ea086c23d075503ee14983db021a0a0c07d412781fa059c1c481a1024e061c0af8254830f0e2412a81a101fa059c0938503062e095c0c388be875713bc524815b0a550e2607e89db04ab095407e816706a90a3e14783c907be1cea1aac43707ca0f4c3a8431f8f0e0f4c3cd428f8e960f4c39c425585120682080c28f0202095218bc3171056209a18bc3d30015021e079808685a7111422b83550a71068e1c48a7b03460c5c51c88e505a60a5216cc26f14f106863e7812182ce03f2086c2d90de103f607e86b101fa048408686a4824303f41f1812107d61fc2090c3eb01fa0654316828901fa1f02086c195136d03f6090810d034203f434841a18242043434681950ced04861f5810d024204341f5819503410436086848507560c7c086819505160a2432f43ab821a0c7c331828d032a19ea18fc19507d6)))) (q (q (ReplayFast.packedGroup 6 0x35c48b4091804e0274048893b13da232c4a1893d05e60ef40c74091813a0ecc048409d813a24f412b886d11da13b427a81a4813b095c04e40af85f60f042d48962813b006c49d811d131604cc06b8943124e245c1df87091239020609b88f28037006c04088ba8037006c4a08113004e1794034890b001e045c3508916813301a4007810a812b21b4290409190da00f64f583908037006c09b890b007a046c45d403d93b2006e00d803d1276044c0138119014a22ea00dc113029e042c00d810f11d2035c013822f0c1d020608c811b01ae242a01ec8f3016a044c013832b007a0bc417f893d117606fc03481c31252004c49b81e904ea0a842a989450a76081c477403d91e600f445d802d0a82153426c403d91e60204009803d12520cac0e1893704ea15542dc882d128a0a84081893c8103044c013806880770cac4e240278076027404c809b04d6032c479893701f602542a780990136027413588f3018a22ec0138091019a25040578a1708b2020449d893f06462a6a04ac0951216026404d809d04d623cc06288bb033e150c08d8962812b02544a18133124e051401d80bd02fe026404d809d04d623cc03580c51176009c0658937019a250404a894306b6067c49782cf0a82081410382010a9a24e44a2893502b6074c24981db08b224fa05ec0990136027413588f300d6031445d8027019624dc0668941012a250c1ad819f015e24a449782cf03d2150410382010a9a251449a84590102068c49f409187e603344a08095128610d406280bf11e602544a180bd012206a40da893d01b224fa05ec0af019a25040cf809512860d6c05f88f3018a22ec065893702b2030449d803b084a048448b80db1272081405e415983a2172a090c095128602741e181a681830cac0f184d8812b00ec27984ef013221b406288bb012a044c02b8118812b025404e809b04f224dc04c826b11e6031445d819f0182113207dc1db03d20784494893502fe074a060c03b09de13d404d886d03b607844f78934817b22ec013806b033e02bc2ab406f8a9216e40b981ae8077031405f88f300de22ec01d8095013a026c13c8937033e24bc2a0854d03d6056201dc0bf117623cc0cf81d1064601bc05f88f3019a2504193893f065624ec4e08095013a026c13c8937033e16d405e83810076048205ec323017e23cc066894100de0c9c49f83b9033e21b41ae8945151e13da037c09d10da02f4037893d15660bb4114899280df026404d809d019a25044a1826b11e6031445d8027019624dc0cf817d127e03ec1c0806f128a081c4cc8941065624ec49b81db03d2078449489350096030207dc17d127e026404d809d019a250413588f3018a22ec065893706b603ec0ed81e903c224a449a88d9145625142408207099a161425c85b681f7026404d809d04d623cc06288bb033e03ec0ac417d819a250406589370132026c04e826b11e6031445d835b033e0a94193817d08b2153c2a5859f0b4e2494210830a82fb03344a08327033e026c0ed81e903c224a449a8a2b09020c340e885aa817b250c05e893d017e23cc06280d9036a24fa06cc0c51176009c0be80cd12820d6c0cf859300df032c49b80c5117601ac02a80cd12820d6c0cf80af013a0264191832b034624ec49a82ab04020c6c240806f0b0226c42c185430ab215744b18145122e044c460892680df07841008055039a29540ba89290586074403781450292249c06c891683470c8c1958315055624ea0bec94503ae01ac02a80cd12820d6c0cf80af040e0d742da85b10a86173c03680c50292249c45d891712c6044c47440c188ba05f205ec0cd1282250c0e481c7127e0ac40d188f3017a030445d8937040e08040d68945126a16d418a8543067a073a0d1c9430392068c0e3893f03ae067c0d685b503a3150c49741c7819a25041ad81c70b6615340e841d7819624da0e8c0cd128202fc47984d907fa24ea0e7c02d1275071e0cf80cd128202bc1c18327064a23cc49d80c1126e081c0e341c9835202fc47941ad833e03344a0835d11d625120d4c0cd1282250c1ad819f015e027403581a9122e01440a485cf0b620e0c19581ac835303344a0894306b6067c057809d0136025406281a9117624dc01380630b26152419585b912760d740e3caa7128906d645d8027019a25041ad819f119906be4c7893e834f27a449e419f833e02740d381ad93d224ea0d3c0cd12820bfc0d1c0c51175067e06680c5030106760be893481070844041419984e60ba429541958f5e0a1400c87628327258412a8920832310044ba4121824200643a2418f831e006439d418f850a1e220c6c60d025e13f424783a7135e011419d418380aa01c41af855a82fb05f400c81a680df02cc037417386ae0c94110415f8b4e0ad209fc333066904f60a881530c21049e101843d02d104961b4836712b503c6287851881db27dc5138528814713b4051408981da18c43934015835a005426086930a362a2c1bc808881db0a0c1428734814713c427a825a811306b428980150d261304251898f0452028a043c0870dae0a1c3934087851a1baa03bc98f06a20d4a00ec00d0039016e03b860a8083021c01080fd0942016c0208019051e0a14092405b81e2008400c845500160f7c369404189fa016c4bf8263115e022403c831301da06442298040810f) (q (ReplayFast.packedGroup 6 0x249c0a08039126e00ec45d8029016e0bec1e08061017a14fa01dc13b13a600f201cc13b008a07cc26d897f07210006191800312160344008893f127a0a9402a80710036009c193832511e624ec0c28135124e050401c80bb126e07b40f8893512520f0400081790a6d00e60a080031216034449e8011127e00e42b6856f0aea060c09581ff07ea250c0a9826b06fa25141038209126e07b449a40398282000c485893d00360f0446e403386da00cc3e389ec80670d2c5638a40805f137426a80ca80570b1c00fc455001500560e189368023000c01988f3002200e4017801512760cf40154015805e0ac41b9803b124e007c4a181450006242c069803311e6006c01b83b10b9a157c2b485730b32163409583f306320c84191833712820bf421a82cb07e2010400a8a44805f007c4a1893d077a0044001890b0076249c069801b010224ec02689410206063a008c01f128600ec493803311e60c1c013886d1176004402580b7128224dc1b58337005e24f409d809109b60e5a00fc01f006623cc1a0833f0129007e1ba8003121600ec49380d3006623cc00d802700be24ec00f808d0b0e004c45d85cd08120c642af808f07e627c200fc05f12760ee41ba8003121600ec49380d3006623cc00d886d0b9a157c2b9813b00da0c7400f82b907e604ac047814102860eec48b893911760964084406d90da28d202fc03311e6009c4368185067228d44e0403b806600ea025c8bb0172004201dc13511e500ce03c80031216006c02588bb0162263c49e82fb12c600ec49384090066001c079893a8077012c183803b128610044c580068097263c001804b12760134003404b927a013c48b83c10006242c068801b009601f40038943153e26141b384d51289013e013814f023e0262025c92d132a247201dc8bb01620042017c02710da0cdc4c082b106e62a241c98abb03e9004649f8003121622ec014804f003600444a08303086a0d6c03086090a7e15142cd85bb007600bc49d891d00de24f201dc5c70b360d6c21a893f00360dcc1bb893d128a0ef4173846311920fbc25b851708460a9c03683f8805f00444a0843511760c0c1ad801b0006242c01480610a9216e41c183230a8a16ec54d8a3d05aa263c49e80f9077a0fba008c02706d600441c9886d027d0046001890b117600a400d805f0a7e166c008893b123a0272008c011004e236a008c8bb002224a400d8027099613741c684d5126e251405b8207137e151c29d89ad044623cc0ed8184802311740258003005e0b544fd8011082603ac1db402f90da04c2003c07b126e00bc45d803b000e012c00d845d00fe11340ed81e1033901fe45d8303128101ee0dd8007800e00be001890b00fe034448b803b004e047c0524007800e22ec00d81d4800f03dc45d8003121601fc068891701a6249c0aa80070076250405a802f00f6006c01381a1041a017c29f85410b36153452f893f01f60dcc1ba893d12860ef4464407f9282000c485802f0036036c081807f117603944b1407f81b6263c03f402b855600ac4c0407f928200ec06d81030006242c017801b127a01fc191810501ce157c2b485730b1a02844a183bd086a0fb2050c2ab0006242c0c889e30ff2249c1f98a990286028449c410581b600ec155807f064600fc0bd407f928224f41ac80db020602d4001890b005e006c03f854f0aaa158c2dc80e707060f140c7410385ee263c49e40db8076250405a8003121600bc00d893f064e01fc2a785550ac616e407380db1176040c17b83d9127a0e1c0e18aa7126e13344a241038076006c001890b005e250449f832701b622ec01f83af016a01fc2aa85b906ae01ec1c183c5141e24f415482db05ae12a453940db8606036a072c0e5089900ee4a0893b05fa250449d801b0006242c26c854f0ac602d41d885cd000e00ea07dc027131e060426e88da81ef22ec494801b0cda24da019c0031216034c29f85410ae615340958027028a050c4a1893906ea0a04107803281cb15044d2828d01c90136155803f009903ce1f9897c813b231c49e40918006242c069836500360ef420783f312fa24ec040c91d00fb16742e64057855200141bc894301520bac4a088bb10da0c0c0c783bf122e11b4234816700ad01ae46b89c302e5000e0018080806724d403e89368007000c019893b012204cc0b0816d124e027400d814100d610ec4a1829f0ada15d44fa83f307ea25f449f406b917602c4027806b128203dc079835906ae06bc49e40f7928222ec058801b0a9614fc52f8963127e263c0c040f38282006c2b585730b9e269c09481ff0522094414d8938819725141038936806700cc05880ca8067027407983c1127a04cc493809102da00cc00d80f700fe152c2b9812902ce006417740f7865206ba079c091006603dc2d0855101e6136403f893d12820c8c194893f0e4a26041b68091004e21b4448839481ef006c2b880d50266249a079c92b123a250421d894281b7258c0588a0481af132c26e84d5126e251410389ac817b166c2b582e3000e0412048c0f7003602444a080d7017a03cc35640d9877e036a05ec0bd127a03641548091128210d406dc9f31285036600188bb0122250405e893d1276047405f806f803601bc46b40d78606032e00188ba817b02444a082f7017a063a05fc435132e250a05ec3c1013b) (ReplayFast.packedGroup 6 0x267433140238a0a110c00185eb0cd5005623b86710a0a0b842218665057e0dfc54085d10bb2162c2de85a50a16119c182899d096a12dc3318015004617ba008c25f0021008e28481008037006c3de81770985006e00c8138802f009c3b08625002e1d7c23c87590036008200bc0170eb611dc012401780461d6401386250ec2005c010402795461892011c02308f61d82011c0230c0e1cca011c625004604443b040258c4a1d8400b802108e61d62011c025004608e43164025804a1d2407a80230c5a128c39f853d0b5a175c54082bf0882048a011c023002f005c31240238c4a03d40118759004e1d84239819b021a1d6a013c023004b11ec3ac40238c4a00843b087510046079c00483d50e7d008e3a88007078e1cfa00dc26501e9005e319822e800b00943d680f900321c8c002869b05122b0a002c0050f5a0fac3c64005800a00640118722800b001401287ac800b1e343d3801900361e6439187a7057e005c3d483430c7206ac002402595561e3434d83d50f41008e14681df0dcd006e3918021000b0a243bf4003812e29c4214840b003605ac0998405080e13b400180c70009006e0b7840b0046006c27c84d3129d006e0b6802300ba03f400d8429081610cc00c8195004a05440138227005613b42718403080a29144bb829b015608640b3813504fa0004092865113d611941ce83ff084e256447d8955057a0302013c027004900ae00c816d00ba03f4214840b044e13b42718403080a29145298a5112ee059c13e8135022a064c47f8712804f05440b68026804b008c53884290a5e12f425f8232804700942148611004500960a8816d004a009e10e829a804b10a43d5802388fe006e0b684290816006c2038403029a13b44e7401b82ce10a400d816d0a5e089c276840514a2248c0118025018a038c535831a804b05b4214801b0a5e089c27684050f56006413e8a51124603f40ca8a5308f2102c44e8a3b0cea1a9c34f86c903961b2a011c0ab02ad006e23c837700361324245809e8037102c51d8429120a13140b68244802b0dfc51282bf0b5e0cba009c28500230064004400f84822a4a004c009001a1a22004c00908f61a2a006c00f001a1a2a007c6950042184c117400d8a1619e4141899d0cf5002633e83d30d05001e00c812d0e99001611980038852089c10e852c80030004003893b00120c0445d40018006242c00488bb0052006c0328011127e0004003893b0546000c4858009117600a42a08591005500060078941000200340028013000e24ec008893f004e21b41918329006623ca007c011127e001c49d82a3001222ec00d80b905fe0c9400f8ab6801b001c49d800911760004008893f00360db41bc894112860bfc46b806b031e14fc210815e800f000c00488bb00022824175894100ae0c0c00388f308ee0632004c001001a0aa4013803f00d2047c48b80d90006242c0688011127e00244a0835700e2006c55381bf038625144948937040e02ec26680930afe05240a38935128624e41bc8280801b000c485893b006e004449f82a30012250419283b105fa0b142ca856500360034354811f122e03442e6400d9276004449f800912820bf4001890b006e0ec41bd83f3064a000450f83ad017e1f7a004c001141200041b68009122e053c08f89f8801324ec000836d10da06fc494800908b623ca004c003121603440288011127e0a8c01b8071001e0024299853b0ada0032007c011127e0a8c194800312160ec401b80150592034400d818901d2157c0078566802b000c48585970b1e003e29d856b001b24b44a180d713090006000804f117600ec001890b00520034008893f127a006c546400d804622ec000893d00060bec1de8943004a003c4de808502ce00343e58038801b003449e802f006a23cc4a08045002a24ea012c93d077a250c01188bb0002053c001886d004a059c08780a301e2293435e4025927a0bec000814f00722a4400080dd0006242c0148011127e24f4152805500e2006c3e5802f11e601cc09a8035124e250406980b9002a018449d853f055a14c40ba80248073261c0974035853206c2017c011127e24f4152835f0036009c003896306de262c29f828107e6149c2d38483061d008e0278001927a245c1e08917000215b44d2802f0006242c068801b037e24a401a82428003004449f893d122e0004152835f005e000c48580d100aa01c400d886d020e010c06a890704a2250c4938939037e24a401a8023061a16ac29a817502f224d40708a51042a0e6c14e8525052607bc4d74023804e01d40cb801110da120424180e10a4a008a017c917127a004449f80031216006c45d8029007200f40178924807b22ec01dc2fb127900e648b83c1127900560a98011127e0d7c00d88d7017214fc2a482e50b4e16e426b82b5070a12cc1f988991289000648b8011127e24f4000893b06520054479402f8b42168c2b885490e9e237200ac00312160344008893f06be006c09a892702820bcc1e085cd017a157a000c91700022504191893d004e00e4479803b117600f44a18149005e02cc00a403d8876232a017c03b11760f04001890b01a2004449f835f00aa01c400d802711ba024c2b781c3005e24dc1ca85e706e2251201dc011127e006c0574039922e00044a08323002224fc49e835f0006242c00d886d026a))) (q (q (ReplayFast.packedGroup 6 0x1e8a005c00d0ea9000e1d280068003002c555802d0052261c0008015003611f40e08023003e000c1b880210062030c1cc802480431c441ea8672800700b4011801f0006262c3d54015805a00d401180011546132c010838f0106006c20a8aab08f6009400a802707aa189a013caab1546142c09340158002006400a8008804b00b401280290a1600c40198073004e112a010c4cb005a00ac25887ab0856008c01080cd003d00ae265802d0046006c00f803b005500d6011801e806700cc01a803703ba0bec498403785f6252a01ac301006700d401981dd05e6231201ac8b703ba230a018c025006200d445b81e9112500d601981e905e62252019c2f3117100c618082fb126207a4480402d838a261a000c001005306f44c3401f8eba006a000c0010382261a000c50b00b6007c0fb8171000205a4013c42d006d000600d8aab00b6007c0b88987089609a40e2847713ee0004066875c803f105c00f402388ee086a00fc05b0a16112c216842b04d6026c0cc822d003e002c010c9870a1611dc0e2801b072a03b43ae400b930e09a413d80018032142c23d800b05aa0004007804501bd002e551850b027a273c21c800b130e2a8c0de81c10476142c09e89cf085605ac0cc815d038a006c1a68021111a0f54223803280432a8c0114015802a19ba000c001090d003e000800e803f000408a401d8002223a005c0010a41001e005800d0069000600e801b0002001c01384fb09fa220c4398207003e2204014887f05e621f401081bf05aa132c43183231352010a014c01f110200042718a2f08ea2614294401f80360bdc17e887f003e21f2010c001000e138c27c81b900710006000801d838a001a000c01b0002220400e84fb09f211fc23582f710fd00061b8800701920074013887309f613e400d8395037e00fc23f886310fe06e4230800100a60bcc021401d89aa2204010801d10fd0086553887d05fa006a00ec2f70035001e00e85f7003600a417d8303000e00841c688888053006c00384fb09f213f4014884905e6212c4c7860d069e003415e40298052001c27d84f909fa0b541c6860c8053006c00380270a36137c42782f705fa212c5538848803b001c00e847513ed008600d84fb09fa0b54394401d800e138c00e84d50a51007628e843f0bed001e00d8021003a001c27d84f90052213c41f802d109200c441e847f08c2014c41b83fb05ee212a018c029143500b6003802905fa213a014c00710f6001c181802905f62222014c4fb09fa0b54003801d10e2008428e851b05520fec31e89c910b621a42308052803f13f427d82d50a3a146c00f4021803a001c01384fb09f213f443c884310d62a54010853f0af2006c17f82f910ea21dc2748aa708fe218410589ca8043009c27d84fd09fe00b443a8031142a24bc031806710c22154014811310ba21cc010865901160122018c027005a21d428e84fb09fa146c17c82d510ee007e1fd8076803b011c2378007009606dc00f801a800f00c4020802709f613e400d847f08c20134421883d000e2124179884b06da11ac2378853107e2a14029857b106e16240618a89072a2134191836305022102003c83d004e210c00d851d09f613e427e851b05aa0d1c191801d03fa20dc00381e904ea0e2c1c781b30a9e058c2be80ad150a086441f404d8082006c028836d009e0104028836d13d2006c27d84f9008211fc230805108de0c0427e804d10de2a142bc853f137e00341f083d51039014600d805700a1012e0db88448063012c020801b00a2006c020802709f613f402b8843108e212c102805505e6212416a8331068e0c8c426883706be00c405981e90bf2052c4c2885080af006c01384fb09f213f428d830105f6221443b82d5068e0c8c0fe885903d203bc08981b280a320f417d8866809f0c044f48864809b009c421830110e9012e02384e308d614aa003c01b09fa001c0c5404789f613e423f4041837a010443e884509fa13a400d82fb10fd01064228301003500fe27d84f9019d009e01f801b0602009c28e851b008201dc1fd81c110f9010627d84fd05aa070443e801b004e11440e082ff1101009e0e0887f0382006c17c8881008213745528027056d010e43e834710ad009e0138041808213fc30e40418a3606ec0c3403f8382070c422402789c602a4013401f91020be443f401b83f6007c01f80f9003500fe3cb801904fd001e1ef8006807b180c296403b86e22752003c3e5000d00e627284fb152d00de2158198802305b400b400b955600dc0058010806f002c00c8aab0011002e5518019001618a4397400b930e09dc005828907aa1f3201ac7a500321d5a005c03501f2002a01ac1fb1001008652e8247008d004e009802080671df414280190e5900be00c85e880230a14008402b8056259c17d88de80570bcc18088e6804f083c1d1400d804e059c0064027801a059400c835505121f3a006c00d0d56009c0538413003228ec0b68296804f03e4362400d8032115401382890019009e35f845502da0b74005400d88920032012c9510e61004600c8011000a05b434a40118d320f34008402380321a52010c69f0032008c34e86150d2a08bc010402381f21a7a00ac01509f225ca00ac669002200541e38666802b004423e867308ee2a1c3388661046a005401185d1156a0aec47684ed0512) (ReplayFast.packedGroup 3 0x106c0088021000200b41da801f000601640024025838a00a200ec02b005100460128028801b007400c802e800b0044006400180020012018c13d000900be0088296805b142c002402b84f60012014c9870009009e10d8004804b09a40024015802200ba009c47b000900465518004801b273c01389bb1425002e23b8005800a0064005802502ca004c1e88019001a00640088285000b00940b68015000a05941e88012804f00f4509400b850a002a003c003000e0eda00dc3e10035008e1ec801a800f1034003402188fa006400680230041009600c800c804705b43a1816501fd00360068088804300340434015801a)) (q (ReplayFast.packedGroup 1 0x1400d8023003a000453740038006005400e800900020f7400b4005802a000e009800b001a00440168025004e000400c8003001e001c01880048007) (ReplayFast.packedGroup 0 0x190006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15262 : (runProg 6 (evenMask 217) (s15262,get4 s15262 0) p15262).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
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
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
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
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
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
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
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
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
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
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h44 h64 h78 h80 h84 h93 h100 h107 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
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
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u108 := (R u44 Z2242 44)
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
  have good : Claims4 f s15262 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5685 u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u7 Z1132 7),Z2336,Z3859⟩,⟨⟨Z270,(R Z6550 u28 28),Z270,Z270⟩,(R u30 Z1455 30),Z2719,Z4789⟩,⟨⟨Z512,Z7009,Z512,Z512⟩,(R u44 Z1833 44),(R u57 Z3020 57),(R Z5252 u100 100)⟩,⟨(R u65 Z849 65),Z2044,Z3521,(R Z5517 u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5777,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1203 u20 20),Z2402,(R Z4206 u100 100)⟩,⟨⟨(R u71 Z326 71),Z6741,(R u71 Z326 71),(R u71 Z326 71)⟩,(R u1 Z1663 1),(R u126 Z2806 126),Z4828⟩,⟨⟨(R u80 Z583 80),(R Z7256 u28 28),(R u80 Z583 80),(R u80 Z583 80)⟩,Z1923,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z5332 u93 93)⟩,⟨Z907,(R u57 Z2089 57),Z3647,(R (R Z5552 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5982,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1282 u93 93),Z2507,(R Z4472 u100 100)⟩,⟨⟨(R u71 Z363 71),Z6818,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1726,(R u127 Z2862 127),(R Z4870 u107 107)⟩,⟨⟨(R u7 Z716 7),(R Z7592 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1960,Z3352,(R Z5357 u100 100)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R u44 Z2198 44),Z3735,(R Z5594 u100 100)⟩⟩,⟨⟨⟨Z163,Z6358,Z163,Z163⟩,(R u84 Z1422 84),Z2613,Z4769⟩,⟨⟨(R u65 Z431 65),Z6863,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1773,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5223 u93 93) u100 100)⟩,⟨⟨(R u80 (R u78 Z788 78) 80),(R Z7767 u28 28),(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,(R u7 Z1992 7),Z3413,Z5401⟩,⟨Z1079,(R u44 Z2257 44),Z3805,(R Z5657 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5693 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u7 Z1145 7),(R Z2346 u125 125),Z3866⟩,⟨⟨(R u78 Z291 78),Z6634,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u62 (R u30 Z1513 30) 62),(R (R Z2744 u54 54) u61 61),Z4793⟩,⟨⟨Z540,(R Z7043 u28 28),Z540,Z540⟩,Z1879,(R u57 Z3034 57),(R Z5268 u107 107)⟩,⟨Z873,Z2055,Z3550,(R (R (R Z5523 u93 93) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5800 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z1220 84),(R u127 Z2430 127),Z4238⟩,⟨⟨(R u71 Z331 71),(R Z6754 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u65 Z1689 65),(R u126 Z2815 126),(R Z4839 u100 100)⟩,⟨⟨(R Z620 u14 14),(R Z7491 u28 28),(R Z620 u14 14),(R Z620 u14 14)⟩,Z1931,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z5340 u100 100)⟩,⟨(R Z940 u20 20),(R u121 Z2119 121),Z3663,(R Z5567 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5998,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1336 u94 94),(R u121 Z2538 121),(R Z4486 u100 100)⟩,⟨⟨(R u71 Z367 71),Z6831,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1737,Z2874,Z4899⟩,⟨⟨(R u7 Z723 7),(R Z7651 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1965,Z3359,Z5366⟩,⟨Z1023,(R u44 Z2245 44),Z3752,Z5610⟩⟩,⟨⟨⟨(R Z189 u100 100),Z6382,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u84 Z1429 84),(R u116 Z2642 116),(R Z4775 u107 107)⟩,⟨⟨Z464,Z6875,Z464,Z464⟩,(R (R Z1813 u100 100) u107 107),(R u121 Z2953 121),(R Z5231 u93 93)⟩,⟨⟨(R u80 (R u78 Z798 78) 80),Z7824,(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,(R u7 Z1997 7),Z3420,(R Z5424 u93 93)⟩,⟨Z1088,(R u44 Z2261 44),Z3826,(R Z5664 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5703 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1165 71),(R u126 (R u78 Z2384 78) 126),Z3982⟩,⟨⟨(R u7 Z314 7),Z6720,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1564,Z2757,Z4803⟩,⟨⟨(R Z545 u107 107),Z7203,(R Z545 u107 107),(R Z545 u107 107)⟩,Z1903,(R u127 (R u121 Z3055 121) 127),(R Z5282 u107 107)⟩,⟨(R u84 Z891 84),(R Z2077 u100 100),Z3633,(R (R Z5527 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5841,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1232,(R Z2449 u107 107),(R Z4278 u107 107)⟩,⟨⟨(R u7 Z335 7),Z6772,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u65 Z1698 65),Z2825,(R Z4845 u100 100)⟩,⟨⟨(R Z651 u93 93),Z7539,(R Z651 u93 93),(R Z651 u93 93)⟩,Z1951,Z3317,Z5345⟩,⟨(R u84 Z997 84),(R u44 Z2151 44),Z3689,(R Z5582 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6018,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1341,(R u121 Z2550 121),Z4562⟩,⟨⟨(R u1 Z389 1),(R Z6841 u28 28),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1756,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z5196 u100 100)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z7705,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,Z1974,Z3376,(R Z5383 u107 107)⟩,⟨Z1056,(R u44 Z2249 44),Z3775,(R Z5621 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6430,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u84 Z1435 84),Z2665,Z4779⟩,⟨⟨(R u78 Z478 78),Z6910,(R u78 Z478 78),(R u78 Z478 78)⟩,Z1819,(R u121 Z2961 121),Z5240⟩,⟨(R u80 Z804 80),(R u71 Z2013 71),Z3427,(R Z5443 u100 100)⟩,⟨Z1114,(R u44 Z2268 44),Z3830,(R Z5668 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5754 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1172 71),(R u126 Z2391 126),(R Z4014 u107 107)⟩,⟨⟨(R u71 Z320 71),Z6730,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u127 Z1597 127),(R Z2770 u125 125),(R (R Z4817 u93 93) u107 107)⟩,⟨⟨(R u44 Z555 44),Z7220,(R u44 Z555 44),(R u44 Z555 44)⟩,Z1919,(R (R Z3120 u108 108) u128 128),(R Z5315 u100 100)⟩,⟨(R u84 Z901 84),(R Z2081 u100 100),Z3641,(R Z5535 u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5958,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u57 Z1248 57),(R u80 Z2484 80),(R Z4396 u93 93)⟩,⟨⟨(R u7 Z341 7),Z6799,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u65 Z1704 65),(R Z2849 u63 63),Z4861⟩,⟨⟨(R u80 (R u78 Z691 78) 80),(R Z7588 u28 28),(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,Z1955,Z3325,(R Z5353 u100 100)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z2187,Z3696,(R Z5590 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6074,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1386,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4610 u107 107)⟩,⟨⟨(R u65 Z424 65),Z6856,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1761 u100 100),(R u116 Z2916 116),(R Z5208 u93 93)⟩,⟨⟨(R u71 Z746 71),(R Z7749 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u7 Z1984 7),Z3384,Z5397⟩,⟨(R Z1075 u93 93),(R u44 Z2253 44),Z3782,Z5648⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6514,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1439,(R u116 (R u84 Z2705 84) 116),(R Z4785 u93 93)⟩,⟨⟨(R u78 Z485 78),Z6985,(R u78 Z485 78),(R u78 Z485 78)⟩,Z1825,(R u126 (R u121 Z2992 121) 126),(R Z5248 u100 100)⟩,⟨(R u1 Z817 1),(R u71 Z2021 71),Z3498,(R (R Z5509 u93 93) u100 100)⟩,⟨(R Z1124 u94 94),(R (R Z2320 u46 46) u61 61),Z3839,(R (R Z5673 u100 100) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5687 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u7 Z1135 7),(R Z2342 u125 125),Z3860⟩,⟨⟨(R u78 Z287 78),(R Z6566 u28 28),(R u78 Z287 78),(R u78 Z287 78)⟩,(R u62 (R u30 Z1504 30) 62),Z2735,(R Z4790 u107 107)⟩,⟨⟨Z514,Z7016,Z514,Z514⟩,(R u44 Z1836 44),(R u57 Z3022 57),(R Z5254 u100 100)⟩,⟨(R u65 Z854 65),Z2052,Z3524,(R Z5519 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5786,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1205 u20 20),(R Z2422 u63 63),Z4214⟩,⟨⟨(R u71 Z327 71),Z6743,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u1 Z1666 1),(R u126 Z2807 126),(R Z4829 u107 107)⟩,⟨⟨(R u80 Z584 80),Z7265,(R u80 Z584 80),(R u80 Z584 80)⟩,Z1924,(R u127 Z3254 127),(R Z5333 u93 93)⟩,⟨Z908,(R u57 Z2095 57),Z3651,(R (R Z5557 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5986,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u30 Z1305 30),(R u57 Z2509 57),(R Z4474 u100 100)⟩,⟨⟨(R u71 Z364 71),Z6821,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1729,(R u127 Z2865 127),(R Z4874 u107 107)⟩,⟨⟨(R u7 Z719 7),(R Z7594 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1961,Z3353,(R Z5359 u100 100)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z2207,Z3738,(R Z5595 u100 100)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z6362 u28 28),(R Z164 u20 20),(R Z164 u20 20)⟩,Z1423,Z2630,Z4771⟩,⟨⟨Z440,Z6864,Z440,Z440⟩,Z1787,(R u121 Z2949 121),(R Z5225 u93 93)⟩,⟨⟨(R u80 Z791 80),Z7798,(R u80 Z791 80),(R u80 Z791 80)⟩,(R u7 Z1993 7),Z3415,Z5410⟩,⟨(R u30 Z1081 30),(R u44 Z2258 44),Z3806,(R Z5659 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5694 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u7 Z1148 7),(R u126 Z2377 126),Z3868⟩,⟨⟨(R u78 Z293 78),Z6642,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u62 (R u30 Z1515 30) 62),Z2748,Z4797⟩,⟨⟨(R Z541 u107 107),(R Z7097 u28 28),(R Z541 u107 107),(R Z541 u107 107)⟩,Z1893,(R u127 (R u121 Z3045 121) 127),Z5270⟩,⟨Z882,Z2058,Z3572,(R (R Z5524 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5805 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z1221 84),(R u127 Z2435 127),(R Z4260 u93 93)⟩,⟨⟨(R u71 Z332 71),Z6756,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u65 Z1692 65),(R u126 Z2816 126),(R (R Z4840 u100 100) u107 107)⟩,⟨⟨(R Z621 u14 14),Z7494,(R Z621 u14 14),(R Z621 u14 14)⟩,Z1937,(R (R u127 (R Z3259 u125 125) 127) u128 128),Z5342⟩,⟨(R u84 Z947 84),(R u121 Z2126 121),Z3665,(R Z5568 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6002,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1337 u94 94),(R u121 Z2541 121),(R Z4492 u100 100)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z6832,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,Z1738,Z2878,Z4901⟩,⟨⟨(R u7 Z725 7),Z7660,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1966,Z3372,(R Z5373 u107 107)⟩,⟨Z1032,(R u44 Z2246 44),Z3753,Z5615⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6406,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u84 Z1431 84),(R u116 Z2645 116),Z4776⟩,⟨⟨(R u78 Z472 78),Z6903,(R u78 Z472 78),(R u78 Z472 78)⟩,(R (R Z1815 u100 100) u107 107),(R u121 Z2955 121),(R Z5233 u93 93)⟩,⟨(R u80 (R u78 Z799 78) 80),(R u71 Z2007 71),Z3422,(R Z5431 u100 100)⟩,⟨(R u30 Z1090 30),(R u44 Z2262 44),Z3827,(R Z5665 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5715,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1167 71),(R u126 Z2386 126),Z3988⟩,⟨⟨(R u7 Z317 7),Z6723,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u127 Z1586 127),Z2761,(R Z4804 u107 107)⟩,⟨⟨Z546,Z7204,Z546,Z546⟩,Z1905,(R u127 (R u121 Z3057 121) 127),(R Z5283 u107 107)⟩,⟨(R u84 Z892 84),(R Z2078 u100 100),Z3635,(R (R Z5528 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5855,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1235,Z2454,Z4288⟩,⟨⟨(R u7 Z337 7),Z6794,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u65 Z1700 65),Z2826,(R Z4847 u100 100)⟩,⟨⟨(R u80 (R u78 Z679 78) 80),Z7547,(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,Z1952,Z3319,Z5348⟩,⟨(R u116 (R u84 Z1000 84) 116),Z2180,Z3690,(R Z5587 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6026,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1358,(R u121 Z2551 121),Z4578⟩,⟨⟨(R u1 Z392 1),(R Z6843 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1758,(R u116 Z2905 116),Z5198⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z7713,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,Z1975,Z3378,(R Z5386 u107 107)⟩,⟨(R Z1070 u93 93),(R u44 Z2250 44),Z3776,(R Z5623 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z6494 u28 28),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1436,(R u116 (R u84 Z2696 84) 116),Z4781⟩,⟨⟨(R u78 Z479 78),(R Z6961 u28 28),(R u78 Z479 78),(R u78 Z479 78)⟩,(R u44 Z1820 44),(R u121 Z2962 121),Z5243⟩,⟨(R u80 Z809 80),(R u71 Z2016 71),Z3441,(R Z5444 u100 100)⟩,⟨Z1118,Z2295,Z3833,(R Z5669 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5757 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u71 Z1174 71),(R u126 (R u78 Z2393 78) 126),Z4022⟩,⟨⟨(R u71 Z321 71),Z6731,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1600 u93 93),(R Z2771 u125 125),(R Z4819 u93 93)⟩,⟨⟨(R u44 Z561 44),Z7227,(R u44 Z561 44),(R u44 Z561 44)⟩,Z1920,(R u126 Z3204 126),(R Z5327 u93 93)⟩,⟨(R u84 Z903 84),(R Z2082 u100 100),Z3642,(R (R Z5542 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5962,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u121 Z1265 121),(R u80 Z2489 80),(R Z4422 u100 100)⟩,⟨⟨(R u7 Z344 7),(R Z6808 u28 28),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1712,(R u127 Z2853 127),Z4864⟩,⟨⟨(R u80 (R u78 Z693 78) 80),(R Z7589 u28 28),(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,Z1956,Z3326,(R (R Z5354 u100 100) u107 107)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z2188 u108 108),Z3729,(R Z5591 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6082,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1389,(R u116 Z2598 116),(R Z4614 u107 107)⟩,⟨⟨(R u65 Z427 65),Z6858,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1762 u100 100),Z2920,Z5209⟩,⟨⟨(R u71 Z748 71),(R Z7751 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u7 Z1986 7),Z3385,Z5398⟩,⟨Z1076,(R u44 Z2254 44),Z3784,(R Z5653 u100 100)⟩⟩,⟨⟨⟨Z247,Z6530,Z247,Z247⟩,(R u84 Z1440 84),(R u116 (R u84 Z2707 84) 116),Z4786⟩,⟨⟨Z486,(R Z6994 u28 28),Z486,Z486⟩,(R u44 Z1827 44),(R u126 (R u121 Z2996 121) 126),(R (R Z5249 u100 100) u107 107)⟩,⟨(R u1 Z823 1),(R u71 Z2022 71),Z3500,(R Z5511 u93 93)⟩,⟨(R Z1127 u94 94),Z2323,Z3840,(R (R Z5674 u100 100) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5689 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u7 Z1137 7),(R Z2344 u125 125),Z3861⟩,⟨⟨Z289,Z6602,Z289,Z289⟩,(R u62 (R u30 Z1507 30) 62),(R (R Z2740 u54 54) u61 61),Z4791⟩,⟨⟨Z515,Z7017,Z515,Z515⟩,(R Z1841 u52 52),(R u57 Z3032 57),(R Z5255 u100 100)⟩,⟨(R u65 Z856 65),Z2053,Z3546,(R (R Z5521 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5794 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u84 Z1209 84),Z2423,(R Z4218 u107 107)⟩,⟨⟨(R u71 Z328 71),Z6745,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u1 Z1672 1),(R u126 Z2812 126),Z4834⟩,⟨⟨(R Z596 u108 108),Z7273,(R Z596 u108 108),(R Z596 u108 108)⟩,Z1925,(R u127 Z3256 127),(R Z5336 u93 93)⟩,⟨Z910,(R u121 Z2115 121),Z3658,(R Z5564 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5990 u28 28),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1322,(R u57 Z2512 57),(R Z4476 u100 100)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z6822,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,Z1734,(R u127 Z2866 127),Z4883⟩,⟨⟨(R u7 Z720 7),(R Z7596 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1962,Z3355,(R Z5360 u100 100)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R u44 Z2243 44),Z3739,(R Z5596 u100 100)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z6370,(R Z165 u20 20),(R Z165 u20 20)⟩,(R u84 Z1425 84),Z2632,Z4773⟩,⟨⟨(R Z461 u14 14),Z6866,(R Z461 u14 14),(R Z461 u14 14)⟩,Z1788,(R u121 Z2951 121),(R (R Z5226 u93 93) u107 107)⟩,⟨⟨(R u80 (R u78 Z796 78) 80),Z7800,(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,(R u7 Z1995 7),Z3417,(R Z5418 u93 93)⟩,⟨Z1082,(R u44 Z2259 44),Z3823,(R Z5661 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5695 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u71 Z1158 71),(R u126 Z2380 126),Z3875⟩,⟨⟨Z296,Z6717,Z296,Z296⟩,(R u62 (R u30 Z1518 30) 62),Z2749,Z4800⟩,⟨⟨(R Z543 u107 107),Z7153,(R Z543 u107 107),(R Z543 u107 107)⟩,Z1894,(R u121 Z3046 121),Z5275⟩,⟨(R Z885 u20 20),Z2070,Z3613,(R (R Z5525 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5814 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1222,(R u127 Z2437 127),(R Z4266 u100 100)⟩,⟨⟨(R u71 Z333 71),Z6757,(R u71 Z333 71),(R u71 Z333 71)⟩,(R u65 Z1694 65),(R u126 Z2818 126),(R Z4842 u100 100)⟩,⟨⟨(R u78 Z629 78),Z7505,(R u78 Z629 78),(R u78 Z629 78)⟩,(R (R Z1945 u46 46) u54 54),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z5343 u107 107)⟩,⟨(R u84 Z952 84),(R u121 Z2128 121),Z3675,(R Z5570 u93 93)⟩⟩,⟨⟨⟨Z88,Z6006,Z88,Z88⟩,(R Z1339 u94 94),(R u121 Z2542 121),(R Z4506 u100 100)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z6834,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,Z1743,Z2888,(R Z5194 u93 93)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z7692 u28 28),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,Z1969,Z3373,Z5375⟩,⟨Z1046,(R u44 Z2247 44),Z3756,(R Z5617 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6410 u28 28),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1433,(R u116 Z2647 116),Z4777⟩,⟨⟨(R u78 Z473 78),Z6905,(R u78 Z473 78),(R u78 Z473 78)⟩,(R (R Z1816 u100 100) u107 107),(R u121 Z2956 121),(R Z5235 u100 100)⟩,⟨(R u80 (R u78 Z800 78) 80),(R u71 Z2010 71),Z3424,(R Z5434 u107 107)⟩,⟨Z1105,(R u44 Z2264 44),Z3828,(R Z5666 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5723 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1169 71),(R u126 Z2388 126),(R Z3996 u93 93)⟩,⟨⟨(R u71 Z318 71),Z6724,(R u71 Z318 71),(R u71 Z318 71)⟩,(R u127 Z1588 127),(R Z2766 u125 125),(R Z4813 u93 93)⟩,⟨⟨Z548,Z7208,Z548,Z548⟩,Z1911,Z3071,Z5296⟩,⟨Z895,(R Z2079 u100 100),Z3637,(R (R Z5529 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5858,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u57 Z1239 57),(R u44 Z2459 44),(R (R Z4374 u93 93) u100 100)⟩,⟨⟨(R u7 Z338 7),Z6795,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u65 Z1701 65),Z2831,Z4857⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R Z7568 u28 28),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,Z1953,Z3321,Z5350⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z2183 u108 108),Z3691,(R Z5588 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6058,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1364 u28 28),Z2560,Z4582⟩,⟨⟨(R u1 Z398 1),(R Z6845 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1759 u100 100),(R u116 Z2910 116),Z5201⟩,⟨⟨(R u71 Z742 71),(R Z7741 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1976,Z3380,(R Z5388 u107 107)⟩,⟨Z1072,(R u44 Z2251 44),Z3778,Z5634⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6502,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u84 Z1437 84),(R u116 (R u84 Z2699 84) 116),Z4782⟩,⟨⟨(R u78 Z483 78),Z6964,(R u78 Z483 78),(R u78 Z483 78)⟩,Z1822,(R u121 Z2963 121),Z5245⟩,⟨Z811,(R u71 Z2018 71),Z3443,(R Z5448 u100 100)⟩,⟨Z1121,Z2310,Z3835,(R Z5670 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5759 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u71 Z1175 71),(R u126 (R u78 Z2394 78) 126),Z4192⟩,⟨⟨(R u71 Z322 71),(R Z6738 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u80 Z1640 80),(R u126 Z2800 126),(R Z4820 u93 93)⟩,⟨⟨(R u80 Z573 80),(R Z7250 u28 28),(R u80 Z573 80),(R u80 Z573 80)⟩,Z1921,(R u126 Z3205 126),(R (R Z5328 u93 93) u100 100)⟩,⟨(R u84 Z904 84),Z2083,Z3644,(R Z5544 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5974,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u121 Z1270 121),(R u80 Z2495 80),Z4430⟩,⟨⟨(R u71 Z361 71),Z6811,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1723,(R u127 Z2859 127),Z4866⟩,⟨⟨(R u78 Z696 78),(R Z7590 u28 28),(R u78 Z696 78),(R u78 Z696 78)⟩,Z1957,Z3335,(R Z5355 u100 100)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R u44 Z2194 44),Z3732,(R Z5592 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6126,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1391,(R u116 Z2602 116),Z4666⟩,⟨⟨(R u65 Z428 65),Z6860,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1763,(R u116 Z2923 116),(R Z5210 u100 100)⟩,⟨⟨(R u71 Z749 71),(R Z7753 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u7 Z1987 7),Z3388,Z5399⟩,⟨Z1077,(R u44 Z2255 44),Z3801,(R Z5655 u100 100)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z6538 u28 28),(R Z268 u14 14),(R Z268 u14 14)⟩,Z1443,(R u116 (R u84 Z2710 84) 116),(R Z4787 u100 100)⟩,⟨⟨Z490,(R Z6996 u28 28),Z490,Z490⟩,(R u44 Z1829 44),(R u126 (R u121 Z2997 121) 126),(R Z5250 u100 100)⟩,⟨(R u65 Z843 65),(R u71 Z2023 71),Z3501,(R (R Z5512 u93 93) u107 107)⟩,⟨(R Z1128 u94 94),Z2332,Z3854,(R (R Z5678 u100 100) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5691 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1139 7),(R Z2345 u125 125),Z3862⟩,⟨⟨(R u78 Z290 78),Z6610,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u62 (R u30 Z1509 30) 62),(R (R Z2741 u54 54) u61 61),Z4792⟩,⟨⟨Z517,Z7019,Z517,Z517⟩,Z1871,(R u57 Z3033 57),(R Z5256 u100 100)⟩,⟨Z864,Z2054,Z3547,(R (R Z5522 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5796 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u84 Z1219 84),Z2429,(R Z4220 u107 107)⟩,⟨⟨(R u71 Z329 71),Z6747,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u1 Z1674 1),(R u126 Z2813 126),Z4836⟩,⟨⟨Z599,(R Z7322 u28 28),Z599,Z599⟩,Z1928,(R u127 Z3257 127),(R Z5338 u93 93)⟩,⟨Z915,(R u121 Z2117 121),Z3661,(R Z5566 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5994,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1328,(R u57 Z2518 57),(R (R Z4478 u100 100) u107 107)⟩,⟨⟨(R u71 Z366 71),Z6824,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1735,(R u127 Z2868 127),Z4887⟩,⟨⟨(R u7 Z722 7),Z7613,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1963,Z3357,(R Z5361 u100 100)⟩,⟨(R u84 Z1017 84),(R u44 Z2244 44),Z3750,(R Z5608 u107 107)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z6374,(R Z166 u20 20),(R Z166 u20 20)⟩,Z1426,(R Z2634 u52 52),Z4774⟩,⟨⟨(R Z462 u14 14),Z6868,(R Z462 u14 14),(R Z462 u14 14)⟩,Z1790,(R u121 Z2952 121),(R Z5228 u93 93)⟩,⟨⟨(R u80 (R u78 Z797 78) 80),Z7802,(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,(R u7 Z1996 7),Z3418,(R (R Z5419 u93 93) u100 100)⟩,⟨(R u30 Z1087 30),(R u44 Z2260 44),Z3824,(R (R Z5663 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5696 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1163 71),(R u126 Z2382 126),Z3881⟩,⟨⟨(R u7 Z304 7),Z6719,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1559,Z2751,(R Z4801 u100 100)⟩,⟨⟨(R Z544 u107 107),Z7155,(R Z544 u107 107),(R Z544 u107 107)⟩,Z1897,(R u121 Z3048 121),(R Z5278 u107 107)⟩,⟨(R Z887 u20 20),Z2071,Z3632,(R (R Z5526 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5826,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u84 Z1225 84),(R u127 Z2443 127),(R Z4268 u100 100)⟩,⟨⟨Z334,Z6759,Z334,Z334⟩,(R u65 Z1695 65),Z2821,(R Z4843 u100 100)⟩,⟨⟨(R u78 Z632 78),Z7532,(R u78 Z632 78),(R u78 Z632 78)⟩,(R (R Z1950 u46 46) u54 54),(R (R u127 (R Z3261 u125 125) 127) u128 128),Z5344⟩,⟨Z969,Z2136,Z3677,(R Z5579 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6010,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1340 u94 94),(R u121 Z2544 121),(R Z4554 u107 107)⟩,⟨⟨(R u71 Z370 71),(R Z6840 u28 28),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1746,(R (R (R Z2899 u52 52) u54 54) u64 64),Z5195⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z7696 u28 28),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,Z1971,Z3375,Z5380⟩,⟨Z1053,(R u44 Z2248 44),Z3763,(R Z5618 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6418,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u84 Z1434 84),(R u116 Z2649 116),Z4778⟩,⟨⟨Z476,Z6906,Z476,Z476⟩,(R Z1817 u107 107),(R u121 Z2957 121),Z5237⟩,⟨(R u80 Z803 80),(R u71 Z2012 71),Z3425,Z5436⟩,⟨Z1112,(R u44 Z2267 44),Z3829,(R Z5667 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5741,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1171 71),(R u126 (R u78 Z2390 78) 126),(R Z4002 u100 100)⟩,⟨⟨(R u71 Z319 71),Z6726,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u127 Z1589 127),(R Z2767 u125 125),(R (R Z4814 u93 93) u100 100)⟩,⟨⟨(R u44 Z550 44),(R Z7217 u28 28),(R u44 Z550 44),(R u44 Z550 44)⟩,Z1914,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z5313 u93 93)⟩,⟨Z899,Z2080,Z3639,(R (R Z5530 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5954,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u57 Z1242 57),Z2482,(R (R Z4376 u93 93) u100 100)⟩,⟨⟨(R u7 Z340 7),Z6798,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u65 Z1703 65),Z2832,(R Z4859 u107 107)⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R Z7578 u28 28),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,Z1954,Z3323,(R Z5352 u100 100)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z2185 u108 108),Z3694,(R (R Z5589 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z6062 u28 28),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1379,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4594 u107 107)⟩,⟨⟨(R u65 Z415 65),Z6849,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1760 u100 100),Z2914,Z5206⟩,⟨⟨(R u71 Z745 71),(R Z7743 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u7 Z1981 7),Z3382,Z5395⟩,⟨(R Z1074 u93 93),(R u44 Z2252 44),Z3780,Z5636⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6506,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u84 Z1438 84),(R u116 (R u84 Z2701 84) 116),Z4784⟩,⟨⟨(R u78 Z484 78),(R Z6982 u28 28),(R u78 Z484 78),(R u78 Z484 78)⟩,(R u44 Z1823 44),(R (R u121 Z2964 121) u125 125),(R Z5247 u100 100)⟩,⟨(R u1 Z814 1),(R u71 Z2019 71),Z3489,Z5489⟩,⟨(R Z1123 u94 94),(R (R Z2316 u46 46) u61 61),Z3837,(R (R Z5672 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5772,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1197,Z2401,(R Z4200 u93 93)⟩,⟨⟨(R u71 Z324 71),Z6740,(R u71 Z324 71),(R u71 Z324 71)⟩,(R (R Z1654 u94 94) u128 128),(R u126 Z2803 126),(R Z4824 u93 93)⟩,⟨⟨(R u80 Z577 80),(R Z7251 u28 28),(R u80 Z577 80),(R u80 Z577 80)⟩,Z1922,(R u126 Z3207 126),(R Z5330 u93 93)⟩,⟨(R u84 Z905 84),(R u57 Z2086 57),Z3645,(R Z5549 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5978,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u121 Z1271 121),(R (R Z2501 u108 108) u128 128),(R Z4434 u107 107)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z6817,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,Z1724,(R u127 Z2860 127),(R Z4869 u107 107)⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z7591 u28 28),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,Z1959,Z3351,(R Z5356 u100 100)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R u44 Z2196 44),Z3733,(R Z5593 u100 100)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z6206,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1421,Z2611,Z4768⟩,⟨⟨(R u65 Z430 65),Z6862,(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1764 u100 100),(R Z2928 u128 128),(R Z5222 u93 93)⟩,⟨⟨(R u71 Z751 71),(R Z7754 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u7 Z1990 7),Z3412,Z5400⟩,⟨(R u30 Z1078 30),(R u44 Z2256 44),Z3803,(R Z5656 u100 100)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z6542 u28 28),(R Z269 u14 14),(R Z269 u14 14)⟩,(R u30 Z1453 30),(R u116 (R Z2713 u100 100) 116),Z4788⟩,⟨⟨Z500,(R Z7000 u28 28),Z500,Z500⟩,Z1831,(R u126 (R u121 Z2998 121) 126),(R Z5251 u100 100)⟩,⟨(R u65 Z845 65),Z2042,Z3519,(R Z5514 u93 93)⟩,⟨Z1129,Z2334,Z3858,(R Z5681 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15262 ok15262)
