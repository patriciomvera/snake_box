import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s31781 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457383) (lf 155653) (lf 155653)) (node (lf 53330676293657) (lf 8043555121041219354652) (lf 53330676293657) (lf 53330676293657)) (node (lf 13356277955) (lf 8634103163766457532500) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 828753601236353050) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1400971) (lf 954848891969896476) (lf 1400971) (lf 1400971)) (node (lf 10847144907794593103878) (lf 7084360466799689891884) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5302214727) (lf 1103466580496564236) (lf 5302214727) (lf 5302214727)) (node (lf 140203773452463) (lf 999906881764573252) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12013756563) (lf 1116991672695062580) (lf 12013756563) (lf 12013756563)) (node (lf 12819226795) (lf 7822239241346715402292) (lf 12819226795) (lf 12819226795)) (node (lf 16577667271) (lf 7305586267904576503816) (lf 16577667271) (lf 16577667271)) (lf 136905775325369)) (node (node (lf 119307817394325) (lf 1117018061242564708) (lf 119307817394325) (lf 119307817394325)) (node (lf 101717107974297) (lf 8634031089679745056822) (lf 101717107974297) (lf 101717107974297)) (node (lf 9371954918371161129118) (lf 828755799320117260) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3391773))) (node (node (node (lf 1204363) (lf 3391859) (lf 1204363) (lf 1204363)) (node (lf 123708011454609) (lf 8855247889082935050268) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377182403) (lf 8486529214475047567450) (lf 125908377182403) (lf 125908377182403)) (node (lf 1630363545428901930) (lf 7674728328156437577760) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 6346382602072256233604) (lf 954857688062918700) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1515685) (lf 8855256905078282829868) (lf 1515685) (lf 1515685)) (node (lf 1712209) (lf 1103475377529241626) (lf 1712209) (lf 1712209)) (node (lf 16175194321) (lf 130857454469230) (lf 16175194321) (lf 16175194321))) (node (node (lf 99516071190675) (lf 1144014369970962486) (lf 99516071190675) (lf 99516071190675)) (node (lf 1581201) (lf 9371810779537410097204) (lf 1581201) (lf 1581201)) (node (lf 14564368537) (lf 1044925282630533128) (lf 14564368537) (lf 14564368537)) (lf 140204243271902)) (node (node (lf 120407194837147) (lf 8412417942723020161048) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622809) (lf 8855473083357955145782) (lf 16711622809) (lf 16711622809)) (node (lf 1859683) (lf 7231799298206673846292) (lf 1859683) (lf 1859683)) (lf 3391789))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (node (lf 15235063971) (lf 9150449837458353291292) (lf 15235063971) (lf 15235063971)) (node (lf 5436383241) (lf 9371972933313251541088) (lf 5436383241) (lf 5436383241)) (node (lf 1974509) (lf 7674728330355460833316) (lf 1974509) (lf 1974509))) (node (node (lf 1695903) (lf 1080958476085460999) (lf 1695903) (lf 1695903)) (node (lf 11611234467) (lf 8634031084182186917932) (lf 11611234467) (lf 11611234467)) (node (lf 1728595) (lf 16443441336) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 127557845958726) (lf 2023635) (lf 2023635))) (node (node (lf 7822230220957683957892) (lf 1080969471201902603) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466515) (lf 8412724202890844700724) (lf 1466515) (lf 1466515)) (node (lf 1558295504352788506) (lf 999900281473581064) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3383707)) (node (node (lf 86322065875085) (lf 8043591147639215128600) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356211759) (lf 8412697187890150195264) (lf 35738356211759) (lf 35738356211759)) (node (lf 1876069) (lf 8191237155624174780436) (lf 1876069) (lf 1876069)) (lf 3490121))) (node (node (node (lf 1122439) (lf 819738704125280280) (lf 1122439) (lf 1122439)) (node (lf 99517413499043) (lf 8855446047466539712540) (lf 99517413499043) (lf 99517413499043)) (node (lf 15906463941) (lf 9150639029324633423974) (lf 15906463941) (lf 15906463941)) (node (lf 69826438324303) (lf 1044942876830105638) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14026940553) (lf 981883680853491723) (lf 14026940553) (lf 14026940553)) (node (lf 130303739125901) (lf 9371954890327439704108) (lf 130303739125901) (lf 130303739125901)) (node (lf 186922681647172) (lf 134706148212846) (lf 186922681647172) (lf 186922681647172)) (lf 7986798647)) (node (node (lf 18143619768341) (lf 1053962166686400523) (lf 18143619768341) (lf 18143619768341)) (node (lf 30239992635415) (lf 9150639001836842729524) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101321435) (lf 972891877848776712) (lf 15101321435) (lf 15101321435)) (lf 3260687)) (node (node (lf 10805829787) (lf 8412670144302153367576) (lf 10805829787) (lf 10805829787)) (node (lf 17114325167) (lf 9150620994035402981440) (lf 17114325167) (lf 17114325167)) (node (lf 65428391780423) (lf 118759605059606) (lf 65428391780423) (lf 65428391780423)) (lf 3490139)))) (node (node (node (node (lf 286731) (lf 3457387) (lf 286731) (lf 286731)) (node (lf 88521357631641) (lf 8633850931400998748188) (lf 88521357631641) (lf 88521357631641)) (node (lf 13624729795) (lf 8634112170965712289876) (lf 13624729795) (lf 13624729795)) (node (lf 16175145191) (lf 972886381498515482) (lf 16175145191) (lf 16175145191))) (node (node (lf 9887580933094851559428) (lf 1008892084880637963) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15503515811) (lf 8412526040109193527340) (lf 15503515811) (lf 15503515811)) (node (lf 7449731143) (lf 134705744805900) (lf 7449731143) (lf 7449731143)) (node (lf 9372026984762365821102) (lf 936857586492899398) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 46730922074131) (lf 1144013270459334708) (lf 46730922074131) (lf 46730922074131)) (node (lf 1433773) (lf 8633895980591412068404) (lf 1433773) (lf 1433773)) (node (lf 14967005335) (lf 1044917586049024008) (lf 14967005335) (lf 14967005335)) (lf 1121531563521802424)) (node (node (lf 119307817394313) (lf 1117019160485757030) (lf 119307817394313) (lf 119307817394313)) (node (lf 136902151184567) (lf 8412697182392592056374) (lf 136902151184567) (lf 136902151184567)) (node (lf 193520556818464) (lf 936849886958714892) (lf 193520556818464) (lf 193520556818464)) (lf 3244321))) (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (node (lf 8265006124671624773776) (lf 8264961085922410414108) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125908377182341) (lf 9371972930014716657754) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407411962027) (lf 972886381901168672) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1187979) (lf 981879282806915083) (lf 1187979) (lf 1187979)) (node (lf 15637880997) (lf 8043645201829859950636) (lf 15637880997) (lf 15637880997)) (node (lf 7584096337) (lf 134702523744288) (lf 7584096337) (lf 7584096337)) (node (lf 1085498367919587536) (lf 8191246189211708604484) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 86321931657349) (lf 981890277923356679) (lf 86321931657349) (lf 86321931657349)) (node (lf 1080969475363537040) (lf 8486457135990288580660) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 136904298930389) (lf 7674593206973476683784) (lf 136904298930389) (lf 136904298930389)) (lf 1148553160883421374)) (node (node (lf 14698111123) (lf 6641602569237720039448) (lf 14698111123) (lf 14698111123)) (node (lf 12752142506) (lf 9371999931821271629878) (lf 12752142506) (lf 12752142506)) (node (lf 6778806307) (lf 828750302298767380) (lf 6778806307) (lf 6778806307)) (lf 3408183))) (node (node (node (lf 13221568645) (lf 83571943604235) (lf 13221568645) (lf 13221568645)) (node (lf 8338730055520019054755) (lf 8486457122796149047324) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12175256455500754599946) (lf 9371999954911015813216) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1941677) (lf 1071984265669754916) (lf 1941677) (lf 1941677))) (node (node (lf 1140957193) (lf 1116987274648551468) (lf 1140957193) (lf 1140957193)) (node (lf 15772016811) (lf 8265123224305089069100) (lf 15772016811) (lf 15772016811)) (node (lf 6107586627) (lf 1103490773510832196) (lf 6107586627) (lf 6107586627)) (node (lf 1728691) (lf 1071984268622544976) (lf 1728691) (lf 1728691))) (node (node (lf 30238650343447) (lf 1008922873824018516) (lf 30238650343447) (lf 30238650343447)) (node (lf 1387137825643986964) (lf 9150593965840568942644) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122060489244874) (lf 7305793433487435923464) (lf 122060489244874) (lf 122060489244874)) (lf 3260681)) (node (node (lf 86321998758028) (lf 8633886957998994522136) (lf 86321998758028) (lf 86321998758028)) (node (lf 69823216672799) (lf 9150566950839874437184) (lf 69823216672799) (lf 69823216672799)) (node (lf 195719848296484) (lf 127557845549076) (lf 195719848296484) (lf 195719848296484)) (lf 3342667))) (node (node (node (lf 1122313) (lf 1008889888475185176) (lf 1122313) (lf 1122313)) (node (lf 11611185285) (lf 8634103132980131954716) (lf 11611185285) (lf 11611185285)) (node (lf 14027366541) (lf 9150666053121420951658) (lf 14027366541) (lf 14027366541)) (node (lf 140203907735787) (lf 127557845696550) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1204243) (lf 1026919677798285323) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 9150611975841031946284) (lf 1433647) (lf 1433647)) (node (lf 119311307530389) (lf 7305541231908302716936) (lf 119311307530389) (lf 119311307530389)) (lf 16712130743)) (node (node (lf 1261025489527685140) (lf 1026943869403299936) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 11437512784544503578646) (lf 9372062981116543303732) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101321423) (lf 127557845450760) (lf 15101321423) (lf 15101321423)) (lf 3227925)) (node (node (lf 10671579287) (lf 9371927857734559154200) (lf 10671579287) (lf 10671579287)) (node (lf 1581121) (lf 9150666030031676768320) (lf 1581121) (lf 1581121)) (node (lf 13208400242012121219110) (lf 972885281718435862) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408225)))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (node (lf 123708011454623) (lf 6715425576528734748700) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235375299) (lf 9150639019429028773972) (lf 15235375299) (lf 15235375299)) (node (lf 16712016101) (lf 1044926383752790048) (lf 16712016101) (lf 16712016101))) (node (node (lf 9731940485) (lf 1053928081825431563) (lf 9731940485) (lf 9731940485)) (node (lf 1368229) (lf 9150395803058917769260) (lf 1368229) (lf 1368229)) (node (lf 14966989007) (lf 134704671129620) (lf 14966989007) (lf 14966989007)) (node (lf 202317723713616) (lf 1071965575314260038) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 46730922074117) (lf 981884783385329718) (lf 46730922074117) (lf 46730922074117)) (node (lf 1974447) (lf 7822284277342989189172) (lf 1974447) (lf 1974447)) (node (lf 1108007568621060294) (lf 828750301493461000) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 2089087)) (node (node (lf 7969822190145161576596) (lf 1080992560946429963) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106115288703129) (lf 9150566945342316298294) (lf 106115288703129) (lf 106115288703129)) (node (lf 123710025179297) (lf 1044942875085275148) (lf 123710025179297) (lf 123710025179297)) (lf 3162407))) (node (node (node (lf 872488965) (lf 3473785) (lf 872488965) (lf 872488965)) (node (lf 2617548835) (lf 8855256896282189807644) (lf 2617548835) (lf 2617548835)) (node (lf 6912860231) (lf 8855491117547673960538) (lf 6912860231) (lf 6912860231)) (node (lf 1071986469458493610) (lf 127557845647392) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1695889) (lf 1026915282100977708) (lf 1695889) (lf 1695889)) (node (lf 1908873) (lf 8633941012189639344172) (lf 1908873) (lf 1908873)) (node (lf 12396716473473078771728) (lf 134702523793446) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 811059) (lf 1044949475913236548) (lf 811059) (lf 811059))) (node (node (lf 117110136316053) (lf 1026926277217255488) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282405043) (lf 9371900851529957670964) (lf 12282405043) (lf 12282405043)) (node (lf 1794139) (lf 7305676339897124077576) (lf 1794139) (lf 1794139)) (lf 3252619)) (node (node (lf 18143888236557) (lf 8412490000317058220056) (lf 18143888236557) (lf 18143888236557)) (node (lf 104465551409306) (lf 8265096213702441074752) (lf 104465551409306) (lf 104465551409306)) (node (lf 15369789635) (lf 828753600833699860) (lf 15369789635) (lf 15369789635)) (lf 3440961))) (node (node (node (lf 11074183301) (lf 125353386082315) (lf 11074183301) (lf 11074183301)) (node (lf 55528894341157) (lf 9371900838335818137628) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698504387) (lf 9371981942711529554020) (lf 14698504387) (lf 14698504387)) (node (lf 62129856929871) (lf 891813892429758502) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5435957257) (lf 1144008872412823596) (lf 5435957257) (lf 5435957257)) (node (lf 3020251173) (lf 8855419034664868462636) (lf 3020251173) (lf 3020251173)) (node (lf 14295916739) (lf 134704671539270) (lf 14295916739) (lf 14295916739)) (lf 2007253)) (node (node (lf 10256632915856606773254) (lf 1053958868151468043) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1098979476296319140) (lf 8855464075059188760628) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 999919527894007962) (lf 8781532959386884407304) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195149)) (node (node (lf 2214846487) (lf 7084369463003828371480) (lf 2214846487) (lf 2214846487)) (node (lf 12953575599) (lf 9150593972437638709312) (lf 12953575599) (lf 12953575599)) (node (lf 130307766132933) (lf 7231844335302459260950) (lf 130307766132933) (lf 130307766132933)) (lf 3424597))) (node (node (node (lf 684626317392527492) (lf 1080947482513244184) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15369281669) (lf 9150620974244193681436) (lf 15369281669) (lf 15369281669)) (node (lf 114362766885004) (lf 1103463281693196296) (lf 114362766885004) (lf 114362766885004)) (node (lf 140203907735759) (lf 127555698245674) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3422740499) (lf 1053941275965161479) (lf 3422740499) (lf 3422740499)) (node (lf 4228243495) (lf 9150620983040286703660) (lf 4228243495) (lf 4228243495)) (node (lf 1098997070630109332) (lf 7305577260705321746440) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 2023655)) (node (node (lf 101715094462613) (lf 1080987064931844192) (lf 101715094462613) (lf 101715094462613)) (node (lf 7010591510958326464662) (lf 8412580088802280210486) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140202833862815) (lf 7231799293808627335180) (lf 140202833862815) (lf 140202833862815)) (lf 3277079)) (node (node (lf 14966579351) (lf 9150611964845915668504) (lf 14966579351) (lf 14966579351)) (node (lf 12953575585) (lf 8412697198885266473044) (lf 12953575585) (lf 12953575585)) (node (lf 127008828350631) (lf 7674737329858134196246) (lf 127008828350631) (lf 127008828350631)) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 1597573) (lf 1597573)) (node (lf 106113677893777) (lf 8264952078723155656732) (lf 106113677893777) (lf 106113677893777)) (node (lf 6778691653) (lf 9372062998708729348180) (lf 6778691653) (lf 6778691653)) (node (lf 61030076801067) (lf 118759605141536) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 95118293049477) (lf 810742500255236140) (lf 95118293049477) (lf 95118293049477)) (node (lf 1368201) (lf 8043600165833586163756) (lf 1368201) (lf 1368201)) (node (lf 16040714443) (lf 1103489670912180246) (lf 16040714443) (lf 16040714443)) (node (lf 132507192107217) (lf 999913478834339920) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 83418980732527781374738436) (lf 1035927976698888203) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1974445) (lf 8486367063997741006900) (lf 1974445) (lf 1974445)) (node (lf 1108007568620961942) (lf 972865489569316872) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 1720444884563509310)) (node (node (lf 10404098780955983101962) (lf 6346382606463792283672) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 136901614280857) (lf 8634103147273783115830) (lf 136901614280857) (lf 136901614280857)) (node (lf 123709958062240) (lf 1044949472155140108) (lf 123709958062240) (lf 123709958062240)) (lf 3309863))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (node (lf 3422871587) (lf 8412580074508629049372) (lf 3422871587) (lf 3422871587)) (node (lf 1035941177349128326) (lf 9372026973210245202010) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906726117) (lf 891813892295540772) (lf 15906726117) (lf 15906726117))) (node (node (lf 1302663) (lf 1035922479140667403) (lf 1302663) (lf 1302663)) (node (lf 58826892337187) (lf 8043735273822407524396) (lf 58826892337187) (lf 58826892337187)) (node (lf 15101206673) (lf 134702926594110) (lf 15101206673) (lf 15101206673)) (node (lf 2007267) (lf 1071984267817238596) (lf 2007267) (lf 2007267))) (node (node (lf 117110136283269) (lf 1035933474257109003) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499315) (lf 8634058110177997701172) (lf 1499315) (lf 1499315)) (node (lf 50033349713947) (lf 891813890416492552) (lf 50033349713947) (lf 50033349713947)) (lf 3350935)) (node (node (lf 2214830101) (lf 9371720692151699734552) (lf 2214830101) (lf 2214830101)) (node (lf 434221) (lf 8855392024062220468288) (lf 434221) (lf 434221)) (node (lf 15504007331) (lf 1071957876316946452) (lf 15504007331) (lf 15504007331)) (lf 3227975))) (node (node (node (lf 73735) (lf 136348502523915) (lf 73735) (lf 73735)) (node (lf 10773348927598900822020) (lf 8634058096983858167836) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8634058124478159274122) (lf 9150666049822886068324) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826572574799) (lf 999900283486847014) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1187981) (lf 864790088797028363) (lf 1187981) (lf 1187981)) (node (lf 11611234469) (lf 8486511174787770613804) (lf 11611234469) (lf 11611234469)) (node (lf 1728659) (lf 134705745363024) (lf 1728659) (lf 1728659)) (lf 8121147495)) (node (node (lf 12282159251) (lf 1144030862645379156) (lf 12282159251) (lf 12282159251)) (node (lf 1098979476296204436) (lf 8855473082258443518004) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 53332690034719) (lf 8191246156226359771144) (lf 53332690034719) (lf 53332690034719)) (lf 3326221)) (node (node (lf 4228112411) (lf 8412580072309605793816) (lf 4228112411) (lf 4228112411)) (node (lf 140200686117039) (lf 8855464081656258527296) (lf 140200686117039) (lf 140200686117039)) (node (lf 9003056068993060733092) (lf 7231871356900223533078) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3359067))) (node (node (node (lf 352267) (lf 810733698323546119) (lf 352267) (lf 352267)) (node (lf 125906229436549) (lf 9371999917527620468764) (lf 125906229436549) (lf 125906229436549)) (node (lf 5436465227) (lf 1103489669972656136) (lf 5436465227) (lf 5436465227)) (node (lf 131407411994799) (lf 127556101013566) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12013707411) (lf 1080962874132037639) (lf 12013707411) (lf 12013707411)) (node (lf 1433767) (lf 9150666019036560490540) (lf 1433767) (lf 1433767)) (node (lf 14564352151) (lf 5903633718300100444168) (lf 14564352151) (lf 14564352151)) (lf 25233924214)) (node (node (lf 119307817394327) (lf 1053967664244621323) (lf 119307817394327) (lf 119307817394327)) (node (lf 9076653869361651826838) (lf 9150449851752004452406) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202699612367) (lf 7305649320498383061004) (lf 140202699612367) (lf 140202699612367)) (lf 3195163)) (node (node (lf 35736342732825) (lf 6641602571436743295004) (lf 35736342732825) (lf 35736342732825)) (node (lf 5033730115) (lf 8412724220483030745172) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266394278) (lf 972891878788300822) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457381))))) (node (node (node (node (node (lf 286725) (lf 3359083) (lf 286725) (lf 286725)) (node (lf 87045020344130017658339344) (lf 8264916049926136627228) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13624713411) (lf 8855464092651374805076) (lf 13624713411) (lf 13624713411)) (node (lf 132506789404901) (lf 891813891624452122) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1663115) (lf 954848892238331932) (lf 1663115) (lf 1663115)) (node (lf 88859811120685952352403462) (lf 7822230229749414133804) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989323) (lf 134702523580428) (lf 6375989323) (lf 6375989323)) (node (lf 9372026984762366017742) (lf 127556503666756) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14161240211) (lf 1116991671687872523) (lf 14161240211) (lf 14161240211)) (node (lf 16040452267) (lf 8043600170231632674868) (lf 16040452267) (lf 16040452267)) (node (lf 14564253847) (lf 7674521149379438624776) (lf 14564253847) (lf 14564253847)) (lf 136904835801273)) (node (node (lf 101715094446217) (lf 1144039658134208523) (lf 101715094446217) (lf 101715094446217)) (node (lf 136901614297269) (lf 8855392018564662329398) (lf 136901614297269) (lf 136901614297269)) (node (lf 1843297) (lf 1044928581433901068) (lf 1843297) (lf 1843297)) (lf 3522845))) (node (node (node (lf 1335435) (lf 3424627) (lf 1335435) (lf 1335435)) (node (lf 7084274890716363292816) (lf 9150395794262824747036) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 15369674949) (lf 8634103167064992415834) (lf 15369674949) (lf 15369674949)) (node (lf 1630361895557480490) (lf 8191237162221244547104) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 385031) (lf 954857684640038923) (lf 385031) (lf 385031)) (node (lf 1351817) (lf 9150404810258172526636) (lf 1351817) (lf 1351817)) (node (lf 6510223439) (lf 1103486372645683226) (lf 6510223439) (lf 6510223439)) (node (lf 132507057856721) (lf 972886383914434622) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 99516339626131) (lf 1144014369366392843) (lf 99516339626131) (lf 99516339626131)) (node (lf 1974465) (lf 8043735278220454035508) (lf 1974465) (lf 1974465)) (node (lf 16711950553) (lf 828753600028393480) (lf 16711950553) (lf 16711950553)) (lf 140204243271870)) (node (node (lf 10537361555) (lf 8633778871607937433624) (lf 10537361555) (lf 10537361555)) (node (lf 9150449853405433594008) (lf 9371981917422762115126) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 6913040483) (lf 7674521155976508391444) (lf 6913040483) (lf 6913040483)) (lf 3391797))) (node (node (node (lf 9463472261) (lf 3441023) (lf 9463472261) (lf 9463472261)) (node (lf 11476983971) (lf 9371810766343270563868) (lf 11476983971) (lf 11476983971)) (node (lf 180325276237892) (lf 9150621011627589025888) (lf 180325276237892) (lf 180325276237892)) (node (lf 16175177901) (lf 7674737337554715590692) (lf 16175177901) (lf 16175177901))) (node (node (lf 1695919) (lf 1080958477629521964) (lf 1695919) (lf 1695919)) (node (lf 129204227498147) (lf 8855392013067104190508) (lf 129204227498147) (lf 129204227498147)) (node (lf 6107603027) (lf 16443572408) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 1044957172628963398) (lf 2023603) (lf 2023603))) (node (node (lf 7822230220957885309060) (lf 1116998269764829248) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1482805) (lf 8486511179185817124916) (lf 1482805) (lf 1482805)) (node (lf 12765570287405265141786) (lf 127555697967112) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3178761)) (node (node (lf 88521223348365) (lf 8264952076524132401176) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356211743) (lf 8486484164185122619456) (lf 35738356211743) (lf 35738356211743)) (node (lf 195719848542276) (lf 1044942875622146068) (lf 195719848542276) (lf 195719848542276)) (lf 3162443))) (node (node (node (lf 1237127) (lf 864774700399067160) (lf 1237127) (lf 1237127)) (node (lf 125905692565667) (lf 9150593952646429409308) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624713357) (lf 9371999958209550696550) (lf 13624713357) (lf 13624713357)) (node (lf 69826438324271) (lf 972886382303821862) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1319057) (lf 981883684142137396) (lf 1319057) (lf 1319057)) (node (lf 11611185293) (lf 8486529189186280128556) (lf 11611185293) (lf 11611185293)) (node (lf 186922681647124) (lf 5460866824533992112136) (lf 186922681647124) (lf 186922681647124)) (lf 17114800375)) (node (node (lf 13745439023113) (lf 1080983766396960858) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638307581975) (lf 9371999930721760002100) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025195727) (lf 8191291192222633558024) (lf 123710025195727) (lf 123710025195727)) (lf 3293455)) (node (node (lf 10805829783) (lf 9150539907251877609496) (lf 10805829783) (lf 10805829783)) (node (lf 17114325151) (lf 8855491103254022799424) (lf 17114325151) (lf 17114325151)) (node (lf 61029808136231) (lf 127555698081814) (lf 61029808136231) (lf 61029808136231)) (lf 3318163)))) (node (node (node (node (lf 286739) (lf 3506539) (lf 286739) (lf 286739)) (node (lf 106113677910173) (lf 8855211860285916020764) (lf 106113677910173) (lf 106113677910173)) (node (lf 14161600707) (lf 8855473099850629562452) (lf 14161600707) (lf 14161600707)) (node (lf 16712016103) (lf 1044925284241145888) (lf 16712016103) (lf 16712016103))) (node (node (lf 9887652990688889487364) (lf 1008892087766876188) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15503581351) (lf 8486313016404165951532) (lf 15503581351) (lf 15503581351)) (node (lf 7449862223) (lf 134702523645972) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762097385646) (lf 118760544862278) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 46732801122323) (lf 1144013269854748683) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953444525) (lf 8855256909476329340980) (lf 12953444525) (lf 12953444525)) (node (lf 16577716423) (lf 828747002958528520) (lf 16577716423) (lf 16577716423)) (lf 9187586568371679461560)) (node (node (lf 119309428072601) (lf 1117019159478976523) (lf 119309428072601) (lf 119309428072601)) (node (lf 12416639129) (lf 8486484158687564480566) (lf 12416639129) (lf 12416639129)) (node (lf 1585320401457250336) (lf 118759604977676) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3277089))) (node (node (node (lf 1597603) (lf 3408249) (lf 1597603) (lf 1597603)) (node (lf 8265006124671624741008) (lf 8412535038512355262492) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1026937276495052932) (lf 8634112174264247173210) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407411765419) (lf 8191246169420499304480) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1187975) (lf 1008900880973791239) (lf 1187975) (lf 1187975)) (node (lf 15637717129) (lf 8265006130714777223212) (lf 15637717129) (lf 15637717129)) (node (lf 6510223377) (lf 134705744969760) (lf 6510223377) (lf 6510223377)) (node (lf 974947) (lf 1044943978355015748) (lf 974947) (lf 974947))) (node (node (lf 99516339658901) (lf 981890277923356683) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466419) (lf 8634031088580233429044) (lf 1466419) (lf 1466419)) (node (lf 123709622493337) (lf 972868788104249352) (lf 123709622493337) (lf 123709622493337)) (lf 3162371)) (node (node (lf 8043492070650799079562) (lf 7084324427007554584600) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12752142490) (lf 9150666024534118629430) (lf 12752142490) (lf 12752142490)) (node (lf 7181492323) (lf 972865490374623252) (lf 7181492323) (lf 7181492323)) (lf 3522871))) (node (node (node (lf 10000375941) (lf 98965106622475) (lf 10000375941) (lf 10000375941)) (node (lf 1351717) (lf 8634031075386093895708) (lf 1351717) (lf 1351717)) (node (lf 12175328513094792527882) (lf 9372063005305799114848) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1957999) (lf 828755801064947750) (lf 1957999) (lf 1957999))) (node (node (lf 2214731789) (lf 1116987273641295883) (lf 2214731789) (lf 2214731789)) (node (lf 15771984035) (lf 8412697176895033917484) (lf 15771984035) (lf 15771984035)) (node (lf 6107586579) (lf 134704671522884) (lf 6107586579) (lf 6107586579)) (node (lf 1108019663920054450) (lf 127558248759390) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 84022336846697872777953286) (lf 1026937269984591883) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973740181) (lf 9371954894725486215220) (lf 101716973740181) (lf 101716973740181)) (node (lf 122060489244826) (lf 972885280778911752) (lf 122060489244826) (lf 122060489244826)) (lf 3293449)) (node (node (lf 87971467526284) (lf 8855247886883911794712) (lf 87971467526284) (lf 87971467526284)) (node (lf 11732417495893667069982) (lf 9371927879724791709760) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 130307766132963) (lf 1044957169273520148) (lf 130307766132963) (lf 130307766132963)) (lf 3342673))) (node (node (node (lf 9739988966106397196292) (lf 1026904286984699928) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15369347237) (lf 9371972895929856196636) (lf 15369347237) (lf 15369347237)) (node (lf 15906513037) (lf 9372063010803357253738) (lf 15906513037) (lf 15906513037)) (node (lf 132507192090799) (lf 1071975469710950438) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1543675923) (lf 1026919680415924276) (lf 1543675923) (lf 1543675923)) (node (lf 3154468903) (lf 9371972904725949218860) (lf 3154468903) (lf 3154468903)) (node (lf 117112149942421) (lf 1044912088490803208) (lf 117112149942421) (lf 117112149942421)) (lf 17114783975)) (node (node (lf 1261025489527668744) (lf 1035951068658057312) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 105015777091735) (lf 7822284278442500816950) (lf 105015777091735) (lf 105015777091735)) (node (lf 17114603743) (lf 1071975467697684488) (lf 17114603743) (lf 17114603743)) (lf 3162391)) (node (node (lf 12819095707) (lf 8634085116382599184408) (lf 12819095707) (lf 12819095707)) (node (lf 175926223028256) (lf 9372026958916594040896) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108608643271) (lf 8191237156723686408214) (lf 128108608643271) (lf 128108608643271)) (lf 3440993)))) (node (node (node (node (lf 1138821) (lf 3375473) (lf 1138821) (lf 1138821)) (node (lf 88521223381137) (lf 7084360458003596869660) (lf 88521223381137) (lf 88521223381137)) (node (lf 8338874188302428700867) (lf 9371999948313946046548) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16712081641) (lf 882806692772347936) (lf 16712081641) (lf 16712081641))) (node (node (lf 95118293082253) (lf 1080949681536499740) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416508069) (lf 9371756731943835041836) (lf 12416508069) (lf 12416508069)) (node (lf 16040730831) (lf 134705744871444) (lf 16040730831) (lf 16040730831)) (node (lf 24696987758) (lf 936859785516154954) (lf 24696987758) (lf 24696987758))) (node (node (lf 46732801155093) (lf 981884780365135883) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174817455) (lf 8043645206227906461748) (lf 16174817455) (lf 16174817455)) (node (lf 999917878626533526) (lf 7231844327605877866504) (lf 999917878626533526) (lf 999917878626533526)) (lf 69826438225983)) (node (node (lf 7969822186296669536392) (lf 1117024658043895920) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 136902151184565) (lf 9371927874227233570870) (lf 136902151184565) (lf 136902151184565)) (node (lf 123710025113761) (lf 7453376395475658784780) (lf 123710025113761) (lf 123710025113761)) (lf 3211559))) (node (node (node (lf 1409359877) (lf 3506553) (lf 1409359877) (lf 1409359877)) (node (lf 2885984291) (lf 7822284264148849655836) (lf 2885984291) (lf 2885984291)) (node (lf 12027736546106338197510) (lf 9150639022727563657306) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1062978719843958954) (lf 1044957170078826528) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1302667) (lf 1026915279751708683) (lf 1302667) (lf 1302667)) (node (lf 15637880969) (lf 8855301941074556616748) (lf 15637880969) (lf 15637880969)) (node (lf 15101206735) (lf 1103503965637296166) (lf 15101206735) (lf 15101206735)) (node (lf 679987) (lf 127557845942340) (lf 679987) (lf 679987))) (node (node (lf 99516339626117) (lf 1026926274868150283) (lf 99516339626117) (lf 99516339626117)) (node (lf 1482931) (lf 8265123228703135580212) (lf 1482931) (lf 1482931)) (node (lf 52232909905995) (lf 1044928581165465608) (lf 52232909905995) (lf 52232909905995)) (lf 3260675)) (node (node (lf 15944730714125) (lf 8633850929201975492632) (lf 15944730714125) (lf 15944730714125)) (node (lf 532533) (lf 8412670166292385923136) (lf 532533) (lf 532533)) (node (lf 15369789603) (lf 891813891221798932) (lf 15369789603) (lf 15369789603)) (lf 3522881))) (node (node (node (lf 13221666949) (lf 126452897726475) (lf 13221666949) (lf 13221666949)) (node (lf 55528357404677) (lf 8265123215508996046876) (lf 55528357404677) (lf 55528357404677)) (node (lf 15772246211) (lf 8855491123045232099428) (lf 15772246211) (lf 15772246211)) (node (lf 62129856929839) (lf 909828290939273254) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5436088337) (lf 1144008871808172043) (lf 5436088337) (lf 5436088337)) (node (lf 24741897609229) (lf 9150566939844758159404) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916691) (lf 1103503967784779846) (lf 14295916691) (lf 14295916691)) (lf 2007221)) (node (node (lf 10268893331) (lf 1080980467862077524) (lf 10268893331) (lf 10268893331)) (node (lf 1098979476296319124) (lf 9150611980239078457396) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1826911) (lf 7453376393276635529224) (lf 1826911) (lf 1826911)) (lf 3244301)) (node (node (lf 4228128799) (lf 9150404799263056248856) (lf 4228128799) (lf 4228128799)) (node (lf 12953575583) (lf 9371954901322555981888) (lf 12953575583) (lf 12953575583)) (node (lf 128108474179749) (lf 972865490508840982) (lf 128108474179749) (lf 128108474179749)) (lf 3473749))) (node (node (node (lf 1138699) (lf 1116976279532273688) (lf 1138699) (lf 1138699)) (node (lf 99517413499013) (lf 9371981903129110954012) (lf 99517413499013) (lf 99517413499013)) (node (lf 129756332376204) (lf 1103464381204840456) (lf 129756332376204) (lf 129756332376204)) (node (lf 140203907735727) (lf 972886382572257322) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5570224147) (lf 1053941277911760948) (lf 5570224147) (lf 5570224147)) (node (lf 7449468967) (lf 8855491092258906521644) (lf 7449468967) (lf 7449468967)) (node (lf 1098995421161226388) (lf 7674512142180183867400) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16577781943)) (node (node (lf 119307280507029) (lf 1117015861950873696) (lf 119307280507029) (lf 119307280507029)) (node (lf 9076653869361651925158) (lf 8486367065097252634678) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967070927) (lf 7305586270103599759372) (lf 14967070927) (lf 14967070927)) (lf 3293463)) (node (node (lf 14966841503) (lf 9150620972045170425880) (lf 14966841503) (lf 14966841503)) (node (lf 12953526433) (lf 8634058127770183745620) (lf 12953526433) (lf 12953526433)) (node (lf 135805726941383) (lf 972886381230080022) (lf 135805726941383) (lf 135805726941383)) (lf 3375461)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 123705863938193) (lf 8412526031313100505116) (lf 123705863938193) (lf 123705863938193)) (node (lf 55531042021381) (lf 8412724223781565628506) (lf 55531042021381) (lf 55531042021381)) (node (lf 61030076604459) (lf 127555698163744) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10537246853) (lf 819749699241558060) (lf 10537246853) (lf 10537246853)) (node (lf 1908903) (lf 8264961094718503436332) (lf 1908903) (lf 1908903)) (node (lf 14966972615) (lf 1103490770423824406) (lf 14966972615) (lf 14966972615)) (node (lf 16175194349) (lf 127557308973136) (lf 16175194349) (lf 16175194349))) (node (node (lf 83418980840614172431630340) (lf 1053942375476805643) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953428113) (lf 8633941016587685855284) (lf 12953428113) (lf 12953428113)) (node (lf 1108007568218308758) (lf 1044923083607244808) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 1720444884026638398)) (node (node (lf 85232590831888008332066826) (lf 6641530511643681980440) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526425) (lf 9150611981338590085174) (lf 12953526425) (lf 12953526425)) (node (lf 123709957996704) (lf 127557845483532) (lf 123709957996704) (lf 123709957996704)) (lf 3195179))) (node (node (node (lf 2483134469) (lf 3416479) (lf 2483134469) (lf 2483134469)) (node (lf 6644097059) (lf 8486367050803601473564) (lf 6644097059) (lf 6644097059)) (node (lf 5436399685) (lf 9372063002007264231514) (lf 5436399685) (lf 5436399685)) (node (lf 1941739) (lf 936849888569327652) (lf 1941739) (lf 1941739))) (node (node (lf 1433735) (lf 1053936877918584839) (lf 1433735) (lf 1433735)) (node (lf 10994466657705893576714) (lf 8265096202707324796972) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16174948497) (lf 134703329247300) (lf 16174948497) (lf 16174948497)) (node (lf 2007251) (lf 972891882009526342) (lf 2007251) (lf 2007251))) (node (node (lf 7822122132367603810436) (lf 1053947873035026443) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12282388643) (lf 8855419039062914973748) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224275530) (lf 909828288926007304) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3482023)) (node (node (lf 10477894764999764770828) (lf 6715425574329711493144) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 434205) (lf 9150539929242110165056) (lf 434205) (lf 434205)) (node (lf 15772442819) (lf 7305793440084505690132) (lf 15772442819) (lf 15772442819)) (lf 3260743))) (node (node (node (lf 188423) (lf 702645113813434392) (lf 188423) (lf 188423)) (node (lf 11611185315) (lf 8412724189696705167388) (lf 11611185315) (lf 11611185315)) (node (lf 14027415749) (lf 9372026978707803340900) (lf 14027415749) (lf 14027415749)) (node (lf 69826572574767) (lf 127555698212902) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14026940557) (lf 954862086109429812) (lf 14026940557) (lf 14026940557)) (node (lf 11611234445) (lf 8634085127377715462188) (lf 11611234445) (lf 11611234445)) (node (lf 14698569923) (lf 134705074339934) (lf 14698569923) (lf 14698569923)) (lf 8121147447)) (node (node (lf 12282224791) (lf 1026940568519524363) (lf 12282224791) (lf 12282224791)) (node (lf 1499191) (lf 9150620987438333214772) (lf 1499191) (lf 1499191)) (node (lf 69825364451407) (lf 1044943974328483848) (lf 69825364451407) (lf 69825364451407)) (lf 3162383)) (node (node (lf 6375596059) (lf 8486367048604578218008) (lf 6375596059) (lf 6375596059)) (node (lf 140200686117023) (lf 9150611986836148224064) (lf 140200686117023) (lf 140200686117023)) (node (lf 9003074083391570215076) (lf 882806692101259286) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391835))) (node (node (node (lf 614411) (lf 810733703893778460) (lf 614411) (lf 614411)) (node (lf 8412526040113556504708) (lf 9372026939125384740892) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436465223) (lf 1103490769484300296) (lf 5436465223) (lf 5436465223)) (node (lf 140203773485263) (lf 891820490707484740) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14161191059) (lf 1080962875676033076) (lf 14161191059) (lf 14161191059)) (node (lf 1564847) (lf 9372026947921477763116) (lf 1564847) (lf 1564847)) (node (lf 14967054535) (lf 6124994647185017716744) (lf 14967054535) (lf 14967054535)) (lf 25233924214)) (node (node (lf 119307280507017) (lf 1080989263955099748) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076653868811560468630) (lf 9371810780636921724982) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140202699612319) (lf 828753600296828940) (lf 140202699612319) (lf 140202699612319)) (lf 3244315)) (node (node (lf 53328528777241) (lf 6715389547731715719196) (lf 53328528777241) (lf 53328528777241)) (node (lf 5033746499) (lf 8634085149367948017748) (lf 5033746499) (lf 5033746499)) (node (lf 8781695141208057757862) (lf 1044949472826228758) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3506533))))) (node (node (node (node (node (lf 548869) (lf 3391851) (lf 548869) (lf 548869)) (node (lf 87046200935750735069642768) (lf 8412490002516081475612) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14161584323) (lf 9150611997831264501844) (lf 14161584323) (lf 14161584323)) (node (lf 136904835916005) (lf 909828290133966874) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1155085) (lf 981870486713761803) (lf 1155085) (lf 1155085)) (node (lf 11745419427) (lf 8043591158634331406380) (lf 11745419427) (lf 11745419427)) (node (lf 7449731147) (lf 1103490769752735756) (lf 7449731147) (lf 7449731147)) (node (lf 9372026984762366017710) (lf 1071964475802632260) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7748434236364146507923) (lf 1116991672963498036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452263) (lf 8264961099116549947444) (lf 16040452263) (lf 16040452263)) (node (lf 16577667223) (lf 972859992011096072) (lf 16577667223) (lf 16577667223)) (lf 1121531563521933528)) (node (node (lf 119307280490633) (lf 1053968763756265483) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953526455) (lf 9150539923744552026166) (lf 12953526455) (lf 12953526455)) (node (lf 53332689952801) (lf 891813890684928012) (lf 53332689952801) (lf 53332689952801)) (lf 3178785))) (node (node (node (lf 1597579) (lf 3506547) (lf 1597579) (lf 1597579)) (node (lf 8264866511433774596240) (lf 9371756723147742019612) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 14295801989) (lf 8855464095949909688410) (lf 14295801989) (lf 14295801989)) (node (lf 13355938164155175485482) (lf 1044942876427452448) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 385055) (lf 981879282806915079) (lf 385055) (lf 385055)) (node (lf 1908901) (lf 9371765739143089799212) (lf 1908901) (lf 1908901)) (node (lf 7583965263) (lf 1103490770692259866) (lf 7583965263) (lf 7583965263)) (node (lf 16175177937) (lf 1071975471321563198) (lf 16175177937) (lf 16175177937))) (node (node (lf 117108525670547) (lf 954868683179196480) (lf 117108525670547) (lf 117108525670547)) (node (lf 1974417) (lf 8265096207105371308084) (lf 1974417) (lf 1974417)) (node (lf 15101272217) (lf 7231871349203642138632) (lf 15101272217) (lf 15101272217)) (lf 140204243140798)) (node (node (lf 14698127515) (lf 9150287705672744402968) (lf 14698127515) (lf 14698127515)) (node (lf 12819259547) (lf 8855491097756464660534) (lf 12819259547) (lf 12819259547)) (node (lf 7181475939) (lf 972859992816402452) (lf 7181475939) (lf 7181475939)) (lf 3522869))) (node (node (node (lf 10000343173) (lf 3473791) (lf 10000343173) (lf 10000343173)) (node (lf 12013887651) (lf 8265096193911231774748) (lf 12013887651) (lf 12013887651)) (node (lf 180325276221448) (lf 9371981940512506298464) (lf 180325276221448) (lf 180325276221448)) (node (lf 1941733) (lf 972886382169604132) (lf 1941733) (lf 1941733))) (node (node (lf 7600842271574581133446) (lf 1080958476085461003) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 15772000427) (lf 9150539918246993887276) (lf 15772000427) (lf 15772000427)) (node (lf 5704933443) (lf 134706147819630) (lf 5704933443) (lf 5704933443)) (node (lf 1859795) (lf 1071984267951456326) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 1116998268757737483) (lf 1237015) (lf 1237015)) (node (lf 3557187621) (lf 8634085131775761973300) (lf 3557187621) (lf 3557187621)) (node (lf 122610245066907) (lf 1071957875511640072) (lf 122610245066907) (lf 122610245066907)) (lf 3211529)) (node (node (lf 87971467575444) (lf 8412526029114077249560) (lf 87971467575444) (lf 87971467575444)) (node (lf 69823350956087) (lf 8634058116775067467840) (lf 69823350956087) (lf 69823350956087)) (node (lf 195719848542244) (lf 1044943975133790228) (lf 195719848542244) (lf 195719848542244)) (lf 3195211))) (node (node (node (lf 1368199) (lf 954846692946640920) (lf 1368199) (lf 1368199)) (node (lf 125906229436579) (lf 9371954881531346681884) (lf 125906229436579) (lf 125906229436579)) (node (lf 15906463885) (lf 9150666050922397696102) (lf 15906463885) (lf 15906463885)) (node (lf 110621361574202983892762670) (lf 1044943976341749798) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14027071633) (lf 1008905281637974068) (lf 14027071633) (lf 14027071633)) (node (lf 15906218149) (lf 8634103141776224976940) (lf 15906218149) (lf 15906218149)) (node (lf 1531270608053633044) (lf 5534653800828964536328) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 16712130791)) (node (node (lf 18143619768329) (lf 1080983764853276683) (lf 18143619768329) (lf 18143619768329)) (node (lf 65424633159703) (lf 9150666023434607001652) (lf 65424633159703) (lf 65424633159703)) (node (lf 140202833862875) (lf 1044949471886704648) (lf 140202833862875) (lf 140202833862875)) (lf 3326223)) (node (node (lf 12819112095) (lf 9371900836136794882072) (lf 12819112095) (lf 12819112095)) (node (lf 140200551833759) (lf 9150639008433912496192) (lf 140200551833759) (lf 140200551833759)) (node (lf 65427854647335) (lf 7305793441184017317910) (lf 65427854647335) (lf 65427854647335)) (lf 3342687)))) (node (node (node (node (lf 548883) (lf 3539307) (lf 548883) (lf 548883)) (node (lf 123705863954589) (lf 9150359765465805717532) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235342531) (lf 9371981933915436531796) (lf 15235342531) (lf 15235342531)) (node (lf 136905372803301) (lf 828753601639006240) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9887652997286160605194) (lf 1026906483658555403) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 15503646887) (lf 8633886968994110799916) (lf 15503646887) (lf 15503646887)) (node (lf 14027448523) (lf 1103489670777962516) (lf 14027448523) (lf 14027448523)) (node (lf 9372022478413690945710) (lf 999907981276201030) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 29139004497941) (lf 864791188308672523) (lf 29139004497941) (lf 29139004497941)) (node (lf 16174669997) (lf 9150404814656219037748) (lf 16174669997) (lf 16174669997)) (node (lf 14966907031) (lf 7305604282303086018568) (lf 14966907031) (lf 14966907031)) (lf 2007277)) (node (node (lf 6789122479188201341064) (lf 1144040757645852683) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622839) (lf 8634058111277509328950) (lf 16711622839) (lf 16711622839)) (node (lf 193520556703776) (lf 127555697999884) (lf 193520556703776) (lf 193520556703776)) (lf 3178789))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8265006124671490523280) (lf 8486322014807327686684) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1630279) (lf 8855473103149164445786) (lf 1630279) (lf 1630279)) (node (lf 1071986469458690250) (lf 1044943975939096608) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1302673) (lf 1008900883591462956) (lf 1302673) (lf 1302673)) (node (lf 1515657) (lf 8412580083304722071596) (lf 1515657) (lf 1515657)) (node (lf 7583965201) (lf 134702523777060) (lf 7583965201) (lf 7583965201)) (node (lf 974931) (lf 972891881875308612) (lf 974931) (lf 974931))) (node (node (lf 117108525703317) (lf 981890281211904064) (lf 117108525703317) (lf 117108525703317)) (node (lf 3691421747) (lf 8855392017465150701620) (lf 3691421747) (lf 3691421747)) (node (lf 136904298930329) (lf 1044926382142177288) (lf 136904298930329) (lf 136904298930329)) (lf 3195139)) (node (node (lf 1286173) (lf 7822194189957278826520) (lf 1286173) (lf 1286173)) (node (lf 12752076954) (lf 9372026953419035902006) (lf 12752076954) (lf 12752076954)) (node (lf 15504023779) (lf 8191075026037589147668) (lf 15504023779) (lf 15504023779)) (lf 3309887))) (node (node (node (lf 11074117765) (lf 100064618266635) (lf 11074117765) (lf 11074117765)) (node (lf 29140078338083) (lf 8855392004271011168284) (lf 29140078338083) (lf 29140078338083)) (node (lf 14698537163) (lf 8634112179761805312100) (lf 14698537163) (lf 14698537163)) (node (lf 62129856929895) (lf 855785095410728998) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5435957261) (lf 1116987274916986924) (lf 5435957261) (lf 5435957261)) (node (lf 8633859947400709554314) (lf 8486484153190006341676) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1745107) (lf 134705745264708) (lf 1745107) (lf 1745107)) (node (lf 2040053) (lf 130857454731374) (lf 2040053) (lf 2040053))) (node (node (lf 10256524826167014998022) (lf 1035944469373550603) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 99517816152213) (lf 8486529193584326639668) (lf 99517816152213) (lf 99517816152213)) (node (lf 122060489179290) (lf 8191237149027105013768) (lf 122060489179290) (lf 122060489179290)) (lf 3326217)) (node (node (lf 1302559) (lf 9150395792063801491480) (lf 1302559) (lf 1302559)) (node (lf 11732696719620923834398) (lf 8412724209487914467392) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 128108474425541) (lf 1071984264596013076) (lf 128108474425541) (lf 128108474425541)) (lf 3375445))) (node (node (node (lf 10268778629) (lf 1035911486239457304) (lf 10268778629) (lf 10268778629)) (node (lf 12148056197) (lf 8634112140179386712092) (lf 12148056197) (lf 12148056197)) (node (lf 15906414733) (lf 9372063014101892137072) (lf 15906414733) (lf 15906414733)) (node (lf 140203907735783) (lf 891813892698193962) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1812111379) (lf 1035926879402246196) (lf 1812111379) (lf 1812111379)) (node (lf 4228243499) (lf 8634112148975479734316) (lf 4228243499) (lf 4228243499)) (node (lf 119311307415701) (lf 828743704423596040) (lf 119311307415701) (lf 119311307415701)) (lf 2089207)) (node (node (lf 88520954929301) (lf 1035951066443415563) (lf 88520954929301) (lf 88520954929301)) (node (lf 135802505339063) (lf 8043645207327418089526) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101321375) (lf 1044957168468213768) (lf 15101321375) (lf 15101321375)) (lf 3211543)) (node (node (lf 14966579355) (lf 9150593950447406153752) (lf 14966579355) (lf 14966579355)) (node (lf 12953575609) (lf 9372062987713613070400) (lf 12953575609) (lf 12953575609)) (node (lf 131407277777095) (lf 1044942875756363798) (lf 131407277777095) (lf 131407277777095)) (lf 3473761)))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 1204357) (lf 1204357)) (node (lf 106113677893785) (lf 7822230220953321111580) (lf 106113677893785) (lf 106113677893785)) (node (lf 1613893) (lf 9150666041026793046100) (lf 1613893) (lf 1613893)) (node (lf 1117024664621465828) (lf 891813892027105312) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10537279629) (lf 810742499986800684) (lf 10537279629) (lf 10537279629)) (node (lf 15637733541) (lf 7084369473998944649260) (lf 15637733541) (lf 15637733541)) (node (lf 13893198023) (lf 1103473178237517846) (lf 13893198023) (lf 13893198023)) (node (lf 202317723713616) (lf 127556906319946) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 46732801187861) (lf 1008906381149601846) (lf 46732801187861) (lf 46732801187861)) (node (lf 1581229) (lf 8265006135112823734324) (lf 1581229) (lf 1581229)) (node (lf 1108007568621060246) (lf 7305631303900850290696) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 1720444884563640414)) (node (node (lf 7969822190145161576584) (lf 1144046255808168048) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416622745) (lf 8634085132875273601078) (lf 12416622745) (lf 12416622745)) (node (lf 123709622460577) (lf 972886380558991372) (lf 123709622460577) (lf 123709622460577)) (lf 3227943))) (node (node (node (lf 2483101701) (lf 3539321) (lf 2483101701) (lf 2483101701)) (node (lf 3422855203) (lf 8043645193033766928412) (lf 3422855203) (lf 3422855203)) (node (lf 15503777987) (lf 9371999951612480929882) (lf 15503777987) (lf 15503777987)) (node (lf 1071985919098699946) (lf 1071984265401319456) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1433739) (lf 1026915282369413164) (lf 1433739) (lf 1433739)) (node (lf 1044936279761125512) (lf 9150449846254446313516) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 16174948559) (lf 134705745018918) (lf 16174948559) (lf 16174948559)) (node (lf 1666396739890462770) (lf 1071975471724216388) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117108525670533) (lf 1026926277485690944) (lf 117108525670533) (lf 117108525670533)) (node (lf 12148170915) (lf 8412697181293080428596) (lf 12148170915) (lf 12148170915)) (node (lf 52232909905947) (lf 855785093397463048) (lf 52232909905947) (lf 52232909905947)) (lf 3293443)) (node (node (lf 1946378261) (lf 8855211858086892765208) (lf 1946378261) (lf 1946378261)) (node (lf 532525) (lf 8486457142587358347328) (lf 532525) (lf 532525)) (node (lf 15772475619) (lf 936849887495585812) (lf 15772475619) (lf 15772475619)) (lf 3547567))) (node (node (node (lf 13221798021) (lf 128651921014795) (lf 13221798021) (lf 13221798021)) (node (lf 55528894275589) (lf 8412697168098940895260) (lf 55528894275589) (lf 55528894275589)) (node (lf 15772377291) (lf 9150639028225121796196) (lf 15772377291) (lf 15772377291)) (node (lf 69826572574823) (lf 936849888703545382) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 9731940489) (lf 819754097288069172) (lf 9731940489) (lf 9731940489)) (node (lf 3020201997) (lf 9371927868729675431980) (lf 3020201997) (lf 3020201997)) (node (lf 1794259) (lf 134705745281094) (lf 1794259) (lf 1794259)) (lf 2023543)) (node (node (lf 10671562903) (lf 1080980466318344203) (lf 10671562903) (lf 10671562903)) (node (lf 9002839869819446395028) (lf 9371972909123995729972) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332690034767) (lf 7674737322161552801800) (lf 53332690034767) (lf 53332690034767)) (lf 3260685)) (node (node (lf 6375612447) (lf 8043645190834743672856) (lf 6375612447) (lf 6375612447)) (node (lf 17114341567) (lf 8486529200181396406336) (lf 17114341567) (lf 17114341567)) (node (lf 9003074085041039229124) (lf 1044923084546768918) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3490133))) (node (node (node (lf 106507) (lf 1143997877296545816) (lf 106507) (lf 106507)) (node (lf 125906229502117) (lf 8855491083462813499420) (lf 125906229502117) (lf 125906229502117)) (node (lf 129755929673868) (lf 1103469878763061256) (lf 129755929673868) (lf 129755929673868)) (node (lf 140203773485287) (lf 891817192172601406) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10134659219) (lf 1053941275965161483) (lf 10134659219) (lf 10134659219)) (node (lf 7449600047) (lf 9150638997438796218412) (lf 7449600047) (lf 7449600047)) (node (lf 14967054547) (lf 972858892499451912) (lf 14967054547) (lf 14967054547)) (lf 2023607)) (node (node (lf 88520954929289) (lf 1144037459715145824) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653869361651925142) (lf 8633941017687197483062) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17114587355) (lf 828750301761896460) (lf 17114587355) (lf 17114587355)) (lf 3326231)) (node (node (lf 1318945) (lf 9150666008041444212760) (lf 1318945) (lf 1318945)) (node (lf 106115624272032) (lf 9150566961834990714964) (lf 106115624272032) (lf 106115624272032)) (node (lf 135805189808295) (lf 8191246163922941165590) (lf 135805189808295) (lf 135805189808295)) (lf 3391845)))) (node (node (node (node (lf 1335431) (lf 3506545) (lf 1335431) (lf 1335431)) (node (lf 123708011454621) (lf 8486313007608072929308) (lf 123708011454621) (lf 123708011454621)) (node (lf 14295802051) (lf 8634085152666482901082) (lf 14295802051) (lf 14295802051)) (node (lf 1630363545429098570) (lf 1044939577892519968) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 11610988677) (lf 864785695515344940) (lf 11610988677) (lf 11610988677)) (node (lf 12416508041) (lf 8412535047308448284716) (lf 12416508041) (lf 12416508041)) (node (lf 16040714439) (lf 134704671146006) (lf 16040714439) (lf 16040714439)) (node (lf 132507192074449) (lf 122060287705182) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 83418980840616371454885892) (lf 1080963975187660854) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16174817453) (lf 8855301945472603127860) (lf 16174817453) (lf 16174817453)) (node (lf 15101272277) (lf 828752500516749320) (lf 15101272277) (lf 15101272277)) (lf 140204310257855)) (node (node (lf 10404368998033136959498) (lf 7084252369413516525592) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 16711688377) (lf 9371972910223507357750) (lf 16711688377) (lf 16711688377)) (node (lf 1013431976446263456) (lf 1044957168736649228) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3244331))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 11476967587) (lf 8633941003393546321948) (lf 11476967587) (lf 11476967587)) (node (lf 4765294601) (lf 8486529217773582450784) (lf 4765294601) (lf 4765294601)) (node (lf 15906726061) (lf 127555698196516) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695879) (lf 1053936879865249836) (lf 1695879) (lf 1695879)) (node (lf 90068884478223274941366282) (lf 8412670155297269645356) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 132506252353681) (lf 134703463465030) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007219) (lf 8191291226307494019142) (lf 2007219) (lf 2007219))) (node (node (lf 7822230220957885309074) (lf 1053947875249963072) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12282388627) (lf 9150566944242804670516) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224275482) (lf 936849886690279432) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3514795)) (node (node (lf 88521223397525) (lf 7084360455804573614104) (lf 88521223397525) (lf 88521223397525)) (node (lf 368669) (lf 9371900858127027437632) (lf 368669) (lf 368669)) (node (lf 15772442787) (lf 7674728321559367811092) (lf 15772442787) (lf 15772442787)) (lf 3342663))) (node (node (node (lf 319495) (lf 810731504870522904) (lf 319495) (lf 319495)) (node (lf 12148056227) (lf 8486511165991677591580) (lf 12148056227) (lf 12148056227)) (node (lf 15906513099) (lf 9372063007504822370404) (lf 15906513099) (lf 15906513099)) (node (lf 69826438324327) (lf 1071957877524906022) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10805715081) (lf 954862082686615563) (lf 10805715081) (lf 10805715081)) (node (lf 15906218155) (lf 8855446056262632734764) (lf 15906218155) (lf 15906218155)) (node (lf 14698569875) (lf 16443572440) (lf 14698569875) (lf 14698569875)) (lf 8523800679)) (node (node (lf 6715326495144419672198) (lf 1026940571136852058) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638307680295) (lf 9371981916323250487348) (lf 34638307680295) (lf 34638307680295)) (node (lf 12913153249393756454942) (lf 8781541966586139164680) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3211535)) (node (node (lf 4228112407) (lf 8633941001194523066392) (lf 4228112407) (lf 4228112407)) (node (lf 12819292335) (lf 9371972915721065496640) (lf 12819292335) (lf 12819292335)) (node (lf 9003074085041038983332) (lf 891813891356016662) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3440987))) (node (node (node (lf 1155211) (lf 810733698323546123) (lf 1155211) (lf 1155211)) (node (lf 56628540203047) (lf 9372062967922403770396) (lf 56628540203047) (lf 56628540203047)) (node (lf 6376005711) (lf 134704671031304) (lf 6376005711) (lf 6376005711)) (node (lf 140203773485231) (lf 936856486981271620) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10403111059) (lf 1080962874132037643) (lf 10403111059) (lf 10403111059)) (node (lf 1958063) (lf 9372062976718496792620) (lf 1958063) (lf 1958063)) (node (lf 16577716441) (lf 828744803935240200) (lf 16577716441) (lf 16577716441)) (lf 25233924214)) (node (node (lf 88520954912905) (lf 1080989262411497483) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115288719541) (lf 8265096208204882935862) (lf 106115288719541) (lf 106115288719541)) (node (lf 17114587343) (lf 7305658327697637818380) (lf 17114587343) (lf 17114587343)) (lf 3277083)) (node (node (lf 53330676293661) (lf 7084324429206577840156) (lf 53330676293661) (lf 53330676293661)) (node (lf 5570617411) (lf 9150593983432754987092) (lf 5570617411) (lf 5570617411)) (node (lf 9076843046387410583718) (lf 1044957169407737878) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408231))))) (node (node (node (node (node (lf 155659) (lf 3441003) (lf 155659) (lf 155659)) (node (lf 87046201075363972919787536) (lf 8486276978811053899804) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15235326147) (lf 9371972926716181774420) (lf 15235326147) (lf 15235326147)) (node (lf 15638257893) (lf 936849887898239002) (lf 15638257893) (lf 15638257893))) (node (node (lf 80999653353768227677749252) (lf 1008892087498440732) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282290339) (lf 8264952087519248678956) (lf 12282290339) (lf 12282290339)) (node (lf 6375989319) (lf 134704671064076) (lf 6375989319) (lf 6375989319)) (node (lf 8855513644349823500462) (lf 909835988728627270) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1220629) (lf 1144013269854748679) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 8412535051706494795828) (lf 16040583343) (lf 16040583343)) (node (lf 14967005383) (lf 8191029983444245594120) (lf 14967005383) (lf 14967005383)) (lf 1121531563521933496)) (node (node (lf 119309428007061) (lf 1080990361923141643) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288719513) (lf 9371900852629469298742) (lf 106115288719513) (lf 106115288719513)) (node (lf 193520556818512) (lf 909828289194442764) (lf 193520556818512) (lf 193520556818512)) (lf 3211553))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 8265006124671624773784) (lf 7084369465202851627036) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 15369543813) (lf 9150612001129799385178) (lf 15369543813) (lf 15369543813)) (node (lf 130307900137643) (lf 7674737335355692335136) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 81605370723245044590002182) (lf 981879285827190828) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416491657) (lf 7822284272944942678060) (lf 12416491657) (lf 12416491657)) (node (lf 62128917192783) (lf 134705744920602) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175145169) (lf 972886384317087812) (lf 16175145169) (lf 16175145169))) (node (node (lf 117110136283283) (lf 954868679756480523) (lf 117110136283283) (lf 117110136283283)) (node (lf 16174817425) (lf 8412670159695316156468) (lf 16174817425) (lf 16174817425)) (node (lf 16711884953) (lf 7305658325498614562824) (lf 16711884953) (lf 16711884953)) (lf 140203706269886)) (node (node (lf 14698143899) (lf 9371648634557661675544) (lf 14698143899) (lf 14698143899)) (node (lf 12819194011) (lf 9150639002936354357302) (lf 12819194011) (lf 12819194011)) (node (lf 6778806339) (lf 1044917586854330388) (lf 6778806339) (lf 6778806339)) (lf 3359031))) (node (node (node (lf 11074084997) (lf 3506559) (lf 11074084997) (lf 11074084997)) (node (lf 15235113123) (lf 8412670146501176623132) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 9150639026026098540640) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 127557845680164) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187857) (lf 1080958477897957420) (lf 1187857) (lf 1187857)) (node (lf 11745452195) (lf 9371900847131911159852) (lf 11745452195) (lf 11745452195)) (node (lf 5704933395) (lf 134705745215550) (lf 5704933395) (lf 5704933395)) (node (lf 1859763) (lf 127557846040656) (lf 1859763) (lf 1859763))) (node (node (lf 30238247673875) (lf 1144019866924613643) (lf 30238247673875) (lf 30238247673875)) (node (lf 3557072917) (lf 8855446060660679245876) (lf 3557072917) (lf 3557072917)) (node (lf 122610245001371) (lf 7305766411889671651336) (lf 122610245001371) (lf 122610245001371)) (lf 3227913)) (node (node (lf 87971467575436) (lf 8486313005409049673752) (lf 87971467575436) (lf 87971467575436)) (node (lf 69823216672815) (lf 8855419045659984740416) (lf 69823216672815) (lf 69823216672815)) (node (lf 1603336999258325028) (lf 1044949472692011028) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3244363))) (node (node (node (lf 1630343) (lf 981868290710913048) (lf 1630343) (lf 1630343)) (node (lf 12148121765) (lf 8486529180390187106332) (lf 12148121765) (lf 12148121765)) (node (lf 15906513093) (lf 9372063008604333998182) (lf 15906513093) (lf 15906513093)) (node (lf 132507192090855) (lf 972891879862042662) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1712273) (lf 1008905281906409524) (lf 1712273) (lf 1712273)) (node (lf 1062944631225090188) (lf 8855464070661142249516) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 186922681532436) (lf 828739306377019400) (lf 186922681532436) (lf 186922681532436)) (lf 2040055)) (node (node (lf 18143619751945) (lf 1144034161180262490) (lf 18143619751945) (lf 18143619751945)) (node (lf 11437512784544503578662) (lf 9372026952319524274228) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025195679) (lf 8781587002582412951560) (lf 123710025195679) (lf 123710025195679)) (lf 3195157)) (node (node (lf 14966595743) (lf 9150566928849641881624) (lf 14966595743) (lf 14966595743)) (node (lf 9371810785588483047582) (lf 9371999937318829768768) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 13208400242012121219142) (lf 7674728322658879438870) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3375457)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123705863954585) (lf 9371720694350722990108) (lf 123705863954585) (lf 123705863954585)) (node (lf 14161633475) (lf 8855491114249139077204) (lf 14161633475) (lf 14161633475)) (node (lf 16175145189) (lf 972868789714862112) (lf 16175145189) (lf 16175145189))) (node (node (lf 9887652997285959254020) (lf 1035913683047514123) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8486322024707295297670) (lf 8855247897879028072492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027448519) (lf 1103490770289606676) (lf 14027448519) (lf 14027448519)) (node (lf 1974385) (lf 127556637884486) (lf 1974385) (lf 1974385))) (node (node (lf 46731190542357) (lf 954863185621057590) (lf 46731190542357) (lf 46731190542357)) (node (lf 1581231) (lf 9371765743541136310324) (lf 1581231) (lf 1581231)) (node (lf 16577716375) (lf 1044919785072312328) (lf 16577716375) (lf 16577716375)) (lf 1999084)) (node (node (lf 7969714099905612644488) (lf 1080992562489983082) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12953526453) (lf 8855419040162426601526) (lf 12953526453) (lf 12953526453)) (node (lf 123710025179345) (lf 7305793435686459179020) (lf 123710025179345) (lf 123710025179345)) (lf 3227941))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 1335331) (lf 8633895967397272535068) (lf 1335331) (lf 1335331)) (node (lf 6912794691) (lf 9371981937213971415130) (lf 6912794691) (lf 6912794691)) (node (lf 1071986469458690218) (lf 1044949473497317408) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1433745) (lf 1008900880973791243) (lf 1433745) (lf 1433745)) (node (lf 1908921) (lf 8486367059599694495788) (lf 1908921) (lf 1908921)) (node (lf 62128917192721) (lf 134705745002532) (lf 62128917192721) (lf 62128917192721)) (node (lf 811091) (lf 8191291225207982391364) (lf 811091) (lf 811091))) (node (node (lf 99516071190661) (lf 1008911878707740736) (lf 99516071190661) (lf 99516071190661)) (node (lf 3691405331) (lf 9150539922645040398388) (lf 3691405331) (lf 3691405331)) (node (lf 1117015867454554264) (lf 828755799051681800) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3227907)) (node (node (lf 18143888236565) (lf 8043555118842196099096) (lf 18143888236565) (lf 18143888236565)) (node (lf 11946770586) (lf 8043735284817523802176) (lf 11946770586) (lf 11946770586)) (node (lf 15772459235) (lf 1044923084412551188) (lf 15772459235) (lf 15772459235)) (lf 3350935))) (node (node (node (lf 13221601413) (lf 123154362793995) (lf 13221601413) (lf 13221601413)) (node (lf 55528357404707) (lf 9150539909450900865052) (lf 55528357404707) (lf 55528357404707)) (node (lf 15772278987) (lf 8855473108646722584676) (lf 15772278987) (lf 15772278987)) (node (lf 69826572574827) (lf 882806693175001126) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 2214731785) (lf 1144008871808172039) (lf 2214731785) (lf 2214731785)) (node (lf 1417261) (lf 8634058105779951190060) (lf 1417261) (lf 1417261)) (node (lf 14698586323) (lf 1103496271203270726) (lf 14698586323) (lf 14698586323)) (lf 2007269)) (node (node (lf 10256632915856673923078) (lf 1053958868151468039) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 101716973625493) (lf 8634103146174271488052) (lf 101716973625493) (lf 101716973625493)) (node (lf 120410617757850) (lf 1044942874816839688) (lf 120410617757850) (lf 120410617757850)) (lf 3178765)) (node (node (lf 2214846491) (lf 9371756720948718764056) (lf 2214846491) (lf 2214846491)) (node (lf 12953575607) (lf 8634085138372831739968) (lf 12953575607) (lf 12953575607)) (node (lf 125909316706469) (lf 828750302432985110) (lf 125909316706469) (lf 125909316706469)) (lf 3391829))) (node (node (node (lf 10268844169) (lf 1035911484024225803) (lf 10268844169) (lf 10268844169)) (node (lf 15369412773) (lf 8855473069064303984668) (lf 15369412773) (lf 15369412773)) (node (lf 129756332376260) (lf 1103458883646619656) (lf 129756332376260) (lf 129756332376260)) (node (lf 132507192058063) (lf 936849888971980842) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1812127763) (lf 1035926877187244043) (lf 1812127763) (lf 1812127763)) (node (lf 7449468971) (lf 8855473077860397006892) (lf 7449468971) (lf 7449468971)) (node (lf 1098997070630109380) (lf 7231790284410349322248) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 17114783927)) (node (node (lf 84122774184073) (lf 1053965467167572064) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642841239) (lf 8265006136212335362102) (lf 105015642841239) (lf 105015642841239)) (node (lf 140202833862863) (lf 1071984263790706696) (lf 140202833862863) (lf 140202833862863)) (lf 3227927)) (node (node (lf 12819095703) (lf 8486529178191163850776) (lf 12819095703) (lf 12819095703)) (node (lf 106115691389089) (lf 8265123246295321624660) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407143526599) (lf 8781532967083465801750) (lf 131407143526599) (lf 131407143526599)) (lf 3490145)))) (node (node (node (node (lf 1335429) (lf 3441009) (lf 1335429) (lf 1335429)) (node (lf 123705863938201) (lf 8043591149838238384156) (lf 123705863938201) (lf 123705863938201)) (node (lf 55531042021443) (lf 9372026969911710318676) (lf 55531042021443) (lf 55531042021443)) (node (lf 1925227) (lf 936849888300892192) (lf 1925227) (lf 1925227))) (node (node (lf 11611021453) (lf 810742494416699403) (lf 11611021453) (lf 11611021453)) (node (lf 1515687) (lf 7822239236948668891180) (lf 1515687) (lf 1515687)) (node (lf 14966972619) (lf 134702523662358) (lf 14966972619) (lf 14966972619)) (node (lf 24696987728) (lf 118761215950928) (lf 24696987728) (lf 24696987728))) (node (node (lf 83417800140907063963435012) (lf 1026920777309929483) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1417361) (lf 8412580087702768582708) (lf 1417361) (lf 1417361)) (node (lf 1108004269683425430) (lf 7674566185375712411656) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 1720444884563640382)) (node (node (lf 1269787) (lf 1144046255204073483) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 9150593966940080570422) (lf 16711622837) (lf 16711622837)) (node (lf 123709958062288) (lf 1044943974596919308) (lf 123709958062288) (lf 123709958062288)) (lf 3260711))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 2886000675) (lf 8265006121918684200988) (lf 2886000675) (lf 2886000675)) (node (lf 15503843527) (lf 9150666044325327929434) (lf 15503843527) (lf 15503843527)) (node (lf 16175177963) (lf 828753601907441700) (lf 16175177963) (lf 16175177963))) (node (node (lf 1695883) (lf 1035922481355735084) (lf 1695883) (lf 1695883)) (node (lf 1400875) (lf 9371810775139363586092) (lf 1400875) (lf 1400875)) (node (lf 16175079633) (lf 134705745051690) (lf 16175079633) (lf 16175079633)) (node (lf 2023669) (lf 1044957172494745668) (lf 2023669) (lf 2023669))) (node (node (lf 117110136348821) (lf 1035933476472012864) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148170899) (lf 8486484157588052852788) (lf 12148170899) (lf 12148170899)) (node (lf 52232909840411) (lf 882806691161735176) (lf 52232909840411) (lf 52232909840411)) (lf 3318163)) (node (node (lf 18143888187405) (lf 9150359763266782461976) (lf 18143888187405) (lf 18143888187405)) (node (lf 532509) (lf 8634031095177303195712) (lf 532509) (lf 532509)) (node (lf 15504007363) (lf 127555698065428) (lf 15504007363) (lf 15504007363)) (lf 3211591))) (node (node (node (lf 1105927) (lf 131950455947275) (lf 1105927) (lf 1105927)) (node (lf 10773132750418740527108) (lf 8486484144393913319452) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 129207314768067) (lf 9371999957110039068772) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856897071) (lf 118759605190694) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10805715085) (lf 864790093561856052) (lf 10805715085) (lf 10805715085)) (node (lf 1351104630041640972) (lf 8412724198492798189612) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1728707) (lf 134705745313866) (lf 1728707) (lf 1728707)) (lf 8523817079)) (node (node (lf 12282175639) (lf 1117009264881107028) (lf 12282175639) (lf 12282175639)) (node (lf 1098977826827436180) (lf 8634112153373526245428) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 69825498701915) (lf 972886380290555912) (lf 69825498701915) (lf 69825498701915)) (lf 3293453)) (node (node (lf 2080595991) (lf 8265006119719660945432) (lf 2080595991) (lf 2080595991)) (node (lf 140200686117047) (lf 8634103152771341254720) (lf 140200686117047) (lf 140200686117047)) (node (lf 9003074085041039229092) (lf 828753600967917590) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3539285))) (node (node (node (lf 221195) (lf 774704900767711243) (lf 221195) (lf 221195)) (node (lf 125905692565637) (lf 9150638988642703196188) (lf 125905692565637) (lf 125905692565637)) (node (lf 129756332327052) (lf 134702523547656) (lf 129756332327052) (lf 129756332327052)) (node (lf 131407411994831) (lf 936853188446388286) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10403094675) (lf 1053941278180196404) (lf 10403094675) (lf 10403094675)) (node (lf 1433771) (lf 9371999926323713490988) (lf 1433771) (lf 1433771)) (node (lf 14564352199) (lf 1044916486537379848) (lf 14564352199) (lf 14564352199)) (lf 2039929)) (node (node (lf 101715631349911) (lf 1035953265466703883) (lf 101715631349911) (lf 101715631349911)) (node (lf 9076626847213796245654) (lf 8855301946572114755638) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967070879) (lf 1044923083875680268) (lf 14967070879) (lf 14967070879)) (lf 3490073)) (node (node (lf 53328528793625) (lf 9372062965723380514840) (lf 53328528793625) (lf 53328528793625)) (node (lf 4765294659) (lf 9371927890719907987540) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394310) (lf 1044943975268007958) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424613)))) (node (node (node (node (lf 1597575) (lf 3359091) (lf 1597575) (lf 1597575)) (node (lf 123708011454617) (lf 8633886960198017777692) (lf 123708011454617) (lf 123708011454617)) (node (lf 15369543875) (lf 9150593986731289870426) (lf 15369543875) (lf 15369543875)) (node (lf 1630363545429098538) (lf 7305793446681575456800) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 11611119757) (lf 864785690750451723) (lf 11611119757) (lf 11611119757)) (node (lf 15637880999) (lf 8633895976193365557292) (lf 15637880999) (lf 15637880999)) (node (lf 16040845519) (lf 134705744887830) (lf 16040845519) (lf 16040845519)) (node (lf 16175194345) (lf 15571026104) (lf 16175194345) (lf 16175194345))) (node (node (lf 86321931657363) (lf 1080963975456096310) (lf 86321931657363) (lf 86321931657363)) (node (lf 16174653585) (lf 9150449850652492824628) (lf 16174653585) (lf 16174653585)) (node (lf 16711885013) (lf 7305649318299359805448) (lf 16711885013) (lf 16711885013)) (lf 140203773386943)) (node (node (lf 10671595675) (lf 8043483061248158040088) (lf 10671595675) (lf 10671595675)) (node (lf 136902151184537) (lf 8634112154473037873206) (lf 136902151184537) (lf 136902151184537)) (node (lf 123709555343520) (lf 828744804740546580) (lf 123709555343520) (lf 123709555343520)) (lf 3309867))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 12013838499) (lf 8855301932278463594524) (lf 12013838499) (lf 12013838499)) (node (lf 5436399625) (lf 9150612004428334268512) (lf 5436399625) (lf 5436399625)) (node (lf 16175177957) (lf 7305793448880598712356) (lf 16175177957) (lf 16175177957))) (node (node (lf 1433759) (lf 1053936877918584843) (lf 1433759) (lf 1433759)) (node (lf 11745468587) (lf 8486457131592242069548) (lf 11745468587) (lf 11745468587)) (node (lf 1080987069898670224) (lf 134704134553680) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023651) (lf 1044949476047454278) (lf 2023651) (lf 2023651))) (node (node (lf 7822230218758660702340) (lf 1080969472745799744) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466531) (lf 9371927873127721943092) (lf 1466531) (lf 1466531)) (node (lf 1558297154224209946) (lf 118759604944904) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3547567)) (node (node (lf 88521223397517) (lf 7822230218754297856024) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564735) (lf 8265123235300205346880) (lf 1564735) (lf 1564735)) (node (lf 8634112179769926238370) (lf 972885281584218132) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3457353))) (node (node (node (lf 581639) (lf 810731505138958360) (lf 581639) (lf 581639)) (node (lf 15369281699) (lf 8634085118581622439964) (lf 15369281699) (lf 15369281699)) (node (lf 14027415693) (lf 8855491124144743727206) (lf 14027415693) (lf 14027415693)) (node (lf 61030076833839) (lf 972885282792177702) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1187977) (lf 981883683873701940) (lf 1187977) (lf 1187977)) (node (lf 95119232770189) (lf 9150593961442522431532) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 134705745477726) (lf 1744981) (lf 1744981)) (lf 8523800631)) (node (node (lf 1253401) (lf 1035947767908483083) (lf 1253401) (lf 1253401)) (node (lf 34638307680279) (lf 8855491096656953032756) (lf 34638307680279) (lf 34638307680279)) (node (lf 12913288357932668928030) (lf 1044946173351772168) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3244303)) (node (node (lf 6375596055) (lf 9150449835259330035736) (lf 6375596055) (lf 6375596055)) (node (lf 17114325175) (lf 8634112159970596012096) (lf 17114325175) (lf 17114325175)) (node (lf 1892455) (lf 936849887629803542) (lf 1892455) (lf 1892455)) (lf 3473755))) (node (node (node (lf 1269899) (lf 864776894657298443) (lf 1269899) (lf 1269899)) (node (lf 10846928735012479320070) (lf 6715425585324827770924) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449747535) (lf 134705744773128) (lf 7449747535) (lf 7449747535)) (node (lf 140203773452495) (lf 118760410644548) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12013723795) (lf 1080962875944468532) (lf 12013723795) (lf 12013723795)) (node (lf 11745452199) (lf 7084369478396991160372) (lf 11745452199) (lf 11745452199)) (node (lf 14967054487) (lf 7231799291609604079624) (lf 14967054487) (lf 14967054487)) (lf 3080313)) (node (node (lf 101715631349909) (lf 1117018060974129252) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416639157) (lf 8412670160794827784246) (lf 12416639157) (lf 12416639157)) (node (lf 17114587295) (lf 7453232280287582666764) (lf 17114587295) (lf 17114587295)) (lf 3326235)) (node (node (lf 53328528744465) (lf 7822194192156302082076) (lf 53328528744465) (lf 53328528744465)) (node (lf 6644359235) (lf 8486529211176512684116) (lf 6644359235) (lf 6644359235)) (node (lf 9076870068535266164902) (lf 1071984264730230806) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424615))))))
set_option maxRecDepth 524288 in
private def p31781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20dc3ad472b906e1caa3e1c837101d1ed641b87c28f671ed43d947a58f6a1e923c1c7b50f051fbe3f887ee8fc31fc43f047d58fe21f523e0c7f10f81200e40d88089003206c40047bf90361efa3fcc81b0ff11cce41f87328fcb20fc40147af8f5e1f923c5c8110f151cb641c872c8d6b209435a4733903e1ad2007c733001d1cbe397800e8e5b1cb4007472b8e56003a101c0cf00b2080a1e5c1d905da0f2a7b3c05d1ecd3de6077805b1ef13f2e0e78fca9ec31b9c7b04f2b81023caa17fc08105fd3bfe0728efe8baf1b3c2eb43558da60d521abc6d306ad0a3e032828e859b020416647058d9a1c12278c6d109e110e6033843882bb018c0ae40a180fa02822eac6cf0ba9177636785dc8bb31b3c2ec45db8d9e176a277c6d109dd13ce36884f286a71b4c1a943598da60d621a8c6d306a11c1e36687068e171b3438547098d9a1c22081c07f020506ae03f81aa9f4705c47d14f138da63c4a7e6c0491e093dbe322870e82ef018c0f1817702b9080e101806a82db078c031816d1edd3f2e03b80ed035e06627e4c5bb00593f1e235870e9f8b035c03e8ee101410356021806101a93f0e2ca84be9f83039425f47e38b021f2626a854e8f5b1f8c3d647998f5e1f2239ac00f0e6a1e627dfc0eb02c2052a7dec029002a10aa775c0491dd50a0602e828080e30184038476180c23ef2053c761014d3ef629280709f77039c24780c49f73039c24880c49f53003c7d487529f6f3e3c0454fb5861e03127d9c31101893ec63268c388ffb20843fe475d814e1f143ae4f6785d63d9a3e2c8390f893ebe04082f701890c7e18f80c488b3020c22c4fad80ca0be406247b983b201dc7d6475f814e1d7c41387b90bc610ca000c36300013eb607783630e613eae018808a8ecb1d940534fa9904e1cba7d3c4ed02e614ba7b6c05902ca05323adc75b014d1cde39b8280904320ec41086b48e97016401a806a8007016440c400180b200043f1879904fe002c0018f6c800301643a5877300013e967c0877a9eeb003c0538f750e593e8e07a836a8f7b1ebc3de4f8f9f1e029a7d0c75d014d3dde0538f770331080e7ca82028f3f1d1c3a942bb80f20aea3abc79f0fc61d5a3e5c6d705c7155c3d5404d80fa0364171804c8f6320b43d847398e721f2a39ac7e30e693d762618f5c8e7b1cf43ea4f9f9e3e16227cec8410fb720ec3ed482d905e20b23e7c83b0f9d3e6e1488372907b20fc41e8f509f33124c0624f97893e16021b5c06303de0dac0ae4795904e1e527cac7890e8f209c3a3473180b61cc27c9c0e50b2a08aa3b7c40308ed1cc6053875f0e621dbc0a8475190721d427c8ced90fe5013602680a08f371e4c41c879a9f0f01747c34f8f8eb620dc3a74a738c9e29ca7c6c64f15dd1ce605387390ec93e2e3af80a69f13209c3dc4f87846e0a0206ec04501b90006035800102953e160418f83891a03127bfcf7f014d3df67be80a69f03209c3b74f7f8ede209c3af4f7d8ec21dc40a5476b906e1daa7bdc05b006a033c0b2881980d6029c40c87428efb20443be4f7983ae052a3c8c8370f211de641c87789eef1de47bac8390eb93dce3c282049ee3029c3af87310ede05327b7c0f502b93db60a5806b1ed71dac41b87428ecf20e43b34f699e32146a402c8410ec720ec40247378f32029c39b87629ecf08dc13f4819906e1d6a39dc73b1031035606a80709ecb12842374f6384de3c5a76ec6d71db93c8633687228f5712a4790473f8e7e1eaa7b0c6d10a3e1c227afc4a90b0d3d762718f5b8faa1bf439ec73d10651d063a0883c9eb307ec2c44f5782ae0dda7aac09508ed3d4e36c86f89ea31b5c38c47a390761e8a7a7c6d31e9d1d063a088290df93d3e19883529e9b1b3430987069e971b5c37e4f0d9e1a00b27a4c7d109c53d1636684cd0a3e3d127a3c6df0e310e6609583989e8b04dc27847a7907e1e9a1ccc6cd06660e641a94f438d660da27a0c6d1099a148409684f09e7f10d42094f3d8da20ccc09883529e771b341ce87089047208c35a47d1905e1f4279cc6e30e451dde39e87769e6f1f343ecc83f0fb13cd610e859e9e6714f435a87dd105e208a798c3ab075a0cfc1664327864e0c4c0624f2f804e00a42df4f2d812a086c0e34f2b848e0c0c1664f29843202540e34f278d721c3a17fc2ff05993c9631d845508dd3c8e38a8691107a20fc4094f218df2161c78fc82d105e1faa78ec3ab075e020411e830105993c6e1ea83aa9e33020c24a840908b13c5e369838f06a13c5605880c1044905f603386f10871037603080dd02fa01c23b8c8110ee13c4e19983509e2302041d74f0f816e02f40164f0d847e09043654f0b8e06062c2974f09893e0312783c6bf0d8a1452782c0dd00c206240384f03830214ba116c0f50275089e11680ad044d3c0636686e30e113bfe2c98efd892212fa77dc0bf04513be607183288a330bf434545138a321b042894ef78da609bc2ee4ef58a2a144c3788ef3891e3bc6033840108713bbe24784be9ddb079c2c984910b013bae03080e100e1099613c826500593ba635d870e9dcf1bec2e28ee590561fd641d87f49dc71aec770c6490e1d3b7e36486c103d207ac1ba4edd8df61c5c76dc8291db320fc41e4103820606aa76bc6db0df93b565dc83b515853b4e1db83bd15653b4651f83b514153b3e26884d30059) (ReplayFast.packedGroup 6 0xd5a830c09f20c1423e1da83b9077a24e4477888f066606941a981c507de0eaa846c42309e5422e37a851aa10b200c311507d899a13c2820c4230bb5328e37a815706e90b8665182e112be041c38786d11e922532170c2e11947421482042e189aa0b844b6870f1903214c039807700ea1b4c47783b307760ee449c888f117241f40d28ca30a9632041e983d10ac6024c06250898da61c3a843c2c5075d4216347898d0dae01ec03c863b130a40cc8405083930a42063278620a0ff16bc316507d877e06941d5906b8d7a1c3a78fc21d07e90b8678f894d020e41ac08382e11e3e25348248f4912be01ec03c85870aa641bc41587cf0ec6138c3578623130a41c622a8548a0df1a3c7a5898ca0933d2426a895e9e3f133478f4f598fd2161a78fcf1f1eb2223c0fd90489eb30b84347898d0dae1bf441987ef0b0e154c2ab906d12bd3c7e170868f131a1b5c2c68f1f0df90b86838894d020e1a3c4c686d710a601cc03b807b0df220ac41488330f461f6c3b18ed90fde416c837853f0e3216247ac895f077e07d44478125026e04d447781a5038e153c1d683ab06561b1c19f8349005a0ee41258457080622e44c282e1206a176c4bb506fa0e225343ed905b0f02041c347898d00ee01d42a985570b0a41bc4af50798b6600b27accf5920930eec82450778aae14fa82dc07700f61304267905aa0e31284083807b00f23d244af90710fd21f3c3b184e309ce1abc20a9076a0e3041c7a4895f0d1e263436b807b00f241c42c29079111e41f427186af0df220ac41487631db21c641df8623208a261283ec68f131a1b5c7ad4f4980ee01ec81284c31e921f7283dc63d0e1d41de7929076a0f316140fa868f131a1b5c0d281c700961bf4083868f131a1b5c429807300f601e441588290f9e1d8c76c84e30e32130435783bf0a9e0eac07c833f005a115c83bc623130941c62c4868f131a155c4af86d720e241d641586fca0e71b3c7b7507189aa154c083807700ea1e04837c1bb111e41b60d2854aa0d71fa43f587cf105a138c834c6ad0df9419e09a84f2a0cb16cc2d8802ca0c7138c2708107082a41860e5847703ea12842c6431f80f601e4310430d861a0c7a82fc72120bb1adc387505b8a82257a25ec6730ce2031482b84bd0b35416633980c4a0af086c10680c4a0ab20b476b5053826e0d5a828c3070d0d413e3768724a09b09bc1a8504b8d763dea824c86f026223ba81cc95f204a2532306c60d0e0d202e162862e8d1f1a3c03b807b2072261438786d30da21af436788ef129a25dc1dd83b3206a223c49c880b1e361f840d2902512bd40e634790390e1e1b4c35e88ef077222e4823c2c5075140e638786d311de0ecc81c5045877a0eec45c88ef058a410e19983a88d1f1a3c820c641130d40fe181903d847a0b3281dc63b0c8a261481a8976a0730f5449c5037871e3c4a81ac07b00f240a2347c68f0dda192431d88b9076a0ee449c88ef06660f54392872307520c0c24f8686a0671be4818c82d100d40be3ee902d905a1bf2815c07b00f218fc31b8977130a40a62d28622a04f04dc2785025898615023fecf29018a01f40e345e98ffa17a23b7c76f08b13fd60728ff4a0471dac3a75021836e021a80fc5b50c5940762b9901b89aa152280cc64908e9040e2a2810282e307a40b8815c829707741b1814a9fcf13542b0854884b318e47f3411d8ed21e3c39782590239405e01881b10111405635084be9f9316f47e450138bde17cc36550118da21c3a807c2fb06513dde206840b0d950bb603c82ed1eed40362478438a017133427750098ce21c82803c347022d40161988350a007018c0f780c4a0031bb42b587249fff07c40ae4ff385fa3fca7fec63b0c651e363c682569ee71dac7b94ffb8c6e3fe633486308d4b1a943874ff7819200c40354ff58b2608a27f9cfef06513fc61e980c49f730bec0f98fb89fdf19043874f0983e63c227f6c0df00e13fae102878781121d443c34fe9907e10aa7ecc49f1fb13c261838f089fcf16bc3194259882e09627f2c5b50bf93f8e31b86329fc31a8c25f4f959f2a08127ecc71f1fb11d5e16987569fbf10ac32284729fbb05343b8800e8d471a8c3874fdb8d9a1c3a7ecc3070d153f5e0a68fa503353f5624e8ef09fa71dac0a64fd188da1c3a7e7c6d30d9a0e8a023c04700e13f1637687209f7f07bc7ddc0f502b93ede0eb80ef02993eae3b8814c9ef718ec3874f7983ae05327b6c5d308551d1e3a3806a9ed7174c788c40108551d5e01d8233010e1d5c15e4ed39f020532203c40700593b467b5806a907f101c20286ca907701ac7b58f7890731bb42b58720906f136c2a747978fde161a0a8c7970ee205421bcc04b03863f121b8c3710d860de2417c0751f6d1cde02e8736904f0114038482583a23dea3dcc2f10f71208e03f8f10903f07447df481b80ce3eea408c1d11ed9203e03a8faa80d70164035419980ee066213fc05d04fd022e03a808a811f01d404742bd80f20af20cdc0770335067603b819c810f01d4043444b80f6112a219c05f08650a0e02e828282a3016c0a8414d80b605320a7c05b029d052e02d814a889301ec224408980ea0222046c075011920267698ed08fff20bc41147f7905e1ffa3f8c82f0fed1e8641d87a08f0320ec3c0472f904e1cba3c7c8270f1d1da641387688eb7)) (q (ReplayFast.packedGroup 6 0x448c2cb816d06de1334368851109de3bcc2f786caa2b712e482bd0570b35456640187dea2af1dbc23949e1870a0fd24d0d15713c226840898a4693c3043408a89e0a2af271450d810f164d220642d8865022a217243dd15710f6044c4405157821e043446d515590561fd42e151538cda45463758720a29f133437a86ca8faf1ba41c687088f4b106427387d30fae1fe43d285c70d620d228a6c419229716942e1514987023d3a8a3c6ef07ae1c928a2c4d50a92262c28d495f8aae257c35786ad0c3a201438a495f8aae257c89c5143883242728a0c39d0e0d44fe40a8696a27b115423a50398c9e169481c861ca2770cdc0938356a273155c29d4e918c9a16ac30e4e859d0a351421e8e90a26f348c7279135887a3942899ce4b1ca6186c72e51318fe2205a897c07d0102191c13a82e69fbf020c03e802500263f7c2384f218dd63c82896c10709c544ae3738f4ca2531b9438351278d3a12fa892c52320c1448e266856b0dda1452890ced90e2d4466041808104b201f401280130c7644627fcc6371ff1447e35a911d8faa138288dc63f0e1d44662158474a22f1b6c773511180fa01fc88851158a3a41f2889c5a50b89444610e81c6a21f1b6c7ae510d8986138a884c08300fe4422885c07d00fe071a884c4cf0a9d441e2a9853ca20b0e8483051038ff2170a7fcc08301023fe239fc6db06d21bf439f8834a20315ac2cc50ff897e11ca87ec5570a791f26041807f0f9143ee10a83f4a1f301f403f8217038d43de3ff8842a1eb1b9c2938708848b091412386caa1e71b2c12383ae8e570174118872aa1e3178c21950ef82861162876c12f06b143ae36e8716a1d3038c81dc1e501893fce07181e701893dfe0f2822b1fe640ec7e281e51efd439e1da8bd6a1cb0ed457150e397d60ed457d50e195ce0ed45ec50df97c20ed457850dd97d2436e1da8af8a077079481d483d907a20a286cc5a51dcd435e57a90d5876a2f92869c4c30a7943462e490cf9dca1bea866cafd21970ed45f650bfa17e2f22864cbcb076a2b52863cac5076a2eea206c4d70a16103436550af80c642ba859c4d520d9409e28e84cd204d3fce8598ff3074543162d285c69fe71b4c38786491fe5430e83780c500fe0eba860cbb7076a2b0285fc3b515a542f634990bb8e7620c285cc82b0f9e138a85bc7d1100d42d63228614a167079411586e70a461c141578708a1632c241d98b74a15f019c28950ad893a1c82855c4fb081a1c842f78438a15300c404450a780a204fa852c7510111428e057822aa1431df43aa8088a1371d1c3a940878f3e021a837c08106020312822c63b0c5d40ee2b58f7f85f60f9a7b8c05b1ee11dee0eb8ed30ef606627a4c5b719431bcc365498d8c8a176a4c5c49520dd261e0e88f7f029d0e0e37483830e11261630f8977877e25b615b83a892bf1f8442387df1006193c30e86ab0e2919861e783390751156e2ad86610e2924e604f81ca92333b6438a48ef89523c8a45ccfb90b3d223e0fa858890df168c2e248378fde211a406c52d0b311e0e09583528d1f099c1a8460d82560e541a942e58dae3d720a1c4d50a9504f60a1801502790b8603a80770d1e2634170898b0c1a223c437880d10061e0c42283b7077a0eec49c88b911de0e4c1998f1306a6041c0dd81f507ea0efc1e782e5063a246441b89870dbe26144a6c64f0e2d21be81d860d111e0b844c583b7077a0eec41b8939117223bc4c28393066640d41a8827512ed20de306888f05c2262c4298073076e0ef41dd8939117223bc1c9904506660b141a9835107a60ebc028826101ee00b40d585bb08ae18ca306cca1106e257c170898b214225b4306851f12991836347898d0aae01ec03b90770fb61fa42c387dd0fa20b844c5909b1272130c7a484e10dce149c437811309521064477898712ee0e4c30650a185c2148c4c5509b85c2262c84d852312d9427e1c18374a1371a3c4c682e1131601dc03d855720ee1f6c3f485890402149c437483785c2262c36688370e1d366618083e6906f19246cc82e11316214c03988b9076a0ee449c88ef0726048c09981a506663c4c1d7823d1e3a189c41b802c9b330b844c586cd1b321c3a847c6cd1fdd420e31b870ea0df102421c4ca199420b844c583b5077224e4477839320c31b9c384505b8d9a3b82650c8b90c92328281cc5c30fe2201a815c6c70bb53666324908f117132861708fdb131532064158f4a85c30b84415906e85c3420c4bb876305c240d44c242e18ec6366481587db00ee01ec170896d0e1e1aec3688c8120710b863b18d9920561f6c170868f131a01dc03d907712be423c45c8ca10e1d412619983ae994301dc03c86d311de0eec44782c5034a32826ccd08312ee261c3b187db0fea0b84347898d0dae1bdc03a909b12da41244a6905b09e610542e186f90b4220c481d873b0c2a12a4348864b0c5a118c22d8d98a093420c4bb87630fb60b84347898d0dae01dc03d90250df2257c847883308aa22e481d87ef213a105479290610942223c2c3858d0aa606e48248548a13b1f3c3fa85c30d5e138284dc7db05c2426c4a6905b0a3a13c284dc7db00ee01ec812895f08aa01ec3ed8077204a3f9c4af5099899e13ca841d06f10561d8c84b868f131a01ec03c863f0c72420c4c350978d9e1c3a84ac27506ad424e13a90918666) (ReplayFast.packedGroup 6 0x7741b182f10f7234340df81bd19d233c403a80eb0e61131613e84c500c2019c63d8fee898b0524033827d00c2355c29780631a0212a425090a102c207ec678889309da04dc47d83a10772230a1d0c649013e11da13ec4a3095612a40a4843f087631e44c986ff105620a441987cf1db21e9c3f7888112a6139c2708589020e1ab435984c7098a130c0fa89631d860e840b0827d10e10e8642b806500c6018402b8d0719f615d44ca87190e2a074c178875e84fb057c42b81d11ee205343ba87bd08660e6c1c583a1123a09f48bc4ec380c6018469f818d0a5d220621f8061110245cc69f4881855e05242548c7913261bfc41987ef10561f3c21d843f00c2350c6b4918d1a9e467467b888122f6018421f85211ad12206030843f1ad210ec25184a9029214bc4a9815f09c22204261896298f310fc0308c790c82343e63f870e910310fc03081491ad210ec6a7919d19ee463463f8ec31a1e22040c591830e1d46760c384ed0a5d343e0e8853101d62e840a68d0f0eda151c3e291991abd465e0c5822a8ebb1d7422449379f3e1bfa45bc937076a22da63cc43b087e465c63c519b87aa1c8a63cc06118f23fba8ccc3fb0891465e00f80112312183c21551958dda358a8c9c05706c60bc44268986a313190480851738da23fbc21f843b00c234dc276806319fa33b4254814913261bfc41987ef22e645ee85081610b1145ce0318061111e063249fc83303ea1fbc2c4486180c201d403d8ce708c634ea0a4c86122f60524381851f00ce018400f8011127e34e48b99186927f018400f8011087e10ec8c4485da30e34e21d0c92f095224fa0a4c14922f621841d0851f017202ac0af822b0036004442e8881231a05848c7813f072e46460308d42a31f018467b4da3871a368a8c6c06300c2342242ec06700c610fc6fb81651c590e866d383a110b9263e320863b131d217642e8da690c71b8c383485d8292218c1cb885ca317168c2e15189a2e634da8c1c641214136ee0308d3699df019c677843f088236ea677c06700c233c421d8cee9b53018c0308da8829345ec28f917b23061c0c030801f002218440a4842b231625248c48968a31745ec00f801110c2184421587030952184c030895312f6462620c8d36829321848c1861122f61c0c00f8011085646220a3c149028e3dd28c4c067230f10fc2208e7a8ba3007c00885d10855461637483890e0d3b0e03380611d8610fc6b651838dce45028bec11309cd45ee882886120c20e7405c80ab0456019c030801f00221b9c38286130c2242848bd8d570876352c6b5842aa2f7019c031843f1be6059471450a190d212a44384dad8e961d0c13e875a9ad71b9c6b1492580ce01846b585e31aad218637388610e0a0abc4924d6380ce018c2668516924b4184430c861124a36b46b14da99b3e36a4676806300c2373e0b08cfc9b53018c6cf80611a21367e6d4816502ce367a6d4cda902c6373a0a8c151050536b627e86cd214236b41ce91718e1e45ae05d86410156192419450a1817a02e42c0853102be1b340558063045608940d6870f1c3a0e748b58db5038606f48b88ddf1b12381c01880c901de075c850819aa2e3018469e516b80c6018469e8e3382c6377a6b1c51f1ac5387605e80ab0c8212fa6b1c6cd0dce358c3838e991bfb02ac05e8fe09b5b1c1c05e80ab22d645f26b1c92500c21b3405e80ab0e0638746d68d631b5f3fbc25f4dad82be006c0088dfd1b5e36b26fec0631bf936b60b181651b5938760af80b901560e741154daf872e04fa492cdaf124a2184293886910ea1b742c387e71db21c5432a861310e136be49287030a4e21b43028f6122f5249629389248f2f1e5c38c4925924a369e37387068f2f1e5c4234da38dd21c1a492c701072e45046d348618dc6149c8b88703072e45044308da691db004400e86450c9209ea430c8ed10c245c4371870322820e5c2938da3040224944724da38dc645c4381914111da21841cb852711ae249628f80610036004409f8925022633da476c8610172149c05586e322e21c0c8a0822b1103018468d48618036149c0089171072e147c09f80b901561b8c381914104560e34031888111da21846d18da790c621761d9885c9b4705940b38da690c3006c008813f00ce01940318dd51c5a38cc7088daf0bc6058c71a88610e3e0d8c70e4881817a02ac0319177110212fc8bd8e2f02ca059c6d148ed926e0ecc476488180ce019433685fe90f721ec440518180ca018c1ef833906f524964328949040224928b8cf6122e145fe033806300c2377469c81651c2940ae8158350a2e31b8c383801f0022184c308842b017a02ac25f9170a2db45b469e517d80c601846ef8d3d02ca385a8bdc86910d63d64432517987820d9a8bbc06700ca45d62d685fca2e71844215517180c234f4033916f9d1245b621e8e7ca2d7184c25f4f59a2863d62893c0bd0156449a8b4c6c50d9209228b3c3390755459611882f30501458e7878438a2c3127421c46358b6a18d20c9c0e307e208a411185910325457e3778722a2bb0fbc1d4512381ae06fc050501d89ae10443654fd7889a40725d0c1d701de06bc0b08fd6923f1b6c36c9001107215ac1ea830707be0f8c5d0891f123a2ddc33f80c5076e456c5184ef38da63b822f7c2210972166a1b7c56b1072400428e91152202))) (q (q (ReplayFast.packedGroup 6 0x449c4ba86bf0c5a39ac32e896e92330ffc0c984ab00ca018469584c50bcb32344b544c5829225cc2f285e30df24654414891912e90ffe0c984ab017a02ac03280611292131469583ff1a9610ec20c8d611ad225a449284be87ff12ac0a48973129210541ff4925a24e180c492896a99f701846b444c5895605244b98193087a25241ffc3ff0dfd129621e843f017a02ac0328eb31d5a397c67d84c5097d064e255823b017a02ac0338061094a36b44a481931aae3a9c22084191d763b044b4860f097d064e0a4806700c214bc0c38d39230e064a6d6cdcb047636b436884a509563704739814912e6019c7f789710dfe20c439d869708822202739c067230e25ea6e5c06700c234e46dfc2af1ab536b680584a5895608ec0338dbf094a13b46d64dc9855e3a2a252c14900ce12946d6ce8b055e3b02252c01f002210ac427806700ca018c0308057233a3c0c69c917f1ca2377470a80d103a23a3c3dc8e390e961d0c30786070ed625c44b5814f094a36b26dfc1490476007c0088dc9085636fc8ce81929b7f02f405581491b7e12fc033860f1d81372611d81491b7e02f405584bf00ce1b4427686a31d8137060968131110e0eec4724dbf80ce3a248ce8eba847708ec0338dc5055e36ca1ffc82b0f9e139a1b0c4cd09e508ee11d843f087a264c1b08dc91b8e372c2c7898686c308ec21e836107fe264c6fe44c58bc618244b543ff887e0abc6da4361847610f421f836087fb181c2154361932644541b084c51b810d8688a899306c213146de43619326163c2628dbe8477463c03082af19d908e611d82390e6500362f182f31f163e24219800d07fe0ff4398836506c2398e37c87331051391620a85a10b9a170c4b44e29817a02ac70144ab8b0612aa70ccd651c3a4042703c6a71a85343e37f8872895712ac7038d0e9c1316b42eb4db780ca01846958d23233a3492687cdb71c3a01846874e07817a02ac2558db71c071a9c25f4df380360044844813e8f831f044194db780c205fc686cd3d1a0f0abc6b24ba19c4226561f9899480030bc400044ab974212aa67dcead224e3ad2678c609097d32363788d6298f305248ce81870a5e1b4463c843d0bfd31e60a4852f0da2019c4c38ebe895705fc25580671d7e387466a870e895705fc21e84ab199a17fe4c38eb08957052425585ff233a05fc7638e1d19ba1c3a2ffc17f174217fc21e8993130e371a2ffcba100ce37122fdc5ff0d7e17ea5d0c2af0955265605c80ab232d264e00f80110da21b3c2158c8c931f00c440c44ab82fe02f405584ab1b6a322c25f86a31b6d12ae0bf84ab131e06044bd498f82fe330474b89879c3a1c3a4bdc14900ce14bc27686d122de254e6fe88b68957052403184ab02be45fc21e89530a5e13b46ed81651c25254e6f081651c3112ae0bf80bd015612ac74b84bf0d4e3a7a255c17f029202f40558067095614bc36884ed22de3f8445bce83087a3a3a255c17f00ca018c00f80110a42064c21e84ab197e3a6472a8ddf1c2e39f474d84fd09ea033c0e8842b0f72173471d86cb0e961d0c3b58811029e03bc1b18e07074a39da3dcc01f00223db2255c0bd015612fc21e806500c2007c00884ab085621c430782b51cb609ac35083231d42178c45b44ab817a02ac25f86a71d05064e03381931d11128e65e870e832702f405584bf00ce32f4352417f8292019c032806300c2007c00884ab04fa05fc65e8d391ca2377474691871d163a3c0c98db309da14bc781842b02be13f427a8e150b9a174c0e886cb1c721d2c3a1876b1022053c07783631c060e9473a419382fe019c13e80611a723a340318ddd00ca394425580b9020e058c07587b90e861d143b58751029639d44a98d85094606340c981bf1ef2380a251c27d00c2019c0bf8d3900c637740b181070945254e03080671a7200cc08380b900c602240d681b7032638523dcc06100ce34e401980631bba058c03545d18062426c04444c58ba21c3a0bfc4c5088209f4254817f02be1ee2449c1651c3d1ee60a490730f721b443878641131e264c4bd85a522aa1bfa3dcc067003e0044297842b1d4d05fe262827d095605fc251806700c60abc6fb8ec11b8a062c01980eb1c5a19b676888108947110413e84a3095612a40a4806710e61bfc415882910661fd476c87ef0b1219b4435889312a614bc3dc8ea692a7133484648939d823aac211852e90e3180c37891768cdb21c48c5886d1126192c3368875123b1b5c38a489380ce019437886010b42170a3afc4550c5905fe262844104fa128c255814902fe21cc37f882b105220cc3e78ed90fde1624083806709ce21943af84ed11030abc755485786c60bc44c3475f80ce01940318df31cc646546b188750daa1bd48c9871882ff019c00f8011030e05fc7608ea71c521ee43af842a8f73018c0338df303a2019473185d31c8a1d2c3a1876b1022053c00380ef06c620947048ea305d60e9c739475f80ce019473180631be602ec05c91951ac61bd48c9839b07ce3a8a262c4a904fa01840338d590ebe128c2558d57098a057c0c3818b19e23454030806700c634040e880eb00ca349c05e80b91ee20bcc17582f11aba34c46a3871f0b0214c41d38ba11a191d7e030806718f63fbc42b44c580ce09f403080651a4e018c68084a3095602e405584c51a2a089411583ef1a8e) (ReplayFast.packedGroup 6 0x31e40c9806700c6006c0088187055e37dc75f81df1c3a21542c18e2d019e059403587490f1608140d6851d027521562ca8e1c90a3216442886ff105618ec3b1903510a91ce626284a500ce220473d45cb87de3dfa272c8310dfd13162528c7900ce018c21e843f098a13942e5916f19e2376a2e5c43f087a129439c843d094a172c63c843d094a13942ca84c502ca17961578e248b97018c1578dec89cb13140af843f087a129463c806309ca264c2e581651bce17946f645cb9742172c4c345e5817a02ac63d84be89cb019c8b78cbb12a5131621f843d0326129463c80bd0156019c26285e522de22dc70184870a4a13922f2cc79094a10f421f85e5030e14944c945e5894a10f421f85e5124212dc39cc7391d6124864c9892119ef0abc758492180ce019463d8e610d4217ec4908eb898f7172c3514993932636f46fe8dc28bcb064c63c84a5087a10fc2628487017a02ac27284bf1b7a129421e843f017a02ac0c98c79090e131427284bf1d62154c64685e518f513960ef85830a46147443988650dfe20ac3e784e5098e130c2aec14d0aba1ebc3ba45e58b963234033806500c61bc428d85fd09d21c0c67b873d10e513162a980bd0156018c6ed8c991bce36846f68703030e21cc2f284bf0dfe20ac3e784c50a3a33de0c3801b002204fc432834b191a1bc427284c10d95131630a851d098917960c3806300ca376425b869d1bde178c2f2886c99e30594669c5951c2531ee38186150552263239cc43f087a12941578e7c894b31ec63c84a50e71332e031806103aa077c67c4739999631ec15783fd0476371a258c7390961332e665843f18f601841578cf6999731ec6658ccf80ce0abc6e2427f846209fa665cc7b094a31e2664c6550bcd1cf639e86fe991b019c03186c50d7e146a3e0c655078a43aa221c7c1088512960c384a498f70ff411d8c7900ce01841ff84ed19da36cc21f8db498f3064c4bfc553215d2496033892512f73a2c4b8c43f1d2d224e4498cfa92d310f47594957999e11046644893887e3b1a0c9c1931126255c21f89691d8e0abc74b4969887a259c11d8e7f055e3aca4b3c3fd1995255e0c9806712ae3b024acc2eb1f0d255e0c980671b91252674e82af1d9520f641e8f4a924b018469f4893832601844498d3e9243178c43649198c861c3a449c19300c2215e1578d688a57119c256c70f07fb007c00886d10d9e10aa11dc4670e1d064e0c9806107fa08ec2c78d41055e35b2252c4ed112508ee11d819307fa129403084ad0876215c0c3852b18ee34dc488c8710e1d215e030801f0022244442b8d369127224c6f9491180c217fc449890f855e353a449c4ed10e1172e00d80110da6172a2ffd08900360044808813e8b971b4409f44ad87fa018468644a580c20ff40338d5909ea1292255c6ef230112961fe806100ce34e46ad87030326356411d818718f6006c00884a50a3a13f409f89570e1e0d2c43886cb1a92172c20c897e894b12941fe806100ce064c6ac823b00ca349c0318d0109560d941b186f9105620a43e78ed91ea214742b58959221a259a255c06100ce34e40c380bb0172006c00884ab1a8e15ac28e813f06fe0e3c1f344ab80c2019c69c83bf0ad6061c03280630036004428e84fd027e0d2c1bd890f12420b9448844a587fa018403381930ac235621fec193047612ac1fe851d087a110420a806700c612942c785951d1a37d47158cd3030e0594432870f0832191443544a580ce018c00d801122de3af46f881870b2204fc09d8e27069e06b4067816503a2129472143fd832608ec033801f002212b42c783fd030e14ac2ff842b10e2425a1fec193047612b42c78067003e00441fe88570bff461c73e43fd8476064c25584ad0b1e16442ff83fd0a3a033c03380630036004409f813b0da60d3c0d6870f10e2246421f8de5112638fa48cc0cf00c6379c720889383a21292438c01f0022191421545ff80ce007c00888710bfe385c21f8e1490e3387c21f8e2090af13b4262842a8bff13b42158187098b19146f944ad8a3a0ffc75b82af1d010ffe00f801107fd12967ca874a87fb007c00883fd09da0ffe839842a87fb019c03183fd087e3aa46f2859111250ff61fe8eaf1bce16440b28e2087fb163c2ca8deb02ca388a0c9c23b095605244b9819307fe0ff44b586d90df220ac3e784a5087e10f4262897b0a4212b2262c063233a061c29788690da213146fe8de702ca2e82262c1870a5e1b448ce85fe894b064c0a483ff0476018425282af095605244b983fd12d60ffc36c86f910561f3c0c9823b00ca018469185e31a8a449c69e843b1a6e13b4256c4e712910ff61ff8193095605244b9884f047602f4055806700ca018c0308057003e00441fe84c510e210548ce84ed1b6e350467e8f030a5e10ac3788d1102be180c2e684bf12e2180469e84ad0c9611ec42b8d351dba1c7c4ba48718476064c1ff84c507fa02f4055806110e234dc21d8cf11a7921c611d819307fe0abc26245e5817a02ac67844c587fa052403084a5894a350c0c3852f1a9e10ec70c44a580c246746a143fd817a02ac033801f002210fc1fe8c79116e3a6c27684bf10e210aa1fec01f0022129427683fc894b10fc05e80ab00ce182425f82af22dd0ffe0c984ab07fe246421f84a50bca01942628e691cce46546b18e1d08b6)) (q (ReplayFast.packedGroup 6 0x46e033801b087e45bc04580c91b1232fc7e8408b801a00cc035801b087e003401980bb00ce01940318057003a1d0c3a287b50ea2046c45b8e5b1bc63a6c075845b08d23a546c6848107f6112c04584e90c2e0b3c1668e70823705fc295811b07fa1184387411b801a006c21f80631bbe03ac0328e550e8a1d9c3a1803300ae3a4c03d83fb0e5613a471d8e6f0f72137c08c811b035a0d0c16f88ed08e514ae0bf852b07fa02f405587b1110d14ae295800d00c61d0c3b5801b087e385c6ef890f83a22136075814c8e73077c0a6417f8e861dac00d843f087a00340318e7f1cfa376c075817f0b2a2044709417f803610f421f8e291cf9006e05e80ab00ce372c00d8739197a243c0bf9187116e3a243d8c5951fc105fe03387391d1e1ce46e5800d00c6019c6ee816301d6006c48789531d1203440bf85911d1a077c23e87b1197a0fc48b8417f8e72372c006806300ce37740b180eb0036243c4a98e8901a205fc74681df08fa1ec405c80ab07e208a40d6814d1b961ce4033800d0066006c0318ddd02c6243c4a98e8901a203ac3b687710ece1d2408c874b09be1ee471c47b180c6019c6ee80651ca2015c1b88e7505e20d8c4268f7c82ff1ce4033801b00c6377448789531d1201947288553029205fc4b987b1077e0d8c1b889148f63019c0fa8e7507e224bc1f587b10dfd254e05e80ab12431654701490f9b96019c39c8cbd003625ec74f88878b2637f239cc739003521b63518efe8b27164c857485590aa1c3a39cc86d0e1e0abc39c486d87e645aa428ceab08823afa40cc2a10bad1ce60338cd48037019c00d8e1500ce0abc716401b9032372c067800d0066019c031801b109e214439c8ddc90a3006c4278dcb1032003406780330e722142427c583109d2146033806310a1216e0e882028037006c6e5800d00c6019c6f880eb02ce19b606780330cd92166067806a90a30abc6fb4819801a06b40db8067103236141578d969033006c6e5885101560044050864900ce118c40c4851815600440508649095a11ba39cc1d10e711d1e42788868bff07440678738803717fc0e8806300ce07546fa8c9b1b9600340b38061020e1d1c387858f0036063c23581cb10b51d1e0318067193602f405584bf0d4637da2ffc5ff017a02ac25f8e1d00ce1c3c3538cd48bff372c0068167019e00cc2ff87470f1117fe2c18dcb001a059c06782050037019c0068dcb003606dc0318d7301d601946be8d8502ce033c019885908ce363c6ca8d970b1e1c0c2ff845d0552181c6c9806b1af221441fc872b0e8521660338c850e1d006e0d781ad0172006c42c81ab08be019c7e386bb19a2163c2a4485980ce32947e3484f8b0a05fa258c1b709610b7e055801105be0282274c079046e1cb2258c0cb01111296157885885a700e40d98118832706dc7f540378d8a13ca006cc79006e0b4c00681931242261a1f7c3610a5d064e05e82d30156003425f803700c2381a006c037094a019c030800d1a7234dc21d8d3c801b129401b885912a60b4c63c81930aa6019c032806300c2015c49081870e060fbc2978ccb09d2243c28d86f10dda264c0068d5d1a4e355424582f301a61614427896b12ea1954258400d894a00dc4a9885918f224840c387030326154c033806305a614bc274851b0de21bb44c983ef121e332c0328061090e255c006843b0b0a34946a885e312d50036032806100ae34a46b385e312d621b44c4885303fe00324c9c0bd01761a34841868a921f019c0308d131a2e10ec68a485980ce01846ad84a39a9e10ec6b243ef8326154c0318037094a254c63c818701720b4c055822b07de08940de80671e1613a428d86c307550b4e01b84a518f2019c03082d3094636fc030890f00c221642ca8881855e346a42cc43b0eb3018468344a385a600dc2528c7900ce018469c8d371a2210ec2ca8d3c85a7128c2c18037094a064c033806103aa0b4c63b8d391a6e121c6a1843b07ee34f42af87591f8e339a3acc75900c2015c03a80cb007a1d9417882eb1a6a34bc04481b10f5f0e9c685455f80c2019c69c8487017a02ec3de87af0866157c2ef85e30e2221646a242d3894600dc2528c7903262484440806700c235244c98ce9007a032c0ea81f50aa60b4c2cd499383ea154c417cfc70b350b4e38780bb00ce018402b801d0c9218ec22e82cd1aa634c424182eb105e0b4c1508d1e910331e428e81930aa607d401b89930b3601845d0846b1102338a63dc06700ca1bc42fe4ba198f2061c0c9801b002204fc1a5855303ea264c2cd80bb0156007425b86490c760b341d483ed0651264e63c803712421c3a4abc06300c233fc21d8d0292a701846778cf29243018400d80110da61b446388187027d2206252803700c2243c0c9803709460a8401e80cb090e075405d806100ae00741578c7f1a421c3c324863b059a34cc17582d3105d216634e868a8bff1c342cd86a3216913160318061055e3422251c03700ca018469182af1a5900de0338065098a00dc72882af1cc900de2628c7900ce00dc25180670bfe323c38745ff830e17fa40cc9570e1d1ce60b28f9500d500de262803710b2333a01bc739006e110426284a518f2064c05d806700c6015c00e916f1bba117442a81df1d0e45fc70a86490c7601ec24180cf059a39b4175881890b31ce401b8441098a) (q (ReplayFast.packedGroup 6 0x2e6030806318e602f405584bf0d463422052c0570036003405280b9087a046c019858f0b2a160c031870f1f8e119c6e88deb1ae2033c0b381d50325046e03183fd193102e602b84c50115029602b801b001a041c032811b00ae006c256806580c6255c21e843f1bcd015e045801b029610f421f80a519ee015c05c806510aa165436886cd0a5d019602b800d0296058c424801b087a029405c80eb0116041c05e80ab00ca053425f83610a5e1c0c0a48e251cc2077c24380cf1ee20bcc3508eb8829b00340a58163003610f401980a5017203ac04585830b1e1794067827d0471052e052805701720034045801b029a058410382810b2a052a140c08b014a1292103c10707de0184366870309461284103414d814a015c05c808b003600340a683ff0a5e0524140855319190ffe083836085030184381851f0946219470e85d510d610646a7414d80ae02e40a6852310e5053602b80a5001a03ac00d8107222a219437f882b0f9e053421d847b0232160c03088670ac235340ef855c829b1bfc41887bf088a015c0068107222a219420c907310d5029604582af0149046626184e0814b02941fe80b9001a053408c8163040f01846b288551a35046605c81190a3e022c05c81190e020534052841500ae019c03188650a4621a40a485530a36130427087cf0fd2163208cc3ff00ae0534052820710d2343c08c8832829b029420a8057001a03ac0b081d10502343c418814d0f7e1dc43a4844500662162140c3fd0172147c4884207801a041c88a41b98e821c52052c00d014a058442780d303a2006c21f808b00c20a041038ceb08c6357c0dc803f054234820dcc01b07f6018421f80651a5a00340b081d101a6213c02b884901d6022c1508d210e561e140dc8204850300e40c9420780ae00340528161109e034c0e880eb020e081c21185d3029a3e043c48205035a424443d4207801a02940b08057109e21a4083801f00224454215418f8f260a02052c01b01720034045810707fe44544ca843f0295015e006808b0172029402b818f0316057c075814b03a2034c427814d1f021e2410383b70409063e3ac83fd0d4a063a1fbc2af10310d962a381aa85bf1aec35b851a80af0294045801b001a129403082af18fe063c3508d6f00ca019c2fd806101d6019402b82a11a5a353c69085e307ee010411888530e6a45920c7cee1017602ac1cd83288297018444040a58172022c0c5801b087a052c0c780a508d21792052c18f0172022c0c58065014a0abc70840a5831e006c00680330172022c075818b02be0abc6bb80a50542382a0c7c14b003610f4006815f0172022c05e80ab031e387425f82df08d21a9c666870e85bf02f405584bf087a0b7c06786a71b2206dc2e842df87fa261a0c7c1d1019e00cc0af80eb0b06163c13e8193031e1ce41578d9c8473074407582391f021e2410281b7055e364213ec0cf08d23b4411cc739055e3ada0c7c0cf1da105fe03a807b1afd052e00d800d0172022c0c5815f029610fc1578e2e814b08c403a80c90e961d0c3b587910e56053421780a50501052e075866c8173006c05c8893055e022a05cc14b001a02e40b1801b087a00cc075810700ca018c030805702fe063c424897f129244542b5856110ca21d443384c309c21f343ec853b0a7a12041fd81d7029a1db43ba87790e5a1ef421986dd04723f2c707417f8b26052e00d80b90116052c1578892829710f44b3898682331fbc2c640b980c2215c045c00d00c2022c05c811902c634fa08cc0b900c6378205cc00d0116018400d8063017233f464b843d087e376c11d8e328173003404581630172018463b800d020e022c6d4801b1b76350c21d8d3d0b2a37f205cc06500c2022c00681631a4631dc11d8d3d02963474118811901720184045800d02c631dc38781070237445443840b9811600340b1886101d6041c6d4815f003602e4055806100ae08940d6811b08da11846738d3b019a02241fd8fa88297022c0068163054a464208dc061011600340b18c770e1d0466030808b001a058c63b80390082339c7e88d3681170034030808b23220b7c030808b001a046c4928d3d003610ec69b814b0eda1d9c0bf8c77122201840318cfd01d6041c05c80ab09be04640d691150a4208920a5c17f0116018400d811b1a7a10ec69b9191124a00340318cfd01d601946918067029634d439c8d410b2209f40a48973107a25d438f871d1a8a178c4b586010d8e39141bb87f9122a20c41b286f882ff022c030811b1a7a006c23d800d00c633f40758107031a344442481d101a6213c769817e85bf00fc1528d1c82ff01840318cfd03a2019469180570f123e2c10282f105d606bc69a87af1a5d046e0308063011633f40328d230036046c6a18d371a7e0fdc0bf87750f7a0b7c68881d10912160c2c7855f1a8112260308e291a850b7e00d80611a6e0fdc69f8d4300ca348c0338595224e3a1424490f082ff01840458d431a7e05fc2ca80bd015612fc63b86a282ff0184045800d00c633f40758d1103a2053208dc061011631dc05e80ab1b5e0034030808b08d2339c01c806319fa03ac08d8d1103a212c47698752823716542c9408b8036019c21f808b0192046c45b8e9b08d2363208dc08b019e032400d843d017a02ac08d86a7097e05fc2348cd31cfd05fe6ba85951b15) (ReplayFast.packedGroup 6 0x343668685c49b7f0c641dd8dbe9b8b12dc2cd4dc3870a17426dfc44d077a35dc38786bb0a96069c6df4dc18fe245326dfc083112a0c9a6decb690cba2d6a6ddc3251f6535d66ba8b209b6f3d4c5ae4db38dc61c824fec3b913f9284e4fc83b5142536be18c83bb112235da6d6cd95142936a656083b9165536861dc8a0c9b3b0ee41d989fc9b2f123424c860f0d511e3e7ed827c84af1e3c12b4d77876e35da6cac3b913fd364e1d98d9187722a9a6c7c3bd1505362e1dc8a089b130ee45024d858de617426bfc3bd151935f61dc8ab09af30ed45464d77877a2a026bac65d163135ce1d98a189ae31f5427344118822100c6b6c60f0ba935ae1d98a3a9acf13740d4854a91230f544484d6387be358637787249abf0ce47a44d079a0e2d8a6aec1a5125d1c0638087249ab341ac1d746a58d4a23d26abc6ed0d95355624684be9aa71bc4300473f865a1cfa67eccfd147d354622c848d08ed353606083e69a9707f44d14d49884a419a1b8c38506e1351e40387f122953516254858c9a8305542894d3b8986027c68e4d3987662ee269ac3b3178134ce1d98bc69a630ecc5ed4d2f8766277205ec01f017934b62618d1c9a570ecc5f34d2989ae00b2693c3b31765349625b85969a43044c7ae4d1f87662f2a68ecd150dfd346e36f83c50e2d25ae5a98b6912d62d22109c213027d02f605e84589a2f104422c4d0f87be343a68ac82b10661f3c3f790629a2710541d04d0f8dde1ca2686c7d50ff5342e37586009a1328741db8b18918b23144214cff8b5a33fa1bac37503d203f40d54d07878a2c22681c2e31689340635984e299ff181c2fb486987aa21a267ec3bb0766290251fca23076e2c7a48aca3f122933ee1e7916699f32e847a54cf7a1021b5c819496b92d63262679c82d0dfd33c641586fe99df42dc2714ceba03a1162652c4a10d2123b665288ec90d70efc0cb83aa90cb21944354ce986560eaa673c76319cb20543484ce389521a42669c6dd0caa1c52535c3bb14d533461dd8a78999333246074ccf8dca17da665cbe30caa2f7a51fc3bb076628fa664c655181132961dd83b314853276327865d1815269e08a8113134d326e327865d16b132662619138991f130c89c86d7205d32360168341190b13643654c799e6e1382606d05d20112e8620c8995a13a20aa4c9c557107926261f18890930f0eec513497f876e28624bdc10f1eb925d625b876e92d7169484287de92d30c048ad906e92cf3d6c273495f8c9a30324abc5ab0cba18924a9c64f0295252630385d6925f3ba42a549258c9e3b7248aca21076e2c72488cedb1dad23b651283b7164109de13b85da918b20b47a548b78caa43aa449c1e10189224682e8724910f106486248818832434243dcb1710eb0edc50d487190e20eec1d98a3290e328541db8b1090d7287c1db8b1a90d31c9c39286eb07f9219e371872490cb0ecc1dd8a3c90c30c0c34448598dae1b6c58748579e96215676b8b0e90a72c7c58d8b1716423d2c2d290310c45214628090aa85db0764176484f8dba3322070c0e1104d090e250824285a703b416944e980ba13a2425c9691d812126327895e903f1b448a7480d842e203240cc2fb21d11dee077877a901f00e4810436583da0d92258c03909610dbe376836e8f7f0f147a3417181fa05c23dcc1e71fe91ec602d881e8f5f032440747898c7241fa3c2c51f1ad51d660959148873f0e7c87a410383da040a314c6291e551d1e0d2854c8e8306942a586c9075d1cd624d80c48e3b127c295c30301890a2e295828a8e070ecc1dc889e8e031b0c1d446a587762242342c685116618e445f46858c8e18f44bc468387aa413a336c21d0b3506760d2819c8bcb1b0c78d452b8c8a14ac32483b9116514ae29586490c82174e1dc88c48ba30ce41b9452b8c760ee432488bf206a16944038763105a1fc440a914d0b860ecc4518415113e1bfc465839d0a5614a4457859389521a5a2afc39d1ec1157630588628a5713bc360870885170a2c32088fc8517212c039807b00ea01e431d88f50a560b842ae8621210240d4311864b121623a42d086eb22a2191c30385f90bee1c8c145811b093607cc06280d91b05157629582e10c7623d43b188150d26192c327890b0dd61c8c3248897076a0f5446c452b8c7623d403d864d094a3a42262c6eb233512b61eb915e894b1d8c40a869289471bb439144899eee4032222c5af0c72175a000c1d102ca0002217c69721761bfa1ffc33307550ff624c83030c561a1a17fc05102810a0674a8ea10c3639c213ec3bb077a2a42121c43f10a1021e018808684731724103d1310d2506e60bd80d4833b133c2a541938d9620fc0a6c5b90059052e36b81b8823b17b48b0411b84860bfa043c0c9010e01aa05cc63b0b76114c31640ab8de217da052c68301861a12045cfa50339019602780a080c7010408e4057809201c200dc6d90b46455437d400d801a015c00d806500c610fc6fc843d1bd2119c64e870e80cb018c0308d04801b018c03080570116006c052800d00ca265467c4065887a046c03180bd0156019425f88550d463752032c43f00c60192006c0a500c6015c045801b001a10f421f811b130e01961578dfa801b003402b806300c2019467281b703ea029408381cb0e8e02e4681406580c2015c0318c730036029405c8fd100c9))))) (q (q (q (ReplayFast.packedGroup 6 0x2bda73fc645202139f602580a09afb0ecc6be4e7b803630aa6bfc9571afe287a710c2990bf52c7e7108b1e9cef2e445e483c5187539d62ab87be9ce71bcc2dc86ca9ce3012c06c80a09bd737ac5454e6f877a2892736c11b075137be6f78a889cd70ebc1d583010599399e1dc8aae817b462405e4e658672207a730c3bf0759397e36383a89c8b3e7c37e4e4384fa288a720c415218938ae37886ca9c473b647a34e078da224626e5c5570fba210c83b886b90d63d42208c63f0821365e1dc8ac6817b0c8c05e4d8ba0d60ea26c4c0c5059a0f4c1d4474187ce0ea205ec741076602f41dc8319154d0ec619c83b09aef0d041d44c8fa19e452a606c64b10711d0605e8b1106321ad61da8a82817b1ad460680bd0e8228fc6be86b50e8202f46068b19876628fe6e58a8c8e831d046068c8e942710644fed14d223a1fea05ec0bd0e8218fc6cb40bd8c823f6c05e498993fa284a05eca3f0e821ad46068b19191e02f422c802b080635dc33982cd131227f61d983bb13f934be1dd8d889313190438787010d7a262486184bb1ea928fe3a086b5181a28fc647c3d50e4e1c0424c86731c0e116251fc7410d6a323c2d28c0d0c82454c05e8083088e34bc22c802b0806362c32586730c3a0b344038701105a0f8c06284bb1eaa28fc7a98d089b171ad46bbc64120bd34be58c86b4942735dc5094c0d8c821d0405e8083131230341864c8f9ac6454c2238b53169a2c1c2d586ed0e42192c76b882b0ec6187258cc6ed20111ad632086b492af0ee41dd8a088f1f0ecc554476f96320ed454546b59fb61e3c35a876f0e8212dc4ab831913b6323c6f24d2b8226138a647c4b70dae323c6908d2b0cda362a695c4b7191e21942cd82171a5d323e50f8a8d0cda372a4abcb6314f219b4695476f8d6a1d0418c844712ea276c3b78c8f12ae311a647cc8f1bf51dbe3b789da9bf70ee456d49db959e0ee459c497596c625a61dc8af692af323c429c3b915e91dbe5b08c8f16891ad67ed87411b2e1d0435a84b70f1e0c64429859b0ede1264354896912ae368410e8e1e92af111c36b8f4b10561fd41d98975042e08743048dfb1a42255c4ed4dfba29a2f024bac97513f925a66fd89689c3f0ecc7154dfb843a38524b4c3b9141d214e18c86b50f1e1d0478c8447096e166c3b7849910a6288c6fd8a9090a7387c4298e228edf02f404184590ede006406b870f2246028435e83af075608344b448538dae3d2c415870f0fb61d8c4ab86bd0d6e1ae48128197075e0eac15b811b07e2214c814860121c9388e5428a17043a0ed45894e1f9526289410e8e109bf70ed410e8b1e9beb0ee450049578b56130c3ed8763104240946fa89569b6f0adc1d7496b9c3e2c5239fc65d0dba1c5235ad0970f1e1d0422383191c461cfc4b58db71c82390c26186b5077237ea35ac5a50fbe1f84401902907720adc3308aa3065a1b7c35a4e4387722b4a720c3b915d136de2238e391b6d38fe1968e629c770ee45644e398dae383e6ea86fc9b6f361464783b915ad36161dc8aca99330a346c2496b8e7e111c6db8b53167a2d244b585a5098632642ab82b70fba1f843308847161a3d1c36f83bf1c1e1ffa6dbc4471b6e38e471d8e33150d38ee26185a50dae32642ab87dd0fbe1f843ff8803108e0cac81489771ea138e65428e338b4a3d2c41587f50ec61714717c2d1205136de2238b35191e2d0239fcdb71c521cfc716c3b915f91cfe78c84470e7e38b26e0c3b915c11cfe1dc8ee90e1e1af435b8dc1204a065c67d83ab0a362a941df81450e7d38b61dc8aea9c530ee456a4db7944a2d545b48f270e1e1af46db8dc19b821f726dbcb3f017a3c642239025032e3ca41d783ab056e046c1e9906f205212644038d53105a36da711c3190e82111c7098e291c4538ae1dc8ab49c4738747118b1f191e2c52714ce2707660ee45558c8f1569389e1d98e2587722aa2711ce1f191e38861da8a909c3f0ed45434e1d962638661da8a849c27384c70ac3b307722ada709ca931c230ed45904e0f86560ea2705c3b317a1381e01582cc9beb0adc6fa4d978822365c22c478f87761e3a701c197075925d604184b712ea1c3c2cd80c301821af41f88f31075206ac01382cc9bfb0b341d44dfb95a6326456f4df981ae02826fbc6e70d9537ce08789ce92eb116400c89750bde02823c7cdf306321e3a6f9c3191be60ef467c8a929beb065c19583ae9be70c641de90971511285654183bd14291d0632087409be30ed458f4def876a2c5a6f6c3d50e0135c66b887fa87130ce433083cf0dd20e2408d83729bd70ef450e4daf8dd20e241b94d9d877a286a448c1a707c6152c36087248e831d0418c8daf1aba22446ce8a129b5f36bc3a04dad8b461b647734d8f865a1b8439947419b1e1d0418c8d5d1b59379e2ee85d7084e41e26c7c3bb06321d046c74dbf8de60dda3a0d0970e8236fc18c8d5d1bcd37a61dc8b1e9bcf379c1dc8fdb1419379e7ed8a229bcb2bd46f0c3b916c137761d98a1a8e8336fc18c87411bba35746c54ddd8e8236fc18c8dd91aba36226edc3b91559376637f8dd5905637463fa914c8e8336fc3a08d5d143d372e1da8b1a8e8336fc6e584470e8245326e5cd5d143537261da8a888e831fcc3fc87e5106240a415b87411e962892109c095038e084c0e44dc7823617426e1c11b1b85) (ReplayFast.packedGroup 6 0x428c90585571eb20ccc5db92158c9e484e4c28ce2a4172f145d792098c9e47e2677ccef23fd47de2c5921323ee0e6490551f78b16485490483b524251e1637386cd099a3ad43c2813523ee43ca90ac58b24260ed47a28ac7228626e410087e91a89484e2c590a317962f9c59083331e8a2ef41cb8353020e44343e987f9229948461da8aeaa41f0ecc83c51d5a3aa2c72906c3b91625482e1da92099c2a2a4a590ce151641481e0d1807f066604dc0c984f2a40b0ccc8f440d7838a035c05f81e51e6147fe2d2861e9f1b19747c65195993619345ae50a3834a162c36686e70f9242cc26a85770aa6153c0a4845121e60ce47d4809b230604a485181c6a1e743cc73541298252026c0e44209834a43a46cc82091d5646528f6c1a506660ffc8748d991d5607948cac54d0d6b11940e3458b8d9a41cc371870f0c821ad47bf83d51eaa065c0d28f390aa647b4325855f0b1620748ca91fb87722b9a8cac3b915a247f4561481d89524654348458b8d9a1c3c320858b16a22cec8fe8b2c8b17192c2548691103a1fbc2c581f5073a0fd28fbc41d1f51376e20c81188d6b1ad41d986b50d9a1c3c3208ddb23ab0ee45594ddb8d6a41cc8aa8ddb07722ac48ea8dc9956247ec55346b58d9a1c3c32090730d6a47dc83c91ff1b9247fc1da91d5151947fe58d8b17163a475625491d52296105475a51f79e8a1ad28eac7fb0fea1fbc40a91d48d6b455483991ff23ee1ad41da8a8d150a130c5098a88a4070ed455e4f5989523d62900c5b71f8d47fe199839706a20a9443151fd8832465a8fdcaa913fa2ab28fcc4a9228633928fbcb1b16262c5c58889fd8832130c4fe51f58af211342a65123a24639aa8f9cbc123e30ed456551ef893233aa8cbd19721a547b61ea83330726410c8e8823d06a147ae1d98ddaa3d347a41d98dc8a3d3376c58b51e79afa28fa8f2c3b515c9478e8f18e248f4b044c12887a4a3c70ed48f0c3b3150938967128b12a3bf35f458d51dd876638726c8cd911621475634891d50b0d46be1998393235d476e0e281c7009604fa8ecc2011a893d9620a8f64a3af07041a951d187aa410c8e882cca3ab192c2a98db2a21f443c5b751d38fba1f7c41688030df61aac30f51d18606128a8e7c4e30982355a8cad1950b0d47363758722a3970efc15b9042a393135c6ab51c7820e0dfc1a951c5866618328e1c3910f0547064a183b5119141361998397209946fe26b86caa37b065c87e51b9a37243f28ddc5570dae40b43ee884321fa3d448dcc197077e0ffa8dbc10706a546d620a846ea3672b7c1da8bd0a3630ed45e451af9e3a0d428d6c3b5176d46ae56383b5177946a65e283b5159d469e5e383b515a1469655d83b51761468e5e783b515b5468619990e9005a421405d83e72085467e5f383b515ed46765d783b51571466e099827906ad465e3ee87d102314236563908d152d46563f7881c978730b45c58bc32327193c68d470b871a1c2a6ccc3af1b320eaa891c017004e448a8c8c6112281463e17b83a8930b205440987631db21c5438d86ab1309463632786df0e293dfe1ea8f7ea3070f9c79851818f562aca8bfc2b70c3d3abe75790bb1ea545ee2a090d2a2f30ed457f5177822644328b9c1571ef145c61c58f56a2df08f47c445e58b5a17622a0c5530d0514ee29d85e50a8145ae1cd90faa2cf06643be800e8a133de42848e86a2c3198408d915b879e1bd42e846299ef2142637783df0672358c8af86290a121b2a650c6cf0b5a328287ec4c321f945562ba90b2a2a7387c58f514f97760ecc5974d939b26452635a8b109aa3191400c809b084e3542898c3b9157544a619686db06cd449e0b68ef4a24704fc827511d8db22d72885cc1f09862ff287fc0b31d5543d603e8083015202dc87f50f19f520ea2875c01d04920b1c0625085a10a3f1a874c07f004639aa872c895076a235a5d1c6d70db61b645d150cf83463c7285ac8e711ca3f1a857cb630aae2ce2855c333026e09bc1ab45e5832e1792850c5ab0c9a187a84dc3b514fd423632786df1e450b8e5af8ba916c60b8c59c508581760b3283fc1971e3941e654783b51639418e15083f4a09f035c1d581e5038940ce1d583ad01023ea22f2c5530bc9408603f808107593fd62668d569f9702a4059822b22153f1e7d4802d1f67068c7354fa9867e0d040164fa580fe01f40e44f7f875a0eac04086c31efd17962f28f549f3f0f541fa40d7838a072406b822a9aa3354423a4f95891a11627c4c2f705993e1e15b83ac9eff0f5479883ad1efb0c0c3914f7986720f7c3778e6d06f53db619c8d0f07be1bbc7adc3a90c521b2a7aac3d50e493cde36d87aa9e5711440164d6d8c7e35b2785c6d71bf61bf441483b91db22b7476dc64f12393b4e367833f0b661b2a765c3b915bd3b0e5d486fc9d7b16ac32e898521d5380e35683bf0c3e14f415b8e029d771bcc14685ad0c0e17e275bc3b915a13ad6266851f09dd3abe32a869092db0ce44b64ead8c7e425a755c0bf03e63cc2754c3b3156d398615b8e609d4f193c751d0bd1e953a8639d86929d3b0ee41d98aaa9d33065c2a04dc3879e198437a8dc29d2b182c8944e9386720f7c1d54e8d856e3a1e19c83df07513a0e016833f0325371e33083cf1b8d3a061dc8ace9bdb0ee4740486990d237b25d4c6d70db62ea2740caf30f96)) (q (ReplayFast.packedGroup 6 0x45541298cee8f1b0ed412991550f1a2f12129c3ff032e410c2618253049608f416683030e4e154c86987dd0fe240b435585c48f1b484c32587270aa63d620a3c14707be0efc8aa84c70ca7194c54f44c7898e1cae26182530d67092c5d744e58ff21392263c343153222a436d8ed721b220a4647824b0f4e105c20d82530d66131c1b3872b04621e320a3c1471e860ed43698fef17c53d0e1da814707be1b4c8aa8cef0986094c12590d90db63fbc5bb4cef9fde2f1a5d0d02f21a527561998f1d075e0d5c15b810719dd051e1ef9155028e0ed41ef892996ea194e36d865197421be20a3c3bf13fa051a129c33306ae041c85c86fe828f0ccc1da92130ca61944495892916da1b6c37c90d9105620c4414824b04a6093c3e7909d0e761e9c78983570d2e0e5420b8107095e275427181471e85488e7f78af8a44348540a48af522aa486e4fe8ad2a43315f43905215829243541da9155135b27f45e448db8dda48544d68d931efe0f547aa807f033e1c8c2a9857d1b86236c54b88a10db60c9c3d58ac291b7192c1dc88db1656484e34988150fea1d8c8ded11305a247fa46dc8db064e2cb28d6c3b51b2126b619989ad1dcb0f548de4d479a8e47fa4d6d2150dda484c4d64baf9dca1bfa4d6c33322aa1bb490c83ff2086065c15b8baf15822ae45538a970c1a26b41008ed7105620cc3b1921f0fde40a42998588975f486c8d691550dda0ed436d9043056e0ffc0cb86d3175e3b5c4158763243e40a42998fef0f562ee290fc7db0ec614f48ff921d8aa6192c394521986660efc90c8aa7152e18344d682011dae20d43d983eaa433486490dc3b516d548661da86d31dae20c439d8fef0b262ee290ac149158a485490bc3b9165d48568aa8bf518221bb48ac90c6a4270f7c908c37f0ba1456619986d31efe0f547aa81970e46410c2a9864b1eb60adc26091ff22b214f2905cadf24130ee45a451f787722c9271fc6db1c7d47c619991bda086474411e8f16a2930ecc8a44ee59dca444a8dbc3b515b6469e2d291979eba22647735123829246ca890d197179144161da8aa29cdb0ed454f4389876a2a5a0a4c149071241cc56b8f45072639b27a2c3b9168139b61c4907302922b5c1da8bcc8abf448440941498712052456d855f16670ee45a2455f872605241c491a2829305241c48f451cda157c5998ac913fa2aea7d9c3b9168d2cce59983b913fa2c92736cf4507121e122e8c3391cda17427a2c14907123d141c991a51f6627f45644fb3876a27f45df4b339c762cca74acae107722d2a720c0271f653616083819701ad026e04d81ca92d70ccc3c2ce9d12d505260d287c92166154c2b9857702923614859855302921b3426a81a50dce43cc1a08339066615cc8aa85770fc61f248c180af1c82035c3c2858a9c831b3426a81a50dce43cc64dc7c90253069422881291f51162e11591da8733065c0e2438987320e242c590730726390464d8849130a155c74a83b915ca44148478ae6a20b0e7c4d88a9d0aae463442087cf22ee157c55e4e95969e2c1c74a908f16a13a5636f88ef8c9e23ba64dcc9b07723a54720839907260e242c5908f073a1c6c7b091050aae448c5608f5915e5448e2ab83b913fa2b0c254908ca20b276c75b8ab91f1a47e2870c6132281326e74a8e4107320e4c2c5908f21c2326c5af839d1ec23d645954c9b8726423c8708389073a1c6c7b08c9b220a3adc4fe8b2ca20b44148fc8b00a20b193c8c690e39d422112870c557215e3adc327839d1ec247e45914e958b160e641c989751c82438474a83b9073a3d844fe8ac69d2b0e4c4ba90e1073a3d844fe8b309c830e640d287c92166154c2b985770292361679480c507a23ebc1d643938dce0ccc1c98351054a1c1a4c2cd851669212657583b916a91c6e1ce8e948d2b155c424864f088e1c6c4c28695108212843fa8e4108e13ade75b8b3aa1c32b541dc8b3ea14747fc402871aa0ff0ee457d4ce9832e33a26e4c52722092266083824b06ad0e66839908f113243848398899073247a24dad1eb15110e6644c90730b16428c7a289b523e2480c1cc83332422155c1da920b136126d61998bdd17822ecc2ab84a90b0e1fa41cb87cf1b9122668478899136a475484783b507662a3a4dac58b2146423c44c90e3234e155c19983991e8a41fc4da8ab324162b0a83fc3b5211e3d142c590a31132438c8d3855717720ccc20c8397232e41fc1a84dc9a36e443244cd123237a22646be8a8c913346f48fb92090aae05248918dc90c9e0ecc44c91f90c9e0ecc9098a829c07155c2d2864f0e36380c38a5209a246372485191e1237b0ed46e451239b9247dc851833307323d148918557076a46f490489b3241708042c487e90f9e1f6c88690fd020e065c8275209a3ee37247a290a32246155c1da9209237b0ccc90a8ac0a2470ed455c9209159d37268fb90732146448c1cc8f411c4a37241cc92190aae193c1dc86931026261476c8339231a2bfa891d1f72146482c7e5921713562aa45588a810aae169490e8aa70226486c8868a950f9a0ce43ec91bd22454876327889d2425485e9059219214647dc9058fcb241a155c0a49209242d486e26184df0aae1b7c8c688410fb6208487e832b032e448a90bd21724330ee458d52178c9e3644909c51f1d6a41f409a841d1f52484a905cf4523ee) (ReplayFast.packedGroup 6 0x39ac78e90e9034a33ec58683af048e0adc1d583d31e5243ac226854f0e8e1aec2a98fef100a2d92565c3b916d1094e0a486951596094a2c5c1a506d61b2419c834120da153c3e48577230602ec05781290b152b2e0a4869515952e9e37a91709597387c6f846958a82052434a8acb0eb2442c0a48a13188d2b2e0a491b30d2b0ccc0a4854106d61a543ac88e515962bf45518dd515a52b2e2a086950eb20ccc1b58149159633bc6198ba71bab1f643e68dd48fb3155c76c87d923723d1a677c14906d6150434a875915960ccc67790371e3a065c87e87dd0fa237568868d85820e1e32677c14906d6150434a875915961b4c7f78c37183f193c9094acb98d627f461d478d871e0d4a3acc3330e791a562a0833321d205241b586950eb22b2c57e8ab5136e08043c68ad30aae16243f487cf0fb644346c290fc959705243c690cb076a2b2a599c4d71e912b2e0a48bc90aae2b2c0cb841922412b2e1998f1d110f0dfc789478d86660db636981a507fe3c74789836d09aa43ca34ac3330a820dac0a486950f1a2bf45698ab51546155c1e287bf136a21040cb87cf1e3a2b2c1ab478d82920dac2a0878d076a2de23c6d0d50d2a0ccc3c683ff032e432c1da8bc921fa1f743f887d115960d5c12588869597041c886478d8d2a0ccc1df878d1e3a065c86591b1136b155c87e8f9d1e8d1e361998357020e432c1da8bc9221a155c71187cc8d2b0ccc87481a51b323aac859454182922b1490b854102922ff41b58c190f1a2fd434a8b8511cb0f3c1be86f50ba11a562ab86d31822169456289b50d2a0efc82182b711ca2016327918d100a187a34ac55706661b4c7f78c150c9e428c1688695071e475a4dac55706661b4c60883ff075e0efc15b90a30c9e23967f78c148f1b0ccc2a0873d834a3c7478b45418292431a253c553098241b21b5c4a7028a41cc1b58f7f032e06943c6873d159626d454e86db0a822392565cdc306d526d63768f550aa6239436d893187722c1a472cba113091cf61ea86d30666410c8e8823d048e0d5c083873d239d1e368398145157a1e34458c3b9164d1e36839814506d63dfc0d28bf1032e0f5425386d30666410c8e8823d048e3c4c1be8b7f1dae20ac3ed86ed1aae3d54260910686d7129c0a2907311b623944da90730f1a0ccc54e8ed710561f3c3ed91551596130c27181070dda0d4c1ab8f1d032e434c2a98b330aa622c41b548e5894e41cc0a288db11ca0ed44984b7d87662c1a498c3b9162d23961da90730f1a0ccc5b886db22aa2f0481687dd11ca3c740cb90d30aa61bb44988b33a08640fc394493186662dc436d84c3205a1f744728f1d032e434c2a989310dfa20ac3e784e3020e0d4c1b5c3950666390487486d306d609741368fc709ae2aae7bb851a91cb0ccc1ab81071eb9236e9018bb28f1b0f7c3779210894f05140a4907315d23014253850987722d4a253d07302920ccc2538f7f07aa065c0d29043184e474411e8357020e44343e687d922f5129e8398149028f2ba41da8bda828b1bb48aa8145028e129c2848f7f07aa3d54251807f032e067c2a9857d0f1a370c4728adb150e2b2454d85a509861b6c46d48e58c522cca46dc32d1e6518a632592131f660c9c1dc88e48a1305143c281450da618a446d85091535236e0a381450c522aac8aa8ac90666129c36d91b68c53129c0a3814516fa0ed482186d30c52236a5bec3df076a236e8aa8bcf177e2dbc2d286db11aa092c77348d586660d5c083910e894f051c0a28bfb15761694253878d164a370c128911716f91e361ea91f0894f05148d24147a2aa05143768149188e2b7c60f912322b248220a2d1550dda236c0a28147094e23543c68f7f1eaa370c251807f032e067c2a9857d19d2434c67987dc99d3192c4538a99064e1b6c56889afa17a1bf23c6c6ed135e0ecc3768ab115522294261878c935f2a1454684c3135e1e3453f49af8b4a1b6c76b882b10420cac1d583a9032e0adc90f48d587aa0f7c43983b3114b2ac45548a950b4a22662618e3e90e72a3453f875d9baa3b5a253c8db028e129c43983b50eb921ce25388db028e05148aa86ed1eaa370c25185530afa0ee47bf819f032e01fc43984c321a61f743ed882d0fa21fa42718589020e07d40e582fd012a1bf406286db11a921ce32588df16720c9c9098b3a8ebb0ee48aa8145241a130c3768b1b0eba1e367498e87032e0adc90f8cf08ebb051458d9155241a130c3768aff0db6169437c90d910560b444108ce9243d129e1da83b911b645540a283d50786130c1ea8a1316350f0e1da920c828f236c0a28149028e0f0c5488e1f119a455456986ed1efe3d5425181970aa615f486987dd0fa245dc4db839b0eb90f0e46d921511b6051c1e184c3029205143768f7f1eaa128c0cb85530a7a1f743ef87f11006129a3aec3f521f60bf44398ff2898f24041938b64894f192c1dc91bd16c10f0e0a49155028a0f061dc8b3c828f052446d814507aa051c129ce1f1521051e0a488db028a0ed41ea8de8828b0ccc77291552442051c3c681450da6094c0b4cfef15a105168aa9043056e0ccc1298aa9159e0f048b98f79135e051410086ff105620cc3fa8777222622640b443c18b4a22944548aa91532131c36d8ed707820f0c4158c8f085e1d8c20b84af094e1d74311478d876a48840a3878d0da6))) (q (q (ReplayFast.packedGroup 6 0x186c34a8b3915721b442668943167e237c1e090e916063b5c41588290ec63b6475e8b3716471bc436585b90b6e35247e34ab98792186c34a89db0782094c36b83c90c362c8c34a83b91c1e2ae2591c69516461a5471c8b38963f0e146e3497586462cea402c6fd105620a43b18ed920523d4422385530a99186e1e4861b0dea201436884cd21e606947138b1e895712ac4ba4b1f899a1bd436890f3034a38724bac81f099a1b4437a90e91d0e3de44ba8f6d048e13fc09a84ef107e3f1a402c61b0792478c109ce41034a42cc1d58e6b0aee15cc1ee8017003a084c861461b8792186c38888050a822b7a402c61b0e220f2470e8541834a1504859461b84a6201430d8e2695bf0f0c3c7480584a60f2470e861b833a06948aa854087830f240a4823d07822b7c6e186d1099a250c58f8557171a2fcc0cb83b90aae1b4457a8aa30b4a1b7c40282b707520efc38c8841108a1f6c39d90770c363fbc6718af8900b155c402918915f12fce1d583af21e60efc15b86d50de21c6442083b90ec62bd4578865d23fd2e3636884cd12862c7c2ab8b61161a1b7c5f98197171a0adc1d483bf0e32210442287db0e7641dc30d8fef19c62d925c6c55717192fce5b083ab075e43cc1df82b70de236f48514b8d96c22c342d2880523122d9258fce2d16d12b7e0a483c91c3e24460a48b1e878305241e489110d2a0f024a1c3d50dda3d6c25143c187822b4a488c23d0da205244a184cd0dea2444879494392860524488823d0e2205246cc90ff033a42fa4a1c3c90292387c4a14acb87be1bbc2e8494382922da48aa8b3c8a8315dc6cc43c9928608f412983c90dae15048dd84a711ca0db45c68ed710561f3c78b838f04960d4c08384e30d5e3b9a4a1c13706a60e3c4a1813706ae3c740cf819704960d4c7208acb0e221b5c56f855717e6301612e826d06fe46825f9c4d109e6105437e882b0fea1f6c2e386af0a792b7e4a18acb0dae1c4409b83571e3a06940cf824b06a61b4c72086fd10561fd412e826d06fe468426884f3082a20fc86286f11cf52b2e09b8357128639048748acb001a253c8cf4acb84961334279841509ca43124a1c13706a60e3c4a18711026e0d5c78e819f06a6390412e826d06fe4684268841d09e5250e09b8353071e250a4bacf79099a41f427f8f6c928704dc1ab8e4121d205244a18afd1192253a4a1c13706ae052472090e91286253c8654943876a250a4a7c26d04ba1b4c3958ecf09e61bb441f4911834a42fa395c25d04da00b22a0c4a7237638e48d444a78dae06941d58f1d077e0d5c08386fd105620a43e78ed909c6129c7a843c984a608f42a0872b11ca24445f9894f12a22e042ab8ed7105620a4419882d0fb63b643f78dcb1ea224742c48587077e0f1c1e4847f01a60ffc7d081970f8a14f4264844a92231cac11e825306db1b5c1b6472ba182150411e82530e561b5c86c824b110d1cae2d286d7233a155c35986f91c66254c76a882b1066111c3fa87ef0b86161c3208f648d672a9c54b89110f7d1506874836b034a0ebc78e8e6b02362b2c0d28f1d1e2642cc87f837f1b31094e11e836b04a6150439586b31b8625d42d289b5077227f459f49b595aa130c3ffca931c7e2a92395c36b0a82094c11e86b311ca1cac61a8ba90fbf36147ae472b91ca169439587d997261b6c3acc35d1dcd1ace1298695a1d232522a0c253047a0dac2a08d971661150660988e5170e0e1e36d836da1b20d761258f1684a708f41b582531c2646ac1ae919f0d66221a1aed19f21920d741da875d15490d762d28b7b0db6465a129c36b1c260dac8d5836d034a0ebc15b83ab21d208f41b58d991d560794836854d038a1304223810709c61f4c3ea8803106640a4761423d829241cc1298ae9047a0ccc284423da0e605241298c0515d230fc1b58c5d06ba2f6c1c38c270a12155c62a88e517361f643e6910d020e0d5c78e819721fa26d43f083bf108e410c8c6823d18b20c4c166438784a60524839835d17b62ba43ac850886bb0ed457442538292094c56f86952411094e34a81490a820dac129835d15fa2a4457a85a5070e1b2435e833915461f7c56984c30ffe1f7440388431c06488a3efc14915ea169457e81a520da154c87f85730fbe0eb415b880524451f7e46688c907a23ca4062438782922bd457e8cb315a6130c2ab8cdb032e43f43ee87df0fc21f44401884722ee3af44db8af10ffe2a8c1e783870de617423ffc32d0dbe1ffa66dccfb07562a8c1df832d0dbe43dc7a34cb38292233464ac1a5075e3c74735811b159706941d7824707560f4c85985731e5243aa1aec2530a821a541b5835d06721af419586c902922b2c1dc814916c22c342d286df192a2cf426187ff0fba201c4218e031fde2d9264ac14916c216940d2906d0aa643fc2b98901920224147948fef018a2d941e88f8710090d7612985410d2a05241b58cef1bc2052456585a506ba198408d83b919f6065c33082b7079e2cf42ab90fd0fbe200c30f864b0c9e36f45b286f31fde0dec35c8d530a1a140c66d435d82922b2c1dc85a502922c3459e86df0986155c6ea819721fa26d43ee87df0fc20efc3ff8803108e0ea41ae835f1d7a463438a811b16b62d943258fef0d723254659850d1aa537562ab83ab077e3d1c42087cf1bb533be5658de10b4a0ee40d283af0236) (ReplayFast.packedGroup 6 0x9562618e6283ef0aec12a81f7047a051419c814907722a8c56984c715fa155c36f918911de2be2263c1491192051436183d51efe3d54251807f033e154c2be864b064e207457c42bb828a0ccc0a48a9103ee08f415d8b692312307c5b242bb828a0ccc0a48a91120a1b0c1ea8f7f1eaa128c0cf857d0c96484c263425583ee08f40a2833906660d0419f86bd0d9205240ce81a50a9e45542a985770ae6094c09a825522120ee44648f2a84ab1694586890116d102ee7a08fcb06720d0419f86c9033a06942a791550aee035c8c1813501763caa0fbc1491c3e07da129c4f308c607220fbc145066624420a2c1f7028a37ec1298dc305761b4412984cd1286186c2d281f70d2a05141dc88ab115e2b2454d8ae10db60cb47a5882b10521fd43b188210f4e132426582550a664624785461b828a07dc0a48eca89cb1bc4365814d8b6e0532267c19d0aea133a15dc14503ee37ec15d82530b4a08f41b5814503ee370436b91311c76130c1dc8dc315360cb41b6c82119010aee34a8253828a07dc74e414583ee0aec0a28b4515b604dc1a983b5071e2f3a0a2c2bb03ee0db43688253028a1b5c26686fd105620a43b18ed91d7a2d0c37886cb0b6e16e46a490b4899f1b4426781a521e61bd42a0436d857604dc1a9838f04a6051436b9075028a0aec09b835306ae092c78e819f0e2239043fa90c5082a13cc2688c048577094c0a286d703ee0aec5a28bfb06da1cf43ef8c1c86db07dc8d182bb83ee0aec1b68b24878306941d5436d84a638e40a242138426150215dc2bb04a60db40a242bb84a6051436b82bb09ca0d4215dc2bb04a6051436b81f707820d5c272c24b21b10f06083834f07810aee129814505761b5c0fb8e0f17dd0f061e0837f076a23545d843c185ca2aea15dc6d7034a0eac1d783bf056e20120a2c1f71c8243a41e08b4512de312415d8144878307dc1e086d1099a13942e389431695171e09b878c89cb0f0412981f70f0a169409b82d106ad0f062d2825303ee0dac5a58ae1076a2f4c78b82d18496139215dc137129e0d5a129c1f702922d240fb814904a6312c11e813706ae3c74623813706ae092c36885a512e61334279841500aa171c3f98ed90fca3af462186f1240d094e0fb8149047a04dc1ab89731c8243a44a741938de2064a0fbc2d10c360f0415d82530aae0ee40fb8f41192a2b020fbc3b9117622fc2ab86d7136607dc37e425385760b4412986d1099a35f44a1896885770b4430d83c10576155c4a9879d07930ee42ab86d70792130426187ff0dfa1b442ab90e9105620a419187631db2230c75e8f5115de0efc37883a91a92091490086ca8fff0c8c561479d8766155c4a985310f3a3d041dc8aa70986229443586f507163d4c7ab828d155d1e761d985570dae390487483b9113a26ac5598d21154e1bf436884cd105620a4419882d0ec63b643f78dcb1d7a161c2238ba1155d12ae1918aa087931b5c43586fc85770b4430d83c10792094c25583b91b861b44266894311a6233c2d28aa50ffe1b6c76b84c9099620ac41487f50ec61e9c12a853323121eac57d42558b4a187481482b705de0ea41df9129046e0aec3ce87950e5e256412a886e89570f24709825305a2186c1e084ab077223141dc86d10b4a1b6c71f83b30dfa20ac3b18b2319673fbc8c04b238dda169451fc5530a662c8c30e48c587662a523b2c32316590b46462861b07820f241688a3f0aae1d944e48f41165632567a58c59898621aa3b2c5570dae23c447a8bf303ef20a4419882d10d63b643f78dcb09923d4438a85890b0e11e417a81ff03ee1d943cc844a97e73b5c6e18b0890d720ac41487db1db221ac29e4a3f87922314168825317e62d8a168c2d1118a186c1e083c918b2155c4a98a8f231228fa62cc8c50792094c5498bf38da213344a14b1d9fde2a3a168cb1d118a186c1e083c905a2370c2ab89531572155c4a98323099a155c36890e91dae20ac41487631db23af47a88b59077e1bc41d48d490d9609142db908485a323146e18b1d0da223141e083c9099a250c58788550db620ac41887630e760b445c6d18916cd0b4626686d10b4a484c32684e5191e2d7416884150de240a434b84f321e6111c25081c108e12c76462861b07820f241298a3f9b86155c4a98a3f15730c8c5854a3f8646155c4a9875d1659235e5418f41135123161e48a3f0c360f041e48ab91e82231454089a90402235c2558a930dae155c72248d795023d044d482010da229fc76b88330fde16342548fef20f1231655c84cd0da2186c1e083c91c8243a45c687110dae155c4a983b5163a235c5f986f5118a3d4438a83bf0c9635d41d48e731abe046c7e3837b0c1204d42fd850320f92fce46b8557099a1b4457f8ed7105620a4419882d0ec63b643f78dcb1d7a161c223876f1743128437886411a92064c2374b8d95720f041e48b8d0956384a5c6ce11171a154c1da88df8da22bfc36d88de971b0ed437685a515fe3b5c36d8ee710560b443b1861f1647192c3904ab98c360f041e482530dae155c55c83b515062b3641e83bf0756065c5d04ab99902276e6e88b1091bf3fbc3d58b1c8c37186c34a83c913b6186c6e188de89cb13942e248df91be186c34a8ab90da213344a183c121d238a41dc8a99114e3b5c41588290ec63b6475e8b231599237e30d8dc30792)) (q (ReplayFast.packedGroup 6 0x41cc6f78e4121d20dac09b8357026e00344a7410ba0e602ec0a48ae90a1202ec0a49073066608f409b835315d20ed41c78bda8177051419980bb021637ec5a2410b821606640b4812901760ee45708ea723122b72085c10b033306640b481290176051436386c30d7a1b240ec83d51efe3d5438784a300fe067c2be836d0786086427983b9082a22b400d80c50d022b620ecc0bb12d605120ccc145066602ec54388e70d861e141ea8f7f1eaa128c0cf857d0c5105a60a480bb028a0ccc9054129847a02ec0a28339025205a42d283b915762a6c44c8ac882d304a411e836b0176051419c86c9034a41b42a78553088e0ee454d83eb15c104a61b5810b8176051419986bd150e2d2c60f8fef1f6502ee0a280bb021604a40b4819903b235f41dc8acf064637b20ecc145017604a40b486c70d861af46be83d51efe3d54387872300fe067c2a9849f06da07d449b41998d9206942a78253026a44241a0833f077222f47954169825202ec0a48852825302ec0a28339066605245b08a8d025205a41da8b1b06460b8a0b4c145066602ec47988f702160d0419f86c9034a153c12981351e5504a605d814506662a340a48b6106722c2436d88f311ee1b0c1da8b1b1efe3d540cf85530afa0c9c3d58b5e8217051419c823d01760dac5d481ad02d204a41dc8acf15ee22fc45d8ac1153e130c2ab8e3f0dfa169c2d4882b10521f3c3ed8ed90232138c87e8f510836042c0cc4129828a02ec11e836b02d21f24364906d0aa606942a7833917520ccc1a083b9117a1bf441987ef0b1207d409491da82d3051419c823d01760dac5d48333065606b447a88f116c62cac0b48b39215e130c42b882b10521f3c3ed8821213a3b6427190fd0b4e16a420d8f5101da06660ec916682d3051419980bb047a2a341da8b1b11e623dc36481a520da153c2a9812906660d048ed893f17e502ee0a2833906820cfc36386c30d7a1b240fb80bb050207fc0cc816887871b1c36186bd07aa3dfc7aa870f0e4601fc0cf81bd0afa0db20ccc3c307720f1c0cc8a990aae12aa0ccc5a50dae06b471f86fd1d4e20ac41488330fb61d8c76c87ef206a10bc2ab84cb0ab624747a885890b0e0c8c3318f8d03a6034c46388c311820662217d18915a10f1e1e3918915f50f1e254842e87870f547bf8f550e1e1c8c03f8197033e154c2be83b919d20db40fa85890fd21fac3ed882d20d214f21b6c3f505fa1a6c3438321055e31ec062416986d607fc14080bb03ee16940a2833906661af41dc82bb02d22a642ab853482d3169471f8ea702d2130c3ff41ff828a0ccc19c81f701760a041b683c306820cfc363832b0d920f1c5428a9314fe155c4a981fe878f0f0c1b68281017607dc0a2833906660d0419f86c706561b2426384c9171a2ae40ffc6d71e8216940d6897510ae20ac414883306461f6c4108ed90fde23ec47f89cb11fa23e42658f510e7e156c2c483c703a62d640ff8199814e1df40cc853f088e3524016841d1e7d132660f8f37161d131e26384c90aae462459d44c9971a131e2d28c1f10ae2cfc587882b0db61d8c41090d90a6638ba1e1c0bb03ee051419c83330d861af41ea8f7f1eaa1c3c251807f033e154c2be83c3112a29fc19386db0f562a3a1e1c64b00fe484c17e869b11f60c84062436d86d60a0405d81f7028a0ce419986bd06560db45428a930aae254c58e436d8b4a0f0c36b8c1f12ea1d94261836c8787169459f8b0f1662130c36d88211056215a140c1f7028a0d0419f86c9034a153c1408253026a0f0c0d2854f088e42cc2a991550772131c3e488d11e550f0e36490b3034a153c1298135088e154c8aa833306820cfc26387c912123caa140c145216615cc2bb85530f92455405d81f707860694364854f088e0ce4199834109920ee41408535954a12ae4a984aa85030694364854f088e1b6c37e828111a204a2264d1db03ea08641dc85890fd21f9c3b18ed920520adc1d683bf07a23d4446880c4898f1b5c14086fc878706940a286c90a9e111c859855322aa07dc19c833307862a4c53f83eb85023b5a1e1c14506820ccc19c81f7034a455485985530d92153c22383c30f9238cc1f54281905620a43b18ed9050240a21f5c1a50d92153c199890902510f0e8ed888f0fd21fac3f38763105a3b648148855050339847a840bb83ee051419c83330d8e1b0c0a480bb07863d041d183eb098e389c1dc88c50db61bf41d98e151052155c76c89530e7e1c545598281155d131e19c83b9118a1af471383b91e82169436d8e3f0dfa0ecc415876319660ce41a086c30d92154c29a85330c3a192c39383e3074a05747b48e0487d70ce419986c70d860fac70e84c715022a4c53f83c51325131e70e8e110dae155c60f83b520f22bfc76b88291db21cfc38a876f0503192c30480ab0bf23c6408d828087d7137c2d2833906660cac2638a81150a29fc46b8ed70db608044158833106a1d8c41087ef0f6616242a985330c3a192c39383bf07d5131e1998e1d06720ccc8bc85a506720ccc19586db076a3b5c41587631042237c2d286c3147d0f0e0a280bb03ee0ce4199836b0786131c56f8ea90aae0ecc45286b2898f0ee41e1c14503ee0ce419983c310e62a0a1e1c14501760ccc1b581f706560f0c2d28e130dae0ed458884c30832447a05dc3330176162a15dc9b5158d) (q (ReplayFast.packedGroup 6 0xf7c8004239803e08e41b6cc0d242508e61da8bb88413076400f401180221af47f7801106da0ce4199801f03b20f0c11c83c910a6007c0ec823d13fa08221e4cb6113fa2cf21e3c1a50d6a153a1e1c33322a50e4e009813f1f490db600f8333224a0db41c9839d1af90e4e8928a8d076a0e7458d436d803e44940ec8333073a364c1b689fd1c390e262b5838920010db61dc83b302ed0c9e1998d92847b0f5480041d98ac242ca0b8c6130e0900461e1801103b237940ec81710d2a0f0c00f8239047a12dc4fe8c3b041230dc33084190c9e0a0615b8d46847b007c34a821d1c8219b42cf85530a4a476c0cb91fd15a62cf43d289e68473485c56241d982e21a543698fef03b230446198c690472128420c832684731a5411c8c3283b305c43698fef0786076400f869511ca1b4c7f782090986422410e823908d6072c08384e30fa61fe420c835d218908e6261801f043a19b42cf855309ea13f487981970479082661d8c371722193c10484a1229a084e3fa8ce4841319b42a9918d1ba221020eccac51832307c60a4171a1ae0f0c86381d902e107fe20c823882e3486c1da89ac80233904874801f1fb6148c0b8821d07260e7c14085990b3e067c2b484b908d6072c09f8017002236241e88faf075105c600f9125071a05c20bbc9fd155105c60b883c923cd05c60ff81d9003e1b9c2918705224a3f6c3668e4102ee16642cf836b08d636640e5817106da130450941778dce148c3829125211e1b3410b821b041a172c0bb8d990752182c0df82b7083615a47768ceb08e210546a3914b0fe61fec76c87d50232082432e8fb083ff430400f9125071a0f240ec801f0dce148c38291251fb6423c3668e4103fe10341d583a9032e0adc10985990b3e154c1e34213832e1b9c2918705224a423c3668177037e182c20d85530ad23bb46758471082a3bc428b8d47098232741098ac688371b9c29186cd0b2e1224289440d803e3f6c84781ff0dce148c38291250d9a0e242a9836b1b320f9c0cb80af07d6167c1e3c4a108d6072c0b8836d0982084c1e3436d8d96145c20685eb2019084e29e87dd0fe2444c109825106da2c421f5c2170b950f2600f839722490f1e8468ac28787007c2b590011ac60f541c490d7003e15ac80083d51ac60e24863915322aa007c2b590011ac60e240fb90e902920f5441c864b217e130c4ea83c30b36470406b43c3842e086c0de85cb06a50e262919125101a166410d85ca86db14f43f088470f7e0e221b5c19f21fd0076320801f034a0dac00e8e6a86d706946ae83ab075e3cb42b1856720dd0c9e26184e10fa60b8e39d86968503007c10e8fdb235e071c8ed846b0a5a167a129c55301ae19b211ec41918f214f2109c24b04a22cc41cb835084132f0c61741ffa33a390400f81a523da08246cc820d23b507de1f1819f0755066625b81690ade031404a915683270f84339872282d312f4390414987c20ea41818726828b08741ea838f07e904a6326921282370f847be83a88217035c23881bf012a166c2b780c481af12e425980c48177007c87481a50aca0eac735889107c2007479691f50189007e05d9073003e2b5c08580bb20e6007c56b8f4520e602ec00f80d715ae0ed42e38bcc81af02ec839801f15ae035c085c3331e89035e05d801f20e62b5c7a280bb003e41cc5fc80d71836052461f836b18821b5c56b83b50fbe2f3206bd0730176052400f8c3f06d631045fc8ad702363d1200fd0730176007c57280d7017641cc00f810b15ca0ccc2e390e6821741cc0a480bb003e31541b58c5718022b940859073029202ec00f8c5506d6315c6008ae501ae046e19984a68217308c8dd80d787722d3a00fc14520e6007c06b8333021602ec4c281291092155c08d41298176042c06b8333067241cc00f86bd0d8e1b0c1ea8f7f09463d54387807f033e154c2be836d03ea162409490550fd50516839801f01ae0ccc08580bb216645542a9811b90921b5c37e882906463b6476d91fb16a1035e83980bb0216007c06b86950236261436884cd128621242ab86d70dfa20a41918ed91db60f245a8412992622a7208dc01f0b8e035e00f8dc3003e1a541b5810b017641cc06b8849130a155c36b8acd03ed035e00f869506d6042c05d90730332035c08d86d32376155c76b88291db23b6c7f78c02823741cc05d810b06d6007c34a819901ae2fc40a2882b10521f3c3b18ed91d7a30843788129033e05a42a98581093e126c7a380c3077e410c08d82cd048e354a0b4ce41003e470c839869501762fc4085814510561f3c1b5819901ae1d8c4148ed91d7a30843788129033e05740a48169098214bc28a4169803e41cc34a80bb17e2042c0a2882b0f9e361427141298da63c748798357098244b206bc10b0db641cc05d836b003e1a5460387df1851007e05d9073240a02ec83991e902d204dc1a9837f02d204dc1ab84cd09e601548748f4101ae067c1a984cf0da23904094810b017641cc602801f107e064c36a86fd105620a48f987631db207fc1da8a9d1cea2baa0ffcbdd1d7a2f520b4c129021602ec83981d902d107de4588abc83b3069426a8541042639ac1d786f50da609120b4d1e902d247cc1da8abd23762baa0cccb7f171246ec5ce416997662f748dd8bc0825304a483980bb2409051676b8b88825341cc05d91eb0176) (ReplayFast.packedGroup 6 0x20d6223862c905f0efc41e481d90663d4a407c43d1d6120362ab8c58901742ec37d48058cd21e223ffc7fb058a397a3fdc63d101505860b0890e8fbf1b9c3ef47f1813e40623f5c64520811f9e31d913c8fc3032c40742638c8e098a185c31b061603123efc5230e091f7630587048fb303947cc47b384ce3c4a3d2c7230606046c1d6810103551e761db8a2e844308841ec46718ce241623c6ca2f076e2dd23bcc3d90e461c941fa83db85fa3fca1ecc3db07b203123b2c1fd0b111d1605780b10d111cfe05f80c10d111cf603e808308e914ce4258d68867b0cf4299466f886e19bc05546b58b6210842ea4287850e0922359c7790e89131e7d48ecf098e00b2131c5b304c6175a34dc0fb03911a560e581c701ee429a346c053027d1a062808f768ce700b40d190328827135c20942798dea46fa132c27904c919ae1988f488cc719ac31746539b3e34446e78cec8ca3108426884f28c531bc46424573810615ca30dc1f30755184e0d181230391172e3f1854c8b8f0bdc17e862e8b4f0ccc1a9458b83d203f40ae4573880600b22b3c5671b5633d40b28da48acf159c68281671ba5159e0b081631a311596183868c8ab7126c21c41a18342152a263c4c7024a068c08281c502f2413a132c26509ea156a2b1c6f3067a1b2a2adc12306a514fe20084f48a6b04645e445338dea3212296c5d70d8e16c42d983570a0b048c01644f5866a0cdc016433d86760cf2270c0c10871133e28284f90d95132e05780b10d190cf619e802c899344ec1ab83350059131e767802d024a13c225ec09f08e512e609583588957085c2ce44a79792155c5e8442f81f203ec365441b8df63d2c88e440d8d9e41ea1e4c3d11fe10f1e0cf83ac87270abc2fe4387873a44921b6c41b12990d760df847285770f1476e425380420e4a05dc6f10bf1004600f80110176147400f86d10e1e08742cf84672015042e28b8fff0a2102ee008810b04a602ec8f386ff10561fd48a584152015094e008851d003d05de15b825282db06942a7410b8176042c8a94145841a06f46cc410b8216004400f8fdb028a1b24361833f06820ce427884ef1a921c1420e84671e1e167c3058ef102da145a0a2c10b0fae007c7ed810b028a00443688177222a3ad40de825588ce167a129c4470c4508f605780ad07cd05de00f8d9921fe08342064145803e0dbc008410b8176004400f852922a502ee008801da04e007a008c01d064600746e180bb0022042c0a28da917521942085c0bb003a0044199810b02ee2ea420c835d21a105de19986d3003e08746078b8118263b5c41888290e763b6434b84a10cda167c2a984f509fa334c41e86cb18120efc2dc8f89075105265d186f8817702ec35e8fef003e007405d86bd0e1e0ce4199832b0d92169410e8011078e08f40a48253057605dc36b825484a727f412940bb803a0c8c05d432787722cc205dc01d01761a5400881451b86052419389fd02ed0c9e34a8dc302921d741938c1f07722c2a193c3b9161d094e1dc8b3b1d4e2cfa0a4c5a502922b0c75382ba841308740ccc3cf13c105261dc81491659051600f823d003902ee00e8323017600740a2801082ef0db4568414582ee23940a2810b13fa2e3c7538b92828b05dc36d810b234e23942d281451d4e1f620a2c6db003e444410e896318723c5c37e8f1d20c620a40cf83bf07a23b640a2417791ca007c0bb8ac3152e3b5c418873b047a2b1c4a9864f0aa61a44250866c82ef239408583871706307c5c3414584a61c62085c145003d02ee39e801d803a0ccc8f380bb003a0ce4199832b002205dc10483b30b4a0ed45428a7f0986042a0bbc0bb003a0ce4199832b0022007c0ec84b9241a130c1dc85a515fe042e36d8e6281770c9c00ec10b003a12248f3401d8176042c008819902ee0f2400f8489003a478425b8e130dae1bf432084c3105621ac3e78553023202f48da43c9876a05de0858199003a05dc008810b0176122470986d70dfa0ee44ed882a8333042c2448d928177042c0088489094e479c1e4848903ee02ec874801f0b4a12ac25e84c3076a066471f889b085d06660cc801e897b007c1da88a7085d12ae1e480bb095612e64528a80895707dc05d90e9003e0ee40ccd0e50331129e08581f721d2007c25388a1085d129e0858489235906667f786410d6e064c0cc44898da63fba217c56b0dda05a220dc97723fd052660f8b3082170524085841b22922c641d983b513fa2a1220dc0110292042c20d91df02ee0ee44fe8b1288372c445db8aa704a22eba0a4c10b0022069405d83ab077e052411cd20f23a9052611c8149076635e211cd1df02932494709410b80220824085814904710b963958350847308e4217841b047210bc2448afb15a21d7455091c705c912261da8238885f10bc1da8cf915ed10be1da89fd06db3a9c56a423984722fac71c8be2847308e467c8be6847308e455b8aa90dae469a11ccc1f13fa2f2a0a4c14902160db411c441b876a2bca1b6c3c9076a194a11cc149079224a408541498792042c0a4875d13fa2a620a4c01f06da0ed400f891f0216469c5e3410ba182042c0a48ac31d4e2b1a0a4c3b51772307c5de410b84720f240fb801f0da643a44508a970db63b5c647882b082a1d8c2b588390dda052432591ef23fe042c6db440d905e071a1e4c01f0787)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ae607d8d2895670e5c3474aa5a0ca09d44f344c984ea132254fc0f703552a6e1c785a695331b4c27a86ca952f19a42514a918c6e18f4194475f8c761d7a540c18501c112e61ca84b88bb341942ec4a658c7a0b141734273826609ca531c1332121298633487228ccf199c4254381884a13ca1aac89900a2226a097c331070204bc1aa4a5d86620e046514a5b879e3c7a529c6ad09c529161338886947f0cc444c837d1f351166201845884e709cc8484a299bbe36d40b18d3c944b461414d8dae917b133445e4a238a4241f2509c337024642524fec64d0d21279e32385da93cb105422387f08fb318f416286328f331f9c20e802d0b7a0b2c3bfc4551ff91df6139813906ad12f631d8649003d112632484bc84d7191c13584e883370c1c81d400588fa033429b819b0efe1df43cc875508920014044476185fa1a841944731814a1a2c24c86328d3b16bc2ed45f581ca1a742498fc28be300343ec428381ce0a0a23cc5f10bea1b2a141c2fd1f3105461588e2080171d8425f400988f20fe4225400783ba016c1b180071f161cc43ca800b0505001e003800902a1018603080df0189278628084f70d95276e76b8b9c93ab0edc50149b5934e27920a0c0530281234e0eb8faa809f013c46944578cce115a4d9c3af03d60ea24d3c9a71be628922e5c5810b9603124d6c43f0876353a4c0c4cd1c5525de0958fa492eb020c0408fe292e70f5481049698c8a25a24b7c4c3021e138a4b5c37f1e9d25a6211873c84f7004c011831904f5172e05b80b3010601fc2e546358106020431a496380fa01fc10a81c68e1702d4059808100fe254c1f383ac8dd31ba438549598c8a43d21d8c08100fe0f7c1d849538672208a4a7c4ed08552526379828d0bfa1b1c1b94943810201fc824493f8c8a379a49bc98b201a11ca2eac6450ba924c613384b89253190c7ed4037884600dc3f5492585b60bec1d781eb0189247e23b8473082a111c81c491d923a0b04878491d805a06a481949118c8e425a12cc0810106096213bc647085209da0cec42307421fc4246819d1a2e09ac3f5419d88460e8404f86cf033a06940e389191dfd243e36786b90d6e1b3430a829b0c01242663f8901920233623cfc79f0f5d23be21f844111dd2416227862c91df23bc66a4901887e335247dcfad0bf123e60d28cfa91eb0d1c6d648f1843a1662103c20714c923be666805511a523967058b4891bf0774426420f841e15b62b685988cc71ae4386866291af19c441c48d58afa4022469c6cf0da23c42468c38506e5233e35b86bb03ce078c28a48cd949e044c51148c987662d6a463c3b316f1231635e882291871bcc1bd47358c7a16d431744ad8c9612b22fdc7350bf5230613586470bad22f621184ee867b0cf401643db893e0f6a3a3c4550e8d22ee376857f0e49186e0f6861a91631bac33a85f8915f1bd40ab8516915b36cc7dc8f389157155c48e48a5a22a147402984ee86cb193c30f41018c7a0b141d683a90d8e04041b28632914303dc07d854a913b195436e8f228fb3020418187d8911722844fb4889814a1a1c24f872490a70f6439248178b2e03942cc47a78d123f9434547a190161a5a3adc981119a0944482443180be10c43ad47138b9e1c4a0c7c2eb031d1d6631c885289d316b44a4418f89d2063a39bc4550a9d1c660ab81948e27015413d46b189ea00b409083528cd716dc21a85fc8cb704dc7a746598d921b0c28a45a98da619aa16bc63b1fb5081e51b82d7040e16a41c78a190772192450145a98b520c5450145a9877222b2103ca37049616a452d820714ba1c6c53186d71dce169431d8a5e840f22ac32a82068b53191c44e44578b6a17e2221c80110890da622186f886571cec2e1884f08761a4216bca37102e20c439d82d70e3629741958a610caa1a4a195c39d22550b5e53182d714b628dc40b88291db21b5c1958717077e20ac3b18369114a176c2eb860714ba1054415876310523b6436b8717077e0da448e85530f9e222c00687eb083e109c5228fa902320ea475e8a5314be359c165802c86d3168436385af075245fc52f432b86462984452864f0caa297c52e85af12910b5e51b881710621cec1918a61115e1a4c53186d70646298450183b914320cac1c7881710521e9c76c88310e7620ac3ed87a10fea2224325864f0cb2196c32a8a5f14ba16d480f862f056e169c78982cb00a2092c2e286af0b52115c38c86b1079e28a41b3836903be1cdc34b80cd05ad1ac61c78f13054a39e222bc447111600341df871307fe065c07b8543005a115c529432b8d620cac3ac48af862a28da453c38f0f652296135889d84de229c5014817862a280c4528817113a0e7438386c30d7e3c5c2eb8a1914b6094471e4817864629843888f4b14c61c6c1ce861114ba296c2d1865505621a4c40a88170fea1fdc2e1884f082a10b421e843b1d0a34f42498518915b3c4c50c48a5914a22ae1918a60914b229452e824b062a280c32a88ab14b6081e103886e915709bc453c3b91431229638d889c914322dc7c8886e913b3d2c531489b86fa3d3a44cc37d20091876673861c912b01542b9488f87561af41d680810e1e18ec3248f3090e70b2415f801e90af078403f80e51f0521560ef884c81db03b40e7819a8f6312c481187b08c5718ac43048538b5e18ba425c5b50ff5) (ReplayFast.packedGroup 6 0x278c4d2811513990e261c487be8ec316bc30888c083f30c2418b85ca8297052c5e78a5f03f227aa3a6cbd907662d42389c57d2159066e1d9808481cb03940cd47119ef614fa384c6d113011c1624091988dd3039c42746e5830a209a360c0e70ec119ae1ca89308c6716d4458424184821c4a107c525041d18ae378866a835f126431540ed835e03b22fdc6ed11a9162626688a48af70f843d243eb84360faa2a0d1550a8114ae2bd889086d318b4319849d0a550c160288f0c83071ef43a6806a81c3060c07042e3887e34fc1588e9e83f72174744414b829607ec1008a3c8297352c4ee4085860a2d840428b4506d20b8c5af814b0dfe2e7443288330fde16242c68553094202f422443698bf62cac1b48b4f060a0e345b045fb810a2d140a58b1b040227240fe8f41143d0da636783690c8e1c3a171c5fb05c60c1437f8b608c17265437f455f8abe0e82302c64b1d7517ee04284a91689157e25086968a7f3b8400f4389906e1d921b5c6c90d823d542a28f1a83430e1429f414b860a2d841b58a1f010a052c0d08b39173a02145a28649013e40446968b2a83430dac8aa8a1e829702145ce830516c2052c1b58a1f07122d7c5b1855f167213540d08fd711e623dc185455f8dae021468143058d9a0c12221c6e321c110b62ab8796871b450c6784305810a3b845ce414b8aa62d8c36b814b060a0e2618e8369810a2e72182d1e70632052e0a58b4f060a2d845af80850f562d12182cb5f16c60c145ab8cd3108e1fbc0428f5f16890c163738605060a13ec38243058b5a18148ba8ccf060a0da20a5cb5f02962d5c0428b4509521eac5b083890a3e161c59591430fd10e2638d8b1b0c1602145a28b630dd2341c3cb414b96c6334c2d1889d088621043fa843b0b8502160a58b6107120e7404288648713052c8928b60810b0e240a58b61010a154c46b8b5f0fbe148c2b5860b0b3e2d8c5ab84a111390e260a58b610dce02142c8814b16c21c14384821d1636086c46b8b5f0c160e345ab838907d62d8c0528d070caa3a921ccc8b91e3d0dd63778e9306720f7c1ba414b810a052c5d043718c9240421b4c49f0d110916261910d0a7a041c1cc414b91ae2d7c0428553029619545ab883d077e192c47988f7048a0da450f836b877a0c5454643699e3e0a5c18a830f06420abc1b585fa848b235c5af80850aa6052c32a8b571e9620ac3ed883d077e1c4447988f71636341c19c88650756065c0d282451672434c59542458de60a3419c837b07560ea407e8244837710ec5e14085837614740424221851a0dc2042cb2b010a2d3c1108b630abe33e45b0408584422d8c46b8b5f0abe2d840428eaf16ae16b47a588310e761a4432586d70c0e175420a8369085a02aa2afc52303771e042af8b1b11e21b9436881ba8dcb287c4e48b2b027a043c64881ba8abf157c5b0822116c6235c5af86d70df60214171c2e31061095e12b87528abf157c37287dc8abf02141108b6316ae1f542af8b608fab235c7578b5e8abf235c5af8b630caa1b742af87d71a0d1e062928b090b31021625080850a962f44250859a8a97085c2cd408589420214595851d0b2d06ee50f83bd0e1e192454640858942165c4e484a104422d8c2cd81f50a462d8436b86f910561e043e78085143e087458d83b5151a07643ea83a0810b043c1de84e3221a139c54684c116721054324854b08ee065c04281ba8fab10545e34221902e2ea440584a10b36400441c836f060e2cac1108ae517a62d5c3ea881c844323cc47b822120ae21925e9c4991fae2ce408c8415083211bc3228b4e9613085c5e8480b9016358c584480b9072192c36d88d710162d7a40bc5970942235c5e988f711e6205c2cc85971072066e249819a97a72d7c43387250e4e2d8436a864b10152f4610f88649753148c5b04b91972213ba46bc64117a62d8446b901117a1235e5d48dc50c8223cc47b88d704360834338905e91af2f4c46b8b6097a72ea42918d2497a32d8c59588d71d5a2d3c20c8f4b10561f3c08c81d91671235e4328bd311ae287c1de8bd11519235e47b88f3175237142f7821111ad2f4e5d4821d1b89176612f85d897a3190c5e88ba9017a190c5b18ba91e9620ac3e784b708de3b8c20a8549178f046459c4ba9896e19045e386a9211e2d845d4882b0fea183c3048b4f16ae168c2e1841917a340445954bc78c96423c5b085530ad6052c5b14bc38b46179a5d4cf4b174315ac5b14b9d951a0ef400f8a1e931f263c632865d18d1263e327865518c1253e6338c6d0c9a31aa02cc07500b203244c7484f892640522bbc5770341110e2d18cd30886213a109c64f0426452a181c6330c5a0c0c345455f8abe1a42203c053129d0e2e1c5837f0279091636886f5099a147473288a509de09142034b918b2e449c2cc422b81c608aa085c51701ea042a5c6c2cb04912da60d28e6a964718fc2eb4b1d9c1a375c0b28d22963307ac1f3418f846e063a588c24b1b592c2e1ea853f8a7e3d5234ec6390d392be62ba8f5495ef15d426a90709017202c3484af39f923f8a577c1d10409216e0b2885a95cb1bac2b78ae18cfe1c8229fc3f507b61c8a22cc49708b1019e033853e95bf005c013813a95b7009c015893f08552b66099812302992b4e0298fe8959f182c6d14acd8c9e47fa560c6eb0e49012e0e3804b0389)) (q (ReplayFast.packedGroup 6 0x349610e801e96fb2df45b845d581620ca21bdc41f0ba907c60f8837a9a3315d48a24d178ad6166a688c5752035296e1a183b911a928766888a8b0ede0ef41c28a5b1439344654583bd003e2872547cd11151e007c689c3bd144134461dc801f11a93406138825f00591bf637e882b0f9e1e8c6808348843f087c1fa859917a2167a683c76306c916ce2d885b31559132655684c89a0b04942794d038a0a25aa67dc26f110d33e625d84b5018933d6806847099df3cbc2174a39940a28e2676c3b30edd33ae325915e940b0edc1da8a0499d316ec13c4a47876e291a2a8c4db0aa12abe1de8aae99cf133428d4ce38a5e144a2bbc4d50aed2ab609c8ce2947328e41de8aac94df0eec5374ce59a722cb2072c56b01c9338e093802c99b7333c51c487b876621ea64ccd27164d17461e7838519310dd637783df0ba20dd2669cddd1471333e1db83bb162d04be136812e99670eec53348a7871e169c1998f1704ba09b445386d31572328c2728ad90b6a049c0908c8c99472ae47154c9b8e56325626b84e4992320a476c882b0ec62b348e5894c991b0ccc78b838f190b09b478e85a7190303dc09d4c7b9a26427233bc0d70cd90f1e162884b063619dc33c83c9078e031263cc3330a8131860f98d9898b314748054b91899a445428e8b90896f12dc2cf4c55813e071a624c24b189123c63278ea087330874888839911e11b8e33b8679018917fe01a85fe8707358c1c184ff0dc5265670386d113292226444872298971bac4074c49882a434250fc4cd09c9039607287208ba3287c2e84c4786120c5c0624c43815e3bea620c0b10182088a185c19f06151a6e341869b187f15f40624c37892611c2570c6ed0afa2b8209bc1370b4d260619989808faf147c3eb4729851245a2343c6870e5130ce05980bf018207ac0f28c1b08d6071a434cadf06ad0dae1b588690a91307e8108c038642300a081c10303560d047ad471d803e2622006c00d0e39224e0068892867b003419e4779801a1de226ec00d09b9136e00684da901f003440740e5801a039213cc00d04f1230600688c0860b00341824781801a1e020fcc00d03f12076006881c86d300341b44399801a0e6260ec00d1b75132600684c8954b00345524adb801a2b6a55cc00d1571306e0069056829b00340a644e5801a139256cc00d15b12a660068a98982b00347c24895801a2252141c00d050524960068924923b003448e4563801a158a608c00d20c9172e00685ca980b00346464c03801a3ed2429c00d10a522b600688ac98030034878430b801a0c2a1ecc00d07b1215e00688568d6300343584671801a19c21edc00d07b514b6006852c898f00342634573801a15ca132c00d04c90f2600683c889eb003427a40d7801a035a5fdc00d19351cae006872a97f300347d44bf3801a40ca5f8c00d1d0524fe006893e97df00347d74beb801a430a40cc00d10310c36006830c8ffb00343fe4bd3801a3c225e8c00d1f71031600680c4805b00340164bc7801a3b3a5e1c24b16352ce68a5841516711b8e19986e307be427a433c33307c6186c4334ba9834a3a4a5d0c5bb23912e7619983950d1d2d8e25e908896c32a243fd4b5f9dc23dec0084169801a1bbc39283e502d10726006809f12720e843f888570391068637781a096af04ac49c4b4f813e1fc40e484471d31068600683d703412d16324809f05cd2ce61d087f101ce3552579c669107127ae2b5800d0dd6454457287250c960c1c65290568a0f141c4f547378d9e3dea048c00d0e6e06a483884550c6e0e9c57986311e1212ec04884728f330b1472f87d8884b00343cc84250fcd2cbe2e38b2b81b20ca258dc3951e251dfe3bf83a70e6d1f8e24f87e28eff18ec22a877f0c6216d47ec4b09a0e21b145844b0b820e4242584c4550efe0e9c2a64a8d8d962a260068fc894c304841724a538cea212a172c00d05c9287e006825d0e5616ec26e469b87c219f439146738c7611ca2ecc00d0bb1103e160809f0ce6101420790188ce70034339802d074e1a6a4f5c67522a127260f081bd044526d620e84ee8a0b0034099850487230e4410f83f4935b18ec8444995a106007a4c7c5570489260613390528f4f1bc43d3494f8b46440a1e0c333078124c625087a091ef1d7c362907091e718f4835908691af34bc6ce8a8891ab282c1dd8a8e901f0f548108b0a8487090c6b2880f1d7d23361c88f3c8487090c4d68d5a91831b3c7698c8c917b0f9445d48b987be2982354c70d0d51224e03f8892820b1aec35e8104916310ac452c6451c1122767598ec108763b1a19ec07f1dbe137454f427984f20cf226ec6cb09b7137426d802c8b53103c2d4459781c60fc419440e58e4a1664072859685ff0bfc0a085da91231f3c52946b38db219344d742eb8fb212643fd42bd8fea21ba11bc23705d60af2076c0ed0d6601aa42ec1a909ba041238ec0810e39213e05680c1097d211e7a99031214120de30a8e9e903b3ea46cc406b8066033c0b3806a902f05740f18e169017039c25f42e39d2e0b8c74547d5931e253a032c0d900c91efe162875885871b0c36385f880cb11cc032846e850f0b0c2de82868f5710e428d47a58a3e22f23cbc675203d04364d389b514a20434598405580aa3daa3c0c25b04d200b23b2c4cd1dea13ba08ac115119a043c0868b2e822b) (ReplayFast.packedGroup 6 0x292c8a18a688ce306ec0cd45e7907234242498c411a2d176655284151616139a0ddd07303750d1e80088391a12124c68b83eb1e250cb64c483b5101208041a38a06837717640dd832d1312080451d86b3101106ee19685d903761d343388d55040221ec36d86f910621cec400882b0f9e0ed45718ae722aa16ac32689fd0bce47cc21d81188ce32f646aa82010d662f522ecc32d0bb219c451c46999476357c52145d9865a1b6c2ec82010d321d3437c882b10521d8c76c87a310f70ed45718d6b15d51e8e5ea8d5f17b91d3619680108d3317ec008874d003e400441c856b21120c1c34c8c1b076a22d23a6c5fb126a007c80088390ad642241838699183517666aa832d9de619c4196887b0ce20cb40dd83190bb2137c3a68ed710661fbc418873b0f46094c1d989c523b227ac5a047a38dee0e8c30a8cc31dc10d262978cc0868f19344fe843b0bcd0cb60dd86711de61b6c37c882b0ec61f3c3d189d9162e336c196811306920d1c1258d2b082a220e35781768ce31d740ddca61032606ec9018a61032606ec00889e683772ecc55380111465064e53089ff04021b6c4538a951dae20ac41888290ec6200439d8ed9148e323c1db888314920ccc18b81bb1d7a293452886ed0ce217ec0c98ab717d52a5653089ff04021b6c5d98bb50df220ac41887f510021cec8a5831903762ee2453c9ff14c2080476b882b10521d8c76c88a717fe16ac13383331d7a301c3768ad302ed17762ee914a94c327fc779820114c228e436d86f910561fd441888010e76452c51d81bb23122022530cef3003927fe4ff8d55131127fe1b889ff10e117661d985d8914f1b6c2ebc6f910561d8c453457f8afe30fa296c7c1182508c689786470bae1b1c296403b9c8e00ec14b82311cd127fe76b882b0ec61fd45d78c9893f70ecc84d48a7a1b216944538c8e93cf0edc1da89fe8a5b466c2964999876e0ed44fd493f876624961db8a108efb0edc1da89988d6b1d8c3fa8a95160d177620a81768b671fac4b485b3006d132689d8aa513ce1b1c3be4263a25e191c35a82630bba10a426441bb8c9a06ec4fe48518b6221421c0c6c90701234e1998a6081cb1bb407247658a3a1d9200bc023002d1c4e1bd893e8b2f0bec2cb45b18dda1c4a1bdc5b106f515ee07788d285e301f449241db817e15ea00bc01715b5001e1788006800b076c0024425a2121092552d12f154930068108c0084cb09946a94baf8b4a2a568a58a03a226229e20a824b02ed1ac61dc8a9482ef2d140bb87f08bb32d545838b511aea2c5a168c943114d080669385d91de6007c2ec8ef315622ebc16882011b3e1b6c6cd8e0f114a28e2100c6f70a5e089c1da83b713fe266450189fb04021b6c7188e0f0c0e28e2168c33312861c242d085b70b5a16e45568a3905a242422eccef30da6250c1998d97175e1ac400885d904da3c740d18c9a8bb30ccc4a186f10da64244531810715b2048c37f86cb194620ac26087cf09c6236c3038adb0bb12ebe4a1888782b2221a358cef315621ac4125826f175e28e2358cef306662ac44a18d970da642444348e6b0dfe03dc415813b0fea014c2f28a391fde20243588d9514861b6c64845e58c0e17924d5c4410b191ca656c81230e5126764ce83bd1355367e51383bd1529229630388a49b3b19142eb4d9b954e28ce1de8a329563366c55883bd1479366e1da83b7141131862978f06923b192404e8053126211da3bcc13b005203dc4508c6112391d0614482488e53328c39484e484af26cc3a0403b859e06b404f8d9b0076095c047467f8cfe1de26cbc6d3099a44542c4812709c92cce2db91c88f931f2426a84e482b30cc4379837f051a0ddc369815916661caa6cad14d1af1116678c84590a353626136805306b1349e4a18d269b0b2ab439583588d632b9419986b112861bac08d90010ad6035c40c859a9afb0ccc569c6d31fd22b4c136909087030cd4556838109e935e67538b8687c30f8c1f08bea990b321478946b187c6186c560457d872a13d435844d3871e1b2426984d105c90f66251857d07b133b61ea88888edf33b4733876e949b29341db8bb89acb0a246b24b4f882a2d3a6bac64f05751ac6358802705c935ae32e82ba9acf264481a897c94c30e5453085a69acb0b041244d6387aa2b02684d00120a220e2669c64f18a1333e68483bb1ad51ca616087288d13124c34440ed8a6e03b22a8cccf19a5069e0d385508a9b069c2a7854d0d92186a2a7c1a70a9d341630d8d988ce322ec33884a2956f0f8c45d4aaf8d8a34146084a43956e290a51dcaaf140e0ed451d4aaf876e2aba516cb73076e28b242ec34110b9357e1998ebc9abb07cc1fa4d4f9aa609b412e8d4e9ab70ee40424d55802247a26a9c35106b204cc27a4d4f8a0a13d41a94d4b83e607bc2894ab7876e352a521ca43077a2ada6a5c3b5141d2c661998f131a922c6478e4d4986663c4c81e83a89a8f02fc1668d4690d30cd44344d4787a6410a69cc3bb1b2929fe1de8a7e96470ee44fd463f8c7e09bc2968b230d8e466a0f6c5611721040e0f68102897309bc25c4a1f8da2287a452c26f114912ae2a984a10955344e08c8b3a868f0d1c4b34a5b91aa296c6894b0f96f60ecc5874bfb82da2fec2a04d2d8e564242694cb71076a2a72693c3950da60ccc78985a704ba09b4090814d1945))) (q (q (ReplayFast.packedGroup 6 0x64c00d871d033610a6214893f07662c043ce8d3b160510a657f8b6b0776289c3ce8d3b16d904c600d8193042e108c098871d025a1fc41d0865121323e5210bc1930dfe20ac3b187f516fa1c742d2914b2226105412581770075066e5b783b3160904c60a481310075064e0cd819315621ddc0cd819323cd066e338819310ca006c33582170326066a10bc193042e2f8c00d8f41176e1b6c37c882b10621cec196891117ad0cb6255909c842f006c25b819300363d045db8643127a1b6c5e786f9013e34542618bc50aee1ad20c9c01b065a18fc10b81931311085e00d832d0972138c00d8525042e44040c985210db61ac421444e380360cb40c984e2865b1b6c21486fb0326148443a83b710621cec4008a390b4a0cb46474875803647140c98d54825704ac8494193a0e6064a37ed10d0232041c5a741938036064c5ce86fd10ea10a2404c6490e1e231407246fd8a4210a400d86490f3a422436d86fb0766175c7a0864910523b645a886fd11d6464c29280e516a914867568520861b19041868779810201f4173430d8bf62adc18645218852006c29087791312281436d88088ef312dc00f452180362e7400d84290ef21484438877910eb1b6c1db83b31c1e286a290c6db0a4210541d98c8f10e91de636d83b30bae12dc7a086410f3a422437ecb27168234ec59a44298dfa006c31f84288dfb1de437e8a390db6006c21488098df620ac3fa8bc322251de62148777a38a006a37ec01b173a10a2255c4150abd10a6214898920e61bf400d8525042e44043bb84290db61bec3bc84ab16411de60088bd88dfb1c74214c911003610a436d8cdb191e105437e85218a42402a214c77700363d043bc8525042e440436d86fb106210a47078bd909562f723bcc77700361b6c37d882b0ec61fd43bc879d1012220e2d28a03191d20263248bcd1a762f023cec4d517f51de637d882b0fea3d0459c8bb28eef0c644c48319003612dc38e474d96260eec51a46fd9c1e21c225bc525096d1ad67eb830c8d631bec4148ed91c26464c11c44ab90523b64418873b0c9e463425586908ce32e7400d4275842e2d5a098c13104e918fe1378b1a896f085c25b44c9815202d41944429977223c45de4275a25e09d426490950ca210a427a460f867e0b04296c3af13662a7a274cd0109d1138e25c871c868f12e400d426387020d4a118c3b5076626a20fcc3b513a906ee1db83b3133506761db8d7282d70ecc592414b8b5a1c22089d0130a3500de01b87eb003b04d40928c108037006c00e8b750f3a006c00e814b16ea1bfc41587cf022608045cf816b1cda42ac5c0826f0bb105ae5d286ff10621cec41587f51732462c20a855f1cd9052e00d801d16ea0c647364113803642c400ec01b022600740a4411380360c6408982010296007451683b70d6628c20a5cb730d662dda0a4c9991b3d044e00d801d007724fc4c38afe803b006c00e82010076409c0a5816b04de0d1c0a4882b10621f3c39d819d03b24244083910d171e044c349419d9af22e0a0b5c01b02d60044694416b8296007401d82010036099c0b58267046105ae1a38149174620ac3e7902703b24244083816b221a2e3c5c48c91172505ae5c18b7f19222e1a0a5c489003900ee00f814b007600720a5c01d1302007a00ec01b003a043e4fd810e82272e3c3268b8a821f1ac457f401d9222006c00e8b7d0dfe20ac2d283b30d69007600d8aff13a20c645bb86ff10561fd400e8ea716f60dbc5b58911229a2dc200ec6ff10561d8c3e7801d16d6044c27388910dfa138c20a824b1105007637f882b0fea067459c8b70803706ec00e8ab1003a043c0dd81f900361d343239088803707e41338201003a043c0dd860f02960dbc62c8589082a006c131912f084213d4157868e80371b6c37c816b10523b6400d867082d70edc536414b83f2099c2d981bb021e00740fc82670296080484881070db61be441987ef0eee0edc4d18a6d14be29a40b589ab0035007608781bb0c1e1b6c37c88291db220ac3e7863f1012080400e88a704de007c1a3852d0ef242440ec8107221a30d43e08c2a8ef31b6c37c882b0f9e1de2453c6db0df220a476c88310e76007c0088c530ce230343494809901218fe488863e8bb3284c13985d88c7f07e413382010c7e043c0dd860f0db61be44148ed910561f3c01d83470a5a19c43bc87a1094231ea3bcd09103b2041c8868c308ce3314c62687c118ad14b6607852d181100ee37b826706863c4c157852f007518fe4c081f98ce2043e0dd81f9156206ec4ee86db0df220ac0fc8a3d07760214100860f17c61f3c133863f0c8e1de45db810f09ce105481582af1ded1de613385b28c7f2f7c3698a3d127a277437c88330fde20ac3fa8bd72316105431f8bb712f62f1426a8333212224743bc813b10f73cbc6ab463f98b22f3c0a58d4483f3183c0dd8be303f200445eb91e7040209bc00f834717ce332c75141f98c1e06ec5f186db03f2099c31f8bd7046308c41578f128c7f08045ef86f910561fd48c5841512620e820fcc1bb010a06ec4ee86db06e22edc6908bc50aee45540ec90b31fae07e2307c1bb06322ac443d86d3223606ec18c860f00224792307c31903762ac443d81bb063224f4453860f0c7d229e0088bd690f70c64404c1bb23cd1e8e677813a8e9b1b6c37c882b076e) (ReplayFast.packedGroup 6 0x7fa033c3330052250c6a7868f01720cd4026806683ff27d44f881ff13c50cd601486d312860ccc78985a71a9e09b40918c948593030c6a6427589ae37da0d3c8db221a47ca0cacb630051064e0c98c9d199102864bb8fca80df09bc34e406785fa1754345402986661b4c4a1827511a6019c7bb840b066a00a45ce804d00de02e458c80bf065a142c2a4406f809a09d45ce83351286234c03384010da60e441998f770be601bc360847080df02847bd84ca80cf0cd44a1827511a600a4199804d00de019a0c9cc1712be304a037c5251fce0e3c196406792861b4c13a83910b4e234c0158ab900520ccc2728335020e3cf45ce804d00ce1afc3738413082a06540c2806f02de0e3c289832d0aa63f5c2e581a700760e2427387d30f9a200c76c86990325069e164828e832b013413a8391173a250c46980670b4e00ac55c833500520ccc0d3838f065a15242878195188637e43dc867316310e3e30d8d40834f0cd44a1827511a601341c88b9d00ce1afc20984150dce1b542d3802b157200a419984fd034e152419641a7809a250c13a88d300560cd42d381071e7a2e741c880bf034e2c6405c864b07de259c1c743ef87de139c3e68ed914861c5c38a8e77094e155c68d8b9687df2ff41c48bf50aae306219ac94304ea234c0148b9d06660e44026862f08a22c6405f832c80cf250c2d3802b15720ccc369883f066a1b2c2dd8b19015e1c3c05086411dfa019a1c4cbfd149e2eec60c838917090f461db8a7c872309b4876438f93ce366a1c0c9f513e6222c4f841fd93da07f44ef42758666169c1688f1304da250c13a804d07020e4409d801901ee36641d5861b03ca0e3c2ce43918b4e250c789825d070209b45e389b515590e0619985a71e2609b4347804d0da60e0409d80f71b323fbc19b438f8da61964783851305ca18a480643818a3a09d64a187b304ea0e041998c84870309d41c0804d06222c621c0c275009a0ccc78985a7163209741368127155a02bc05f80c3178e028419684bf136a13b4228847084eb1ecc13a4359a25614ba13acf13009a0e04136827504ba1b4c3738359071e13d401683530ac2136407b8d990182186c3d5438f84da175a1c0cf1304da09d4297825d009a1b4c2eb84f5005a0d4c2b080f7075620742708d4a86b30ccc0cd434d8efa267213ac2750c6e404213ac04d1e26097413683330b4e09d40148e71066e10941964337817e02b4194432d83563662168c58b1f7e0eaa148c6ed0cf64862147c4531ff9098e3268cd284ab350c70d81651bc5011e0238071008a0d62026c38f009a0a8c789404d809a09541c78f1f0da61c3c335804d071e095478f82fb22220c8406285690ced09565b1804c80cf407423840518a5e20da026c0510dea01341f88a3e809b0144026838f0da6019c12a85250e31095637a83311132066c148837680cf147462c82550e1d014681b8267153640dc4a1804d04ba01441f883d080a30c3c026838f064201441c883f5042203142b48b91027603dc1ff404d871e01347b0839f0da63dec7798c8c809b013437a83cf147d0136244832d071e10744a1826306b20d4c026833700ce11c4204872a84c7098c196894305a2262c18783151ce20a3c137826d1e2211c4427881a851f262c1c78351051e019c67a432d8912098c4a182d1071e0ccc1a8835300a23d8c30a832d0afa0974347830f06420e042cc834c8703352431f8fd707910d3630a8346865b14bc74f428f871e134c14742638e62122426688cd071e1b4c4a1838104c614041f78127065a1ddc182834d1eed1dde1c785b3051f1854187828e865b10d41964731891223341c789430702098c1f78127206e099c12e872b061e0c840268731109e3bf40ae8c1519ce1afc209473188e2114c228863e866b1cc428d428f86a20ad419a828e865b0cb43848337066a3612398c1730a21019e6c480668bd717ac4f046b593c2090a358c839092634222b0c5b50ac119c637885b513c217f22b0c629192a00b21e8c9ad07a20f4c06b863f0ac2166a335c1f3186519467598ec7088235a231fc3331cd6351c54f45218a42348a13ac4f504e918be04184530af9175e014813b0b4d166637480b88ac73a2c4b88d3e8a43394421f8e5489e31cc431744e38c5e18c40418a8889bb014c21540198052006409d44d38c8a107c81544b98da6250c19984dc896f1f540528ecc85b30b648b7441d891e202a10bc4910b3107ee0fd821722d9098e276841d04c50e0626984ef09e21074093838105c910a62339010868f350c74d843f1d1d0cb636385b70b7209d65568352845b19345394217a30e10ec69b419b86a20d4c028822c832729dc1de8af482d33c547e041499ae2462a098c56b02d104ae4b48423155d043e7a4814d0ac500ee01d81930f1a006e0c9803b003604ac5ba810f04ea39b2095c193033604c400d812b0076064c0988645172a006c7a084288263064c01d801b1e822e040988ba51732066c37f882b10621cec19641318912043e0c990b10077064c087803b0291043e0988193021e00ee488803a82630d1c01dc01b032604c401d84b70036064c098803b042e2e740a444b796e20edc1da8a2b04ea2a7210bc275002100ee00d819302622df401d810f0bae1b5c2928809161d04c6098819300362e740cdc01f029104c610b81310c8a)) (q (ReplayFast.packedGroup 6 0x17da0a6c2a9052618ca093c52d048e019e7358a9f008f02fc16689b28037122400d4045871e0ed4023401b850a00a41cb804d00ce00ec00d8be918da2eac63487d518ca346c2d588410ec6436c8bf814c8037006c02290ab024e0134033803b04de00a41cb81ff047a319c6358c19076a2bf40a682b7214242dc2ec423d8052011400d826f14c6250c8488123182208f432383f6847b0134014839700ce049c02281ff00761f54144823d0dba438c38b423d878a44120ffc01b04de424409190ab14c60ccc4a186d30c0e08f42f24045824e0134033803b00520e5c1e88127003609bc8488333009a019c0148395072e0a140228053084600ec64083ab075e0efc15b81ff116e21043b190a107dd07fe01d83b714e1011600d826f0b6607fc0148395003609bc434833300ce013477b864700890a2601d90de850b229400d4127809a00a400d806700760e5c5f28bed024e2f84142804d072e42ac5dd826f2122048c4a18a6318222de436f83330512105414e894d1d7a0efc40383c10fa214d214ec8410f9e046463c8bc8851309bc4c64285809a019c01d8029072e29041de804d00ce00ec014839717ca049c5f085ab17da193c1998ab5054e053442082b71a0d049e00d826f21220ccc4a186d30c0e179402981272156048c11ecc951161049e0268067007600a41cb801b04d62ad401d833480cf01340148397050a0a7486e829d003609bc8488107009a16bc199823d00de019c5d186fb10561f3c09382bd05860a248558c391eba305a161c3b714f50af6026801b00de09bc84885af066608f414e806717461bec41587cf024e20a476c8285076a014c5508d1b076e192c5058789024615ca093c05304b20b0c0838415024e139c5dc429d803601bc1379091009a16bc199823d050a019c0148397057a433414e83b5009a00a41cb801b00ce01bc142826f212216bc199823d057a0a74083841515e22a8c3e088410f9e16cc2738ac4853b013401483970036019c037826f050a42442d78333047a0af455a8335083e0a7219ac3bd14810af615e805304b20b0c0918a42857b014c1998259057a3b741df83ab01ee0b0e20f802c857b014c32586550f1215cc0918a3a829b0ccc026814c854f129475e429d8666250c014804d069e04cc0918505151208f2144c333034a34143a3428586660134162814c847b2e34165828504ad086e41581fd94720af451d41958b723592022cf89008a0ea20a2c9430a0a16d41a6404794820ef455a4045847a403a00dc029072a0e5c02680450c2a06544d6801b014a1f5419981452122373412582a704ce3c7402382891add0516026804500520e5c4d68333032a006c3ea80a5035a18540fe8583072a0d3c0a282d11c9238d46ff85ff043506560148397008a185402689ad007602943ea819504370ab46b74195809a01140148397135a0ccc1ca803b0faa029430a86d304363ae41c081952122373412582671e3a011c144c58b02c637fa0cac4ed0329086e01d87d5014a10f422083811d8a3b24340900c829b0c2412b40e18c764042022c1fd00520e540a682b3054e0a7414480e12122011403880a90e8a2b6405d40e181aa03840e583571f4a083410d86e30585038636980dd06960384338859e851300a40a682a721220134014839503fa0534022834b00e202a40568d991b2e32020a6c1fd029a409c14486f11af90a261448267212200a40a6828904ce04cc1a586d312861ca2196c0e7201e463c1944289829a00a40268289072e006c0a3c011028d0a2620e8029029a0cb409986d30b6a0d2c37886cb09ae250c205828918090cb60a6802906960d3c14f81330b6a1b4c4a18b8d194505360a6826721220cb4014834b082607f20a6c3ff065a07f401483950de2445428e84cd0b12042c1a7834b024e0532124c3c518b90536200804d0da6250c5f8833508f205340be8249058e1752209c9431b2d0ffe0fe8c5906590d361448b8c865b00a41a68333009a00a41ca81fd0da60ffc4d68ee115be39ac07b870f08ba3f9c19680bf03d637f21ffc029072a0ccc56f8195003201340ff86d30486104c21b85b5066610941d583a901ee0ffc7c444258ca2090c27d823d05f60f9c0f5832921de0bc4238441d8da6250c199909104ba09b42b043898da601341c444138d6a1942205c94306960134369840b05fa19c4299865110361b0416289b2881716d405d43ff8c923f7c23b809d00590fbe1db8a76871f28341db8ab483fb00a415681fc84ab3ae4764843b1d8907f636987110da600a41cb804d072a095430a8333071e42441338f7b00763c742c581fc871f0ccc30a86d305a20e247bd81fd844e02943ea8e351ade37fc0b281fd13490e267bd803a870300ec25b4255809a00a41ca8255054e1b4c1999091008a01c40568d990e2203dc05687c903550956199894304aa00a438485b90b6e2ab41a6c2a121210cd64a18aad1a5909560148397072a0134369894306661c4412a834f04ba099c1368561044e14bc78e858b0ace0d3212ac029072e0e540ff852f0da61c4484881950a66107432841ff855e00a209cc139143d065600c84dc80cf09bc30384448053122401440478702274c4fb83c513bd00a619a83331e26169c014878305a201340ca814504de092c347813700ce006c58c80af008e449430a87d504aa) (q (ReplayFast.packedGroup 6 0x2600486492022002406d8063034e334407083bb149628bc53a86ff106220a439d811b14da168c6c784c30156296208dc3d50dd61c8c325869281c3069c66883d51e420eec5368dad04960c3206dc009010a018e32491190e1e1af435c8288801300240708d7e8013069c0918009014235fc1dc863b0776044c37f860b105610543e787db01b604cc261910d0a7623d42238797140d002609181a7010a00244fc8a9315061bfc305882b082a1f3c3ed80db150a44340da917a8013069c0918085014218ec37f882b10621f3c3ed873b077a296c089887d142221e484e86db082a036c50b84c3221a14ec22387971bd6168c6d68821049e0cbc34b80630f8e002206dc3d5204214ac1b58f250fce3dec2bc80db0d7a1adc08d80c48247069c1498957034e048c1364293810a048c1c68b3083fb3d2c418873b0b25069e18a801903fa0a4c0d38ea711a9069e0d38d7e85270ef40d381fd00320a4c5048ea714150a4e36b83b9010a288432789ae83fb00640fe41a78032069a147c64b109505664558159227107f62e0918903f9024622a87d90f321b1404841339bea04ca0d3c63b202244647bd86b90d7a069c144d04705d60c6c1e442859676376c5964275858a212c33c825684e7192c316426d87720eec50742678b760a3a12ec4d11369091e364833c84870fb460f42378dd619fa10dc0191439024604882178efe2c22100c0d905e107fe09983b907762802050c0a1077239ba050c0a1141d07f60d388d682030b14080870083f30b143cc83ad0ffe126418541a98c7a0b143fd89b30dc613c20d3cf4b1056450c089419b8dde22e20cac2170b3d05663258834829b0064438401d8d8a007427941478caa29e20a2c2b7108d050e16584c682730f5460f41199586046456841379a262cb2099ca85077a285a097c3bb1645049e334875882470f5454b4121965a443459d40fb81f62862081c3d50dda1a0c25185750205044e69c8a1481f70ef41dd8a8681571bb457c40a187762a4a033c79f1fed011e3788c04808b19d43ac402b9ece1e6c11b4029889e031200dc67d0cf6031200cc0191286221c00c801b00520e5c2ae402980360ccc4a180190da62ccc0158029008a099c0ca85052121011636980190666006c5998943005600a40fb80452122051456c8505003e1d04163856b15ca035c60d40459286353c19980190e560534867402b803615d40a1801b00561b4c19984d51aae15d400c86eb1286162c0d48045008e04e46304029803600a477983330da60064599802b0dd6250c09385b50cea10bc36582e50a0e342c14f80aa808f1bac41c856b022500ae00c86eb0666250c3698395173a234c30683911e26169c01585b703fe12e40334045a12209b412e8943003212e42db81a68053013484882670089006602686d3008e0e5c89280190142353c19982751566066a00cc0470dce0e5c369894306663c4c2d3825d04da2ae400c802911a6149c0914029808e00641c186e7072e3c4c090802880331b4c02386e70666250c1cb8f1304ba169c1368ab90d961684090824b15663d34892904d009a006c4318f0110ce0aac6be852710a23eec00c851b15ee154c097813301f612840fd4133977e275c51b8bb1179a34344b7412f83f612840fc80fb8b0e07f43f4402981f600a2090c047072e3d8207dc2951b4501be06b8472808f011c67d8a4500de013436980fb1ef6051a07dc06f008e291407d40478da63fbc00d833312861b4c37680470c1a07dc090826704e60c5c04f8b450d1e424453286130612311c160840f02b215fc5558f0e8243011c839801b06661b4c4d6812f003e0d4c09b81330485011e00d86ed20e60ccc4a186d30242099c5ce8649062e4244168804704021e8c04e805305ce0c242bf88890e420f8c5f583fd186d080602386ed099a34646ab860f0a5a16fc15f8f770afe339a023caf7058a14b200cc6ed0666250c02686d30402179c00c825d0e56011c80e8d1080330ccc369909110d20064123821a84871bb43588d091a2e18547f485b101ba090a13ccff9183909be21385da848f13542df8d56833716ec00f402980520cc40cd8376824f049c7fa821b95be019a023c047003e3c740d5820189b221ea0d3d09110ba1caa097c12f003d05667dd8fa301ea3ffc05f80c10d0d04be800856b0d620fac2cd404580de0112090c06f01f70134022406f8da601bc0268a4520f600ea037c12119f60484137804d0da6006c01d825900de11142d7841f084e13d47899091053e2e3401680fb1aad0096012842b0e79048e7bb88ae82430e24198804d0242048c10085b5103d048e12381211e26092c1c4865b009a04ba090c3890662091c1a8812112860562090c3890662091c090835104ba25ac09981070246013436989431a060a1413c801116d2086c41587cf034d09e65448278850b2e84565421b9e963d4c628412187120cc4123812104360a340cd8dbe843701341238f13049604be10d86d9147504861238389025e169c789825d1286234c19886d3024233a40334157893e0c0a090c389025e250c1238f1304ba136c02685a702420a1446983310da61bd452e81571eee0efc8458553107a290a10dc21b0df10a16789894306621b4c1ba40e58a4a0392123c04d06fe26b401d423d994a306a0ffc5bb0dd619d47bb8d0b052a) (ReplayFast.packedGroup 6 0x5c24f8273046e1e9a00bc01706460c3c190839b042a091413682e2802f0e6c10a81fb07ea0c3c191832107360854122806d056209b412182a3062a096c0a8825700320a6400b812d0e2606140e5817b0aa60efc7cf83a70a4e05bc3878cd51926335c64f8caf196a32dc67083fb0bc603ac01f818e82df1c34236863b16be09543ea883d109104b6187839b00da0ac4136825706460c8410a82450346005e151821502de005c0c281c4802f08540c8889d023e04b400b8f0f080a071c236905d0a2d095e187839b042a095c121c21500fe02cc12141fb84da0e6c191830f0642085412283470ac607ec8b5896309fe2f4c0c6890f1ede1c3c203846d038e0e9427e883e848b091478f8efc848b07cc1228bd084db258c13642739fb243ea136c2150736126c12b425b842a0e6c041849704af3574601416f82de0712127c239003d091603f8243816e1ff211cc63b070a456c38782198536330a090c1211c85085e213869d1aa1083675d803a841700ec7468846840716b43038d9c8403017c03d84811f1500964a9802483a700a401d41b5a10e1b1c3ec41a984a2006458641a7918e2c320acc82b10521f6c76c815882af1ba4456414389261a2a09cc5ff192d04de40d8600826739442438e58825f1b1413b8bc68247195462b412184fa368208dc21313ca187208cc339208e028484383dd02320c5c0d441198b76068c544878101322992088c339079e289204dc33b0135043e19c9046820f23245f040b997d20ecc5b240a186720f7c823409b84b60a1a043c63b20e211540844051851a36fa012c339021d004e009802480973af40424035806a0c640258035003200a437b8051074602e2028c009006a027c014803b02be0142025c029007618ec8088009006a027c00c804b005200ec88c80a1010e1a545324087813e0b3c31d81ad02be026c083870f1906021c63b40a1841a1654224844f188d00d601a802900320282084c1570c59012e00c804a81b7006411c404b821200a4025803b0c761bdc80883a30a5e02e66608ee08097036c0148109007618ec00486ff106220cc39d87ef0f0a08e47e584a90b1a1a440fa864b009602e40a184c7004e138a028c2cf14ca0a8415282a300a104260af8009035a0424167809f1dc2044404d8c83010e31dc083c06d020d04466608cdd190e0acc0438c7c821300d406d41079e0a061449c40db8052028637f882b2286364a04dc18b030e24e2031c63b1dd2018a028cd4300ce3632014c0190051012e09a809a805300a401ac6d116be0022014c315001200d410a82530432082c014805120ba1a6c025405181b612f4004403580520f5406d8009006a007a014c3150052012e06d801f001100a637b80db064618ec00485c100963c9c2cb821504a6082c10c80290dc60144105863b1ef61af48ae83ab0be206bc1ae404b8c763c9c025406388aa05b2025c32301b6002408d806307a6067c0e2804b17e6041c05c864b00121bfc41588310f9e1f6c39d8693024241fc1dc8ac315ba263c568406386420c8c03180a101b61bfc418873b10561f3c0048963023600a4371864b0c7614641418693089e11bc20a81188143036c00489630772216419083b90dfe20ac3e7811b00521b8c325863b0a320a0c4d7844f08de105409b4063801202841e9819f00c5028619080db0dfe20ac3e7800904a6046c01486e30212028456a8a93158e45dc4dc40a18012094c06d80290dc6192c37b83230236044431d8edd077e0284091836919c5048e1fe83a90a5e1962014c63b208a18b443980288213036c19183b910b2002408d81230211044631d85811f2e2412084c3b90dfe20c439d882b0fb61f3c3fa8e95167e2d744e7832716ce242c483918b10de44341228111082e093c08485590aaa1a5c4d784af0cae3dd2091c2530c7600d41df83c91dba113c139411b88aa1d7c3a381a50a9a1f8a01ac3e9035a3dec83183f5055e0ab41cd8cab195e331c63f81d3006a080c42d8167193e324c2c580f523b5036e06d8315001200447bd86b7023615bc2b881388237444433685ef0966214a06dc315001200441918009043a18ec7bd8ee90d7a036c37f882b0f9e1f6c1dc81230aa6046c1df8217107a2b1c1228ad48247444433685ef09660f2478f83ab033e090a06dc0090c763ba4191821d10b21be441587cf0fb6036c2a9811b077e20f410b8b31048a2cfa08dcf7b043a3c7c157811b20c632ba08dcf7b1e3e0ab41578c7f043a32ac2c181ad02363cd427f85ff193d046e7bd858f0732040e1578cdc81b7002431d8ee9064619b483884a10f420a12050c58b02ba0d041d5406387560d048ed40098032002401d80631312294c04b8b11199d025e31d82c514ca027404b826700fa2fe460089b307c2006c227863080c7002401d806301b60282070c2c514ca099c03e809d17f23004164820081b723b436d86fb10621cec48a86931312192c32a884b199d028605083bb00120ecc51340a18012249457f4063801200ec03180a1058a04047fd83e3089e09e2050c0090076018c16289190cc61af412b40639312002600c80090c924044031400980c61b440048617034e02840818f7e80c70c54031800901b6044c2d2812f07760ee43418e3f0aea130c50040db8226002406d875d14fd036e004875d1421018e0d383150141))))) (q (q (q (ReplayFast.packedGroup 6 0x37603a80211b62001405480eb03be3dc442682e90eda224c3a884b11c19022e69180211b6200cc0028e0108b6118c72a82871af603346eb81b301160222065cdd700d300846d880eb036e00e400281610eda1dc43b3812d022d01560108db10152117c01e8d7b0ea61d543a88075019606dc3b48f810f16015425f80dd1c0201a428180d281bb032c0108db1036e015400282d309be3edc6eb817b06b101a60108db100d213fc069c1611bad01a6728805f004236c400280a91cb204cc0ea8fa1109a0ba46eb81e91829015600285830b1e08140ea8e5880a700840358db0807b00846d8845f096235ea018c8551bad008e22d8e548043395c0188cb1007a01540108e4f00a613b420080231e2203e4322811f126d0086010825b1caa163c01e80310a4a140c3b2827680ab02a40188cb11dc239f201ec0a90dca1484010803d1c9e149401884691af613b402980210b1e39642ca8e0d000a320409d845b1c02228472981b10a6e267a01ec0a90dca44d4691403180aa00c46bd81c30042167c01e8e4f00aa096c72a40558062058c6bd403d806235ec234803d01ba148201ec0311af6070c01080a9007a348c034859e807b00c46bd81c31c1a070470081cf0042160c00281ad1caa034c102878b1cb6395c2768055052900c601080f1006203cc01e8e4f01ef32c411d40f38b3e166c27d8520806303c40d68021037a38040188dd7050e03be2ca8e56806303bc0eb80051fa6348c01880c90e9e0222078c03d1c9e037605480691cad00f601e80c90196348c06e8e0c807b00840548e5701e6375c372803d035a160c0028d23088239542ca80f081e7395c01e8021035a160c00280a909fe39643728d23088239542ca8e0d03aa3faa078ce0d0f0e2bba045d0231f6d00860548e570dca348c0108e4f0116110472a408b9cae2a046588e5b0d46395c0108e4f0152096c89b8eef1ca900860548e57004201a60c280568043395c04580211ca201a469180f71caa119c0b98fa71bae03c47818e0c81e3348c00284691af6116c729848107f603240bf813f08663fdc0e8874308621dac3da8811029e112c07880f30dc216ac32f85e882e7149c844868c827f348c0648031000a060a07bc02104d9022e0458e5681d311a46bd408b81ea375c07b8e01000a3edc3b6875100d23ef40108e51011614bc78181851c1a348c067843f1caa11a480b8d7a811702a465885270dce209c21785cd0b9e0ad2010c05300d232c478882931c02008401180e901f203d46eb808b023f16b4314408b83ae1004002898b0ab6394c72c8fb70a6e022a011c01902810086034805308023c4408f8023004225648b186031cb5047e03480531e2210044888645015232c409f811f0b9e10bc0be80c1092a0da400f411f8152047c413806900a63c440b985cd056905ce658842f0a02395a09fc06900a63c442008265005a304409f8e570526380400280a919621b940b981811a46375c706857b052a08fc4f042958e92033c002874b1c6d0a4e03480531e2201fc07b8c110802191414981c109d224da149c0531e22191400c82fe80d301a472b42899f6e375a034c0691caa13b4727825b815211043728d2280d301a4214900a80d313b454080a9196244dc72d848f1fc1001672b80691c1a02a40af80051caa165412d822519623fbc427425b80d238340028e55196208ae2ca8710844f165411282270646213a0b1c46b004f32c43874005845600140af80d5000a01a47068cb1004e0de46d84027804e348a036ccb11fa1009e0b1825b1bad00160af8cb1050a393c1448dd7000a02cc06080271a46395c0b18db100a613b4115840109ba05f421c84f70b5a2a64217806c8457009c2508520804f0a14727815f0152015a002ce57050a393c1448dd71af601a4706815f015232c402b8d2302c636c402980270526088c11589c9035a16447008e5901de0014729840317e50a4e65880a902be01a470682851c9e0a246eb80571a46058c6d8802709da0a4c78f8276852701a470682891bae32c4054815f050a393c02b8d2302c636c40138e4d03ba016c6bd80cd044a06b40de870f1c0203bc1498e5908fa00141768e531c96189c16e801e8527033403a80a909f6394423d82ed1c96003472e82f51f1e42a2013c2fb07e200644e4806d0e1e009c07c8a91075e0b747c44289850a393c250815f0152015c143ce570a061482142c44104f109f672b80a900ae393c281843b1ca101a603482799a4609561588e5a80d307d4034825484ef006409e427388763952136c43f1ca1096e2818e568153395c72d825b01ce395406380b1196209b472c82731c9e3bc420085eb0a06375c0ef80df01b2038c6bd8e0d163a161413b8db100a602a213bc1b71ee60582054c0a917f109ce0738e550882037c691426d89f6096e07380df0a41095e27d8e5684ab395c58e815f02ce36c428180f5226e13b400c868c848b13ec72c4243874e392a11bcc930e1d046e2d2809f123e128408d4215a096021a0fdc3851985072e0d288f2838f018c00f41c58bf217f424e886083230f7c01d406782be019a083c1910686041c18a8af1077206420c7c6f5031d064600c8b5a831f0c5411c8b1e82df268401a811482a30ecc00c8084825b1d541dc87e080db13b4346401786460c3c190839b03f60ac414c826d0486) (ReplayFast.packedGroup 6 0x1aec0b683190c82019202dc64f0c92046a02bc3bb040d0106839804080a708e401a404180822cb45a8841900a50156261815880a70104596860b16a1010e11c8084808339fc5a880410da22d7a020c6d11dc2296a01fc033139500f60dd89bc807341cc4e24033864626f418c823080630efc1e2810f1375009e5af81ba80471c6c4e34021937a08c404280210b4a16ac4e2826b138d008601d83391e9620ac3b1808500460efc1d482b706ca0082011cf4b10523b6436b8085129a008618c89ca802b0efc4b6400f89861bf2006c00d1576003c18a8bb0801f00640b5400d803247da005c3d91f89001605782fd11f5000e12a8d230016000c70680a9000a393c2208e5b1cae39542478920800b03dc72b82551a46395406880211b6200cc005800509f6396476880308017000c7068cb1001601541158e568017003472a80031c1a002c007817504f9003e290800d8006383407780031c1a002c0f180a9044a05e472b400b801600846d88dd701d6008c7298e5107f6120402f80031c1a01ec007876d0f8a1d44382844b0a62185c0068e590a6e380400a81ad037e35ec01c808f0e5a0b3c11782b91f12392a00ac0031c1a07840d580151e0a395a006ce510046394c1fd84811bae009c219800f0eda1f1422585ab0c2e1c1429887730f5a177c0018e0d0152079c01e800d1c9600fc02080431c9a014c7008d770355014e1f4864b0046394c29c83cb0dc20d7c2f44043893e1c7c2b2403f835a010c01f8e008087000c706807f07b500fe002877a807b39440118e5307f612046eb80270866003c3b687c5089616ac30b87050ee61eb43b3800b004236c4075805f00f6001472e91330cbe1784326865d1cb60aac71b803f0e5a08bc11a803d1c02075c29c8043008206b4803404390421ea402183bf06020f3c1b382cd07aa0c745d6404387d20f347264041800638340f380a9008500f602f80231ca601ec0108db101d60fec01f872d000638340f380a9074e39340ee803d0082010e11485911cad01060108db1007e1d9c3a880031c1a00140d681bf022e35ec126808e807b0fa41e6400f8046394c7288dd707f6120400580211b6203ac02f807b000a1ce47db88df1cb238047268e5b055638dc01f800f08961f1c39782330485003e054807f17a6008c0074027804236c407580231ca60fec240800501521edc3dd87c50ee2112c39c8fb711be39647008e4d00fe2f4c007c3a72265002e0108db11a4600cc6eb80eb0046394c72883fb0902017c0018e0d00f600142908e571cb617d472e800b1cb2077c39c8fdd0eda1dd411787c50f7a112c21986172266197c7b880c91af60b6c7c4400b80063834658886c8007000c0138d7b001601b4727400b80060a1472a40039cae00f40108db1000635ec25887530ea23e0404480311ca1000e72b8053000600f40ea80231ca600846d8800b1ca201a41008f8100e244da005ce5700a6008c72980031c9e0fe40108db1008200f424181d500f602a424785030062375c3b6877100b603ac3e280a7001e033c691805700860c44005408980a6008c729803d0906075403d805f00d23e82038c1b901a501a6067827880a7000c0298dd704aa395c281913680a7028c17480231ca6000c72783f9004236c4020803d0906075403d800501d605847ee876d0f8a014c69180691af6015e11780231ca60a8c71b82331c960b6c16686170895014e3b8874900a5000e02b80231ca600f424181d500f600846d8800500e2348c01980cf011238040f4800300fe02a417480c50926397417a82ef04863932044cd23004236c40118e5301da00f2038c0711dd5015e06580e8807b395c72c84fb007a015612a8520807b39640548cb10922163c25f86a31cb5009e0108db1036e015a011ce57004600f41224023804e35ec0448e0d004236c40db8057091a008c72b8055226d00f60448e0d004e35ec0108db1036e015c72b80310eda1d4401e4089811235ec22f8e550046393c72b84411a46062404480d51af502260118e4f1cae008407880891ca209cc0c4848d0b2a3f041b083588113395c27d8e59011603340448e54811703c40548e570312140c6eb84fb1cb212540108db1011606b40d982271c02395423e80dc81e301d472b80211b6200140548d23019203c40d98e0101e6125420484fb0a06224c72c8dd705d203ac0ef8f710916397408e8e5a81e7008c89b40f19a4603240119137011700846d880231c9e01040458e56804f119401340898aa600c43b68751011203c401e8e0c81e312540f088570b2a117c7e08d7b0192348c0c483131f250226204849502fa262c877803d08be38346bd859501923f0469182b108ad01c60bd8e5680af395c72a80cd004236c401c80a900e203c4728843b1c9e3f3402b8e0d02f6375c044816081e303340108db10072022e27d8e5900620226852876c80e3395469180cd0a4213ec72c90a90ea63e04018c0211b6200142818030804701c401184a1004236c405485211cae118c7e680571af638340bd84b11bae1d4c7c0816080e3095c4c58403010600846d88005015239640788e010116116c2308463009239546bd8071007206cc0668a23011210ac3a984e91f02054c14440f19316125420180830042116c23084631caa35ec066847d01ba375c281828701fa41f402484e90855)) (q (ReplayFast.packedGroup 6 0x3a407c8911059e1a144bc83d5058a362a07cc82b01c203a406a802910523b6403980f9122e25e44c186db058a045c08883bf03f1044638b88b70221045e4468019077623a2088c64b0e6a0b8207cc91101c103a606a80290ec601ec03c908121420c7c170864b098a24444c140e181aa00a4415876300f601e4070908121420c7c170864b20e613144c140e181c222fc00c8d5a81c3035401480e10e6e22ca070c3b900320354014907311d1010e46e902511c10056415876301ba038481a801507720064021401590561d8c06e80e1206a1f6c03b807b01d2005411c88f901f1005606e882b0fea03843b1903501d2005411c86a4802b01cc03b807b00ea1b4c1aa837d0662226444d8261049621bc2e282e10b421bcc36581111c0a361c0e0801482231bcc369842f0b5200b2074c0d500a622fa070c0191056038407480431056038436783b9021f1a1438740e98ec6035403c8847063e181417040e18ec608e44bc810b063e12b44c140dd81c21c0c06e80e88217035403d807919ed0376088810b1282035403d807901fa20ac41487631db2045c4a390811276043c1df8edd116e037208bc0fd10561d8c3ed81110216250406a807300ee01ec19c80a11d0e2ea449d820b058224ac81a82e1204a24cc493812f19410446070870301aa00ec088840d1265044606a890d0db600ec03b807b00121bec41587db039624ac8128371124d042e00c88d907720c6444f40fd8dfe035207dc019112d03e64b0902506e2254207bc01911b903a643f83bb01c1037614782e081ab03a406a80dd01d20ecc4a240f387662382078c3b3076a225a077c3b5127503b684382c506820eb41f1803281d70ecc47440e18032236206ec0dd009a038206ec0d5062a0372074c01901c30a2c7ed40dd8772232a06ac019120500fe1c2803e81a71a4490e8586814f006405340cb8da20d22064c6ed101d02f667e80090aa102c61578372815f17ec45e83b1183902061eb83851291002e04086ed10a6002c33e857e8153322c38740a787720032051c39d20c1025e00c88d6811f1334085408ba2260212044cd3116a5020605880b70cf6002a038c4a9228644fa02dc0190745012e0268020807f08e48b0403d80822d9200ac6bb048d003601e83150019003e3e787db001d003600a8b4300b600345678b48801b00340258b47007e2d0400a8b43162a00f40ce86ff10621cec41587f514a60214032c4ab2295016e01f8b4100b600d45a4405ba0b600f2025c04b16962c540068b47002a2d0c01e88e7033a24445a0805b010a16d413a82c5109603843ec86c90d7a1b0c1a0833f04ce19e444a83050391012e5a58b15001a2d1c01e804b010a0674488805b1681012e0068b15007a239c08c819c801b00f400a8b430cce02148478b4900ca00346ec8ead168100fe00a8b4304d600f200ac5df162a00fc5a580711692106c4148ed9002a2c1468d864b007a00ec3df80351681005601e804b168e190c2ef8071007e2d2420d882b0ec62d2c58a8015010a020476e864b007a239c19c82c50f7e1fec8438b410d8a1ae435f8dad04960b9c0ce81a301322a3200ac5ab0cba187c00a8edc8097177c038803f1692106c4148ed910561d8c5a588b701020ce40254071807e2d2c2ef8b1500e22d1c04487c1116e2c140408339010a3af43b188150071022601f8b4b00e22d1c04580891681022e422873b007e01c45a385df011600e4042408b8ec200f2044c5a30caa210442188450fea1fdc1954081807a0efc0874071925200f201fc03f168e0c6401e40659c0e00f201fcb15007a00fc5a08065010a01c48a68371001901c60328085007a1fcc3fa87e5102a3a444fe8447094211244bf4065807a025c125886f0ff220c47a9905b169100fe488803d807e2d2416b803c807f03ec8398b410f0a093c014403d803e03ea01cd1950d2500ce00d8b6080630194551402787760082011c3b30032008601c80230066272c01389c30952008401889cf007a1e944e2402780421b9c01f8021006214a44e286d11e76009a01fc031007e0082018c021137e01c44e28081138644941ce8030810300cc4e589cf23f23d64325864f0aa6155c04288f7138101c63228fdb004327340108038807f217c37384cd18b21f7c2c484210b9a230201ec4cd0a3e13bc20a821305ae0212011c021139a008c0184027804e26f2018c03d004227343668b5e80431bdc01881d300e2023c010803f139d01c60388315135101c637b82cf011100c601889cf006a0284040403180a61bdc01880888047008c36680711dc226a2038c07105ae04a404240718886272a01fc03f0d9a04444de853f037500fe01f89c70ba2273401f89c70116192c4de83df1e42272c042871d03763a1c03882b7082a47fc3b188150abd023e4e681d300420f0c4e7408b83a60f7c8e640218042273201fc9cd010a1acc01f4089939a08c44de80291b862734040c23100a626f2018c9cd137a00c476e8f4b0c9620a442587fb1db2271c35c8fef116e272a038c0a11d0e0a04042406d8e6e01a6753808480bf0c64320805f00d24224191898880d306946ac406583522e6a02fc64100be1154032870f125e113435e80810c363072032c5470e1e1b4c05e405f8c821c3c32086bb0a9e017c032847280bf1aec2a7805f00cb12d425d8bee80bf) (ReplayFast.packedGroup 6 0x1f4366824b009e3f3c1578cb500ba31fc1ad86d1013e1a8467082f304fe1e54297858f0b2a337c655848b03aa033c00a404f8e1a0ad463b86a7197e110421f8cbb197a262c027847280b30c8c041809501220284350807d0622330c15080591985024635c89750076025a02cc15f196a31fc6708caf05e60164666843d19aa337427d85030316337c64f8cab0916024202cc45b08d233e466b8c89039a121402c40a1812a027e3548099921231fc66c8fd50882333204bc3190d9e1b34369827b0eb632ba04ac09506321b4c3669152812b020c35382af0d3e1ae4386803b0c5a262c049cc77197e10fc65e408380fa1af45d3407d852e086203cc70d0ef21322032c1770021011e403884306d9011600d8047008a019437f882b0fea010c00c914d10c9019600d80430299011600d80430032154402180a70036006448a8047008a006c021801910ca082c66740478dee010c00d80650086006c00c840d1311011637680790d9e16b403e86750c6a18e4022878919fe1024165804700ff09c4137407d80f20254021801904d61c7203cc01b008600642a8801b008600641c6887080cb006405e80a11311006e00d803500ca010c04b80191ef61b3c8f44065812e00ce162863d00ca0b9c18b8269006606d404180ec80670b1431e806505ce09a418b807f0065019603e8093013203b4019c1a3033e00ca00dc01b0336019200dc0650142010c00c8d9300ca0f7c0508ba9012a1bfc41987ef10621cec3768019003601e40698eb6803701940508e93032e18ec19c81f70762025402186ff1056006404f84c30aa61e14687801b1a39027e3ed853d0986364a032c0950086006438e83191222006437f882b008620c439d87f50156027c67283b3010a019459340ab8032010c04a86f70dfe20ac5d483df10661fbc418873b0dda02ac006803d01a712a406940ab8766003c8a18bc0812b0f0c00c80ab012a037448880d500861bdc04b8a5320f61854072805b80b6330a06ed0f904a5036e00c8e1c812b010c06a84c901560f0c04a86ff012e20c439d88390c96400418382910ad608f204ac0d50086036a00dc0950035035606a8af3012d03561d881310157010c00c89890786002448880190086154204bc0430075020669a8b34808741cc0218081062a007c1ea90210642002a021c081004602041ea821d2222307c2b78042810302ac040809701aa0f5408086ed03b633b206ac31d012f006404b802911ad025e1d881a0810302040148315012d020606a914707ae0884286808081ab0abc62586f706461852057c6ef07ca07c4392409f8032038405780d517761bfc41587f501c221c404f80dd082a17248a5824b14ca2eda06ec0dd177203545dd86ff10621cec2af80e0815f24445d940a7814e02ba070c0191b21037600c83191b25035600c905b1b25029e2d78d6d100a104409385af04b21b3c376842705963012036cead00da010200ac0151f15024600a882480970e7c025407b87d200648ee4079814e2b2203bc3b30e9901ce00c8b3f1a3e01dc61d839f00e501de00c8b3f1a3e0c8c61c8019167e01dc33085d104720adc6178847186901ce0398019167e0ee41b88ad480eb085c09587ea80e72fdc00c8b3f00e630ec37f882b228601d203bc02900eb0ee4614891115a901ce4f48019167e01cc28f807480e701dc6148019167e2fdc0398419179645f438d87d3129e30ba03bc6e700322cfc8c88d1e80eb028c68f40738766006459f405fa3b604f2021c7270506166a011c0bf07a6067c44740218046277c00c802107720c544db401581aa33c400c80dd06e2038400a87db00be01dc03d807500f24094039801900860eec1628885013e360c1578d8080e7017c0398090802b03a400a83b501f601ec03b87db204a22a402f83bb00c621da074c8a3077203da070c015076603da02fc05f01aa03a4070903481d3054400a405f802a0fa402f897901de244445f405f81aa017c070ccf3100d017e07080d5002a0fa401d80e905c2017c085831f0c0a260a02fc0d5002a0fa401d80e101d20b8403b807b00be25f44cb8f4b10561f6c19c8ca109aa2594812814b12a9017e06a801507d200ec07482e100f601e407885a10d561bec41587db00be03ac325862080bf01dc03d805f12b64094732894a81e301ec03c862281d7035400a83e9041903a603d807901e1038607486cf01c20b8407e882b0ec6035400a807901d60ed4423810e81d703ac03d8079132203c62d5862281d7035400a83e9015f02bc01d40e981c20b8407e882b0ec6035400a83e9007601ec03c89790b560f7c675862481c303f44158015003203ac06a801507d200ec0708e9301aa00541f4803b0672328426087db003201dc03d80e90aa615142a180f281d3035400a83e91ac200ea070c0d5002a0fa40c840dd81e2005606a80150df6035436c82e10dae1b6c35680e101ba01dc03d807901d2244c4918d6307aa154c25185430c9619d48e9891a81d3035436c82e10ba20372070c0d5002a038406a80dd01d200a400a80730156135437880f90406181c2d6827106f6230207cc0d51e96260a074c01501ba035437d86d90ba20b82070cf5305c1005606e882b0ec60054070832301aa25f40298d6681c3006475688fd1222174a021c07700f6010a00ac82b01ba035400a802901c2))) (q (q (ReplayFast.packedGroup 6 0x1b4438686d3027a0172003c323000b005435c86b70da6004c002831906221824192866f0122031400382971f9e115c107871c800f005400286091985001635e8021065a00141578cbf000e057c00a800505620a6c1578003854a177c63b8003195a034421f874b197a1d0c2f6879122ca3312003c015000a0ac414d82af0042004c2ef86cd197e032c63b800301a210fc0138cbd198232e42f68503198a325c23f8006800b008400a84c9066e001419480df018e3be400986b90d6e1c3466182971f9e17f40af8cab18fe01643a58cdd0e86140c0c3876b193e058411b40058d721adc0618004804f0cdc17d8597201e0f9c0738d168043004c366802700b600540108013118a00b40f981ef0d6e1aec28a802703d607940af870d1956329c64f8fb719861dc415681870e9231fc0358236804f008400a8013118a00b40f981ef03ca0a9415782b1005e1b3436980cb192e32b463b8ca90b06059401385fe805f1b3c368820f109e05540c682df197e10d463b844109ba32ea016c309188e2b841f340218042005435c86b70d7a0abc14b82a1017617f403c8437188e22ec823873e80430c2418b801500422b042bf8079054a330a010c0150026008465c82cf0d7a1c3401682750756362c16d8c83009e0144017805518ee1b3403380ca80ab1ae435b829905620712017c01500261af413a802e80a31b3c366824917b5013e36686d117760f1460c402f8d9e1b34368870d0da6106465d8fbd005e050466080a90a4a0452017c6bd10460c2400986b70e1a1aec2a0819f188e035c03785690a96162c22c402d8d7a00b2010c6bd004200b6823803a80431b3436981a68027004c0ad80c1017e02cc1ad80150d721adc35e86cd0da21aec1468051174e230c05782af055a20640f981eb0c5602ec28a852f0b361a84360868918aa026c1c58105005a00bc04e8021193e32ac06781651076329a010cc6f18ea31cc3d88c708027005435c86b70d7a004c05a80c305f60be405880048027005435c86b70d7a1b44369802101c60a345d380130446094c06284370bfa0abc15880928043005435e86cd0da20a345d3801300420126065852f020500862cf80210b35004e36786d10e1a004c018c6b90d6e0a0c09b4021802a0a3435c86b70d7a13fc27d839300a1005636786cd002a1854010402b919e15b2010c04900561b3c36686d10e1a1b4c66183ed07e6331c6558315070a016414b82ad073600c465a8c7f00420d8c0b38c9f046e03d42c5805e809300ac00a86b90e1a012466182ad18fe01542e3804f0a32050c24e8900809f1ae402480150e1a00ac02a8cc3052e32d4366810719c2013c31640558d9a02943ea8ce080932314366804901ca400441c8cc300b60ab41f2828301310126366802b0d9e1b4c04486cd002a00ac36980b90d9a1b4401586d311ca01c48a740398a4a087a015c0150056012402a86b90da2011437f882b0f9e00e460582151bb630b201cc0150056012436880450dfe20c439d86b90e1a171c2788055007232240328cb50c2e1b4c349869700c2020c0438a8b05aa0162043c6d1008a005401586b90e1a171c16284f08107033423f82f307720eec04687530e9e1e543e186650dae459444040618da21b4c59483b9058a2afa02ac0150056012436880450d9e1ae438686bb18a22ffc37f8061187a01540438c2080c3012436786d3169a32cc36786d1008a314436b8bff0da62d3466e852513de34840ec8c2080931ae43688045002a00ac38685c709e201240d78ce100c2019614b8cc280931b4402280150d721c3401585c70d6e1aec08483030c5a050c24e82df0092144201cc2db0071012666a8cd908762424666804902f63fb2030ccb5009f178c4c58cd480731ae43868b2f03f600a2015c6d1008a005436786d3014a338401582d905ee32bc01c804f03a60d6c37f8cc310561fd43b18061010a094414b8385055a32d463f82f304fe1e4c3a887af19120b6c59540618b460adc38686d30cba1934311914b16ce111c20a825108ea0b6c57d404f812a19743268c5a80731b4402280a519c21b3c01c804f189900e616c8caf05ee0adc38681d319861bfc41587f50ec600e48a59029082a111c23a82db01b20e1419440398da602141288aed062a0ecc5ef402b802a1b4402280a519c2064c46286cf0da632dc0158039010a31346318c5f07721b5c3d08aed09420eec5368b4518920e8201cc6d1008a1b3c01c804f84c6313a01cc6d1008a1b3436986ff10621cec030804f007200f2030c6190dfe20ac3fa85c50496452c20a876300c9013e53783bb045900ae36880450d9e1af438686d3005619742d5864d18b62d9c0e98cc30dfe20ac3fa87630772452c4378afb082a092c0bb8297174e0e2c4d38236805732dc36880450d9e1b4c04280950776020c01580611fae013a015c1d30da602141dc835b196e0be40158cb480c3031403080d91911020e36880450da602141dd80830aee013a041c14714e9018617780c500c2031c0738c7f0eae33644778cae809f1b3c3688045012a013c2618082812b048c62940838da6021436c85a30dfe20a439983451dcd013e61a86551861005600a82b1009d01760b780a8809f00541568cc2802b01f4027801500b1013e15282af009d016665782a11985005603e824b009e0abc66e832300b2) (ReplayFast.packedGroup 6 0x1c6c37390e12322028c00c8523001a00040fa858d0fd21fb43fa873b0d2e2d645a88b2d003b10648c5401b80121b9c15891408027002400980a30a46008a009c00900960e74004839f0032000409e86e70e0e004c1588652802700241cf8019000204f40518523002628a41ac81688027002437382b10e0d003e0ab80098032002400740018026006400040179b6a28a469e802702ce03fc40b4013802e133428f80130dce37240b880a3003614547dd80bf015a0dc4194401b8a3e097400986e71b92023c3ee855a802f147c83e401380321f5c000c3710002002600380088023008c001c0110056001c1c3800280230e1c00c800f800e0002004c02b0005001622680048003000409040038002004483980248003000c00980190002154448889888007000c00b801d00121bbc007802904b216bc31c807f04be2f1c00d4009803a004c3858003002e002400c80011cca16bc8f4401d803a254c00b401d8006005c007802904be09c45e3801d0042006e19c801a8043003c48880170dfe20a476c882b0ec6004c00c86c30dde1bcc3b7802f1d7a479a00ec0030052244400c82410039003e0098001000600640074013831e005a001c0070005002618c8118800741cc009800300120064000820923d1002600980030032000412791e88007000c0008d2e8007006400080030012235c0018009062a006400085508013244400180170032262401885d106461984042821b028a296a001c0030e6e0064022800312220024017801680130064010804100d21cdc001c021008a00040018033001208e4009400980320004001803311d647a408c8008806700640348040806308e44c4402f9b86384a014c075221200da000c0070001007e2a480048003000401f80288003006437f882b0f9e007c4c480011b2607646ed8004803f00040228e131312364c01a87850e3a1bfc19c880d00c60012000c0191312170400986ff12a620ac3fa80010e3a133473285a10b7a16ec2e18031098d000600c898906de07640028e130e163d2c4c4801f0b8220ac3fa802f082a462c3b7911509d6049409a8001002500be62c801f931200d43c2801f0dfe0ce44c9855710560efc43587f50756130435786f50346170c0178031882a419a012c00715d20064284400180020092017c001151900ae0008f7a804f0004267402380021c42010c0011fdd006e00086ca802f41cc009c0350011003e1b891e88013002400c91e906e2002400c86f7008a00ec64c80bd23d2072c00b8005001e20aa004c04d0012001c009801b0052010c46b884907721b5c4d88abd1a4200140ec81c68037013401480070086006c46b8849043a008c28e8b91032a154c4178c1e8037006c02680070012010c014800510920ee446b8ad7132a1f2c573401b809a00a400381ed038e235a00bcf4b13b5004e0268029000e235c003802900860134424800700121b5c191802907722b9c00981fd15ad0056000870e80130004026832300522d440218b551d4e3dec0424005a0e60004004801517822d7c00240098012028c29180010e22001200ac0011dc201ea004c005002e005403980092312006a00ac02b1222009c00a80090dfe20ac3b187f50dae220c0024015804200548d480012106005a016c00116bd008618c801780562444016802b0012005c37f882b0ec61fd40028019010a008459a824b0b4a1772016c02b001200140168371003500b600a8d33001201cc36b8015002e00ec37f882d07662f045e2864f0672011a015c02d077200543c7402181162cd200bc019002e2cec00a8d32802f00240108035000a005400b83b900562aa4496811880570ecc00bc00900563d2c4148ed900320054589802d005e2c0c15d87c10c96005a017c02d0032238c08c8004805b005406d402b80320054039802b16263864019800480570014039801507720ecc0198aa880430084013c019002a0202010c019002a24447128911003200548ee401790962cda00ac0150012005c4ae89530069005e0138315002a0064004801700a6261200bc0150032002400b83390041009e00a8009004e000400485d1005200540158c23008601cc7538919184900ae00283c700121744014801500322612013c0190ba200860148984802f0054004804300e600146928f4b105620a40cc87631db200a46108ebd1845005639b8315003200547568eb6802b0c5400c8009008601cc0368ea71d01004e00b89310a950026000800516be41cc613400780023b82002c019000e0eec0ff800512222cd2002c0070776001459e905b03fd00162e080050011001e0ff8a17062a01da002c6ff10523b6441587630672001450b8a5500ee010c029807314b23af42e88a56800b07fc37f882b0ec61bdc1dd83b7166a2c4c02180530cc201cc04282b7159a0c7401e400380322d52000c0050d6e1af4000807d11a200041e78004800301f40108005061e005435c86b7000202dc0608437006217f415780928003001435e80011046300a000c0150042001c00280b30002057c1cd8039109e32fc0018cc2800302cc010800506420c3c0138583042200ac00082a5055e32b463b801307ea32a40d69003027100060108005002a1ae435b8c7f0bfa330c65a8cab0a060fb40678c9f0002331a013c6cd0da20122010c2ad0562330a009c6cf0d9a)) (q (ReplayFast.packedGroup 3 0x346d38611019200440028019021a00540078a6a803700040088019062a044a00bc07100ad0056001800b019231140388c5080270eec002400f88320522006c39f0011002e38d8008800b002400c80a30a46003400284a9002a190431d8649151d0016004801b073a1c6c37391910146004c27f804b073e148c190802107ea07bc002914712e6003c005815d1f7e3cbc00b40058012004c1ce802107ea07bc1df8321061e1c6c37390e12322028c27f84f90032148c0068001000a1a5c40a88130fea3b6400e8b4d22862ca200ec019000222dc598801d16a9001600c88ff16b22d9c06286dd085a001400f40218012) (q (ReplayFast.packedGroup 2 0x47a2001c989000300241ce80090002000c0088005014600341ac800b00260ee482d8a0a8017000c0648011000a0fa400d80170012369c308800b00220054007801314cd00560088003019200141f484a900ad003e004800f0caa004400680030002369c3088019134204f46da86e91b71003e004801b0002) (ReplayFast.packedGroup 0 0x1920e6001c001802d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31781 : (runProg 6 (evenMask 217) (s31781,get4 s31781 0) p31781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h52 h64 h84 h88 h93 h100 h102 h107 h110 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31781 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z777,Z4929,Z777,Z777⟩,⟨(R u65 Z1689 65),Z5775,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,(R Z7322 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4082,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z940 u20 20),Z5195,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1990 7),Z6038,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2869,(R Z7745 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z430 65),Z4306,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1169 71),Z5317,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2223 107),Z6757,(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3107⟩,⟨⟨Z585,Z4688,Z585,Z585⟩,⟨Z1423,Z5469,Z1423,Z1423⟩,⟨Z2451,(R Z6972 u28 28),Z2451,Z2451⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3835,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z804,Z4949,Z804,Z804⟩,⟨Z1746,Z5823,Z1746,Z1746⟩,⟨(R (R Z2743 u54 54) u61 61),Z7463,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z294,Z4214,Z294,Z294⟩,⟨(R u88 (R u84 Z1007 84) 88),Z5219,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z2030,Z6246,Z2030,Z2030⟩,⟨(R u88 Z2914 88),(R (R Z7768 u28 28) u52 52),(R u88 Z2914 88),(R u88 Z2914 88)⟩⟩,⟨⟨Z469,Z4366,Z469,Z469⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5351,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u107 Z2272 107),(R Z6804 u52 52),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z629,Z4745,Z629,Z629⟩,⟨(R u84 Z1440 84),Z5500,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2507,Z7045,Z2507,Z2507⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z847 65),Z4989,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1831 36),Z5842,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7541,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4241,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u93 Z1054 93),Z5273,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2083,(R (R Z6554 u28 28) u44 44),Z2083,Z2083⟩,⟨(R u121 Z2956 121),(R (R Z7828 u44 44) u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z491,Z4459,Z491,Z491⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5397,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6845 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3341⟩,⟨⟨Z683,Z4791,Z683,Z683⟩,⟨Z1558,Z5626,Z1558,Z1558⟩,⟨Z2560,Z7149,Z2560,Z2560⟩,Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3990,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z895,Z5039,Z895,Z895⟩,⟨(R u102 Z1956 102),Z5864,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2839,(R Z7610 u52 52),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z367 71),Z4283,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1112,Z5297,Z1112,Z1112⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6710 u52 52),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,(R u57 Z3033 57)⟩,⟨⟨Z547,Z4635,Z547,Z547⟩,⟨Z1355,Z5413,Z1355,Z1355⟩,⟨(R u107 Z2428 107),(R Z6874 u44 44),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3386⟩,⟨⟨(R u71 Z733 71),Z4862,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u93 Z1594 93),Z5645,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2630,(R (R Z7253 u28 28) u44 44),Z2630,Z2630⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3806,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z785,Z4933,Z785,Z785⟩,⟨(R u65 Z1698 65),Z5779,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u84 Z2699 84),(R Z7379 u44 44),(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R Z269 u38 38),Z4095,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z947 84),Z5202,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1996 7),(R Z6094 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2875,(R Z7749 u28 28),Z2875,Z2875⟩⟩,⟨⟨Z444,Z4310,Z444,Z444⟩,⟨(R u88 (R u84 Z1209 84) 88),Z5323,(R u88 (R u84 Z1209 84) 88),(R u88 (R u84 Z1209 84) 88)⟩,⟨(R u107 Z2228 107),(R Z6762 u52 52),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3120 u128 128)⟩,⟨⟨Z590,Z4702,Z590,Z590⟩,⟨Z1427,Z5482,Z1427,Z1427⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6996 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z808,Z4959,Z808,Z808⟩,⟨Z1758,Z5827,Z1758,Z1758⟩,⟨Z2758,(R Z7470 u44 44),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z318 71),Z4223,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1011 84),Z5239,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u36 Z2047 36),(R Z6310 u28 28),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z2925 u128 128),Z7800,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z477,Z4437,Z477,Z477⟩,⟨(R u88 Z1232 88),Z5377,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2280,Z6813,Z2280,Z2280⟩,(R Z3263 u125 125)⟩,⟨⟨(R u93 Z644 93),Z4768,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5505,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u57 Z2516 57),(R Z7072 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3895,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z859,Z5016,Z859,Z859⟩,⟨(R Z1893 u38 38),Z5849,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7566 u52 52),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4246,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u93 Z1064 93),Z5285,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u57 Z2100 57),Z6602,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2963 121),(R Z7848 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z499,Z4562,Z499,Z499⟩,⟨(R (R Z1312 u28 28) u58 58),Z5401,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6856,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3355⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4795,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1572,Z5630,Z1572,Z1572⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z7168 u44 44) u52 52),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3670⟩⟩,⟨⟨⟨Z141,Z4022,Z141,Z141⟩,⟨(R u84 Z902 84),Z5043,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u102 Z1963 102),Z5869,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2853,(R (R Z7628 u44 44) u52 52),Z2853,Z2853⟩⟩,⟨⟨Z387,Z4291,Z387,Z387⟩,⟨Z1129,Z5301,Z1129,Z1129⟩,⟨Z2166,Z6724,Z2166,Z2166⟩,(R u121 Z3048 121)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4650,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1364 u28 28),Z5417,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2432 107),(R (R Z6879 u44 44) u52 52),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3415⟩,⟨⟨(R u71 Z742 71),Z4882,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1606,Z5650,Z1606,Z1606⟩,⟨(R Z2635 u52 52),(R Z7268 u44 44),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z794,Z4937,Z794,Z794⟩,⟨(R u65 Z1704 65),Z5784,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u84 Z2707 84),(R Z7421 u52 52),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u102 Z286 102),Z4107,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u88 (R u84 Z997 84) 88),Z5206,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u71 Z2012 71),(R Z6154 u44 44),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7753 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z455,Z4338,Z455,Z455⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5342,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u107 Z2236 107),(R Z6783 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3211⟩,⟨⟨Z595,Z4711,Z595,Z595⟩,⟨Z1432,Z5486,Z1432,Z1432⟩,⟨Z2487,(R Z7014 u52 52),Z2487,Z2487⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3862,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z814 1),Z4963,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1771 36),Z5832,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2769 u125 125),(R (R Z7484 u44 44) u52 52),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4230,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z5243,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z2054 u38 38),(R Z6410 u28 28),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u57 Z2946 57),(R Z7810 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z482,Z4446,Z482,Z482⟩,⟨(R u121 Z1265 121),Z5381,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2295,Z6822,Z2295,Z2295⟩,Z3322⟩,⟨⟨Z654,Z4778,Z654,Z654⟩,⟨(R (R u93 Z1499 93) u125 125),Z5610,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u121 Z2541 121),(R Z7097 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3951,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z882,Z5020,Z882,Z882⟩,⟨(R u102 Z1902 102),Z5856,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2828,(R Z7590 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z341 7),Z4250,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u30 Z1081 30),Z5289,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u121 Z2117 121),(R Z6638 u44 44),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R Z519 u43 43),Z4575,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1336 u94 94),Z5405,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2347 u125 125),Z6862,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3373⟩,⟨⟨(R u7 Z710 7),Z4800,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u93 Z1581 93),Z5636,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2598,Z7194,Z2598,Z2598⟩,Z3710⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4038,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z906 84),Z5049,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R u102 Z1972 102) u110 110),Z5958,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2859,(R (R Z7650 u28 28) u52 52),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z401 1),Z4297,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1146 7),Z5305,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2185 u110 110),Z6741,(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z575,Z4662,Z575,Z575⟩,⟨Z1388,Z5437,Z1388,Z1388⟩,⟨Z2437,Z6909,Z2437,Z2437⟩,Z3427⟩,⟨⟨(R u71 Z749 71),Z4892,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u88 Z1640 88),Z5762,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2655,Z7273,Z2655,Z2655⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z798,Z4945,Z798,Z798⟩,⟨(R u36 Z1726 36),Z5788,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2732,(R (R Z7449 u28 28) u44 44),Z2732,Z2732⟩⟩,⟨⟨Z290,Z4192,Z290,Z290⟩,⟨(R u88 (R u84 Z1002 84) 88),Z5214,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u71 Z2019 71),Z6202,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2907,(R Z7760 u28 28),Z2907,Z2907⟩⟩,⟨⟨Z462,Z4351,Z462,Z462⟩,⟨(R u88 (R u84 Z1221 84) 88),Z5347,(R u88 (R u84 Z1221 84) 88),(R u88 (R u84 Z1221 84) 88)⟩,⟨(R u107 Z2240 107),(R Z6789 u44 44),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R Z620 u29 29),Z4734,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1436,Z5495,Z1436,Z1436⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7029 u52 52),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z825 1),Z4985,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1814 u100 100),Z5836,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 Z2803 126),(R Z7524 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4235,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1030,Z5269,Z1030,Z1030⟩,⟨(R u102 Z2071 102),(R Z6534 u28 28),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u121 Z2951 121),(R Z7817 u52 52),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z486,Z4451,Z486,Z486⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5393,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2313,(R Z6841 u28 28),Z2313,Z2313⟩,Z3328⟩,⟨⟨(R u30 Z664 30),Z4783,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5614,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u121 Z2548 121),(R Z7136 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3967,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z888 u20 20),Z5032,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1923,Z5860,Z1923,Z1923⟩,⟨Z2833,(R Z7594 u28 28),Z2833,Z2833⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z4263,(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R u88 Z1103 88),Z5293,(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6682 u52 52),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u107 Z535 107),Z4586,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1340 u94 94),Z5409,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2405,Z6866,Z2405,Z2405⟩,Z3380⟩,⟨⟨(R u7 Z719 7),Z4832,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1588,Z5640,Z1588,Z1588⟩,⟨Z2610,Z7219,Z2610,Z2610⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4057,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z910,Z5053,Z910,Z910⟩,⟨(R u7 Z1981 7),Z5998,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2864,(R (R Z7739 u28 28) u52 52),Z2864,Z2864⟩⟩,⟨⟨(R u65 Z421 65),Z4301,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u88 (R u71 Z1161 71) 88),Z5310,(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R u107 Z2219 107),Z6749,(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z579,Z4679,Z579,Z579⟩,⟨Z1392,Z5441,Z1392,Z1392⟩,⟨Z2441,Z6952,Z2441,Z2441⟩,Z3443⟩,⟨⟨Z770,Z4921,Z770,Z770⟩,⟨(R u1 Z1666 1),Z5768,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2661,(R Z7283 u44 44),Z2661,Z2661⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3801,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z779,Z4930,Z779,Z779⟩,⟨(R u65 Z1692 65),Z5776,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2693,(R Z7355 u28 28),Z2693,Z2693⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4084,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z943,Z5198,Z943,Z943⟩,⟨(R u7 Z1992 7),(R Z6062 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2872,(R (R Z7746 u28 28) u52 52),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z431 65),Z4307,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1171 71),Z5319,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2224 107),Z6759,(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3117⟩,⟨⟨Z586,Z4691,Z586,Z586⟩,⟨Z1424,Z5470,Z1424,Z1424⟩,⟨Z2454,(R Z6980 u52 52),Z2454,Z2454⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3837,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z805,Z4950,Z805,Z805⟩,⟨(R u102 Z1755 102),Z5824,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7465,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z312 7),Z4215,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u88 (R u84 Z1008 84) 88),Z5220,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u36 Z2035 36),Z6258,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2916,(R Z7778 u44 44),Z2916,Z2916⟩⟩,⟨⟨Z472,Z4367,Z472,Z472⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5374,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u107 Z2274 107),(R Z6808 u28 28),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u93 Z631 93),Z4747,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1443,Z5502,Z1443,Z1443⟩,⟨(R u57 Z2509 57),Z7048,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z849 65),Z4990,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z5845,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R u126 Z2813 126),Z7547,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4242,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1056,Z5274,Z1056,Z1056⟩,⟨(R u57 Z2089 57),(R (R Z6562 u28 28) u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2957 121),(R Z7830 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z492,Z4462,Z492,Z492⟩,⟨Z1288,Z5398,Z1288,Z1288⟩,⟨(R Z2321 u61 61),(R (R Z6846 u28 28) u52 52),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3351⟩,⟨⟨Z689,Z4792,Z689,Z689⟩,⟨Z1559,Z5627,Z1559,Z1559⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7150 u52 52),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3998,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z897,Z5040,Z897,Z897⟩,⟨(R u102 Z1957 102),Z5865,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2840,(R Z7614 u44 44),Z2840,Z2840⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),Z4284,(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨(R u88 Z1114 88),Z5298,(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6713,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,(R u121 Z3045 121)⟩,⟨⟨Z548,Z4638,Z548,Z548⟩,⟨Z1358,Z5414,Z1358,Z1358⟩,⟨Z2429,Z6875,Z2429,Z2429⟩,Z3388⟩,⟨⟨(R u71 Z736 71),Z4866,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u93 Z1595 93),Z5647,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2632,(R (R Z7255 u28 28) u52 52),Z2632,Z2632⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3808,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z787,Z4934,Z787,Z787⟩,⟨(R u65 Z1700 65),Z5780,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u84 Z2701 84),(R Z7409 u52 52),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R Z270 u38 38),Z4096,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u84 Z950 84),Z5203,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1997 7),(R Z6130 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2876,(R (R Z7750 u28 28) u44 44),Z2876,Z2876⟩⟩,⟨⟨Z450,Z4311,Z450,Z450⟩,⟨(R u88 Z1210 88),Z5324,(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u107 Z2232 107),(R Z6769 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3121⟩,⟨⟨Z591,Z4703,Z591,Z591⟩,⟨(R u84 Z1428 84),Z5483,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6997 u28 28) u44 44),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3859,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z809,Z4960,Z809,Z809⟩,⟨(R Z1762 u100 100),Z5828,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2761,Z7471,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z319 71),Z4225,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1012 84),Z5240,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u36 Z2048 36),(R Z6342 u52 52),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u57 Z2939 57),(R Z7801 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z478,Z4439,Z478,Z478⟩,⟨Z1235,Z5378,Z1235,Z1235⟩,⟨Z2281,(R Z6814 u44 44),Z2281,Z2281⟩,Z3317⟩,⟨⟨Z647,Z4771,Z647,Z647⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5506,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u57 Z2518 57),(R Z7078 u44 44),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3911,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z864,Z5017,Z864,Z864⟩,⟨(R Z1894 u38 38),Z5852,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2825,(R Z7568 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z336 7),Z4247,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u93 Z1067 93),Z5286,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u57 Z2102 57),(R Z6614 u44 44),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7849 u44 44) u52 52),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z514,Z4567,Z514,Z514⟩,⟨Z1317,Z5402,Z1317,Z1317⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6859 u44 44),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3357⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4796,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1574 u29 29),Z5631,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2587,(R Z7170 u52 52),Z2587,Z2587⟩,Z3696⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4026,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z903 84),Z5046,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u102 Z1966 102),Z5871,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2855,(R Z7629 u44 44),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z389 1),Z4292,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1141 7),Z5302,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2171,(R Z6729 u52 52),Z2171,Z2171⟩,(R u121 Z3055 121)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4654,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1373,Z5433,Z1373,Z1373⟩,⟨(R u107 Z2433 107),(R Z6880 u44 44),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3422⟩,⟨⟨(R u71 Z745 71),Z4885,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1631 u24 24) u28 28) u64 64),Z5651,(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R (R Z1631 u24 24) u28 28) u64 64)⟩,⟨Z2642,Z7269,Z2642,Z2642⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3826,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z795,Z4939,Z795,Z795⟩,⟨Z1706,Z5785,Z1706,Z1706⟩,⟨(R u84 Z2710 84),(R Z7445 u28 28),(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨Z287,Z4110,Z287,Z287⟩,⟨(R u84 Z998 84),Z5207,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u71 Z2013 71),(R Z6162 u52 52),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),(R Z7754 u28 28),(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z456,Z4339,Z456,Z456⟩,⟨(R u88 Z1217 88),Z5344,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u107 Z2237 107),Z6785,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3231⟩,⟨⟨Z596,Z4722,Z596,Z596⟩,⟨Z1433,Z5487,Z1433,Z1433⟩,⟨Z2489,Z7016,Z2489,Z2489⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3863,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z817 1),Z4981,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1791 u43 43),Z5833,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2770 u125 125),(R Z7486 u52 52),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z324 71),Z4231,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1016 84),Z5244,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u102 Z2058 102),Z6438,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u57 Z2947 57),(R (R Z7813 u44 44) u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z483,Z4447,Z483,Z483⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5390,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2306,(R Z6827 u52 52),Z2306,Z2306⟩,Z3323⟩,⟨⟨Z657,Z4780,Z657,Z657⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5611,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u121 Z2542 121),(R Z7130 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3955,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z883,Z5029,Z883,Z883⟩,⟨(R u102 Z1903 102),Z5857,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2829,(R Z7591 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z343 7),Z4251,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1082,Z5290,Z1082,Z1082⟩,⟨(R u121 Z2119 121),Z6642,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u107 Z523 107),Z4578,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1337 u94 94),Z5406,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2401,Z6863,Z2401,Z2401⟩,Z3375⟩,⟨⟨(R u7 Z713 7),Z4811,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u93 Z1582 93),Z5637,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2602,(R Z7198 u44 44),Z2602,Z2602⟩,Z3712⟩⟩,⟨⟨⟨Z194,Z4042,Z194,Z194⟩,⟨Z907,Z5050,Z907,Z907⟩,⟨(R (R u102 Z1974 102) u110 110),Z5962,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2860,(R Z7669 u44 44),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z402 1),Z4298,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1148 7),Z5307,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2187 u110 110),Z6743,(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u121 Z3059 121)⟩,⟨⟨Z576,Z4666,Z576,Z576⟩,⟨Z1389,Z5438,Z1389,Z1389⟩,⟨(R u107 Z2438 107),Z6910,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3428⟩,⟨⟨(R u71 Z751 71),Z4896,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u88 Z1649 88),Z5764,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2656,(R Z7274 u44 44),Z2656,Z2656⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z799,Z4946,Z799,Z799⟩,⟨Z1732,Z5817,Z1732,Z1732⟩,⟨Z2735,(R (R Z7451 u28 28) u52 52),Z2735,Z2735⟩⟩,⟨⟨(R u102 Z291 102),Z4194,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z5215,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u71 Z2021 71),Z6206,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u88 Z2908 88),(R (R Z7761 u28 28) u52 52),(R u88 Z2908 88),(R u88 Z2908 88)⟩⟩,⟨⟨Z464,Z4355,Z464,Z464⟩,⟨(R u88 Z1222 88),Z5348,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u107 Z2241 107),(R Z6791 u52 52),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z621,Z4735,Z621,Z621⟩,⟨(R u84 Z1437 84),Z5497,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z7032 u44 44) u52 52),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z827 1),Z4986,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u36 Z1819 36),Z5837,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z7526 u28 28),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4237,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1044 u29 29),Z5270,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u102 Z2072 102),(R Z6538 u28 28),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u121 Z2952 121),(R Z7823 u44 44),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z488,Z4455,Z488,Z488⟩,⟨(R u121 Z1276 121),Z5394,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6842 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3335⟩,⟨⟨(R Z674 u46 46),Z4784,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5615,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u121 Z2550 121),Z7145,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3974,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z891 84),Z5036,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u102 Z1951 102),Z5861,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2834,(R (R Z7595 u28 28) u52 52),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z364 71),Z4274,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u88 Z1105 88),Z5294,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u121 Z2126 121),(R Z6690 u44 44),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u107 Z538 107),Z4627,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1341,Z5410,Z1341,Z1341⟩,⟨Z2415,(R Z6867 u52 52),Z2415,Z2415⟩,Z3382⟩,⟨⟨(R u7 Z720 7),Z4833,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1589,Z5641,Z1589,Z1589⟩,⟨Z2611,(R Z7249 u28 28),Z2611,Z2611⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4058,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z915,Z5055,Z915,Z915⟩,⟨(R u7 Z1984 7),Z6002,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2865,(R Z7741 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z422 65),Z4302,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u88 (R u71 Z1163 71) 88),Z5311,(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨(R u107 Z2220 107),Z6751,(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z581,Z4682,Z581,Z581⟩,⟨Z1393,Z5442,Z1393,Z1393⟩,⟨Z2443,(R Z6961 u28 28),Z2443,Z2443⟩,Z3445⟩,⟨⟨Z771,Z4922,Z771,Z771⟩,⟨(R u1 Z1672 1),Z5770,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2662,(R Z7285 u52 52),Z2662,Z2662⟩,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3803,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z780,Z4931,Z780,Z780⟩,⟨(R u65 Z1694 65),Z5777,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2694,(R Z7356 u28 28),Z2694,Z2694⟩⟩,⟨⟨Z247,Z4091,Z247,Z247⟩,⟨(R u84 Z944 84),Z5200,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u7 Z1993 7),Z6074,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2873,(R Z7747 u28 28),Z2873,Z2873⟩⟩,⟨⟨Z436,Z4308,Z436,Z436⟩,⟨(R u71 Z1174 71),Z5320,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2225 107),(R Z6760 u44 44),(R u107 Z2225 107),(R u107 Z2225 107)⟩,(R Z3118 u128 128)⟩,⟨⟨Z587,Z4695,Z587,Z587⟩,⟨(R u84 Z1425 84),Z5471,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2463,(R Z6994 u28 28),Z2463,Z2463⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3840,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z806,Z4951,Z806,Z806⟩,⟨(R u102 Z1756 102),Z5825,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2745 u61 61),(R Z7466 u52 52),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z314 7),Z4221,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u88 (R u84 Z1009 84) 88),Z5221,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R u36 Z2036 36),Z6266,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u88 Z2920 88),(R Z7793 u44 44),(R u88 Z2920 88),(R u88 Z2920 88)⟩⟩,⟨⟨Z473,Z4430,Z473,Z473⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5375,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u107 Z2275 107),Z6810,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u93 Z635 93),Z4749,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1485 93),Z5503,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u57 Z2512 57),(R Z7049 u44 44),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z854 65),Z5014,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),Z5846,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z7548 u44 44),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4243,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u93 Z1058 93),Z5275,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u57 Z2091 57),(R Z6566 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2961 121),(R Z7832 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z493,Z4463,Z493,Z493⟩,⟨(R u30 Z1293 30),Z5399,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2334,(R Z6847 u28 28),Z2334,Z2334⟩,Z3352⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4793,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1560,Z5628,Z1560,Z1560⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7156 u52 52),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4010,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z899,Z5041,Z899,Z899⟩,⟨(R u102 Z1960 102),Z5866,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2851,(R Z7616 u52 52),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z369 71),Z4286,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u88 Z1115 88),Z5299,(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6714,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,(R u121 Z3046 121)⟩,⟨⟨Z551,Z4639,Z551,Z551⟩,⟨Z1361,Z5415,Z1361,Z1361⟩,⟨Z2430,(R Z6876 u52 52),Z2430,Z2430⟩,Z3390⟩,⟨⟨(R u71 Z739 71),Z4867,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1598,Z5648,Z1598,Z1598⟩,⟨Z2633,Z7265,Z2633,Z2633⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3809,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z788,Z4935,Z788,Z788⟩,⟨(R u65 Z1701 65),Z5782,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2703,(R Z7413 u28 28),Z2703,Z2703⟩⟩,⟨⟨(R Z271 u38 38),Z4099,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u84 Z952 84),Z5204,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2007 71),Z6138,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2877,(R Z7751 u28 28),Z2877,Z2877⟩⟩,⟨⟨Z452,Z4319,Z452,Z452⟩,⟨(R u88 Z1212 88),Z5325,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u107 Z2233 107),Z6772,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u126 Z3204 126)⟩,⟨⟨Z593,Z4707,Z593,Z593⟩,⟨(R u84 Z1429 84),Z5484,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z6999 u28 28) u52 52),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z810,Z4961,Z810,Z810⟩,⟨Z1765,Z5829,Z1765,Z1765⟩,⟨(R Z2766 u125 125),(R Z7472 u52 52),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z4226,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z5241,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u36 Z2049 36),(R Z6362 u28 28),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u57 Z2940 57),(R Z7808 u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z479,Z4440,Z479,Z479⟩,⟨(R u57 Z1239 57),Z5379,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2287,(R Z6816 u52 52),Z2287,Z2287⟩,Z3319⟩,⟨⟨Z652,Z4774,Z652,Z652⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5507,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u121 Z2535 121),Z7079,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3915,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z869,Z5018,Z869,Z869⟩,⟨(R u102 Z1899 102),Z5853,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2826,(R Z7588 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z338 7),Z4248,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1072,Z5287,Z1072,Z1072⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6622 u52 52),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7851 u44 44) u52 52),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z515 u43 43),Z4571,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1322,Z5403,Z1322,Z1322⟩,⟨(R (R Z2345 u110 110) u125 125),Z6860,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3359⟩,⟨⟨Z705,Z4797,Z705,Z705⟩,⟨(R Z1577 u29 29),Z5632,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2589,(R Z7172 u52 52),Z2589,Z2589⟩,Z3707⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4030,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z904 84),Z5047,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u102 Z1969 102),Z5872,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2856,(R Z7645 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R u1 Z392 1),Z4294,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1143 7),Z5303,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2177,(R Z6738 u28 28),Z2177,Z2177⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨Z573,Z4655,Z573,Z573⟩,⟨Z1374,Z5435,Z1374,Z1374⟩,⟨(R u107 Z2434 107),(R Z6881 u52 52),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3424⟩,⟨⟨(R u71 Z746 71),Z4887,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u88 Z1637 88),Z5652,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2645,(R Z7270 u52 52),Z2645,Z2645⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z796,Z4942,Z796,Z796⟩,⟨Z1712,Z5786,Z1712,Z1712⟩,⟨(R Z2713 u100 100),(R Z7446 u28 28),(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u102 Z288 102),Z4190,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u84 Z1000 84),Z5209,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u71 Z2016 71),Z6182,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2902 u24 24) u54 54) u64 64),(R (R Z7757 u28 28) u52 52),(R (R (R Z2902 u24 24) u54 54) u64 64),(R (R (R Z2902 u24 24) u54 54) u64 64)⟩⟩,⟨⟨Z459,Z4342,Z459,Z459⟩,⟨(R u88 (R u84 Z1219 84) 88),Z5345,(R u88 (R u84 Z1219 84) 88),(R u88 (R u84 Z1219 84) 88)⟩,⟨(R u107 Z2238 107),Z6786,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z597,Z4726,Z597,Z597⟩,⟨(R u84 Z1434 84),Z5490,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2498,(R Z7018 u44 44),Z2498,Z2498⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z819 1),Z4983,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u107 Z1805 107),Z5834,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2771 u125 125),(R Z7488 u52 52),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z4232,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1020 84),Z5245,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u102 Z2059 102),(R Z6442 u52 52),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7814 u44 44),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z484,Z4448,Z484,Z484⟩,⟨(R u121 Z1270 121),Z5391,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2308,(R Z6839 u28 28),Z2308,Z2308⟩,Z3325⟩,⟨⟨(R u30 Z658 30),Z4781,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5612,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u121 Z2544 121),(R Z7132 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3959,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z884,Z5030,Z884,Z884⟩,⟨(R u102 Z1905 102),Z5858,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2830,(R Z7592 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z361 71),Z4254,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u30 Z1093 30),Z5291,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6646 u52 52),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3018⟩,⟨⟨(R u107 Z526 107),Z4579,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1338,Z5407,Z1338,Z1338⟩,⟨Z2403,Z6864,Z2403,Z2403⟩,Z3376⟩,⟨⟨(R u7 Z714 7),Z4830,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u93 Z1583 93),Z5638,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2607,(R Z7200 u52 52),Z2607,Z2607⟩,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4046,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z908,Z5051,Z908,Z908⟩,⟨(R (R u102 Z1975 102) u110 110),Z5970,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2862,(R Z7734 u28 28),Z2862,Z2862⟩⟩,⟨⟨(R u65 Z415 65),Z4299,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1149 7),Z5308,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2216 107),(R Z6744 u44 44),(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨Z577,Z4670,Z577,Z577⟩,⟨Z1390,Z5439,Z1390,Z1390⟩,⟨(R u107 Z2439 107),(R Z6936 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3430⟩,⟨⟨Z758,Z4901,Z758,Z758⟩,⟨(R (R Z1655 u94 94) u128 128),Z5766,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2659,Z7275,Z2659,Z2659⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3831,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z800,Z4947,Z800,Z800⟩,⟨(R u102 Z1743 102),Z5819,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7459 u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u102 Z292 102),Z4202,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u84 Z1004 84),Z5216,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2022 71),(R Z6218 u44 44),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2910,(R (R Z7763 u28 28) u44 44),Z2910,Z2910⟩⟩,⟨⟨Z465,Z4358,Z465,Z465⟩,⟨(R u88 Z1223 88),Z5349,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R u107 Z2269 107),(R Z6796 u28 28),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3256⟩,⟨⟨(R Z625 u29 29),Z4738,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u84 Z1438 84),Z5498,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2505 u128 128),(R Z7034 u52 52),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z843 65),Z4987,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1822 36),Z5838,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u126 Z2807 126),(R (R Z7529 u28 28) u52 52),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4238,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1046,Z5271,Z1046,Z1046⟩,⟨Z2076,(R Z6542 u28 28),Z2076,Z2076⟩,⟨(R u121 Z2953 121),Z7824,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z489,Z4456,Z489,Z489⟩,⟨(R u121 Z1277 121),Z5395,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6843 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3337⟩,⟨⟨Z679,Z4786,Z679,Z679⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5616,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u121 Z2551 121),Z7147,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3986,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z892 84),Z5037,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u102 Z1953 102),Z5862,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2836,(R Z7596 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z365 71),Z4275,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u88 Z1106 88),Z5295,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u121 Z2128 121),(R (R Z6694 u44 44) u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3029 57)⟩,⟨⟨Z540,Z4628,Z540,Z540⟩,⟨Z1352,Z5411,Z1352,Z1352⟩,⟨(R Z2423 u43 43),Z6868,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3384⟩,⟨⟨(R u7 Z722 7),Z4834,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1590 93),Z5642,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2612,(R Z7250 u28 28),Z2612,Z2612⟩,Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4059,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z935,Z5056,Z935,Z935⟩,⟨(R u7 Z1986 7),(R Z6014 u44 44),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2866,(R Z7743 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u65 Z424 65),Z4303,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u88 (R u71 Z1165 71) 88),Z5312,(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨(R u107 Z2221 107),(R Z6754 u28 28),(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z583,Z4683,Z583,Z583⟩,⟨Z1421,Z5466,Z1421,Z1421⟩,⟨(R u107 Z2444 107),Z6964,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3446⟩,⟨⟨Z774,Z4924,Z774,Z774⟩,⟨(R u1 Z1674 1),Z5772,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2663,(R Z7290 u52 52),Z2663,Z2663⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3805,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z783,Z4932,Z783,Z783⟩,⟨(R u65 Z1695 65),Z5778,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u84 Z2696 84),(R Z7357 u28 28),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z268,Z4094,Z268,Z268⟩,⟨(R u84 Z945 84),Z5201,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1995 7),(R Z6086 u44 44),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2874,(R Z7748 u28 28),Z2874,Z2874⟩⟩,⟨⟨Z440,Z4309,Z440,Z440⟩,⟨(R u71 Z1175 71),Z5321,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2226 107),Z6761,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3119 u128 128)⟩,⟨⟨Z588,Z4699,Z588,Z588⟩,⟨Z1426,Z5472,Z1426,Z1426⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6995 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z807,Z4953,Z807,Z807⟩,⟨(R u102 Z1757 102),Z5826,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2755,Z7469,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z317 7),Z4222,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1010 84),Z5237,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2038,(R Z6286 u52 52),Z2038,Z2038⟩,⟨(R u88 Z2923 88),(R Z7799 u44 44),(R u88 Z2923 88),(R u88 Z2923 88)⟩⟩,⟨⟨Z476,Z4431,Z476,Z476⟩,⟨(R u88 Z1228 88),Z5376,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u107 Z2278 107),Z6811,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u93 Z641 93),Z4750,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1487 93),Z5504,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u57 Z2515 57),(R Z7051 u52 52),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z856 65),Z5015,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,Z5848,Z1871,Z1871⟩,⟨(R u126 Z2816 126),(R (R Z7562 u44 44) u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z334,Z4244,Z334,Z334⟩,⟨(R u93 Z1060 93),Z5276,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u57 Z2093 57),(R Z6594 u52 52),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2962 121),(R (R Z7844 u44 44) u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z496,Z4467,Z496,Z496⟩,⟨(R u30 Z1305 30),Z5400,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2336,Z6849,Z2336,Z2336⟩,Z3353⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4794,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1571,Z5629,Z1571,Z1571⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7165 u52 52),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4018,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z901 84),Z5042,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u102 Z1962 102),Z5868,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2852,(R Z7623 u44 44),Z2852,Z2852⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),Z4288,(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨(R Z1127 u94 94),Z5300,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6721 u28 28),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z557,Z4646,Z557,Z557⟩,⟨(R Z1363 u28 28),Z5416,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2431,Z6877,Z2431,Z2431⟩,Z3413⟩,⟨⟨(R u71 Z740 71),Z4881,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1604,Z5649,Z1604,Z1604⟩,⟨(R Z2634 u52 52),Z7267,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3818,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z791,Z4936,Z791,Z791⟩,⟨(R u65 Z1703 65),Z5783,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u84 Z2705 84),(R Z7419 u44 44),(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R Z272 u38 38),Z4103,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z969,Z5205,Z969,Z969⟩,⟨(R u71 Z2010 71),Z6142,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2878,(R (R Z7752 u28 28) u52 52),Z2878,Z2878⟩⟩,⟨⟨Z453,Z4330,Z453,Z453⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5326,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u107 Z2234 107),(R Z6777 u52 52),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z594,Z4710,Z594,Z594⟩,⟨(R u84 Z1431 84),Z5485,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2485,Z7009,Z2485,Z2485⟩,Z3491⟩⟩,⟨⟨⟨Z35,Z3861,Z35,Z35⟩,⟨Z811,Z4962,Z811,Z811⟩,⟨(R u36 Z1768 36),Z5831,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R Z2767 u125 125),(R Z7481 u52 52),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z4227,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z5242,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2050,(R Z6394 u52 52),Z2050,Z2050⟩,⟨(R u57 Z2945 57),Z7809,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z480,Z4442,Z480,Z480⟩,⟨(R u57 Z1251 57),Z5380,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2294 u100 100),(R Z6819 u28 28),(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3321⟩,⟨⟨Z653,Z4776,Z653,Z653⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5609,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u121 Z2538 121),(R Z7080 u52 52),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3947,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z871,Z5019,Z871,Z871⟩,⟨(R u102 Z1900 102),Z5854,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2827,(R Z7589 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z339 7),Z4249,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1076,Z5288,Z1076,Z1076⟩,⟨(R u121 Z2115 121),Z6634,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R Z518 u43 43),Z4573,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1328,Z5404,Z1328,Z1328⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6861 u52 52),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3372⟩,⟨⟨(R u7 Z707 7),Z4798,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u93 Z1580 93),Z5634,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2596,(R Z7192 u28 28),Z2596,Z2596⟩,Z3708⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4031,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z905 84),Z5048,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R u102 Z1971 102) u110 110),Z5954,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2857,(R Z7647 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u1 Z398 1),Z4295,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1145 7),Z5304,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2183 u110 110),Z6740,(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R u121 Z3057 121)⟩,⟨⟨Z574,Z4658,Z574,Z574⟩,⟨Z1379,Z5436,Z1379,Z1379⟩,⟨Z2435,(R Z6883 u52 52),Z2435,Z2435⟩,Z3425⟩,⟨⟨(R u71 Z748 71),Z4889,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1638,Z5761,Z1638,Z1638⟩,⟨Z2651,Z7271,Z2651,Z2651⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3828,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z797,Z4944,Z797,Z797⟩,⟨Z1720,Z5787,Z1720,Z1720⟩,⟨Z2719,(R Z7448 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u102 Z289 102),Z4191,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z5212,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u71 Z2018 71),(R Z6194 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),(R (R Z7759 u28 28) u44 44),(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z461,Z4347,Z461,Z461⟩,⟨(R u88 (R u84 Z1220 84) 88),Z5346,(R u88 (R u84 Z1220 84) 88),(R u88 (R u84 Z1220 84) 88)⟩,⟨(R u107 Z2239 107),Z6788,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z599,Z4727,Z599,Z599⟩,⟨(R u84 Z1435 84),Z5492,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z7020 u52 52),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z823 1),Z4984,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1808 107),Z5835,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u126 Z2800 126),(R Z7491 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4234,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1023,Z5246,Z1023,Z1023⟩,⟨(R u102 Z2070 102),(R Z6486 u52 52),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u121 Z2949 121),(R Z7815 u52 52),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z485,Z4450,Z485,Z485⟩,⟨(R u121 Z1271 121),Z5392,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2310,(R Z6840 u28 28),Z2310,Z2310⟩,Z3326⟩,⟨⟨Z663,Z4782,Z663,Z663⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5613,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u121 Z2547 121),(R (R Z7135 u28 28) u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3644⟩⟩,⟨⟨⟨Z88,Z3963,Z88,Z88⟩,⟨(R Z885 u20 20),Z5031,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1914,Z5859,Z1914,Z1914⟩,⟨Z2832,(R (R Z7593 u28 28) u44 44),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z362 71),Z4262,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1099 u24 24) u54 54),Z5292,(R (R Z1099 u24 24) u54 54),(R (R Z1099 u24 24) u54 54)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6666 u52 52),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u107 Z529 107),Z4582,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1339 u94 94),Z5408,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2404,(R Z6865 u44 44),Z2404,Z2404⟩,Z3378⟩,⟨⟨(R u7 Z716 7),Z4831,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1586,Z5639,Z1586,Z1586⟩,⟨Z2608,(R Z7217 u28 28),Z2608,Z2608⟩,Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4055,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z909,Z5052,Z909,Z909⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z5990 u28 28),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z2863,(R Z7736 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z418 65),Z4300,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u88 (R u71 Z1158 71) 88),Z5309,(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R u107 Z2217 107),(R Z6746 u52 52),(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3071⟩,⟨⟨Z578,Z4675,Z578,Z578⟩,⟨Z1391,Z5440,Z1391,Z1391⟩,⟨(R u107 Z2440 107),(R Z6944 u52 52),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3437⟩,⟨⟨Z765,Z4903,Z765,Z765⟩,⟨(R u1 Z1663 1),Z5767,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2660,(R Z7276 u52 52),Z2660,Z2660⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3833,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z803,Z4948,Z803,Z803⟩,⟨(R u102 Z1744 102),Z5821,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7461,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u102 Z293 102),Z4203,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u84 Z1005 84),Z5218,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u71 Z2023 71),(R Z6226 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u88 Z2911 88),(R (R (R Z7764 u28 28) u44 44) u52 52),(R u88 Z2911 88),(R u88 Z2911 88)⟩⟩,⟨⟨Z467,Z4360,Z467,Z467⟩,⟨(R u88 Z1224 88),Z5350,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R u107 Z2271 107),Z6799,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3257⟩,⟨⟨(R u93 Z628 93),Z4743,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1439,Z5499,Z1439,Z1439⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z7043 u28 28),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z845 65),Z4988,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1825 36),Z5841,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u126 Z2809 126),Z7539,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4239,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u93 Z1051 93),Z5272,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z2081 u100 100),(R Z6550 u28 28),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2955 121),(R Z7825 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z490,Z4458,Z490,Z490⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5396,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6844 u28 28) u44 44),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3339⟩,⟨⟨Z680,Z4789,Z680,Z680⟩,⟨Z1553,Z5625,Z1553,Z1553⟩,⟨Z2556,(R Z7148 u44 44),Z2556,Z2556⟩,Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3988,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z894 84),Z5038,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u102 Z1954 102),Z5863,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2838,(R Z7608 u44 44),Z2838,Z2838⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),Z4282,(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨Z1108,Z5296,Z1108,Z1108⟩,⟨Z2136,(R Z6702 u52 52),Z2136,Z2136⟩,(R u57 Z3031 57)⟩,⟨⟨Z546,Z4631,Z546,Z546⟩,⟨Z1353,Z5412,Z1353,Z1353⟩,⟨(R Z2426 u43 43),(R Z6872 u52 52),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3385⟩,⟨⟨(R u7 Z723 7),Z4836,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1592 93),Z5643,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2613,(R Z7252 u28 28),Z2613,Z2613⟩,Z3738⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4071,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z938 u20 20),Z5193,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1987 7),(R Z6022 u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2868,(R (R Z7744 u28 28) u44 44),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z427 65),Z4304,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1167 71),Z5314,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2222 107),Z6756,(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z584,Z4686,Z584,Z584⟩,⟨(R u84 Z1422 84),Z5467,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u107 Z2446 107),Z6965,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3449⟩,⟨⟨Z776,Z4927,Z776,Z776⟩,⟨(R u1 Z1675 1),Z5774,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2664,(R Z7292 u52 52),Z2664,Z2664⟩,Z3787⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31781 ok31781)
