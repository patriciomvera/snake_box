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
private def s31001 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211569) (lf 90117) (lf 90117)) (node (lf 10805829783) (lf 8486457120597125791768) (lf 10805829783) (lf 10805829783)) (node (lf 12752076954) (lf 8634085152666482901082) (lf 12752076954) (lf 12752076954)) (node (lf 15772442787) (lf 7674521151578461880332) (lf 15772442787) (lf 15772442787))) (node (node (lf 352267) (lf 3391859) (lf 352267) (lf 352267)) (node (lf 125906229436579) (lf 9150539909450900865052) (lf 125906229436579) (lf 125906229436579)) (node (lf 6778560579) (lf 1103472078591655956) (lf 6778560579) (lf 6778560579)) (node (lf 131407411765419) (lf 8191291198819703324692) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14027071633) (lf 1053936877918584843) (lf 14027071633) (lf 14027071633)) (node (lf 26941055131685) (lf 9371972904725949218860) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 1103492972534120516) (lf 7449731143) (lf 7449731143)) (node (lf 1085498367919587536) (lf 7674638252865355120666) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1253401) (lf 1117012562409111563) (lf 1253401) (lf 1253401)) (node (lf 1482931) (lf 8634031089679745056822) (lf 1482931) (lf 1482931)) (node (lf 794649) (lf 7305649318299359805448) (lf 794649) (lf 794649)) (node (lf 1148553160883421374) (lf 1071984266072408106) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1204359) (lf 3227975) (lf 1204359) (lf 1204359)) (node (lf 123705863954589) (lf 9150620972045170425880) (lf 123705863954589) (lf 123705863954589)) (node (lf 96114251527134608588390430) (lf 8634112179761805312100) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 9003074085041038983332) (lf 828755799320117260) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 95118293049477) (lf 3441023) (lf 95118293049477) (lf 95118293049477)) (node (lf 10847144912193109417990) (lf 6715425585324827770924) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15503843527) (lf 1103472079396962336) (lf 15503843527) (lf 15503843527)) (node (lf 1941677) (lf 7674584207470803320854) (lf 1941677) (lf 1941677))) (node (node (lf 14161240211) (lf 1035926877187244043) (lf 14161240211) (lf 14161240211)) (node (lf 1062946280693858444) (lf 8043645206227906461748) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16174948559) (lf 5534653800828964536328) (lf 16174948559) (lf 16174948559)) (node (lf 2023603) (lf 7305676353091263610912) (lf 2023603) (lf 2023603))) (node (node (lf 101715094462601) (lf 1080992560946429963) (lf 101715094462601) (lf 101715094462601)) (node (lf 1098979476296319124) (lf 9150666024534118629430) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122060489179290) (lf 7231916385199915925512) (lf 122060489179290) (lf 122060489179290)) (node (lf 3293449) (lf 7305793463174249873470) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483134469) (lf 3473755) (lf 2483134469) (lf 2483134469)) (node (lf 8265006124671624773776) (lf 9371720694350722990108) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 140200551833759) (lf 1103458883646619656) (lf 140200551833759) (lf 140200551833759)) (node (lf 135805726941383) (lf 5682272796012252938260) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1302673) (lf 1116976279532273688) (lf 1302673) (lf 1302673)) (node (lf 15637880999) (lf 8633895976193365557292) (lf 15637880999) (lf 15637880999)) (node (lf 99740291233317385788735498) (lf 134705745002532) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140203907735783) (lf 7453367393773962166294) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117108525670547) (lf 1080963975456096310) (lf 117108525670547) (lf 117108525670547)) (node (lf 11745452199) (lf 8634058110177997701172) (lf 11745452199) (lf 11745452199)) (node (lf 1728659) (lf 7453151213295266594824) (lf 1728659) (lf 1728659)) (node (lf 17114800375) (lf 7453277329477995986980) (lf 17114800375) (lf 17114800375))) (node (node (lf 10537361555) (lf 7822194189957278826520) (lf 10537361555) (lf 10537361555)) (node (lf 7010591510958326464662) (lf 9150593972437638709312) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140202833862815) (lf 7453376393276635529224) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277077) (lf 8781587036667273412678) (lf 3277077) (lf 3277077)))) (node (node (node (lf 73735) (lf 3457383) (lf 73735) (lf 73735)) (node (lf 15235113123) (lf 8633895967397272535068) (lf 15235113123) (lf 15235113123)) (node (lf 5033730115) (lf 1103512759717183496) (lf 5033730115) (lf 5033730115)) (node (lf 16175145189) (lf 7674539170375017906196) (lf 16175145189) (lf 16175145189))) (node (node (lf 3288473613) (lf 1053928081825431563) (lf 3288473613) (lf 3288473613)) (node (lf 1044936280432230536) (lf 8634031084182186917932) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 15906513037) (lf 1103492971191943216) (lf 15906513037) (lf 15906513037)) (node (lf 9372026984762097385646) (lf 7674584209669826576410) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7822230220957683957892) (lf 1008922873824018516) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16174686383) (lf 9371981916323250487348) (lf 16174686383) (lf 16174686383)) (node (lf 14966907031) (lf 8781325793804024987656) (lf 14966907031) (lf 14966907031)) (node (lf 2007277) (lf 1071957877524906022) (lf 2007277) (lf 2007277))) (node (node (lf 87971467575444) (lf 9371756720948718764056) (lf 87971467575444) (lf 87971467575444)) (node (lf 106115288703129) (lf 8855446078252865290324) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101313184) (lf 6493920523659648335884) (lf 15101313184) (lf 15101313184)) (lf 3277089)))) (node (node (node (node (lf 155655) (lf 3359031) (lf 155655) (lf 155655)) (node (lf 12819095707) (lf 9371900836136794882072) (lf 12819095707) (lf 12819095707)) (node (lf 532525) (lf 9150612001129799385178) (lf 532525) (lf 532525)) (node (lf 195719848542244) (lf 6272586616372495335436) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1400971) (lf 3252619) (lf 1400971) (lf 1400971)) (node (lf 12148056197) (lf 8855446047466539712540) (lf 12148056197) (lf 12148056197)) (node (lf 14295802051) (lf 1103489670777962516) (lf 14295802051) (lf 14295802051)) (node (lf 1071986469458493610) (lf 6125012669280108625942) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1543675923) (lf 1144008871808172043) (lf 1543675923) (lf 1543675923)) (node (lf 24741897609229) (lf 9150638997438796218412) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966989007) (lf 1103492972668338246) (lf 14966989007) (lf 14966989007)) (node (lf 1085497268139327664) (lf 7305793443383040573466) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 18143619768329) (lf 1117015861950873696) (lf 18143619768329) (lf 18143619768329)) (node (lf 12282388643) (lf 8486484158687564480566) (lf 12282388643) (lf 12282388643)) (node (lf 52232909840411) (lf 6494001586253917896712) (lf 52232909840411) (lf 52232909840411)) (node (lf 3252619) (lf 1044942877501194288) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335435) (lf 3162443) (lf 1335435) (lf 1335435)) (node (lf 106113677893785) (lf 9372026936926361485336) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953575583) (lf 8855491123045232099428) (lf 12953575583) (lf 12953575583)) (node (lf 61029808136231) (lf 7305703363693911605260) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 6346382602072256233604) (lf 98965106622475) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12282355879) (lf 8264952087519248678956) (lf 12282355879) (lf 12282355879)) (node (lf 4765294601) (lf 1103496268653133856) (lf 4765294601) (lf 4765294601)) (node (lf 69826572574823) (lf 7305658333195195957270) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 29139004497941) (lf 1080962874132037643) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228259887) (lf 8633941016587685855284) (lf 4228259887) (lf 4228259887)) (node (lf 16174948497) (lf 7231754255613330292744) (lf 16174948497) (lf 16174948497)) (node (lf 1108019663920054450) (lf 7305766425083811184672) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 101715631349897) (lf 1144050653250650123) (lf 101715631349897) (lf 101715631349897)) (node (lf 1499191) (lf 8412670166292385923136) (lf 1499191) (lf 1499191)) (node (lf 12913153249393756454942) (lf 1044931879700398088) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260685) (lf 1071984267414585406) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630814725) (lf 3277151) (lf 4630814725) (lf 4630814725)) (node (lf 2617548835) (lf 8264952078723155656732) (lf 2617548835) (lf 2617548835)) (node (lf 35738356162593) (lf 1103472077786349576) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076870068535266394310) (lf 6493929535256949604372) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1433739) (lf 774704906874748956) (lf 1433739) (lf 1433739)) (node (lf 15637815461) (lf 8043645201829859950636) (lf 15637815461) (lf 15637815461)) (node (lf 14698504387) (lf 1103486373450989606) (lf 14698504387) (lf 14698504387)) (node (lf 140203907735727) (lf 7674737329858134196246) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117108525703317) (lf 954868679756480523) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452263) (lf 8486511179185817124916) (lf 16040452263) (lf 16040452263)) (node (lf 5704933397) (lf 5682272789415183171592) (lf 5704933397) (lf 5704933397)) (node (lf 17114783975) (lf 828755801064947750) (lf 17114783975) (lf 17114783975))) (node (node (lf 8043492070650799079562) (lf 8855211858086892765208) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9076653869361651826838) (lf 9371972915721065496640) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202699612319) (lf 8781541966586139164680) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227927) (lf 1071984268622544976) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1122439) (lf 3457387) (lf 1122439) (lf 1122439)) (node (lf 55528894275619) (lf 7822284264148849655836) (lf 55528894275619) (lf 55528894275619)) (node (lf 13356277955) (lf 1103472078054785036) (lf 13356277955) (lf 13356277955)) (node (lf 1925227) (lf 8191075026037589147668) (lf 1925227) (lf 1925227))) (node (node (lf 5435957257) (lf 810742494416699403) (lf 5435957257) (lf 5435957257)) (node (lf 90068884478223274941366282) (lf 8265123224305089069100) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129756332376204) (lf 134702926594110) (lf 129756332376204) (lf 129756332376204)) (node (lf 202317723713616) (lf 7231871359099246788634) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 84022336846697872777953286) (lf 1035944469373550603) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16174686381) (lf 9150666023434607001652) (lf 16174686381) (lf 16174686381)) (node (lf 122059885166742) (lf 6493947543058389352456) (lf 122059885166742) (lf 122059885166742)) (node (lf 1720444884563640414) (lf 7453376409769309945894) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1302559) (lf 8633895965198249279512) (lf 1302559) (lf 1302559)) (node (lf 136901614280857) (lf 9150611997831264501844) (lf 136901614280857) (lf 136901614280857)) (node (lf 1859683) (lf 7305577262904345001996) (lf 1859683) (lf 1859683)) (lf 3211559)))) (node (node (node (node (lf 286739) (lf 3244351) (lf 286739) (lf 286739)) (node (lf 14966841503) (lf 8486511163792654336024) (lf 14966841503) (lf 14966841503)) (node (lf 368669) (lf 9371999951612480929882) (lf 368669) (lf 368669)) (node (lf 128108474425541) (lf 7453178237092054122508) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 9887580933094851559428) (lf 3449251) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 125906229502117) (lf 9150620974244193681436) (lf 125906229502117) (lf 125906229502117)) (node (lf 14295801989) (lf 1103512760522489876) (lf 14295801989) (lf 14295801989)) (node (lf 15906726117) (lf 7453178242589612261398) (lf 15906726117) (lf 15906726117))) (node (node (lf 10134659219) (lf 864790088797028363) (lf 10134659219) (lf 10134659219)) (node (lf 97318390292645) (lf 7084369478396991160372) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 1103512763877933126) (lf 16040714443) (lf 16040714443)) (node (lf 811059) (lf 1044943975536443418) (lf 811059) (lf 811059))) (node (node (lf 2214797333) (lf 1080989262411497483) (lf 2214797333) (lf 2214797333)) (node (lf 1482805) (lf 8634085132875273601078) (lf 1482805) (lf 1482805)) (node (lf 1558297154224209946) (lf 7453232278088559411208) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3350935) (lf 8781587024572645507120) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597603) (lf 3178833) (lf 1597603) (lf 1597603)) (node (lf 123708011454621) (lf 7084324429206577840156) (lf 123708011454621) (lf 123708011454621)) (node (lf 140200686117039) (lf 8855491124144743727206) (lf 140200686117039) (lf 140200686117039)) (node (lf 128108608643239) (lf 127555697999884) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 385035) (lf 810731505138958360) (lf 385035) (lf 385035)) (node (lf 11879637157) (lf 8855247897879028072492) (lf 11879637157) (lf 11879637157)) (node (lf 663621) (lf 1103473179177041956) (lf 663621) (lf 663621)) (node (lf 69826438324303) (lf 7674611229068567592982) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 46732801187861) (lf 1144013269854748683) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468971) (lf 8265096207105371308084) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 8781280757807751200776) (lf 6107603027) (lf 6107603027)) (node (lf 2007221) (lf 7453376406470775062560) (lf 2007221) (lf 2007221))) (node (node (lf 828750302635278472) (lf 7084252369413516525592) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11437512784544503578662) (lf 9150539929242110165056) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101321435) (lf 127555697967112) (lf 15101321435) (lf 15101321435)) (node (lf 3211535) (lf 1044943978355015748) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 13221568645) (lf 13221568645)) (node (lf 11208532131) (lf 8855247889082935050268) (lf 11208532131) (lf 11208532131)) (node (lf 106115288670369) (lf 134702523547656) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870068535266164902) (lf 7674521155976508391444) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1695879) (lf 864776899422322716) (lf 1695879) (lf 1695879)) (node (lf 12416589961) (lf 8633941012189639344172) (lf 12416589961) (lf 12416589961)) (node (lf 8634058124478159274122) (lf 1103496269055787046) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140203773485263) (lf 8781587010278994346006) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 99516339626117) (lf 1035933474257109003) (lf 99516339626117) (lf 99516339626117)) (node (lf 62126769446957) (lf 9371954894725486215220) (lf 62126769446957) (lf 62126769446957)) (node (lf 134154714497220) (lf 6493929528659879837704) (lf 134154714497220) (lf 134154714497220)) (node (lf 16577781943) (lf 8781442903887011250214) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944730714125) (lf 7084360455804573614104) (lf 15944730714125) (lf 15944730714125)) (node (lf 101717107974297) (lf 8855491103254022799424) (lf 101717107974297) (lf 101717107974297)) (node (lf 1843297) (lf 8781587002582412951560) (lf 1843297) (lf 1843297)) (lf 3162395))) (node (node (node (lf 1122313) (lf 3309935) (lf 1122313) (lf 1122313)) (node (lf 10773348927599370608674) (lf 8486367050803601473564) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 13624729795) (lf 134702523580428) (lf 13624729795) (lf 13624729795)) (node (lf 1630363545429098538) (lf 8781415872393642328084) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 9731940489) (lf 954857684640038919) (lf 9731940489) (lf 9731940489)) (node (lf 129204361732267) (lf 8412724198492798189612) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436465227) (lf 134704134553680) (lf 5436465227) (lf 5436465227)) (node (lf 132507192107241) (lf 8781397861293667696666) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10256632915856606773254) (lf 1117009264881107028) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953460881) (lf 8265006136212335362102) (lf 12953460881) (lf 12953460881)) (node (lf 1108007568218308758) (lf 7674539163777948139528) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 14093884494345342271550) (lf 8781587019075087368230) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 6375612447) (lf 8412580072309605793816) (lf 6375612447) (lf 6375612447)) (node (lf 16711622809) (lf 9371981933915436531796) (lf 16711622809) (lf 16711622809)) (node (lf 15504023779) (lf 1044916486805815308) (lf 15504023779) (lf 15504023779)) (lf 3326247)))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 1138821) (lf 1138821)) (node (lf 87045020344130017658339344) (lf 9371954879332323426328) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 69823216672815) (lf 9150612004428334268512) (lf 69823216672815) (lf 69823216672815)) (node (lf 9003074085041039229124) (lf 7305631306099873546252) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 9731940485) (lf 3416479) (lf 9731940485) (lf 9731940485)) (node (lf 1368103) (lf 9371999917527620468764) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 1103496267982045206) (lf 1630279) (lf 1630279)) (node (lf 1974509) (lf 1044923084546768918) (lf 1974509) (lf 1974509))) (node (node (lf 10403111059) (lf 1008905281637974068) (lf 10403111059) (lf 10403111059)) (node (lf 130303739076749) (lf 8633895980591412068404) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 134705745363024) (lf 1712209) (lf 1712209)) (node (lf 2007251) (lf 8781587012478017601562) (lf 2007251) (lf 2007251))) (node (node (lf 84122774184073) (lf 1080990361923141643) (lf 84122774184073) (lf 84122774184073)) (node (lf 101716973740181) (lf 8855473083357955145782) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610245001371) (lf 7305676339897124077576) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178761) (lf 127556637884486) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3391829) (lf 1409359877) (lf 1409359877)) (node (lf 123708011454609) (lf 8486276978811053899804) (lf 123708011454609) (lf 123708011454609)) (node (lf 17114325175) (lf 9372063008604333998182) (lf 17114325175) (lf 17114325175)) (node (lf 128108608413863) (lf 8191246158425383026700) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 647215) (lf 981868290979348504) (lf 647215) (lf 647215)) (node (lf 12416589991) (lf 7822239236948668891180) (lf 12416589991) (lf 12416589991)) (node (lf 1663051) (lf 1103489671851704356) (lf 1663051) (lf 1663051)) (node (lf 132507192090855) (lf 8781442895090918227990) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 86321931657363) (lf 981884783653765174) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702699) (lf 8855392017465150701620) (lf 11879702699) (lf 11879702699)) (node (lf 14295916739) (lf 6272559592575707807752) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 828753601907441700) (lf 8121147447) (lf 8121147447))) (node (node (lf 10404368996933625331722) (lf 9150287705672744402968) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 105015777091735) (lf 9150566950839874437184) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101321423) (lf 7674728314962298044424) (lf 15101321423) (lf 15101321423)) (node (lf 3326223) (lf 1071984267817238596) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074183301) (lf 3457381) (lf 11074183301) (lf 11074183301)) (node (lf 11476983971) (lf 7822239228152575868956) (lf 11476983971) (lf 11476983971)) (node (lf 106115624206496) (lf 1103492968507588616) (lf 106115624206496) (lf 106115624206496)) (node (lf 15638257893) (lf 6493947549655459119124) (lf 15638257893) (lf 15638257893))) (node (node (lf 7600842271574581133446) (lf 1008892087498440732) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 828759099600830600) (lf 8043735273822407524396) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13624713357) (lf 134705745051690) (lf 13624713357) (lf 13624713357)) (node (lf 9372026984762366017742) (lf 6125057707475405668378) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 6641530511650192507012) (lf 1116998268757737479) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702701) (lf 9371972909123995729972) (lf 11879702701) (lf 11879702701)) (node (lf 14967005383) (lf 7453160220494521352200) (lf 14967005383) (lf 14967005383)) (node (lf 136905708437736) (lf 909828290939273254) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 88521223397517) (lf 8486313005409049673752) (lf 88521223397517) (lf 88521223397517)) (node (lf 136902151184567) (lf 9150566961834990714964) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510223393) (lf 5903624713299868942348) (lf 6510223393) (lf 6510223393)) (lf 3326235))) (node (node (node (lf 684626317392527492) (lf 3457393) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12148056227) (lf 9371810766343270563868) (lf 12148056227) (lf 12148056227)) (node (lf 15235375299) (lf 1103496267310956556) (lf 15235375299) (lf 15235375299)) (node (lf 131407546245347) (lf 8191246162823429537812) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 10805715081) (lf 1008900880973791243) (lf 10805715081) (lf 10805715081)) (node (lf 15772016811) (lf 9371954890327439704108) (lf 15772016811) (lf 15772016811)) (node (lf 5302214727) (lf 1103490773108179006) (lf 5302214727) (lf 5302214727)) (node (lf 132507191877809) (lf 8781415875692177211418) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12282175639) (lf 1026940568519524363) (lf 12282175639) (lf 12282175639)) (node (lf 8855301943827497320592) (lf 9150449851752004452406) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 991317) (lf 7305631303900850290696) (lf 991317) (lf 991317)) (node (lf 140204243271902) (lf 1044931881982099498) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 4228112407) (lf 9371810764144247308312) (lf 4228112407) (lf 4228112407)) (node (lf 12819194011) (lf 9150666041026793046100) (lf 12819194011) (lf 12819194011)) (node (lf 15772475619) (lf 6272568601973985820684) (lf 15772475619) (lf 15772475619)) (lf 3260715))))) (node (node (node (node (node (lf 155653) (lf 3244337) (lf 155653) (lf 155653)) (node (lf 12819112095) (lf 8634031073187070640152) (lf 12819112095) (lf 12819112095)) (node (lf 11946770586) (lf 8855446081551400173658) (lf 11946770586) (lf 11946770586)) (node (lf 8634112179769926238370) (lf 8781325796003048243212) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 614411) (lf 3424627) (lf 614411) (lf 614411)) (node (lf 12148121765) (lf 9371900838335818137628) (lf 12148121765) (lf 12148121765)) (node (lf 55531042021443) (lf 1103473178103300116) (lf 55531042021443) (lf 55531042021443)) (node (lf 129207851638955) (lf 8781587009179482718228) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14027202705) (lf 1080958476085461003) (lf 14027202705) (lf 14027202705)) (node (lf 3288703019) (lf 8634112148975479734316) (lf 3288703019) (lf 3288703019)) (node (lf 7449862223) (lf 1103496271069052996) (lf 7449862223) (lf 7449862223)) (node (lf 1085498367919587504) (lf 8781442897289941483546) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 18143619768341) (lf 1144034161180262490) (lf 18143619768341) (lf 18143619768341)) (node (lf 12148170915) (lf 9150539923744552026166) (lf 12148170915) (lf 12148170915)) (node (lf 8120967193) (lf 7453223270889304653832) (lf 8120967193) (lf 8120967193)) (node (lf 3162371) (lf 7305766433879904206896) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335431) (lf 3260743) (lf 1335431) (lf 1335431)) (node (lf 106113677910169) (lf 9150638986443679940632) (lf 106113677910169) (lf 106113677910169)) (node (lf 11732696719070564040734) (lf 8855473108646722584676) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1892455) (lf 7674611223571009454092) (lf 1892455) (lf 1892455))) (node (node (lf 10537246853) (lf 3473791) (lf 10537246853) (lf 10537246853)) (node (lf 88859811120685952352403462) (lf 7084360466799689891884) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035941177349128326) (lf 1103473178908606496) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1957999) (lf 6272640665065582018582) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 1053941277911760948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1433647) (lf 8265006135112823734324) (lf 1433647) (lf 1433647)) (node (lf 132506252353743) (lf 5682227753418909384712) (lf 132506252353743) (lf 132506252353743)) (node (lf 1859795) (lf 7305703374689027883040) (lf 1859795) (lf 1859795))) (node (node (lf 88520954912905) (lf 1117021358502264843) (lf 88520954912905) (lf 88520954912905)) (node (lf 9002839869819446395028) (lf 9372026953419035902006) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 120410617757850) (lf 7305703361494888349704) (lf 120410617757850) (lf 120410617757850)) (node (lf 3178765) (lf 7674737351848366751806) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630618117) (lf 3490139) (lf 4630618117) (lf 4630618117)) (node (lf 8265006124671624741008) (lf 6715425576528734748700) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9371810785588483047582) (lf 1103463281693196296) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 135805726941351) (lf 6051207677487115059220) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433745) (lf 1116976278524854283) (lf 1433745) (lf 1433745)) (node (lf 15637733513) (lf 8855256905078282829868) (lf 15637733513) (lf 15637733513)) (node (lf 13893198019) (lf 1103512761596231716) (lf 13893198019) (lf 13893198019)) (node (lf 132507192058063) (lf 7674728322658879438870) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 117110136283283) (lf 1116992771199516683) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226795) (lf 9150566944242804670516) (lf 12819226795) (lf 12819226795)) (node (lf 14698569923) (lf 7674512142180183867400) (lf 14698569923) (lf 14698569923)) (node (lf 16712130791) (lf 7305766427282834440228) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698127515) (lf 8264916047727113371672) (lf 14698127515) (lf 14698127515)) (node (lf 9076653869361651925158) (lf 8486529200181396406336) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967070927) (lf 7674737322161552801800) (lf 14967070927) (lf 14967070927)) (node (lf 3293461) (lf 1044957172628963398) (lf 3293461) (lf 3293461)))) (node (node (node (lf 188423) (lf 3359083) (lf 188423) (lf 188423)) (node (lf 8338730055520019054755) (lf 8855256896282189807644) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033746499) (lf 1103463281961631756) (lf 5033746499) (lf 5033746499)) (node (lf 16712016101) (lf 828750302298767380) (lf 16712016101) (lf 16712016101))) (node (node (lf 5435957261) (lf 1116978478555529244) (lf 5435957261) (lf 5435957261)) (node (lf 1044936280432214152) (lf 8855392013067104190508) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 15906414733) (lf 1103496269726875696) (lf 15906414733) (lf 15906414733)) (node (lf 9372022478413690945710) (lf 6272640667264605274138) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7822230220957885309060) (lf 1008922871206674443) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132504104607919) (lf 8855491096656953032756) (lf 132504104607919) (lf 132504104607919)) (node (lf 16577716375) (lf 6051225685288554807304) (lf 16577716375) (lf 16577716375)) (node (lf 1999084) (lf 7305766428382346068006) (lf 1999084) (lf 1999084))) (node (node (lf 87971467575436) (lf 7084369463003828371480) (lf 87971467575436) (lf 87971467575436)) (node (lf 136902151184565) (lf 9150593983432754987092) (lf 136902151184565) (lf 136902151184565)) (node (lf 123709957996704) (lf 828743704692031500) (lf 123709957996704) (lf 123709957996704)) (lf 3195173)))) (node (node (node (node (lf 155659) (lf 3408183) (lf 155659) (lf 155659)) (node (lf 14966579355) (lf 8634058094784834912280) (lf 14966579355) (lf 14966579355)) (node (lf 532509) (lf 9150621008329054142554) (lf 532509) (lf 532509)) (node (lf 1603336999258325028) (lf 6493947545257412608012) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1663115) (lf 3375481) (lf 1663115) (lf 1663115)) (node (lf 15369412773) (lf 9371954881531346681884) (lf 15369412773) (lf 15369412773)) (node (lf 15369543875) (lf 1103490770289606676) (lf 15369543875) (lf 15369543875)) (node (lf 1062978719843958954) (lf 6272586621870053474326) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1812111379) (lf 1144008872681259052) (lf 1812111379) (lf 1812111379)) (node (lf 3288703013) (lf 9150666019036560490540) (lf 3288703013) (lf 3288703013)) (node (lf 16040730831) (lf 1103496271203270726) (lf 16040730831) (lf 16040730831)) (node (lf 974947) (lf 8781532969282489057306) (lf 974947) (lf 974947))) (node (node (lf 2214797335) (lf 1117015860944044043) (lf 2214797335) (lf 2214797335)) (node (lf 12282388627) (lf 8634058111277509328950) (lf 12282388627) (lf 12282388627)) (node (lf 50033349713947) (lf 828753600028393480) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260675) (lf 7674737344151785357360) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597579) (lf 3195211) (lf 1597579) (lf 1597579)) (node (lf 123705863938201) (lf 9372062965723380514840) (lf 123705863938201) (lf 123705863938201)) (node (lf 17114341567) (lf 9371999957110039068772) (lf 17114341567) (lf 17114341567)) (node (lf 13208400242012121219142) (lf 7674638245168773726220) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 253969) (lf 702645113813434392) (lf 253969) (lf 253969)) (node (lf 15503581351) (lf 8412526040109193527340) (lf 15503581351) (lf 15503581351)) (node (lf 663623) (lf 1103503965234642976) (lf 663623) (lf 663623)) (node (lf 69826438324327) (lf 7674593214670058078230) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 46731190542357) (lf 1116991672695062580) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449485359) (lf 8855301945472603127860) (lf 7449485359) (lf 7449485359)) (node (lf 132506252353681) (lf 7305541231908302716936) (lf 132506252353681) (lf 132506252353681)) (node (lf 2040053) (lf 7305793446681575456800) (lf 2040053) (lf 2040053))) (node (node (lf 720660063086346376) (lf 6346382606463792283672) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 34638307680279) (lf 8486457142587358347328) (lf 34638307680279) (lf 34638307680279)) (node (lf 12913288357932669026334) (lf 8781442887394336833544) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3293453) (lf 7453376426261984362564) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 2885984291) (lf 8412526031313100505116) (lf 2885984291) (lf 2885984291)) (node (lf 106115691389105) (lf 1103473177297993736) (lf 106115691389105) (lf 106115691389105)) (node (lf 9076870068535266394278) (lf 7231799298206673846292) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1695883) (lf 774704900767711243) (lf 1695883) (lf 1695883)) (node (lf 12416491657) (lf 8265006130714777223212) (lf 12416491657) (lf 12416491657)) (node (lf 15772246211) (lf 1103489671985922086) (lf 15772246211) (lf 15772246211)) (node (lf 140203773485287) (lf 1044943975268007958) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 99516071190661) (lf 981890277923356683) (lf 99516071190661) (lf 99516071190661)) (node (lf 16040583343) (lf 8634085131775761973300) (lf 16040583343) (lf 16040583343)) (node (lf 5704818709) (lf 6051207670890045292552) (lf 5704818709) (lf 5704818709)) (node (lf 2089207) (lf 828759099599880230) (lf 2089207) (lf 2089207))) (node (node (lf 1286173) (lf 9150359763266782461976) (lf 1286173) (lf 1286173)) (node (lf 9076653868811560468630) (lf 8634112159970596012096) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114587343) (lf 7674755336560062316552) (lf 17114587343) (lf 17114587343)) (lf 3277079))) (node (node (node (lf 1237127) (lf 3506539) (lf 1237127) (lf 1237127)) (node (lf 55528894341157) (lf 8043645193033766928412) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 1103473177566429196) (lf 13624713411) (lf 13624713411)) (node (lf 61030076801067) (lf 1044923084412551188) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 3288604689) (lf 810742500255236140) (lf 3288604689) (lf 3288604689)) (node (lf 10994736874783114616842) (lf 8855419034664868462636) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 129755929673868) (lf 134703329247300) (lf 129755929673868) (lf 129755929673868)) (node (lf 202317723713584) (lf 7305658335394219212826) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10256524826167014998022) (lf 1053958868151468043) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106114751766673) (lf 9372026952319524274228) (lf 106114751766673) (lf 106114751766673)) (node (lf 135254830104726) (lf 7231817306008113594376) (lf 135254830104726) (lf 135254830104726)) (node (lf 1720444884563640382) (lf 7674737338654227218470) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2214846491) (lf 9150404799263056248856) (lf 2214846491) (lf 2214846491)) (node (lf 12953526425) (lf 8634112170965712289876) (lf 12953526425) (lf 12953526425)) (node (lf 6913040483) (lf 7453151215494289850380) (lf 6913040483) (lf 6913040483)) (lf 3227943)))) (node (node (node (node (lf 548899) (lf 3309887) (lf 548899) (lf 548899)) (node (lf 1318945) (lf 8634085116382599184408) (lf 1318945) (lf 1318945)) (node (lf 1564735) (lf 9150666044325327929434) (lf 1564735) (lf 1564735)) (node (lf 125909316706469) (lf 7674539165976971395084) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 9887652990688889487364) (lf 3473785) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 125905692565637) (lf 9371981903129110954012) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369543813) (lf 134702523662358) (lf 15369543813) (lf 15369543813)) (node (lf 1941739) (lf 7674539171474529533974) (lf 1941739) (lf 1941739))) (node (node (lf 10403094675) (lf 954862082686615563) (lf 10403094675) (lf 10403094675)) (node (lf 97318390292621) (lf 7822239241346715402292) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 1103496271471706186) (lf 14966972615) (lf 14966972615)) (node (lf 1666396739890462770) (lf 7674755346455666966554) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1677893641) (lf 1117018061242564708) (lf 1677893641) (lf 1677893641)) (node (lf 3557187621) (lf 9150593966940080570422) (lf 3557187621) (lf 3557187621)) (node (lf 1558295504352788506) (lf 8781397851398063046664) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3449251) (lf 1071984266475061296) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7158066364012550996100) (lf 3260753) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 106113677861009) (lf 7822194192156302082076) (lf 106113677861009) (lf 106113677861009)) (node (lf 140200686117023) (lf 9150639029324633423974) (lf 140200686117023) (lf 140200686117023)) (node (lf 131407277777095) (lf 7305793435686459179020) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 385031) (lf 864774695634010123) (lf 385031) (lf 385031)) (node (lf 12416508069) (lf 9150395803058917769260) (lf 12416508069) (lf 12416508069)) (node (lf 5436383241) (lf 1103475378200330276) (lf 5436383241) (lf 5436383241)) (node (lf 110620845065368920025317422) (lf 7305703369191469744150) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 83417800140907063963435012) (lf 864791188308672523) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243495) (lf 8412670159695316156468) (lf 4228243495) (lf 4228243495)) (node (lf 5704933395) (lf 5534689829625983565832) (lf 5704933395) (lf 5704933395)) (node (lf 2023543) (lf 7674737335355692335136) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 7822122132363240767512) (lf 1269787) (lf 1269787)) (node (lf 11437512784544503578646) (lf 9371900858127027437632) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123710025195727) (lf 7305766411889671651336) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244303) (lf 8781541999571487998020) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10000375941) (lf 3375461) (lf 10000375941) (lf 10000375941)) (node (lf 11476967587) (lf 9150395794262824747036) (lf 11476967587) (lf 11476967587)) (node (lf 869299194036617376) (lf 1103486371437723656) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9076870067985174806694) (lf 1044917586854330388) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433759) (lf 864776894657298443) (lf 1433759) (lf 1433759)) (node (lf 15637881009) (lf 8855301941074556616748) (lf 15637881009) (lf 15637881009)) (node (lf 14027415749) (lf 134705745018918) (lf 14027415749) (lf 14027415749)) (node (lf 140203773485231) (lf 1071984264730230806) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117108525670533) (lf 1053947873035026443) (lf 117108525670533) (lf 117108525670533)) (node (lf 11215908654132681342992) (lf 8634103146174271488052) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 134154714497172) (lf 828744803935240200) (lf 134154714497172) (lf 134154714497172)) (node (lf 2023607) (lf 855785095410728998) (lf 2023607) (lf 2023607))) (node (node (lf 18143888187405) (lf 7822230218754297856024) (lf 18143888187405) (lf 18143888187405)) (node (lf 136901614297269) (lf 9150639008433912496192) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510338129) (lf 1071984263790706696) (lf 6510338129) (lf 6510338129)) (lf 3195163))) (node (node (node (lf 9739988966106397196292) (lf 3375473) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10773348923200854310916) (lf 8633941003393546321948) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14161600707) (lf 1103489670241091596) (lf 14161600707) (lf 14161600707)) (node (lf 1630363545428901930) (lf 7674638249566820237332) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10805715085) (lf 954857684640038923) (lf 10805715085) (lf 10805715085)) (node (lf 11611234467) (lf 8486511174787770613804) (lf 11611234467) (lf 11611234467)) (node (lf 5436465223) (lf 16443572408) (lf 5436465223) (lf 5436465223)) (node (lf 132507192107185) (lf 6494019610548032061466) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 100615582834835) (lf 1117009263874179083) (lf 100615582834835) (lf 100615582834835)) (node (lf 16174817457) (lf 8412580088802280210486) (lf 16174817457) (lf 16174817457)) (node (lf 794709) (lf 8781343808202534502408) (lf 794709) (lf 794709)) (node (lf 140204310388959) (lf 1071984265803972646) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 2080595991) (lf 8633941001194523066392) (lf 2080595991) (lf 2080595991)) (node (lf 9150449853405433594008) (lf 8855491114249139077204) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15772459235) (lf 8781316788803793485836) (lf 15772459235) (lf 15772459235)) (lf 3162411)))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 1204357) (lf 1204357)) (node (lf 87046200935750735069642768) (lf 9150611964845915668504) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 69823216672799) (lf 9150621011627589025888) (lf 69823216672799) (lf 69823216672799)) (node (lf 9003074085041039229092) (lf 828753600296828940) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 95118293082253) (lf 3359103) (lf 95118293082253) (lf 95118293082253)) (node (lf 56628540203047) (lf 9150666010240467468316) (lf 56628540203047) (lf 56628540203047)) (node (lf 6912860231) (lf 134705744887830) (lf 6912860231) (lf 6912860231)) (node (lf 16175177901) (lf 6125057705276382412822) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013723795) (lf 1008905281906409524) (lf 12013723795) (lf 12013723795)) (node (lf 1062946280693907620) (lf 9150404814656219037748) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7584096337) (lf 1103512764549021776) (lf 7584096337) (lf 7584096337)) (node (lf 2007219) (lf 7305649331493499338784) (lf 2007219) (lf 2007219))) (node (node (lf 101715094462613) (lf 1117019159478976523) (lf 101715094462613) (lf 101715094462613)) (node (lf 99517816152213) (lf 9150620988537844842550) (lf 99517816152213) (lf 99517816152213)) (node (lf 120410684874907) (lf 7453250292487068925960) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211529) (lf 127556906319946) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3359067) (lf 2483101701) (lf 2483101701)) (node (lf 7084274890716363292816) (lf 8633850931400998748188) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 17114325167) (lf 9150666053121420951658) (lf 17114325167) (lf 17114325167)) (node (lf 131407143526599) (lf 1044943974596919308) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81605370723245044590002182) (lf 1008889888475185176) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879637129) (lf 8043600165833586163756) (lf 11879637129) (lf 11879637129)) (node (lf 12175256455500754599946) (lf 1103490771363348516) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 140203907735787) (lf 891813891356016662) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 99516071190675) (lf 1026920777309929483) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702695) (lf 9150539922645040398388) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 6493920521460625080328) (lf 14295916691) (lf 14295916691)) (node (lf 8523800679) (lf 7305658340891777351716) (lf 8523800679) (lf 8523800679))) (node (node (lf 10404368998033136959498) (lf 9371648634557661675544) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 101717107859607) (lf 9371927879724791709760) (lf 101717107859607) (lf 101717107859607)) (node (lf 17114603743) (lf 8191237149027105013768) (lf 17114603743) (lf 17114603743)) (node (lf 3178773) (lf 1044946177512521798) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221666949) (lf 3359079) (lf 13221666949) (lf 13221666949)) (node (lf 12013854883) (lf 8043600157037493141532) (lf 12013854883) (lf 12013854883)) (node (lf 106115221553312) (lf 1103496267042521096) (lf 106115221553312) (lf 106115221553312)) (node (lf 136905372803303) (lf 828747003763834900) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1187857) (lf 1026906486007955484) (lf 1187857) (lf 1187857)) (node (lf 1044936280432230564) (lf 8265096202707324796972) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 15906463885) (lf 134702523875376) (lf 15906463885) (lf 15906463885)) (node (lf 9372026984762366017710) (lf 6272631660065350516762) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7822122132367603810436) (lf 1116998268757737483) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751783085) (lf 8634112153373526245428) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967005335) (lf 7674521149379438624776) (lf 14967005335) (lf 14967005335)) (node (lf 136905708437688) (lf 936849888703545382) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 86322065875085) (lf 8633886957998994522136) (lf 86322065875085) (lf 86322065875085)) (node (lf 12416639129) (lf 8412724220483030745172) (lf 12416639129) (lf 12416639129)) (node (lf 1585320401457250336) (lf 6051198665889813790732) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3178785))) (node (node (node (lf 1138699) (lf 3482023) (lf 1138699) (lf 1138699)) (node (lf 15369281699) (lf 8265096193911231774748) (lf 15369281699) (lf 15369281699)) (node (lf 8338874188302428700867) (lf 1103503963892465676) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407546245291) (lf 7674755343157132083220) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 11879456905) (lf 1026915279751708683) (lf 11879456905) (lf 11879456905)) (node (lf 15771984035) (lf 8486529189186280128556) (lf 15771984035) (lf 15771984035)) (node (lf 6375989323) (lf 1103492972131467326) (lf 6375989323) (lf 6375989323)) (node (lf 132507057856721) (lf 7231916395095520575514) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12282159251) (lf 1035947767908483083) (lf 12282159251) (lf 12282159251)) (node (lf 1466419) (lf 9371810780636921724982) (lf 1466419) (lf 1466419)) (node (lf 696345) (lf 1044923083607244808) (lf 696345) (lf 696345)) (node (lf 140204243271870) (lf 127555698245674) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 6375596055) (lf 8043735262827291246616) (lf 6375596055) (lf 6375596055)) (node (lf 12013887643) (lf 9372026969911710318676) (lf 12013887643) (lf 12013887643)) (node (lf 15504007363) (lf 6493929530858903093260) (lf 15504007363) (lf 15504007363)) (lf 3309867))))) (node (node (node (node (node (lf 286725) (lf 3309873) (lf 286725) (lf 286725)) (node (lf 14966595743) (lf 8855392002071987912728) (lf 14966595743) (lf 14966595743)) (node (lf 104465551409306) (lf 9150593986731289870426) (lf 104465551409306) (lf 104465551409306)) (node (lf 1876069) (lf 6051225687487578062860) (lf 1876069) (lf 1876069))) (node (node (lf 1155211) (lf 3473779) (lf 1155211) (lf 1155211)) (node (lf 11611185285) (lf 8265123215508996046876) (lf 11611185285) (lf 11611185285)) (node (lf 6778691653) (lf 1103478675661520916) (lf 6778691653) (lf 6778691653)) (node (lf 1071986469458690250) (lf 1071984264596013076) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 7674638256168252833928) (lf 1116987273641295883) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 26941055131661) (lf 9150620983040286703660) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 134705745264708) (lf 14027448523) (lf 14027448523)) (node (lf 1085498367919390896) (lf 891813891624452122) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 13745439023113) (lf 1144034161448697946) (lf 13745439023113) (lf 13745439023113)) (node (lf 12148170899) (lf 8265123229802647207990) (lf 12148170899) (lf 12148170899)) (node (lf 991257) (lf 7674584199774221926408) (lf 991257) (lf 991257)) (node (lf 3195139) (lf 7305793455477668479024) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597575) (lf 3293511) (lf 1597575) (lf 1597575)) (node (lf 123705863954585) (lf 9371999915328597213208) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575607) (lf 9150621013826612281444) (lf 12953575607) (lf 12953575607)) (node (lf 61029808365607) (lf 1044928581433901068) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 11610988677) (lf 3506559) (lf 11610988677) (lf 11610988677)) (node (lf 11745419427) (lf 7822230229749414133804) (lf 11745419427) (lf 11745419427)) (node (lf 5436399685) (lf 1103489671583268896) (lf 5436399685) (lf 5436399685)) (node (lf 62129856929895) (lf 6494001593950499291158) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1220629) (lf 1053941275965161483) (lf 1220629) (lf 1220629)) (node (lf 3288719403) (lf 8412580087702768582708) (lf 3288719403) (lf 3288719403)) (node (lf 16175079633) (lf 6272523563778688778248) (lf 16175079633) (lf 16175079633)) (node (lf 1859763) (lf 891813892027105312) (lf 1859763) (lf 1859763))) (node (node (lf 101715631349909) (lf 1117024657037197323) (lf 101715631349909) (lf 101715631349909)) (node (lf 1098977826827436180) (lf 8043735284817523802176) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1826911) (lf 7453277314084833198088) (lf 1826911) (lf 1826911)) (node (lf 3195149) (lf 1044943977952362558) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483200005) (lf 3162463) (lf 2483200005) (lf 2483200005)) (node (lf 8265006124671490523280) (lf 7084360458003596869660) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1581121) (lf 1103464381204840456) (lf 1581121) (lf 1581121)) (node (lf 131407143297191) (lf 6124994653782087483412) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695889) (lf 1143997877296545816) (lf 1695889) (lf 1695889)) (node (lf 12416589989) (lf 9150404810258172526636) (lf 12416589989) (lf 12416589989)) (node (lf 14698537163) (lf 1103478676869480486) (lf 14698537163) (lf 14698537163)) (node (lf 132507192058031) (lf 8781532967083465801750) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 86321931657349) (lf 1144014369366392843) (lf 86321931657349) (lf 86321931657349)) (node (lf 16040452267) (lf 9371927873127721943092) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 1044916486537379848) (lf 14698569875) (lf 14698569875)) (node (lf 2040055) (lf 7674737337554715590692) (lf 2040055) (lf 2040055))) (node (node (lf 14698143899) (lf 8412490000317058220056) (lf 14698143899) (lf 14698143899)) (node (lf 9076653869361651925142) (lf 8855464081656258527296) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17114587355) (lf 8191246156226359771144) (lf 17114587355) (lf 17114587355)) (node (lf 3162391) (lf 1071984267951456326) (lf 3162391) (lf 3162391)))) (node (node (node (lf 319495) (lf 3391851) (lf 319495) (lf 319495)) (node (lf 1351717) (lf 9150404801462079504412) (lf 1351717) (lf 1351717)) (node (lf 5570650179) (lf 1103466580496564236) (lf 5570650179) (lf 5570650179)) (node (lf 16712081641) (lf 7305631310497920057364) (lf 16712081641) (lf 16712081641))) (node (node (lf 2214731785) (lf 1116978477548142603) (lf 2214731785) (lf 2214731785)) (node (lf 1400875) (lf 9150539918246993887276) (lf 1400875) (lf 1400875)) (node (lf 129756332376260) (lf 134705745100848) (lf 129756332376260) (lf 129756332376260)) (node (lf 1974385) (lf 6494001596149522546714) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 1008922874092453972) (lf 1237015) (lf 1237015)) (node (lf 12953460909) (lf 9150639001836842729524) (lf 12953460909) (lf 12953460909)) (node (lf 16577519767) (lf 6125012661583527231496) (lf 16577519767) (lf 16577519767)) (node (lf 2089087) (lf 7305793449980110340134) (lf 2089087) (lf 2089087))) (node (node (lf 86321998758028) (lf 7822239225953552613400) (lf 86321998758028) (lf 86321998758028)) (node (lf 12416622745) (lf 9371954912317672259668) (lf 12416622745) (lf 12416622745)) (node (lf 123709957996704) (lf 7010429357724455305228) (lf 123709957996704) (lf 123709957996704)) (lf 3227941)))) (node (node (node (node (lf 286731) (lf 3424567) (lf 286731) (lf 286731)) (node (lf 12819095703) (lf 9371927857734559154200) (lf 12819095703) (lf 12819095703)) (node (lf 434221) (lf 9371981937213971415130) (lf 434221) (lf 434221)) (node (lf 1603336999258325028) (lf 828747003226963980) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1155085) (lf 3408249) (lf 1155085) (lf 1155085)) (node (lf 15369281669) (lf 8634112140179386712092) (lf 15369281669) (lf 15369281669)) (node (lf 125908377182403) (lf 1103496267847827476) (lf 125908377182403) (lf 125908377182403)) (node (lf 1071985919098699946) (lf 6493947550754970746902) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1812127763) (lf 819754091852234763) (lf 1812127763) (lf 1812127763)) (node (lf 26941055082509) (lf 9372026947921477763116) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 1103503967784779846) (lf 13893198023) (lf 13893198023)) (node (lf 974931) (lf 7453376403172240179226) (lf 974931) (lf 974931))) (node (node (lf 1677910025) (lf 1035953265466703883) (lf 1677910025) (lf 1677910025)) (node (lf 1466531) (lf 9150566945342316298294) (lf 1466531) (lf 1466531)) (node (lf 1558297154224275530) (lf 7231871349203642138632) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293443) (lf 1044943977012838448) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335443) (lf 3244363) (lf 1335443) (lf 1335443)) (node (lf 106113677893777) (lf 6641602571436743295004) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691372703) (lf 9372026978707803340900) (lf 106115691372703) (lf 106115691372703)) (node (lf 13208400242012121219110) (lf 891813890684928012) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 385041) (lf 702645114081869848) (lf 385041) (lf 385041)) (node (lf 15503646887) (lf 8486313016404165951532) (lf 15503646887) (lf 15503646887)) (node (lf 5436399625) (lf 134705744969760) (lf 5436399625) (lf 5436399625)) (node (lf 61030076833871) (lf 8781397859094644441110) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 29138736029701) (lf 1116991671687872523) (lf 29138736029701) (lf 29138736029701)) (node (lf 3154468903) (lf 9150449850652492824628) (lf 3154468903) (lf 3154468903)) (node (lf 1080987069898670224) (lf 7674476113383164837896) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2007269) (lf 7674728328156437577760) (lf 2007269) (lf 2007269))) (node (node (lf 828750302635278484) (lf 6641530511643681980440) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 34638307581975) (lf 8634031095177303195712) (lf 34638307581975) (lf 34638307581975)) (node (lf 12913288357932668928030) (lf 891813890416492552) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3326221) (lf 7674737355146901635140) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000343173) (lf 3342687) (lf 10000343173) (lf 10000343173)) (node (lf 3422855203) (lf 8486313007608072929308) (lf 3422855203) (lf 3422855203)) (node (lf 106115691389089) (lf 1103475376321282056) (lf 106115691389089) (lf 106115691389089)) (node (lf 8781695141208057757862) (lf 7305586274501646270484) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1302663) (lf 810733703893778460) (lf 1302663) (lf 1302663)) (node (lf 15637880997) (lf 8412580083304722071596) (lf 15637880997) (lf 15637880997)) (node (lf 15772377291) (lf 1103490771497566246) (lf 15772377291) (lf 15772377291)) (node (lf 131407411994831) (lf 7674755344256643710998) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 117108257235077) (lf 1008911876090232843) (lf 117108257235077) (lf 117108257235077)) (node (lf 8781505959783715651750) (lf 8855446060660679245876) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1531270608053633044) (lf 6124994647185017716744) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17114783927) (lf 7305703377987562766374) (lf 17114783927) (lf 17114783927))) (node (node (lf 18143888236565) (lf 9371720692151699734552) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115288719541) (lf 9150620994035402981440) (lf 106115288719541) (lf 106115288719541)) (node (lf 17114587295) (lf 8191291192222633558024) (lf 17114587295) (lf 17114587295)) (lf 3293463))) (node (node (node (lf 1368199) (lf 3162479) (lf 1368199) (lf 1368199)) (node (lf 55528894275589) (lf 8265006121918684200988) (lf 55528894275589) (lf 55528894275589)) (node (lf 14161584323) (lf 1103475376589717516) (lf 14161584323) (lf 14161584323)) (node (lf 61030076604459) (lf 828753600833699860) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5436088337) (lf 864785695515344940) (lf 5436088337) (lf 5436088337)) (node (lf 10994736874783047434250) (lf 9150566939844758159404) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 129756332327052) (lf 134703463465030) (lf 129756332327052) (lf 129756332327052)) (node (lf 1657386792661942320) (lf 7453232287984164061210) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10256632912558071889926) (lf 1080980466318344199) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 132504104607917) (lf 9372062981116543303732) (lf 132504104607917) (lf 132504104607917)) (node (lf 135254024700054) (lf 7305604282303086018568) (lf 135254024700054) (lf 135254024700054)) (node (lf 1720444884563509310) (lf 1044943976341749798) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2214846487) (lf 7822284261949826400280) (lf 2214846487) (lf 2214846487)) (node (lf 16711688377) (lf 8855473099850629562452) (lf 16711688377) (lf 16711688377)) (node (lf 7181475939) (lf 7674512144379207122956) (lf 7181475939) (lf 7181475939)) (lf 3260711)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 35736342749213) (lf 8855446045267516456984) (lf 35736342749213) (lf 35736342749213)) (node (lf 69823350956087) (lf 9372026973210245202010) (lf 69823350956087) (lf 69823350956087)) (node (lf 130307766132933) (lf 8781343810401557757964) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 9887652997286160605194) (lf 3187075) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 125906229436549) (lf 8855491083462813499420) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377182341) (lf 1103489670912180246) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906726061) (lf 8781343815899115896854) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013707411) (lf 954862086377865268) (lf 12013707411) (lf 12013707411)) (node (lf 95119232770189) (lf 8264961099116549947444) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 134705745313866) (lf 16040714439) (lf 16040714439)) (node (lf 2023669) (lf 8781559990880253329434) (lf 2023669) (lf 2023669))) (node (node (lf 2214797321) (lf 1144039658134208523) (lf 2214797321) (lf 2214797321)) (node (lf 3557072917) (lf 9371954895824997842998) (lf 3557072917) (lf 3557072917)) (node (lf 12765570287405265141786) (lf 6494019600652427411464) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3482023) (lf 891820490707484740) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1089541) (lf 3342673) (lf 1089541) (lf 1089541)) (node (lf 123705863905425) (lf 8264916049926136627228) (lf 123705863905425) (lf 123705863905425)) (node (lf 12819292335) (lf 9371999958209550696550) (lf 12819292335) (lf 12819292335)) (node (lf 131407277777063) (lf 7453376395475658784780) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 385055) (lf 954846692946640920) (lf 385055) (lf 385055)) (node (lf 11208532105) (lf 9371756731943835041836) (lf 11208532105) (lf 11208532105)) (node (lf 565257) (lf 1103478676735262756) (lf 565257) (lf 565257)) (node (lf 110621361578709332567638062) (lf 7453277321781414592534) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 83418980732527781374738436) (lf 981884783385329718) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449468967) (lf 8486457135990288580660) (lf 7449468967) (lf 7449468967)) (node (lf 1745107) (lf 5682263782215928414216) (lf 1745107) (lf 1745107)) (node (lf 8523817079) (lf 1044943975939096608) (lf 8523817079) (lf 8523817079))) (node (node (lf 10404098780955983101962) (lf 8264843990133075312664) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 11437512780695877238806) (lf 8265123235300205346880) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 140202833862875) (lf 7305793433487435923464) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260687) (lf 8191291225207982391364) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11074117765) (lf 3391845) (lf 11074117765) (lf 11074117765)) (node (lf 12013838499) (lf 9371756723147742019612) (lf 12013838499) (lf 12013838499)) (node (lf 106115624272048) (lf 1103489669972656136) (lf 106115624272048) (lf 106115624272048)) (node (lf 132506789404901) (lf 8781325800401094754324) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1695903) (lf 954848892238331932) (lf 1695903) (lf 1695903)) (node (lf 15637815433) (lf 9150449846254446313516) (lf 15637815433) (lf 15637815433)) (node (lf 15906513099) (lf 1103478677137915946) (lf 15906513099) (lf 15906513099)) (node (lf 140203773452495) (lf 828750302701420570) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 117110136348821) (lf 1053947875249963072) (lf 117110136348821) (lf 117110136348821)) (node (lf 11216124826914795126800) (lf 8855464075059188760628) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1098995421161226388) (lf 7231799291609604079624) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2039929) (lf 882806693175001126) (lf 2039929) (lf 2039929))) (node (node (lf 1946329101) (lf 8264952076524132401176) (lf 1946329101) (lf 1946329101)) (node (lf 12953526455) (lf 9150666030031676768320) (lf 12953526455) (lf 12953526455)) (node (lf 6510338081) (lf 5534689831825006821388) (lf 6510338081) (lf 6510338081)) (lf 3244315))) (node (node (node (lf 10268778629) (lf 3408241) (lf 10268778629) (lf 10268778629)) (node (lf 10773348927599370608644) (lf 8855301932278463594524) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 15235342531) (lf 1103490769752735756) (lf 15235342531) (lf 15235342531)) (node (lf 1630361895557480490) (lf 7305793440084505690132) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 11879456909) (lf 981879282806915083) (lf 11879456909) (lf 11879456909)) (node (lf 15772000427) (lf 8634085127377715462188) (lf 15772000427) (lf 15772000427)) (node (lf 6376005711) (lf 134706147819630) (lf 6376005711) (lf 6376005711)) (node (lf 132507192074449) (lf 7231889373497756303386) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10268893331) (lf 1144030862041055243) (lf 10268893331) (lf 10268893331)) (node (lf 16174686353) (lf 8633941017687197483062) (lf 16174686353) (lf 16174686353)) (node (lf 8120967253) (lf 828750301493461000) (lf 8120967253) (lf 8120967253)) (node (lf 140204310388927) (lf 7305703380186586021930) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 4228112411) (lf 8855301930079440338968) (lf 4228112411) (lf 4228112411)) (node (lf 12819259563) (lf 9150639019429028773972) (lf 12819259563) (lf 12819259563)) (node (lf 15369789635) (lf 5682272791614206427148) (lf 15369789635) (lf 15369789635)) (lf 3195179)))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 1335429) (lf 1335429)) (node (lf 87046201075363972919787536) (lf 8634112137980363456536) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 11732417495893667069982) (lf 9150639026026098540640) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 9003056068993060733092) (lf 7305658327697637818380) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 10537279629) (lf 3383707) (lf 10537279629) (lf 10537279629)) (node (lf 10846928735012479320070) (lf 9372026939125384740892) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12027736546106338197510) (lf 1103469879971020826) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941733) (lf 7305649325995941199894) (lf 1941733) (lf 1941733))) (node (node (lf 14161207443) (lf 1026919677798285323) (lf 14161207443) (lf 14161207443)) (node (lf 1062946280693907596) (lf 9371765743541136310324) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12396716473473078771728) (lf 134706148212846) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2023651) (lf 828753601639006240) (lf 2023651) (lf 2023651))) (node (node (lf 88520954929289) (lf 1117019160754192486) (lf 88520954929289) (lf 88520954929289)) (node (lf 101716973625493) (lf 9371981917422762115126) (lf 101716973625493) (lf 101716973625493)) (node (lf 122060489244874) (lf 7674611221371986198536) (lf 122060489244874) (lf 122060489244874)) (node (lf 3227913) (lf 127557308973136) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 4630585349) (lf 4630585349)) (node (lf 8264866511433774596240) (lf 8855211860285916020764) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 17114325151) (lf 9372063010803357253738) (lf 17114325151) (lf 17114325151)) (node (lf 131407143526567) (lf 8781559983183671934988) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1187979) (lf 1008889888743620632) (lf 1187979) (lf 1187979)) (node (lf 15637815463) (lf 8264961094718503436332) (lf 15637815463) (lf 15637815463)) (node (lf 12175328513094792527882) (lf 1103492970386636836) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 132507192090831) (lf 127555698081814) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 117108257235091) (lf 1053942375476805643) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819243183) (lf 9371900851529957670964) (lf 12819243183) (lf 12819243183)) (node (lf 1794259) (lf 7231790284410349322248) (lf 1794259) (lf 1794259)) (node (lf 8523800631) (lf 7305676355290286866468) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671595675) (lf 6641602569237720039448) (lf 10671595675) (lf 10671595675)) (node (lf 105015642841239) (lf 8412724209487914467392) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101321375) (lf 1044942874816839688) (lf 15101321375) (lf 15101321375)) (node (lf 3195157) (lf 8191291226307494019142) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221798021) (lf 3408231) (lf 13221798021) (lf 13221798021)) (node (lf 15235080355) (lf 8264961085922410414108) (lf 15235080355) (lf 15235080355)) (node (lf 1597507) (lf 1103503963624030216) (lf 1597507) (lf 1597507)) (node (lf 16175145191) (lf 7231817312605183361044) (lf 16175145191) (lf 16175145191))) (node (node (lf 1140957193) (lf 1026906483658555403) (lf 1140957193) (lf 1140957193)) (node (lf 1044931881714614408) (lf 8412670155297269645356) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15906513093) (lf 1103489672657010736) (lf 15906513093) (lf 15906513093)) (node (lf 8855513644349823500462) (lf 6493992588950267789338) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7822230220957885309074) (lf 1144019866924613643) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 132503030849709) (lf 8855473082258443518004) (lf 132503030849709) (lf 132503030849709)) (node (lf 14161600663) (lf 8191029983444245594120) (lf 14161600663) (lf 14161600663)) (node (lf 1121531563521933496) (lf 999900283486847014) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88521223348365) (lf 8855247886883911794712) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711622839) (lf 8486511196778003169364) (lf 16711622839) (lf 16711622839)) (node (lf 123710025113761) (lf 6124985642184786214924) (lf 123710025113761) (lf 123710025113761)) (lf 3211553))) (node (node (node (lf 106507) (lf 3506545) (lf 106507) (lf 106507)) (node (lf 99517413499043) (lf 8634031075386093895708) (lf 99517413499043) (lf 99517413499043)) (node (lf 1613893) (lf 134705744805900) (lf 1613893) (lf 1613893)) (node (lf 131407411962059) (lf 8191264177221939052564) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14026940553) (lf 1035922479140667403) (lf 14026940553) (lf 14026940553)) (node (lf 8633859947400709554314) (lf 8855464070661142249516) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731147) (lf 134705745215550) (lf 7449731147) (lf 7449731147)) (node (lf 132507057660081) (lf 7305703371390492999706) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12282224791) (lf 1053962166686400523) (lf 12282224791) (lf 12282224791)) (node (lf 3691421747) (lf 8043735279319965663286) (lf 3691421747) (lf 3691421747)) (node (lf 8120868889) (lf 6272631650169745866760) (lf 8120868889) (lf 8120868889)) (node (lf 140204243140798) (lf 7305793452179133595690) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 6375858207) (lf 8265096191712208519192) (lf 6375858207) (lf 6375858207)) (node (lf 12752142506) (lf 9372062998708729348180) (lf 12752142506) (lf 12752142506)) (node (lf 15504007331) (lf 7305586270103599759372) (lf 15504007331) (lf 15504007331)) (lf 3326251))))) (node (node (node (node (node (lf 548869) (lf 3391797) (lf 548869) (lf 548869)) (node (lf 10671579287) (lf 9150539907251877609496) (lf 10671579287) (lf 10671579287)) (node (lf 532533) (lf 9371954915616207143002) (lf 532533) (lf 532533)) (node (lf 195719848542276) (lf 6125012663782550487052) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1269899) (lf 3539315) (lf 1269899) (lf 1269899)) (node (lf 15369347237) (lf 8634085118581622439964) (lf 15369347237) (lf 15369347237)) (node (lf 11953940565910645915652) (lf 134702523645972) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1071986469458690218) (lf 6051225692985136201750) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1204243) (lf 1116987274916986924) (lf 1204243) (lf 1204243)) (node (lf 3020251173) (lf 9371981911925203976236) (lf 3020251173) (lf 3020251173)) (node (lf 14027448519) (lf 1103512763743715396) (lf 14027448519) (lf 14027448519)) (node (lf 1085498367650955440) (lf 909828290133966874) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1677910037) (lf 1035951066443415563) (lf 1677910037) (lf 1677910037)) (node (lf 1499315) (lf 8412697182392592056374) (lf 1499315) (lf 1499315)) (node (lf 1794139) (lf 6272640657369000624136) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 7674728336952530599984) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204363) (lf 3342663) (lf 1204363) (lf 1204363)) (node (lf 123708011454623) (lf 9150666008041444212760) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575599) (lf 9371981942711529554020) (lf 12953575599) (lf 12953575599)) (node (lf 65428391780423) (lf 8781415867995595816972) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 11611119757) (lf 85771235328007) (lf 11611119757) (lf 11611119757)) (node (lf 15503515811) (lf 8043591158634331406380) (lf 15503515811) (lf 15503515811)) (node (lf 581701) (lf 1103490771094913056) (lf 581701) (lf 581701)) (node (lf 69826572574827) (lf 828753600967917590) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 29138736029715) (lf 1053941278180196404) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719399) (lf 8486367063997741006900) (lf 3288719399) (lf 3288719399)) (node (lf 15101206673) (lf 6493884492663606050824) (lf 15101206673) (lf 15101206673)) (node (lf 1728691) (lf 127555698163744) (lf 1728691) (lf 1728691))) (node (node (lf 101715094446217) (lf 1144046255204073483) (lf 101715094446217) (lf 101715094446217)) (node (lf 1098979476296204436) (lf 8265096213702441074752) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 69825498701915) (lf 7674638242969750470664) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244301) (lf 8781587032269226901566) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630683653) (lf 3211615) (lf 4630683653) (lf 4630683653)) (node (lf 1335331) (lf 7822230220953321111580) (lf 1335331) (lf 1335331)) (node (lf 4362592305) (lf 1103469878763061256) (lf 4362592305) (lf 4362592305)) (node (lf 135805189808295) (lf 6272568606372032331796) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302667) (lf 1143997876691730443) (lf 1302667) (lf 1302667)) (node (lf 11879620745) (lf 7822284272944942678060) (lf 11879620745) (lf 11879620745)) (node (lf 15772278987) (lf 134702523793446) (lf 15772278987) (lf 15772278987)) (node (lf 140203907735759) (lf 7453376400973216923670) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 99516339658901) (lf 954868679756480519) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226791) (lf 8412724202890844700724) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 8781316786604770230280) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 1071984265669754916) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698111123) (lf 8633850929201975492632) (lf 14698111123) (lf 14698111123)) (node (lf 9076626847213796245654) (lf 9150611986836148224064) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967070879) (lf 1044943974328483848) (lf 14967070879) (lf 14967070879)) (node (lf 3211543) (lf 8781650092559614853200) (lf 3211543) (lf 3211543)))) (node (node (node (lf 581639) (lf 3441003) (lf 581639) (lf 581639)) (node (lf 29140078338083) (lf 9371765730346996776988) (lf 29140078338083) (lf 29140078338083)) (node (lf 97322144410151951708749891) (lf 1103469879031496716) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1117024664621465828) (lf 7674566191972782178324) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 3288473609) (lf 810742499986800684) (lf 3288473609) (lf 3288473609)) (node (lf 10994466657705893576714) (lf 9371900847131911159852) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114362766885004) (lf 1103512762401538096) (lf 114362766885004) (lf 114362766885004)) (node (lf 62129856716849) (lf 828753601236353050) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 30238650343447) (lf 1026937269984591883) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879686289) (lf 9371999930721760002100) (lf 11879686289) (lf 11879686289)) (node (lf 135254830104774) (lf 6272586614173472079880) (lf 135254830104774) (lf 135254830104774)) (node (lf 69826438225983) (lf 7453367402570055188518) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 87971467526284) (lf 8264961083723387158552) (lf 87971467526284) (lf 87971467526284)) (node (lf 16711622837) (lf 8486529211176512684116) (lf 16711622837) (lf 16711622837)) (node (lf 15101198496) (lf 7231790286609372577804) (lf 15101198496) (lf 15101198496)) (lf 3162407)))) (node (node (node (node (lf 548875) (lf 3522871) (lf 548875) (lf 548875)) (node (lf 14966579351) (lf 8412724187497681911832) (lf 14966579351) (lf 14966579351)) (node (lf 434205) (lf 8855491117547673960538) (lf 434205) (lf 434205)) (node (lf 195719848296484) (lf 7305604284502109274124) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 80999653353768227677749252) (lf 3424633) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 99517413499013) (lf 8855473069064303984668) (lf 99517413499013) (lf 99517413499013)) (node (lf 15369674949) (lf 134705744871444) (lf 15369674949) (lf 15369674949)) (node (lf 16175177963) (lf 7305604289999667413014) (lf 16175177963) (lf 16175177963))) (node (node (lf 5570256915) (lf 864790093561856052) (lf 5570256915) (lf 5570256915)) (node (lf 3020201997) (lf 9372062976718496792620) (lf 3020201997) (lf 3020201997)) (node (lf 14966972619) (lf 134705745281094) (lf 14966972619) (lf 14966972619)) (node (lf 811091) (lf 7674737332057157451802) (lf 811091) (lf 811091))) (node (node (lf 18143619751945) (lf 1053967664244621323) (lf 18143619751945) (lf 18143619751945)) (node (lf 1466515) (lf 9371927874227233570870) (lf 1466515) (lf 1466515)) (node (lf 1558297154224275482) (lf 7305658325498614562824) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3318163) (lf 7674755358550294872112) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 3342667) (lf 1597587) (lf 1597587)) (node (lf 123705863938193) (lf 6715389547731715719196) (lf 123705863938193) (lf 123705863938193)) (node (lf 140200686117047) (lf 9372063007504822370404) (lf 140200686117047) (lf 140200686117047)) (node (lf 128108608643271) (lf 909828289194442764) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 647185) (lf 774702707851493400) (lf 647185) (lf 647185)) (node (lf 8486322024707295297670) (lf 8633886968994110799916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 581641) (lf 1103512761327796256) (lf 581641) (lf 581641)) (node (lf 61030076833839) (lf 6494019608349008805910) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 46732801155093) (lf 1116991672963498036) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243499) (lf 9371810779537410097204) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 8190984947447971807240) (lf 1728595) (lf 1728595)) (node (lf 2007253) (lf 8191237162221244547104) (lf 2007253) (lf 2007253))) (node (node (lf 828746454143238280) (lf 6715317487938654404632) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 65424633159703) (lf 8855392024062220468288) (lf 65424633159703) (lf 65424633159703)) (node (lf 12913288357382577569822) (lf 936849886690279432) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162383) (lf 8191246189211708604484) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074084997) (lf 3490145) (lf 11074084997) (lf 11074084997)) (node (lf 2886000675) (lf 8633886960198017777692) (lf 2886000675) (lf 2886000675)) (node (lf 106115691323553) (lf 1103478674856214536) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076843046387410583718) (lf 7453160227091591118868) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1433735) (lf 810733704162213916) (lf 1433735) (lf 1433735)) (node (lf 15637717129) (lf 8486367059599694495788) (lf 15637717129) (lf 15637717129)) (node (lf 129207314768067) (lf 1103492970520854566) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411994799) (lf 8781559988681230073878) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 117110136316053) (lf 1026926274868150283) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450033) (lf 9150593965840568942644) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 6272568599774962565128) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023655) (lf 7674638259462424887334) (lf 2023655) (lf 2023655))) (node (node (lf 18143888236557) (lf 6715425574329711493144) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416639157) (lf 9371981922920320254016) (lf 12416639157) (lf 12416639157)) (node (lf 9371954918371161129118) (lf 1044949471886704648) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3326231))) (node (node (node (lf 1630343) (lf 3285391) (lf 1630343) (lf 1630343)) (node (lf 10773132750418740527108) (lf 8412580074508629049372) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15235326147) (lf 1103478675124649996) (lf 15235326147) (lf 15235326147)) (node (lf 1630363545429098570) (lf 7674611227969055965204) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 5436219409) (lf 864785690750451723) (lf 5436219409) (lf 5436219409)) (node (lf 11745468587) (lf 9371927868729675431980) (lf 11745468587) (lf 11745468587)) (node (lf 1695823) (lf 134703731900490) (lf 1695823) (lf 1695823)) (node (lf 202317723467824) (lf 7674593216869081333786) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10256632915856673923078) (lf 1080980466318344203) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 132503030833297) (lf 8043645207327418089526) (lf 132503030833297) (lf 132503030833297)) (node (lf 135254830006422) (lf 7453178234893030866952) (lf 135254830006422) (lf 135254830006422)) (node (lf 1720444884026638398) (lf 7674755353052736733222) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 4228128799) (lf 8265006119719660945432) (lf 4228128799) (lf 4228128799)) (node (lf 136902151184537) (lf 9150621005030519259220) (lf 136902151184537) (lf 136902151184537)) (node (lf 7181492323) (lf 8191020978444014092300) (lf 7181492323) (lf 7181492323)) (lf 3309863)))) (node (node (node (node (lf 1106053) (lf 3457347) (lf 1106053) (lf 1106053)) (node (lf 53330676293661) (lf 9150593950447406153752) (lf 53330676293661) (lf 53330676293661)) (node (lf 69823350956079) (lf 9372063002007264231514) (lf 69823350956079) (lf 69823350956079)) (node (lf 128108474179749) (lf 828750301761896460) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9887652997285959254020) (lf 3219847) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8412526040113556504708) (lf 9150638988642703196188) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276495052932) (lf 1103490770423824406) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175177957) (lf 7305631311597431685142) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161191059) (lf 981883680853491723) (lf 14161191059) (lf 14161191059)) (node (lf 97318390243469) (lf 8412535051706494795828) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 1103503968455868496) (lf 16040845519) (lf 16040845519)) (node (lf 2007267) (lf 1044949473094664218) (lf 2007267) (lf 2007267))) (node (node (lf 88520954929301) (lf 1053968763756265483) (lf 88520954929301) (lf 88520954929301)) (node (lf 1387137825643986964) (lf 9150611981338590085174) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245066907) (lf 7231889363602151653384) (lf 122610245066907) (lf 122610245066907)) (node (lf 3547567) (lf 936857586492899398) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3375445) (lf 872488965) (lf 872488965)) (node (lf 123708011454617) (lf 8412490002516081475612) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819292319) (lf 9150666050922397696102) (lf 12819292319) (lf 12819292319)) (node (lf 135805324288199) (lf 7674737324360576057356) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 647199) (lf 954846693215076376) (lf 647199) (lf 647199)) (node (lf 15637733541) (lf 7084369473998944649260) (lf 15637733541) (lf 15637733541)) (node (lf 663561) (lf 134702523777060) (lf 663561) (lf 663561)) (node (lf 110621361574202983892762670) (lf 7674638250666331865110) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 83418980840614172431630340) (lf 981884780365135883) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7449600047) (lf 8634031088580233429044) (lf 7449600047) (lf 7449600047)) (node (lf 14698586323) (lf 6124985639985762959368) (lf 14698586323) (lf 14698586323)) (node (lf 8121147495) (lf 1071984265401319456) (lf 8121147495) (lf 8121147495))) (node (node (lf 85232590831888008332066826) (lf 8633778871607937433624) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015777091751) (lf 8634058116775067467840) (lf 105015777091751) (lf 105015777091751)) (node (lf 123710025195679) (lf 7453367386077380771848) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293455) (lf 1044949475913236548) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221601413) (lf 3424613) (lf 13221601413) (lf 13221601413)) (node (lf 15235063971) (lf 7084369465202851627036) (lf 15235063971) (lf 15235063971)) (node (lf 106115624272032) (lf 1103490769484300296) (lf 106115624272032) (lf 106115624272032)) (node (lf 136904835916005) (lf 6272586620770541846548) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1695919) (lf 981870486713761803) (lf 1695919) (lf 1695919)) (node (lf 15637880969) (lf 9371810775139363586092) (lf 15637880969) (lf 15637880969)) (node (lf 14027415693) (lf 134702523826218) (lf 14027415693) (lf 14027415693)) (node (lf 140203773452463) (lf 7305631313796454940698) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117110136283269) (lf 1080969471201902603) (lf 117110136283269) (lf 117110136283269)) (node (lf 11216124835161333678096) (lf 9150611980239078457396) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 134154714382484) (lf 7305586267904576503816) (lf 134154714382484) (lf 134154714382484)) (node (lf 25233924214) (lf 891813892429758502) (lf 25233924214) (lf 25233924214))) (node (node (lf 88521223397525) (lf 8412526029114077249560) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115288719513) (lf 9372062987713613070400) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332689952801) (lf 5682263784414951669772) (lf 53332689952801) (lf 53332689952801)) (lf 3277083))) (node (node (node (lf 10268844169) (lf 3441009) (lf 10268844169) (lf 10268844169)) (node (lf 11611185315) (lf 9150449837458353291292) (lf 11611185315) (lf 11611185315)) (node (lf 14161633475) (lf 1103492968776024076) (lf 14161633475) (lf 14161633475)) (node (lf 13355938164155175485482) (lf 7674737328758622568468) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 14026940557) (lf 1008900883591462956) (lf 14026940557) (lf 14026940557)) (node (lf 11745452195) (lf 9150593961442522431532) (lf 11745452195) (lf 11745452195)) (node (lf 7449747535) (lf 1103489673596534846) (lf 7449747535) (lf 7449747535)) (node (lf 132507192074417) (lf 7674611231267590848538) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10671562903) (lf 1008926172627337306) (lf 10671562903) (lf 10671562903)) (node (lf 132504104607889) (lf 8855301946572114755638) (lf 132504104607889) (lf 132504104607889)) (node (lf 6510256153) (lf 7231844327605877866504) (lf 6510256153) (lf 6510256153)) (node (lf 140203773386943) (lf 7674638261661448142890) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6375596059) (lf 9150449835259330035736) (lf 6375596059) (lf 6375596059)) (node (lf 12819259547) (lf 9371999948313946046548) (lf 12819259547) (lf 12819259547)) (node (lf 15369789603) (lf 6124994649384040972300) (lf 15369789603) (lf 15369789603)) (lf 3244331)))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 1597573) (lf 1597573)) (node (lf 106113677910173) (lf 8855473066865280729112) (lf 106113677910173) (lf 106113677910173)) (node (lf 11732696719620923834398) (lf 9372063005305799114848) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 9003074083391570215076) (lf 7674593209172499939340) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11611021453) (lf 3408255) (lf 11611021453) (lf 11611021453)) (node (lf 10847144907794593103878) (lf 9372062967922403770396) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15503777987) (lf 1103492969715548186) (lf 15503777987) (lf 15503777987)) (node (lf 15906676909) (lf 7453223278585886048278) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013756563) (lf 1026919680415924276) (lf 12013756563) (lf 12013756563)) (node (lf 1062944631225090188) (lf 7822284277342989189172) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101206735) (lf 5460866824533992112136) (lf 15101206735) (lf 15101206735)) (node (lf 2023635) (lf 7305658338692754096160) (lf 2023635) (lf 2023635))) (node (node (lf 101715631349911) (lf 1144040757645852683) (lf 101715631349911) (lf 101715631349911)) (node (lf 1098979476296319140) (lf 9371999931821271629878) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122060489244826) (lf 8781415865796572561416) (lf 122060489244826) (lf 122060489244826)) (node (lf 3260681) (lf 130857454469230) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409392645) (lf 3440987) (lf 1409392645) (lf 1409392645)) (node (lf 8265006124671624773784) (lf 9150359765465805717532) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 140200551833775) (lf 9372063014101892137072) (lf 140200551833775) (lf 140200551833775)) (node (lf 127008828350631) (lf 1071984264059142156) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187975) (lf 1035911486239457304) (lf 1187975) (lf 1187975)) (node (lf 12416508041) (lf 8412535047308448284716) (lf 12416508041) (lf 12416508041)) (node (lf 12175328519691862294538) (lf 1103496268921569316) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 132507192090799) (lf 7305793441184017317910) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516339626131) (lf 1080963975187660854) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040468655) (lf 8265123228703135580212) (lf 16040468655) (lf 16040468655)) (node (lf 1728707) (lf 7305577260705321746440) (lf 1728707) (lf 1728707)) (node (lf 7986798647) (lf 7305703376888051138596) (lf 7986798647) (lf 7986798647))) (node (node (lf 120407194837147) (lf 7084324427007554584600) (lf 120407194837147) (lf 120407194837147)) (node (lf 135802505322647) (lf 8634085138372831739968) (lf 135802505322647) (lf 135802505322647)) (node (lf 140202833862863) (lf 8781532959386884407304) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227925) (lf 1044949476047454278) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1105927) (lf 3424615) (lf 1105927) (lf 1105927)) (node (lf 12013887651) (lf 8412535038512355262492) (lf 12013887651) (lf 12013887651)) (node (lf 4765294659) (lf 134705744773128) (lf 4765294659) (lf 4765294659)) (node (lf 16712016103) (lf 7305604288900155785236) (lf 16712016103) (lf 16712016103))) (node (node (lf 2214731789) (lf 1035913683047514123) (lf 2214731789) (lf 2214731789)) (node (lf 1044936279761125512) (lf 8486457131592242069548) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 14027366541) (lf 1103490772168654896) (lf 14027366541) (lf 14027366541)) (node (lf 9372026984762365821102) (lf 7305649328194964455450) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7822230218758660702340) (lf 1008922871206674439) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953460911) (lf 9150620987438333214772) (lf 12953460911) (lf 12953460911)) (node (lf 16577716423) (lf 1044917586049024008) (lf 16577716423) (lf 16577716423)) (node (lf 136905574121656) (lf 127555698212902) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 720662262378037388) (lf 9150395792063801491480) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953526453) (lf 8634085149367948017748) (lf 12953526453) (lf 12953526453)) (node (lf 15101313232) (lf 6272559594774731063308) (lf 15101313232) (lf 15101313232)) (lf 3244321))) (node (node (node (lf 221195) (lf 3359091) (lf 221195) (lf 221195)) (node (lf 125905692565667) (lf 8855392004271011168284) (lf 125905692565667) (lf 125905692565667)) (node (lf 5704818755) (lf 1103512759985618956) (lf 5704818755) (lf 5704818755)) (node (lf 131407411962027) (lf 8781559987581718446100) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 11879587985) (lf 1035922481624170540) (lf 11879587985) (lf 11879587985)) (node (lf 1417261) (lf 9150611975841031946284) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 1103490773510832196) (lf 6375989319) (lf 6375989319)) (node (lf 132506789224625) (lf 7453277323980437848090) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 6715326495144419672198) (lf 1080983764853276683) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282405043) (lf 8265096208204882935862) (lf 12282405043) (lf 12282405043)) (node (lf 991329) (lf 7231862342004387381256) (lf 991329) (lf 991329)) (node (lf 140203706269886) (lf 7674737340853250474026) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10805829787) (lf 8412670144302153367576) (lf 10805829787) (lf 10805829787)) (node (lf 12752142490) (lf 8486511200076538052698) (lf 12752142490) (lf 12752142490)) (node (lf 15772442819) (lf 7453160222693544607756) (lf 15772442819) (lf 15772442819)) (lf 3178801))))))
set_option maxRecDepth 524288 in
private def p31001 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cbc2a845558e5e15521d0c73107410e9e39883a6873f1cc41cf475d8e561d723adc72b0eb53f560438fd48393021c0e450cb8336432a32dc7430cb5404e39890129f9701b47e5511b869642da88cc69d0ec5445e0ca821aa0e701ac100819f02fd065e100806b032e41ca88ac07f021607340da51138bfe00ca3e4c0e70f9144462708762a11b03cc82dc0851fbe02a2418c6a106351fd619480eb08920d4a3d7d08d0fe9012e025806920b502ee05d84f50bae1ebc44a87db106208741a8851ca21f008401784a2a21b0404296510ba10e2042884c5cf220f14f42d150c58d2a0c723ebd0c50fad204e4258812905f205441751058f461f4644a87d0a18701f4070830d0082023a3f7c01521861fba881c087041643e2880c02f0036125a87fc20101b143f60288fe8853f019414f407980d201e205dc0ef09ea02ea3dac7b501751d9e00a8767011d43ee081850701b143e608190f78a1203623b3c7670f4d42868508092a1eb0d7c06c50f386c203623e0c86f0f8143c60408788a1df0f6c1e1485d91022172842d0850175418e1969062a1db040c87450eb903e20ae44b882aa1d3022419c80d886df0dbc06c44d181161342873c06d06760362872c26f080e0d4a871c3ad20e1437686e84d0a1c300dc04950df8f3a1fda86ec02501b11ee63dc80ba8ecf22243c344238ece108a86dc061031205aa832c7af01752266832829e910322644408712a1af018486b50d98f3a200a86bc03b00e543560c480e5064e41c2869c0612101424e2248356a0e30184849884b0fde0a74008800520e1424e03087a10f9a424a842d08505414346030818902dd433e84387d48ff7212c3fd50cd867e1b8a865c1112165209e40a8826a143428405d47b18f6202ea83cc0bb20f206d2864c33f0e01431e3ce87a685cf020417350c590de1fe2855c7fb10961eaa18bc08501ea0c5c85547918f2220d2861c84b0f19430639a8756a17f227c41ec8991079223e448888e8f6f1edc05d4839913220e285ec65d0e1142ee15883c2a17308c422c50538a4a1c1244dc89d1136414a85bc50b01b142d628b85cea13b03c484e50b380d608341dc817e8fe722543f947eb91121faa857c7df0f3b22243ce47c980ca42ba3c4c0630f111ece23584ec8f1302ec3d987890f9205c2858c7f5211a0d52857c03900e51e9644b87a4a0bf417c1aa50ad9fae214a835c71320d6214a855c055015142a63f490a7912e1fd2842d0850fd54296118845aa12f019484b50a383d6073c05d809121431ebc44a87a2a13f03841868354a13b021402580a895271a9c549479181761e443dc509b8f6602ea410c889104142663f7884b1049425e127829ea12b118c24e501d809a4072849c073000605a2848c08f06a6423e3d2908d912e2002845c08b2113141406c4805900a02ea843c8890f91421644487b2900b1ed480c81688f1f1e3c40247c5912a1f12841c063007603940c4908180e6417605d905d0f3141fe43787d6a0db409c1a947e7a0da1f9a83ec1f302d141ee44a87e68fa7225c3e950798fa6225c3d850778fb6086a83ac0bb0f661e243e4816aa0e704440bf47cb8f9621bc3f6507182d201cc837c7c520db22543cc47bd912e1ef2835c89d10fd4036045900ca0d31e3c3f75067913e219644c8864a0cb1fbc05d878f0f6d418e127829ca0c30d4c82fc0bb0ffe417644a87ae90f30b2422d47958f2a21e282dc0f100f1416614590289fb31cd47ec480f8d821dea3cbc797101d0976397875a84b7096c12e8728a0af05e41e35055813a13b2829c7350ed9201e44c8806a0a31cc41bf83a0a09f1d1c39583d90eb5196e395865aa09b095401950498e5614d4824504b8e7a1db21f4c14707d141260aa85529013227440443e98e560e041f483a0a08f1cbc29a81490aa541163978381029e0e82821c72b07da1d6a41dc7410ef520de41b889d1075203641d889d1115196e32d87588f271e4c40683b29107163c389883f1122220a820c3ff08020e3417e436386ee0d8c06c503f805a00bc301503d813a08bc0f1503b84c20d1417e5039845a02740f1503786820bf281ac7690dd2226c44e8872a0670ffc20190318112094c1a182fca05f10ac1ff502d8ac21564091502b8116143423884d0a0531cc41ef839ea04f1f9c44a87fea04b030406285cf0e9615b2811c0c501aa08f2810c4ab1b8d407e037874f0945407603480f9034601e280dc823203321bc3e550178946405631786370e51404e1c0839ea0230224201500f81960344019425584aa095c394500d8a1e1342805c0f90402067411d50098e021c2419f90078a2e0362802c71d0e4615aa801c7430eb94006278851c9fff03e4100819d0479211644a8844848b04440ad423f848a030411f475f8e561d7a7fec72b0e821d6a7fdc5dd1ff31424296456f867e1b822b4c56f0e3e15a27fbc731051618827fac56b0ad21d3c7f9c5071fe301bc23484a29fdf141c2964fed840a177428485ce9fd701a428384a29fd301a407e807885030a5414080329fcf1c643b14fe58eae18247f1c88d10ab226442a4fe18e323f7e35087629fbb1c9c38f83db055a0f1a7edc7270e3e081c10483c49fb31d5c3b5888b1faf227444d4fd5824207227e9c40b08222b4a7e8ca75081228f27e7c5390a7600ca7e6c3510ddd3f2e12c8341055d) (ReplayFast.packedGroup 6 0x1a4c4cb86a723ee218c43288a310ea1da42d286e923f314642ef51f78d4e19ca8fac5f30d0947ce38d8762a3e308c422b51ef899a16728f6c75302f215aa8f5c5f7006516462d38590a3d31a543b151e786e6116a88cc72d223147960e1859ea3c7054c2aa51e18bee17d401951df81060204339436f86ba0dba8eec7150ec5476e36480d8a3b308bc11080d8a39f05541d251c986961b724c6c74b0ef925ee17a868691bf472403f8083239e265c3b187310e5e1c6c396892112d2263420784072396237c4a8886b205e210c0e191bd12f5473e8e491cf0ec61cc438d8921081a23f48ebc2f507f9473e3b187311242101c8e751d587020ff28e9c36d0e0947268e489998d3226628e8c25305f9473e2158950a39b0f7c80951cb810602048e051c98dca1d2c350869311fa1024206895112420e04215877d0ef60ff41a285170db9471e4478866a38b0d9422a51c38a1214ac06c51c18bda19d28dfc1550aa546f62988592a3770194412882120d2426c006829ea373021407980d8a36f40e406c808503c5217642e862c8f671ecc2685171820245c28dac0e901ba039c71550f7840a040487b501b80c6222480d8170a367074c047441d8f6e204c20e4f85895e12d47c24e3d9c7a18a471a51b1810e16fc2da80d9004207228d7c5c3235b14f42ce51ab8d4213aa8d4c5971fa94576047915d0435469e0fc83ad02d14536196824f2299428e073832d049e428a7b3c4b7096a3d9a8d2c53d0b6216728adc69122b544863d290a7224144ae180824b2255468e37c852ca227180488951a18c761904394519f8e5e1d8a8cec193031a393a8cdc33d06f146662dd85dea32f11d42398728a32b02041979078a3270eb408490630f9605a28c8c5070945463e29a8550a28b080c8a2518d8d8e1de28c5c3950265462603780d8a30f092486b87e7053946161bf839ea30701ac10680d8a3031d2c2dd877ca2ff083c0bf517d833e08ea8b7c33f22dd45ee349868aa2f31a3c8bbc6bb0d1143fe03590fe8dfb1bf43b1517581ba45ce01b8072a2e31774120516fa2d20de28b6c42901b145ae19e821121f145a634c8762a2cf084480351658dc21b7c2fc868aa2c71af406c511b841a01ac88d51618c46128a8afc21b012245763d287dca2a73dbc24b48178a2e454a233c467102d401e1a59006a2b717cc34551598f7e1e9a8abc68f0d15455637d852ca15f42bc10d51538eee4522850c309214142561829094a2a301cc3cc87c5225d453e2ec821a8f1705ac80c878a8df71bec3b150fba1f61e628a6c7c90f321fcc8a3514b8e561d8a83bc86920ed45261a586e0a27b152c09a5125a27a1eea73ec4ef1cf613d427b8e7d1cfe0844892514786060ba23e0c1350f821e2a8a2c1dd034a08ea8a1c0e70f9201cc01b8deaa1470c1401b90a28faf06d43eb82ec86330c643b1514184aa0a5a89fc5151fe144f63e2816aa277138c3b150d581ce0c9418090d4a2731cc439583f2a26f013c03c426f849e0c94180804505d21fdc3f2826ea26b1d2c3bc5133841a44c6088817ea25f07cc086816aa25b17ac7f2512b864a42c417451298d261d8a893c7770696110a892c34b01b109be1ca826ea247185c24b5121811e0014174511f8f3a01ca87dc7c510fd438630b90db88d2125a86ac24b0076428e17490df00e54286020824b212b023c849d0ab05d14246843816a88df11bc019508da0de01ca7b7c46f08da1ca27b3cf6709be3dba842d0b30236100a841c74b0b761de280bc0e100820c3480b500b81c20c9c0208249061a0a743f4907b0f4a1ffc04783530396111480550658fda40640b8502180a6077484643c98ea60f2a1e0c3c10e420f2205dc0ef0175405e03e9090a02301f4850489980ca22627e9c06521093f4606f90a2913b01bc80b4897809a01e244ac1ed210522461949092911313ec84a4887810e4042442c06f21f521fe0f690da90f707b486a487180fa4382437c4b7204101ce0308072836b01fc0da429d80ca0a72049c07d0125025e03e809685d3020417441b780fe06da0ddc07f0375023e03e808e897b020c25e449d80ce1272151c06505450a8603282a082e3018c0b8416b80c605aa0b6c06302d905be031816e82d3018c0b444bb810612ea25fc083097d024603e8090812b01f404a42ed81020bb2260c08309810bae04082ea837301fc0dc486d9fa63f4242fc89110bd215e44888568f0f22243c347e591121f923dfc8890f7d21a644a90648f0722543c14851912a21b2414c8951051213e428884e90872144421446790f6119a431c87b10d1218643d886090b321ec42c478d913a1e3242dc89d10c5213644e885a902b20544264835902a20d2425c84b10e1212643788488fc321bc3f04785912e1e1240dc89710351f8e44b87e28e27221c3894817910a1c4a3c6c87f0e25119e40b8466802b1e3400a478b8f1600523c3c78700291e163c280148f071e0c00a511d83ea0cbc20e506380ca418a83ec10d00c641f288ac1eb222909763a2825ca077022481d5037811240da801c72b20053fbe07e8fee9ff704047fd461b8e5a186a1d1c73107450e9639883a4855f01b415742fd81120bf23acc72b0eb1154e3978552894701bc251417f80d605fa054c0850151186639686188c431cb4310461d8e5a187230fc72d0c3d155e39785568aa3)) (q (ReplayFast.packedGroup 6 0xb9c18084b71dc1380e25a8ef49bef3b8c7788eed1db219b486a47c19ad212d477d446780c634d46b78d671aca35ac0848083049e011c2a584610f810ebe1d784b51cb90ebe084803908ce1f243cd87bd075e44f477a43af8212119c3e487990072018c040824f229a0ebc3c18f1508c23c2a233c4b51dd10ebe04080390212018c335866d1dda1f241d7824f0f321e6c3c187bd026a152c2a484669b4f38247058dd71a46385470390b122991c4e1d48203224e1c9422180d90b760fd41c083f70116090434681cb0e262556084810d1bad1c4e04590911c1238544aa8e10821f0ea4101844d0e4e1c840cf856b224e1ad42b6806f0a260694392810f04de1c4c7018dfb067a03641fa83811b4d1c4e3908727033e15b4037856b0a2606a410191b9067a354438980e91d6e1e5e38d911084ab015438d87270e4209540428203071e37e2389c19f03521c84393856d00de080c2b5851323720cf46a8803906863abc1a38ea5064606041fb8e8d0c4b042c1d9c081049e0194039879920f61e0c84b845d22c109be1018e491baa0cf48dc410f8752080c22687270e42067c2b591270d6a15b40378513034a06a40c0871b06f6104c6fb8323068e0d0c1378e451baa391c6998e5501ce0fdc720810f07661d8a087c073021e1e6a1d9c03d09c6392a087c081049e0194039879920f6425c311873f0c4a0ecc4058881021e1e1422e84a284df0ea435a826e88cb00e403087c9049e1e643cd87f320f61ef484b873f07661e5c8a380810cd217bc8158e130cda3a54389810b08ca1e0a709ce910e26042c2a4813484df067c39387210ad6080c226912704dd37de101844d224e1c941fa83811c2509be1c6838f07ee0e041fa87210e4e067c2b6806f0ad6144c0d281a903021c9422682031c2603241918347087637dc1378d4f1d163a8c0858dff0f9209042e787990396161c3e881b89bff177425b8eb084df1c9c390856b0ada37e40c08dff04dd37e603785130e3600cc23891090456416a137c7210e4e15b42b585130e4a015473d87f70f3a37e488485dd1cfe35341378d4a9bf337e426d86869cff1f2425b8eaa9cf70bb4914824f1d3537fe39087270ada15ac28981810e3619a46fc9109045617743b185530102138c3508699015200d402a8dff0cda35847568e951d8a01843e4824f02161184738c7850f3537fe7678e9f1d9a3b0418086e70a962b8a6fcc06f08e240ac01985b1014609026fbcd211c0637e46fb87c9049e1e643f982ed0cd219b46ff902b1cdf16c472bc1e50481384e2268203237203647018da79bf2022c3468dff12ab19b44aa8407124d1ad63938721033e15ac2b681a5035206042268203075202f406180db020203cc07f84430eca17143bb83f507ee0e3c1c68da71c26395c6ea8df91a4238047018325220a1b9c27b879910a21ad4334866d205637fa72bc06f1cae00fc7378eb11ab63a4c192830503a2023c25a87a31d861fcc234923d006601747504e6f9cde12dc6a74e6f807e0c941828e6f05d61fdc3fd879d0f5601cc04781d11a9139be1828669205639bc6b0866d1ab139be01f8e6180e61e6c3d288709caf394425b8d329c27384c713807d1cae39bc7308e83064a0c140f9810d02d641d43e384fd214e3c5c73d4e5780fa39fc72b8e7103e604341958e229cff01f419283051cfe12dc69a4e7f83e604340b590750f8e13dc27890a71cfe3c5e17586692055389e6ef8df31bae37b4040832503e60434711c4f720e9384e0848f171c26389c7118e09065613dc03f81f320e9384e0848081064a384c0f9816b20ea40643cf91051a5a13dc6985105807201ca709c3251a46384c70a803900e61b9c27b879910a21ad4858c6690cda40ac7084f179e2e44149208d671ae60c9418286e72162490e91e82e71ac6093c1598d64a0eb018c83a5105807e04246ce91051ae13c5e25b8f16a20b07440f98305036a44140474f17a4823c6477b8f1706560c1412787c921bf437c1734f179dde0b0478b523b860a41e612782e69b4f48ec9218d691a4e369c6a88dab1b2a01fc0e8810b03e6018c27b833120f1490e25b8e2b1d6e3c04920c10903a242460f990910faa06d291fc05d006548f6125830905cd48ee69d84b71ce548e622681a9070248de1f9874505ae1d6291ac5fb24671d443945231818a030c3bb86dea45f0dac350922d813e0c723d7c32506a61ebc173522b8d3a187a914c32504960c041745227861a024c847835491fb143447e43d38e8e0f4c3ad47718d5617bc7eb885b0ee24896338841324470b941fe52219086229442088630d4e19bc3858768a43f10941c383fca43b029c0f3521ba436116a906c2372419486e8b585e6a43317ac3045217828e0e8290ac283073d484e0a383e50741058e29e859e82bb058c00d815ca4231a9c3b5499b8686110a4a8c5370aa12486395916891fb11c425148df91fa237c4cd8409081a254449083e3241f1d143ad520d8bce178422d916b08ad48163958fde91fb23f43509204a417215c43352098d2e1c22903c7250c3d481646f914b1335480e29b8552a4030e0420151ff8e5a1d8a8fec381074947ee3a98570933f14d42a94999891e187a4b4c75302f20f1246fc8df0ec61cbc2bc896891bf237c4cc49978e621d8a4c3c2f50805237e2bf898711be267c39a80830102) (ReplayFast.packedGroup 6 0x6e42468d231a9203cc8a2823b048634d40e587630ad615b43ac84e3030e449c2d882c11bf2119a389c20301fe0cf412184430b7615aa312c0c30485123603f92390e4a1c84393844d04060fd41c0838f091a090c11f80db020203cc0e58d211a4e3494696806303e606d4192907f0f6a13d427b8d2f224e34c2246c44d07e6080c2b587590ada144c89385bb0b62177432f8df90886128c061801f08ba11a411d85510396057c2468d5b09623552246c10d212206d43ec882f030e34e46a38d411a8613dc240c66d097906e608787250e421c9c22682030752023424081b303720fd41c0908507e615ac3ac856d0a26449c2d885dd0cbe37e4251846909cd06e61d4810f090248e43908727089a080c121823f017a02fc06d80ff03960fd41c0838f071a41cc2468625037235446d081b5008641fc35ac7a9012106e606d8305064a02540dc82e7247a1e8c12787d1036a352c1598d4c8c4b02f405f80db03961234312803500ba02443d187f30fa206d46a88d4b064a48f20dac1f3021a06d2312c0bd017e00cc234856c891b353c6ca81f3021a06d483f87a9012a024417f830d006a00fc0218d7d00660a5c69c8d97091a057a0dcc0db017e02f43fc87fb20fe1eac04780350006010c01981b9036a161c0f981f71aaa35742349024890348e4240844d0406090c11f80db01fe072c1fa83f71ace35a41828325012a42ac92144818e421c9c226820307ea0e041fb8d67210a0fcc2b58759224e177416982cd1ae635c46b48d630662038c3738041244d043e39287210e4e113410183a9035206940cf856b0ada144c03786b5224e0fdc701810f011a1c4c6fc84810c4a35bc69a8d671ae600fc198866d1b0a0d1c19e8d651ad2093c07083052126024a312c181035206940cf87270e4215ac2b686b50752080c226912707ee043c04687130e4a144c0378e031bf2120469982030a2601bc70183a9089a449c31292411a81189692081f3021a05ac3e3882b214e34e46a383310cda13f43124d338406144c0378e031ab234cc6b08d4f1a9200fc08581d1066219b427e87971ab63fb43b28d830122025c07083091aa20b146a54d838f4e1e8c3df8851026a1adc2a586231fe635523cbc4fd0cda0cc407180910f461fcc4148625897a004c1764481896e080c35a844d0e4e1c840cf856b075215b41fb810f034a023438984810f2e360c06e80370752080c22691270a2601bc701819f034a06041bd841306460d1c19e8d911c923a943128eae9b2306046e88d9122e137467288eb11d5607442324d9181ba00dc0c081cb1b22366e88f87a69b23037401b808f060a095475847978e4a1c84393819f0ada080c226856b224e144c0378e03034a0fdc04687131bf2060425b8796890312dc2404d85889a06943938721033e15ac10183f71b07110c2dd8e5689030ea40c081a50e4e1c840cf856b0ada1ad408784810e4a080c22691270a2601bc70183f7011a1c4c6fc87978f2e080c893824122e216ec7898ef71e32110c3368347067a3bbc8518f008f2f02340d281e48e27080c7374481806e03748a8425581ba00dc8b881cb0121043e10187210e4e067c2b6856b0a2601bc35a8e03075211341fb9127034a06a40c0810f090201fc0f9810d02d61f1c3e9871323720c8c0dd85871b0609546cd8d851b22039c83a84fd0f2e3a0a6c8c06f0406144c8dc833d0f2e39ca6c2c18100de080c28991b90646366c19e816b20321e7c3e690691b0a1f2470f8d91096a3e1a6cdc0e909e241d26c8c46900de080c28991b9067a0c8c70187971eee458484b4d85807201bc101851323720cf41a38323030205ac8438063224e36147a884fd213603a43cb8f4e9b0b05ac80c879f1b4d09566c187210e4e067c2b683a9040611342b5851300de1ad47018481021e07cc086818102d61f1c3e981bb0b0e06940d483f70e261c9410191270a2601bc7018df923720cf41a38323010a060408681f302d640643cf807f087609547f68d9101ce41d46c28e7c9b233d047c780e921ad36163e48f669b070ea4101844d0e4e1c840cf856b224e15b4289806f0d6a380c3928481021e07cc086818102d61f1c3e981bb0b0e37e40d281a907ee1c4c8dc833d068e0c8c85390871b0a36946cd8d91049e10ec17382550602360a6c2c06f0406144c8dc833d068e0c8c0f9807f00c6380c1d4844d224e06a46c28d891b2a36ac127866d05d9361603782030a2646e41918e03089a449c0d48e13213603bc70f8d9d1ba219b49148d85059a373a70fc06f0406144c8dc843b1fd9384e101912709fa13c43cb8dd09c0f011c89e4e0381120d0c06c4713830204340f9807f0e26072c8484df9a05637de34986869b4f039c03947138406449c12091710b76110c1918347067a1c4c71584b71a4d1c4e0b590190f3e1c4c6988d2d01de388a389d1b51c4e1f2425b8e1e8903043c101844d0e4e1c840cf856b0d6a15b40378513034a06a40c08481068e46e4389448187ea0ea410183f7224e01bc2898181090239bc6d3833d0e2512061c6838f07ea080c1fb912700de144c38d808523720c8c19e843b04aa37e401a80570f8212046fb87628903018c69a8d671aca35ac6b181090102093c18082e70fee1f943c3848104e537de037851323720c8c0c080e709b644242ee8df700e61e643f98e03049e))) (q (q (ReplayFast.packedGroup 6 0x183c6988409090a2b7a698c485175534be5838409179d34b639b8d2d0eae223442a9219160210245e44d2d8e6e1d5c7ec888d0d52215490c8afd08122f12500ca011a4f2f342048b049a431d3c2fd864a9403348450086a918132f5450ec409161528067c98e851c7e3b4c6e98f81060a06144e5447b87e61f5c1c087310406104c2d285b10b76177422180c9019e0cf41a18707080606cc0eb81c1074a41cc132828904f20a0c14580330a7e11d42b6871d0e661d3c50e847b14022fbc5fe8bf515ca2ec45fc86ab1a4d28062c28a03140227fc2f78fe488f715e423d489b9136222a23dcc0908f630e461b8bcd160a1a9c693c3511f253026584877188122f4a23dcd210bde1dc4355876d10a6227c41e88650cde12e423d847d0c1a3024692c5310b1d348e3078a1f9fc61d5a50ec68d097228742bc8a1f1a432c3c512c40917ad287e3b6889f107a46f43cbc797177128765058585140244b44ff4a0b95ca27a62048bb088eb14fc2af84750e510ece03583b28cf7080c11d810f07e61f5c33d47f98a7a47923ebc535237d19ee10181b5021e0fcc1c0823b0e621d8c34c867a8fa317b4306467b84060d2c221874b0e621d8c89387d10d3e1a4414583790cf60e9437881d7203a1b542018fcb05b91f46101834b08861d2c3988763224e1a4c350916f0cf61bc4288850b0daa1f4420190331f960e9480e82dc8fa31cc40eb81d9074a139c02e91528de3380c06c8087080519ee035806d00de03442b886dd0e46193a0dac10f07e60e04101823b0e62090c16683a52196075c201834308861d2c2dd87790ec619ec0da86d50c66380c2b880231fc20bf20dac6f103691e5e2048aec8e27471c338448d8dd60ebe3ca8892836b1a74333410f840608ec3a287590eb60ebc0da87270e4a043c1c083f7071e4214169865f0ad615b447e8513224e1a34251801f08d215440af81e5011a1c4c24687970ecd12361fb9239091a35240c38d348ecf2c642038b748e27278c175c407139d06d61d787450406090c11d872b0ec61d6c20180870366075c0ec81c3038241cc389844301ae0d1c19e834b036a15b42b4852f0e4614fc2ee86530d2613443eb82eb0ece368c6a88d951b1236ac69d8da50c52061c3368a1c8ecf12bc25b8f8a85d7080c12185dd0b4a110c1a58347064608ec0e5841305d61fe43b389e90fa212bc7b447d18fa2450c12787990fe641ec1739097060a38f24f4c7d10cda12bc25b8fc08fa312bc25b8f7e8ecf1fe44f487d10ece367c6c38d9d1b321b9c3148699143d1d9e03180830cda34c46e48d931a8e038401f830508c6093c084876693d3372c2558dc08ff31e5c3fc8d41030e35623fcc7970fa2061c69c866d1a8d1f466a7866d1ac11e5e8ce8193031a391c3368e5485d71e5c17587d1006e00e43e0c18d1ba90bae3e081871a42353c01f82ea8f831f0469f8d1f1a72351c6a18d37000e13cc07083050c521274890881e8faf0b2c1d292368fa3064c0c687d08f2f289450589e9209642fc2c741b58e8a090c3ad90730f2e177c2ac81b48fa3375472382eb81c20c1404790ab05d51f0668f8d391a6e038412790948f2f090c3a287590bba15ac29f865f09451c4e21d85bb0ef2177c2b4850b23110ebe10182430e8a02241a184430b761de42ef911b075e0ece0378568875f1d1410182431c0616ec2b4826f8a2a1de20dcc10101e637b20dac7450e561ca42b6875908ea2272087c44d04060ea4209872706f61c84392810f07ea0e041fb838f07e641cc38981b9075e06d411d8243039615ac2b687590a26449c2dd85b10bba37e416682c10cbe110c2518323003e1174234855102be0794046826f0ff20eca356c30105cd0ece07385dd076639447238e551c86393c24cc6e708cb19b489543b380fe042c0c980390bba018473f8dff0f3211943c1824b1d3509be037849901d21fe4757826f1d4a00e408581930765126675b87c11ce506d603f8061089a1c9c390838107e60e3c839871307ea1c9410180c301b6040407984430fa212642b591270b76171411f81cb0f2e3adc7a78f911eee07cc08681b5065a093c3ea907f0f6a1f5c3f586ad212d1e5e3fc8eaf1bf63ae401b87971d6a37e42568eb28ff7162425d47d18e420b043ac4499889a080c061844301e6040406d90730fa216ec11f81cb096e1fe47558e011d620c9c24c47f9821a063484847c182161f023e8d0730ad51f060c2909088cf01640af43af83720ea422687270e42043c1c083f3071e41cc38983f707ea1c9410183af048608fc06180db020203cc0e584670ad5126601b8305049e023c85582e688cf110c89385c50ada1d646fc82cd058212642338e0b1dfe3bcc7728f031dba0cb433690a088cf119c19283271dc5119e3e08e091df23bdc76d803708cd1f063e880370f811f4670a8e111c0a19b40c690d48f830c1404787a70f3a063403944999bea3a547458e8d1d263a1c01b833108cf1b9c91343af83720ea422687270e42043c1c083f3071e41cc38983f707ea48e4392837b0406104c2b5856d0eb2144c89385bb0b620b0432f8df90886128c0618323003e11a411d85510396057c1d78e411d163a34744819308c90ebe24c84671cb206341d74467893206141d787c083730ea422687270e42043c1c083f3071e41cc38983f707ea48e4392871b0406) (ReplayFast.packedGroup 6 0xbf471984fd1efa00dc73a4d0d81ce01bc0368f3b1c3a00ec1868e608c2b01bc68684b5096e3ebc73b8fbc8317053c69e806f00d2062c6a98daf1b86371c2588db500d201bc62b86149b5f354c03484ab094e373c6d78db89137226c8604daf80d2316c30ac5e7034a36843b186990c2a37326d0c025002e39026a9c06f00d223166d684ab1b5d062e0a78dbb00de01b403580690bba062c6d68d8b0362354c2dd920f118a230439a90c10af2222c45a8fd70ca21da431488be9aff0c3482f4d7d80de01a46bccdc7094e36f2464c69b0ec5062e4718d3d029e36ec7578eb51c8e1774067806f00d601a40118d7f1aae35e46c08db5031607b40248dc705a6368c07587630d421a4c27082fd1a5635f4457915d07ca072c4644d7f8bba01ac03484a71aaa35dc6de81ed05a63684075876300d201b46c683271afe033c02f802309aa1a8434984e11b6e0bf469484f91afa01048084eb580de01a462b84a718a9391e03482cd18be0e747234eaf89ba39e66e287629cb7062c0f6821c9193239c20788c89afb0c141868d7c9b9b194472d86669b8b009400b872f0e5a125a6ddc06900de37142538dbb0956373462e8e7789ba1d8a73ac3052021399626a87629cbf009400b869d092d397679584ad1e59390624b869d1d5d23663a98e40829f238c72a8989029e15e44b0414f91c639544c48d3d0b0a22ec0a4814f11b2103c48c4e5980de01b472c8f6a9c9b12dc7a24d3f896e3efa69ecd3d00de01a469f8e4d096e39da726c06900de34f469f8e791d6e12d473a806900de34fc0358e4d031a17740d58e650b623ad426f8e5f03be39746f44eb791c639544c48579133e258269ec4af1a793ad606680210392137c0f34e838cb2125a72ec1cf115534f603484a71a8a34f40348c43133e3972471c5d11caa0344066806f00d615fc2b989710ad23a0c2e788e324053ac62f8861a9d5f008400b899702bd3ab603f8fd09d5720ac3f44ea58666438a471c57f0ae616044b888c1029e0524495840f11c519463a78e568c9b194438e864c9d4700dc8404ea19c9e1d8a74fc4af1f313a6e012801722453a36037806909563a3425b8dac9b37366c0484e7d83a639f2707ce0f1dae074470c4e0f83a607347074e5d9cba1d8a746c4b71d193a56037806b1d2e06147324e93a11a21fa748c7350ed13a362558e5500de01a42bf85730b0217644b888c11af206944cf4e8b8d42029c2764e8988c634b487584ba9d0f10ac3bd4e8588c612ea741c74b1cad39fe34c919e9cfb02448ac81349c930f747244e7b8e821d72739c6970c3139be2f586069cc70db422d4e5d804a005c30a849687b31d1c1ec875c8537435c3cc829b10d1396e3a28e569cb301bc0368069095612dc6c74e55a41e0fc43a28e591cae395272cc8bb1cae15cc45a4d7581a20334037806b1aea173a72bc06f00d614d42b64e558af616044b04e5387da483a6bac53d0ad9354e6ba806b00d2062c6a94d7580d235d2728d0650545393e06880bf0d3214b2725c0bf01a24552724c7470eb9391e3b1801700461a7435082969c8b06240c78e529c8710ac22c4e41870e0f2a71ed207073d38ae837816e9c4f1c8c39382629c470e1c1ff4e1f8492384e19a829e9c23403c2514e0b8a2a128a702c0c501861ddc3714e018e9a1dea5ccc5890375108e0fe8337084511e629f84790e512dde19682a294c707e40b84941898a46ba49fc7390e6e460484185bb08560d2c21c843d1732250449f8b770daa03642058e0114c535963988fde8c7708e429385e2877b16ec8419181133e35046b285df032e0ef429a872f0ace15447f9863b0e5138062938dffa3b2178a6fdc863108137e61ea84569beb223442a86069ba31b046e5c7490ef1372629a87530e5137063a38dab87ba1d6a388c711072d36962428d9f8bda181a6cec3d120a1365e3a6842f0ef9365629e859d11fa15c26c9c2031c051c3e2d38d930e1e1c3433790670ed1364e2d392210b19364626684ea9b130e140a183a48b1b169c2c64d878d4a17bc3374d858d42029c18e4d8388aa0d3c3754d739e923d643368f6090ef215c43b480f8e92203a6b8c7230ae135be04580870b4135a637a852c9acf08dc0d64d658a6a16ec3a5856a9ac708dc22d4d619fae1daa6acc08b0112456c042802b00321a4c6ac4d478d1e351a346c68b0d1a1a3c3704d5d9cc6396c0e78de29ab3125c2754d518d461dea6a5c7391fc93526042808906da3522467c085010e233a48ac5ed0c11235604580870b6a1682467c23103c522de04580871a9522b645688cf116204c445b48cf825604a448a48ad915a233c09788d49a9f02146a6c08703c5352e29b85a29a931a6c18e4d43811202146a14d47811602248bb4d4386ca0c723c9c793114135062dd85e09a7714b42744d398b4e163a69bc08b010e441a69ac22908ad34ce35d87049a63097c13087289a5f1ca413084028f07019412487829a5b13f423186290939348604184fb10d12f0e0a583a695f7174c2ec8f2e94031cec3b5467b81fe11ee10180d8836b03fc10280d8821f043c1018243047606d433d847b226a080c1f987d70702104c22180c9019e0d1c19e83430806075c0ec81c1074a41cc13282cb051209e4141828b0066348450086990e0528065008d2d1a5e430444688551a622f0c2048afa9a63)) (q (ReplayFast.packedGroup 6 0x1814185827288ff033405f80170a8e123c09a81cb01520bfc1a98355088a1b9411d83f10ccd0956037847e80bf325c084818501ce0334037806d00be225469f8e3b09a63db47dd83270f921e643cd87c50f4a469c7d2844d04aa34ac7e14895992e0614073803900de343472c87c90f321e6c3e287a5059a225425b8e369a1b134c0c280e71b8a00e403987990f361f143d282cd1a1a0c9c44a8d6d0df63fea44ac06f0122024c0e88e61060a225476f83f91e7935b6037805f1c7238d4695c1fb1a41325e073803900de01ac25b81931d9201cc765879b0f4a236c6fe8093061a0b3474e48db9b8a444244ac06f00d63a747a18109234d138e0c5808f00de138c44a88af8bba0eca44ac06f115e3a8210ac8950ec60b4c10a489588a22252455cfb109663efa44ac0cf017e1a6435083788f070b1430d44e3896e12d47d6447f9a7e137c69e421580de343a0c5c06f03163c9410a8f2300de0b4c79a4215829e01bc035818b1d2e04240368f1f1e4a04940478e950f920c9c3cc87f30f8a469c794821508fe386470783f924763c8223fc14f011e062c0378f25042a072c0928e9500da3c7c3e487a10f1e0c9c07380bf002e02a417f840b06a50856037806b1d2e04240928e9500da3c7c3e487990f8a469c794879b0fc61ef43d280e7007204d42a382151e66138c795847f1e6a024470c82cd1e361e0c04184d71e61138e03784df0122386210ac06d00de3c7c07380bf004a005c28c84b31cba3cd474d84971e361814124809104e6386417f830101523c841fc81e08317023c037806b1156062c10a84e303da12dc76444e3811e053c0c7806f00da01ac2718f6b1d923e2c0848d6c89c7023c0a7818f01ca00e444a8e74842b062c04780e5029e00e4037806b042a225427188db1d75138e10a8895011e062c0a780e50072236c27148958ba23a32271c06f00d60b4c76542159156023c0a7806b00de3b24084818f01ca00e4749418b9156023c0a7818f01ca02fc037806d00d6005c0e581d3039a062c7b58ec91c6e3c3c0f680a905fe085418b83131e8a3dfc86b8249065a437a10ac06b00de3b240368f6b1f16355c3e490e30f323e8c3f983f920f23dfa0c5c14f03a6072c047818f01ca01bc05f806d00d6017c00b84b3192e062c75d8ea91bfa3afc76580a909b20bfc1698ec71d66355c04184f10f921e643d088690f1e08541a9418b8396053c04784b3192e074c03780bf00da005c0c58f571c3a3d947b680a905a613642718f4d1ed2020c2788d811a560fe479d8f63065222526c0c2d3059a0c6a0c5c14f0212072c04781d3031e01bc0c58e2d1c760b4c7148d6da1f61f220c5c8ab011e35b405f801701521a8403784d9031535b605f801701521a8473c84e49aaf01bc1938333065a3e0c1fc8f74992f07340c780e500de01b4035805f1c1e3bac7828e8f1e123c440f684d91e1a0b4c04184f11dfa1f24193905c91b707b475a48ab91b607b4035806f192e023c0a7818f00d204943b18d57035613840f388aa91b7023c0a7818f01ca00e46b68e4f1b02363c3b1812500de01ac3968dc5192e33fc63a81e70212074c73e848511b5363e06880bf0a5a393c0c7806f00d6017c26b8763192e34240418d0f0dfe1bd466f8d1109fa36ba6c0c0d1017e14b4037806d199a1bec7b64d6d811e053c0c780e5007235b488f87de9adb1744047814f031e039410d8d5780de053c0478d5703a635b426e84b51c6535b60378c750ec5355e03784df096a33fc888408f80d201bc0a7808f1b5925c60e989709a5702fc00b8315015125c606f8090811f023c2a3806f00d2152c6da8e5f1b01023e034806f00d6355c0c38125019a00844b8808f1a56363c6b681c903b236626c7c06900de01ac6ab8187024a25c40478d2b18ae02fc00b905b00d201bc0358d57030e04240f9816b0f8e1ef40478d2b039604d40238d8f1b6936660d5899f1169363e2718d8180d201bc762408f80d201bc0358d570212023c6b681f3224a3b6a047c03f00d201bc0358d57021201b46c780cd004207240e581350f761efc3e287a7234e05ac6d980ab07f2023c6c08d9892e301bc03592030ad216c472a89610afe25c276dc03f03a204d276cc7bf0fa93b5e0e9915e9d9f00fc06f8e7c9d9b1c8c2aa4ec598ae1d8a6d1d1110bc5360618283091b460b146c04ec380de01b43a7864e9d831bd4370418b83161d8a75cc3ad10f53ad60c48e75a15e01ca730c30d0125043e226810e8f231e4428e47b98f72205640a85a89c8f092414e4e418d5218aa6e6c6a9082a28026ddc7210ae1053e0a785a5076536be07383271b4321a483a8799000601ca6a9c4af096e3e5a69ec4b51f6122be25a8cfe8317342c2598cfe829f062c257814e8c2b093c44c414f9a7a053c0c5806f00d6185469f84b5096e3eb47cb8ec91a160b340c685e71e8a06943b182d31f161a8427188af061a38da471c32d212d18560a78d3d031618542ee806f00d601a425a88e31d3e3e540d88da10a4a123c6e648e3831612d403788e31f62343c73b48e3831612d40a786150bba238c0378eaf1e56354c1698f849aa701bc0358ebf03da06240728cff00da3d9443d83a9075a3e846a98445043a1d8c3ef84e10f3a45cc7194d5380de01b47b2832719fe033c066805f0046449c7d9876309aa1a8434984e11f56) (q (ReplayFast.packedGroup 6 0x1c547884f138e2a159a711c4251c453c467f085669c1f47dc39a8e0f10cd3b6e23e854c9cd33c2476d4837906e1532468ce6911a13c3e43a86e89e1b146c3744f0b8e761aa43b44bf3881e2a0a5f5cbeb17e529d6207840714e92fae3548bea9e13103c2038a7896bb1a9c3558bec937704c409789ba901b1a9c3558b5c8b1b14c42c6873510193c16019838f1e0715043944f0186d21c12776c5ed1dda369277fd1dd23193bf62a0817b23f53bee02e84969df310f475f4ef7881e295a77ac40b1491203640687569de7148428887049de30dac1904eef80b20c82776d20b0ce92fc63528bf0829f053c7724eeb86ca0c82774c6590c353b967f3859e9dc701742764ee194a2102c5954edfa3ee1a9c76ec86311461daa76dca5508162cba149c2930c3d3b5e44790c09d971aa45004ec983fe0362763c88d218129b6207840714d93b16524840b16453b06330861a9d7f47743be4ebba416182275bc4850fa13ad62428d229d671cd47f24eaf8816292a754cea9081e101c5344ea9948e102c58f48d1949e102c59448cd91a22332750cafb0c993a761a287029d371dfc3be87491b01166e3a0877c829f053c2cd84c50992022c0e382f30ec63a7474d80331d42040c14283209d4313b402e8e9f86ce0c8274ec71500d601bc2b8414f899202940a74e9b85de071406c4e97868a19743714cab8ba61764655414f838e053a468c40f080e23420a7c14f0ec539a6203840f14e5053e045814e95f70d1436f414f85e6053c019490f921e174c2ec8afb0a9639a2487c90f1f6a17547964e818e6a1ce458e4e67a17a1b8a487c54b1d02175473348cd919a102c4874e9581be4572749c1f52329126e06f849a9c831cec7204e8f81ca445a746c1fb203539f610591b09cf307e48c94e7581fa225a455c519115535560428d548f9f1a543e74e618082398269ec4af1a791c3e353870e973307dc5cc4dc98e5e372272fc22b0bc119ee19e867a821b04348484e5d807e46ca448c0eb1121222603388889177082c45d42158416085232bc0f50cad25c601f8970877b1d2c1de4e598422449a727c20522e121c606e88709c9b1a448fa4d9d828e36721f7c3ef241d392e10591a89c7719fc81d4e398cba128a71bc1c30b4138d60e18e338b3e1c9c2014e2d8a260362714c51711530d1406c45938b2622a270ec407081a23ba70cc72107f9238620788e09c27384c47d86911201384e34f8695131d383e4478756931b10ac4c64e0b8462178a694c1c31a5137f6390902e9beb0d9485c45938d3a164c350840d11f5240e20689029b670e1c1e1475f87e21d7a2c9c693081a1a8448091cb0bda219c435888f10ae210c6d28607080e23cc23e88ef0b2624141f68db28b2701fc04187570e1a164c2a8853d11e924c61f6825c915322a435088e90d3a1a4c48e89311249371632f8e7a9b67154438f875a9263472c2f688670616215c30448a991521a6449448a9915201ec041807d01021a4c4928db311be371433991f7239619d43518931123a17a43a48dcb0d3e196432586490ef60aac12c8513042203647bc80f51c4937166d988df0d26249443288750dd61a8c35389310e921dec35088e9081210ac4884db38d26249404186a51b66361a6dfc7491d0d36de2178e009b67219443a86ea9b5b1d2c3bd4da7a32e46426ccc5f30d22186a6c7c7e700e536361c083fe8feb0c043fa4d818a220d1434086dc9afb145c10887770b9d2dde1278b769aef01640b04d6d9f363e7c3368f7a9ad7103c2088ab29ab704c42bc89de9aaf26cc2bc89b8915712b44554d3f88060c44819486f9a7e21bc6e74d3f895e34fa43bc60f10ee1baa6aac06901e2401a0b7c7cb02dd34ae1248333053934a629b859e9a1b1ca47b78c978bfa00ca46dc6331c1522fe2dc91d884b3096481b48bb8a1e16642e748b5823242ca457c6930bfe132c34248958072369a3f2c74f0c911b6e12882ae8db31b6406b86da8f9f0bd418d47c9a19e06ea3c1c7e30fd1195e189865180ae02a22a3c05100f1138e39b85eb1bea1d5a02fc6291c25005e00b805f095e01ac0348c450956129c6ad8e771aa909ce3d387e504e5126e01f8ed684ab042412a447f85a61e0a12ac327019908562cc81c8829f01bc03587190e2a15c2066c1ed04a9005e02f84af00be129c2558069002e36e40a7806918b6085200bc14f00be049400b88af1d6d005e0c384a702120494035806903563abc6bb81ed02d61f1c3e790870f4a209c3ef801700d601bc2b484a7024a0344067806d00d235f42ab8d8d116a15cc45d85bb019a22fc3148ec11b7d03360348623093a001c23189711b6e135c694401780d601bc2b484a7019a01b40348025002e02bc24d88bf0ca21d3c45a856d0ae615e4391821b1182193c0e581cd0cae46a424b8d6a84ab03ac83a42158ec604944cf8e5e831707b4049c10902d5023e0fd816a80bf023c037805f19da062c6a98e9f115e392a02fc18b011e053c037821509c6017c0c984b71f163e3403788db1c52037401c80930f3601ca049c0dd00de01ac759806d1e9a00e43d2809101260b340e88f3f1dfa0c246ab8f75230e0fe41d68f8280bf138c0c5814f011e00e40378025002e039c64b81850212017c12a88db1cb20c9c3e487990f361e8483d87bd0fc61e3c1668e4d04920a7c311847f092e) (ReplayFast.packedGroup 6 0x1c4e3898756a45b3ebc59652279762101c59d52239e023be458f4f3b8d3a007c05184931e75482e2068adaa40f15fc5f251fb97ca47d62c18a08a3d715cc5c94ff5832e3fd28e9c57f174d471e39b8b60a37f46d45a78573167546d62bf8579166146ce2bc8b7ea363285c8d7c573140d46a606390cc9a77021404580bd019634ea8d3d13d07f94676011826305ee03628aed15d22894656043802921252e7639a87390e6e2e728c9c1c1206546262c289d4a2ef0e040aa828b074945ce2f786a50ce145c62048aa0a2df1a9c39e9034a2bb033c17e515995621024595512ba2560ffc8aac20303c145461ff8401011244f28a6c087011210028a3c5351e79353e05e80c70486353a8a2d13d0066450e0e09092a27b0e341c78032a25b021c04281e4a24b10041ff80890e4244926fecdfd222d44ae0f081e501e6090a79dcf3b09d5449e19c82fca24b10ac820840122470d143bd5121870e10e43a690950795447e1fe8e3b0e51445e215877c9b771a5c6dd51078e5a0e342fb8728a20b103457b4a018bde1aac9128a00a1f708b422c50f38ea20ab4877c5f10cb2192a522c751148943ae24690c0a1bf1aa437450d5870e488a867c69723fd4336069821120812b2e206840715953c26212921f0ea63c22801c65f200543261c3843907fd42f617290b3870e10e41fe4f8b80660e346864f67a43e10947b34e9b9d363e2a5cfc7350e722e7a858c69d233d3f0602980a89c67101c7194e359f8238d45274fa5884a1152596cfa5165942be5c68bb9082a305a855c7510bfa1ca2851c05301ea02a284bc41114a9425612c83fca127100c1ff834305f942462068ace804b39fc012508d870e3722842c72507f941e66b58a52a0cb154423e8a1ea0bb17dc13d861a8fa311f43e8505b8e9e1ca281dc3db1d7d40de21a83fca04b1cbc464501b8a6e017402c8554a00f10345734fe3a3e60ff27f0c69b23a53f4622183fc9f870e1c2024f75871e0ff250fca1f1b3d3be62048aa494633dd45574a2d945a101c2078a309547103c77c4a2d954628b2012c69900493f062068fbd881e28ea593cb2708122ab27ddc40d15e93ebe2038fae9f4711ac77d4f139f462c8a012c0251e253ed62068ae89d7f0ab475f4f13a0563f9c78987629f6710345874fb1881a2be2776ceed107d3ebe2068ad49f5710345644fa588122aca7d1c40915513e7e7cf8fa1880e103456b4f9f956a10245974f9b880e2f027cbc40717693e5601682fc9f230bf41fe4f8f825627827c6caa50822291a012c69900493e2e21583189f0f10dc7014f438822292a77ec1c5087a167c38f877c909b213444548e78bd61cdc7f240259dfa239c012814f1e853e16310861b092647aa77ec40f1df93e0e1b984549dfb00944738efc9f0343243844f7f8cc21c227bed0cd0e11239e8ff88e69e43034c11d48e79e42239c012814f1efa10348a58a3e9efb452c5294f7b961210345b24f6d880e292a790cf211eda239c012814f081a28d62ba8a349ef310345664f7790aa36927bac40916513db64738f21029e3dae2ba8a489ed310245554f6784b236ca784c2591e113d961b9870491cf009420788e69ec714942f14f0987aa36ca473ce3511ce3c227a8c34507f9239e2f684c50972104455187630e321c6c2cf81c511ce19bc4338eed90ae3692473c08b11ce0d8c25c86a30e0a14a406c8eed084e488a7a7cb6d0d562d7a7a6c37521e51d1e3a3866507ba1d72522c2ad21dd28c62068a30945b28b42048a449e8b1cdc3ab4f439466291a79fcae1081a2cda799c40d147d3c262088aaa9547102c5514a33881a28ca780c4071dff10345634efd88222a9277cc40d146d3afe3a88db29c6b10445574e33881a2b42551c411154538662038a489b77198430c4b19880e29c2536c545038e167a535c439124b1d343be490f96322d9a466c72707fd053e0e18ee4804b053c71a80248b1b0a1c18d43199c321df2012c14f119a009404583190a4a178c3b18a6d0e360ff478089248633053c46683191d52053c53588cd1df2452c18c84b90b1a243a536c1ff040610022c6c4070b1a29b2487c8cd14d60354268802f003e058423b814f2056243c104820d1b76100a487c0d509a211ac18c83fd08021c6c7998e33121e3b12535c14f14d6399e8f9840294d7053c466831920560724017838f09a20ff406b8eff1dfa110a2c6c40f1e1229dc2c68a6a86330db418d831d1de60c64268871b005e100c1fe8209039138ce26b86fd063924961b7892506961c12466c08b029e13242628e331d7e399c0e281c7119a3cfa7a0c0a506393cfe1b7831b063a029413b80329ccf13143b1836d0e360c741fe84d7084e399c8e94ebf898a053c0458ef91d7e10ec21588cd124b0dbc91680d891c323844924f018a223c0279ec74b0e513c56282852c9dc33c547704f3b89a214142764f358afe16145074f3383fe09040e480c5005e1342798c3d507813cbe43388571b3d3cb60bb856881a315e42bf8bde804b00940684f2b8a7e00ca794c40717512eee2038bba9e4b1cf420a876a9e471ce43ab4f218a4a177a068c0d109a13c7e3a486529e3729342058b269e333c2c76bced711413c5e1038f118232072258cc41516313a6e2158e9a829f053c8158f109e2b103c2038a769dc3294c2058b2c94eb29d47704f118ec6))))) (q (q (q (ReplayFast.packedGroup 6 0x24c24ffcb570aea44642ad8add13fe103459949ffa232156c5bf8b57070249bc2c189fe96ff2d5c88c855b0aea2dfa58bc407162d30168cb857096ff4a1c5d44b578ab60fa488c888395fe2fa44418af5881a2d5a441d11907d230641c0888324de15dc50d4883a2320fa42edcaff08122f1a2adc74b247243ec6028b7f0ab6449421591171b5a021c0d981bd0b4a172c7bc8f090bb62bd45548ae9157a17b429887391105176e53585da91070df44414a6b8d460c2c75d8e55081a24622add0fb15b243ec3988a6b1f56156c55e4fab980a43ec5358af50bda0e045bf87391fca09941d2814711d929ae5bf8c0521f6496c20491d50e6229ac7d5525b887210247d5cbbf16e217b439c8d4b1bf709947f24d4b87020e940a3927e96ff301487d8bdf15b617b46fd8f7916623c241358d4b16fd3de62158faa9bf743ec92d4c05a47243ec3a583e9183a2bdc6028f791bf64252495c92b1caa2da2944c40d168543ee2b990faa50b1b046e8870322d61c0293ec8290f4543ee2bf90fa86170c2c43a885510ca2454183884e9e033c045524f2f9e5e213a927d27d08120e042c1924ea4fb484c2c189c0a4c303bc373832b20bd493e90989eca1f70fa457290fb2287103459d50fba4722f645fa874b141637ee1c08731224a10ac88b81b30ef647542d286a3223e0b94297884f1bf6163a86ecaf7212b10345a75049881a2cc27d5c38123aa49f4129902891db15f44764f7987d24992789c57713ed3be62048ac4958310245604e558d920d8c719d0fb01b135862068b4692632bc42048bbc90e7358443945db881a2d2a1f4c5db07d238cc1f789311caa270c2bd8ada9cab0fbc72a4ebb881a2d3272ac40d166215ec4ea4e3387d2176c56c4d4f870e42546d943e98bb60fa482483e324b615ec4764ba59f6a2cfa590c02d22852c061c08ad995963c4a553c08b21b9272669b8145838613240a2913c91db27bc43cc4091385176e72985da87c71d141c083e324c20e7c1d0875d03ae21e2475cb01081a2d623e8c3ed20051dbe85689148ddb169c38786a709721dbc91286ed113e146442a87d109cd189642790670edd176e88c85db1ed2176c88c83e92092189494383e9081215dc4e2462593e215dc5d445db9242176c3128ad3124210242038ab08c4b24842ed83e9209218944e4857715c51896204892120920fa42ed89f50aee2eba2edcad91642176c7198aae8bb72c842ed86250b4e395456c88ed080e23ac2b986a7080e3aec552462595b223b43128aa7164310244764ad98bb623b4824862515b2169c204857307023de45704ad9881215cc56c48ed8bb6189447683e9208e3eac94483e9249e169c353840d061621cc9128fd7070e494458848ed8bb618946a78b21137e2b2456885a711da15dc56348ed8d4e23b475d4b218c4a176c5d28d4f1642169c72a85731df2493e2068b289df31a9c77f8ebba31e267c0a98489227a3be25d2d049251241242ed8625174a169c9278ebb0aee27ca75dc5db0c4a41245d285a707021a9c912830b8bda1bac181830b1d76213a927c381175a3de63538ef9a44a3c325d2c5731749176e2ed924f1df20fa47bc4ef98bb64a1477c8409249d4a162ed924f08122734824857715cd493e2ed8ad7249e0fa4597c40d165d493e2ed8edd20922ecc2bb89f89f43101c8ac4ad395a62caa590c40d16413de62048ef99f422ad276ecfa1165d34be0e0808707020554686855490fb3b74427c5ed0ce1203640686a516c118960e185db0e561d1469b87f90a7a171c2d18e55099220ec1c3913d0146493c0a2862503c520ee6979092828b051405181e48bb71d0477c842b222e20ec2d28f7907de24c42ed8573081a16044e045db87de1cac3b186990bb616044ee45db8d46146c374887d109e176c10983ed08ad3be677c83e9250a101c206904725114a1694284090ae6411c5525285a08e4a1277ccef9080e4a2a569c40d15a54a2e77c840d0b0226fa944c573158d3be677c9289081216044de52898b02274277cd04925124a142b98ef8a5131d041f3875aa50f102456e52858ae62c7a7bcc42b07020f8c8ea927d04a60e7a7b4cf79080e3da27bccf79164928c67198a30954f101c5534fab9f562c8277fceff163d49861c083e324c107860f081e32507014c0af528183b60e8293ec42b23aa49f417e527f8afa27ba420c83f1082223c43187570e1619c293ec3451b5949ee3a4877aa4f30b948ea52778a7e3cf293ac40913dd49ce1c09212a4e30e0482c526f87c2485a30ec28b0c3949b6060899aa4d714fc39452698d4e43aa933c4b908fa1392932caf708122f02931c40917714986819839ea4bf10245d6525d95ce10245d9525b95b610245d3515d977e102457a40cf87024654019915d019e110c8ea525995ce45bc55c52578d4e3c924cdc40313360ffa92ac3510dd5494e19c83fca44b21d443988651fae1da43b7870b24494946353873d0ed144962159124a49f110c820524d85ca19c2925c89310c218b2924c22d06e21162923c3db20ad491612587870fee0b9a921c253224d49062f8861ca2431a5c3104d3587d634d22add1210ab642ca91ed21f04b238ee21287531b6529ae890855b8e9a10e41c38a6b1c0238ec2ad8728a4671cb42f892329a7314c469c523b8cc20a3431052398b8a1fe291bc57b2361) (ReplayFast.packedGroup 6 0x96439287210e361c9c4b0842b224a445c3b18dad010e06f42e586f311da08b42aa840d08fa23dc27180d90dae2bca4b0c30b16020962495c25907020c2c554891b0e422b642159125222e36b40de85cb14d5156e1f4830b04b20e0486e414592560c0c2ad830b04b20e1c1bd81450bda103456d8abd15d22be439c853112c10516495840d04b21c9c0e185a30ab634dc39091e51aea0c0c185814513f524ae2ad8919861609641c0871b15522d4472a91691d750c2e12c872707d20c2c48c8553029215fc2c08a2292330c2c12c8381060615d479f48ed8e4a1c8438d842b224a445c3b1877b010e06f40eb85cb0de7116422b833f0de61b741b882d31d860362185c57f061520fe2ba8aa48c1b08a45bf430b861610341f48303208e16044e5430b84b20e041f48ab30c1a0c0c1858b6d1cfe39545b4430b84b20e041f48ab3125e1c842159125222e36b40de85cb0d460c2c495460d87d23ebc12c8381107d096612c860d1f7623b478489190a6a2f6412c860d081a2af439c906497b3183412c83e922092d0e3a78729159717ec64b49198c1a09647dd891911da17b4181855b0c1a09647d8873524163ed4298840d1e122af41be896191023b1a48cceb711db183412c8aca8c1b23b430682591232411c8c4491991da05541d083df123234e4476c60d04b223b45a58bdf12c249bc2be8a1292c309648ae88ed8c1a246412c88ed16622aa44b0857d13aa08a472a8b7f16992cb60e183fe92c3096456c88ed8c1a246412c8b21232a23b493789fb07be0e7c1d082652066075c8f3891510a63f5c42d8a0112c215f472a8a1491db183448c825916424654596839f242e099448a88531fae216c50088ed12c31cc44b08bdd17b21bb2596c60d123217b439a8259165a37ec1d24b2d828e0e744fd84091a962e9a4fdc9c3131315f456d49198c1a0964590919513121cbc3eb891916a21d2c29a899f0aa2054c23e8d0d09c62d224c4c60d04b2156c5f28b510afa484c50c460d84b20fa45a7825907d227ec60f830302aa0e948198c1d02aa0e94132872f0bda262429a855508fa017430688531fae216c5008c1b0e9e34ba4fdc25907d20c0c0aa83a513122c848ca89fa95db411c4e34797a08e276a12cc57f04b11db61ea8f668c4b0f547c14591a46a42ac8a2430783863de43fc425984b20fa41818797165a3c24397853515da2d0c2d386251a5206cc20685a70e5e2c2456285ed0e7a0c1c17283fd08261db444f88a3107a1e542c8866d22d23c3458543078b4e0c1c73f8b0a9a530ffc201883b08260b94399874f0eda227c206886516122c14355884e8c4b1cbc29a8aed1686169c5b28b1b0e7a18940d98d2905ca0ff4209876d113e228c41e87950b2219b48b48f0d16d134a62d38d288c4b2d941ff84031076104c172874f1e9e1892694cb65163617b41838e7f16d12d0e7d98b6c965b0fa412c8faf107f0fa4596479787d209643cb8eb7107d2bb6215874b223e36b241fd28915d91e5e181872f07d21e5c29a8753107e20ea3cbcb4307d220fc181876507d2266c8d48d290f2d2d0e12c83e91f5e2d0a7d5c4390e9a353a5a1c3e916da48e45a14f798b8e266a12cc7d7060615d412c4d398eca033e0aa83a5206606f41d08b2104f20a241e780cf0a7212242aa49fb851209e439886ed1f9e15543a58f6e907f070c3cb46ed84f20a240194259860634e493782590b06280a12ccd3904b20c0c41f85830dda49bc4fd89e50b4e40a41ef826520660e8448a81d710a6479c7eb925114093c4e81981d7074134e6927830284b346542ad81c3080640cc84982591a72070c81990130ff246a41e7899a907f20fc2ba83029d6f465475b483f907e0c0c2ad8f13200e2cf2789d26f23e9220e221834b068e193241fc3030ab615d492e430387d2446444183e906062bdc41f90949d6f070c20190332126096469cc1c3080609841ff84290ff2170c81c919c96ff0fac8f343038ae60c0a4ffc753248d20fe181883f13fe0e041f4926f0af6285a4ffc3e9107e49924f5c69909d920fe1c083e9060620fc93786ed144a0c0c41f838124de0fa44f58577144527ae1f4855b060620fc5bf838124de1cc44ff85a7239a40cc0d98d39108622942bb89eb24a245a451349ff87d2156c181883f13fe2dfc398916918263956353830a97b314fc2fd905a96ff0e049378add8af628aa4ffc38113fd20fe18183e9107e3674512840915b92d5e29f923495bb0fa46ce8f1292630f3c809483f87020c0c2ad83e9126220fc5878aed15aa2b1420a8b57036640cc1d28147144b15dc4e5483f87d2156c181883f08122de241fc77112620e0456e8d8d036628942048bb91a7220fc42b8b7f074a099475b4b7f828e3c4a56ec9310702104c56e9033036628949318b578b4e34e485f904a95bb0e041d2814708123c4a498c381232a070c4cd90cd0ff10c0e1f48ae5228624c41f48be30ab62ff456e8bd906062e0c376c425079a1d4c6a743038b4e1cc45fa85ed15ca2dfc181841323aa0b945ab83078d4e494483386708607169c1c0873122d22fe43538625060e0c0c37683df25012dfe2d383810e622fd46c6840308260b9431286a716af45a45fc4add870224c44ffc1c3206640a2498c3e91415156e88c855b16ae27fc5788bdb1ac244641c0893124de15f45074931a232)) (q (ReplayFast.packedGroup 6 0x325e19c833f0d0d304e1c083a097b3081c08c817e978311ac0194bb986da0c825c6c57f23651b8e1a586e29657144c25141bf837e167a140c281154e2caa5c1c75107121ca2597c33b0c952cae09f83a0964311a45534b0f8ea63c0a579c13f00652a9e1c1838500650e261c48aa695db2bdc2b98ae495c303542514ab9818603143714aa7871600ca535c0651b5d282e91b91b10b022f8a502c7530a820e2c39449fb9f9e00cc0a08552906f20dc4fcc579240d0f266be85cf041e0f224e3c75320ad258605384e89233051c1d348f7a3d62e0a476c8bf176215cc5e048bf8af2474a41bcbfd0ae6307a3fcc22b0bc91ece5dc85a717811e5e08a81170e51164604d81e28b1f1d5c86091c689873b5c74843f18e5a47a21f4c42722d90f8e04d836b0639033e789839e8047008c7848259004608c42f08f67019e16ec1f183e90af23cfa1f4c259046217842dd83e30b4a179c29285191ece15e45ec840d11ed0f8e12c82310bc216942f385250a323d9c1c0926f140615e42c289e51412281439c814f8d4e40d2067c0231ece033c0a78e531ef5053e1c083e324de3dda067c259004608c42f085bb0ff2179c29285b30b4a147c2938f67019e394c0a7871b15e61d8c53584e10a62078c0f381b3024a121441b858e829f09643fc8b0f15e606cc53585311dda163a067c259004608c42f085bb0bce14942d285191ece0e041f1926f13f63ebc56e86a7244a1ba2011c259019e0e1c8ca83f1029e1a6429285e70bbe0fa40ec840321260bdc01188be829f033c0a7872f070e465412c899f0a6a1d4c6e481530aa220ec72b859109123c3a0a7c0cf0ea6053c2618ae10f2e15f44e38d9d14611e5e6d58b088987033c0a784c31462497c2be8d9d081227ca0a7c0cf0986053c2bc8f011b3a2b220a7c14f0f2e1ecc4768409081a2caa476c409165d1ece2be814f1b3a25842be840912311e5e204814f1a19130e06784c30ea636ac91643f1870e09640e183f1207a100c84983ff0a3e008c7c343f18386100c84983f105ee23b2261cd9d07a6130c2adcae50af6272a261c3d31b3a282c204837b8af627da0a7c387232a096485984391c021bcc1a28da2819f096406786990a4a45a42f385df0e3608840a7837b133607641f4c4e90f66130c806437b84b245a438d814f044208bc38a85250d32156c2df8aa7161e076427440cf86f60fa44fc80cf0f2e2c842c28aec8f2f161482389cc819f0dec1f489f9019e2ae420685850f2d2ae655c8b218e6a2bbe29a906495730fa47cf49f986f60fa44fc8aef146215e45738f79158e2c8455c4aef93f22bbc5184b21882a3f62577c3e916412bae2c289d293f30e0490989f906f62b262bc8585138127e61c0837b07d2484c4fc8a038af2161450149f98af216145048e551409258620489f4923339544fc43e984b20ef41f48259076716ec8c08d41076610f421d822b1bf21dc60138c1286f71dc41bd922c87e309648d482210bc90dee12c914b1d86246464b8771146209643fc920f24462b24776853112c20fc41bd8aea87e315ec20383f1137d2bae2f68aa1156a369439e906a95932bac5648aef171a2aea761c99f0a6a411c3a2918f02823cbc3ac84dd0cbe177c2dc8ff0992f24643b88a3116431034761496184b21cac5908c970366163c2d285e112c2177a761cf9f1caa456248cc771123248b2587c3ff21263b0c20149198b6e09623b8c7d707d22464505877116122b545878b0b171a2b123b8c9190ee20fa41c087d71232282c9098add1caa3ebe2bd8a269f431d3c3254f7995ce1a9c57143e98702465412c86f30b760fa41d98df89eef2fd42bd8a229ecf096439787630462179c7a7c4dd231d3cbe2b6917f0acd3c3e30181bd03ae34c481b8ec69cbf0b9472f4f0d8386168a763c3030bcd3b0e0118e029d7708840eb899a9d6f13742f34e5f897219d271bc0c30182110a2c8d1950b21325e12c899b2352088464b4da39b4637e618185df0bce16fc8ec45238a4614ac378466f8bda19ba6d3c2e1226e0b6a067c381019d368e01182fc9aeb08c42128df89ac30f7c8f34d4b8e6245a2597ce55165d2b4e7d08ad29a731bb41cf4d2f8e7234a62428a1e9a1b2ebc72a8bb2992f368c0f14c1788724602609c01902be44b25eccb39162645bc59e4b8d8d4e36948568f248b6f16ec2db918096db10ac8c047f98b621fe2580c2e51e5d2bce8a18ae494d7305c6098b8d0d4e29ac28c8da5157b21547874a6b9c1616949288f77113d27ee5728bfd1caa2fe243bc48510ed25863a28759241e41cc2ee865f0e8a1cac2ef8da70ad124ae115810e92330f9c90748f7a4b22b8a2dbd20f1cbe1784117810e8b6706f48d4414f8d3209640e1814f0046424a0a7c1c3029e0ffc201903d0b6616dc70148eda32a09640e19093207a008c06c84c50b6638da379c43d037a0ffa2adc43b0d921dea271c5bf0efd0fa621d83fd068a1dfa185c43b22460ff2181c5270a3e036212cc145223209645788303028a446412c8af106161f5c6b0430b828a446412c8af107d230645ed857d141e484c6b043038702358212cc57f223205141f48aff15ea05141f4911907020c0c0aa83a115fe10241ef8bc6828b09641c0830b028a3eec5a541458616096439381450ab6154c0a484e3081a16144e144e3923224ac2ad81450616) (ReplayFast.packedGroup 6 0x33f273cc06b1f02402406c42358ec20d846728703089208d2295c1810ec24a8c50a8f81254e0d842958703033a0d141a4834b193633646698e7919f94a9e951806b0e2a1c648f580d88a5706043b083610e060d141a4834b19b2334c1708cfd1cf2067c64d4235869633f2119c2330a5608d260cc7310e561cbc8df872d15da09ac5f4cbe90ae630625c6c579255908ce398872b0e5e46fc5c6823316fd479e395872f0e623c3a804c06b0e2a1c6495391e69f031d843808f8100d61c5438c900901b24ac628a8566a55f05dc6fd92a305a206b2956c57f17b54aae02890daa5531cb439790daa54f03543b0850920114a9639587310af6277a951c7150e320814100856aa53f1cac39787311676281c0948a80a5372a040978a52915b04943978731225a22b293ac40716bd49c62038b789d0f1b243814dfd8ac217826fdc7150e3205dc2b5820503551e4e20a8792942b1c6c443406b8e2a1c64035806f0ad908d611a85e694271d441e5476f8ede4842507c6950bf21a1a389c5ef0d4a1c4a4f7c3df1f05270e10281ff1bf926d61fd8e4b223d22f61f691c4828b283c50b81450e9226d41ea83df13aa4a6c2068893138622f474349b5941e05144da89ef14260f3c93a4a13932e0fca507c7d113de05141f39274917b1e5445e8a15136a49c450786a30d961bac5098879869e218a0a2c1451b8a285a0a2c9b5028a284c36585f90d0e1d2443c8e8713dd21e617a887893cf10bc8e24145828a1ce494f89e6828b05146fd89d4828b05144e1840713de0d94950c42b08a937ee9388a0f0bda37ec80941458cd249c450782ff02894a7e21c8ebe936b1a844e19271141e1a4c0a2c145136949d620389d4a17f1a8c6db4e2d81ce435a4dac41113691936716864c917b005c45e865d217e1a6c4e1880f085649d2938c5f10cb24a644e1840913de103493889d4a53b1a7c190529b9e46279a94cc2870d3e186a94bc0f904794a5624785509ef73dec0194dd18d82195434b8dd10e0106d628b81b4a5271d2c2e6877c9b57082c6d552918e921b2c325501788920ca480b435386a6435a947c535251b1d4c0bc856ca51314d48f650e5933e016c2a84e0d8d4e19c24c9c69505ea10041fe8725023e08543454803a512264c7064007861a038400980070fc71fa43f587e31006439281ac6a90e7640d2945c089068a41aa944c1d31c190a8619982a0a1b31b6436e85170ef93b561ea82ad05b5385e219877c993b177c08085e098cb385c64e81d318c9385e0e881cd18cd383670b81cd1c19264e0e88ed4925f0ebc37749079326241c135892e84e7010418682731cc10d4e86c83529c13020403f8e08a50f1f4c3ee525b8c26496a3d7c24b06021eba942c6990d2648c20c1c1831bc54a0607c82010485453e076914ea4ff01340af400f801e49be0098898a2df1a448b74ee98be23ba21dac06300ca0ed2935c69b063549961f58f82a4c713342d1525f82f206c292ec23107e5496e02e8296a4b32a9c019813b0741493e2fd849f0c9d2bde39387210ad526264c489c30aea2702512cae5144a2bda4c4c5831311395e3988e56836f16a40db87d3108d491e349914a9b071aa46c146bd8bf2192a20ec1fd09ea1072216cef30d7a1a12111c223085a114a91dc861114548de3ca86071c8212943745225a0c21baa856c3df20cd360e90c90ad10aa104c43a8d82a417100422c81ff20d542b676590ad2431481e3e883ed0cc60f647e582daa30b0f348285159879a4612830c0ef09ea4182431c5ed10b2218c8ac8608a3eb0db422c504b80ba2f022a6c06b22a20464019439590aa20e430783950a991e4e39e8793209541061ff871b080202243b186930d4241028f5d0f723cf141c2b351db85f20bbc12c508983fe021c0809088a3a718e47f851c783f6024a8d9c089068203628d8c10b03d606da747c5d503e23a3a8d4c119042946560fd8170a3131a0457d516f8be61a1a8b6c6bb0e0545762fc897a919b070c4664d7b89523eda1d7c3af0ead06160c281831af54566427826505ca0c6a8a2c69b06da1c0a8a1c97b05ea42124bdc69512f51fbe12487ef1a55062e0c1818aa247029c8d549998d3a26626aac2111aa939860708e609b231a4c6c84e5d81be397214dc065053502ee0f880ba900b018c4024d5b8256356a884c7ed0f3e01cc002829ea20b013c82650fb86d60d6c06c50dd8cbe1d62866c7490dae1dea6e8cdd10d82203c32a916b0e0542fe942880ea1570e141d050958b82178a835c101216d419e1419012a0cb1dec1a2830b0802047c0e44ec18d2e3b0281ec6c723b52986530840b16e940e61668320836b0cfc0da4433886610c406c5037847211627becf7d0e0103462d880d0a00f169c8254ef181363bc27ddc0c3018a1b7a7dac0d301aa1b7a7d9c085011613aa7d8c0870116168a7d7c17b0ada2cac2b54f8786ea0b6a1e2c3c505660f2a7bdc389161d3de60b983c69eef128436187e49ecf1a5c249923a9e7f1f4c3cd46438c861ca2789c23103cd3c3e8df8b8d880e23b247bcb8d11ed3c0e08b81e49e03079c0f1811308cd3bb602d815e9daf00cc0e091509d870e1c4e34e918ea649aa14acab90e090a0614a82809caf0dfc91a4e558d7e1a1a6fcc5b102c536be3a78f029783022c5e04dab84220ffa6d1c1c1027e0792686d1090b41))) (q (q (ReplayFast.packedGroup 6 0x1a7430c4c65850624625bfc69b2295294e2478ecd1331270646082f3234d230601981c722a122d634f91fe892b0224045915a85271a7c24a8292915b1cb43978cdd21b6337a3f7cc5f072b0e5468c4549a18e21c20bac4ad096605d21f9c6530ccd05d60ba8d0e872b12b4687425581d2039c671412da1ce192a093c1c31c4501de87d8e32800f049403b88ad04aa001c2a58549024e04bc2bc872b0e5e46bc3958127142e0e54292812c872b1cac4608a17112a28ac3968a1b024e1c5c3b08a27072a21d41f986a30d4e288c342840713ee3c4c11884d70bcd0fce39586e90a3204b62f38231080e27da093c5792549001e03b872b0e5e1cc400389d30b0a2cea003c00700ee1cac39781270afe281a093c581000f001c39780770e562f8c2c289fc800f095403b8125000e1cbc20689c1014e3c4c20389ec800f095403b81250e36061c0c88193024e04b4003804b18a2311c6228a5303b20ee41ff40078e561cc478981e5000e0ea41f9400783ce07945bf8c6518be311462082c1059a0b4c45a807d189631246278c5300ca0ccc3f780071a55319616882cb05ae0afc64d8ce5198231f48058cd296ff33cc6498c5118e20b5416782c319b632dc8058cc687e70fcc5ec8c9294a71cac3988c5124ba311a44ad181210646646a0834b254641aa3f3c2310bc10be617a921e84ab01dc397872b04aa0be43f381311aad1f9e17c87310e56356c4d642f98e561cc42be812f0256294a12ac0770e5e1cc494f8255081e2baa12ad29f0e5e16144d941759a0a0174954407785f201d403b92a90e5e1cb424b846b04aa11740ba872b0fce199c16782c305aa188c65b8cc719b633b46778249064e13e414f909909391f9e17c807500ee4aa4397872d092e11ac679825583020b5c16881a9057e06846878d1519ca32b46698c9b010613e412a407785f201d403b81750302225416b82d103520b2c0d08d0519ca32b46608c9b094e12c407581090316343c68c87c7210e3fbc3d287bd0fbe17447308e071cb631f40e587e701512256679872b02ea0be403b80750e5a199c16782c305aa32dc022862300d21c5c38d876119d6129c2588ced19e2331c66d84a1093e3fbc0328249064e08947d9829f0fd241a43d28e6118e2135c677808308c20054083919d00651f9e03b80690e2a1d8438c82d705a206a40d08ce5063632b42b6856b0892144c67e82111c05126e25a84b71a050be65bf8d8f05f205d40c0872d0e56126c25a8d050cce18e431982cd05a6188c6658d071972337470f87e71129126e5bf8d8f05f2126a3cdc2490f270c9c14f449b8f2634f217cc17519561c5438c82f90936067c7fd856a8937137c23e8181095e126c8298ca718ea1e6c4b8c7a512e1126e26f812503ce06ac26981810e32141c2b08dfb0bc216742968f1101b63194039879b0f3e1e943f0809118ce3a3c63d42f9896e0be42578d0a85f332ac0c081250ec24aa402b805d09d223f464c81ab0ac20be425b8ca918f2345c0f8849a993306040cf84b70c46018468c8c99197e31e431c863305a6042403e80dd19a2346c671807304920cd470f80071ce1363e5bf8175195606046fe8d8ea0a701cc25b84af01ba342c67f84df18e9363e396872b19e633ac3338d8f1f3712bc6764d8f8c464aa4319863900ae017467a8cc718e232dc70f80dd1b1d37f625a8b7f9caa2dfc6288c55189205d4396872b18be199c3118cab05820b4c6258c4f00ca0c9c124829f0fd21e943c984b118b637f47308c409bfb141c07b852d09ae316404184610f0a0424622819f1bf92dfe72a8c4902ea1cb43958c5f0cce188c3978c5105820b4c6258c4f064e092414f87e90f4a3984620805716fd395662f82cd18a132ae396872f006a00e401f804718aa31045bfd0db09be315c2558c5a8a573e6c5a742f9995632a42ea85d91a2d024e0fc8092846b101c5d34175846a05d411b8b7e844b0894119c5bd0bc105de38b87611ca905d6035852b046a08cc38d8761110e0ffc1fe81750b7a16e406c90e9068a414a0bac71b110e1c5439887190ad617842ef817702ea08ac95381c905f200942ce452b846a08cc29583db20121c5438d871900d647b482b85b9068e1bc2295c23520122854035852aa013089410885e08a5708d411981250ec214ac804916723ce1c0438282d305aa06ba8f3c7610bba45ac47b8702a01314ac7c1c7150e3215aa295c23504663e0c2f0822b0a553e0e11a82330ec2459c8048f830e061c041b090f89f0715847c15009a2ce1d84287918306c2414a7c1c23504661e4c3b0852509d2179c382805704560da405447938f2633fc67584af05ae31523c9c4a7096a33b416b8c568a571c5c38a871b0ec21cc438c852b0886266c1fc836106961a1c38285dd0ad600948d28f168a5740f484142358466049438a871900d608d450a852b0ad615b428988f7254603643c991e691ef06ac16b81ac8a571cbc39587150ec21cc438c816502f223dc29585670a0e145438283731e1d14ae38a8e790ec2169428b85091eca14aa73cc5cb231923de397872b0e623c3c1198a1502ee01ac3c980d88a571cbc395852b11ed1e4e1f584271f0514ae395872f11da1cc48df837d0f2620da11ac72f0e5608cc092852b16fe32b44768a15046a01ac38a87610e3239e4957817719ca1c0c2b5844922ce) (ReplayFast.packedGroup 6 0x190c6f284c11bba019408c8dd700fe047408d80ad005e318c3b287750eee1ca46f781f70b3e37ac27d85890f6a21242d7459f8cfa167a226c1f70f6a41fc5cc417382e6479c6f685071bd207d6962844c82e7190c6f281731bc60ee40fa417382e61434282907d1bd105ce08c8dd700fe02b427784c11bba01943da907f018a190c6f28107003637ac5cc8def0a2614246f48ded095a347c7f4817300f1167e2cf84d08cff00840138a6b01b6479c06c850b1bd9191e937849c8c870464209811b07fd18f608d81190a0614046f7902d1bd1130695d84c08c6318fc32387288983047408d802d055e318c3a787290c6237c2056c323098237cc01680ad0c7a0abc31a8df08c7b02b495e8de106524ae2260c0ad06564b72058c63d0c8502b60568323020e00bc00d8021004e00b45358ddd066a0ccc193832d1be637946f08ddf102237b4058867b01b24b246ec8d1f227a0fe46eb84c105fa34fc1b78ddb24621b746f7867f023a15146ea84d1031237ac86b8f3f173119fe63191a10baf12b46f444c19bba0cb46ef83331bca0fe401780270042006c89e83351be600b4631867f098237bc2a08f050ac6048a260cddd065a377c19a8df30d0237ac1998de507f2375c1938de1004e02c4010867b1bb220446f680b9016a041c2eb8589173220543ec40b19bba0cd46f985111bd614546f484630a2e37bc010832d1bbe0c9c6f083331bca02e405980b1020e00bc00d8027227a0fe46eb858917321f543ec882f098219a469f8ddb04921e1c01d92e290230cd46f98a6b0a1643b2210c7651bb207b41d480db017a37845358071031204146f183b71bca43fc224842110221e7415992daa16f0cfc85b42a1875a05bc15052dfa0d22dda535d2e314d64a7e25b8deca3cf03a4971507d9bda307625692e294d737c4535929f1a3d29ae60e8de5040608341048dd91baa25545358ea5a03221fa535cdf1183a37941088def25d608241018dd901ca29ac6f4907d1bae01fc8398ddd00ca07a43cf90d71bb63a943da507d8a0613ec6f9907d1bd53a968398ddd064e4bb2535cc1d1bca08246eb807f0406376407282111bde08346ea895525d637c48398ddd03d213fc0478a6b203237843cf90d725e130766f88ea5183941f623888da9d4b4b7c7528dd50402376407282071bae01fc1078def1be207a406a80c1089241f410e85d10a5a41cc6ee833300ca07a437286f5112237cc8f387fea0fb4b7c7528dd50402376407282071bae01fc1078def20e63774199806503d21f6c3f08869221213fc31192e91bd13a9696f90731bba0eb41998df11d4a41f46ec80e51d72461c97752f18592376a752c7cd20d241cc6ee83ad1be207a47528d2b01ce4bbe6ed92ed85923782975c203041a37640c48dd4a5d313ec973c8fd1bd54b9607392e3a58a347a970cde71fe637a283ec20103fe375483e8dd6a5734ae46f252df8f8206541008dd8a5bb4af46f05073a0e637c296dd0d71bb54af615c8de2a56f00ec8c650ff86520cdc6f08df30206142c873502781fe43fa728c3490a2a1b726fbc2bf1bc530766f086b185a6378a151c1f900c60eb4358909b0f121fac00882a28d63002c0068e508cb71b9c0778323068e0d0c6ee8ddf256e376c4719027257903466f980c309ee140428184fd1bda37a46f78deb01a217e46fb40d1a056267c2d885c51ff2196c41b86b101a230742b98bf4a5b312dc68f52d7a5a6087296ac4ad1bd94b4e0c0818925a305fc6ea46ad864a1ab2967c6e706a946366f182b31bb534b6696918d259b417c6f548259046209480c906902d64b2e008829ea59301a407d80d8a58f07bc1948868a1db0c9c1968de121da377a91fcf6f247d4b1694f8df0a5870c046ef52c1895606e295fd18d0c5220948348e1ea57b0c041aa52bb8776378a95cc3b71bc518560408614a56f12b495b505f89a6379a425c59920551ace040807f1bbe0fe46eb43f5864e019444c87b720be091c127884b05fe377c35983f90cd20fd484952b79a3e0b2c6f152b59baa4ace2b08deea1c737543e090e2a2570acc6f150738582378a7f4c20d034205fc00d84ab095e37b47f48d1e8343378c0d0844d895e347a0fad2b31bb241cc0cf811b0232375c0fb81f51bde3794226810f1c6e16ec895823ea56707ac0f88dd71bde2f640d092af8ac2347c956c4af1bd14a9602f8de8a53f0b5c6f1518d8c52117c280849c9abb036481e918d0a121c12505ca0b13fb15e42c2857f13f9200e4018d5c944b15642af825a8db71b6c17149899312289292ec5650e5148060be87530ad547fe0038c80a3cf140c43451af80a605828cec05b02c13e3e738831e8d7b015c95446b98d721af252ac40304120ff24ddc9bb1f1e29528ccc7250cfe100a8adc5cf1a1a0362863c4ad094a36f284cc031092d415e29a905aa0a70554896500b811602248ab4f8588564532788c69d091e3eca738c019005239c2766c0ef0f5d3a3e1b28d849ce30da414b4d0d8196031c04580871a19396e04280870452078a719c0c9018e02240438d8f0886100269dc69d1a7537f605e801900f137ee044808708723f0a6c7c387110d211e423882b09751a3606580c9011602243464d5b839e086a68dc4631a2f13e424e4d038ea20ab43278725078532ae04480872401326634e8f8498f723f48c884e898cf)) (q (ReplayFast.packedGroup 6 0x860098189015e02dc05c800f14d621ec75c83a91bca3964222802112aa375c05585d123864b5c40b87e1015b188c88440ab816e35f42c387c910fd00863bb84ef14d603640078c6307ee00846f584f91bd215642af91a10e521d8c33c8e04804322ec789821480270d241a58ddd1d723792007ca6b18c6009c010802f002637540878de90246375c08f8121001e13bc28084ff09f213cc6f98def1bd637b42cc84d10cfa1ca43b98fed117637641818349067e0d2c6ee8de11bca4b1475c8d1e801f048c6eb80131baa02b40838021004e29ac0c18def0156003c6f9844d0a2e036408e8ded0372440c07e8dd91bc2347c0c480cc823b043c2558de8801f043c6f483411bba18a40c18def01560fd40098dd5015a0084013800f03da376496290f725aa347a055c3411bba043c6f480131baa02b405583bf1be618a41518de5067a0d0c6f08ddf0cb6238c6f687f1104e34b2055c0d7068237740c18def021e37a40098dd5020e02ac8f392e51bda378408e833f067205c46f98ddf0f9a18a496f43bf868237740098dd5015a041c1a583451bca377c0fc83ad21e10d069628d1f08460cec6f092e5002637541a38de503f20d046ef8081015a0efa211c4231bee347c08785d68847060c6f783f500263754010802714d637b487b85091bb203640f680fd1a3e06240878de900263754056810720ea020c25492cc87eb00840138a6b01b6479c06c85091bd9060e0c18357a0e637720c1c3571bb20fd46f0810f1bd2060c6f98629002637540568de308460394260442383f6003a1abc1831be60fd46f081231bae004c6ea810703820d5c19e8de5075a108c885919486af0fd46f080ff021e37a40c18df30c52004c6ea81fb0246375c056802114d614148f383571bda0eb48448de51bc637ac2258889047606044124505821e37a40c18df30c52004c6ea81fb015a003a0c1c3f51bc2004c6ea81fb0246375c056810714d60cfc33f844d20ea1e240c18181075a37646f2844f01fe070411d444d8246375c017844c83070fd46f0833f0cfe004c6ea81fb015a041c83a8189030613061688d1e87eb4b8c97280131baa07ec0878de90246375c056802f001e18a46f983f5089b02040418ddf1bd6144434081c709a10fd60098dd5015a07ec1dfc1070f8241d2007d1bb001e1272091c0270042004c0d9802f003644f40914357821e37a40098dd5020e00840138a6b01b6479c06c8ded0a1214146f78e8d1bd5048e2a08122821f37c408786370c5e00bc00d8021004e00b46318f0482db37947018dde823b004c6ea8021004e29ac08e410f805e043c251411da2d6040c6f290e7075a3772087c11d0752004c6ea80ad020e006c01680d7018a13bc289850d0a0e0abc6f78deb1bda37740fd808323ce0eb46f28de320ea060403c810f1a3e06246ec411d802637540568107023a13bc289850d0a0e37bc6f58ded03f6020c8f38788823b4b8c08e8de125ca00bc2518623002602b43e0816d203244246ee82ab8c7237c208ec1bb1bda00bc2518021004e29ac08e8103110a42dc87480d083774b1496c4173a3a637c20b6c0131baa041c3e0816c823b004c6ea8107005e047419d833d067237746f28ddf0946188c53187cb16ed04760098dd5015a041c0178021004e29ac63180d92592036c07f8d1f1bb206240f6880500fe375c08f812107e9046e1d6829c802705cc0098df3068a0d2c08c811b0809004e0b980131bc20ce419d8ddf1bba04743f481bb0c46238a0ddc11d0fd205cc0098de10676377419c8ddf049e4a940b980d7221d047608c8dd702e6004c6f083391bbe0cec6ee824f077e035c0568107005e429c3e982ed037619a4336858709a237aa009c11d1bd2004c6ee817301ae00bc15584a2823b004c6ee92c51a3e018408c8dd702e60d1c6f283411bbe4b94061810714d6140474981cb023a11142248dd922fa378a08ed2e50f5e4632009d2e506ae37bc28183bf00ca04646eb807f015a426c41087b720d204746f486290026017a08ec17301ae047408d802f18c60fd644e8df0877f04646eb81f71bde0d5e96292ae82e704646eb844d1bd205cc0fb92b282e7009c0108a6b02e603641df8dd903720d5c6f990271bc21b9c27b80db0c8637942608ddd0232375c03f856307e90efe1ab8df30c7a0efa2b1c44d1bd205cc0179160877f04646eb81eb02e611346f4802f22c213046ee80650232375c03f80ad004e0084535817301b2036c3da907f089a37a41df8deb023a046c083802f18c618546ef81bb0b0e1344341925c889b0d5c6f98027004229ac0b980d901b613046ee81191bae01fc05686290a024b046ec81eb2376191a009c01309390efe1ab8df309fa009c0108a6b02e6036406d84c11bba019408c8dd700fe046c0568107077e37a4816844d1bdd0efe1ab8df30982377431485ae86af046408e811b18c61b7c1ab91990e510d5e2cf81730fb21b843728a6b0232046c3218de50dbe1dd46f580270042036406d8dd7015a041c1df8443088a0d8c6f0835710021f4c5cc85631bdd1f6663181190236047436f87751bd6188c8d085af1bd11dd634084028dbf167c0b98c6322d21b7a2d7c027004229ac0b980d901b6190c6f284c11bba04646eb80ad09f216bc0f592c11bb116be03f8fd307523fa22cfc027004229ac0b980d901b6) (q (ReplayFast.packedGroup 6 0xa7e350832085374a4c39c8b8505362e9214ec37f22b20f3485d8454853725dc00b80d906d601dc22a8a85079a103c59f429988d61342147c28f23f9096e217918084a31ce41288c171715094639c8251182e2db45b742518daa1b5c8c087770e72094400b840b087224e46ff8a5a84a31a8c39c870b0a321ba443a88650ce20b9420486a30a321ba443a8855077a10e421e8939126a2aec5be80d90156369407b831d0d3e2e1a0ddc7370e7206ea0fac7370e721b2c0ddcb89182e2ffa0dcc93f18050686017801f02b1060e1b6845481a301b406841738d4a1ba20b6c69f0c3d059e34a82f50d1504766c884890066180417d8105899a45ea05fc6930d42096205bc0f7015102be3508960815b1c9438e83c280431a7c1438ee880270d2c23d401183a6405a007c33f0df20de2006c4610901002e36c86e10a221a2a000c3571bc600041938de105a637c2000c021000206ec0dc400180024b1408e8021020a003c6f58dd907ee37a40568dd51a3e00346ee800b0f321f1483d88fd0c464b2c43f400f815a375496284fd09f6003a005cdd9001a37740568dd5258a347c0c4811d00420414008800107ee37a406d80730016000c6f38ff30c463a94884400da31a02b46ea92c51a3e062408e8de10042036c86b87990fe6004c0068dde8027004400083f71bd20aac7e5401180020ea40088ddd016e02b46ea802101b64b1468f87c120e100461d480b7015a375401080db258a347c8958ddb037606e46ec81891c56435a007cdf3002637ba000c00106ad003612586ac80034b1468f800f1bb6092401080db000200443cc907b053a02bc3f9800d1bc21ab46ef829f015a375435983f9053607cc6eb40af801e376c12480110f3241ec14e80010042036c9628d1f00c2059c35988688023003c6ed92c51a3e00ec056802101b61f04039400f9bc60b346f8400d80021acc0568dd5004203fc6ec81ed01b64b1468f80611b41000601080db258a347c03080ad1baa37940fc800121361fac843800d1bba0eb408d801114c500369628d1f256e02bc0568dd51bca07e49628d1f00c2008406d800110d21e640058de7001e29ac84092d302da3762005d2c51a3e00f40b94001815e37940568dd5004202fc0078081010600040068ddf1bd6002c6ed82532096379c0b9879920f6046c8958ddc82e7008406d92c51a3e003c53584b300e606e41df400b801602b46ea8de520e637741d68d2b0fda406453140af815e0d5a0b6c021018a05b20b4c16920de435a0b6d2c102e637a2068c251247d02be056829911b102b601080ad02060342056d2c51a3e07d46f4855d0aca02b43cc929f0042036c05f80bd258a347c0078c63020237640ca90d700e60a8c6ed8035093e4132056cde102da377419392c51a3e008406d84b71bda06e40578dd905461f840ca80ac815f21140fa8de90ac237bc6f0816d1bba0c9c9628d1f0042036c03081011bb206540f885d5015e08746f58de3088a11246f283b91c6e1d942d685ab0a06161c6f988fd0d9640aa0b6c00f14d605b495d817e82db00840618c6302f206846f4855d0aca096c15582ae80430084068c1bb1bd900860c181f51bd2141c03792c51a3e0fd48398ddd25ca29ac0b683411c06377c17686231fe6379c01e8021105a1e743f5807302ce418a010c1f51bd2141c1768623094611740688deb1be629ac037816d0682380c6ef866d004212f2176c0d11bd637cc0fa8de90a0e29ac037816d0682380c6ef866d20e6377412783f5064e238c3f490a705d905b60688deb010607d46f48507004201bc1fa90731bba0c9c9728a6b084218541a9816c88434b1468f862305450d4e01083f520e6377419392c51a3e4b94030800f14d622647e9800507520eb484083531ba90d066f281f903fa4ad2068d2c51a3e134c25a8de6804307d46f483411bda00840688df309fa4b9a1a0c4231bde0fd48398ddd064e4b949628d1f08420d046f281f51bd201bc27b84f11be637ac045916681a329ac0fa8de900de00846f984fd1bd6422c27783f520e6377419392e5258a347c21083411bca380c0684021884637bc1fa90731bba0c9c97292c51a3e10841a08de503ea37a4037802122cd108e1fa90731bba0c9c97292c51a3e10841a08de503ea37a40378a6b09ea140c27d8ded1be637ac1a5908a884307d46f485611bde13d428184211bd9059e1d4800f14d606040b392d087ef13e41fb8dea8843060c6f943f7983a37b49628d1f0952417a1fac11d1bc10efe9698dd886a706040bf43419baa07e487142a3895e12d497041ab8be6187a0c1cdf1258a347c28584b5095e379c6f486331fe105c600b928a824711a446d411d8d6237c2087c463093902be0f88d208157040c85b4013802e00845358013067e43e2010c00f00520064015808b1bd637c427c8de90c663842009cdd91a3e378400984ef14d603640108ddd015602bc210810f23861b8432292ac821f0ea46ec8d1f0026059405b84ef14d6173c087858712aa375c3e490d0815f37942248d1f031202bc05c912b1be2376c31a83531f964b0a087c4ef14d6318c2e788bb1bd613e46f48645144a0abc08e86e08157376468f80211bba13bc009816518c61ddc0878d7d015622ec6f584f91bd2191451282af229204760d592030e8e282a055c9550156375a087ca6b0605) (ReplayFast.packedGroup 6 0x162427d87b8825709dc1428032825324d494d812b02522cea49aca07137204c44ef42a183f20a82495ce6b030a3a62493c5f30fc7198c94c432f86660cbc7a4426f8b9609ba0a6c407034104f609e814d006507ae0f587e28027040400947898e761e22491d1290919225634b8f7e82370ccc08d406b80d6225248cc72f20ad10b6347842c80471814011490f89f23a123d7c1030f5d013e2e8804e8ebf19943af48e38c8a3942007c103001d23661f28c6491770f544f348a98bf24a4212bc25724b522661b6926a91130674940487f8a22462243dc187238d21ce0e691b080db01b48d9422387ae088a434c69b177121263a58e78908b01f470448258a6a4392410c43b20c901a603491048793145c1e4481589ee4982408c22f1255033e1c080ce860f48e418348058b923bf23f9c6991de51a2e342868b0a2a22a236dc6db05c11fb629a90470b3a07223f1c0df1ab51dd60d38e748eb703846bf47598412380a3a1c5992019197e32f84af0956129c6dc465f8cbe12d42588dc28cbf3eb425b8db4875f054c0a08aca83430ebc5b281a10afe2d2a326c69f0ec516de35190f28b670d3c28c86ee891b3f7c12c446f87aa19ea1fdc6a107f63d0489e43af8e560eba1eec6c11b6d0ebe0d08fdf0fc506860d08b6507ba0fb41d788d087bb06849078b64875f06845b28745075e06845b287590eb616943f98b630cbe198c1ee8b5b16a616dc5b3903509561dd21fbd21b23e106861d781a10fd90f2e350919e836712343ab41a18fe62d8c1d785a509861aa45ad889b08261a8c491892703660f2c5278411155e47141b283eb08b21d0c1fb89512406016c0d089c087ef248c29a85530aa206841fb805b22a10f2e11891f108b20ae41b2835f06e20b4c2d9864c83671fcc5b183af0b4a130c3548b5b2182223441e889b08261d9449189271652243c1c388d107fe06cc0e183cb1682349459b43cb8ea20ab41c383cb07fe0ff408c846e8b370ab479843af875e2ca42cd8e5316c9166e2cd83af16521f9c3a1872f10211d0e40289da875f166c4ed874316ca0ebc8cf88058afa2cda1d7c7f316c60ebc5b3874316ca1cd43ab88930f2a47e47e688048e8720543a190dc902b47e41d78b6716b6208440a8b6490431fcc5b1873b0eae224c3ca90de902b1fcc5b18b670d521cec36f8dc1121d166e2cd85e09023293c2088763100b1a84557459b845620121d7c5df0a321fcc1d78927124632742f085df2106004e2858012875f2d8c2cd877d0efe2d9439986a3075d201611b88d08dab1b542a847fb9fce16721a4c34905c11fce4908b650af239fc59b47ed8b762d9a3f1caaf0822096452747d98d3e0d942c647d38d623f2c1fe47cb8f9630dc3558c3a8f971a9c3548c328f8330e461f86a518791ed603e806101ba3a8a3d7c50b23451e76124830d01c201043f147898bde1aac31641bf8b8e06fa3bac5eb1e1648ec72047738d4e2af46cf47118d161a141a286e08dbf21cc37446d787b60f3c0ae446f8e5e1d4c29a908d21ca1544698846e8dab177c7fa85e08d8b15b40888f2e8d870bec13143d98cc60f62359c2d90d630d1c15746ad8412110a341c26511cd19fe212838712d119f6215867b8b5a445a0d5c691035519e62e291168c8f171429e91ee875f0ebc374463d820a1c8c93140ad815a192a31ad11322ad0d2e1a5821103c6021c00b86350c7a1ddc108864703c518d631a8761002e0d2c108877703c6021c28b8ec711760fe48b24635802e18d494287628cb70dc422d4647838642d2321c1ed043518f68e185e68c6b35348b346158322453a2ebc1911c0d173e3a485bf0b5f1b543bc45ad88ae11540da877a8533143c14c406f80de2c82006c4fd001916ae00e802d02b516a60618f208b3f00b40188c99092d15960a8813f1595158e02d91528a83197c72445058e921df227fc4fb0baa16a2277c4fb0ff5130602c805503c912060308327210111ee08b8f2a889b16e42f285070ad10f461ed83d088471a548a54421822607221fbc11303fe07221fac3df18250f461568ec287831c547ef43bf8c0204121dcc3e512310e8e34a82f5063d0d5e42a88070e221822147c151051d0d4e0a891fc86831aec3bd42ed86c23a1a155c69b06da1c2214dc6bf22c5094624885548373456402c918480eb0dfc1e8814b0745013e02781b92105013e39b87390e6a1ccc4c18c07171e30344c28585141a05e41568fdd07b647b42b689c7078216e424f838900ea013c0d8867b05b107d621291f0835f14fc24f856c809f016402781ae83770dfc1e889c6837306e439a81bb168a1ce45c781f507aa2eea0fac7350e6e303439c8b8f055a0e1c39a8739171e271c0fa41bb8e721cd45c783cf0e6a1cdc60681bb182a1b0c3628739171e26144c1873306fe0ab432e83c3078e493c0bd91830dda3e1a0ddc7390e6a2e3c1bf8731130a1cdc6068983037617e47488b0f04a21bb480942518e721cd41e78b8e83771b9439c8735171e261439b8c0d13063eec0dd873503eb161450641bb86fe05e41e889c712d219148b38568837307d40dd86c10372094414d873908722e1214dc1f503761b040dc825118021ce45c286a30e160a6c15586eb10ea219493c867085571ccc1518ae9053a0d445da42a3850624c214dc1bb0dae07d436081b904a21b5459f829b1f2d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2caa312c4250c493bce29a8570837f14f40df4ec7809a1552566c2f30635279e21a843701b1171e3b087088b7b1a644f3449182ae3b1a09ec4910aa61544244813c892314e46ad813d0922155a1d7c723075e154a1e4c5bd0b8e0f22537ca6f08222b3276bc21101b12a3e2078a8e9d93365c28b8db68efb16ec3be4ec7828600ca761cea314dd02b63a8833d067e02b21c5c38b1ef13afe7948b329d73145c03b467b885e19ea758c42507aa3afa752cf6d14dd3a8e205840f164901d614480749d3714945b380af1f463a2a74cc3df18260e048148279051242b4398847b1d262d0c2b285f9028604ec7464e9388f6416a748c53f1685196e11c865a9d1b0e0481483df1d0f0a248198c131d0b044c0ad489b84621cd444d85e70826146485c834f125d39e676686e8970b0fac5c24e6b8606382a20ec6e9065203bc20e4e5987d6358a72bc3eb1b6939462fc89188dab14d436a899e9c9716c452d4b7d8a4a179a4c2d053130926d61328d228fcf1a9c43c43f78462233c1fb87e691372df444d46cd8d9a1b3c06c434d88561d346cb8db7136a487a154c2a9069939261f591c48cf71d341eb867a9c8343643bd4e2b90a6216c427467d8e9219f2691c47d1a4538a629a8b428efb1df43bc4e2786b20d9c06c4e17818a035411d4e09837a3782702c5cb01b1380e28584e68b5f1d2c2e585ae82ab055460945b38b663a2a5b7c38116dd37661538e268f031b743c04349867e0d22101c0c701a6035410482031be613840f144e3841245521b1c5c106c640dc6ec43778b560e921b1c37706c637642714dffa29a379e1b88de68b6b392c0e4838f223d11de2da8476950709645164017802e2a0a59fc017167d2ca600b8b28961f005c5874545802e151233ec0170cf91df600b877c9643005c5904b4b802e2d2a4c2c017130904ae00b812a827b005c09e4a25802e2892345c0170d150ebe00b83ae8027005c0094759802e1d621fbc01707ed19ee00b867a87f7005c1fd4df7802e3d3231ac0170c69167e00b859e88f7005c23d4df3802e37fa565c01715952d0e00b8b428acb005c2b2429b802e0a6a6f8c017247d37be00b904a8157005c0554d5d802e357203bc01700ed2e0e00b8b829183005c4604ded802e47826f5c01722b537a600b8f049bcf005c87a4de5802e385a6e8c0171ba1378e00b91a69bc3005c87d4433802e10ca6efc01720d5377600b91ea9bb7005c92c4dd9802e40f20dac0170369375e00b920a9bab005c76b4bc1802e2f02140c01705010fa600b83e893f7005c4fd4aa7802e2a9a181c0170605148e00b85228713005c1c449c9802e2722376c0170dd9372e00b913c9b8f005c7c54c99802e32626c9c0171b25370e00b90e89b73005c70146f1802e1bc26dac01724190dbe00b836e9b53005c8dc4da1802e47626c8c017236d35fe00b90f69afb005c8b34d7b802e45aa6bbc01721f10d8e00b836281b3005c06c4033802e00ca6adc0171f9d353613288169a43367c48a847d04ca348269fc1c3219134e61c083e5242902fe05f89969a633f7c89480229a5b005c053921d1d16448c84481e488df1d342374147828e4872695c36516cd11be00b842f08dd349635080a7063d21e63ca88790dd53486745912316ce040c78a4d1f8d76420a2d6c0170e9a16b264ed01d08b52e962ac8ba498cb1cb48944c63802e498c0e391ef099a1a3c1fc86350d12459c2948c3d813213a260fc2f5210a059a08ec017023a12446c848cd919a3c3260ecc97182b03d41bc481787ca404a082c10507f2498a082c693099a041434485f9102d30368f78723099a04141fc85a0980f10e481d4c038e52300600b911297ff04ec5dc4bbb8d9645725dcc0171a712ed604d8a848e3f1a3c8b64477a22e1c5438f859d0ec61a6474d446d85e6029c5da846d08ee46aa5dac0171dae00cc1fc8f02974b1b2c6e54b998d3a13b25c7c1ff03ae08ea5c5c4890aa105a6073816895e7005c0a88af287c30f8411b845685230a441904b898d26265a5c3c79520c21ba25c2c22908b52df62d287e696ef05542aa4b6f8506473a0d9c7370d4a06ca5b3c0a7053d2d9628c892e96c717ac9254591845a16425adc69523e6261a555caa31e862aaa29bc5371fa92ac651e840f156119f6215914d0cf922ae4558dcf1af63efa5a9c7c11f5122ae45590c71b8d2d2e39691071e092d162209292907f20fc5544b418ec21c0259fc0871d912cee24b8b378d3a3ac2594c0871fb62c3c2104b219d223dea587c7290a8b15142a1803295d311dc72b477d8efa178400985de957b35dc8ce861e95771d5c446886503660c0433847138e6e1c4a196c1670a2225ea174c66705c5093e127832d05d12abe4398f3f00e52a2e6d486e71b9d2a1617a90c482df07e41d6816f02352a0e0448e2894d7030406a852c94c710ac1fe4a5b8a7a15aa527cbfd0aee307a512d13d133501ce01c80e5031e01ca506c1030a591f063e587c08b5b365c21783cd0b59279e29289db8e1213a407a865093830bd48b749858e4e14e429d86ed239d260e39087250c951946274865109c925de070907492d325a42c0857b166125a64ea857313a52586251857092ab1d2c234826f09452546730908f213d24fe5458575150524e614383692242225426f8320926b05744128158850b0174870427780fe) (ReplayFast.packedGroup 6 0x2dee1758d3905d622fc5bd8bc51d522dec6a6c7390816101c6948a4a978b1ce48c7847d080e287c7574b7b8e72101c4f98b7d208e1a644cb8b33966615d45a348bf96f60bac40b88be96f72f145bd8a6f0e720bac45f8d218eae223442a8d4d12292f1645f8bbda4e60baa5bdc2eb1a7222fa4f9c757111a219442a9028917f27cc5169119177a0bac1158d41117e27cc39c8757178a2dec76e4bc580462f125e4c0231ed12ef654189f3916a27cc39c8ec3143e11f48c7901693e722fc1759047177a08ac6a086a10e721d5c44989f31a522f145bd8bc893e727cc5d44bbd917e0bac39c8757111a219442a8d21177a40a62f69029143d2ef62ba8bbc939314f44e44d218eae223442a90471a422ea245fc8bf145a22fc1758b7d150522fe49c8e7f05d622fc39c8ec3202f34a475448bfa08e2df445f4ad38eae222c7eb8f9f24ae2b4a7c7c69b011202147c7831c8b1b0b941a7858c96f7222c7eb88930f2a1a9c9288b7b0dd13ba669c82ea828f08ac0a348178516205a6ead1cb0cde4704198924489c73754271803296fb08ac5be4acd9bee1c12534c0bd01920de24f9cbaf0fce2eca4f2c40f14d10e361c682f313c7100c52a8420937f00c41b4812b0d362b324dbcf411dd126be1dc8a828c9b0ee4175c2eb14060bac2c289f30c9a102c4db464d8fae0532175c5850c9a0bac2bc89e485d719342c289e305d6102c4d742eb8b0a19344f187d705d5193632690170b0a19344df89ab0fae38662048407137926fe3268585137e10344e887d7136126b62058407135927c62058e188c9b35944f885850c9a40dc2bc89d2a06f101c4f849d593a615d44ea464d8e721cbc2038aef0c9a275a816c57f13a93fb62038b3093e327b42c287390e5e193457789f09e2717c448c4a5394a6266477bc153028237b2271c1c109c628922d9c5b316cd28be5178fec956f40b477b8b10947340dc55b8b1090db3c4c0ad462b945a10244368f8714721a940b984a50c5538162e68e048b5316a46d45037880e45c281ac661224128be2058409145d40b62038b778816290a4c2c98516ed26ae205840913553cc64cc8f111e62294a6eec0d71bb90946393825097ff0e045ff49398cc224e2056c33b01591df63a5877c8b3f00a42cf4c9998ce32626ebc52513d509be3a5826e98cf17d4633479d864e1e72240d14d1bad039e07384809bbb032c6ee482181a620820dbc1f7036d167e00e859e89ff07c427f502b81d64b1a08ec8b7023923068a688c0a01b0404953454da29a1532576d00d15d9378e8a68de285030a047df5029922a11f41328e5e956f103455b4e5f9a4a397c891500d8af215fc56d4e9999563a627c3cf872019409e6558fdca01b359480687d7202f2b2420489ed8af216144f6500d9aca32ac1c08fdd159215e4208840914d115c62b889309feb19649204b438aca04fc5a149b1936210444df4fed94ae104455b4b378cb22cda568c69d0c3529ce7f68ad1082229ca7f6c409081628ea74fc6a1013e3a7a5b2c34f16c93766153826296873a4c6ec8b429fa329547e84fe9a1821f9c4494a098af216145044fdd8e6214d44cf882502862d0a3adc07d0eb53f6e65583811826050c7144d378bf649da5abcd370a7a2d0a2b8c37f0ea20f3c15683c70e6205ec5ab86ec853340ac14c85709fa70a2402d83a69f0f32ac7c3456387021cc48a98563051247f2128c3830922094455341458afe16140a24e799cf238327b5c43d08761bc2743ce872025376e21e8dab0a0914ee1f28aa71bb514e61ef87270a7614e45dc45cb85ca098a219cdad0b9610ca782c42b1c812c9e7829091164d3c6e1538f1a9bb7376c0168bb89e5f26848e5899097ff0f945ff8c129e370bcc1314a478856141241fc83f08223dac5234b13962a15d45894e5986ca3962752d1812392420a613c6a7184d2c6678d840f163137661798dd8955f16245574ea39d463a922d0c1c51ce616843938daa9ce707142d14d71804a168256bcd711ce50d8e3bb8362959f1c8c7978dec94f32b5c53c4a71959e28e42048a70959f102c5674fcf8422115a7d7cfbf051209e47d74fcd881a06827dfc39f074e05445534faf95e62a9c1d04fad842208342b44ad788163eb253cca7908222b5a7d6c40914811ab61c090131f521ab48194fa98702404c8e883fc9f47034c17e8fa286ef0e0c1bb4fa388524752519c40f14652a862088aa092731a6c49c45b5841616d21dcc28b077138a63978e289f2f012c16e4f438e6a1daa59bc28b166d2dee2d285190ff129365588a4d1e85220e8ea90330412220a58ecb7b080e2c724e4cf0d13920c1a7c5c6ed23f93e1e1f287310702404c6098279051204ec5658e92962f2c5c5b94f7f818a0de2633c48b18cd3dee3cb815a9bc3378481b43b785c60edc16e4d958b8a365221fc43f0d9238027bcc5bb0bc53db62e291ac9e9b356c2a84a4d8722103455841f59e9a2ab4593841107aa07d45264f4d955a104412c8a4c9e8710445284f41851a09ec0194f3f90ca3832148c69f05213cc62fa85f709213cbe0a085549e570a2c4984f298ea63eba0c1d1450556004c0c14f218a52148406c4f15a322139a789d03f0f2d2d862068b6094df28dc5374f05880e2c9a781c6a31c01281681f8a04946f102c2048a36959f10445674efd8ea61cbc944928f232e)) (q (ReplayFast.packedGroup 6 0xe0402c845700dd14ee5fd8bf117ed132e1a8887688af469422b838280df32ac08e83c717fe411469c805900de1d141fa44579b563cb2227c76b0ed242bc3d985a71e4a2e4a054ccab023a2ffc0178d3907020f1c02c8a6109921ab4069838280df32ac609803108f60e043988f6f0ace1ca42ff86ad01861d8c05486991ff201ba1facaed081223b21f7cbf90d4e2ff21f0c40b153d0f7e3338b52878f0a245e14217942e085c4fb43a7a34a0e0a08eccab20ce04741d383811d0d0e9e8098c1304f20a242488d5b17150476833811c873f266c06a8dab12c104768098289023a09e402c873114be2a9c01983a11526044c1ff8a2515c23eb21cdc9ab1361047608e868f233d047602c901304f20a2441c802f07020e6c0ad804b018204721cdc059202609e414582890702304c7ed87311ab620e42ff87290e8a199c3e9802f05c2428c1c2811d823a0e0a1c2c0d301820de21c1c1c913350c5e5ec913307fd0b8e3468b2085b3132c8bd42b18afa2862157c6a5184d0a765278a2a84bb36c479381891d79091640b8a9a84072e743ab415ba26e01e402683a680b30f7c609805920260b1c64e405980b2056c1ef91f10e621d8c101805907be056c85291f1067a233c32d80d90b7239aa0adc0bf00b102c651b8a7280df11e4273405980b20f7c7d280590ea601bc227829c80df016403783df0e6202c492f875306fe456412282b1078d02c68c78eb70ec501661ef806f02b6358c22d82270472016465584550e620abc141827905120e041d0847b0162369c37d83e90b721b54746868f05363d920adc37300b3473414191cd00de0f7c655815b1ac6116c1138abf00b20e843938721070a0e0c2b683df241e0a2c376849f11a10166037815b1956473402c83df1ac6116c1138abf241e0a2c13c847b11a21d3c12e415b87ea4734655806f04f2056c22785b082b70d7c03783df0cb601641f08457044e03642dc86d502b6044c6c642af99560e7c3908727074e116c359819704bb0abc2b6406f87be01bc12e83ef0e6244a46b28e8c80df01bc3a98425053901be6a5806f05b20f7c56742d9995614ec1ef849f05b20e9c1d083850dd90b6629d806f07be0abe398825100b20e6c13c8a8b0c5e18fc170425185c618e416c406f8a760f7c46c8cab04a20e9c1d08317070a01bc27384710dd90946128853b19563a6447e835f06ca428c157828b0512436c2738a6b11090abe47e83df073e0abc0378f148a77352c1288cab1d320f7c1c0839f20b209e43338ac907be0e041cf83a100b24164505853b04f248541af83710d621ebc42646b19f521ac44a083e8909b199c42642af87be2b044e4835f0cce0aba128c3df19560942157c39f05be0e0c1574acf98260f7c560839b051609e43338ac98fa60b82560c3df0d65234633388d080df3f4c0374abf832e42ac0bf4a37946e125a2acc5590bc924ae722892a956f420c2858ea49503355c2bd858515012a4e2fc8a8b9b5e3a4401945b19712109c21483030b6129ce53984b50962373a539cdbd096e3eda2d8c6b10b62178a4f7cac90ab51c1e0d6804a840708441014185830a357a358c38121263e8c21041838306398a058cd61044e0dcc4f782790e620d1c1c08523056e1ac4058870690732a9c41c4a618116132c29d418d831a3a9a52fc02f02b6304a3d7c7af115d002e00586869497016c24b41839a92060a359c39f07061aca51ccf391c360c247a44a3788d221ba506c02f003e056a4f9c0c301a608f24e4c69d091638f24d7c73119560e0458743118622490a46cc5071419234617086b108a91ace35984548aa734f46bc45399516374a244c6a70dbd094629c85510aa612240a18251177123166a988c4917f09243ce8792912b13748cf484d9b623e742568f98907312441d0481788222c2a403c6a5152509161cf83a100b209123b3c75302f2392a337cdf711291936788848f159d18ae4268756877321544328d9f24ce19ba1d7d23515962e0a175c69b05d50e5e1d7908c85d70da4156865d1f2e0c820a6c397029a29840a3c14d072e0bac3158b750772051c560462b829a0e5c5c882eb208e15d45c043b9829a1d9c1cbc14d07720e5c51743b98772053451c8397916a0e5a1dcc64d072f0bac0a683970772201c175814d072e0ee43158d39145d201e5b9840b0812297c0a38abe8c57051c01143b9829a0e5c58b8ab7147227cc39a8aef16390e5e1cb814d05d634e412c8a2e872f05342bf8b71080e2c520a6c14d077229cc5de814d077228c20a6cee90772234417588d9072e0ee40a6439787721ce4175881717a2411c5d6862b0456051c90e81a1024a1d5c1be888d1126201c41c879513920e5c5db82650a623b6c2d9481785d62df4315c3b905d6411c5d68575177d0ee6175862b102e0ee45258a2c87730bac31583b9135e0bac1158d41149628dc39c8ad3117d26be175862b149626ba315c739117e1d5c5258a371666102c449879510c229bc2f6862b143d2cce17592731792292e88c82eb149634e45998d4d117d292e1758d3916661ce452588be95df1a843b18a150ef9292e20584071d522bbc5254b33946e22fc17586a1132e1ce43ab840713e6411c4458fd716aa2ccc48f92570efa2d6251bd0cf146d2dee0448085063d28de45f82eb16f62f145168a370e7234825e2cb7d04b1) (ReplayFast.packedGroup 6 0xf9c5e9811d179a17bc5eb86a712b625645bc838115aa0a9c1cc889f05ca3cfa08ec00f051647f41c08cab0e6219647fa805b023a45dc09f825d9d222cea08ec0590152053403783e7001e008456a814d074902a602c806f07ce04741528c09054a003c02c806f07ca0e740548a2904ba45dc2be8bfa84bb102c54e40a980b201bc1f2800f074e0a2c8fe85f30702097415280a9173a1d5c1ce888b1fae0474204805b15863c9420586a3147a393409f8bc0873b16144fa42a5854a102403783e7001e047414583e51e6227ba152c05900de0f9c00780a9074e0a2c08e91fd0be60e0412e839d15aa0e9424582a4874b104453b439d873a016c24a83a5027e29e21cec05b070212541ce8fd908260ffc08983a5891600ca1cec05b0d461aa47268bc1027e29c21ccc283070201647e8835910610e0e76686ea854f28047658f0b10ca106c20c8875244a05ca152c381195601bc02c839d02a204fc5798c0104b904761c0805905060bd408e87ce84bb1b0c17d82a51fa109165ec899b041a0ffa117c5fd1e35046e16e912702360ff210bccab15e617e410b420994ee104456a411b9c6e466a007c06f07ce003c33383e500b22e240a686d90f820e041048dd300960b4416582bf1c7e3e4c8fe8f471ee60c5c02682490f3a3b4c03c811b1c6e0f7a104c059001e01bc1f38b89029a1f0436c8667096a3ee425b84af1f923fcc7e2414791fa44fc342411d86b23f42058c693233d003e08e806f07ca003c16b82cb057e02c40a391fd009a01e405e8fbb0aca3e820a3c04b028e079c1d2912d044208bc3668982828f40743ba85e6816301bc00782cb23fa016403783e5001e01341cc8079017a03044cd8fdd1d09003e05887d7001e1d3c2b1400f801e0a0c8fe806f0162003c141815107321cc46558b42801f051c058800f225a0164398838123fa09e4144903309c607047484147828e29cc058815100de0e641ce80590e6232ac2b2818905ba0a9c74941898206466c9298378828f02c40378059001e0f9c4c2811d07ca062428c814704120fd20c4c3990e623aec32f85592029003e26e806f016206240a887310bf20e643a787290a7e32ac00782a71bd10626058806f07320e7416081510bf21cc465586c31d2502c60c4828323fa02c40378399204d062612280b1031201bc1f2874f133e14d441286c5073a0e640a1825c84c71054617425d88d201643988cab1b8e132c3188acb203e098c17b8f7f05b909168c780b0842f0a9c36142098ab615ec4f440b18736062408e806f07ca0f9c02c8381041247f41418289058a0acc058825d042e436c28f8ea11105085e122821684bb082426e40b1841247f41448189016108261c0805900de0f9408e873104ba2e247ef85ab2126044c3b184d5234a0e0c06982091f21085e10b8a2713ee272c1a88f8884bb01bc1f2825d031229ca26ec73119560e048fe827905122a4a1cdc73100b20e6a007ccab07320e7402c82dd09ba0cfc2a98a73110a003c17a8a5489bb17e47d04491881629920c4c06f059a06248fe444f88162a5a0c4c05900de0f9c1f2811d059a0e64227818888e7288c51386a71455113e0ab8d89195638a20c4c37707321cc4655839b04ba062428c912907ea09161228a8087eb288c5138a1b1456085c3b942458af6102c5d8423f947e102c56a42179436121450341898cbe18bc31b81891ef61e5c34986a100a6177c849821509cd062627680531515047603783e507ce01641228189059604743eb8a0a823b085c398838123fa01343ba80790182266c29b811d018a199c8948b8b029a1f042518fc909563f1210bc38123fa013403c8e8524d9062639889230e6201bc1f3805907ca09143338381042e47f41419129029a40cc5ec8188842f0e043338731062e0e6c8948189847e1b643e08f371ba63b4c0c4821713710e6e894814c848b016403783e5048a0b2c398838123fa013403c80c11336248c08980c116ae07220c2c92b030a3512122c473070209145b78e5104b109161c08cab08e60fd403783e700b20f9448c8e510bfa17ec24884cb23fa099414182c520662f640e3919f0aae11f426e814d047e29bc307824510a629e451786a31fae1cf42274245848a14e4495839a899732ac2488f8a88e701bc1f383e514150fd603783e707ca0b345058d8919560e048fe81571c5109765068a4a82b7055c7a640bfa03a11ca054c28b0cb23662037cd4b07ea0e048098c1300de485c18b8059017e3aec1458265242a055405481470d5a030c0ad920f0cce1f0412e84ca81530e04037901319563ebc1fa9217051648549078667115e0fd402c80a88997289c50d8a071396132c4fb44739cea179a1fac06f0e6232ac1c0901318263ebc144813f1d2109d60e18543099e168a054c11d02b602a205fc0bf00dd09c629d8b5d17d50016138800504e90e9e14581aa869318cc333411d8186031437040a986921b847bf86da80df0164398811d19560e0469c8bff005e02a403791290d5a034c1d3406f87021cc4655811d17fe01bc8cb8473015200bc69c805907ea22bc35680d30706157c2ce43f580de32ac08e8bff07021cc423a8cab023a2ffc03784730152167402c811d1a7232ac5ff806f0e620e0401791970c821454822838301a61b843af83f488af2e345f4406f815232ac08e8bff005e))) (q (q (ReplayFast.packedGroup 6 0xf9e5b68e80874322641d0886887cb15e4575438b871605821f0c3730cba3b521efc029137d0b662ff82d887a71c9c59443cf817a37820fac00f03e909de007914083ef07dc13b434d869a388a1e4c5cd07910416631810518190f1e04383fa842f085c2069096842f085c52043a79bc203621d2c2f513260c621d0c42b05de47d44e18da90d8e04ec7f0439f8d2a1f3c1d18ef1010a02841cd83e9065a1c9460081c1130d0e767f086a310c50e6e17a8c1f0802450c2888e0887331a5417a897b14aa1b34005438d8eaa46fc2068aec87031d54787437b887238047a88e4086ef15e413843538e463bdc2aa43178d522a62171c3d5084a4712158d04720590a9e1728712854b08c4151c42b1bfe390a147c579049d0a2e21584592046270c6d442838e96390211fc23f149109be215874b131a36b42e285b4849f28cc7c642458af22ce211fc411081e2aa2117c74b0cf1085e2078ab482db170406c41638a9245d20aac575056105466f68b0e8297418c854824e827f3f5478b856a8277142c284877e823b04ec0a58032823738ac48a40d18da61b4406c40758d1e34ca037c4312199003e03a8cab0ae201d4007806f07ce3712037c00f070232ac03a87311a6e0344037811b050608bc57991fc82371cc403a8381001e34dc65580d100de1bcc08d91fd042e159457982591bb20bdc2dd85cf060637ca08dccab1f5e0e0403a86ed027e464a068c00f0b8a058c00780d10e620e0429e8f3d0b8a2f64802406f801e01bc6b283810e6201d469b80d10e9232ac08e85f90d961e5c3948bb9174a3c7c16087e481a301d43a4838119561cc41f28d3917fe484c1e39013182600c42fd816d135e046a037c05923fa0a0c037407580ea0f4c03a83e71ffa003a067c30309d101d60688f2b054601d402c8731019e44a414540cf80ea034415180ce81a31cc48b4800f070232ac398874b01a2484c379815105060a3c74f80a716ce349490a91fd0746368c1ac8e2705e611b41228e05180a403a0a8c0d12232003c1c08731171208fc12c83a102aa054413740d1801e1d2c88c838119561cc406882831a721a8474f91fd062e0a94153886d014a016c190831f06b238147208779087a1bc46c08e02854f0a943a585351b2a3cf41c689e30c060bbc8cb8e051de50a9632382f513c50a4629e8f3c8517008c2ed426f8e962adc7528f790cce454c137901d11550a2634c86bb1a8e3c8456642798926187a08ec11d228e16ac08d423f847e0962122d131219604448bf80d301aa1e0211fd1810b762adc40885e280df01d403740d180ea033e02c806e80eb1cc403a8059054647a40a6407580ea3cac03a828b00b21cc4007814d092a0e9c6cc85f30916124c553901323fa0b043618033022e3cf203ac0591f0e01d2054cf2109c901d61cd8753047e304c809837f01a240cc0898cab04f21cc403a80a91be2463c12240a98ea6353c21a837f202609e405480cf04b2148c2f3424581a20e6c11f87531826404c1bf9033022632ac144827900661cc48cb847b251a3a120adc29b0d0d00ae01584971f65055e122900a828700cc267863480eb01647c3839b047e01d41bf875320a224c413c814302ae00ac3018dc8828708fc1cd8075126209e4828814306fe37242ff84ca82af050c0ab873100663dbc0ad407580b23e1c1cd837f047e1d5439880d105221b6403a87531956404c6a78a05177240c423c86671ada280a03ac0d107360dfc11f87311b3a01d4655901318262ffc13c811b0a8a1d4c8cb928c852303441cd823f1f5503461cd837f047e1cc46559013182609e414480d105c611ec2ff8f29180103463a68439219236cc1e2811301a215348cb82b5056e154a12ec5170e2109163918fb0847f01641e78b8902990826365908282db17fc3a486cb232e3c7c15b8648827f0b3415988a8823b278c130811ba1261084054c0d305fa2952007cd4b001d01be11f84090411003e152806f07ce0164054814d001e2f5461f8ba118761f0461b8f250bde227c4328a1d249a0e62007c00f023645dc02c80a9029a01bc1f283e7023a2b745fe411d80b201bc08d800f05160d4c65591fd027e37b41c0922b023a1a7c122847f15e60a4423481db13363eb41ff411d80b201bc1f3800f051602a4655811d02360d4c8fe813f1bda05b4915814d0f820a9c12e828b06a632ac8fe813f1bda0e0402c814d19321cec3b588a30f2a227c432828b07ce0b0492a8b09091645cc2e58af284bb105477c416d801e0a2c8fe813f22ee0d4c1c08cab0e62196412e8ff48237047402c80a9029a01bc1f383e1023a003c14591fd07020164054806f07ca0f9c152811b00b6123c0b6424585e60e620b6c14d1d0a0ffc201841305ca05b4765889f10ca45cc227416d829a102c548411b801e0a2c79880a900b2053403783e7054a04741c0800f05160f941bb87d3023605b420a8490823701bc1f2800f05160ddc8fe838101520164398861d1fee1c8c38e869f10763a14026811a82db003c14591fd00de0f945068377015201641f382a507020914169837b02da0a44391871d00a63a141cf437b829a1f048498e8500a60a9c39d86df0a322e62153c14d1a4d0a9659b800e823b0164037800f0152053408e805907ce45dc5d883e506f5047602c80a9029a01bc1f38a7708220164054814d00de) (ReplayFast.packedGroup 6 0x231423bc47723e23fe223bc21108ee35ea23dce5b08f50d2e6be8085069511ee11483eb0a263f3c6f3447988aa096223bc087019636420dbc10b0b1206da22ac3d5084a115434983d51c761d8c15ec2bd19e505a60848168876b0ed483c42b18eaa0ac2236c3f903c50ac615891be8357124c0d58f3a889f43cc0a6443d829a42f4389418387da19940c1429d8be21964568415582aa0a7221dc3271c8d10de6ed8fb4886b079c0f1811324fd0d5e6c78356886302e40a640a38146433c129805d00aa375a051d1db0112028c79090cf037a130412940a38d32028c867825384a6003c14b442184d6003c58d441ba4e22c6a20cc19322e910462898b2b203e43ba205c50b0dc10fee442865287cf01e42a38ec685271c8c1498d5a87cb1a5c330905d1ece319c01943e388d23d021efc3870c32186c02e8b20878f3c844f543898916124c1c443c18d5230aa1dacd6b1e65056e1c383690d362a148eb898705ea026c21b812b02b50e661c391d706fa261c21a812b07320d9c5da412b8bfe0704600812b01420e8a1d7c40f13710e9e1c391d686f70e1c1be837a873b015405b439ba4ea2f321c6c6991e420e3455c8f64871b1a6479080d90fe619421bec3870872475a1b5c3df00650ac62c282b086af0e1c1d743198dfa13a2178c71b1fbd0b9e2208f20854b006401540758d7601d41a0877904223c82144ca01034108b600782888147028c771421f81720534349919f001e02e410f89ed080e0f9210fc0b9029a02c410f80a70459087e10f80b9001e0a2e2bc9222845b0604116425d84ba1a12116c2ff150a0e8c16282c9058e08b2136c6931fce0a2a116cdb102c638c205cc00f017105560aa91fa817302e410fc72f1a6202c205cc0b1017209b4105c6a11a8647747ef871b08561bcc18591171d721dea05cc6050162082c13682a5043e1a8405383651dd6361413280b9111a215448a81a106ae04945cf91db1a4634b205cd0c10eae1ce405c421f84521dc4116821f0d42029c1b28eeb1b0a0bc406c84c7224602bc6ef88af1df50a96058826d014e078c15283f91d1d0a96058826d014e1a8415242d987362a12152c3651dd6114c1f58f008517133478642898eaa2624206826f93aa15f42c18b3084db0e34105c0b104da082c058802322521c5413785bf0b820a92137c8cf1c1618ec28f8de484db02c413680a70d4208c472c8f011dd509b613680b10af209bc2068ae311362b9a137c24511362cf2136c0b104623d8c2928699119e0dcc7b290b91afa02741a5424f87c60fa2068c0d12285082e1b2842b217102e62bf8b948163003c058814d017228b45dd81770d062c620bbc69305ea0e8c052809f05b202146e58de314aa3dac06884c70d1102e6058814d017205dc73487390eae224c3ca8a2d14ea0bd416c820b1fb21bac209834f23ae0f1c200420b945a1a8c354915d163105de0bb840f0162101c52b417781622ddc58840b98162053405c817705ea0e948bc843d0876131c14441778162053405c816785ea23240bb871b1fa102e651680b1801e02c4350919f017102c605c872f016219a40b3821704de449205cc0b104160e74127831901721a842f6826d0e723f94132842b051509b62078a5881730bfc2f6836b0e720df43ab8fe5143e2234445826d04d2120c43288811012472c2988533076a1e1c6ea87f7105a12ec05c84fd05ce19c21b5c40f0aea2972145c3651c923bac22c89f305150c66127839d041602c458987390d4210ac18c86a31b590c663ab888d10ca224c215914d0bda19c443182e506d60d6c7028318849f082c205824f01620e9c6978aa0874f02c46978a42873b082c1ce8167081e24fa1cec16701622cf47408d288417082c2158477229a0e741d3824e84170e9c105816717e50e9e5b6820b0162059c2078d2f14cd082e058816707ce0e9c59e842b04162ce43ab8893049e1a841e08d5110f10e9e05883e71a510e761e09117104217042df83a6841710ac8a691690e2a445c1b1877a816302c4350919f01620e7410583fb081e2a1c2ba8a7c87f7059c2078b6d15310e7605881a104171a846ac87630e361c5c1fd40b1841602c471a420b84160e74205c40d081e28d4127439d907e082e0b3839d0816085c215914d04163ef2205c40d073b059c0d08d59042e082e89487150e361a4c215902f14c60c2c88b877b041639f434083030472033c272865708b1059e00781670796102c0b390c111261a843f3839d111a215448a8265082210642078b388833102c39a8d28873b059c350919f2182102c0b388930d421f9c4468855122a0994208839d151215d453f44118d4235241b6889910d2218c177809f0d463f848a285210df60fa438d91f5167e0ffa1cec7350816059c86088930d421f9c1ce8d2914fd0e76350836d0a4a0e72205c00f08160684207840b02ce0f2c2bc8a7c82cf003c222816708221064860888d10aa24542f688930f2a219420d8ab08833102c71a4411882211142058167001e43044498795111a219442a8419147628f42f6891508371a9c73c92688833430444688550e6a10340d08a510bda24543538aba82cf003c0b3440b801e102a147c6a322b9059e73f828e820b13340b38c1f0e460412205c693233e356489487170e360a3c1fdc2f523ae0cb491783e887eb0bd48ae86cf1fa1)) (q (ReplayFast.packedGroup 6 0x3d7c16786611c723ce422b847505e209ac576415f94163d547ae8569200a2bdc2ea8fef138e36ec22b821f090a2f8a0a3c029023b12c47aa402980523d5c0c3802900b602f403c81990ad200a47ab819100b602b408e800f02c202f47fc875f0c1a3c3a08ec0291eae02b401b802d004e00bc08b811102263a9c77381f3225e421c3ef856d0e8a282c08e91bf095e362c80e8f1d09563d6c26f8e1b039e037c20382188273137c70d402980b602b466390db032e3b9c01480bb020e04540888ea7027217c46d7413983e611a401b88fd16563d647ae912f0b121f2205dc00f233900a6056805b08d2436c05d8029004e34ec70886551ebd02ee056805b21b611a445a869d017a331c05d81390c261e5c80f80d50a1a1a2c12c4139817a04e444b80ad00b6436c0a3861105bd051e08b811500b6436c34e8cc70f2e186c31b8123028e3d8479e8745219e0ddc3e040bb815a016c86d8469050222d40cb8ee700fe00dc019815f07c6167c0918f61044240740cc82d51e3a198c1f284111d4e3d2c5768fef1eba018c19580bb1eb508861f182470c0a362c11083e511b20792110cd8b1e723d2c1398e1b0403137c0f2c4b71eb5065e056819380b6436c04381131bda11a434e819303b626dc63d419380b6436c34e800f157902b60568f5b03263d5c0cb8ea70363018c25884b71eaa3d7c6c582cf05aa048c80e8f391e963d8478e80ef09ee0cac37385d903da1d6c70d84d90f22020c7ac4197815a3d6c05e84b1096e3d546c5854f03320f9a0c9c0ad032312ac7ad418d861a058a0c3c4af1b1505fe0cc90fc824b3c7475381ed01be00dc0d882cf05aa3ce47a580411cc20c343d387a32022421c8158325225e3d4c2608f48815b22548c74037817a06040c88f1d094a3d6c0568d8b031a064c1008e6d032e1d4c01b8243209e282c29a8ddd1cfe443201bc00f03223c742528f5b015a362c0c681931cda065c05e8181040204440bf8cc70ec63d3c0e581250bba3d7477384ed1c3600dc06e8eed1eaa11fc7328f5882ff08ec02c8934824b38ec5c740ad894a3d6c0c090fd015a04942ab804d001e0792092c0ad094a3d6c0c08e751cda003c2c2920f025102b60c88f1d094a3d6c092818121fa3d5405e822109aa39b40c38ea71bfa01e400d801f02fe13bc7f585071b4214440568da68a2312947ad818121fa13542ab80bd226e3ce490784ed1c36331c16a8f4b1fbe140e18689ee89df129c7ab4125894a3d6c0c081251cea39b20f2c15d02b2045c2a84125894a3d6c0c090fd024a064478e81871d4e3ffc2ab888909da07945ec904f141513b62528f5b09c31384271ccc70ec512962528181009612940c88f1d198e138c8108e6c89cf331c89d44e38326362a252c4a51eaa060405e854709bb12dc6c544a59c36038c0c080bd094a12cc7ab8d8b1ebe0b3c03c82d51e72007c7a5830d1cc2236c3d58f610f1e0cac967419189ba064473644dd832a362c26ac181017a225a267c00f02bd04067ac8083205503c60078160817b04047ad80c5198e12dc25884ab1b163d547ab8f5f01f603c407c846902463d2c70d8f1d1ec21b9c2ec832b09aa3d7405e81f1113a133c2ae80631d4d13560808f5b096e362c07d8f4b09563d5c7af84b11eaa048c7b0832b09ee03e478e85d901e2386c03e86e701b61584753806303da1e4205ec1011eb612c47aa84b71b1601442558f5708d202f2267c1011eb613d403e80db0f2102f605e8dca820304047b080fd1b16132e25a84af1eaa3d7c0918f5689830fe4773410182023d5407e84bb896a362a249c3f91e91040607e8d8b020204fe2578f5682030314234901f02063d2c19580fd1b1603dc70d803700fa040478e8195027e1584753849309fa134c7ac449383da036c869413f81fa362c0808f1d032a040c7a5832b00c203dc70d807d01b603047ae85d50a0607c483b87b90396073c2c3813f1dcd123e647876289133c84274439b9d56243a1c8c3d519e50d6e0e18b5a8507192c327851515f5053e21c814c827706040b140d189760e441cd800f16be124c26080d1204a2fbc306857b144104ae177831c81a3003c5af849309820344177835b1b0903460958c370982034406a81bd07fe123c2008721183629ac17a851b0dba1dec260812b037a100417a84911f96123c60d83ff0e4e2e6c61c87c11ee23e9c1d68ed1041e47947e385a71815034609584c101a204ec619869523ae0bd4392800a8277034409d814f187204ac61b84c1133a306c3878c0b165a070c393859123ca170c06c414f825637d426040d1825613044ce8077018a0344141413b825630dc26084911736267425c8c1f119a30cc60580af0a320c0c60d814f187204ec03b414f8e7a169c0a7412b898204ac45a8c24825710ac21384c1133a122434a82f500161c94201812b001e124c5af4489885630e42488b9b0e7a104c0078b5f098230cc3e5887d05ca0d946c2849287074844451879510fa1dbc1c184888287071c0a144c1960a103425d44918ea6124225dc00f16bd124617184908927103c548449188aa1db2247d0b908020ce4820448b880e003c0d044838f52103472e447f88c213bc93e809088f7142476b44778e6e2d8c7a2437188fe0b541b9835f06e20fac11484771f3a0fac16a847b09563e6223fc47b07d60dcc1af83710452) (q (ReplayFast.packedGroup 6 0x13ec0f88083006e04240c5878b0f8e20ac0348d8b0202386c05d8f4b064a004c7a4803905b60c54051909c8177091c0178f59058e3ce41258f4906260bf433484bc802700bc7ac80bd06520c941958f531e923d84009850b0ba214b2034d0190f3e03c201cc6ff0dea065a014c0bb005e3d6400484fb03e2020c0018e6d006e00a46c5803901ca01a4773820721a6023604380bd064603642858f61066e0cc42498f5280d3362c0018e6d005e3d645578008805302340178f59001213ec0018e6d0baa00a40db8ee6805343f402880090b4a00bc6638087040e04640148f570a0e11a47f9901f00661fb42ae80691d06167a014c0090baa02340178f5909f607c40418037017a019c7af82cf05aa3ce47a580eb005241dc7a9832b22363d8205dc115027102360018e6d03a604e2004c213005e3d647ae800909f213f47ab808d1ec102d60018e6d0a96084c01b8ea7035a04240258ecf1c35023600180bd0996362c7af88db0ac2007c0d6807880133d7410980091ec2132c6c580b51eb600440468e1a816b00247b084cb1b1602d405d8f5303de3d74109802f1eb2020c00180bd01be3d5487e81ad041e158400b8f571e920cbc03387b71ebe1e3c16782d51e721fd47a540df80123d842658d8b1eba129c7ab81171c36158408a40b59eba084c00180ed01be03ac7ad8e1b1e960214055820f0e0d002608e8e1b000639b40e98009016a3d5208ec0091eaa3d7410982011b16023426f8f5a8013000c73680370a9612d46c5811d0012019c7ab8ecf1c36045e08b8f5e823b00bc7ac808301763d4c0f78337096a362c0018e6d094e3d5c7af81171c36037c4b887b0822f3d7410980030096158447b40bb822e3d5425d80031cda045c7aa854b1eba00dc05e80bb1ec235546be8e1b010e3b3c0858ee68177000c73681171eaa011c7ae8211017a02ec2848db91e92084c198811d1af6021c0428ee703be200c70d88a71d5904760178f591e9219b47aa8f4b1ebe0b3c79c92290ffa20bc0064117800639b405d84df1c36074c05a40bb9eb613747ae8f5b0022386c109808d800612ac025813d1ead010e448902b0ffd00460018e6d03a60042017c02f1c36136c271402f800639b401b808d01763c740e9813500223d740178ee709a63d542a580431d4e042476740438b32045a017c0bb1e3a000c73681d30022010c3df802e817704746c5813f023a362c25a80bb1ea9047608e815f000639b466380110396074477381ff029211c4286901f023e085452d81c8823f11c4286901f11fa022c016801b0242047c2b58a931095057e2778f5509a6057a038c0bd033a01e4028807082bf000c73681d5002105268d485df1ffd04d60018e6d007e00dc06f81f103a617548af411d998e399205ac0dd0023057c00882cf1ebd00467af815f1e72000c736813502163b9c04381091d4e04747ad80e3007e00dc05e82d50a8e3d2c0ce830d21863c743d585d91d2a00443c780b503e23d4c1aa8f5d1afa05220afcd8b000639b47ad80e3007e00dc6cd4135823a3d6c09a84ab01763d5a09ac11d1eb6038c0018e6d007e00dc7ac80910f4e1eb43df8835026a12dc6c584ab0ae63d5c7af900105aa048c7a581498dce3d8208ec11d1eb504f62b081ac817711ac00188fd0176267c6c58051092e049632c8f5e817712dc05d411783ce3c5a08acea70203000c736810903a600fc01b818b0f8e40643de8483026503c600180731cd900be0018e6d039a042c01b8e07005d010e0018e6d0faa4452017c4d31ea9004e05e80891afa3d740018e6d006e004c2858f1d0eb203ac0f88ee7039a162410d928710e500a60018e6d006e00442248e1b043a136408087da8007000c08b8115005e04947ab80291eaa331c2588042800700a47aa8003096a362c026918f01e104960148071894e3d52014c0291eae04f47ac84f900e23d6c26f8e1b00fa019c2578d8b1ebe05fc87e901d024904f603880bb89a63d6a038c1870053016c05e80291b1601e40cc8ea701ba06c47ad40298052386c09e846900b6000c01b8cc700e212dc7ad8ff30e9e02ec2a7929502c60bfc13b82df14724054044825f006500a626f8f5b09ba137c014901d0bcd04f6234805b000600a405e802d004e052470d8fc109be08046c58079203a04f42f2849700422caa0a4c46902223a9c0898ee703e6045c08a81070052174401b8cc702d6421c3ef81eb1e3a40746c584b700873d6c7af85071139000e02180031c3607742f380288087000c2708e1a800700a400185e700863d5406eccc71ced000e0018d8b00863d5401481d71dce37e406e84dd1eb5037611580dd00c2174401b85dd09a63d747ac84af03ee16247ab83231172141c6d0400382be000c7ad80431eaa02f4046821303c605240c3c4ab1ead052602d8193029201e2001c0431eaa05fc75381cb006e00a42e88187203a3c7432187dd0f4a1f7c84381ed02d6000c04841979ec20cac7a5418781c6037c7ad8f1d045643f2021c04301ba037c6c5815fa03a3c72021c47d00863a9c25a8d8b231e02b2021c04303961ad40e580290ba200dc80c87e1225e190c77381d71e39051e37286ff0dea3d2c7b0832b213d02b6088804d0332133a014c0291eaa12ec0a38f5b017a02b4014920f1416066480e8f1d02be3fe4284800f237e3d5466384a71eae) (ReplayFast.packedGroup 6 0x3e3c34c831d07fa027c6be87050a42279c1f4814d1dc1006e05286990b32131400d87630e360da46d583ff080636e404f85290175006e05284c9098a16640458699005a006c1c788c11b56100c6dc836f05de027c19083c7219e00a2052cd6f016a29b46b7859d0e32150c05e80a506d502f62d0869909d20c640958f2081771a6418e832113d60bcc6f740b5820a003c01240b38472089c03785cf01b102a6236831c804f009c06c40a3809610d204ec2ef084e1002046c08d0489025e22a821e812711540d0408da1622d54046872f1a6102363978fdf149901c603889dc810f014c08981db02b101c60438747010e22c4038843f01261b044ec86a30d32277c39b808d0e122d147904093887e1a6438282e71c0102364ef80870eae22343a688b100e210fc03a81a10d3221245a28f211aba023404e9055077213a44eb846b0e5a0e24308829109a102364ef808d011f26b44e8408d810e22c46cb8db706c640b2043c92113be087c03bd11913ad01c61b989d106d23862031c413082a0e9c4e740479c322742022c43f1c021a6422080a8800b274470c90c111163f5c446886510aa05340d08387008a001448a89d7004228044ec40458bda17bc4eb802113b1001613282ff029a0e1c860889310c2223443283a9034227440228413082e0ff41728e0d13ba0bac4ec86ab0f12213c723878300090116860888b1fae1cd40d092111fb2277435582eb13b100fe7a186710073104c86a40318e6e18ac316402f8062007c14b40299cfe3bea00ac03900522b6c0178ba703060d941f687d1007e198c5ed92a1002900fe01c802f174e1f441f6802915b6060c73d875d002a1c743f18bda80732f8c01b803f17b602e401c403f805222d456d4037806e00e60178ba6806f2f8c0148adb05f218945ef84450752257c4b18be1006e2f9486092690d4e224c2618fd90f2a107201bc02915b625942d68db7085e3b243a68b31081e29ec1c3830b1e0a10dc03b402f801e3fb200ac44517ba2f944af896317c21aa40148adb002a2f8c7ec8f19218243ac23b81fd11260c9c5c34029801e412200acbdd0d52111439d88bd07da0d942098d8304ca0e0c3e78bde80270604007896914161d1482185810af608d2008c43322690026061833f0259000e0048f55000612ea004c0031b1603740f240039ebe004400980091e3a02f40288079033a3a9c0018e6d021200bc7ac80151eb613c4041803702460b3c16a8f611e723d2c19580ef0dce41d423281fb03f23d247ae8f530a26364a009cf55002600560088003002a3fcc028899f024a436a00ac0091e3a00bc0018e6d006e3d542a58029002a3a9c0ce8fff0096155c8d28e1b13663c5c0e88ee6802b3d546638f5f059e3ce400a91111c3500560018e6d0212018c0178f5908c2011c0048f1d010600fc00a87850f1e1f1c01c403f805e3d6423080031cda152c0238045090e04240048f1d006e09a409b87bb007e1f0a022c0031cda002478e881d103200fe3c787c5007321ec7ae81471ff500a6017801100123c74663802904563fbc34c911109d500a600185571cda3d542a58011005e00dc05e80791bfa44dc00f8fbf2322274c8019123081a27ba008c0091e3a3d5c0148071002100a60088ea7005e3d647ab80290f8e20ac48780391eba162477380091e3a07fc0fd80031cda04240178f5909f2020c01b84a709563d547ad8f5f05aa137c0468f4b12ee386a01ccf57005e3d6423184f91d4e00e424e80290f8e20ac25e85ef0cd2243c2c387cd10261e9431180091e3a02f41028045002e3d2401f808f00d23d4c0438ee701233dd40e44087888a1a8c0178f590b16447439f83ab10b901a628b87770dc500fe0e5803f00d23b9a01fc1cb00123c740018e6d010e07640da8e1b1e9600fc070809080d300dc08640459eae00bc7ac846309f23a9c01c849d00521f1c41584bd0bde19a448787cd10261ef400880031cda04240338083006e3d846b986af0c4e1a943558f5f059e3ce40228785048e09340348ee703e6162c049808f0396462a049c8811016002478e80bd0126104c6c98343084a0ec428482fd08563f845d14093888a107c7a9408f8012024c78e406980ce00bc7ac8083000639b40848463008a1e140048f1d07f23d4c0fc8069011e024e7278190811f000c73680450f7a1e940048f1d006e072c0ec81331c36099c04b4069888a107a014c02f1eb23d5c753846309f200440018e6d0212019c0418037011e44bc0498f5d1dce3d4c7af82cf1e72011401484bd105a1e1c1258492805302f40438d7d005e00a201cc0031cda04240178f5908c613e401b80bd103e208c4159019097a023c89780931eba3b9c7a980871afa00a61fc8d72802304fc6c540098012004470d802909ce3d52014c009002712c47ad400980523d5466384b51b16129c7ab8f5f00121bec7f7400980523d540178f59000639b42a5800900723b9c04184fb03e2004c25a8d8b016a01a42c38f170aae3d7c0e585d5006e331c1fb86fb05aa3d2c89180eb20ee25b44a3835111e101a60178f59001200a47aa84fb08c2211c27f4039821607342c485d71db221ca009c0290026362c25a8f548027004c75380391e960b547af4039817a0ca4192832b1ea63d247b080892235004e0598323005e3d640148f5508c2000c73680470012))))) (q (q (q (ReplayFast.packedGroup 6 0x3f64351807112360e1c17a89c112f6261c5a387230e2e1c744738265063e27c40e080a1180500e62f786ab0ce200e47ec40998c4602240228b4f0b1e222c7eb888d10ca2d44765808b070e0a22044c04516a2188c5918089169a02646e68ecb162a022c1c381a11402219443a844700bd02660228b5101122d3404c808f168d02664518795113e21940228b5101122d34354862300e21a7c04c81a10bde19c42c6805e8133249c038408f8bd61aa444f88a11146215442f9236811701c420983a681132dfc038404580e202245a68b7f169e1cdc3ab888d10aa02245a680710d36246c76288b5014e2d1c1b483210bd6087c132804480eb40940384045887e1d34305891508fa068435d834100ea011422084c706dd0226591807100ee2d1c04481a1011636941e58014811702240d0807110a6215442d88751b0e05cc25c8519015e3bd2044c07102ee099490c885911263d149028b4e80ef22d403840738e820dea038c073169e491c0384073847e44645a38ad908f202e2038c259047d01b625189550bea36ea031c6a921d5017e40686ea808f23543be404393962acc0978ae4807f07642d4403580862b12017c40d1395009601289ca805b00b44dc4025881a0092016c00f081e0012015c407004b003c002c0050056275c90783ed004900ae34e914b000b277c0028076804b023c00289df003f1cac69840058eaa0094218802b007e001400f89e0805700943aa8431005e27640d085ed005627741ee89e11d6609941f0402b804a10c401589bd005a22ec4f0402d804a06843508fe880571d5417f802c804b00944f0821f06fa00aa012c0970eaa0094016401f803e1cac82789d1091a26b200fc02f13b23ac44ef802f13b200d435189d10872203c4ee81a1150626b4859801f05ca11f408d884f04ca219443a85b2807f277c2188005182e278201ac431087249ea002c00513bd00be0d085ed13be10c40178f45111a222c4328fd7006a2784355803e806b06842f687371fca0994023807103661c4c1a782e5106100be4ef81a10bda10c47a2888d10ca00d44f08db70d4600ba01ac9df1e8a223443281a10bda10c4355802f8ce20b9490f402d93be38644e880b91e12277c015ce19012e2742012c9df13a2018c7ec90c10d46222c8ae897b1fae276438b91691d96277200fc37d21662c040d0401b8c4218642fa8f408033006c34c8019003e070c1368034803f006434c899700360094266802b18ca094c017901b003d009600c8699132e006c867802f004a00b43a180358ec61c6c819402d8036433c00c8699132e00bc8cf801f8d32007c77d84e4804b1a644cb80250ff5007e34c8efb073a13aa00cc01b0d3200643968c651d82198481a8f670e461c9438e85f700523ec40a881c714da168c20284c509a608443374019803e0064015c699099a055c31e83bf0d12050c0e286bf05363c8461e4019803e006c34c802d00da00d402f82ed100a01cc7908019116e00aa039c69913b5017e00d8699003e01b44cb802d006a16f46868a2d0d321d8c1b985a10e361c241fe84271e4100d634c801b003e01b4016865d006a39fc3b183730b420a9438d8a6307fa109c1c64035803e00b402f814d0069017e7b6865d0d32006c036805f0a4a148429486ff0dea34344f38fc3038a0aa4790405f8d3213a402f865080db070c733405f81ea0a52021c421172d00d600d86650d32265c916402d803e1a644cb80250b32399a00fc01f099a1a6401a8ee5098a022400d87630e36424c1ff8dab05ee3c840168777159900b634c801f099a006c01a87631dca1314016871b21260bdc0448dab1e421a6474b8acc806b16643b18731004900b634c801b003e133401482f704be0224772802d0d32172479087010eee0ffa016c01b003e133434c84c91dca00a4262802d0e123df4130825f003a36ac6e180f512322cec4f5402d8036007c26686991dca00a417b825f011236ac790402985fa449c74e401f8d321d8c04486990b0e1c64739859d003e13a427585210a523c840368dc3002e0c8c38186e50cba3fcc0148cb519ce33846628cdf04920e6c02f40298052333c6358ccd1962243c93e8e60805300a4016895118e900b6124802d0fd2200402f909f18fd00b641587a5121e398463b4029998632f465d85011d11007e38c85a307f2071c2ce8f0d1ce61cbc398801b213a46bc01485250a4214a405b84df00da370c00b801f006a00b41209265047900b634c87031c7200b46578ca51942329c95f8ca2805b1b9471c802d0086337462784a919bd010e0218cf918ae34446848ccd03de063c04184fd01cd010e039804309523122039cc551a0e340467b8ccb031e140404181ef01cd010e02184a918c1010e03392bf0a02333c6648083008500b66488c891902322c95f8c8280531c64786872f0e62168c0e391af003642741fc80890d321b942c3865109ca030c07a80f301321c143848123005219a417d803308ba00b4045809f00e632342568c8a813f316c6278c5318b2315c04184f100ce010a045c7990f4220a43c784bf19c2224467d402d988e32a42568ca680531cbc84c82fc80371a64052801b0b42433c6b28f8f06d200a4190831b013e0bbc00b8f210e0900a600d86990ec61c6478690cf1aca3e3c08285a1014a248401482ef062a1222014c3690e36) (ReplayFast.packedGroup 6 0xca03bc039006611140a687570e6e237c0238387180e00e44fe8f131e69011e01c8033088a305c0a64033807200cc3ab80390e6e237c39a87390e1a01dc023807f010602040498937128a291c21585a51b5a165435186cb108224f2049c0390e6e237c758804680ef00e401980770072011c04980b9006601ec117853d0e9e025c14e86590be20a346338b4a812f00e48608994812700cc02380390eae1cdc75888de80ef3d1446f4033808e2234432803300ee024c00c888d107a00e403f80831cfe189405c80a912f1024e01c8991012e3cba03bc00f219e24a445a890280ab01fc0418054806722340238039006602e403b8093017622d417f8e13131e10ac17a8fe28177223403b8093007202e44458fd700f602ec49d898f132a1ce417a80e701ba104c05382d881bb1dac76580dc81cf2374007840f123903763518a0f11bd02ee45a8076812700e405c8865010602048fb917323be237c3518dbf116a265203bc039017222344328083010201dc8fb917323be237c35191191b7e265203bc0771202003c7e64077807202e403b8c6511f501de206800f007202e488c891c80ab244c8de891680672234432804700aa472c019840d001e024a019c88d10ca011c02a91cb107a01fc04180bb0066115409380e68067011c446885500aa21948e580bb00661154470403380f601fc041807d0e6206e41e6837f22b2461413e82652432182446f85e90ea21ca40198f071c5e076c03b40338ea21cc43cb8ae9006502ee01c809712010156007888d00aa02ec049888d00aa1cb420680c59c261d8a05dc8650072020438991df0b6e237a02ac86508aa263c04d91df217e2652023c0551c3a011c06e409b8072020c0408e0e808f026c02389570072020c04080c5111a222c4328fd701da25748fb8953074e104c7ec8ecb017503b6062888d10ca20f404d804712ae00e403d807f01060e1c1be90b31a7e254c21e82f31296472c46f91bd129e25241499232818b00e403d90c112ba1df41e5894d0aea252204dc0551c3a00e40a6809b07e2253a04dc03912661ce40a6807f010602c43ab888d107a0d6c4a591bd07962522023c03901da003c4888047029a1034477809b1a3e257204dc0390eca011c0b3814c808f003c48880c511a601ec023868f081a23bc8f491f30e2e0da42168a8523ae026c4f34047801e244407690cf129e174401c807f0106254c20691cb11de219c4359025111e210c4a490c1237a011a076c94d018a234c01c80ed116615d4823894881db160c01c40eb801e23a2073c97d237a0f2c4b540df801e244a06ec8d3018b103c02a40bb851e237a01cc0c5017600e4062840712b5030e20389168183101c20488e8817b10244a940a9a37a259a04ec407123901560078910807300e402c80bc8073027401c88e5081e265c496403980f601540618039134647a438b832d0d2a0bd412740398186015420980390462020c040842b0852109421389a912861cf476f89a511921a6c1b6871b0152148c04d85e306961c1202ac0bb007242e41b280c08073031407388c30072003c215892d081e34d44724039818a02ec041807f00aa0374062898101be25cc8de8843114a26a407580e7118600e44a1873d0ed21a8c8038413081e239411480c1228647d44d19221134903ae02a80dd018a26042d285a7131a26a2073c0dd018a15dc4b980df801e031449683cb01810376729898a80ab0154062c00f017b164c8a5409d801e164a02ac0551346003c05e88e5045e26a403f808304b2070c093809d0b22250c39e80c5134a23246b8871b193e36ac2878dea818b070c4d4807f010601f404086e50d4e3b7c20980a7119a100443f8e1480ab003c49680bd11ca01ec13a81c3081a241417a839f130e211402a8dca8187003c49680c1881a241205ec40f0177003c496404792962574023894c81330f5404c40a18afe003c05d406d8e5e282a034c3871dfa4a3c29a872f0c6227fa014c2d30785006e3a68849168a1a5c6fd8dd10cc237dc036870324121c7c0148dbb206a006c392817b00d20f12014cdfb014219844248b451bee482407b86970e3e417405e8029216502f6396929d04fe185c30983de80d31bd40348ad6814b10bc1ea8d02802302943a58de500221b4c70240bb881a008205bc205252d015e24b8057053d02d60078aaa815f003c01040a5818a032c3688010807f00fc0ec8e16814321245a2843f01b1027e0478eca807f07fc01f409988aa48f2044c08d16d101de38c83d280e322d474d404581820f3a01cc3d70cfd00860448b4f007200845a6807112722d1c31280b88043011401c8b4f004202e403b8b46804300840d0803905f201c2022c0710042108c0d0402180720114010904f169d00860108b47008a01c401c891b0d423fa45a8867b01171614002402180e200845a48045007201c43ec83d905ca1c4c5a74045807201c40458b47008a2d3c01087d9054e2d22022c07101162d1c01c83650fb20a1c903403980722d2402280990a822d3a04ccb23056227c2022c045168e022e044821f169d0226902807080eb248403a91be808b00e45a4802100e100e63118b23008a2d440448b4f0b1e222c7eb8039162a3c943518071029a270410f8b46807301c404c8b4d0d36188c0448045169e163c446886516a22c8c01c81a10116)) (q (ReplayFast.packedGroup 6 0x13f43da407380d22d04038c7ef18be346489f84b31a0901be1b4872d0e561cc47388907198101a603483690e621cac916406980aa1bfc16986f70e2e1d840a6868511fa018e628805799e212b46764055809e1c6c4ff404f85720af2023c76116f629a2022ce5f004500c61468278804b0094015c57900d1009600783b30022003c5168c17016222d40078ea300234464012804500560964022842b229a4924008402b84160112012c045004a01142158231119e42e401885bf00550116117804500aa011c21583a50e962084782404d9df6015a023c055009a0aac1b691450d36011c21584811c86013c0b84055801e015405c8aaa80ab37ec237404580aa02e405a80630b9e01bc2158a47229a01140b640638856015405c806f009a141405a806300e245341b28459016e35fc437407180aa02e472480b480c7015405c80b51c92015405c80b5009a45343a4877b0d96203c47185050ac201bc1b28459016e35fc0d783cb14e63bec16e4055809a365c217859b0ac20292026c06300aa01343a4807100e60b4c215804f08b21dec11e86cb1d3e0202039c67d009901c6166867c80ab3e1402685cf0166015484a82a280c701341f5867c80ab173c03787490a4e0c0c2e08de4809b1d54333804d07aa0b3405c800f07422aaa026c7550cce0dcc950403986e22e12018cdff08b1007e01382028033003c0418031003e01345d88027111a21540418ea9014e006423e860f1b3e09941d18bac803301c45d7801f009a2ec401388930f2a223442a808300322eac74585b30a3209943748915011500660079223003200c645a8ba88033007c1d48071175e17ac0078b1f00722ec401388e7081a224c3ca801900621bac37480ef08760c9c836401980322ecc0078b1f00e22ebc00f840d158e1a941be8bac807300645d9800f00e2188c00f8073244500660388baf0d5217ac00f8947001e023c04f8b1f1e1607f401c8bb1004e00c4031840d11260ccc3ca801921bd00e66e0801f807201545d48091003e2ec202ac8b500a902460a68055043e0fc45d4408b8d4645745d64071924223b40078b1f01060da403889e48107003c77f404d801e48149114039801e279458f40278eae1cdc8608027079600e41de804d160e003c5b0404d804e00e41de90c1009a003c1e5890b072e085a026c02700720ef41e590c1001e01348238216809b10340454039804e0f2c86080390afe024201cc04d004e0f2c3978038809b1d5c39b804d0afe16140a28a10809b009c00783cb208e28b2013c04d004e003c1c0404d982e0132034c57f0029013601387570e6e43040348bcf080e0132034d0c107a22822026c00f0b1d009e3ab8737004e01340bc80690106003c217859b0cf646d420688fe8107009c0414069804e43043aa88bb106d013601390c10eaa0554007826f081a22ec4c44027a182096c50487570e6608dc1eb817907ee359c92f844d009a024c03482b50bce0aec8ac80fd0446009c0b0409383760e2a048c0a115f1020e86089f881031d2c4c69125085608bc12c88210b9a07247ca809080ff1c5c39683f280330064830407d8032205203dc019019901de00c878480d30d1c19d845280ab003c911404f9386390a023c6c906ba1c0a01ccc1708f20d3201bc1ab0c9a2662019c03306120c3466a403399660c1465a402f800e321a016c1e102b900ae3bf80ab0bc500960698429037a410200dc00f000a006c20683cb1395006e503801b0ae6285a00dc00f000a00ac4fb801b005a34ac017401b805627dc012800f000a0ebc118921d079605740538f00803300cc2048039003622343ab873711be430400c8037121208242bf88f8806f011c01c801b111a1d5c39b88df0032082401b40478072006c44690c1079601da01bc039008e006c446857f0af21d5c39b88df0eaa05140348036808f013c019800f008d013e00d888d1e4600e2023c4071219006e00780930796006c023883d003201fc041807d010246f4027800f00aa103c17a88d7014e361471282d31c41013e00c807b0209011e0238033081203ac041807f107a46f447a8019081e09b4465404791e6103406f401b8066101c06f4019803200e40198445029a01fc041801b2396219c435888f10ae210c86087571b3e11f48c78097008e25d48de857d009e1d9c4634097807200cc20380df0aea02ba00dc48b0065006601984450032263c05e88b51201006600d80390032219c44790c1132a00e485880778af225d200cc01b007200cc222814d00ee237c00c809b23be16dc4ca4019807200cc222814d003601dc46f807f010600644c889a72182223441e8387246614f44bf91bd1e2625ba00cc039006611140a6807711be020c040809d0bd21c2c3ab888d107a006404b86a30ce5006603f8083003225e48de908d12cd027604180810ce9025e01c8033088a113a03bc083010202a200dc09d0e5a025c46f8077111a219401c80330102006c20487130189006e00d808301022684054c5ef0ce9006e01c8033088a006c0a6409d812e237c03b888d10ca00e40198445029a020c040898f0bde10e47818676812f01dc4468033001e027401c8033088a053404b90c9007200cc222814d070e48cc297883d001e01fc04180a90b4a165c2ca80c2815300e40198445124a053204bc039006611140a740938182) (ReplayFast.packedGroup 6 0x1e4c3f4907b1056206c3cc804f18aa314c6308c5908c213f403b84bd020e01542bc8487000e10c46218a4525050156395872f07de152c2bd8c4308e60a840cd8c44809f1cac39784b51c5a341c2c2857b07de2fd2024c52d1d3e00ae397802b1831011e62f80458ec2020c954805b007b001c247403b807a317c01d8082807b1cb439586668017002c62a8049189100ee396872b1fe6199c01e4035806a00ec166805d255200f668784af18bd00ee01a82cd0106317a01ac035056e33ca01ac03519d63144004872f05c20a147cd4035896a3142014c72d0e560d2200fcceb09be31c2005c03d007632e2004c04f006a00241af800b0e2e1c5400f80cb01aa1284022864f05a6018a00fc0090e36007c4438de6803f002c01a80290012031c00f818107d636d45358cf1008e33ca00fc01f005900d616882d519e500a61b9800980161c5c38a8731005200241b483610cba0dd47bb806f01b200d415c91390d72089454140358016002432e8cf280131c6c01a81890011011e164862318a2000c65b80e9095a435c67687990c6641ec70f8cf48013002416a82d319e212dc6284009806a002c534838500120de407d80471a3212dc62f40098e2e1c5406b8008808f0e1453487170e2a040c0558b2f06f100d60058035005228540238211041a3e0a023c3591c4e16bc2214035806a002c38b87150e360b4c15c82c51f42193c02384a11c4e4a4c8eb8fb4806b0d641b3800b006a14147028047059233ca01ac00b005200d467482ff0e361d8402a83f507fe3f8c1898c7100e6020402f808918a21cac09d806c81131c5c38a82bb05aa0a0a02fc00b00521c6c1fa805e81031cb43958263178d01ce395872f176210545fe405f8e5a1cbc398848519d6440402f919d005d017e38d888706b200a438a87610e320c1c0de8e270606033c2dc87f917b20a6202ac71b00a900d638d803500ab475c0a640358e561cc420d4029805205f400587150e361c641568a13042215aa014c00b0e2e1c5438d80350192035c19e833b0052002201ac00b0e2e1c5438d872f0e6200d407f82ad13fe015411d877101b2128432782d305aa018a02ac72d0e5e1d8415280458e2e1c5405583fa806b1c6c00582ad13fe1cb43978761005a17842f382a51aed00b6395806c80171cb439580550cce002a00fd2a30465006e397822c8017007c005872d0e561cbc3b0873119e6112c2288cfd195a0d941ea807305720b441f5803519a6317c00d83ad031e326c247811117b200b200fc00b00aa1c5c3b0801f19e60b4462f8045192e017c2b7840b0a2a0e5202fc717003e01543b0800b008a33cc15c8cd30e56034468e80810d09011639586d90f82347200fca150efa1cac397800b0e6214ac2b9922680170154044872f001615e45f6400b80aa0114044872f004a007c44987950e2e1d8464b800b0116017c63e808f19a619a41a787310dd61bbc0488093012a2ab41878072812b1cbc0128055008a1c5c3b08c9705ea002a049c0e309ee0cd4206840f012a1e9c3d187eb10a21adc39a8e1f1d6902463978731166a103417a8ade81170224396872f0af22f9a044c7170e5e009402a80450ec2325c005808b10fe3474044808f857233ca045c72f004a015438b8761008a1c5438c825d0e224ac4342405f8626017a044ccd3010318a447e8d0e80bf1c5c3b08c1d072202e2022c72f004a015439687310db2347402283110672330402f808108620ea40138cf3111a21544328089034209ac15c83d505a2334c62f83351c8e1fa43d2887118fa0c4c60a40898bd60b943b087310d561a9433a8d9f16d612e423e826b09d60c4c5864081811e1aac3528c2c80bf1cbc01286d91a3a1cb4040805f184102061888cc106720b943b0843119e6009c446885510ca02046cf91c108fa12e4275831301ea0f541bc40818e6206841358b0306ca101c5e5404580aa1cbc01286d91a3a09c450a834f0e5a1cc466c8081008a06846108c351862103439a892f160614642078a8d1a4a26d474540458e5e0094396804500bf0abc61140458e5e009439587310862009c4498795008a022c02f8088808b19ac2188027111a215430482651b3e11f4432804481172a3c207880681031cbc012872d0e361d8439880810d5617bc3528c2d16d610c46798027111a2154432840d1b3e4864586847d04ca397c15c89ff0dae26ec247408199b21cbc012872d0e620684047840f0122024c04589410101024e2188731034210341d48cd90676052c669408b81b2022c07a8c7c81231cbc01287310342103c04881bf0101024618b8a9481170cc406c92c901b6040c62f90a11a3205d466040818e5a1cbc012808f010214c4045408f878230a2045c73103421cdc21885eb004e222c3c683931fc9020660886a9181d015602a82d500aa0b4467940698e5e02b40174055809e01a402a807280d30b24169806880e733041628cf280ab013c02a837306ea0d8438d872f0ec21cc438c826500d244e416983a919a6317c003848f02ba1dc40398f8116820f2490040738df2403468e8cad066a03940ca918680d31d8416f8c510dfe33c425984ad19d633b447e86bd09d101561b9805500d201bc03986f9009e0d84040406f8e2e402c0a6806e810306046698c5f1a3a0cd40408083896a3412040c4d309be3c8468a8c7d03d2))) (q (q (ReplayFast.packedGroup 6 0x33a41088db90d0e0c6c66b814d06022bfc2428ae4803712ac2588ced002633aa00bc0010e561cbc50580bf005d0036003800c802b004c3b0802a801b000438a872b058601fa005c2d70001001e00580010ec2001c0d3801a800f0034003800b00021cac3978731014604a400a82d7002d0036003800b00020024395872f0ec21cc407c81a90596407403c804b003a014416b8321002e010c006834505fa1a0427540178ec2123a003c017001600043b080070bbe1dd400dc2d70079001e00b800b0002001c16581a900121c543b0871900364a8c2b38321063614541a28da8802f1a8c2d284c300121d840058001000e0b2c07c8205002e0c6c0d4872f00520b5c0244029804a27342be8ae6800f001c00580010ec200b40d38028805b000439787610e62028c00a802985ae123a00ac0010e5e1cc40d3815c8017002c000876119e600540148ced024618cc015c8fd09c900a62558cf0802b03f42858d6880270004396872f2555002e00a8cf100161cb43958cf30cce18cc00940158002002c0048cdb0e5a1cac67982cf0052199c65b8ced0586188c00188bf0f3631c400f87f109ae117c4138d1719dd002e2928cf10012171c0058013895633b2005c123096233aa000c013000200ac25784b700161494685401380560004005852500121d840094001805612bc00a800b00121c543b08719005a15b400080138b8e1c14091849a800300ac38a872f0e320054257802d0ada01142848007096a00240098c89190a137c7f8828523a6188c00091fe802700ac38a8719002a12bc016856d008a12d400586f50e2a1cbc39587190ada1cc48df8013141600242068aed006622b49548c951a0e33ac19581a5006a329426b80a700763402016c0070e5e1cac50585611916066c676402b805600b4622402b801600ac292800718860024627800b0056317c37a8c6106563144395872f0e62282c00991bf034a311c2068aed006600d426b80a718b200ee0b084fd020e01ea01ac0090ec240e2019c0090ec2014c777402b801600243b085c70e0a316c25584b118ae048c62a40158e2a1c642b3801500161494019802b006a1c54395872f0e3212d450580070ad6066c644402b80121cb4397846914963bec026802b23fd00d600580150066002466d872f096a12bc6758ced008a0a14292801f196e004c0c640338e2a1c642b5802d805a0024627872b0e5e1d84398800718860444941846718820c842818c48805b31440cd80071885005638a8719002a05942b54015801200b400a825501de313a016c00b18b600243b087050b8e1c5438c849b0246159a00ac5df096e317401988330fc21cbc2e980150e62002c03a8c4518a200b40cf819b188e310c0f881310c2900ce2e984f500161b9428e400b806a00cc00580090e5a1cac01d8c5b189600fc62a804105ba312433382490c461e4c45f87f11882209c35e84d918ae3164279810e808300ec72a403f801600ec2588c5a8077002c24d800b096e346401d82cd19e100ee396872b0016346433386230076342c0198cd1006a32fc3cd88bf0fe231e441384d91a36344a01dc72d0e5e002c0198cd1006a1d8423486bd1df631ec63c8cbf0c4622fa01ac00b0012338c25b8c4e8067002c0198d19058233c2019c009008200cc38d87610e6200d401d82c1008e013c7e583a907aa0edc1ed83bb07fe33946608cfd19360c340fc8c7d010e00fc247818502d1013e160804980123394660830119b1011e01d82c1006a00240208033008e3f2c1db83bb0012002c0308ce519fa326c0fc807d00e23472023c03b058200d4004800b008209540198ce5198233643f7807111fa347424c8d14807700d400480330e5a1cac174403580820adc0ba40338066002c02080350c72191468c8d1d007633041598cf280771b9c19584b31a0a1af44a88c7c806b002c02087ef0582015a019c00b001233946718c4f0c7212b466f400d801200cc6378c69060231b2005c00b006a0024396872b00be199c311803b189e31240238c55094e315c28386330c723184625879b009222fc3f48c411056021407b84d718b2003462683431b2611ec2f0404798920024627872d0e561cbc3b084df054a0c84620802b061a398428f852713de1e9c80487eb01b21e6c1a38c4a807700d401d8047096a32e4954805b23fd011e396872b006a017c00486670c4600ec31c804725521af402d800700023212023c72d0e5600d402f86670c4600ec3198639096a141c02487170ec2017466580550f36021426b907b0d0a1e64035804e8077011c01d405f98be330402280468083317c1608c508017002c01a803b006a00240238c4f18a6315c1948067094e315426984df18b2310427c804101c20c3480881ef03fa311c7fd8c5c808f0024395872f0ec212d42578cff19be137c1908c75061a058c0c089ee807731242578cba801700d4396872f0016312425a8cb908d2292c8ff400b8076011c31c8633001501760048c4f096a3372005c03b0c460024396872f0016313c6738cc5096a387c66e907b09be11a4525879918de1064642400b8076188c396872f0016127c00380011496015425a8c4b117e3102000cc83117e000202acccb117e31ca005c009006a094426b86bd0016015466584b5189501563b087170d0a1c543bd86230e361cbc39880650492) (ReplayFast.packedGroup 4 0xb60078001000600ac48f8f6907320012015c00f011a00040d086a724d23f641a784132172111c592402988aa28b2010cf091f3d007e01b88b714a500060038001013202e2000c00f0516003c5168605001a009c6c7888d10aa00045418535211a17a430085ff0c0e007c4fd4001801e0ef47cf90c1145a18144468855231e11f47378b27133e153c0a081530002003200fc47d23c500760038aff001e2bd2000c00106ad006e0009128802f00044914015800245a2009c0010e51004688c800d843e0012004c3cb1ed10016002800f1ed20f2c002800f0af23afa002c0b90012001c002840d0b0a2712004c0590172001c55580070172004402c88eb000e001439a860d0172103457e80090afe2bc2002c0b900b2247c2c2857f000a395c010400b800234c2004c3eb214a00e45b287f8800f00047ef4003801e2d62000c00b0006000400387750ec200f2003c003000e000438b87150012002c00a82bf0c95002e00580028013001c00487610e0a003468784ab1a31000e0038001001233d466d832b003633c40018ced094e33cc00682cf0dca32dc4a8801e8007000400d8cf101fa005c009850719d633cc167800919b632dc0008cf30586000c1248181000e1cb438b87150e361cac39787610e32271c034802f192615ac0d1816f08b6)) (q (ReplayFast.packedGroup 3 0x3f5c4468865001a003c390874d0ea22c9c0108a0114610056001801f116a003c12b8352801300340008003001e0022006c4910021000e0038002800b056c1cc4003a23200340018005001e00046ba8f68800b0034001800f000211e47b44003800600045514003801e000400180151556000c00a8001002e0b8c0024017801e00047514015916a000c008800f145a00a47588625243e06840fa82a71499000e0018c65001e009400188b5002a00840084015802a003c1584015801e000c45a8579154a0054046801703421a9c9348fd9069e0d4420990b90031005e6328003802e00540128001000600ac01684550019) (q (ReplayFast.packedGroup 2 0xed2001c0010046446400e40018006003400780011d4622d451640038006004400a80050e9a002400f84950be61a44018827b1ab6004a002c015001a38cc0018011000a003c000908d0be63da200ac0151b1e004200ac0030022002400f827b051a356c00a801700270e1c0094017801222d400880271116) (ReplayFast.packedGroup 1 0x3c88c80070006002c0008f68800728b4000c0010036001c72980028003394c00780070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31001 : (runProg 6 (evenMask 217) (s31001,get4 s31001 0) p31001).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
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
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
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
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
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
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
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
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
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
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h52 h64 h84 h93 h100 h102 h107 h110 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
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
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31001 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3546,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z736 71),Z4863,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5819,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u121 Z2551 121),Z6912,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3835,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z899,Z5019,Z899,Z899⟩,⟨(R u36 Z1715 36),Z6114,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2761,Z7164,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z369 71),Z4239,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1077,Z5302,Z1077,Z1077⟩,⟨(R u7 Z1996 7),Z6606,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2925 u128 128),Z7348,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z546,Z4643,Z546,Z546⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5469,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6799,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨(R Z3263 u125 125),(R Z7687 u52 52),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3645,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z788,Z4896,Z788,Z788⟩,⟨Z1578,Z5853,Z1578,Z1578⟩,⟨Z2612,(R Z6972 u28 28),Z2612,Z2612⟩⟩,⟨⟨Z290,Z3883,Z290,Z290⟩,⟨(R Z942 u20 20),Z5193,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u107 Z1808 107),Z6294,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7210,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4295,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1128 u94 94),Z5344,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u102 Z2059 102),Z6714,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u121 Z2957 121),Z7427,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z580,Z4711,Z580,Z580⟩,⟨(R Z1337 u94 94),Z5506,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6831,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3357,Z7769,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3738,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z808,Z4936,Z808,Z808⟩,⟨Z1598,Z5954,Z1598,Z1598⟩,⟨Z2656,Z7037,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z320 71),Z4042,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1005 84),Z5218,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1897,(R Z6394 u52 52),Z1897,Z1897⟩,⟨Z2856,Z7266,Z2856,Z2856⟩⟩,⟨⟨Z473,Z4360,Z473,Z473⟩,⟨(R u71 Z1167 71),Z5393,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6742,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z3045 121),Z7516,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u93 Z631 93),Z4774,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1388,Z5636,Z1388,Z1388⟩,⟨Z2437,Z6863,Z2437,Z2437⟩,⟨Z3417,Z7826,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3789,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z856 65),Z4962,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1666 1),Z6026,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u84 Z2705 84),Z7063,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u7 Z337 7),Z4107,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1021 84),Z5273,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u102 Z1966 102),Z6510,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2876,Z7315,Z2876,Z2876⟩⟩,⟨⟨Z491,Z4562,Z491,Z491⟩,⟨(R u84 Z1215 84),Z5411,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u107 Z2233 107),Z6763,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3204 126),(R Z7596 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4798,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1432,Z5771,Z1432,Z1432⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z6890,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3572,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u71 Z745 71),Z4867,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5826,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6920,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3854,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z904 84),Z5039,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u102 Z1743 102),Z6138,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R Z2769 u125 125),Z7175,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z4251,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1082,Z5308,Z1082,Z1082⟩,⟨(R u71 Z2012 71),Z6630,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2930 u128 128),Z7370,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z551,Z4666,Z551,Z551⟩,⟨(R u121 Z1276 121),Z5483,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2310,Z6807,Z2310,Z2310⟩,⟨Z3322,(R Z7710 u52 52),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3661,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z796,Z4902,Z796,Z796⟩,⟨(R u93 Z1582 93),Z5857,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2632,Z6985,Z2632,Z2632⟩⟩,⟨⟨Z294,Z3911,Z294,Z294⟩,⟨(R u84 Z948 84),Z5201,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u36 Z1822 36),Z6330,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2830,Z7220,Z2830,Z2830⟩⟩,⟨⟨Z452,Z4303,Z452,Z452⟩,⟨(R u7 Z1137 7),Z5348,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u102 Z2072 102),Z6723,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7454,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z589,Z4731,Z589,Z589⟩,⟨Z1341,Z5611,Z1341,Z1341⟩,⟨(R Z2423 u43 43),(R Z6837 u52 52),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3376,(R Z7796 u52 52),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3754,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z814 1),Z4945,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1614,Z5974,Z1614,Z1614⟩,⟨Z2660,Z7042,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z325 71),Z4054,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1009 84),Z5239,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u102 Z1902 102),Z6414,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2860,Z7273,Z2860,Z2860⟩⟩,⟨⟨Z479,Z4431,Z479,Z479⟩,⟨(R u71 Z1174 71),Z5398,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u44 Z2140 44),Z6748,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u121 Z3055 121),(R Z7568 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z647,Z4781,Z647,Z647⟩,⟨Z1392,Z5642,Z1392,Z1392⟩,⟨Z2443,Z6868,Z2443,Z2443⟩,⟨Z3425,(R Z7848 u52 52),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3806,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z873,Z4981,Z873,Z873⟩,⟨(R u65 Z1689 65),Z6046,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2719,Z7079,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z341 7),Z4191,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1046,Z5285,Z1046,Z1046⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z6534 u28 28),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7324,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z514,Z4571,Z514,Z514⟩,⟨(R u84 Z1221 84),Z5415,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R u107 Z2237 107) u108 108),Z6768,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7612,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z705,Z4809,Z705,Z705⟩,⟨Z1436,Z5777,Z1436,Z1436⟩,⟨Z2507,Z6894,Z2507,Z2507⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3609,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z751 71),Z4884,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5834,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2589,Z6926,Z2589,Z2589⟩⟩,⟨⟨(R Z269 u38 38),Z3861,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z908,Z5049,Z908,Z908⟩,⟨(R u102 Z1756 102),Z6166,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u126 Z2803 126),Z7182,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4263,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1103,Z5314,Z1103,Z1103⟩,⟨(R u71 Z2019 71),Z6650,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2946 57),(R Z7381 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u44 Z559 44),Z4683,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1288,Z5490,Z1288,Z1288⟩,⟨(R (R Z2319 u46 46) u61 61),Z6812,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3328,Z7726,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3689,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z800,Z4924,Z800,Z800⟩,⟨Z1588,Z5863,Z1588,Z1588⟩,⟨Z2643,(R (R Z6999 u28 28) u52 52),Z2643,Z2643⟩⟩,⟨⟨(R u7 Z309 7),Z3988,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z997 84),Z5205,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6350,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨Z2839,Z7233,Z2839,Z2839⟩⟩,⟨⟨Z459,Z4311,Z459,Z459⟩,⟨(R u7 Z1145 7),Z5375,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),Z6730,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7468,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z597 u108 108),Z4738,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1363 u28 28),Z5615,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2428 107),(R (R Z6846 u28 28) u52 52),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3384,(R Z7801 u52 52),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z840 65),Z4949,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1649,(R Z5990 u28 28),Z1649,Z1649⟩,⟨Z2664,Z7048,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z329 71),Z4070,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1013 84),Z5243,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1923,Z6430,Z1923,Z1923⟩,⟨Z2865,Z7286,Z2865,Z2865⟩⟩,⟨⟨Z483,Z4451,Z483,Z483⟩,⟨Z1197,Z5402,Z1197,Z1197⟩,⟨(R (R Z2183 u108 108) u110 110),Z6753,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R u121 Z3059 121),Z7587,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z657,Z4786,Z657,Z657⟩,⟨Z1423,Z5647,Z1423,Z1423⟩,⟨Z2454,Z6877,Z2454,Z2454⟩,Z3441⟩⟩,⟨⟨⟨Z141,Z3824,Z141,Z141⟩,⟨(R Z886 u20 20),Z4986,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u65 Z1698 65),(R Z6062 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7117,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),Z4213,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1053,Z5292,Z1053,Z1053⟩,⟨(R u7 Z1981 7),(R Z6550 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2905,Z7331,Z2905,Z2905⟩⟩,⟨⟨(R Z519 u43 43),Z4582,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u84 Z1225 84),Z5436,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u107 Z2241 107),Z6774,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3237 u61 61),Z7626,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u7 Z714 7),Z4832,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u84 Z1440 84),Z5782,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u121 Z2535 121),(R Z6899 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z779,Z4888,Z779,Z779⟩,⟨Z1571,Z5841,Z1571,Z1571⟩,⟨Z2607,Z6939,Z2607,Z2607⟩⟩,⟨⟨(R u102 Z286 102),Z3875,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z917,Z5053,Z917,Z917⟩,⟨Z1765,Z6214,Z1765,Z1765⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z7200 u52 52),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4286,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1121,Z5323,Z1121,Z1121⟩,⟨Z2030,(R Z6682 u52 52),Z2030,Z2030⟩,⟨(R u121 Z2952 121),Z7391,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z574,Z4699,Z574,Z574⟩,⟨Z1317,Z5500,Z1317,Z1317⟩,⟨Z2336,Z6822,Z2336,Z2336⟩,⟨Z3351,(R (R Z7752 u28 28) u52 52),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z804,Z4932,Z804,Z804⟩,⟨(R u93 Z1592 93),Z5868,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2649,Z7019,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z316 7),Z4020,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1001 84),Z5212,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1871,Z6370,Z1871,Z1871⟩,⟨Z2852,Z7247,Z2852,Z2852⟩⟩,⟨⟨Z467,Z4340,Z467,Z467⟩,⟨(R u71 Z1158 71),Z5379,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2117 121),Z6736,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),(R Z7491 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z624 u29 29),Z4749,(R Z624 u29 29),(R Z624 u29 29)⟩,⟨Z1373,Z5630,Z1373,Z1373⟩,⟨(R u107 Z2432 107),Z6858,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3390,(R Z7817 u52 52),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3780,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z849 65),Z4956,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6006,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u84 Z2696 84),Z7057,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z333 71),Z4094,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1017 84),Z5269,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u102 Z1957 102),(R Z6486 u52 52),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2872,Z7307,Z2872,Z2872⟩⟩,⟨⟨Z487,Z4461,Z487,Z487⟩,⟨(R u84 Z1209 84),Z5407,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u107 Z2226 107),Z6758,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3118 u108 108) u128 128),(R Z7591 u28 28),(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨Z680,Z4794,Z680,Z680⟩,⟨Z1427,Z5766,Z1427,Z1427⟩,⟨(R u44 Z2472 44),Z6886,(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3449⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3829,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z892 84),Z4990,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1704 65),Z6082,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2746,Z7155,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z365 71),Z4227,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u93 Z1064 93),Z5297,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1990 7),Z6574,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2914,Z7342,Z2914,Z2914⟩⟩,⟨⟨(R u107 Z529 107),Z4627,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1232,Z5441,Z1232,Z1232⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6786,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7641 u52 52),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z722 7),Z4837,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1487 93),Z5786,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u121 Z2544 121),Z6905,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3547,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z739 71),Z4864,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5820,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2556,Z6916,Z2556,Z2556⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3837,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z901 84),Z5020,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1720,Z6118,Z1720,Z1720⟩,⟨Z2764,Z7166,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z370 71),Z4243,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u30 Z1078 30),Z5303,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u7 Z1997 7),Z6610,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2926 u128 128),Z7352,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z547,Z4646,Z547,Z547⟩,⟨(R u121 Z1270 121),Z5471,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u44 Z2261 44),Z6800,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3317,Z7698,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3647,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z790,Z4899,Z790,Z790⟩,⟨(R Z1579 u29 29),Z5854,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2613,Z6977,Z2613,Z2613⟩⟩,⟨⟨(R u102 Z291 102),Z3884,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z943,Z5195,Z943,Z943⟩,⟨(R Z1814 u100 100),Z6298,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2825,Z7215,Z2825,Z2825⟩⟩,⟨⟨Z436,Z4298,Z436,Z436⟩,⟨Z1129,Z5345,Z1129,Z1129⟩,⟨Z2064,Z6715,Z2064,Z2064⟩,⟨(R u121 Z2961 121),Z7437,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z583,Z4715,Z583,Z583⟩,⟨Z1338,Z5507,Z1338,Z1338⟩,⟨(R (R Z2346 u110 110) u125 125),Z6832,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3372,Z7777,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z809,Z4937,Z809,Z809⟩,⟨Z1604,Z5958,Z1604,Z1604⟩,⟨Z2657,Z7039,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z321 71),Z4043,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1006 84),Z5219,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u102 Z1898 102),Z6398,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2857,Z7267,Z2857,Z2857⟩⟩,⟨⟨Z476,Z4363,Z476,Z476⟩,⟨(R u71 Z1169 71),Z5395,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2126 121),Z6743,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3046 121),Z7532,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u93 Z635 93),Z4777,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1389,Z5638,Z1389,Z1389⟩,⟨(R u107 Z2438 107),Z6864,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3418,(R Z7830 u52 52),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3801,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z859,Z4963,Z859,Z859⟩,⟨(R u1 Z1672 1),Z6030,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u84 Z2707 84),(R Z7072 u28 28),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u7 Z338 7),Z4114,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1022 84),Z5274,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u102 Z1969 102),Z6514,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2877,Z7320,Z2877,Z2877⟩⟩,⟨⟨Z492,Z4563,Z492,Z492⟩,⟨Z1217,Z5412,Z1217,Z1217⟩,⟨(R u107 Z2234 107),Z6765,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7598,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4800,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1433,Z5772,Z1433,Z1433⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6891 u28 28),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3574,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z746 71),Z4879,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5830,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6921,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3858,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z905 84),Z5041,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u102 Z1744 102),Z6142,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2770 u125 125),Z7176,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z4252,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u30 Z1087 30),Z5310,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u71 Z2013 71),Z6634,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2939 57),Z7376,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u44 Z553 44),Z4667,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u121 Z1277 121),Z5484,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2313,(R Z6808 u28 28),Z2313,Z2313⟩,⟨Z3323,Z7713,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3663,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z797,Z4903,Z797,Z797⟩,⟨(R u93 Z1583 93),Z5859,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2634 u52 52),Z6987,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z304 7),Z3974,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z950 84),Z5202,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6338,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2836,Z7222,Z2836,Z2836⟩⟩,⟨⟨Z453,Z4306,Z453,Z453⟩,⟨(R u7 Z1139 7),Z5349,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2076,Z6724,Z2076,Z2076⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7461,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z594 u108 108),Z4734,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1353,Z5612,Z1353,Z1353⟩,⟨(R Z2424 u43 43),Z6838,(R Z2424 u43 43),(R Z2424 u43 43)⟩,⟨Z3378,Z7797,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z817 1),Z4946,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1637,Z5978,Z1637,Z1637⟩,⟨Z2661,Z7045,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z326 71),Z4055,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1010 84),Z5240,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u102 Z1903 102),Z6418,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2862,(R Z7276 u52 52),Z2862,Z2862⟩⟩,⟨⟨Z480,Z4439,Z480,Z480⟩,⟨(R u71 Z1175 71),Z5399,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u44 Z2151 44),Z6750,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7578 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z652,Z4782,Z652,Z652⟩,⟨Z1393,Z5643,Z1393,Z1393⟩,⟨(R u107 Z2444 107),Z6869,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3808,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z882,Z4983,Z882,Z882⟩,⟨(R u65 Z1692 65),Z6050,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2732,(R Z7080 u52 52),Z2732,Z2732⟩⟩,⟨⟨(R u7 Z342 7),Z4192,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1047 u29 29),Z5289,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6538 u28 28),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7325,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z515 u43 43),Z4575,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1222,Z5416,Z1222,Z1222⟩,⟨(R (R u107 Z2238 107) u108 108),Z6771,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7613,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4811,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u84 Z1437 84),Z5779,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u57 Z2509 57),Z6895,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3611,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z758,Z4885,Z758,Z758⟩,⟨Z1553,Z5835,Z1553,Z1553⟩,⟨Z2596,Z6927,Z2596,Z2596⟩⟩,⟨⟨(R Z270 u38 38),Z3862,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z909,Z5050,Z909,Z909⟩,⟨(R u102 Z1757 102),(R Z6194 u28 28),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7183,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4275,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1105,Z5317,Z1105,Z1105⟩,⟨(R u71 Z2021 71),Z6654,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7383,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u44 Z561 44),Z4688,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u30 Z1293 30),Z5492,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6817,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3333,(R Z7732 u52 52),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3692,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z801,Z4927,Z801,Z801⟩,⟨Z1589,Z5864,Z1589,Z1589⟩,⟨Z2645,Z7009,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z312 7),Z3999,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z998 84),Z5206,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u36 Z1831 36),Z6354,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2848,Z7241,Z2848,Z2848⟩⟩,⟨⟨Z461,Z4319,Z461,Z461⟩,⟨(R u7 Z1146 7),Z5376,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2093 57),Z6731,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3018,Z7469,Z3018,Z3018⟩⟩,⟨⟨Z599,Z4741,Z599,Z599⟩,⟨(R Z1364 u28 28),Z5616,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2429,Z6849,Z2429,Z2429⟩,⟨Z3385,Z7802,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3775,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z843 65),Z4950,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1653 u94 94),Z5994,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2665,(R Z7051 u52 52),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z330 71),Z4071,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1014 84),Z5244,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u102 Z1951 102),(R Z6442 u52 52),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2866,(R Z7292 u52 52),Z2866,Z2866⟩⟩,⟨⟨Z484,Z4455,Z484,Z484⟩,⟨(R Z1203 u20 20),Z5404,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z6754 u28 28),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7588 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z663,Z4789,Z663,Z663⟩,⟨Z1424,Z5648,Z1424,Z1424⟩,⟨(R u44 Z2459 44),(R Z6883 u52 52),(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3443⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3826,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z887 u20 20),Z4987,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1700 65),Z6070,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7123,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z362 71),Z4215,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u93 Z1054 93),Z5293,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1984 7),(R (R Z6562 u28 28) u52 52),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2908,Z7332,Z2908,Z2908⟩⟩,⟨⟨Z522,Z4583,Z522,Z522⟩,⟨(R u84 Z1226 84),Z5437,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6778,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3254,(R Z7632 u52 52),Z3254,Z3254⟩⟩,⟨⟨(R u7 Z716 7),Z4834,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1443,Z5783,Z1443,Z1443⟩,⟨(R u121 Z2538 121),Z6900,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z780,Z4892,Z780,Z780⟩,⟨Z1572,Z5845,Z1572,Z1572⟩,⟨Z2608,(R Z6961 u28 28),Z2608,Z2608⟩⟩,⟨⟨Z287,Z3880,Z287,Z287⟩,⟨Z935,Z5054,Z935,Z935⟩,⟨(R u36 Z1771 36),(R Z6226 u52 52),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u126 Z2813 126),Z7202,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4288,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1124 u94 94),Z5325,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u36 Z2047 36),Z6686,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2953 121),Z7404,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z575,Z4703,Z575,Z575⟩,⟨Z1322,Z5501,Z1322,Z1322⟩,⟨Z2339,Z6823,Z2339,Z2339⟩,⟨Z3352,(R (R Z7757 u28 28) u52 52),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z805,Z4933,Z805,Z805⟩,⟨(R u93 Z1594 93),Z5869,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2651,(R Z7020 u52 52),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z317 7),Z4022,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1002 84),Z5214,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1893 u38 38),Z6374,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2853,(R Z7250 u28 28),Z2853,Z2853⟩⟩,⟨⟨Z469,Z4347,Z469,Z469⟩,⟨(R u71 Z1161 71),Z5380,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2119 121),Z6737,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3029 57),Z7494,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z625 u29 29),Z4750,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1375,Z5631,Z1375,Z1375⟩,⟨(R u107 Z2433 107),Z6860,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3412,(R Z7821 u52 52),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3784,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z851 65),Z4958,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6010,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2697,(R Z7058 u28 28),Z2697,Z2697⟩⟩,⟨⟨Z334,Z4098,Z334,Z334⟩,⟨(R u84 Z1018 84),Z5270,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u102 Z1960 102),(R Z6494 u28 28),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2873,Z7308,Z2873,Z2873⟩⟩,⟨⟨Z488,Z4463,Z488,Z488⟩,⟨Z1210,Z5408,Z1210,Z1210⟩,⟨(R u107 Z2228 107),Z6759,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z7592 u28 28),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z683,Z4795,Z683,Z683⟩,⟨(R u84 Z1428 84),Z5768,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6887,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3469⟩⟩,⟨⟨⟨Z194,Z3830,Z194,Z194⟩,⟨(R u84 Z894 84),Z5014,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1706,Z6090,Z1706,Z1706⟩,⟨Z2749,Z7158,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z366 71),Z4231,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u93 Z1067 93),Z5298,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1992 7),Z6578,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2916,Z7345,Z2916,Z2916⟩⟩,⟨⟨(R u107 Z535 107),Z4631,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1235,Z5442,Z1235,Z1235⟩,⟨(R u44 (R u36 Z2257 36) 44),(R Z6791 u52 52),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7650 u28 28) u52 52),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),Z4860,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1490 93),Z5787,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u121 Z2547 121),Z6906,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3550,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z740 71),Z4865,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5821,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2560,Z6918,Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3839,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z902 84),Z5029,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u36 Z1726 36),Z6126,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2766 u125 125),(R Z7172 u52 52),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z386,Z4247,Z386,Z386⟩,⟨Z1079,Z5305,Z1079,Z1079⟩,⟨(R u71 Z2007 71),(R Z6622 u52 52),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2928 u128 128),(R Z7355 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z548,Z4648,Z548,Z548⟩,⟨(R u121 Z1271 121),Z5481,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6801,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3319,Z7705,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3649,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z791,Z4900,Z791,Z791⟩,⟨(R u93 Z1580 93),Z5855,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2626,(R Z6980 u52 52),Z2626,Z2626⟩⟩,⟨⟨(R u102 Z292 102),Z3885,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u84 Z944 84),Z5198,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u36 Z1819 36),Z6318,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2826,Z7216,Z2826,Z2826⟩⟩,⟨⟨Z440,Z4299,Z440,Z440⟩,⟨(R u7 Z1132 7),Z5346,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z2070 102),Z6719,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u121 Z2962 121),(R Z7446 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z584,Z4723,Z584,Z584⟩,⟨(R Z1339 u94 94),Z5609,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2401,Z6833,Z2401,Z2401⟩,⟨Z3373,(R Z7780 u52 52),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3750,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z810,Z4939,Z810,Z810⟩,⟨Z1606,Z5962,Z1606,Z1606⟩,⟨Z2658,Z7040,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z322 71),Z4046,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1007 84),Z5220,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u102 Z1899 102),Z6406,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2858,Z7271,Z2858,Z2858⟩⟩,⟨⟨Z477,Z4367,Z477,Z477⟩,⟨(R u71 Z1171 71),Z5396,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),(R Z6746 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7547,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u93 Z641 93),Z4778,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1390,Z5640,Z1390,Z1390⟩,⟨(R u107 Z2439 107),Z6866,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3422,(R Z7832 u52 52),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3803,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z864,Z4964,Z864,Z864⟩,⟨(R u1 Z1677 1),Z6038,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u84 Z2710 84),Z7075,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u7 Z339 7),Z4115,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1023,Z5275,Z1023,Z1023⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z6526 u52 52),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2878,Z7321,Z2878,Z2878⟩⟩,⟨⟨Z493,Z4564,Z493,Z493⟩,⟨(R u84 Z1219 84),Z5413,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u107 Z2235 107),Z6766,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3211,Z7605,Z3211,Z3211⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4803,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u84 Z1434 84),Z5773,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2505 u108 108) u128 128),Z6892,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3575,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z748 71),Z4882,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5831,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6922 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z247,Z3859,Z247,Z247⟩,⟨(R u84 Z906 84),Z5047,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1746,Z6150,Z1746,Z1746⟩,⟨(R Z2771 u125 125),Z7177,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z4255,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1088,Z5311,Z1088,Z1088⟩,⟨(R u71 Z2016 71),Z6642,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2940 57),Z7377,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u44 Z555 44),Z4675,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5486,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6810,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3325,(R Z7716 u52 52),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3665,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z798,Z4921,Z798,Z798⟩,⟨Z1585,Z5861,Z1585,Z1585⟩,⟨(R Z2635 u52 52),(R Z6994 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z305 7),Z3976,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z952 84),Z5203,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u36 Z1825 36),(R Z6342 u52 52),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2837,Z7226,Z2837,Z2837⟩⟩,⟨⟨Z454,Z4307,Z454,Z454⟩,⟨(R u7 Z1141 7),Z5350,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2081 u100 100),Z6726,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7463,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z595 u108 108),Z4735,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1358,Z5613,Z1358,Z1358⟩,⟨(R Z2426 u43 43),(R Z6841 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3380,Z7798,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3757,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z819 1),Z4947,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1638,Z5982,Z1638,Z1638⟩,⟨Z2662,Z7046,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z327 71),Z4058,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1011 84),Z5241,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u102 Z1905 102),Z6422,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2863,Z7278,Z2863,Z2863⟩⟩,⟨⟨Z481,Z4443,Z481,Z481⟩,⟨Z1177,Z5400,Z1177,Z1177⟩,⟨(R (R Z2161 u46 46) u58 58),Z6751,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3057 121),Z7581,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z653,Z4783,Z653,Z653⟩,⟨Z1421,Z5645,Z1421,Z1421⟩,⟨(R u107 Z2446 107),Z6875,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3428⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3818,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z884,Z4984,Z884,Z884⟩,⟨(R u65 Z1694 65),Z6054,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2735,(R Z7097 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z343 7),Z4202,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1049 u29 29),Z5290,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z6542 u28 28),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7326,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R Z517 u43 43),Z4577,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1223,Z5417,Z1223,Z1223⟩,⟨(R (R u107 Z2239 107) u108 108),Z6772,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7616 u52 52),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4828,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 Z1438 84),Z5780,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u57 Z2512 57),Z6896,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z761,Z4886,Z761,Z761⟩,⟨Z1560,Z5836,Z1560,Z1560⟩,⟨Z2598,Z6931,Z2598,Z2598⟩⟩,⟨⟨(R Z271 u38 38),Z3866,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z910,Z5051,Z910,Z910⟩,⟨Z1758,Z6202,Z1758,Z1758⟩,⟨(R u126 Z2807 126),Z7187,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4276,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1108,Z5320,Z1108,Z1108⟩,⟨(R u71 Z2022 71),(R Z6666 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2949 121),Z7387,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u44 Z564 44),Z4691,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u30 Z1305 30),Z5493,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2321 u61 61),Z6818,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3335,(R Z7741 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z35,Z3696,Z35,Z35⟩,⟨Z802,Z4930,Z802,Z802⟩,⟨(R u93 Z1590 93),Z5865,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2646,Z7016,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z314 7),Z4010,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z999 84),Z5207,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6358,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨Z2849,Z7242,Z2849,Z2849⟩⟩,⟨⟨Z462,Z4338,Z462,Z462⟩,⟨(R u7 Z1148 7),Z5377,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6732,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3019 57),(R Z7472 u52 52),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z620 u29 29),Z4744,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1365 u28 28),Z5625,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2430,Z6856,Z2430,Z2430⟩,⟨Z3386,Z7809,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3776,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z845 65),Z4951,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5998,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2693,Z7052,Z2693,Z2693⟩⟩,⟨⟨(R u71 Z331 71),Z4084,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1015 84),Z5245,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u102 Z1953 102),Z6450,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2868,(R Z7297 u28 28),Z2868,Z2868⟩⟩,⟨⟨Z485,Z4456,Z485,Z485⟩,⟨(R Z1205 u20 20),Z5405,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2187 u110 110),Z6756,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3071,(R Z7589 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u30 Z669 30),Z4792,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u84 Z1425 84),Z5650,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u44 Z2461 44),Z6884,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3445⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3827,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z890 u20 20),Z4988,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u65 Z1701 65),Z6074,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7145,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),Z4223,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u93 Z1058 93),Z5294,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1986 7),(R Z6566 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2910,Z7335,Z2910,Z2910⟩⟩,⟨⟨(R u107 Z523 107),Z4587,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u84 Z1227 84),Z5439,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u44 Z2254 44),(R Z6783 u28 28),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3255,Z7636,Z3255,Z3255⟩⟩,⟨⟨(R u7 Z719 7),Z4835,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u93 Z1484 93),Z5784,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u121 Z2541 121),Z6901,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z783,Z4894,Z783,Z783⟩,⟨(R Z1574 u29 29),Z5848,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2610,Z6964,Z2610,Z2610⟩⟩,⟨⟨(R u102 Z288 102),Z3881,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z938 u20 20),Z5055,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1791 u43 43),Z6234,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7208,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4291,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1126 u94 94),Z5326,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2054 u38 38),(R Z6710 u52 52),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u121 Z2955 121),(R Z7413 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z577,Z4704,Z577,Z577⟩,⟨Z1328,Z5502,Z1328,Z1328⟩,⟨(R (R Z2342 u110 110) u125 125),Z6824,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3353,(R (R Z7761 u28 28) u52 52),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z806,Z4934,Z806,Z806⟩,⟨(R u93 Z1595 93),Z5871,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2652,Z7026,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z318 71),Z4024,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1003 84),Z5215,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1894 u38 38),Z6378,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2854,(R (R Z7255 u28 28) u52 52),Z2854,Z2854⟩⟩,⟨⟨Z470,Z4355,Z470,Z470⟩,⟨(R u71 Z1163 71),Z5381,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6740,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3031 57),Z7505,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u93 Z628 93),Z4768,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1379,Z5632,Z1379,Z1379⟩,⟨(R u107 Z2434 107),(R Z6861 u52 52),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3413,Z7824,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3786,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z853 65),Z4959,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1659,Z6018,Z1659,Z1659⟩,⟨(R u84 Z2699 84),Z7060,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u7 Z335 7),Z4099,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1019 84),Z5271,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u102 Z1962 102),Z6502,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2874,Z7309,Z2874,Z2874⟩⟩,⟨⟨Z489,Z4467,Z489,Z489⟩,⟨Z1212,Z5409,Z1212,Z1212⟩,⟨(R u107 Z2230 107),Z6761,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3121 u108 108),(R Z7594 u28 28),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z689,Z4796,Z689,Z689⟩,⟨(R u84 Z1429 84),Z5769,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2489,Z6888,Z2489,Z2489⟩,Z3470⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3831,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z895,Z5017,Z895,Z895⟩,⟨Z1712,(R Z6094 u52 52),Z1712,Z1712⟩,⟨Z2757,Z7160,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z367 71),Z4235,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1072,Z5300,Z1072,Z1072⟩,⟨(R u7 Z1993 7),(R Z6594 u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2920,Z7346,Z2920,Z2920⟩⟩,⟨⟨(R u107 Z538 107),Z4635,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u57 Z1239 57),Z5465,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u44 Z2258 44),Z6794,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7660,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z725 7),Z4861,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5788,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u121 Z2548 121),Z6910,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3564,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z742 71),Z4866,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5822,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6919,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3841,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z903 84),Z5038,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1737 u38 38),(R Z6130 u28 28),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2767 u125 125),Z7174,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z387,Z4248,Z387,Z387⟩,⟨(R u30 Z1081 30),Z5306,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u71 Z2010 71),Z6626,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2929 u128 128),(R Z7356 u28 28),(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u44 Z550 44),Z4655,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5482,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2295,Z6806,Z2295,Z2295⟩,⟨Z3321,Z7707,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3651,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z794,Z4901,Z794,Z794⟩,⟨(R u93 Z1581 93),Z5856,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2630,Z6981,Z2630,Z2630⟩⟩,⟨⟨(R u102 Z293 102),Z3898,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u84 Z947 84),Z5200,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6322,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨Z2827,(R Z7217 u28 28),Z2827,Z2827⟩⟩,⟨⟨Z443,Z4300,Z443,Z443⟩,⟨(R u7 Z1135 7),Z5347,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z2071 102),Z6720,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u121 Z2963 121),(R (R Z7451 u28 28) u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z586,Z4727,Z586,Z586⟩,⟨(R Z1340 u94 94),Z5610,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2404,Z6834,Z2404,Z2404⟩,⟨Z3375,Z7790,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3752,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z811,Z4942,Z811,Z811⟩,⟨(R u30 Z1608 30),Z5970,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2659,Z7041,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z324 71),Z4047,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1008 84),Z5237,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u102 Z1900 102),(R Z6410 u28 28),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2859,Z7272,Z2859,Z2859⟩⟩,⟨⟨Z478,Z4429,Z478,Z478⟩,⟨(R u71 Z1172 71),Z5397,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2136,Z6747,Z2136,Z2136⟩,⟨(R u121 Z3048 121),(R Z7566 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u93 Z644 93),Z4780,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1391,Z5641,Z1391,Z1391⟩,⟨(R u107 Z2440 107),(R Z6867 u52 52),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3424,Z7847,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3805,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z869,Z4965,Z869,Z869⟩,⟨Z1680,Z6042,Z1680,Z1680⟩,⟨(R Z2713 u100 100),Z7077,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u7 Z340 7),Z4190,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1044 u29 29),Z5276,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6530,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2888,(R Z7322 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z499,Z4567,Z499,Z499⟩,⟨(R u84 Z1220 84),Z5414,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6767,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3231,Z7606,Z3231,Z3231⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4806,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u84 Z1435 84),Z5774,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z6893,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3579,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z749 71),Z4883,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5832,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6925,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z268,Z3860,Z268,Z268⟩,⟨Z907,Z5048,Z907,Z907⟩,⟨(R u102 Z1755 102),(R Z6162 u52 52),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u126 Z2800 126),Z7181,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4262,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u30 Z1093 30),Z5312,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u71 Z2018 71),(R Z6646 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2945 57),Z7378,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z557,Z4679,Z557,Z557⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5487,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6811,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3326,Z7718,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3670,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z799,Z4922,Z799,Z799⟩,⟨Z1586,Z5862,Z1586,Z1586⟩,⟨Z2642,(R Z6995 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u7 Z306 7),Z3982,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z969,Z5204,Z969,Z969⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6346,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2838,Z7227,Z2838,Z2838⟩⟩,⟨⟨Z456,Z4308,Z456,Z456⟩,⟨(R u7 Z1143 7),Z5351,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,Z6728,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7465,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z596 u108 108),Z4736,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1361,Z5614,Z1361,Z1361⟩,⟨(R Z2427 u43 43),(R Z6843 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3382,Z7800,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u1 Z823 1),Z4948,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1640,Z5986,Z1640,Z1640⟩,⟨Z2663,Z7047,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z328 71),Z4060,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1012 84),Z5242,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1914,Z6426,Z1914,Z1914⟩,⟨Z2864,Z7282,Z2864,Z2864⟩⟩,⟨⟨Z482,Z4447,Z482,Z482⟩,⟨Z1182,Z5401,Z1182,Z1182⟩,⟨Z2171,Z6752,Z2171,Z2171⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7583,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z654,Z4784,Z654,Z654⟩,⟨(R u84 Z1422 84),Z5646,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2451,(R Z6876 u52 52),Z2451,Z2451⟩,Z3430⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3823,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z885 u20 20),Z4985,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1695 65),Z6058,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7113,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z344 7),Z4203,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u93 Z1051 93),Z5291,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1977,(R Z6546 u28 28),Z1977,Z1977⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7327,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z518 u43 43),Z4579,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1224,Z5435,Z1224,Z1224⟩,⟨(R (R u107 Z2240 107) u108 108),Z6773,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7618,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4831,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1439,Z5781,Z1439,Z1439⟩,⟨(R u57 Z2518 57),Z6898,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3627,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z774,Z4887,Z774,Z774⟩,⟨Z1562,Z5837,Z1562,Z1562⟩,⟨Z2602,(R Z6936 u28 28),Z2602,Z2602⟩⟩,⟨⟨(R Z272 u38 38),Z3868,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z915,Z5052,Z915,Z915⟩,⟨(R Z1762 u100 100),Z6206,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 Z2809 126),Z7195,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4283,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1114,Z5321,Z1114,Z1114⟩,⟨(R u71 Z2023 71),Z6678,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2951 121),(R Z7390 u52 52),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z573,Z4695,Z573,Z573⟩,⟨(R (R Z1312 u28 28) u58 58),Z5497,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2334,Z6821,Z2334,Z2334⟩,⟨Z3339,(R Z7749 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3707,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z803,Z4931,Z803,Z803⟩,⟨(R u93 Z1591 93),Z5866,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2647,Z7017,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z315 7),Z4012,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1000 84),Z5209,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z6362 u28 28),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨Z2851,Z7243,Z2851,Z2851⟩⟩,⟨⟨Z464,Z4339,Z464,Z464⟩,⟨(R u7 Z1149 7),Z5378,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2115 121),Z6735,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3020 57),(R Z7488 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z621,Z4747,Z621,Z621⟩,⟨Z1372,Z5628,Z1372,Z1372⟩,⟨Z2431,Z6857,Z2431,Z2431⟩,⟨Z3388,(R Z7810 u52 52),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3778,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z847 65),Z4953,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6002,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2694,Z7056,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z332 71),Z4091,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1016 84),Z5246,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u102 Z1954 102),(R Z6454 u28 28),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2869,Z7300,Z2869,Z2869⟩⟩,⟨⟨Z486,Z4459,Z486,Z486⟩,⟨(R Z1207 u20 20),Z5406,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2188 u108 108) u110 110),Z6757,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7590 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z679,Z4793,Z679,Z679⟩,⟨Z1426,Z5652,Z1426,Z1426⟩,⟨Z2463,Z6885,Z2463,Z2463⟩,Z3446⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3828,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z891 84),Z4989,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1703 65),Z6078,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2745 u61 61),Z7153,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z364 71),Z4226,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u93 Z1060 93),Z5296,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1987 7),Z6570,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2911,Z7338,Z2911,Z2911⟩⟩,⟨⟨(R u107 Z526 107),Z4624,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1228,Z5440,Z1228,Z1228⟩,⟨(R u44 Z2255 44),Z6785,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3257,Z7638,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z720 7),Z4836,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u93 Z1485 93),Z5785,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u121 Z2542 121),Z6904,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z787,Z4895,Z787,Z787⟩,⟨(R Z1577 u29 29),Z5852,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2611,Z6966,Z2611,Z2611⟩⟩,⟨⟨(R u102 Z289 102),Z3882,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z940 u20 20),Z5056,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u107 Z1805 107),Z6270,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u126 Z2816 126),Z7209,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4292,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1127 u94 94),Z5342,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u102 Z2058 102),Z6713,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u121 Z2956 121),Z7416,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z578,Z4707,Z578,Z578⟩,⟨(R Z1336 u94 94),Z5505,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6828,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3355,(R (R Z7768 u28 28) u52 52),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3737,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z807,Z4935,Z807,Z807⟩,⟨Z1597,Z5872,Z1597,Z1597⟩,⟨Z2655,(R Z7036 u52 52),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z319 71),Z4030,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1004 84),Z5216,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1896 u38 38),Z6382,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2855,Z7265,Z2855,Z2855⟩⟩,⟨⟨Z472,Z4358,Z472,Z472⟩,⟨(R u71 Z1165 71),Z5390,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6741,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3033 57),Z7515,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z629,Z4771,Z629,Z629⟩,⟨Z1386,Z5634,Z1386,Z1386⟩,⟨Z2435,Z6862,Z2435,Z2435⟩,⟨Z3415,(R Z7825 u52 52),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z88,Z3787,Z88,Z88⟩,⟨(R u65 Z854 65),Z4960,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1663 1),(R Z6022 u52 52),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u84 Z2701 84),Z7061,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u7 Z336 7),Z4103,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1020 84),Z5272,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u102 Z1963 102),Z6506,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2875,Z7313,Z2875,Z2875⟩⟩,⟨⟨Z490,Z4561,Z490,Z490⟩,⟨(R u84 Z1213 84),Z5410,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u107 Z2232 107),(R Z6762 u52 52),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3123 u108 108) u128 128),(R (R Z7595 u28 28) u52 52),(R (R Z3123 u108 108) u128 128),(R (R Z3123 u108 108) u128 128)⟩⟩,⟨⟨(R Z699 u94 94),Z4797,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u84 Z1431 84),Z5770,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z6889,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,Z3471⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3833,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z897,Z5018,Z897,Z897⟩,⟨(R u36 Z1714 36),Z6098,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2758,Z7162,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z368 71),Z4236,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1076,Z5301,Z1076,Z1076⟩,⟨(R u7 Z1995 7),Z6602,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2923,Z7347,Z2923,Z2923⟩⟩,⟨⟨Z540,Z4639,Z540,Z540⟩,⟨(R u121 Z1265 121),Z5466,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6798,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7668,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z733 71),Z4862,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5818,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u121 Z2550 121),Z6911,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3545⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31001 ok31001)
