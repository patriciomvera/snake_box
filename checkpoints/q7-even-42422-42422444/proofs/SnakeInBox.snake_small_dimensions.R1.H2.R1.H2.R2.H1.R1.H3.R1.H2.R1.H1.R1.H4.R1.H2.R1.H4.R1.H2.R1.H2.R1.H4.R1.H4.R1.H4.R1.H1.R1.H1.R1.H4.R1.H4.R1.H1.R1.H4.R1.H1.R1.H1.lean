import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s36623 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 882787997316579350) (lf 57349)) (node (lf 55528894275619) (lf 131950455947350) (lf 55528894275619) (lf 55528894275619)) (node (lf 8338874188302428700867) (lf 9371954894725486215220) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1099008066820014244) (lf 1103496267982045206) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1253513) (lf 3178857) (lf 792723701350400036) (lf 1253513)) (node (lf 1417261) (lf 9150395792063801491480) (lf 1417261) (lf 1417261)) (node (lf 13893198019) (lf 9371864826031473524794) (lf 13893198019) (lf 13893198019)) (node (lf 16175194343) (lf 134706147819630) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013723795) (lf 1026904284635267083) (lf 108863999950918) (lf 12013723795)) (node (lf 3557187619) (lf 7822230229749414133804) (lf 3557187619) (lf 3557187619)) (node (lf 6107603027) (lf 1144030862041071700) (lf 6107603027) (lf 6107603027)) (node (lf 8523800631) (lf 1071957875511640072) (lf 8523800631) (lf 8523800631))) (node (node (lf 972861642219094152) (lf 954863185621057590) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16711622809) (lf 8855464070661142249516) (lf 16711622809) (lf 16711622809)) (node (lf 15101305037) (lf 9372063005305799114848) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 675621314274443284) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597573) (lf 3342663) (lf 82470352175126) (lf 1597573)) (node (lf 99517413499013) (lf 1026943869403299936) (lf 99517413499013) (lf 99517413499013)) (node (lf 15369609413) (lf 9150422830154240180278) (lf 15369609413) (lf 15369609413)) (node (lf 135805726941383) (lf 134703462531104) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 253969) (lf 3359091) (lf 909828290939273254) (lf 253969)) (node (lf 1062944631225090188) (lf 8855274908481676066840) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886871749) (lf 8412697184591615311930) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856913489) (lf 1103496271471706186) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14295408787) (lf 918828887084204043) (lf 7453376422963449479230) (lf 14295408787)) (node (lf 99517816152213) (lf 8855256905078282829868) (lf 99517816152213) (lf 99517816152213)) (node (lf 186922681532436) (lf 8855473099850629562452) (lf 186922681532436) (lf 186922681532436)) (node (lf 136905775325369) (lf 7305577262904345001996) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10403094669) (lf 954865384644313146) (lf 10403094669) (lf 10403094669)) (node (lf 69823216705583) (lf 8486322028001467220020) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364418639) (lf 1103473177297993736) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293455) (lf 8781541973183208931348) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630683653) (lf 3424597) (lf 972888580521803802) (lf 4630683653)) (node (lf 12282355879) (lf 1144039658134208523) (lf 12282355879) (lf 12282355879)) (node (lf 12027736550504854511622) (lf 1035927976699150390) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1621361844068098148) (lf 134701181026340) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 1433759) (lf 3383707) (lf 1071947978162028582) (lf 1433759)) (node (lf 12819243183) (lf 9371900836136794882072) (lf 12819243183) (lf 12819243183)) (node (lf 7449731147) (lf 9372026955618059157562) (lf 7449731147) (lf 7449731147)) (node (lf 9445818464107209818288) (lf 972858892499451912) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 47832446984211) (lf 837768490630152199) (lf 1071965570348073030) (lf 47832446984211)) (node (lf 105015777091751) (lf 8265060173910305767468) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104419007622332438) (lf 1035953265466703958) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1720444884563509310) (lf 101164465258508) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 6375596059) (lf 1144016568389681159) (lf 6375596059) (lf 6375596059)) (node (lf 17114325151) (lf 8043699249423435006004) (lf 17114325151) (lf 17114325151)) (node (lf 140752589652184) (lf 1103475376589717516) (lf 140752589652184) (lf 140752589652184)) (node (lf 3277083) (lf 6272631657866327261206) (lf 3277083) (lf 3277083)))) (node (node (node (lf 581639) (lf 3277151) (lf 12348801056) (lf 581639)) (node (lf 101166882275492) (lf 8043555118842196099096) (lf 101166882275492) (lf 101166882275492)) (node (lf 118761216065732) (lf 8855464076158700388406) (lf 118761216065732) (lf 118761216065732)) (node (lf 1941677) (lf 134701583761450) (lf 1941677) (lf 1941677))) (node (node (lf 11879456909) (lf 819738698689216523) (lf 972886382974910512) (lf 11879456909)) (node (lf 11879702701) (lf 8855446045267516456984) (lf 11879702701) (lf 11879702701)) (node (lf 12396716465226540220432) (lf 9150593979034708475980) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2023603) (lf 101164196823048) (lf 2023603) (lf 2023603))) (node (node (lf 18143619768329) (lf 1026919680147488820) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416639157) (lf 1026915279752052780) (lf 12416639157) (lf 12416639157)) (node (lf 50033349713947) (lf 9150612001129799385178) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105585) (lf 936849886958714892) (lf 2105585) (lf 2105585))) (node (node (lf 2885984291) (lf 1026937269984591883) (lf 2885984291) (lf 2885984291)) (node (lf 1597507) (lf 1008905279020646452) (lf 1597507) (lf 1597507)) (node (lf 1859779) (lf 1103496267847827476) (lf 1859779) (lf 1859779)) (node (lf 3195179) (lf 765694406333644822) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548869) (lf 3309887) (lf 891795195900248086) (lf 548869)) (node (lf 11611185315) (lf 139646433148939) (lf 11611185315) (lf 11611185315)) (node (lf 46734412128261) (lf 9371972909123995729972) (lf 46734412128261) (lf 46734412128261)) (node (lf 61029942616135) (lf 1103475377529241626) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 614411) (lf 3342697) (lf 118759605174308) (lf 614411)) (node (lf 3020251149) (lf 8043600154838469885976) (lf 3020251149) (lf 3020251149)) (node (lf 1679437) (lf 8412670162993851039802) (lf 1679437) (lf 1679437)) (node (lf 140203907735783) (lf 134702925856830) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7748434236364146507923) (lf 1080947480969019403) (lf 118760813297738) (lf 7748434236364146507923)) (node (lf 12550840499) (lf 8412526040109193527340) (lf 12550840499) (lf 12550840499)) (node (lf 14698586323) (lf 8855419056655101018196) (lf 14698586323) (lf 14698586323)) (node (lf 17114800375) (lf 118756383457288) (lf 17114800375) (lf 17114800375))) (node (node (lf 972878684850651272) (lf 981884780365135883) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 11584834533905444192282) (lf 9150620983040286703660) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1810637) (lf 9150666049822886068324) (lf 1810637) (lf 1810637)) (node (lf 3293449) (lf 118757188173844) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3342667) (lf 84668703834138) (lf 1335443)) (node (lf 8412526040113556504708) (lf 1080987064931844192) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369543813) (lf 8486421108292781178934) (lf 15369543813) (lf 15369543813)) (node (lf 1108016365720846534) (lf 16442441760) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 647179) (lf 3252619) (lf 101166210678822) (lf 647179)) (node (lf 3288719399) (lf 918817892639277080) (lf 3288719399) (lf 3288719399)) (node (lf 130305886822541) (lf 8412724206189379584058) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657386792662138960) (lf 134704671621200) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14295441557) (lf 981879282806915079) (lf 118760007335998) (lf 14295441557)) (node (lf 1098977826827436180) (lf 7822257251347178405932) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311307415701) (lf 9372062998708729348180) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153058410180837560) (lf 666609716973174796) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10335977612) (lf 981886982408585274) (lf 10335977612) (lf 10335977612)) (node (lf 11732412989545260630046) (lf 7527109350565335220276) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 105785658228184424395685918) (lf 1103489669972656136) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3227925) (lf 118757188681748) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11074084997) (lf 3359063) (lf 101166075904032) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 1117019159478976523) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503843527) (lf 8265123229802647207990) (lf 15503843527) (lf 15503843527)) (node (lf 16040878283) (lf 134702523793446) (lf 16040878283) (lf 16040878283))) (node (node (lf 1187857) (lf 3506559) (lf 936849888971980842) (lf 1187857)) (node (lf 16040452267) (lf 1035911484024733720) (lf 16040452267) (lf 16040452267)) (node (lf 14027448523) (lf 8486457149184428113996) (lf 14027448523) (lf 14027448523)) (node (lf 974931) (lf 6272568599774962565128) (lf 974931) (lf 974931))) (node (node (lf 84023517546408279848181766) (lf 918833289090400308) (lf 1071975472126869578) (lf 84023517546408279848181766)) (node (lf 105015642841255) (lf 9150503889449974857772) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930389) (lf 1080990361923141718) (lf 136904298930389) (lf 136904298930389)) (node (lf 1153061708850118846) (lf 738667311682322444) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 10671579287) (lf 1026932871938015243) (lf 10671579287) (lf 10671579287)) (node (lf 140200551866527) (lf 8855355988668131672116) (lf 140200551866527) (lf 140200551866527)) (node (lf 1859683) (lf 1103496267310956556) (lf 1859683) (lf 1859683)) (node (lf 3244321) (lf 738672809240461334) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1630343) (lf 3408225) (lf 936857579513495584) (lf 1630343)) (node (lf 101166882259080) (lf 9150359763266782461976) (lf 101166882259080) (lf 101166882259080)) (node (lf 118761216065672) (lf 9371981917422762115126) (lf 118761216065672) (lf 118761216065672)) (node (lf 15906676941) (lf 1103492971191943216) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027202705) (lf 918817891967762443) (lf 891817192172601406) (lf 14027202705)) (node (lf 1450157) (lf 8855464059666025971736) (lf 1450157) (lf 1450157)) (node (lf 15101206735) (lf 9150611993433217990732) (lf 15101206735) (lf 15101206735)) (node (lf 1108019663920054450) (lf 828753600028393480) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1261025489527685128) (lf 1080962874132037639) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12416639129) (lf 1144008871808516140) (lf 12416639129) (lf 12416639129)) (node (lf 1558295504352788506) (lf 9150666044325327929434) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195139) (lf 972885281047347212) (lf 3195139) (lf 3195139))) (node (node (lf 3422871587) (lf 1117009263874179083) (lf 3422871587) (lf 3422871587)) (node (lf 5033746499) (lf 1116991671688151092) (lf 5033746499) (lf 5033746499)) (node (lf 55531981545509) (lf 1103512760522489876) (lf 55531981545509) (lf 55531981545509)) (node (lf 3178801) (lf 855785094336987158) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548875) (lf 3195205) (lf 972888580253368342) (lf 548875)) (node (lf 125905692565667) (lf 1026940568519524363) (lf 125905692565667) (lf 125905692565667)) (node (lf 11953940565910645915652) (lf 9150666023434607001652) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 61029808365607) (lf 134700510019610) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 11611021453) (lf 3309935) (lf 8781541981979301953572) (lf 11611021453)) (node (lf 97318390292645) (lf 9150404799263056248856) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 9371900854828492554298) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 134703328510020) (lf 16040911055) (lf 16040911055))) (node (node (lf 46730922074117) (lf 1143997877296545816) (lf 114361558171728) (lf 46730922074117)) (node (lf 12282388643) (lf 9371756731943835041836) (lf 12282388643) (lf 12282388643)) (node (lf 14698569875) (lf 8486511196778003169364) (lf 14698569875) (lf 14698569875)) (node (lf 17114783927) (lf 666609712812425228) (lf 17114783927) (lf 17114783927))) (node (node (lf 10404369013426501148682) (lf 1026920777309929483) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 104466155454618) (lf 9372062976718496792620) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332690034719) (lf 9372026979807314968678) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244301) (lf 747678908312502292) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3457357) (lf 891813891624452122) (lf 1089541)) (node (lf 10846928735012479320070) (lf 1144037459110920203) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125908377182341) (lf 8412670160794827784246) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720617126) (lf 1103475378200330276) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 81605370723245044590002182) (lf 3449251) (lf 972886382303821862) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 8855355973274968883224) (lf 4228243499) (lf 4228243499)) (node (lf 8707854109071898083468) (lf 9371954898024021098554) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 141303419363537) (lf 16443441246) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12147925125) (lf 1035922479140667403) (lf 8781560015069509140550) (lf 12147925125)) (node (lf 30239992635415) (lf 8412553061706957799468) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002017000365523092) (lf 1080983764853276758) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007277) (lf 6272568601973985820684) (lf 2007277) (lf 2007277))) (node (node (lf 14765162636) (lf 1026922978682372154) (lf 14765162636) (lf 14765162636)) (node (lf 12819325111) (lf 8264979113515059462196) (lf 12819325111) (lf 12819325111)) (node (lf 193520556818512) (lf 134704671031304) (lf 193520556818512) (lf 193520556818512)) (node (lf 3293463) (lf 693636812966674454) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221601413) (lf 3539287) (lf 118758664650784) (lf 13221601413)) (node (lf 12416589991) (lf 1117024658043895920) (lf 12416589991) (lf 12416589991)) (node (lf 13356277897) (lf 9150566945342316298294) (lf 13356277897) (lf 13356277897)) (node (lf 130857723248842) (lf 134704671277094) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 5435957261) (lf 119855827861515) (lf 7674737340853250474026) (lf 5435957261)) (node (lf 1450033) (lf 8265123213309972791320) (lf 1450033) (lf 1450033)) (node (lf 16040714443) (lf 1008918473160179788) (lf 16040714443) (lf 16040714443)) (node (lf 679987) (lf 7674521149379438624776) (lf 679987) (lf 679987))) (node (node (lf 6715326495144419672198) (lf 954862082686615563) (lf 14496366686) (lf 6715326495144419672198)) (node (lf 135802505322647) (lf 8265096202707324796972) (lf 135802505322647) (lf 135802505322647)) (node (lf 136903762026649) (lf 1144050653250650198) (lf 136903762026649) (lf 136903762026649)) (node (lf 17249067257) (lf 972870987395973132) (lf 17249067257) (lf 17249067257))) (node (node (lf 53328528793625) (lf 116557292945492) (lf 53328528793625) (lf 53328528793625)) (node (lf 17248542905) (lf 8043735278220454035508) (lf 17248542905) (lf 17248542905)) (node (lf 6913024035) (lf 134700106776596) (lf 6913024035) (lf 6913024035)) (node (lf 3195173) (lf 972868789043773462) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1188959098322862084) (lf 3375461) (lf 1071971067906097184) (lf 1188959098322862084)) (node (lf 102816082665643) (lf 7527082313574408159256) (lf 102816082665643) (lf 102816082665643)) (node (lf 12175202411205714526218) (lf 7822338323837052616762) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 69826572574823) (lf 134701986414640) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1812111379) (lf 83571944112152) (lf 104465953521726) (lf 1812111379)) (node (lf 16174686381) (lf 9150620972045170425880) (lf 16174686381) (lf 16174686381)) (node (lf 14027432081) (lf 9371981929517390020684) (lf 14027432081) (lf 14027432081)) (node (lf 2007221) (lf 828755799051681800) (lf 2007221) (lf 2007221))) (node (node (lf 101715094462601) (lf 1116991672695062580) (lf 101715094462601) (lf 101715094462601)) (node (lf 1515701) (lf 8855419034664868462636) (lf 1515701) (lf 1515701)) (node (lf 120960977617050) (lf 8855464099248444571744) (lf 120960977617050) (lf 120960977617050)) (node (lf 3318163) (lf 972888579582279692) (lf 3318163) (lf 3318163))) (node (node (lf 12013838499) (lf 119855827861590) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 8486484157588052852788) (lf 13624713411) (lf 13624713411)) (node (lf 13134550210374361710628) (lf 1103473178237517846) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3326257) (lf 936849887629803542) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 8781587010278994346006) (lf 77978150488493595035746308)) (node (lf 15369347237) (lf 1117012562409111559) (lf 15369347237) (lf 15369347237)) (node (lf 15369543875) (lf 7822257256844736544822) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563847118798886) (lf 134701985955872) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 112711552835717) (lf 3441009) (lf 828759099599880230) (lf 112711552835717)) (node (lf 130303739076749) (lf 8043618169236979400728) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082885) (lf 1035930175722405946) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773452495) (lf 134704671539270) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10182981044251920580612) (lf 837764092583575559) (lf 130856380727406) (lf 10182981044251920580612)) (node (lf 6863008549520194945170) (lf 819749695953223724) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 186922681647172) (lf 8486529211176512684116) (lf 186922681647172) (lf 186922681647172)) (node (lf 206716307161192) (lf 6493920523659648335884) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12550627475) (lf 1116992772206690358) (lf 12550627475) (lf 12550627475)) (node (lf 483373) (lf 819754093999734836) (lf 483373) (lf 483373)) (node (lf 69825498701903) (lf 1103463281693196296) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162383) (lf 118759605043220) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630585349) (lf 3244369) (lf 7453376403172240179226) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 1080989262411497483) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630687948871) (lf 9371900852629469298742) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642343) (lf 1103490771363348516) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1695889) (lf 3187075) (lf 936839988267057190) (lf 1695889)) (node (lf 7449600047) (lf 8265096191712208519192) (lf 7449600047) (lf 7449600047)) (node (lf 6376005711) (lf 9371972912422530613306) (lf 6376005711) (lf 6376005711)) (node (lf 141303419117745) (lf 134706147213416) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1237015) (lf 1144008871808172039) (lf 118760544124998) (lf 1237015)) (node (lf 11437512784544503578646) (lf 9371783753541599313964) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 47834326425623) (lf 1035951066443415638) (lf 47834326425623) (lf 47834326425623)) (node (lf 2089087) (lf 972859992279531532) (lf 2089087) (lf 2089087))) (node (node (lf 4228128799) (lf 1080966172666970123) (lf 4228128799) (lf 4228128799)) (node (lf 12819292335) (lf 9150422829054728552500) (lf 12819292335) (lf 12819292335)) (node (lf 123709890961617) (lf 1103464381473275916) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522841) (lf 936831191234117654) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1105927) (lf 3473755) (lf 108863999754272) (lf 1105927)) (node (lf 11879620745) (lf 6641602569237720039448) (lf 11879620745) (lf 11879620745)) (node (lf 14564335813) (lf 8855446061760190873654) (lf 14564335813) (lf 14564335813)) (node (lf 130857051963562) (lf 1103478677137915946) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 3288604689) (lf 810731499300257799) (lf 1071975469979385898) (lf 3288604689)) (node (lf 11216124826914795126800) (lf 9150566928849641881624) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62128917192781) (lf 8412697194487219961932) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007251) (lf 8781325793804024987656) (lf 2007251) (lf 2007251))) (node (node (lf 819742003734659206) (lf 981883680853491723) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076626847213796245654) (lf 9150539918246993887276) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711884953) (lf 9150593986731289870426) (lf 16711884953) (lf 16711884953)) (node (lf 17249018097) (lf 792710507210866700) (lf 17249018097) (lf 17249018097))) (node (node (lf 1297089471455674384) (lf 981901273039798283) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 140750240546992) (lf 8855392017465150701620) (lf 140750240546992) (lf 140750240546992)) (node (lf 15369789603) (lf 134702523645972) (lf 15369789603) (lf 15369789603)) (node (lf 3260711) (lf 828755799991205910) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1122437) (lf 3506533) (lf 828753601907441700) (lf 1122437)) (node (lf 11745452195) (lf 8264952076524132401176) (lf 11745452195) (lf 11745452195)) (node (lf 13893214411) (lf 8412634134196832010298) (lf 13893214411) (lf 13893214411)) (node (lf 13503584177088541540430) (lf 134704134553680) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 10403094675) (lf 1008889888475185176) (lf 107764488323140) (lf 10403094675)) (node (lf 16174686353) (lf 9372062965723380514840) (lf 16174686353) (lf 16174686353)) (node (lf 132506252353681) (lf 1008922871206690900) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121147479) (lf 936849886690279432) (lf 8121147479) (lf 8121147479))) (node (node (lf 119307280490633) (lf 1144013269854748683) (lf 119307280490633) (lf 119307280490633)) (node (lf 16711622837) (lf 8486511174787770613804) (lf 16711622837) (lf 16711622837)) (node (lf 14832853205) (lf 9150621011627589025888) (lf 14832853205) (lf 14832853205)) (node (lf 3482023) (lf 6493929535256949604372) (lf 3482023) (lf 3482023))) (node (node (lf 15235113123) (lf 125353386082390) (lf 15235113123) (lf 15235113123)) (node (lf 14161600707) (lf 8412724202890844700724) (lf 14161600707) (lf 14161600707)) (node (lf 1099008066820260036) (lf 1103486372377247766) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3359031) (lf 1071957876451164182) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 90117) (lf 3211583) (lf 7453376400973216923670) (lf 90117)) (node (lf 55528894341157) (lf 136348502523990) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 8486529193584326639668) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 134704671146006) (lf 1892455) (lf 1892455))) (node (node (lf 106507) (lf 3211625) (lf 882806693040783396) (lf 106507)) (node (lf 26941055131685) (lf 9371756720948718764056) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698537163) (lf 954865381355978810) (lf 14698537163) (lf 14698537163)) (node (lf 17114734831) (lf 1103490773108179006) (lf 17114734831) (lf 17114734831))) (node (node (lf 14161207443) (lf 1035911486239457304) (lf 108864000032838) (lf 14161207443)) (node (lf 3959873587) (lf 810742496698466348) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 8265123246295321624660) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 891787499318853640) (lf 7986798679) (lf 7986798679))) (node (node (lf 972878684850667668) (lf 954863182198259723) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1531963) (lf 9150611975841031946284) (lf 1531963) (lf 1531963)) (node (lf 1843421) (lf 8855473108646722584676) (lf 1843421) (lf 1843421)) (node (lf 3211529) (lf 675621314945531924) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204359) (lf 3162443) (lf 1071939182069088278) (lf 1204359)) (node (lf 125906229502117) (lf 1026943867054456843) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758931077) (lf 8043699250522946633782) (lf 13758931077) (lf 13758931077)) (node (lf 135805726941351) (lf 134703730999328) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385041) (lf 3391859) (lf 936849888703545382) (lf 385041)) (node (lf 1062946280693858444) (lf 9150422813661565763608) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 112713566560397) (lf 8855419042361449857082) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913457) (lf 134704671572042) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117110136283283) (lf 954857684640038919) (lf 7674737351848366751806) (lf 117110136283283)) (node (lf 101716973625493) (lf 9150404810258172526636) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307530389) (lf 9150621005030519259220) (lf 119311307530389) (lf 119311307530389)) (node (lf 1153058410315284696) (lf 7453151215494289850380) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14832328853) (lf 954865381221548043) (lf 14832328853) (lf 14832328853)) (node (lf 69823216705567) (lf 8855256909476329340980) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825364418591) (lf 1103478674856214536) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326223) (lf 972888580119150612) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630814725) (lf 3473749) (lf 972891879056736282) (lf 4630814725)) (node (lf 15503581351) (lf 1080990363466727526) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821735768159698950) (lf 1080963973643943990) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040960203) (lf 134701181108260) (lf 16040960203) (lf 16040960203))) (node (node (lf 1695903) (lf 3408255) (lf 972874287944171562) (lf 1695903)) (node (lf 16040468655) (lf 981868287690981400) (lf 16040468655) (lf 16040468655)) (node (lf 6375989319) (lf 9372062984415078187066) (lf 6375989319) (lf 6375989319)) (node (lf 1153054011731607728) (lf 666607517949919240) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 47832447049751) (lf 837768495797583924) (lf 972891882277961802) (lf 47832447049751)) (node (lf 105015777091735) (lf 8412634126500250615852) (lf 105015777091735) (lf 105015777091735)) (node (lf 12618104422856248573974) (lf 1080989262411497558) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141304358887615) (lf 118756651302924) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 4228112407) (lf 1144016568994218042) (lf 4228112407) (lf 4228112407)) (node (lf 105015911309487) (lf 8265060178308352278580) (lf 105015911309487) (lf 105015911309487)) (node (lf 140752589652176) (lf 1103478675124649996) (lf 140752589652176) (lf 140752589652176)) (node (lf 3293467) (lf 6493992586751244533782) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1122439) (lf 3318163) (lf 12348882976) (lf 1122439)) (node (lf 96768164659336) (lf 8264916047727113371672) (lf 96768164659336) (lf 96768164659336)) (node (lf 972891882010476680) (lf 9150611981338590085174) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 16175177957) (lf 134702523875376) (lf 16175177957) (lf 16175177957))) (node (node (lf 14026940557) (lf 837753097467133959) (lf 8781541988576371720240) (lf 14026940557)) (node (lf 1450159) (lf 9150593950447406153752) (lf 1450159) (lf 1450159)) (node (lf 12396716473473078771728) (lf 9371954907919625748556) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1859795) (lf 118756382867464) (lf 1859795) (lf 1859795))) (node (node (lf 18143619751945) (lf 1026919677798285323) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107974297) (lf 1035922479141011500) (lf 101717107974297) (lf 101717107974297)) (node (lf 1558297154224275530) (lf 9371972930014716657754) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 2105569) (lf 118759604977676) (lf 2105569) (lf 2105569))) (node (node (lf 3422855203) (lf 1035944471588290644) (lf 3422855203) (lf 3422855203)) (node (lf 4765294659) (lf 1026919677798563892) (lf 4765294659) (lf 4765294659)) (node (lf 1859747) (lf 134704671129620) (lf 1859747) (lf 1859747)) (node (lf 3244331) (lf 828759098526138390) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548871) (lf 3350935) (lf 891795196571336726) (lf 548871)) (node (lf 12148056227) (lf 1008926172358901850) (lf 12148056227) (lf 12148056227)) (node (lf 55531042021381) (lf 8855473082258443518004) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029942616103) (lf 1103490770692259866) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1155085) (lf 3162479) (lf 101166076379172) (lf 1155085)) (node (lf 3288703013) (lf 8412535036313332006936) (lf 3288703013) (lf 3288703013)) (node (lf 44535388921925) (lf 8486457139288823463994) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203907735759) (lf 134702925938750) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1220629) (lf 1116976278524854279) (lf 111063023206474) (lf 1220629)) (node (lf 12148170915) (lf 8486313016404165951532) (lf 12148170915) (lf 12148170915)) (node (lf 14295916739) (lf 9150566961834990714964) (lf 14295916739) (lf 14295916739)) (node (lf 16712130791) (lf 1071931485487611912) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 1008906381149601846) (lf 1269787) (lf 1269787)) (node (lf 105015911276715) (lf 9371981911925203976236) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690034775) (lf 9372026978707803340900) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326217) (lf 81370168950804) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3375437) (lf 828753601236353050) (lf 1597587)) (node (lf 1368103) (lf 1117015861950873696) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 9150503894947532996662) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720846502) (lf 16442523680) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 385055) (lf 3375481) (lf 1071957877524906022) (lf 385055)) (node (lf 4228259887) (lf 8043699234030272217112) (lf 4228259887) (lf 4228259887)) (node (lf 8707854109071898132676) (lf 8486511182484352008250) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1657386792662138928) (lf 134704133816400) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 99516071190661) (lf 981879282806915083) (lf 7674755370644922777670) (lf 99516071190661)) (node (lf 1098979476296204436) (lf 837764094462738476) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9003002018649834406084) (lf 1008926169741606998) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2105589) (lf 666609717644263436) (lf 2105589) (lf 2105589))) (node (node (lf 14765211796) (lf 981886979388424203) (lf 14765211796) (lf 14765211796)) (node (lf 11732696719070832476190) (lf 7822257255745224917044) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 105785658223678075989245982) (lf 1103490769484300296) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162391) (lf 1071975468502990868) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221568645) (lf 3408215) (lf 101166210138144) (lf 13221568645)) (node (lf 11879637157) (lf 1144040758250029158) (lf 11879637157) (lf 11879637157)) (node (lf 1035941177349128326) (lf 8412697182392592056374) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040878251) (lf 1103489671985922086) (lf 16040878251) (lf 16040878251))) (node (node (lf 1140957193) (lf 98965106622475) (lf 118759605223466) (lf 1140957193)) (node (lf 12819226791) (lf 1080947480969527320) (lf 12819226791) (lf 12819226791)) (node (lf 14027448519) (lf 8855392030659290234956) (lf 14027448519) (lf 14027448519)) (node (lf 974899) (lf 6493929528659879837704) (lf 974899) (lf 974899))) (node (node (lf 84023517546408279781031942) (lf 918833285130780683) (lf 118761215213648) (lf 84023517546408279781031942)) (node (lf 105015642841239) (lf 9371864818334892130348) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709622493337) (lf 1144040757645852758) (lf 123709622493337) (lf 123709622493337)) (node (lf 140754603131070) (lf 828753600296828940) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 12819095707) (lf 1035940071326973963) (lf 12819095707) (lf 12819095707)) (node (lf 140200551833759) (lf 9150503893848021368884) (lf 140200551833759) (lf 140200551833759)) (node (lf 6913040483) (lf 134704671064076) (lf 6913040483) (lf 6913040483)) (node (lf 3277089) (lf 828753600967917590) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1122313) (lf 3440993) (lf 1071965570347876384) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 9371720692151699734552) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 118761216049288) (lf 9150666024534118629430) (lf 118761216049288) (lf 118761216049288)) (node (lf 15906676909) (lf 1103496269726875696) (lf 15906676909) (lf 15906676909))) (node (node (lf 936845489248239752) (lf 954846692946640920) (lf 936853188446388286) (lf 936845489248239752)) (node (lf 11879686289) (lf 9150611964845915668504) (lf 11879686289) (lf 11879686289)) (node (lf 16174948559) (lf 9371972922318135263308) (lf 16174948559) (lf 16174948559)) (node (lf 2040053) (lf 7305658325498614562824) (lf 2040053) (lf 2040053))) (node (node (lf 84122774184073) (lf 1080962875676033076) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622839) (lf 8265123224305089069100) (lf 16711622839) (lf 16711622839)) (node (lf 12765570287405265141786) (lf 9372026973210245202010) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227907) (lf 7453376395475658784780) (lf 3227907) (lf 3227907))) (node (node (lf 6644097059) (lf 1144030862041055239) (lf 6644097059) (lf 6644097059)) (node (lf 5570617411) (lf 1144013269855027252) (lf 5570617411) (lf 5570617411)) (node (lf 57731139018789) (lf 1103466581167652886) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211569) (lf 882806692101259286) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 286739) (lf 3227973) (lf 909809594409762838) (lf 286739)) (node (lf 125906229436579) (lf 1035947770123173978) (lf 125906229436579) (lf 125906229436579)) (node (lf 11953940565911115702276) (lf 9372026952319524274228) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 56631493189671) (lf 134701180551200) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 13758505101) (lf 3342703) (lf 972888581192892452) (lf 13758505101)) (node (lf 97318390292621) (lf 7527109335172172431384) (lf 97318390292621) (lf 97318390292621)) (node (lf 1495239061920104516) (lf 981886979388653626) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16040911023) (lf 134703328591940) (lf 16040911023) (lf 16040911023))) (node (node (lf 46732801155093) (lf 810742494416699399) (lf 1071971072872398928) (lf 46732801155093)) (node (lf 12282388627) (lf 6863008545114027376684) (lf 12282388627) (lf 12282388627)) (node (lf 981901281160872082) (lf 8855446078252865290324) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 16577781943) (lf 6051198665889813790732) (lf 16577781943) (lf 16577781943))) (node (node (lf 85232590957989897410068490) (lf 1035927978913873974) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 104466155389082) (lf 6863008549512073887796) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332690001999) (lf 9372063008604333998182) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260685) (lf 972870987932844052) (lf 3260685) (lf 3260685)))) (node (node (node (lf 872488965) (lf 3490125) (lf 909828290133966874) (lf 872488965)) (node (lf 10847144907794593103878) (lf 1035953267681312868) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670172895966150788) (lf 8486457137089800208438) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870067985174806694) (lf 1103478676735262756) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187975) (lf 3473785) (lf 891803991993270310) (lf 1187975)) (node (lf 7449468971) (lf 9150503878454858579992) (lf 7449468971) (lf 7449468971)) (node (lf 1695823) (lf 8486529196882861523002) (lf 1695823) (lf 1695823)) (node (lf 141303419363505) (lf 16443441256) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14295408773) (lf 1080958476085461003) (lf 972891882009526342) (lf 14295408773)) (node (lf 34638307581975) (lf 8486340038001930223660) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002018649834291348) (lf 1117012562409111638) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007261) (lf 6493929530858903093260) (lf 2007261) (lf 2007261))) (node (node (lf 1302559) (lf 1026922976333217803) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 8412553066105004310580) (lf 12819325103) (lf 12819325103)) (node (lf 193520556818464) (lf 134699301978120) (lf 193520556818464) (lf 193520556818464)) (node (lf 3326231) (lf 792716001010778134) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074183301) (lf 3359067) (lf 118759067353120) (lf 11074183301)) (node (lf 11879637129) (lf 1117024657037197323) (lf 11879637129) (lf 11879637129)) (node (lf 14564335815) (lf 9371927874227233570870) (lf 14564335815) (lf 14564335815)) (node (lf 130857723248810) (lf 134701315244070) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 2214731785) (lf 123154362793995) (lf 972886382572257322) (lf 2214731785)) (node (lf 62125695688749) (lf 8412697165899917639704) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040714439) (lf 1035940071327055948) (lf 16040714439) (lf 16040714439)) (node (lf 1666396739890462770) (lf 972859992011096072) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 711652314142883974) (lf 98965106901044) (lf 130856380121182) (lf 711652314142883974)) (node (lf 7010591510958326464662) (lf 8412670155297269645356) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711950553) (lf 8412724223781565628506) (lf 16711950553) (lf 16711950553)) (node (lf 17249067249) (lf 765688908775505932) (lf 17249067249) (lf 17249067249))) (node (node (lf 53328528744465) (lf 116554004594699) (lf 53328528744465) (lf 53328528744465)) (node (lf 17248542897) (lf 8265096207105371308084) (lf 17248542897) (lf 17248542897)) (node (lf 15504023779) (lf 1103472078591655956) (lf 15504023779) (lf 15504023779)) (node (lf 3162407) (lf 747680007824130070) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1188963496369373188) (lf 3391845) (lf 14496284704) (lf 1188963496369373188)) (node (lf 11745468587) (lf 7822230218754297856024) (lf 11745468587) (lf 11745468587)) (node (lf 12175256455500821782538) (lf 918836584336949306) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 62129856897071) (lf 1103512762401538096) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1812127763) (lf 83568655269899) (lf 909834889216999492) (lf 1812127763)) (node (lf 1450129) (lf 9371981900930087698456) (lf 1450129) (lf 1450129)) (node (lf 16175079633) (lf 9150666036628746534988) (lf 16175079633) (lf 16175079633)) (node (lf 2023543) (lf 855785093397463048) (lf 2023543) (lf 2023543))) (node (node (lf 119307280507017) (lf 1116991671687872523) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416622745) (lf 9150566939844758159404) (lf 12416622745) (lf 12416622745)) (node (lf 120960977551514) (lf 9150612004428334268512) (lf 120960977551514) (lf 120960977551514)) (node (lf 3326211) (lf 118756651892748) (lf 3326211) (lf 3326211))) (node (node (lf 15235063971) (lf 119852807929867) (lf 15235063971) (lf 15235063971)) (node (lf 14161584323) (lf 8855419039062914973748) (lf 14161584323) (lf 14161584323)) (node (lf 1603336999258325028) (lf 1103475377260806166) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375413) (lf 118759605059606) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 118757322899478) (lf 1106053)) (node (lf 12148056197) (lf 1117012563415990362) (lf 12148056197) (lf 12148056197)) (node (lf 117111747289283) (lf 8264979114614571089974) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526599) (lf 16443179040) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 13758734477) (lf 3457393) (lf 855785095410728998) (lf 13758734477)) (node (lf 792728653582860428) (lf 8264979098121896673304) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510062301387) (lf 1080966172667199546) (lf 121510062301387) (lf 121510062301387)) (node (lf 140203773452463) (lf 134703462727750) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10268876947) (lf 837764097751072812) (lf 12348883038) (lf 10268876947)) (node (lf 1482805) (lf 8043600165833586163756) (lf 1482805) (lf 1482805)) (node (lf 186922681647124) (lf 8855464092651374805076) (lf 186922681647124) (lf 186922681647124)) (node (lf 206716307161192) (lf 828743704692031500) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14698111123) (lf 1144014369970962486) (lf 14698111123) (lf 14698111123)) (node (lf 434221) (lf 8043600170231632674868) (lf 434221) (lf 434221)) (node (lf 69825498701855) (lf 1103464381204840456) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211535) (lf 101165002719252) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409392645) (lf 3342673) (lf 7674737332057157451802) (lf 1409392645)) (node (lf 11745419427) (lf 1117018060974129252) (lf 11745419427) (lf 11745419427)) (node (lf 12027664488512300269574) (lf 981884780365398070) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66528037642341) (lf 1103492970386636836) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1302663) (lf 3219847) (lf 118758396641318) (lf 1302663)) (node (lf 91277957943850287122169894) (lf 8412670144302153367576) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7449747535) (lf 9150620990736868098106) (lf 7449747535) (lf 7449747535)) (node (lf 1153054011731837136) (lf 5460866824533992112136) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 30238247673875) (lf 1144008871808172043) (lf 118760544206918) (lf 30238247673875)) (node (lf 11437512780695877238806) (lf 7822338316140471222316) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232641372183) (lf 1080987063388209238) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826438225983) (lf 675616916899020812) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6375612447) (lf 1116994970222804999) (lf 6375612447) (lf 6375612447)) (node (lf 12819292319) (lf 9371783757939645825076) (lf 12819292319) (lf 12819292319)) (node (lf 141302345441489) (lf 134699569905676) (lf 141302345441489) (lf 141302345441489)) (node (lf 3162395) (lf 118757322391574) (lf 3162395) (lf 3162395)))) (node (node (node (lf 73735) (lf 3490139) (lf 111063023042592) (lf 73735)) (node (lf 12416491657) (lf 6715389545532692463640) (lf 12416491657) (lf 12416491657)) (node (lf 14027366537) (lf 9150593966940080570422) (lf 14027366537) (lf 14027366537)) (node (lf 1974509) (lf 1103490771766001706) (lf 1974509) (lf 1974509))) (node (node (lf 5436088337) (lf 810731504870522904) (lf 891813893100847152) (lf 5436088337)) (node (lf 11216124826914795126800) (lf 9371927857734559154200) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53331750395921) (lf 8486484170782192386124) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007219) (lf 828747002958528520) (lf 2007219) (lf 2007219))) (node (node (lf 1253401) (lf 1008905279020367879) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 9371900847131911159852) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1117015867454554264) (lf 9371954915616207143002) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 17249018081) (lf 882806691430170636) (lf 17249018081) (lf 17249018081))) (node (node (lf 10625756950164884619280) (lf 1008922871206674439) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 17181425848) (lf 9150539922645040398388) (lf 17181425848) (lf 17181425848)) (node (lf 1892579) (lf 1103486372243030036) (lf 1892579) (lf 1892579)) (node (lf 3309863) (lf 7305676347593705472022) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10268844169) (lf 3359079) (lf 972870989006585892) (lf 10268844169)) (node (lf 12550791339) (lf 8412526029114077249560) (lf 12550791339) (lf 12550791339)) (node (lf 120410282221763) (lf 8486421110491804434490) (lf 120410282221763) (lf 120410282221763)) (node (lf 13503521126143398363182) (lf 16443441336) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12013707411) (lf 1008889885857349643) (lf 909835988728627270) (lf 12013707411)) (node (lf 1466419) (lf 6715425585324827770924) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906966672) (lf 1026937269984608340) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8121147447) (lf 118759604944904) (lf 8121147447) (lf 8121147447))) (node (node (lf 119309428007061) (lf 837769595309211702) (lf 119309428007061) (lf 119309428007061)) (node (lf 1515673) (lf 8855446056262632734764) (lf 1515673) (lf 1515673)) (node (lf 14832853197) (lf 9371981940512506298464) (lf 14832853197) (lf 14832853197)) (node (lf 3514795) (lf 828744804740546580) (lf 3514795) (lf 3514795))) (node (node (lf 8338730055520019054755) (lf 125351037157387) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235342531) (lf 8486511179185817124916) (lf 15235342531) (lf 15235342531)) (node (lf 1099008066820260004) (lf 1103489670912180246) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3408183) (lf 855766399552307222) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 155653) (lf 3244351) (lf 7674737329858134196246) (lf 155653)) (node (lf 10773132750418740527108) (lf 136347495612427) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55531042021443) (lf 8855464075059188760628) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731273482311) (lf 134700241502230) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 221195) (lf 3228009) (lf 891813892295540772) (lf 221195)) (node (lf 26941055131661) (lf 6863008534118911098904) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698504387) (lf 8043735281518988918842) (lf 14698504387) (lf 14698504387)) (node (lf 16175194319) (lf 1103496270666399806) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013756563) (lf 1035911484024225803) (lf 1071965575314260038) (lf 12013756563)) (node (lf 3691405347) (lf 8043591158634331406380) (lf 3691405347) (lf 3691405347)) (node (lf 5839151171) (lf 8412697198885266473044) (lf 5839151171) (lf 5839151171)) (node (lf 7986798647) (lf 8781541966586139164680) (lf 7986798647) (lf 7986798647))) (node (node (lf 7969822186296669536392) (lf 100064618528822) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4228341787) (lf 9371972904725949218860) (lf 4228341787) (lf 4228341787)) (node (lf 14832804045) (lf 9150621013826612281444) (lf 14832804045) (lf 14832804045)) (node (lf 3227913) (lf 792714901499150356) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335431) (lf 3195211) (lf 101165404782618) (lf 1335431)) (node (lf 125905692565637) (lf 1035951068658057312) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369674949) (lf 8265060179407863906358) (lf 15369674949) (lf 15369674949)) (node (lf 131407143297191) (lf 134704133701664) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647185) (lf 3424627) (lf 118759605190694) (lf 647185)) (node (lf 1433647) (lf 9371783742546483036184) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 9150566947541339553850) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856716849) (lf 134703731163210) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10268876933) (lf 954857684640038923) (lf 972891881472655422) (lf 10268876933)) (node (lf 1098979476296319140) (lf 9371765739143089799212) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 117112149942421) (lf 9150666041026793046100) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153058410315284664) (lf 7674512144379207122956) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14832328845) (lf 102263641784378) (lf 14832328845) (lf 14832328845)) (node (lf 69823216672815) (lf 9150404814656219037748) (lf 69823216672815) (lf 69823216672815)) (node (lf 105784551419033653416149022) (lf 134702523547656) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178773) (lf 936830092662407188) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9463472261) (lf 3490133) (lf 8781587012478017601562) (lf 9463472261)) (node (lf 15503646887) (lf 1080990361923141643) (lf 15503646887) (lf 15503646887)) (node (lf 13893165251) (lf 1116992771199778870) (lf 13893165251) (lf 13893165251)) (node (lf 16040960171) (lf 1103512761596231716) (lf 16040960171) (lf 16040960171))) (node (node (lf 1695919) (lf 3441023) (lf 792726999885283370) (lf 1695919)) (node (lf 11745452199) (lf 1008889885857857560) (lf 11745452199) (lf 11745452199)) (node (lf 7449731143) (lf 8043735291414593568844) (lf 7449731143) (lf 7449731143)) (node (lf 1153054011597390000) (lf 6051207670890045292552) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 84022336846697872777953286) (lf 837768490630152203) (lf 936859779476357194) (lf 84022336846697872777953286)) (node (lf 101717107859607) (lf 8486421102795223040044) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038389123694614) (lf 1117018059967332438) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204310388927) (lf 828752500785184780) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6375596055) (lf 1144016568389681163) (lf 6375596055) (lf 6375596055)) (node (lf 105015911309471) (lf 8412634130898297126964) (lf 105015911309471) (lf 105015911309471)) (node (lf 140752589619408) (lf 134702523580428) (lf 140752589619408) (lf 140752589619408)) (node (lf 3326235) (lf 828752501456273430) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1237127) (lf 3342687) (lf 118760006991904) (lf 1237127)) (node (lf 101166211170440) (lf 8412490000317058220056) (lf 101166211170440) (lf 101166211170440)) (node (lf 114362498449544) (lf 9371972910223507357750) (lf 114362498449544) (lf 114362498449544)) (node (lf 16175177933) (lf 1103489672657010736) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879456905) (lf 837753102634795032) (lf 972888581998198832) (lf 11879456905)) (node (lf 16174686383) (lf 9371954879332323426328) (lf 16174686383) (lf 16174686383)) (node (lf 14027448525) (lf 8486529206778466173004) (lf 14027448525) (lf 14027448525)) (node (lf 1859763) (lf 74773099184136) (lf 1859763) (lf 1859763))) (node (node (lf 1261025489527685140) (lf 1035926879402246196) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 136901614297269) (lf 1080958476085805100) (lf 136901614297269) (lf 136901614297269)) (node (lf 1558297154224275482) (lf 9150621008329054142554) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162371) (lf 101164465766412) (lf 3162371) (lf 3162371))) (node (node (lf 6644080675) (lf 1035944469373550603) (lf 6644080675) (lf 6644080675)) (node (lf 5033730115) (lf 1035926877187522612) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 134700107284500) (lf 1876069) (lf 1876069)) (node (lf 3309867) (lf 7305703369191469744150) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 8781541974282720559126) (lf 155659)) (node (lf 15369281699) (lf 1008926169741606923) (lf 15369281699) (lf 15369281699)) (node (lf 11953868503918561476612) (lf 9150620987438333214772) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 57731273252903) (lf 134704671178778) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9887652990688889487364) (lf 3244399) (lf 7453376408669798318116) (lf 9887652990688889487364)) (node (lf 26941055082509) (lf 8486322012608304431128) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921869) (lf 8855392020763685584954) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203907735727) (lf 1103490773510832196) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46730922074131) (lf 1116976279532273688) (lf 118761215950928) (lf 46730922074131)) (node (lf 12148170899) (lf 8855247897879028072492) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 9371927890719907987540) (lf 14295916691) (lf 14295916691)) (node (lf 16712130743) (lf 5534689831825006821388) (lf 16712130743) (lf 16712130743))) (node (node (lf 10404224882845061103626) (lf 1008906378532012043) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105015911211163) (lf 9150666019036560490540) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034767) (lf 9372063007504822370404) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178765) (lf 828753600833699860) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597603) (lf 3391821) (lf 828755800259641370) (lf 1597603)) (node (lf 56628540137507) (lf 1117015860944044043) (lf 56628540137507) (lf 56628540137507)) (node (lf 117111747289221) (lf 8043735279319965663286) (lf 117111747289221) (lf 117111747289221)) (node (lf 1071983720075411622) (lf 134706147213344) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 647199) (lf 3408249) (lf 7453376409769309945894) (lf 647199)) (node (lf 7449485359) (lf 8412634115505134338072) (lf 7449485359) (lf 7449485359)) (node (lf 8707854109071898132620) (lf 8855446063959214129210) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657386792259289136) (lf 134704133898320) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 117108257235077) (lf 1008900880973791243) (lf 972888583474593862) (lf 117108257235077)) (node (lf 1499191) (lf 8043618180232095678508) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 1026940568519524438) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2105581) (lf 8781316788803793485836) (lf 2105581) (lf 2105581))) (node (node (lf 14765211788) (lf 1008908580172857402) (lf 14765211788) (lf 14765211788)) (node (lf 11732696719070564040734) (lf 837768492509249588) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1843297) (lf 1103492968507588616) (lf 1843297) (lf 1843297)) (node (lf 3227927) (lf 828747003898052630) (lf 3227927) (lf 3227927)))) (node (node (node (lf 10000375941) (lf 3424599) (lf 891803990382395424) (lf 10000375941)) (node (lf 12416508069) (lf 1144040757645852683) (lf 12416508069) (lf 12416508069)) (node (lf 14027382981) (lf 8486484158687564480566) (lf 14027382981) (lf 14027382981)) (node (lf 16040681643) (lf 1103490771497566246) (lf 16040681643) (lf 16040681643))) (node (node (lf 2214731789) (lf 102263641554955) (lf 972885283060613162) (lf 2214731789)) (node (lf 16040452263) (lf 1116976278525362200) (lf 16040452263) (lf 16040452263)) (node (lf 16040730831) (lf 9150539935839179931724) (lf 16040730831) (lf 16040730831)) (node (lf 811091) (lf 828744803935240200) (lf 811091) (lf 811091))) (node (node (lf 100615582834835) (lf 954862082686615559) (lf 1071975472529522768) (lf 100615582834835)) (node (lf 105015642742935) (lf 954857684774584364) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885013) (lf 1117024657037197398) (lf 16711885013) (lf 16711885013)) (node (lf 140754603065534) (lf 828755799320117260) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 12819095703) (lf 1117004866834595916) (lf 12819095703) (lf 12819095703)) (node (lf 9371806279240076607646) (lf 9371864822732938641460) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6778806307) (lf 134699570495500) (lf 6778806307) (lf 6778806307)) (node (lf 3326241) (lf 7305658333195195957270) (lf 3326241) (lf 3326241)))) (node (node (node (lf 9739988966106397196292) (lf 3490145) (lf 118760812396576) (lf 9739988966106397196292)) (node (lf 10994466657705893576714) (lf 6715425574329711493144) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1663051) (lf 9372026953419035902006) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 134704671359024) (lf 15906480301) (lf 15906480301))) (node (node (lf 1204243) (lf 954846689523597323) (lf 118760007991358) (lf 1204243)) (node (lf 16174686381) (lf 9371972893730832941080) (lf 16174686381) (lf 16174686381)) (node (lf 15101206733) (lf 8855473095452583051340) (lf 15101206733) (lf 15101206733)) (node (lf 2007269) (lf 747672311242735624) (lf 2007269) (lf 2007269))) (node (node (lf 101715094462613) (lf 1080962874132037643) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639129) (lf 8412697176895033917484) (lf 12416639129) (lf 12416639129)) (node (lf 121510733373595) (lf 9372063002007264231514) (lf 121510733373595) (lf 121510733373595)) (node (lf 3252619) (lf 972886380558991372) (lf 3252619) (lf 3252619))) (node (node (lf 11208532131) (lf 1144030862645379156) (lf 11208532131) (lf 11208532131)) (node (lf 6644359235) (lf 8265123228703135580212) (lf 6644359235) (lf 6644359235)) (node (lf 1603338648727339076) (lf 134700240994326) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3244337) (lf 891813891356016662) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548883) (lf 3342661) (lf 972891878788300822) (lf 548883)) (node (lf 12148121765) (lf 1035947767908483083) (lf 12148121765) (lf 12148121765)) (node (lf 13758931139) (lf 9372062981116543303732) (lf 13758931139) (lf 13758931139)) (node (lf 61029808136231) (lf 134701314785312) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 11610988677) (lf 3375473) (lf 1071975469576732708) (lf 11610988677)) (node (lf 95119232770189) (lf 7822257240352062128152) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495239061920104460) (lf 1008908577555529786) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 17114718415) (lf 1103492972668338246) (lf 17114718415) (lf 17114718415))) (node (node (lf 46732801122309) (lf 810742499986800684) (lf 14497022046) (lf 46732801122309)) (node (lf 12550824099) (lf 7527091331768779194412) (lf 12550824099) (lf 12550824099)) (node (lf 1744981) (lf 9150593983432754987092) (lf 1744981) (lf 1744981)) (node (lf 1144050661371723958) (lf 6124985642184786214924) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 12550660251) (lf 1035927976698888203) (lf 12550660251) (lf 12550660251)) (node (lf 102816283967642) (lf 7527091336166825705524) (lf 102816283967642) (lf 102816283967642)) (node (lf 69825498701911) (lf 9372063014101892137072) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293453) (lf 972874286467776532) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409359877) (lf 3178833) (lf 936849887898239002) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 1035953265466703883) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1630279) (lf 8855392018564662329398) (lf 1630279) (lf 1630279)) (node (lf 62129454243941) (lf 134702523777060) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1302673) (lf 3506553) (lf 972888581327110182) (lf 1302673)) (node (lf 4228243495) (lf 9371864807339775852568) (lf 4228243495) (lf 4228243495)) (node (lf 5436465227) (lf 8855464078357723643962) (lf 5436465227) (lf 5436465227)) (node (lf 132507191877809) (lf 134706148081774) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14295670933) (lf 1116987274648551468) (lf 936857580453101638) (lf 14295670933)) (node (lf 11437260579116744491030) (lf 8855274919476792344620) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52232641470535) (lf 1144034160575987798) (lf 52232641470535) (lf 52232641470535)) (node (lf 1941725) (lf 828744804203675660) (lf 1941725) (lf 1941725))) (node (node (lf 2214846491) (lf 1035930177937129530) (lf 2214846491) (lf 2214846491)) (node (lf 12819325087) (lf 8486340042399976734772) (lf 12819325087) (lf 12819325087)) (node (lf 1585320401457250336) (lf 134699302060040) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3408153) (lf 101165136347158) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221666949) (lf 3391835) (lf 104465953177632) (lf 13221666949)) (node (lf 12416508041) (lf 1144050653854679160) (lf 12416508041) (lf 12416508041)) (node (lf 14027382921) (lf 8412724203990356328502) (lf 14027382921) (lf 14027382921)) (node (lf 130857723052202) (lf 134701315325990) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 3288473609) (lf 126452897726475) (lf 972888581595545642) (lf 3288473609)) (node (lf 62125695672337) (lf 8486484142194890063896) (lf 62125695672337) (lf 62125695672337)) (node (lf 1712209) (lf 1080976068271849548) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 675614717204676616) (lf 2023669) (lf 2023669))) (node (node (lf 819738705199775878) (lf 98961818288139) (lf 130856380121192) (lf 819738705199775878)) (node (lf 9076653869361651925158) (lf 8486457131592242069548) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272217) (lf 8486511200076538052698) (lf 15101272217) (lf 15101272217)) (node (lf 17249067233) (lf 765688909446594572) (lf 17249067233) (lf 17249067233))) (node (node (lf 1297054836638023696) (lf 981901273039798279) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 17248493745) (lf 8412670159695316156468) (lf 17248493745) (lf 17248493745)) (node (lf 1876195) (lf 1103473178103300116) (lf 1876195) (lf 1876195)) (node (lf 3211559) (lf 747680008495218710) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1188963496839159814) (lf 3424613) (lf 14496366624) (lf 1188963496839159814)) (node (lf 11611234467) (lf 810731501582188568) (lf 11611234467) (lf 11611234467)) (node (lf 12175256455500754599946) (lf 8043699252721969889338) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 69826572574799) (lf 134703329247300) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5570224147) (lf 981868290710913048) (lf 936856486981271620) (lf 5570224147)) (node (lf 1974449) (lf 9150666008041444212760) (lf 1974449) (lf 1974449)) (node (lf 15101206673) (lf 9372062994310682837068) (lf 15101206673) (lf 15101206673)) (node (lf 8523817079) (lf 882806691161735176) (lf 8523817079) (lf 8523817079))) (node (node (lf 119309428007063) (lf 1144013269854748679) (lf 119309428007063) (lf 119309428007063)) (node (lf 16711622837) (lf 9371927868729675431980) (lf 16711622837) (lf 16711622837)) (node (lf 990912328639266970) (lf 9371972933313251541088) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3350935) (lf 1071975467966119948) (lf 3350935) (lf 3350935))) (node (node (lf 11476983971) (lf 123154362794070) (lf 11476983971) (lf 11476983971)) (node (lf 15235326147) (lf 9150566944242804670516) (lf 15235326147) (lf 15235326147)) (node (lf 1603338648727093284) (lf 1103478675795738646) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3391797) (lf 101165136855062) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 118757322981398) (lf 1204357)) (node (lf 15369412773) (lf 1117012562409111563) (lf 15369412773) (lf 15369412773)) (node (lf 125908377182403) (lf 8412553067204515938358) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143526567) (lf 134702925594656) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 918828891648401540) (lf 3482023) (lf 882806693175001126) (lf 918828891648401540)) (node (lf 1062946280693907620) (lf 8412553050711841521688) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130306155323595) (lf 1116994970223034426) (lf 130306155323595) (lf 130306155323595)) (node (lf 9372026984762097385646) (lf 134703462809670) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 99516071190675) (lf 837764092583575563) (lf 130854232637534) (lf 99516071190675)) (node (lf 3557072917) (lf 8264961094718503436332) (lf 3557072917) (lf 3557072917)) (node (lf 1531270608053633044) (lf 9150611997831264501844) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 25233924214) (lf 7010429357724455305228) (lf 25233924214) (lf 25233924214))) (node (node (lf 14698373275) (lf 1144014369366392843) (lf 14698373275) (lf 14698373275)) (node (lf 1564735) (lf 8264961099116549947444) (lf 1564735) (lf 1564735)) (node (lf 52232909938767) (lf 134699301470216) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244303) (lf 7453376399873705295892) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483134469) (lf 3375445) (lf 972886381498515482) (lf 2483134469)) (node (lf 12282290339) (lf 1117018059967332363) (lf 12282290339) (lf 12282290339)) (node (lf 12027736546106338197510) (lf 1008906378532274230) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621357445551800420) (lf 1103496268921569316) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1433735) (lf 3416479) (lf 118758396723238) (lf 1433735)) (node (lf 11879702699) (lf 8486457120597125791768) (lf 11879702699) (lf 11879702699)) (node (lf 5302214727) (lf 9371981919621785370682) (lf 5302214727) (lf 5302214727)) (node (lf 1153054011731837104) (lf 6493920521460625080328) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 30238650343447) (lf 819754097288069172) (lf 1071975471858434118) (lf 30238650343447)) (node (lf 11437512784544503480342) (lf 918828887755554860) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12618104422856248672326) (lf 1117015860944044118) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1720444884563640414) (lf 6272586616372495335436) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 2080595991) (lf 1116994971229945914) (lf 2080595991) (lf 2080595991)) (node (lf 17114325175) (lf 7822338320538517733428) (lf 17114325175) (lf 17114325175)) (node (lf 1153045214430691536) (lf 1103472078054785036) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3195163) (lf 82469680578582) (lf 3195163) (lf 3195163)))) (node (node (node (lf 188423) (lf 3211615) (lf 114361557975072) (lf 188423)) (node (lf 12416589961) (lf 6862963498122637312024) (lf 12416589961) (lf 12416589961)) (node (lf 14564237449) (lf 9371954895824997842998) (lf 14564237449) (lf 14564237449)) (node (lf 1941733) (lf 1103496269324222506) (lf 1941733) (lf 1941733))) (node (node (lf 5436219409) (lf 810731499300257803) (lf 118759605272624) (lf 5436219409)) (node (lf 1369155862660497424) (lf 8412724187497681911832) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 62128917192721) (lf 8486511192379956658252) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023651) (lf 972862191034384392) (lf 2023651) (lf 2023651))) (node (node (lf 18143619768341) (lf 1008905281637974068) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653868811560468630) (lf 981879282807259180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 8486529214475047567450) (lf 1794139) (lf 1794139)) (node (lf 2105593) (lf 891813890684928012) (lf 2105593) (lf 2105593))) (node (node (lf 1335331) (lf 1008922873824018516) (lf 1335331) (lf 1335331)) (node (lf 17181425840) (lf 9371900851529957670964) (lf 17181425840) (lf 17181425840)) (node (lf 15504007363) (lf 1103489670777962516) (lf 15504007363) (lf 15504007363)) (node (lf 3326247) (lf 7674611229068567592982) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10268844169) (lf 3424615) (lf 765702103586127908) (lf 10268844169)) (node (lf 12550758563) (lf 8486313005409049673752) (lf 12550758563) (lf 12550758563)) (node (lf 13758980291) (lf 8855355991966666555450) (lf 13758980291) (lf 13758980291)) (node (lf 110621361578709332299202606) (lf 16443179102) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14161191059) (lf 1026904284635267079) (lf 936857586492899398) (lf 14161191059)) (node (lf 3691421747) (lf 6862999537914772619308) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 1080980466318360660) (lf 1728595) (lf 1728595)) (node (lf 8523800679) (lf 101164197330952) (lf 8523800679) (lf 8523800679))) (node (node (lf 119309428007049) (lf 837769590141796363) (lf 119309428007049) (lf 119309428007049)) (node (lf 2039993) (lf 9150593961442522431532) (lf 2039993) (lf 2039993)) (node (lf 1810651) (lf 9150666047623862812768) (lf 1810651) (lf 1810651)) (node (lf 3547567) (lf 7305586274501646270484) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 126452897726550) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 8855446060660679245876) (lf 14161633475) (lf 14161633475)) (node (lf 1099004218327990436) (lf 1103490770423824406) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3424567) (lf 7674728322658879438870) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 286725) (lf 3277119) (lf 972886381230080022) (lf 286725)) (node (lf 10773348923200854310916) (lf 139647037456470) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55531042086981) (lf 9150611980239078457396) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273482279) (lf 134700241584150) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 352267) (lf 3309929) (lf 936849888569327652) (lf 352267)) (node (lf 24741897609229) (lf 7527091320773662916632) (lf 24741897609229) (lf 24741897609229)) (node (lf 981897982156300482) (lf 8265096210403906191418) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16175194287) (lf 134704671473726) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161240211) (lf 1080947482513244184) (lf 936859785516154954) (lf 14161240211)) (node (lf 12282405043) (lf 8264952087519248678956) (lf 12282405043) (lf 12282405043)) (node (lf 5839151123) (lf 8486484175180238897236) (lf 5839151123) (lf 5839151123)) (node (lf 7986667575) (lf 118756383375368) (lf 7986667575) (lf 7986667575))) (node (node (lf 972878684850667656) (lf 981884783385329718) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 34638576050203) (lf 8855473077860397006892) (lf 34638576050203) (lf 34638576050203)) (node (lf 1810645) (lf 9371981942711529554020) (lf 1810645) (lf 1810645)) (node (lf 3260681) (lf 101165002129428) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597575) (lf 3244363) (lf 118757590827034) (lf 1597575)) (node (lf 125906229436549) (lf 1035951066443415563) (lf 125906229436549) (lf 125906229436549)) (node (lf 14295801989) (lf 8412634131997808754742) (lf 14295801989) (lf 14295801989)) (node (lf 135805189808295) (lf 16443441184) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 253963) (lf 3506547) (lf 101166210596902) (lf 253963)) (node (lf 3288719403) (lf 7822338305145354944536) (lf 3288719403) (lf 3288719403)) (node (lf 130306155323533) (lf 9371927876426256826426) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129454063665) (lf 134703731245130) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12147957909) (lf 94567060389932) (lf 118760007254078) (lf 12147957909)) (node (lf 1098979476296319124) (lf 7527109346167288709164) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 121510599237781) (lf 9372026969911710318676) (lf 121510599237781) (lf 121510599237781)) (node (lf 9445854497302812229816) (lf 972858892767887372) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14832279693) (lf 102260353220619) (lf 14832279693) (lf 14832279693)) (node (lf 69823216672799) (lf 9371765743541136310324) (lf 69823216672799) (lf 69823216672799)) (node (lf 105785658228184424664121374) (lf 1103486371437723656) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195157) (lf 8781587009179482718228) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000343173) (lf 3539285) (lf 118757591334938) (lf 10000343173)) (node (lf 127005875298467) (lf 1117019160485757030) (lf 127005875298467) (lf 127005875298467)) (node (lf 15503777987) (lf 1144014369366655030) (lf 15503777987) (lf 15503777987)) (node (lf 15906463915) (lf 1103478676869480486) (lf 15906463915) (lf 15906463915))) (node (node (lf 927837191354318982) (lf 3473791) (lf 891813892698193962) (lf 927837191354318982)) (node (lf 12819226795) (lf 1026904284635775000) (lf 12819226795) (lf 12819226795)) (node (lf 7449862223) (lf 8412670172889455689804) (lf 7449862223) (lf 7449862223)) (node (lf 974947) (lf 6124994647185017716744) (lf 974947) (lf 974947))) (node (node (lf 84023517438318590189256710) (lf 918833285130780679) (lf 118760812560458) (lf 84023517438318590189256710)) (node (lf 135802102669463) (lf 8855355984270085161004) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272277) (lf 1144039658134208598) (lf 15101272277) (lf 15101272277)) (node (lf 140754603131118) (lf 972867688861040652) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 6375858207) (lf 981896874993221643) (lf 6375858207) (lf 6375858207)) (node (lf 140200551866551) (lf 8486421107193269551156) (lf 140200551866551) (lf 140200551866551)) (node (lf 1153045214430691536) (lf 1103490769752735756) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3178785) (lf 7305649325995941199894) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1368199) (lf 3375457) (lf 909835981346619424) (lf 1368199)) (node (lf 101166882275464) (lf 8855211858086892765208) (lf 101166882275464) (lf 101166882275464)) (node (lf 118760544960648) (lf 8855473083357955145782) (lf 118760544960648) (lf 118760544960648)) (node (lf 16175177901) (lf 1103490772168654896) (lf 16175177901) (lf 16175177901))) (node (node (lf 14026940553) (lf 837753097467133963) (lf 1071975470382039088) (lf 14026940553)) (node (lf 16174686383) (lf 8486529178191163850776) (lf 16174686383) (lf 16174686383)) (node (lf 123709085573325) (lf 8855464088253328293964) (lf 123709085573325) (lf 123709085573325)) (node (lf 1728691) (lf 828752500516749320) (lf 1728691) (lf 1728691))) (node (node (lf 1261021641035644936) (lf 1035926877187244043) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1515703) (lf 1116987273641639980) (lf 1515703) (lf 1515703)) (node (lf 1558297154224209946) (lf 9371981937213971415130) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3187075) (lf 972881982512414732) (lf 3187075) (lf 3187075))) (node (node (lf 2886000675) (lf 1117009264881107028) (lf 2886000675) (lf 2886000675)) (node (lf 6644342851) (lf 1080962874132316212) (lf 6644342851) (lf 6644342851)) (node (lf 57731139264581) (lf 134700107366420) (lf 57731139264581) (lf 57731139264581)) (node (lf 3408175) (lf 972874286601994262) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 286731) (lf 3178821) (lf 7674755344256643710998) (lf 286731)) (node (lf 99517413499043) (lf 1026940570868416602) (lf 99517413499043) (lf 99517413499043)) (node (lf 11953940561512599404548) (lf 9371981916323250487348) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 61029808365639) (lf 134700509937690) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 9887797105876965343236) (lf 3285391) (lf 972886382169604132) (lf 9887797105876965343236)) (node (lf 3288702989) (lf 8855256894083166552088) (lf 3288702989) (lf 3288702989)) (node (lf 42336231399437) (lf 9150539925943575281722) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718439) (lf 134704671522884) (lf 17114718439) (lf 17114718439))) (node (node (lf 46732801122323) (lf 1116976278524854283) (lf 114361558089808) (lf 46732801122323)) (node (lf 12550856883) (lf 9150395803058917769260) (lf 12550856883) (lf 12550856883)) (node (lf 14698569923) (lf 8412724220483030745172) (lf 14698569923) (lf 14698569923)) (node (lf 17114783975) (lf 5682263784414951669772) (lf 17114783975) (lf 17114783975))) (node (node (lf 10404368998033136959498) (lf 1026920779659116598) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 104466155454634) (lf 9372026947921477763116) (lf 104466155454634) (lf 104466155454634)) (node (lf 69825498701915) (lf 9150666050922397696102) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195149) (lf 7305658332095684329492) (lf 3195149) (lf 3195149)))) (node (node (node (lf 873787397950718084) (lf 3440973) (lf 972870988335497242) (lf 873787397950718084)) (node (lf 56628540203047) (lf 1144037459715145824) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907840311429) (lf 8265096208204882935862) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108012517094375590) (lf 1103473179177041956) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 647215) (lf 3424633) (lf 7674737338654227218470) (lf 647215)) (node (lf 3154468903) (lf 8486421091800106762264) (lf 3154468903) (lf 3154468903)) (node (lf 8707854107422429315212) (lf 9150593969139103825978) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192107185) (lf 1103512764549021776) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117110136316053) (lf 1026915279751708683) (lf 909835982688829510) (lf 117110136316053)) (node (lf 34638307680295) (lf 8264979109117012951084) (lf 34638307680295) (lf 34638307680295)) (node (lf 9002984002601856041108) (lf 1035947767908483158) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2105565) (lf 6051207673089068548108) (lf 2105565) (lf 2105565))) (node (node (lf 120956615032972) (lf 1026922976333217799) (lf 120956615032972) (lf 120956615032972)) (node (lf 96114251522628260181950494) (lf 8043618184630142189620) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332689952801) (lf 1103496267042521096) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277079) (lf 972862191973908502) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074117765) (lf 3490135) (lf 101166478606368) (lf 11074117765)) (node (lf 11208532105) (lf 1117024657037197319) (lf 11208532105) (lf 11208532105)) (node (lf 14564253893) (lf 8855419040162426601526) (lf 14564253893) (lf 14564253893)) (node (lf 15235375275) (lf 1103496269055787046) (lf 15235375275) (lf 15235375275))) (node (node (lf 3288473613) (lf 9060401163) (lf 7453376411968333201450) (lf 3288473613)) (node (lf 16040583343) (lf 1143997876692238360) (lf 16040583343) (lf 16040583343)) (node (lf 13893198023) (lf 9371900864724097204300) (lf 13893198023) (lf 13893198023)) (node (lf 811059) (lf 7305586267904576503816) (lf 811059) (lf 811059))) (node (node (lf 100615985504407) (lf 954862086109429812) (lf 114356189380688) (lf 100615985504407)) (node (lf 135802505322663) (lf 8043735273822407524396) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368537) (lf 1144046255204073558) (lf 14564368537) (lf 14564368537)) (node (lf 140204243271870) (lf 7453250294686092181516) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 104464276209814) (lf 1117004865827602443) (lf 104464276209814) (lf 104464276209814)) (node (lf 12819308721) (lf 954862082821095476) (lf 12819308721) (lf 12819308721)) (node (lf 6913024067) (lf 1103464382010146836) (lf 6913024067) (lf 6913024067)) (node (lf 3178789) (lf 7674593214670058078230) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9739988966106397196292) (lf 3514795) (lf 118761215098912) (lf 9739988966106397196292)) (node (lf 10994520702000933650442) (lf 6862999526919656341528) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 99739700883462732043010058) (lf 9372062982216054931510) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 134701986332720) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 83568655269895) (lf 104465953439806) (lf 1543675923)) (node (lf 11879686289) (lf 8855473066865280729112) (lf 11879686289) (lf 11879686289)) (node (lf 16174948557) (lf 9150621000632472748108) (lf 16174948557) (lf 16174948557)) (node (lf 2007253) (lf 8781397851398063046664) (lf 2007253) (lf 2007253))) (node (node (lf 119307280507029) (lf 1116991671687872519) (lf 119307280507029) (lf 119307280507029)) (node (lf 16711622839) (lf 8486484153190006341676) (lf 16711622839) (lf 16711622839)) (node (lf 120960977617098) (lf 8486529217773582450784) (lf 120960977617098) (lf 120960977617098)) (node (lf 3260675) (lf 8781541968785162420236) (lf 3260675) (lf 3260675))) (node (node (lf 11476967587) (lf 1144030862041055243) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 8412697181293080428596) (lf 13356277955) (lf 13356277955)) (node (lf 1603338648727339044) (lf 1103472078725873686) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3309873) (lf 909828289865531414) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548899) (lf 3162439) (lf 936831192845123606) (lf 548899)) (node (lf 11611185285) (lf 1080983766396960858) (lf 11611185285) (lf 11611185285)) (node (lf 14295802051) (lf 7527109351664846848054) (lf 14295802051) (lf 14295802051)) (node (lf 108203214782563847118798918) (lf 134701583253536) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 13758472325) (lf 3408241) (lf 828755801064947750) (lf 13758472325)) (node (lf 97318390243469) (lf 837753099346460696) (lf 97318390243469) (lf 97318390243469)) (node (lf 1495237412451287052) (lf 1026922976333447226) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 17114718383) (lf 1103496271203270726) (lf 17114718383) (lf 17114718383))) (node (node (lf 10182836929063844724740) (lf 810742494416699403) (lf 14497022056) (lf 10182836929063844724740)) (node (lf 12550824083) (lf 7822239236948668891180) (lf 12550824083) (lf 12550824083)) (node (lf 46734814781461) (lf 9371954912317672259668) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 6272559594774731063308) (lf 2039929) (lf 2039929))) (node (node (lf 14698143899) (lf 1080963975187660854) (lf 14698143899) (lf 14698143899)) (node (lf 483381) (lf 7822239241346715402292) (lf 483381) (lf 483381)) (node (lf 53332690001951) (lf 1103458883646619656) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326221) (lf 891813891221798932) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483101701) (lf 3211601) (lf 118759605092378) (lf 2483101701)) (node (lf 10847144912193109417990) (lf 1080989263955099748) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 56630687883331) (lf 9150539923744552026166) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500755045) (lf 1103489671851704356) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433745) (lf 3539321) (lf 972891879862042662) (lf 1433745)) (node (lf 7449468967) (lf 8043735262827291246616) (lf 7449468967) (lf 7449468967)) (node (lf 5436465223) (lf 9150611983537613340730) (lf 5436465223) (lf 5436465223)) (node (lf 132507057660081) (lf 16442523742) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7822230218758660702340) (lf 1116987273641295883) (lf 8781587036667273412678) (lf 7822230218758660702340)) (node (lf 11437512784544503578662) (lf 9150422824656682041388) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232641470487) (lf 1026943867054456918) (lf 52232641470487) (lf 52232641470487)) (node (lf 140753864851676) (lf 7305586270103599759372) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 2214846487) (lf 1035930175722176523) (lf 2214846487) (lf 2214846487)) (node (lf 17114325179) (lf 8855274923874838855732) (lf 17114325179) (lf 17114325179)) (node (lf 193520556703776) (lf 1103463281961631756) (lf 193520556703776) (lf 193520556703776)) (node (lf 3490073) (lf 891795194289324054) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221798021) (lf 3440987) (lf 107764488110112) (lf 13221798021)) (node (lf 12416589989) (lf 1144050653250650123) (lf 12416589989) (lf 12416589989)) (node (lf 14564253833) (lf 8486511180285328752694) (lf 14564253833) (lf 14564253833)) (node (lf 129757540335786) (lf 1103512761730449446) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 5435957257) (lf 774702707851493400) (lf 972891880130478122) (lf 5435957257)) (node (lf 1369121227842879504) (lf 8855419023669752184856) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 62128917192783) (lf 1117004865827684428) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007267) (lf 675614717875765256) (lf 2007267) (lf 2007267))) (node (node (lf 819742003801809030) (lf 981883683873701940) (lf 130849266532446) (lf 819742003801809030)) (node (lf 9076653869361651925142) (lf 8855392013067104190508) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930329) (lf 8855446081551400173658) (lf 136904298930329) (lf 136904298930329)) (node (lf 2105599) (lf 972874285930905612) (lf 2105599) (lf 2105599))) (node (node (lf 10625756950164884619280) (lf 981901276059746388) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12752191664) (lf 8486457135990288580660) (lf 12752191664) (lf 12752191664)) (node (lf 15369789635) (lf 1103478675661520916) (lf 15369789635) (lf 15369789635)) (node (lf 3227943) (lf 6494019608349008805910) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10268778629) (lf 3457381) (lf 130856380121120) (lf 10268778629)) (node (lf 12550774955) (lf 8043591147639215128600) (lf 12550774955) (lf 12550774955)) (node (lf 120410416455883) (lf 8265060181606887161914) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826572574767) (lf 134703463465030) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10134659219) (lf 981868287690473483) (lf 118760410644548) (lf 10134659219)) (node (lf 16174686353) (lf 9372026936926361485336) (lf 16174686353) (lf 16174686353)) (node (lf 16174948497) (lf 981901273039814740) (lf 16174948497) (lf 16174948497)) (node (lf 8121147495) (lf 891813890416492552) (lf 8121147495) (lf 8121147495))) (node (node (lf 101715094446217) (lf 1144013270459334708) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416622745) (lf 8412724198492798189612) (lf 12416622745) (lf 12416622745)) (node (lf 15101305051) (lf 8855473106447699329120) (lf 15101305051) (lf 15101305051)) (node (lf 3449251) (lf 6124994653782087483412) (lf 3449251) (lf 3449251))) (node (node (lf 12013887651) (lf 123151745466379) (lf 12013887651) (lf 12013887651)) (node (lf 13624729795) (lf 9371927873127721943092) (lf 13624729795) (lf 13624729795)) (node (lf 130307497435301) (lf 134702523662358) (lf 130307497435301) (lf 130307497435301)) (node (lf 3506485) (lf 101165136936982) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 1071975468637208598) (lf 1335429)) (node (lf 15369281669) (lf 1144034161180262490) (lf 15369281669) (lf 15369281669)) (node (lf 14295867589) (lf 8855274924974350483510) (lf 14295867589) (lf 14295867589)) (node (lf 127008828350631) (lf 134703328296992) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 139275) (lf 3506545) (lf 891813892429758502) (lf 139275)) (node (lf 1062946280693907596) (lf 8486340027006813945880) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 114912724082829) (lf 8265123232001670463546) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 1103512763877933126) (lf 1974385) (lf 1974385))) (node (node (lf 12147925139) (lf 918828891043889196) (lf 130854232637544) (lf 12147925139)) (node (lf 1387137825643986964) (lf 8412535047308448284716) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531270608053633044) (lf 9371972926716181774420) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 25233924200) (lf 7231790286609372577804) (lf 25233924200) (lf 25233924200))) (node (node (lf 981886983952621714) (lf 918836583665713163) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 69823216705591) (lf 8412535051706494795828) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451415) (lf 1103472077786349576) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260687) (lf 7674737328758622568468) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630618117) (lf 3391829) (lf 8781541976481743814682) (lf 4630618117)) (node (lf 15503515811) (lf 1144039658134208519) (lf 15503515811) (lf 15503515811)) (node (lf 12027736550504384708614) (lf 1026920777310191670) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1621361844068098150) (lf 134704671260708) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 1695879) (lf 3359103) (lf 91266445197350) (lf 1695879)) (node (lf 11879702695) (lf 8855392002071987912728) (lf 11879702695) (lf 11879702695)) (node (lf 6375989323) (lf 9150666026733141884986) (lf 6375989323) (lf 6375989323)) (node (lf 1085498367919390896) (lf 828743704423596040) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 47832447000599) (lf 819754091852234763) (lf 108858631241798) (lf 47832447000599)) (node (lf 101717107957911) (lf 8043699245025388494892) (lf 101717107957911) (lf 101717107957911)) (node (lf 12618104422856248672278) (lf 1144037459110920278) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1720444884563640382) (lf 972862191302819852) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 4228112411) (lf 1116994970222805003) (lf 4228112411) (lf 4228112411)) (node (lf 17114325167) (lf 918833285802065972) (lf 17114325167) (lf 17114325167)) (node (lf 123709823844560) (lf 1103473177566429196) (lf 123709823844560) (lf 123709823844560)) (node (lf 3244315) (lf 82470351667222) (lf 3244315) (lf 3244315)))) (node (node (node (lf 319495) (lf 3244383) (lf 14497021984) (lf 319495)) (node (lf 828759099600830600) (lf 7527046284777389129752) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14564335753) (lf 8486529194683838267446) (lf 14564335753) (lf 14564335753)) (node (lf 1941709) (lf 134704671309866) (lf 1941709) (lf 1941709))) (node (node (lf 9731940489) (lf 819738704125280280) (lf 7453376415266868084784) (lf 9731940489)) (node (lf 1369155862660481040) (lf 8486511163792654336024) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 12396644407632502292496) (lf 8855446073854818779212) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023635) (lf 792708304429383688) (lf 2023635) (lf 2023635))) (node (node (lf 13745439023113) (lf 1008905279020367883) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639157) (lf 1008900880974135340) (lf 12416639157) (lf 12416639157)) (node (lf 52232909840411) (lf 8855464095949909688410) (lf 52232909840411) (lf 52232909840411)) (node (lf 17248952545) (lf 909828289194442764) (lf 17248952545) (lf 17248952545))) (node (node (lf 2617548835) (lf 1008922871206674443) (lf 2617548835) (lf 2617548835)) (node (lf 17181376688) (lf 981883680853770292) (lf 17181376688) (lf 17181376688)) (node (lf 15504007331) (lf 1103490770289606676) (lf 15504007331) (lf 15504007331)) (node (lf 3162411) (lf 972870988067061782) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1187977) (lf 3457383) (lf 972874287541518372) (lf 1187977)) (node (lf 837765199746654370) (lf 8855247886883911794712) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14698520779) (lf 9150503897146556252218) (lf 14698520779) (lf 14698520779)) (node (lf 13503584176538181550126) (lf 16443179112) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10403111059) (lf 1026904286984699928) (lf 118760544862278) (lf 10403111059)) (node (lf 3959857203) (lf 7527082324569524437036) (lf 3959857203) (lf 3959857203)) (node (lf 5839167571) (lf 1117009263874195540) (lf 5839167571) (lf 5839167571)) (node (lf 8523800663) (lf 101164197412872) (lf 8523800663) (lf 8523800663))) (node (node (lf 828746454143238280) (lf 918834388602028086) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711622809) (lf 9371954890327439704108) (lf 16711622809) (lf 16711622809)) (node (lf 15101305045) (lf 9372026976508780085344) (lf 15101305045) (lf 15101305045)) (node (lf 3383707) (lf 972859992816402452) (lf 3383707) (lf 3383707))) (node (node (lf 55528357404707) (lf 126450683002891) (lf 55528357404707) (lf 55528357404707)) (node (lf 15235375299) (lf 9150593965840568942644) (lf 15235375299) (lf 15235375299)) (node (lf 9003074083391570215076) (lf 1103492969447112726) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522871) (lf 882787996645490710) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p36623 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48f2036d25d00d94ae604280f103194ade2f0802ea56b0aac06c82d6a4cb1f240ea407581aa01d22cec59f0b3a49941d7444b80d2112a959c661053d49d634187530e9947a690c880990c620223ebc2b500be06fc93a87d723d14ac639783d88faf1f5c4548804a55f16545ae4829901620a23ddc8b90f754ab604180cf051a00f404652ab81de05740a252a9805610ca6c1c6a709c51e7e2f58d828467017c11940b18f3e02c2953c0e9254b132c06352a381ca031a950c4d3018d4a7e40b8780a53b0b8c063529b8d4a0b72927d24f03b5483e90780b0a5330abc8f4529781d24842412c8bb1049484615e80c68f33016c058879911721e04038800723d5206e0589211028d1e7605887990f3a22e44548781103601bc004843aa52b0d341e6529380ce0afc0635237a46e076a3edc3330fb54a4627880c6a51f035425e876ca43f12d402d921ea51b016c21e528b81aa130c306876ca51302c43cc88b9106a1382943c4c30ed94a1602d800900dd1e8e3d180b0a4ef016c93b528380b605840a352818b5e460a93fd23510711db602d876ca4bf02c429d925ea4fb1dd4220525182c2494293dc79901611e163c288a924f31fb416e527781621e6445c878100e147ae8f58232a4cb499405848a3917a228c369526b80b649aa93ac387075149ce91a87eca4e30584937c0d324db016c03a526b806e01b2934c05b23c5499e02d803900dd47e62d784e28fb7016c90c88630fb608c4009800723f1486602d87890f624862907d20f046d49963cf8807911e201a8ffc019016247fc3b447c3837e02143e148139152204a931c1ef053d498607b923aa4bf1e8c2208821901620823e1c3a9031a202443187c2a417482c058479b8f3602c2900c387016248040c651838162138c8c18798a4bb48dc0ea525b80b6032c046806f24b348d43c8426b870e09aa92bc5030b16159292ac58b1ae9494e043826a900322f4400525180b6034c0db81d5028a493e3d687c88fcb20ec40587968f2b1f944318794a49b14048ee477b8ef62112925d1a30b65492637a871aa48f230c42ac8bd10a922be45888ae8f431e840585245909e21bc464483f917a20fa921c6ff0b2a1d02920c1cb079948fe31b9170894b129404e48bf918222fc8ea523d899a031a91dc065039a0d0c0a847df91721f7a91cc8a90fad48de3e4923591521e12919c16103a9485602e80b12422052a902c0c307991d9e13687df0ece48123f0c7e1242a0b62918c6a305b91e3e45d878ea45f458c438522d8bde47ce36991f310e14886043805f03ce488413687d5245722ec3f0520fa41e1f5a914c05f2441482e3cc88b90f191f4e028809c8eeb208405887750f451dc63e987db0ece1dc43c0881f2415489e3ce80b08edb02c43cc879d0ece1db43c0881b2417482c03852259152206a911c7db10c6207a910c1e70465487e1f4843ca43b0fa429d8442a43703cc906521980da00140a242db85b602c290bc08d05ae1e3c90ac8bb0fd5484e26480c6a41b483405847ad91521eb2908c7ad241f22a43ce520d8f3e465c0a242db8f420b6c3f7c7710fdd482e004843c8f5722e43d551e380da02c48f187808f83223c3e05209902e1f1a8fad1f50fa5481e0de8144a40b1fa416b520391721f4a3dec8bb0f79205e45c8816a4031ef48ffc8bb0f3547f606c91fb83aa02c48f187c68fb30f3416083de8f5f1ebc44787d8a3f3051403691f78f5647d645c87808f4f22ec3d351f3918222828f8c0d923c947be3b887daa3db036c0ea51eb8fb602c43b887a0a3d3079c11851e781fe067a8f2c2d701621fa48f1c8b90f31226e05a80b707991de63bc889aa2cb459438c51e1843a33a28b4c6f522d11ffe377841f0b0a14aa3bec77d0ffd46ce2c491b2a3bf08ac19b47238dd6153439151dd8a36476e422871d0ef71dec45a51d9a3921dfe3bf88be80fb01f40c351d7812612c28eac6f50e811fd645e87f4a3a71bc48e9477f8efe22ac38e51d3860e0c9a8e8c70d0dd61d741b58726a39f1bd438e51cd83e200ba8e5c8410a35472638087408ff323043fc51c78b6220fc45e8868a38b04a40d551c389fe46c28e0c13f0671229645286d2908322c442051bf820e041437447b78ef61eda8dec83d10a7230442951bb8dd61c8a3bbc7770ffa0ce28dcc53d236f20f4424c8c1109146d617c82e7018d46ce04981aca3631c1c8d7c13f0a7d46b636b9174a3570b1c13f51a98cbe15ec23f84aa912b1cf435488bf118222528d3c719234b16c48d1c8af116221aa8d0c6ed0bf21cd4295519f89fe14628bfc3b7072133b61fb917e99d31bc41b8832499cb3394673cce70c6a18ec6774ce799e618dc6764ce599d2339c31c8ce48e531d6c394519d85b21f4c45c87e8a3371d5c39b5199903a465e44787aea32b0c241925193817e00ba0f8c1f103e61ba28c8c0fd0a25463e3ae8728a31b1604258518b8aa61ca28c4c6eb0e51461e37587090e4d461626f8817230722e441a518185861a728bfc4cf090d45f61f8849922f7132424351798cda45de36c91758b121cda8b9c1f504fd45c638d85ef22df22b4439c8bd10e545b637386df0392072c1ab516b8c4a456a274c4e909ea031a8b4c71b22cf1cfc8b2c8ab22c7230445f51618df21c728afc6fb0e394576285850d005d456e0fa82c5049145662c585030ac5) (ReplayFast.packedGroup 6 0x1bbc3a393838c861cda9c0c085011215a428189fea6ff021404485770afe4df650a935313c94dee13b8652a6f319bc3a3537782f606aa9b8c5d50bf54d8e9b1937126db4db439b86f10db6259c1cb839b136e24c49bac277071d4db639b86f112ce0e5c9b65363a6c64dd44db83b70e921a0c52280850112161c2be858913ca28544e5935326de20c442c5375a6e202140448083073224c42c3857d0b12279450a89cb26a62164418936f092a291426a868305e21b029b9c65b14894afe2a692bea6e34d8c9b4536f8112020c9b2536d876e26da9b4c66112620e641cd89b712ce0c241db87490c8a0e3a9b3c3b70e954d8e9b1870914921bcc044808326d226dc38e88ad105a196c1cc936714894dae17483d8a6d327fc3848a490de61b84042917f26c2067450a5367926219b44e5936589b212529b1c9ff0e12292437986d5010a4d6c50a9361a4ae4d7e9ac8856a6bb210428c8403080e17e451a535b8afa1cda9acc8af0e394d5e3b18736a6ab0c0c1cf8388a6a714042b45351858e0e34920534f80be207c91291ef244e003c119534da366031a9a5c57b0ae90ebe1c383aea6930fa49a3c43d268b4a7c03848a980ba14ec454919902954d0e15583a8a68300e499fc0d500e14cf62ed8650a677160c0d85339807210f499bd29f00dd171633684ae8b7f171439785bea66b05b40a85333837201b297ec1c306660512947c2af03ce4a3a95bc65d25f91f8614181e10fc14046808901309864ada998d2fb0d394ade2299002a28b178c95b512ba28a12e4261912aa28b451425b912ea65f00ac07d80fd08964cb630d86210dd14cae2c38736a6530cfc1a383fb07f21ba2900c08705624802993d1f504654c9690b8232a647222442b8562a6430f5439b531f8a02158a98ec58b03ad4c6e1838324a63312e4437531780ca073406353158eaa1d2a989c033092201bc92cd259011d4c4632f8656a61f1a543a346b98baa17e2144c28901191ade35c86b70e6d4c36065803300dd4c2e1e98736a613161439b426f870e0ac43dd87df2612004c1375309870e06fc0c65307876a031a982c69d0bb6195a981c3e308754c0634280c6a5ff03dc0ac52bb839a019495d52fd8baa195a97dc5db0c5d452601c806ca28f45242639146a5f3124404752f78f0201c297ac7af04711dbe8cb876ea33b0aa430586a3233a08ca979c53b02954bc6167869ca5df1cb41ef52ed805208a2975c11f041600ba974c6a705b94b9e32b85d50bc608a2972c3ef08954b8e301844aa5c30e0c0c652df87a21cda96ec1f104514a6603891f525314b6e01b8070a5b3183496bc3e308794b56265844aa5a7198414e52d189e61b123f0c2a70fc209b2967c65f0e6d4b360148101064e08a2965c4210cd246b42fc52c9909e1b4a252c0e309494b1e91a926ca58b058403652ab836a058c953c03500d94a3e046879504d91d9e043828303c21d9a946d1f700dd0fd61fa83f30dd1483e0e0886ea40f01bc8fb9206a30f1d448c347e381aa0a9c01b828303c209b490787e2a517143c2ba52838eb2462293dc86d0b61496e15480cf007a0a348fc5223a41e1fb2910c161240d0d6e8f7878900e10d4e1a986e106b5487611b9217a44610f2907d23500e101d602d80748ecf0a9c3b351f98106485a8f5c05f23d5462e02f920e9183022494748bd85524a2a3b8c0610ee109ae043826a9177035c26f48b9897247e2458c2ab05b922a625f921c914f020c92d48a5836e4aaa450c069254d22760db9282912712dc9464891855e4882447c6eb231501c602d807080e7016c039406f80b601ba0c6c085031908c602f823084db021c136418f810a063a0c9c085032510fe030843e887b018421e408d81060232238c08908e110ee030843a88870184221444180c211020c8c085032108d602f82348473017c11c423780be08da0a5c05d0295051e02e8146829301740a4414580ba0512237c08908dd11ce0448472811f020c047488b89b2124a137c08704dd11d60448474911322c4452487d916221f2426c8b110991ff645887fc90eb22c443a482d917a20b23b5c8a90ed5221645488848f5322a43d4486f917249ea3b2c8b90ec9208e45c888a901b22e441147b9901a1ee2436c86f10d9216e437885a909f21bc427484590de2112419c86f106521fe44e887e906322744184877913a21da3b9c8c10ee521ee460887a9017202c449488790162222432c80b10c920ee405883a902b202c40a486390c62242430c863110d204644788608f97223c3e5476991761da23f3c8bb10211f4645d87d08da7229c369477391421b4a15dc7e7057500663b980188edf1dbc00c476b8ed600623b4c76900311d963b2801880db034c02d806ca5870e1c0df82b107514b0602d81b501aa058c01a806ca533017c94c520781e6017490352b9836a4ae2391c70b0e454afe3ac91ba8e531bac394518f8dd6463a2fdc6ed0bf50ca63788328a2d7019c8b5424980ce0922296c6ef0a590546032815082af01940ab415980ca05620aac06502a9054e03281528bf31bb42fc46018dda18022fec6ed0bf917fe37685fe8a671bbc299452f8dde14ba295c6ef0a5514c63778530864f1bc4193432b8de20caa192c6f106491c9637587248e4f1bac393526182da49828cac6f12329456e033915aa57b1d5439b52bb859e)) (q (ReplayFast.packedGroup 6 0x2794280899512ce28d44db8759148a17542fc84030842222c4e549b78ace29248dd86dd0bf2100c28c496791aa285404480850d1a29349d18859106226542a889e50106259c2c493c31395265632d865f148a4dbc4e549678ace2924482c6eb2789154604480850d1a293446a8a152746216441885490ace292437585870aa24e949d587368aaf14ac37185f88aa3022404185330806107c24b89ca8a93235450a856714921a34526808501121d742a48a270b1e4e8c42b885b109a23242ab89e50aa227fc4828503248646c41ce899506d60f6a2abc68d149a163c04480852746215443485b310ae213428093a113fe159c524868d149a1bfc29f815d136d15262b38a4911aa28543ae868d149a021404485570a9224144ff89e50dfe167c9a993a110b6044c46489670e820dd4945c39d07b526de2ac890491ab159c52486eb0afa4f1433088d49263142429548d5a6fe15f42b38a4911aa24c41cd839912ce26dc1ba811f026206741849195072a07bc323928b005d4dfe2be856714921bac9bf93c58eba1cda9e0c65b0e6d1c9e07184fa86ff1d741bf8726a77f1d6439b53bb8cc61b129d2c5670eba29229cbc0e301394dfe33093bb12614df62c785b2a3bb15e4284852c9e9f1d8c2e345678d1a29342b388ad239d38262c2841f0a61159e7a7865b10aa02140448567144e4dfc3af87370db21bbc9cb937c8acf3d3c32d91dd10aa159c3468a4d010a02249d18a15277624c49c28085010e1bc44b38397136e09dc0ce8e08a3bb21543468a4d010a02248ee4f4f90aa1a34526808501123d3c9bf8a2723bb15f49d24f4f948a215441685670112477451393bf13ca3d3c29884031116107c4e553bf90aa20b42b3808501124d4c9b78a1527764efc4e55395907e21cc2f686cd0a3147769ca8a35105a159c044808323ba272c9e089e52787101c24b53c190aa3d3c2a3852ca3bb4e5451a8a450c76215443985670d1a2934042808923ba27947a78531080617b44ff86cd276e4e3450a53b78b3e15aa8eec855010a02249a98a15276e100c8ee53b793fe4ec627f883f0a314e6e2848530a72b19749ca88ad10aa4e6c513937f0dda4d5a9cdd395115a21544168567276e27949d893c113960224041939b09294f060449395115a21540428567276e27949a98a150af64eec9dfc931277b026c0d853bb873226dc9dcc19d03554ec60449395115a21540428567276e27949a98a15107e146427e93b1272a22b441680890106125a9dbc68d149a02140448f4f274628542bc84250a614e263b082f50d794dce10e832aa3bb13b48d44567a6e6477450a8567144e042c2c187630e6e1bbc9d089e4a3bb47749b9d38926e547768ee8567144e4e5e9db89b70aee4e5a9dbc577072e259c9dac7630de21cda9d9c27707294e269c4883327570224041865f0cba19844e58a351262125c1cd840712ce04d44f253898d1a293437a88b50cba4e2451a51dd82161a3452686f509fa14248ee89e4a73b175432845678216159c9ce89e527564e8450a808901064e54456882d092a4ec64e593af8af64e329d6c57d272d4eae3468a4d09fa146c4ff883f0b2a4e9a9cec5670d1a29349ce85091e9e285442a858f274f21a42d8539d8ace1a3452686f50b0e04d44b3871d116a21b41cb85b1136e163c50a9397833a15c28d0c4252341159e9ce89e50d1a293437a88d5010a02249d38719115a22ac42a91631e9e4eac2b38741142a0e742bc8121026a04cc4b38397136e06742ba939707214eae9ce89e510aa3d3c3468a4d0b1e28542bc8571026a06744b38397136d4ea62c3852aa74f13543468a4d0dea27fc2ca91611156458c39e866f0d42291432d87610d754e9650a93a38b1e159a7a7c085011213f42848f4ea73b042c9d0939d14294e86042808926a64e7e28091cba396215a9cec10b0d1a293437a938709aa20fc2908403273646a44e5539b880613642038a45146a4e6633186b8a72f0c54242802ea72b1a348e78a4ca7271d8417a83dea70f22b438e53858ec21cda346c7570d194db60998530a6d317642eb802ea6c713542d8535d8a1215ba346d363144e1a3450a857726ba196c9c2856f0dbe4da29aed363144e1a3450a857726d91a369c9936d27264d74522868d10b220c442b88af26c6289c04480830cba28d432f936913961b7c24b9387080e27929c9d3630b06289a9aec68d0cb6215c9b18a27272616042bf89cb13ca140434187470dba4d729c9c65b0d061d1c9c0c6d50e6d3d3e2b48a148d1b3d3c34686df0d061d1a346c08501124e4c4f29353142a3d3c9b18a2726fe23542b881970d1a1d1c36a93808d1b1a3434580c709f313e42e153938dde4e067a79363144e4dfc39b93810cce28544988571073206744db5391826a0ca29c5c1290a594e1e379870914924e2c38d4f4fa6c6289c9bf9381142a4e142b9856f0dbe1d2c3a381cb059e4d8c51388d50112020c0438695018e4db43228f4f01c6170a9c2d38713964e144f293910e8e190c9b653918112020c36a86f30e12292438e88ad105a125c2038a350cba1cda9c7c21d06494e1e9c3938d88fe15ba9c3c6d9259d4e169b18a27148a14242b793850de61c24524938b0e3622b4416938708fe272a9c5c63b146a151c212852aa71318ec38c53878112020c24a84d50a8e16f29c2c5090ade) (q (ReplayFast.packedGroup 6 0x1f5411855058d0218b2a81c36d1315540633491748b7716ec2dc8736a9ff0714a7ec53b028d53ee12b85faa9f3058c01a81b700d953ae0db80d329d553de04381e70ed153d6066808ea9e717e43718530a9e3183415480d9269e110c0088017290953be8bb94ed8b1214c2a75c16129d348dc03754e783be08c2a72c6710c2d538e0f391eaa4530abc91454e1917e49220edc1b703b5537e011801b0de21bbc09b5481833a5202a6ec3971379536e1cb83b71349536691b926aa9af07ac0f48772a9ab1c64a69c77311551f6e2e985fa8c630ad43ed462d8c621b7431650579fd6058482b54d18022110aa67d0c7050a436aa66c6f50e79532e23f8650a99319b404d84b0a98f077ca4254a18e1e5282a00c1bd280153162bc8736a98724d44b88203147552e60ae85b2a94f21b42d95347802e001c9a350b986fa42e43ae94b90e4a1c2ca6194ad00ce529c85354c38ab2240aa60c40f29331f9c3c1515785e20f7a7c3c06500c63e1a85cc75d297242e426a806900c652fc2a6846508060df439286f30e1652b48ab94a71326278c4fe84ff027e5262a5fc70d06d650c2a5ec66b0e6d52ee0898520a97342e426a94b780d2018c23454b58e1a0d9482e533987c64ce2a59d27305b152c61ce835ca1730df485c54a98e1252a2a57c0631e0d52a63a891baa17342e488a54a78c1a446a7c3cf7b1f0e3afc0328063286705747664f8780ca3dec0318ee09ef73e1c0b081631ef53e1e7c3815f1f69453e11c87af02953b960b090609d8701940318ed51d863b9285cc37d21713b0e0ae8ec2a173453ca53854d22ae01a40338063295252bca1990b9227e1ad4133543380ca50ca8a7d4a7294a01948a7837d295252bca19c993286627f28abc15b00ce0194031802300363bb47e9815f214e3e441ba8136a29f02fc05e806900ce180c34e913f217e42cc30490c0a27f453c89f860b2281453e306861522ad42e60348067229e44d430690b8a94f1564a5354af80d2019c38592faa95b01a488054aba4f61d02a53d4a511f22444a5394a911be1d741ed839d239249ee93d88c8a9531c34a1854a78e425142a52c70928a1528e00d80250cd219b411453b98afa4ee2a47d48f2361528603480670d1218c2a4fc3b707b9527646d949b872e2392a4cc53f236f46dc28c549780d2019403194959fda3bdc0b09058a0bb019c032830706b13be67f88ef902c24172a49c06900ce52462e9862ea91f2124433548d80ce01941de8352a91713fca4491b7236152260898a48a50b1e1c40e92850875521e326864f0c514d0e0dc9342a90b0aa48f547718ee208caa41c10501f606aaa40c30f072151fe0e4817302a551f60ef947b856e08ca9d4d3a9026d209e4098826a8f31a442ed8628a52b0b2c94a5477894651d61f88486a8e703c40c754718e221d22a37d1750139064e2af8192a8db06f4079814aa8d70ffc3745469855e08e2361c055086614a423446bf8d7e1cb4361546782060562a32c80b0cf5518e0d6933b28c303e40cf545f8df21beca2a8c42951b2a3431b8a8aa8bb22b443985eca8b71a243878746a5ab1bdc38c446b88ce4b5423554598d9e0c7aa2bc5830b850d8e1b191d2a8ab1c441de9416a8a71b3428b85f2a8a30df4a18544f8e6a51360d681ab009a0272a25c47f095d51262e985f8895b1cbc39684790959048e18681230651511e2c78562a88b19b404d829ea8871064214802ea5530074954544187b250fe16886aa913321d444c543d8e1650c2993d32700e150ee0408268a87320f4a1bc8490a7d50d63ae87090e4950ce09f8ff4a8631d74392476f8ede2292a17c66f0e9950b636988450a3150ae2c484aca8530bd436254278cde1cfaa12c6810d79508e45b871ca843151c295541f873e45a2a0ec5010a35470638391c0a83714242ba54198e6a06b2a0bc7570e954d2625e9348a82b1beca0a47778eee2312a08d4110671505619c94138e3a50463be88b6a81f163c2b2540d8eea10eaa05c6c70d9a14f2a04c72b03ef07dc0fc86e8a80f162c42a88690b65501607484faa807017c0ef8764a80303cc40d53ff811212fc43753fd856a071c913412b86e604ac19553fb87f2112a9fcc04d27ef0384149809ca7eb1bf439f53f3857a0a449f8c1ef04fd22fe45f88aaa7df14042b2516f8c7617d48b7871aa7db12342458f1ea7d71aac9f4c77911654f9e456883f0a354cde99b843a8d97491c2b2433d8cb2197c2434335866a1b2c19e53e58abe11ba9f1c053026d4f863128248a7bf1f043c9808ea7bb197c32953db8f0e01ba9ecc0ef01e63c3a9ebc4a7013a199c27d53d58ed21e0a9e9c03500dd206e02e881aa7a3015c01753cf8bba1c4c37453cd898a182421e53cb839203fc0ac53c9871a46aa9e3c0e101394f161d8830f071d47661cf91d8a77b16249de53ab8aaa17029d2c2c107994dfe5248595107a4a2e8b1873ca45b2eec1cd8b38a31f4a2c50a4a4d8b9617ba524c4ff0a35291630c887b10e1285627f8a14946b172c9164a2790da232250ad2430a3627fe42088c493cb1d744e5c2e907bd26de1be918e932b085419248d5824e23524b3c12f11ab0dcc193468d8afe4d5a2b3c57f0a5515463ac87248a93154451385830ace29243ad85490b8115462a488d5142a159c524868d149a021404493a310ae216442088310aa2) (ReplayFast.packedGroup 6 0x1c62b04c1130a35577e39e95df0b61581e1cd8b72ac0b0bf44519386ac070e6c5b55601880e4e52affc22b0c5d2db61cd8b6cab9f0914ae755fd87362dd2afdcb2516d204fc53555f98daa1b5c31455f78a763ca2afac3b713f5572e430881e90f3572c43c55f38ab226daaf8c5950e7957be12b86c490f721ec455523f8b961bdc91f55ed85fa1c143b955eb85ee1b12af4c2f507b1579e3898358abcb1d641b755e389de1aea1b7c70d06de1c92af0c7090e8d577e26a866f0d75577626a866f0d8154ee2be953aa8d70ff4a3555db89e61aeaaecc66f27112d4e1cd8b52abaf15f40ce87370db215c2aeac4d1018d574e18795d187620e42ae7c713113d573627e851aa5ab18dc96a55cb908a1482ae4d4430bf1571e203945cab8b0bb436255c3880e467aae0c6e70721558e1f8956293f727ec3a555bf92a20e5c4d155bd807e033aaddc8ad10aa4562adcd15915a556de2cf8562a34716cc8d18718ab6b1654696536d8b0a10b49b655b38dea4d62ad8c36706a556be14a829304bd56b63b184ed28ad4e9e42a93a6ab5700ac0108136ab5300a40cf55a785fa0c7aad2c4212991568e0fe9572a49b044c92655a183164d4aacfc6d50e8d56763ab8746ab37211443c559987fe0fc42fc559783f207bc2fd535f8dea4d7cabf556b8c725604ab588c4ab2b18e496a559388425122ac8c4030bf1563e2e98628ab1b19c431c9168ab171b4428d51bda2b246f452455898c761aaaaacc7572ab1561e456871eaab30edcaac5585873a062c1c8539fa73e55faac1c2fb0721560637e86710e790a46133829104c933de2c7859519ed55fe2809446aafb0bb435f557b8a024d4c8de85189a73167c69c5579a72a22b2abbc0dd25114efe37593bea3b7476c29052ffa5fe061a45fc8bf0e3955d62ca85b2aae70ba4151557189da154c2de556f80ae12c2ab6c423096110be27880ea844b10bc11285feaad722bc92455699bca376c39d8de8a7eb19c49fa5567a7021d2aab2c60d22c9558e10c85feaac30da41a9555f843217eaaaec8ad0e31556e17483d68307060c22e817eaab319343a65557872e3272aaac37b07b10bae17582a2aaa70e741ee55518dea1bec5d354639c4e16bc75852eb8b06518a8ecc70123b14b3610d92eaa40306fc90051f981ee4b32067c0cf23f1291631a8a44a8bb18dca2e54e58dfa5392942c0d725094a6e06e929aa7fb017c9fe537f8dfe4dfa454c1c511510ebe15883aea65f134c99755298df254a2a88c6612a2153de02f94f6832707040c9544b8af6512a9ebc0e327ad4be606892f8a76f140c9db52d18ebe4b42989c0d1262509ae158826a9173036c45c554f81b222c2a10c57f284155062be9540aa7f15e4a9f551d896a5472a7ac03b29e953262c494c8a2af1d848ab5295839a4a52a3fc0ff28fd553631a8a4ca7c30b349f0537386e24dca452c05d1149223e3ad888ea8e31d5ca38539d8cba4e721b1c12706c5516e3a9945aa2e70b148b944979066125c32d86611265552e0278228aa8b18543b855438d9a15a2aa0c19d0ae554ee0ce85710dce0e52417c2c9018d20ae26c85b0892f20cca9d872d092e550c9b7882f105622bc42995450cc25534aa583b70e960e6caa0554d8e6a06742b885730dce191c1ca554b87360214044893b274624aaaa2c661147b0e5c1cd891c93f71b841c7449790661cd439685c10a8e551424b865d13f51dee3bd916093f7154c2aa8a3d120227ecaa4c6f923b6522243ac6610cba24ba24bd53b0112020c2038497105e21d442095478a42514e28c831d28a55516330839b1249550e330839b12595506379870f0e12152449b86390e3554fe0ce9522aa7b1b848bf4933873624caa9dc39b0cc2197c490489f861e0d52419c89f2a7619744b180890106125441788af0cb625b441982d10e5a0f7c1be89730c761c7aa9dc65d12c654ec32d896d0112020c32f894b09b2257ca9e8831092e100c203856712a154f645988330cb625b435384d50e6a1cb42de855312e6255437c8718aa772564a9d895f2a7a25442a387350e5a1702a9ec89f010a02249a988591062020c24b84070cba258aa9dc959011254ec42c915912a954ee32d896d10624dbc44fc65f1295159e2a38566906720cc32d896c906719744b188330c6a18ec2a4953912e520ce041865f129619744b187350e5a0224a9d840712a2227c4af85470b8e135435688330929227e26c936f0d5a20ce419889eaa77020c32f894b0cba258c0448497105e22bc43a85ed0d8e172c2a495390e3225caa9cc70b28a1159e2848566aa6f0edc3a45471877a51c23cec79d0006004499b5347a68e08d2a9ac71306b254ce372862eaa63175432e85fa867b0cf4329552f8d5a4fa438f533382c600d4999552d86120e4297fc15725fe0622a95c28325691dc69a38770a8d3079ca344cb38c7618e4659552989fe1502a93c57f0a59549638186f90dfe364a453c033114d548e2848570aa43177c017551f872e32da8b2c6f522ca1cf2a8ec3e5091611baa8dc3950799546602185eb081d545e07f923aaa2b197c2f0847d0ca14cd607b833f2669544e0f68248aa2309dc14e4a458b9629343388a44aa1f1d5c1ed5183855603743539182a8bb1bdc2e5945d0e3551ee30a947aaa1b16240d8550b8b024af2a84c5010a311dfe3bf873caa0f)))) (q (q (ReplayFast.packedGroup 6 0xc34017576b883a5daabbbc3112eed129602884a496d32dfc5ba858b16d145568aa91290e764542bbbc313005d459e37a91668eff1bd43bf576b826a5dda699c5951a6533de67b976a9a03162c680577782460ca4185802eaeeb28bc50f858b140d5dce2c3915d005e0484296577199220e5c5ee542b813650aabb7c12706555db63738354aed733e42cf8d02ada75b4c568859f15895da656d97678b162b3a3cec0610f395d962be81970ae903ee07d80fd0dd15d8e0c5963cae4b1bd4b92576186260d52bafc5890b895d762be856eaeb70bfc17e8c1aaeb31754aafc6612abd5d5e4d6859513495d5604881acaea70244975574b8a2215c2b77c6f71a95558e3098772844b09dca9d95630dda09dc2ea86610cae194c26897492e961b842c48225288a11f4b77919b2cc6524c8c0556384ee175433086570ca61344ab18486a60f0ecc9835751832a0e4aba7c6612e9b160c9ab574b872a0e3c0ca819d0766031c013848725960f4ca22574981220bbc14f57478036009c03180690866119aba2c49d0e6d5d0e2c187630b815d0637a86fb18d95cfe9e581aa981718dc31d8c0aae7b13b42df573b833a15d2b9cc1fd04bd52c637f94b0ae5b167cb964d318a0213fc698573787362f72b9ac39b17455cce1b893928d7f13cc35f5731ae160c92b97c0d300e15cb628191aeae572e341018c10ae535be45ac57278dfe491439e57258dfe1c04622572386ea0f6ab90c825106d57d628195f48d971bfc2cf85030d961cf28f9d1f32a990f261e4819507215c7e2a994a8969b14045a6571d8a02140c67f571b8b0e14b2b8cc09d035954862ee9520a96321248b185030b3e14fc3a0813929615c5e0ce8390ae2b1404b89c59f2b095c4620d8530a48b491429f570f8dea1c74ac2c8ad115621548b195850ac952e645688ab116a20fc424886d29714d8637c917f03164d8245fc6f5117d5bee1b395e8a85319942779428abd31d84af455b3a48656cc4625437a86e22aa5b9d6fb16e55c3609a9700ae17082c10d802eae131c4c12285dd088e18bab83c4490c5d222617e870111115c161bd9392ae07042cb80c371064d491e2c7940f248e4722b77c7612ddd5bfe1cd8c06adfb1f9426f56fb87362fd2406c80d0f195be61cd8bdaadef0e6c5e956058df65812b7ac39b16cd5bce09f901cade30bdc27b86beaddf19948ba56ed909222aaafac707027e57d2b75c70705fa1b4ab74c5032beb57d42b256e787362fe2b72cb5f07362f82b01d60317d95b8e5bf839b18015b8604b950cab070e74ac156df85fa1c1c4444b6d96da2fbab6ecb8507363022976c05325d94efe2c493beadb74abc1cd966eadb30e6c5c356d787362e3a8dbc407236e46c2b6ac58f0b2a34c2957c58f255d2e6637f870117315b4e2c7859515855b462228400ad9f107cb2756cd803e00a409b55f5abea14fa948c4e525214a8603492a0ad975abc9f7541b8b0e0674a0d56c98b1616cab1ec5030b1658f492b56c78d8a096423256c599a204fc61256c3835606b4b60c04d026d57be33196570bf61164af7543989fe50e28b3d1670e395afe37c9360892b16bc24a56bd85925aee3ab874cad73040c0aa548fa91e16c23a4c70f0e915ade06184faad6b57d48ac54b9949252e429f55df90d2230caef56b386f24e3aad0c46d2b414d662c786f526b2215c462940f23aa062c1ce952cad63471ca8456af90ae2104a8455df8dfe1654aef56ad8b2a5602b55c051035d5aa6281858b23615a9e2019508ad4b093431756a3873a4fd2acad64727d25652b50c8b310fe1862b4fc18b03555a763879366ad370bcc1ee569982265072b4bc62f049e119ab4ac765101e103a3e1c2b90f855a4e3318600ad23163c9d39446ad1f0deca87568d9062210a8d2d1a50e395a2e39a81aaa81f1404a075689843e1802b43c7010e7d5a1617e86fb066d5a0eb31838ead031654a45567f8dea1bec37b8c68acfb0e6c535567b8e124d9ab3cd2570b164e9ab3bc21d065159d628191b0ace71bec37c8b98ace359bc5fb858b17d559be2ca858f17bd59b60318069016602fcb34566b87b6095c1ee566989f61192b33c09d03615996b318390a0cb419489285af224d598e18a8317005d54f6a9e9366acc30edc1ed565f880200bab2ec38f2cb7192c37456598dbe4d9e3ab9366878f1b9c36f83c706ad595e33185f8acab0e6c5be56538b164e9c8ac521b80ba486ab28c54d136d593e2c381290a9e14cab26c1290361227e1d8830f06ba227c1b48152ac97167ca665649a7d64922b23c6710c721aa2ac9c6692b2559162ca9164ac87093c3164569831615a2b20c30f078e0e42b1fc5950b6158f642b884d23614a2e37e86710b2a4a2aafac84d10ad57863a895e0aab355643ab95f4ac77062c9db53bf8cca4efab1cc66f0d7956d62c795b4ac6f06841c956358e26177c37456338b3e163c69e562b8dc61b7cb1556318b0a025c21684b0ac5f1bbc3328585270958b612c908aac57091c31956298b3e34dab13c6e5071d5896925871cac47176410685faac43042c298561f8a9e14b2b0ec5790a12015cb0dc0530a6158662c78857118a4e8cac2d58523a950a63b09428ac2f0e6c5ac4b4d8a062d32b0ac39b162d584e8d29248ac2313fc69951d78b12475ab07c39b16bd5836203957aac170e6c53255bbab76) (ReplayFast.packedGroup 6 0x5dac1b38ce8821f043c5108a0b06660cba510c06711a62894034868f0c59282e03388d3144a01a4316866f2fc228ac8b38a2e865f043c19789dd80d2019c4aed09f11f314ec85348d3afc228ac37c88d30e3622b441f88f91442175432e97d90bf123e6bf08a2b0df2234c03380630b9645c40fe832f04c9234e08788d3131604fc47c97e11456019c0318637144227744ae821d06ee09924eec10f11a6262c09f88f92fc228ac31b8a2113ba18e451486f905fa1c7445688ab107e5f6c2e4877293bb13fc28189dd1416153cbe848d386ce234a674c06700ca26b637286dd06b1234e033806506a60e7403182672fc228aca4682f5145e563451445f185fe1dca21cc30719d10cbe087837b06ce23e409f898a821f043cbf08a2b0df201a4033871d1156458c2f88a250c5a19bc197898b0e265f54a49839d14421cfc31d8a2f294228a2197c06700d217c4512862d0cde5f8421c832f0ab623e451586f90e3a22ac42488d28be35f8421c832f0ab628ac37c871d11562124456883f021e5f8c03480650c6e18e4305860d144228a480685412fb613f428186490be1234e97d870f145e5cb48b3839f141654fc4d645f1941615e42b7432f821e5f8c21c97e114561be438e88ab1092153c4ee95290c1a28942f8898b00ce01a4316866f09fe14fc19786df0e1e28bc8b3859f073e282c9d689ac865f019c034862d0cde458cbf08a2b292618bc51085c90c761dcc514832f29421cfc51745f180d2019c032836d2a69043e21c97e32fc228ac37c80650e3222ac42485f10a9e277427f9529021e540c7fb410f9dae153c4ee97e114561c6445588d300ca01647fb837702f6535c4ae8fbf1f0658140698035021e0fb49ea45f1afc228acbf197e52fce28949428615204617c4197830322d226b49b38a2e8be35f9c5129285086e5f8c30997e5045a5f8421c855b11f228ac37c8719116a1edc45687f510e6019445184fd0a0e140c50585791dae500c2f880d302ca042c2988459202d17c6469806500b24bdc9ea803500720c7c2f8895d144208747e4540391a601a4031805909aa5fa497b93d5007217c4510842508c94bde01b940325ed3b5e03280631dad5fa606b80db02d1408ebf38a25250a5f8c30a86132fca0cb4bf08a2b0df21c6445680650e2a3fee81187451ff64084197853511455f9ebf297e10872156c47c8a2b0df21c64455884900d2019c316866f25f61b7c370870f145e5cb4a0f9169141626b41ce85790ade19341c752fb80ce01a497d57e580ca262c1b38ff6a50b01a4032900a887301a40328439200d3eee1bd8fec88735f941b8806300ca5f8cbf2895d1da63eec06988d300b20d9c4c597e703720ad40ec87c90f8e48d491c886f00e210e494257e785fa5f84a0a8a2aafcb01947f957e380ca019cbf08a2b0df23f2cbf1837112b95f8ebf08a2b28260d9c4c553d5a7aa01c2a09c2fd28260ceabf0c06700ca008c00d97e12fc63f442ac854d11f22774bf2837912ba04dc0898f76afcb5f8c03380652fc23f2abf1d4bf2fc6262abf0d7e1297e262abf0d7e12fc742e403489f50a7604fc47c83810ab243fabf0c37d00d201947fb8fed0c1a54e451253e7a7ce1c62befc53b11395f76333876105e21af2bedc9f52cae5f662018425233e2772bebd3b111595f56034806700ca1c4cbb586e506b94176389905cafa74dec13b9626a6f719849bd57d1884a24c2be7c40309aa1192ab8c5812ae1291637e8a44a5370ab494d43af837e0eba99bc15d266d59863ab9660af4b15f4bd255a98cb656a2bafc09b2ebd5cee2be973aaf9b1d8ca2b544b8cbe512aba5c57d2e9508463358210926315e4498520d80ba4832a6cc0d329b1485e30a921728f54cde0db978aa50b001c119489d82c24a148cb889d002a001499b57cb85de0b8406357c98eaa15dc2e157c78a8e1702be2c5f92c46510abe1c66f0d515f061868326af7f1be49c357bd83fa17d223bc4770add5eee1e083bf018d5ee620b84272cc55ede7cc8efb02be3fcabdac58f23910bae04882eaaf671b7c3708108af63037c04e45d78bae10742fc4ecb82c6057476557af83524f2c0bf57ad8dca1b741ab57ab8f7a1e0abd4c6230dd15dae389862e886310c4bb545d98a1214340cf42118bb208442fd57a7836206b407c93e2addf015409b56af8626067a699d6331a663562a92c02f03325992a19c19f017600ba9e7d5252ddd3deeb57957e9dc30c1c9e74ebf9ef63b84a198ebeab531a0432950c38cc617ea83fd5a904fd41ee86590dd050a3d8a7a3cf4721863d5c143907e9e8f3d1c141828d1ea13d1e7a3828520f55e9608f819b035d5d2e0cd974aaf470af41618652af430af413f579f8392054abcec0570bf14be601f92f8af370c241935799839203fc0a857978396067abcac30911a95e4e1f8802eaf230e6c1cb8b2eaf1f0e641cb8b109f130e5c6524ec19dc63e2476081611efd5e3615c873b0b6616c40dc80db03aa1f243e387cb0f5a5e3402e8147001a21babc6d009250a3b52bc5c0ef028d3b8e7718ed302c63eea771c15d02be3b8a895c4bf22555e261fe8486ae3b0d641aa9611839a054aa00c53b2801342eb8e96111a155e1e0cb8570a8231bd4a0891ceaf0b1c4cbbb86e8af0732bc2ca8c9caf0303c4900577f86b25df608186e8aef7047c01757798616)) (q (ReplayFast.packedGroup 6 0x283e1bd9661129103d607a80ef0a3527e638889f9141e26142c58986941f1d5c37989f90daa283c47889f1072e49344d289d1076e27ec2c38737142f19143a64a0f8b1604fc47a49f98e221b7c9d68949072e239409f897a92930e5c4d24535894214d44a4810e93c71b7c9d64611872e270a1d5c611021e0eac4a4c5951452128436f8807872e4eb44e1464780ca018c2ad89ed1f222922308c4a1075614d65038a290dbe4eb41cb97568757128419785350e22261417e870f13fa1d5c39c86f300d2019438e9415116622ac1ce887f0ff21d3419d866f045e0eac50786110c0e402a1d5c1c70d9a184426183eb0876207440383970755184637986dd00d201948038fed0c2e18dc31c89f92bde280229ac7110e1e1284087832f0de6162c2c986471326284c17e9161282a22ac3fc833b129213fc29a861113c5252615a88490a82535c3b983ed2649191e087858b065e128437986470e3a22ac3fc88490a82252417e833b141f184cb0249498de61c4438e88ab109215044c38949141e1bccab14a0f80ce01943b986051fa9252638886df05fe4eb44bd4647821e162c197871700d2019436686d10a6a401c32386111f76156a323c06900ca401c3ab87110de61b744c38fed22c25054459839d10fe5aec33786170c6e18e450795ef142d18463ab86d50dbe15e42b787370cb601a403280631d9e019c7e680bf0166006c012847f0c8e198432e84fb1fb6027411490051e6e3f1c06b8033050e4a3a250c10f0daa1b7c05f80b300d201944a984a10eae3b5c2c589570c2213fc29b8535129e15e42b787370cb625ac23f894909f61364802461192a63b5c250832f0eae1bcc03380650e3a22b445988ab10fe1fe43088f831fa21c4449e870f12ca1bcc36e806700ca3f2c19d83350d9e0e743a6866f0c3218dc31c89612bde25aa7c1c8490de61504388893d0e1e259403286150c2618347fd46118de61c3c4b28711127a1c7445580690a7604fc46d8f8306620dec7e487450ee618448824f83827e236c1bd89dc9daf1284388893d065e254c379806900ce019476b8f8321623f3409f88db22c2153c455894f109213fc29e4f83865e128476b8711127a254c379871d11561fe47c186d10a720cea7c1c6f3065e254c2508711127a1c744558849115a20fc03280632362236c8108f83129d40864a986f3065e1284388893d0e3a22ac42491b111b63b5c033854f21753b5e388893d0e1e25944a986f300ca3b5c30a86130c1a1c6445688ab1ff614e419887729daf1c4476b893c9f9301a409f833311b60dec8744ed780d2019480494ad027e0dec46d44a1865e043c4a9806900ca25dc2ca84a120123b5c46d813f295a0d9c49e4ed780ce01a48598065201222fc880833306d224f2250c10f12a625dc2ca832f00ce019476b90bb1fa6128485f4f8f82c216ca250c9530a7225dc2ca87170942236c09f893d0efe1c4c30489648943254c4bb85950a9e12844a74ed780d2019c51789650c5a19bc3bf4a2f8c2a5592512c8bf066650dc8b0449d80ca0ccc7fa432f821e0cbc4b8895321721c242ca8976865f3b5c197849d145e1c444cc8fc902b6280c4f386f300d2019c0328a2521623f340a18f8f213d3f2650189e700ca008c00d890d026e156c09f81131efd289627f806906f63efc524883d109215041998a2521d13efe03280631f23042c0bf4f8f80d2018c0338eeb02f63e3c826811500d93b5e197849d14063b5c517870f0a763e442ad837b144a543a7c8ca4700ce01947e8860d20393b5e197849d145e1c444cc870f148e280c4f384ff0de6019c7df884b0a7e14f476b90bb06661854893874522a53b5e197849d140628bc388899913ce13fc379870f148e3efc425853d2916243417e8fc9107a3b5cab187570de6019c7c8817b0ee60f6c307874521813b5e486806500c63b5a7e4d48b121a01940318f829ddb499c7764fbfa91624340328063107e3e0e5248ed782160dec0bf4a2f865e127450189e709fe043c52a8a0b0942043c50589e70046006c48681370ab6044c7d44a2b857216c42d984bb01b606e48fd44a180d2018c25088c3119220fc43685192f9e16c2250c6f300d2019c03287410e7a0e74337862d2ac21c5224ec6df004e006c85c8709145215f4bae8905093a128432e8432893b196c034806308ca1274b364a29821e5dd42ca858f13e12886488859511e10cbeb28832e939b018c17a806704c6006c01293892fba198c114432f94060cbc1b3899906f6243408782fd139a28843ab874d144b0edca6e4a218e1e291c3ab836713320dec486813f0daa1b7c510858b143615e49c1856e944301a403380651fa640243069020939b280c4cc813f021e1bcc36f806900ce295450587150c5a19bc39e9727118a140c3fe8a1b067215e42b8839f033a26f2197ca03021e02fc05e8065065e29444e68a5514163fd488a854f121a04fc4cc8713148e1a74338911c939b280c36a86df00ca1c443ab8999139a1ffc2c2854f121a1cdc09f94a30cda19a4a618fc4939b1c444cc870f148e294408780bf016601a40338065139a13ec26c90fd21463fc4199861521d61d148894a0b94aa165450149f5930a16544cd418786f6061a4c5c7612781043e08789f4865f019c031832e91a74fa438d432f85ea099a087c8d3144a043c4c5806900ce) (q (ReplayFast.packedGroup 6 0x184608780bb00ce008c478899b113e1842478d1611156458c034806700ca1654921877f2202429c1ce866f145e0d4c3168992893b019c2ca849d2485233e1bf8953119e042c503810f239e0e5c45688ab116a269441f916310da0e6c49388f114521dfc2d8866f09aa55f4500958113fa246e2ed937a91e32694a9f89872b9a2742467c37f12a6233c503810f00b2246c478815b239e1dfc45f88b510da28aa478c9c311e1246e514857d035606744a445078046006c2a68559026d0dfe1bf8a0301ea50c41bf837d14050dfe087837f12e225dc2ca90b886ff141c1bf818101ea043c034806700ca246c38382fd027e277485c85950a9a27b427f811329123df47bb883d0ee61724309862f149527761bf850713ba043a48dc50706fe03d4087891b13bb282c4e1c0651d86270c7c581611f01270e0af81631f79246e08790b913ea043c85c859506d627c2283c37f02b606040878023003604dc283854d1415141e0c0802300360dfc0ad81370a5203d408790b914aa25c4283899929ba02ec0338023113d141e37f897100d2019c03282fd027e3f4c8048fff07c60e041cf89bd2a7e286c281972d2e4e212c262921703d6228a1c0c6ff0eee490a1bfc18101ea043c033806506fe246c0bd89f9217225c41c0899906b20c3ca6e438182f6042c2838a55070228544e1833313b927e61bf8181021e156450549f180ce01941ac830f0c21246e1bf837b1235270e27f86ff00d2019c03280630a7e5c9c76a8fd32012212c262861501a620fc99c919e92370dfc032806302fd141e2a789e6870316cc434883f1f7e29221bfc507021d0606087837f03020e02283c90d144242e21c0c06500c60614bdb8a21222906061bf810f00d2019c032850707021bd48e788ab22c606042ca9243295e44e485d901b1f5227e415a8539145e03bc0e1815f028a535c97a41818702141c8e788ad107e0dfc4a9891b145247744e8818111e2044c1cb851b09fa261a0c0c06500c6060248dc06900ce019403191392176406c7838fa90efe22fc51784c5088203bc0e1815f103a465c0a343818a0e0dfc03280631236280c1c08ec111e1246e087806500c6165485c94af20363ea40af81811219141e1bf806500c6060403280631d8224421bfc50712ee0dfc09489111236295485c89a9945254fc308491b940e043c032839722c2270c45a953f10da28a4a578f8f20350dfe2838a07021603d4011801b13da04dc5248845116a281c8b0837f14a923d69d68535833a5702283c10b021e019c03280230036141c09b815b0a6a1654a5790b92176406c83980d3036e18c42ca88bf142a279a29ac0230036141c09b815b021e042c07a895313a223d47c8853506fe282a29ac6f50e3a22b429a883f2b9923d6087806900ca018c51489f12172140450191390a361bd49cf883d107e12f48b188690e825e34a66450781ea246c51490b90a0e254c50188f5117d127624e90a691eb23d44fc898491eb019c03288bf073a0d7418789488a0f246c51485072172019488a8129121a406c09f83671331141e37f810f00ce42ec032901b00d244e429c8a25295e04a44d4816101a606dc47a86ff117e0ad428349a9821e1bfcb12491b8a12246ca5789a900ca406c78188db02c241ca4d4d4af0a123c0c032901b275a41cc0b0949a92371424087859512a614d61cb89868a0f1c7445a886d1156212445688550a065afc8ac85b10a7e021425a921a894303bc283853e87573fd47728efc865f13140ef921681eb043c19784a101ea0eac50985351352281c50f89110a064584b5f88ab031621248d8899b2ba61842369c62d0e2914de23686508a6b0eac07a84a1021e0cbc3798f0b1f2214d448d871d115a20fc1bd871700ce01947fa90a7066622fc29b45359e161bcc38983690a6a0e741d888bf0e2e281c4f68a4b138613fc32382ff107a21143698849116a502c30287189237266c4c0891b13093e461bd91149e171b7c4664f038b0e4e2a509c3ab09421b7c4d48806941f153c09491dc93f3019c03290bb0666406a4d4c32f135203d43bf866f00ce0cbc38b83ab0e2a01a431649a981ea0cbc03380652b620e7445f4987a75a269248dc7170e2a180c379871d09fe22b445588b5297220fc8b1884910da467c8ea94cd0a7a16c42d983e30372131406d81d5241210f2468c57d0ae114de3238a068a6b019c032956087570cbc08784a10eae03d436a83ab0a6a15f439b83970cc20e6c48d45358de61c3c388871d116a21b44558535073a1d142d885b301b63b5c3fc82fd066e0ce429b88d102c225ee0db88e5a4ba49b2468c06900c63c0c30a8f0a8a6b1d5c37987110e3a22ac42483db06f60e5c4d288e512f659d44d443ab8eae03d4250832f0de61b54370810f2a7a0edc4fd818b0e9a278c1d585350b0e275c9b089d08a6b191439b43ab8e3a22b441f885527de27c4a44966106f623d207ac4a1021e0cbc1d5853513f2283c387858b01ea284c4f18537872e26d207ac6f30e221c7445685370a76162c4fc80f511a2261c7c1c3971341261e03280630252153c0c048d18dbe278c4eb88cd8b0e04a4b0f422daab215ba07ac83f0dbe292407a8987045a23441cb93ad1199261e36f8987275a3b5e1cb897a845b045437982fd02b601a4031805906f6277477b822d00e6228c3c085cf0ec9) (ReplayFast.packedGroup 6 0x553a79ec087010a3cf23b3cf191e261d9c78b4fc9836e3efc92781449f7f057478d4fbb810e0a9c7d4c28323c9171e22d845d0b8d3e4640a87969f1f29e453a859515053e2e07f979e9efb011c09b4f79899e0fdc2254f77a69e10f4783c011002e47aa781c4c7097616c2403c65d100d3bb602e805f06753b9623f934a9dc315dc2b846758cea166439e4ed782da292e07b8154916f07340ab4379907e52221b2c37916920d945a3863b168618e45a288b7123f1974a2448b786f22d241b28b470c76292a3bec36706aa0d6413383b905e64c5a2a8c0d5296601c21b2c36515fe154448f82f50ec21df45a186ed0cc6595c9c486c50dc61b9436e84eb09ee0e5c59393072cb91df617a836515fe0de45a4970514be247c31b8b450efa2c541b382450e265c24133826100925ddc1cb835507622c9a3becb3d027e0d9457f82fd0ec20bd41bc8b49167a1be43be955306711df63be88b722c13b0e16695128aa30de45a48551168a18dc525cb43084a2cec2018b3d0ef6467a2a8ca4b0dde3b5c58a85510e1e2d2c17a87611d862cfc2bc93c09d870de45a491cf1156212459e86f90b3e5cb445f8a5f073a55522a8c36515fe292c48f85512f72174a2a8ced7162a292c21386ef0aa23b0c59f455186ca2bfc1bc8b49167a140c2a88b4b239e167cb0288ab0efe1724424866f0c5210d4a054551967a140c377837916920d9457f891f0aa21724b024ed79496105c213891f0e260914bbb8ed7167e3b84a2d8b4a9dc32cf41bc8b49296222ac8b04ed7882e109c48f97770e261bbc761c5090bb61ba2525c403167a0de45a48b3b28b625ac5a5488f896a13822e9c397164d147602b822886f30df43ae918906f2153459d43798eba46241bc855316810de63ae8725167a0d9457f870d162a4624a1a8b4b0b2a522c2ac8a5e86cb14745a4875d0a3a2d242e98b4306f250d45a58365162a1c948c4870b168a2cf431a8b47111e15642a68b4114be2cec2ca813f09fe5c9c33786898cb64e222e9c379043a0c9437086e50e4a1cb42fd451d8a3a2d1431b8b43043a54c228ec51d168618ecb998b46823b5de4017811d064d154634486e90c5608fc8ae451d86ca2c5448f821d0ba617f4201842908321094bbc8b3b0652042c8af88ad107e147427f8b3c86cb292c5a483650e1a4c6c8e980530aa22d1c183891f2d662d0c31a8b452e120914b8591f906b1292e18383611d86292c5a24ec386c20c1c48f8713048a0d649c79709064a086c8fc970a8aa30d942a84a4b8c6e4e3c5a14a2b825e153c2974a25826a474a510c6f11dc1287e2d2818f0f7a217250dc6710c72507a482c65f120927b633889ec91331aa444c85ec942732a41cf8c5494170914503c7131403176c31549fda2ba14aa4fcc5a1016127d61dd83d693e312142b749edaa9a275c439839d112e51024eec6392491275e9fa922f2a992736312846693870da41eb49bd86be474a4d4c0dd097247924d2c2f113431d841ee499b80ae5e4a393c49f0e4d261e43488c30b621a8439e49778cce4e12445c88b2d1a467a4b5d7d7239d255e2af902a92a7185430591028a3f21cc41f85f5063a147a3bbc7010eee47224a4c3910db6250e32f9174924f00d407880d3031e5eac0374915897a0fa421d41f984fe07e432848cf838a4bca465c16302c23de2403c5d50ca51d461b4948c8c671a0c35e449d8d06194a1bfc5792a4503d60c0875701ea0dfc24e874a8c23107c3e9449da9b6254a1bfc18106fe52a424e45b582164ee2283d0a5066643b21bfc37f0302043c24e90b90b16141c4ab85b5128615f44828661073224522dac0f526cd141e2da813f0ea203d485c874b073a043c2c5870705fa0ce43fd883f2912141c2a689d7072e4ee44d0449d893a06042dac0f526ce527224ec37f0e0e060407a813f093a25c48b088ab0ff21d5c3a59367073a250c1818338893b060407a849d072e4d9c4de449d86fe0bf40c08757027e03d4a0a839d0e950dfe0c080f526ce515476b893c830303d4087806900ce01940c0837f0e2e233c8b088ab22c612744bb859524861dfc1ce866f0c22156c37785870b6a24f41ae86e50c662594ac0898b12d516d624e810f03020dfc46789770c22236c2ca9161115621242da86d1236118468b088ab22c6490c2ca877f0572232c45a886d109222b441f86f900ce018c02c815b0a9e253c27f8a49233e58942d8853f0a7a12840db80db096e489c9069235144a3bb224ec18106fe233c07a849d0c22249c08791611156458c4a485952b02201c3bf89970cde27324a4c3671335249e087836713ea266c4c9877f0cde191a478c66b2891201e8b088ab22c61be4034806700ca1654921877f073a19bc1ae82fb227e201a44fc0d3114a00d4946461181ea06041bf88cf093a0bf4308837b0b69201e034806700ca42cc7e9860f0a721dca2dac37f021e233c2ca877f0cde4584455916300d2019403185b50c8e240cac089cd120d191e03480670c5916d68b088ab22c6490c1d285950efe22d443687b70ff21be409f833b1daa402451784c50ee25fa40e985b48c2303d40c0837f119e1274308837b122118468b088ab10921be438b815b027e156c3088807145259d450f461189fa1424514853e893b043c8b088ab22c622b441f871700ca184424e86470a9e244409f89a91fe9))))) (q (q (q (ReplayFast.packedGroup 6 0x3c6c3f49268ad1b114c79252198a761102903d2191e22481c0b09401a29e3aea90cd14f1d763c440b09218a68747a478c5219875a3caa903d14f1e52131c0e58f0f010a06cc75d80d3240e0acc79543ada3d20eb23ced2211e1d0eb6a008f2d1d76034c78e81b30186030478c82ab1ffe0cb41d692190e7220243f79343256a0b741c182810d3e45cc34e86251e421d9c3ce8f289fff3aec78e82ab01a65f8c78980371ffe0a0c78b916b22b63c84301864d26923c8aa00cebb01a63c748f48f190d46553c3f697e3246a49ac78951e984a23c6a1d6c0d323d20eb23cec0d3036614ec261879d0556092c78c526984a248c478c5207a80249a479042b381823aec05182b305720ab478b8f1d1e3207d40e681cb1e223c3478793d91e5205841258f13006e01bc90387810f120cb43d58861049253fc3018f211e4e113cb46863d08a61a847925269810a49a4c12c0391e4e113c78f467d856e12cc26584cf0cfa3ca47928f2301ae5f942cd84e2b04760943129822b04b00b4c0f9823abee3c82c10c625303f134c225581d839a05629a3c60d268d572e78f83e32b95453e12a8f1a84730374353888e8027115c793400f83860174199800f244e485491c80130471003e006800f229d521604381e7290951b611c87af28d955de3529576b0373c341a68f1caefb0404bbe5819889e3c9ac0bcf1b302b0f3c78e581382b605840a88f0cb02306ec788528189724a02c07cf25301b114c793580bafd63c4a951c063254547d68fa8f26b01306e4155886eb00f021c1589226a3eb05d478d4237a3ea08da94bc2a9055e3c6494b8f16b00b5fec790580389723ca29e8c3f527a1600678d83451e195ffe3068f2aaffb00dcbfc57fb89863ca2bfcc0d700e15fde78c97f584ba3c6a6c1c0dd1b055fce14182d8ab971824b4693cd2b9618f2bf8c3411e35538e04394e2afdf18542629225247210f400b947aa1db0adc87657ed898e3ca2a32c6a30c160aa4bf6800f046651943ee57ed8552017c3d088630cf54c7630597e726395fae12d8f1aafcf000c0079326afcb022425a8798a53749b475d4823a536182415686a501ba12dc3f687e90fe24894411883b088219f427185951e515f8e1268f1aafc30a5c25257db812206c2becd51304d148ce8af8c649f8737bc1438db89e67034c9194f2f9e5e0a1c1418f329e5f3cbc1428fc2951b2a3454857878afa5e1abebc5890955415e82b8ef4afa32a741cb8a7aaf9f0f8c9e657c79d723a7430a8e54af73015c21954c580a21bb437783f12989223e245888ea63b0adc3cc4e57837a465c3e087cb028e4c740c74e4d9c9a182c3068e9e9c9b395c3048e4caf6305ec6d247e58fca1382500c68114015eae00a843aa39714048e58562a973196cbd194b8af3f27fca84578d848a099abbac4d90b6d5dbe2038520a57b160c95e576d8a8e549a8bac66d22e95da6019929f21d15d5e37086e50c51415698286549fd341540b08fe8a99f140caf64f058c1a3c122fec6e50bf93d76a678f5cad77095431755338dc254cab59c8870fb95a3678985eb1e3d4c6e38785db263559d6016802b0631597610a976eac3f04a49de55ef88f212aaaf5c2cf0ca5578626892f0ab9b2b8c26c8ab2aabb55745ed54418dd61bbc3788c1128823492ae0c4790ca156a639587310d89559631b8aeeaac71bb437895619816300c31c8c04927b1bbc378898111be044c49e555d880e2f2aaacc0d701aa39aaaaad2930c5508d60ef8234aa8b0674ae95541870a1592a9ec39b2a6b037416b552984ee4f12a81c2e90456098aa6ec2a90465536e94f8072a98b128c21954c38b9657b2933c0d724cd530637686eb0dde528aa5cc6870d7952c6399872b0b8152be31c8ae8a95b2a041018aeaa947347469286351a45322e645839717ad52861bd826683130dec0c4549d942635d2a4dc6ed0dde526c31c863b1a31526e37686ef2927346c31b8d20a8e313dcaf5545b89ee1b12a20c11315e9507e57881131819502e39980c701c206c2a01d6d32ed22b929f4c66127ab176c329539f8d0657829c7d0a91fee0ccc878536b86fa4daa33fc8630cfd4cae377932aa71703ec01753838d1e4d86387959c877b1d5c1de936aa6974e54aae53258e1e1a3c3a3531b8d1e18a23edc68f28e1088e33582230fb54bee23f9540a5ef1c3c347862aa5eb151c2194fbd837a06d40e08fbca5e7016c02e80611d9d4b1602d80d5054e02c27ffcfff24d54a3e37794c4a50b163ca6651a78df2162c8d352458dfe49143a0527389fe1bfc9218595248927f62c389fc904f0f942388827081d497602297b0a49f013c9cb522f80aa14aa8dcd19f09fe46e290bc5db2b5118063348600a413127c0269396a3f703e407e8570a3f3161c29848958c6a19c437e8894a3a71a0499e51c98e6606aa8c4c9d715f1454e32e85f8a27f11ec20051398dbe5db2893c60d1eed43b62629544a1d700e41f2848f298243a60658070a1830d9c1228260a1771d5cbdd874aa167161429946d18da21502858c4c503be0f8c90b48d391a61ab2839c32307bd413677d81611fe5408e34982790ca507660da81d883ef07dc13f5021836e4b1280dc57f2f8d402e0fb91aa9fff49cc16b4edd9dba05847d74ffb8c1a1dc27eac3e9097a10f2765cb0d1d7b0e5c59a48cb91963b2c75e4fcd8fde) (ReplayFast.packedGroup 6 0x62c11882cd263a180ca368f0d037a02140a28f21015e3c6c12a876d1d7508c6bd997570c521b8c0844145a8da3c3402e80af1b6e08c43d881451e2a18947968f2b0f323c3c04281bd24d208c40a28f150486008c00680c923ee031c2658f248f330414083861c828b51b478693db28da3c340a283331e3a3c6c3cc83cf1e311e668a78ebb0f6208c430180af075a5f9c3cc519985820b1c78c8f17075a538a8a7c14528da3c348a7888f001a08c43d8946d1e1a3c440db922323323c948fb86031b6e3c6c12e825b1e323c4c79594c728ca02147968f0f0c42186c8df52238c060b0412182c71e323c5478b83ad2909453e78e8333111f453c78a47b1b01a600c7924231805608c4225479d815e456c78b808724ed08c60a2832d28da3c3401480c50966132c26982491e523c947968f15038a47dc00992231d750516a368f0d00ba02bc0a284b3099e132c2698f291e463c9479681c5011247dc3d1883b1e4e113c78f8f2b0d42223a0a2c145232e1e1c0098ebb04623c543ce8f191e4e113c9a08f1e8f3b003497182bf0f3a49f2118c0131d7605148cb87870f6247bc057946904623c6405292e2846302bc1188070a8d34cfc118c00704610516a368f0d028a4f6e0e28f28828b51b478680ed028a004cc148ebaa5c751b4786805d015e00ac9ed82bf05820af478a8f1d1e2e070c04392e3244e47dcc0747af8f5e51a29edd46d1e1a02bc0768023001a031c95180c91d763c440b081b7028a48348cb800327b55fb68f48f14a4fb49f479652e3a4724b8ca3457a9866608c2a7ec3ad0c2a531cc055223a4463caaa36c0ff03514f669438ebaa63b008c00680c923ee031c2668f24a51b182c79552819d761db430fc6091e55187630f86270dd10bbe4128474815f00a46db82a505de1874796928d049202bc7868101020611ca057c2a50046003430e8f2d00520bbc94682490d22031c9408f2101da02bc03f8ebb30524bf6a7f8f28a5b3233c79440af854a00a4177928d0492180c9408f21015e1ecc41092191e514a5e79280e71e223aec0b0926ca51b0bbc8f48f1905565fb2940c2ef24fa1874796527d8056608230ec61d05dd466601180e72549187615693428327064c791414b8296466448a44738c3a5ea2177cf291e2a0abc78b82b71e5a193479182b51e3a0bbc1c68f0f0706008c93e8f25015e03b42af81930f8a20a423a847307d24fb47e4d8191e410bbe78a82a91e3200341528fc9056a3c7401180c7055e3c5c01482ef23553f260118f1524fa3c941578f1705523c6415a8f1d056e3cb405182a501da00346db8f2925024a341e6832d06263c441e7864b0b5e5dfc1a88fc91e194a3615b8f2d09a23c8c2698f2107d23ca41578f17056a3c7405780ed07060e34787855f03261f144148474a5030adc34a8f2ca4fb0adc796800d099a4a5a918c7470dba1942405c1bb250119f630582b704661f7441d880b0cf9481e15b853b0c2a51b23cec4bb098a3c944508f20828f05840db800500d9003e161923c801b481c7929803001a3aec00780131e41003678892071e4a47dc0a38f150f3a0214001800d1e1e07240e58f0d1e3a058494692fc8f3b3c449038f2523ee1e740a38f1503661e6479482b51e3a07340e592311e1a3c3c9ec926d1cae1e1a8fbc0db1e211e760078f210f3a004c75d447189be20dc41284708f3b49f40a38f15056a08bc78e923123ee1e7293ecf27001e3c840a38f150366113c7958f1f244600e479692771023021c04482b31e2d003e0a38f15001e3c340e68f1d056a481c7928f1101b649f475d84b70ee2185479692071e4a003c7868f1101b612dc0e48f0f010a06cc0a38f1500be073478e82b510de20d479485af24fa3aec26f848925021a7c058881101860304301869d0e72169c2ae855f1e4649dca3a80391e3d49f69038f25096e003c78681c91e1e02140d981471e2a017c78880db039a3c7415a9227244a49f4793400fabee003a93ec45d1e564b6478f400fa40e3c9478880db096e051c78a805f0366003c78e81cb1e1e021498e927d028e3c541548f19240e3c9478884b701b62274a7e531d828e5ffc78a400fa40e3c9478884b701b6051c78a82b52ffe003a903d31d1e32481ca7ed7f51d754c7679592071d763c440a38f1503660aa406c84551e421834bfd8f76a40f3cac903928781a63c42903d207028e3c540d9980d1e4218347bb82b51e3a48c4a7e91f7a3ee49b2918c1cd3055488e15b931ca40f3ca4261916bb01a3c82159c64d1e45051e7889401028e05847868f1b068a0934789803703923c3c04282511e32073478e82ab1e520acc79680d30366488ca958f1722b645ac30192871e41051e9a18147075b03647884147b04e06cc78d8255049a3aec7958f1300b65fc43c48f290fde051c78e82ab27fe3c8c788952b24623c5c3268f2c828f609c3d583ad036607340e594fd1e1a4f647909207028e3cb4c1193e0a9fb06cc0e681cb1e1a4f64a7e8f28b04f1e04bf89400a4630ab491857f180ea4d0a1d6d7e31e264d0c8a78ebb006e0cb406a806f0f021eac3ce8f1b068a3cac78683ad1e211e760e681cb1e221e7478657edafe23c72159d7ed1e560accc138f14b0573c34c14c1611e21609e15b81b31e22034c98e42b380b601ac0d9920705663c340e48f0f1e220214069926990de)) (q (ReplayFast.packedGroup 6 0x3478e97d5038608cc3184243afda090c79680131d76003415b82a524223c5c9ec922924061e041598f21098a1dc2159c0131d76609403842a5856e004c75d800d018a12cc15287711e4222842678f251e523c8c35097e50cfa07040e381e71e1e3c7478b838d27e6077c78942a580264f62121c0131d76003400782c31e4a031c8fb84b309a613447908f23243e207c41091ef0f164d2401b8f1304963c540098ebb002e00349a3926d065a08cec098f1082e30ab49134013afee5fac1218f2d00c6004c79280e7001a05c426580c71e26223c79586a3054a0eb4788860b03be08cc8ce923905061fb478b954f058e3c72121c06300263c94073800d02e2132c06383ad05a20b24bf5876682e3004c79280e71e22018c0068f2102e2090c79684cd018e0b3416482cf1e2a3c5c78e922924721fb4a95980a84873c840098f251e561a8cbf5845b2b9505c60738f2b00c6003430686091e2a3cb4166923c8027223c79586a71e22004c78681710fe220ec45c8f2882e33c4400b954f1e3a3c6c0b8923a80270aa41d68f2b1e2206dc0098f21096e449a118d35107ad07d625b92d683273cb42688f231e52022403091f7096607b40fa8f131e2e0a9cc088fa8828b3c6435383ad028a07b40fa8f130fc23c5a0a2c4cf1e463ca42698f2d075a005c1248107020a5002083c1c5038e606a082c05b01120ab4259957724ee4fb401883ef232502be0ba8152801f03a40074017828a3c84bfd8f2903263c5400b83ad2685005e00b8f0f0462090c196802903263c5416582491b6e041c082847305663c5c043860328da3c340e281451e420174057925e85674d849a8424383263c5411882cb28da3c340e281451e4214ec00b8f0f020e041405780ed005236dc46787b31042090c90a80870112004478b8f230886180c124864f069e1ba2121c1451e424c74159423183263c540a28f21004600341188243019247dc1d68f251e32003c15f82b39e5a187c3d842439e3a090c0a28f2101da51b47868231119e1ecc41087ad03263c540e2853b002e3c3c082805d015e00a490a980700223c5c22182c50c0620441248f2d06ae1c4439d8a08848708c40a28f2101da51b478688cf0f6620840c98f15038a14ec05782511e3210ec1d68011242908c60c98f1528da3c340e281451e4214ec057832d23d23c6478d83ad04aa093475d8f13006e01c43c5879d24ee208430194d0832708c478c81451e42090c796861503260514790946d1e1a03b415e82c11e2e3c7419987af119d064ea368f0d032622a43d84193828a3c841218f2d0c2a51b478681c50a7602bc0c9424390223c441188f1905864c74a368f0d038a0514790853b015e03b440d81611f7e097475d4231a8da3c340e281451e4214ec78894f11e55064e9a78f070885005e0c980171e5a08c478a946d1e1a06f404281451e4202bc0768023001a0b0c98e8243018e4a8c0748ebb1e223c940b084b71e36483419998148487005c796946d1e1a06f404281451e42017405784b309a21e8c7918f2910420aca0c9c0171e5a51b478681bd010a0514790805d015e3c641d682430f4620840c984d11e463ca4159c3e90a7610ea0c9cf19075a51b478681bd015e021402e82430f4621941188f1510120ccc78e832d0f32062c015801d0046003479481931ffe0514790946d1e1a14ec00b8f2d037a00ac6db87390e8616ac2d4855d0abe3c8c24386431e221cdc2d7849b1e49064e0a28f2128da3c3400b8f2d1e321e64404832d04623c541998f1d1e5214ec1d681bd015e021402e82430f4621943cd87bd01da064c39c85ab0abe0aca0c9c00d079a19341c181929fff0f34b31951a9013051479097fb1e320eb4a368f0d037a02140a28f21015e03b4afb92148f330eb400b8f2d04623c54a368f0d028a3c8416782c91e3a3c5c19997fb0f31005e1188f1528da3c340de81451e4202bc30a84c5002e3ffc78c83ad10120ccc8cc8f1c9fff005c0a28f2104623c54a368f0d057a0b0478b8f1d03ce0ccc9038f28802f051479082311e2a1854a368f0d002e0eb43d88f1911530cccc0b4017828a3c8426282311e2a1854a368f0d037a021402e80af0f421e8c8f78821101222a478c94fd28f63aec00b8007088604fc8f148a9a8da3c341188f151e36051479084c5037a02bc042805d0f4247bc30a825728fa3c4a404c1451e421314a368f0d037a02bc04282311e2a18548c547b1828a3c84a368f0d01da008c00680c923ee031c79284c91e5222a47914231828a3c84a368f0d01da008c014800d04621ec406491f7075a3c9478c82bf2526003c12484c91e5a3ca41968f231e56182445447b1848651b478681bd010a051479080af0f623cb478d825525011ec6042946d1e1a06f4057805d0462090c0589197028a3c840768029059a092419692d884870514c024231831651b40a2823110123c940c5824305961ec4a368f0d028a3c840768023001a13340638f11252e039c3c08ebb0f56058497e4809a3d23c640c5824305961ec4a368f0d037a02140a28f2100ba02bc25b87a10fde4ba479547b1828a51b498e82308f3351b47868085037a02bc02e87a110124b0a121c18b028a3c84a368f0d0046003411882cd263a090c25984b7018e3c9494b80e901ce3c443c08f191d761eac9108161065a3ffa121d46d028a) (q (ReplayFast.packedGroup 6 0x570c36f93ad0f3a31da3e2d3ad19291d0e42a8cf916a2208c6818cf70f8a321c3708743073a4dd23a1c6dd0dc2538431d8d130cce09dc3a1482399f21b7c9d68c870f8b1ec455c87c3072e2f4a3e1c6e111a91ec61cf8303027e50423d1c1230bd21b7c1cd87a317a61ec49d68399190d1ec667c8d030de61b848e788ab10925cb446a8ab88f471e8c1cd85e90dc21ec45f08bc309fe473c3ce8bed0b3e0e64ac28bb08f6320fc3d886e12e0629223d8c7a3107e1b84668879d1a565c0ca0e47a3873620fc37087a30c761ec45f08cf9080e5c0c29047b1ab86344cb998bd28f4720fc1cd87a317c2570c5e947a38f46580467c47a38bd24924455883f02461bcc37095c311aa2ae43d191710d9e21243fc86f30dbe04fcb9683391a060e7c9d68c868f471c4c38586e103fa0ca41928ed7024e156cb798ab8824717a43898c3d0f6249244568873107e1e8c62a8123163a0e6c5ce87c5185e570c3e147c58dc21b7c09a91f90652100cbde47c38e2630943d885e902462c7492488ab1092458c4568c3d0de61e7461784ff10aa20fc624859f283a1594a6691d509420e643e141238e261e8c62a85e90f6249244568855107e30f40918c2f2b8630943898c2f0f3a1f14b538c488f8b1c4c61e8c2f09fe1e743e2975e82471c4c2f486e10dbe048c201882282471c4c36f87a318aa17a43d8924911661de445688730dc2048c411d1f9026a2e741cb8c1b1037246c13b866f071e0e748b341238cc24cac3898427082e17d40fe876118b21f8413b812318351f8633093e9053a19bca1f4123821e09d40178123072e2e723d1c5e90f624924456883f0e2630f436e9593184a1e8c40d8c2e8f631c4c36e87b10fc2315440dc42522a520462c388098a5a11648fc47e18e261ec431d8c590daa1f823f8c6670ec24caa3f0c58713151ec63898c3d0bd21b7461791cf115a20fc3d18c252b26315431d87b118b11f16624846d2b6d1ec6a148c248f4713fc28c8403080e454c62a479d8dbe4eba3cdc39917611e66b9f817e8f27111c20045e98e1e17a460087991a7e1bcc370871d115a20fcb3b810b026a292468b45e98dbe1c3c3c985e88f331c3c69f97bf0e1e35d43cc8d170f3630042f4839b16fe1e74201840719c6026ca25479d907e1c3c69f919f1a2d1e6e387871318ba457c3878d750f32345c2f486df1a7e1bcc37088ad0f3635fc3ce916f080e4ebc671479d8c7613fc0fe832902164f9a3cdc70f1a7e345c27f879b1aea100c2038ce309de46a23cdc83f0a32345a3ccc70f0de61b7c37085e90f26300409a832903fa47e4201916f1afe58740878681242e196c8e996f103de1e8cbc982150fa65e923c9c397275a32c22f4c70f1a7e1b543c988ad107e1e644c5870f0bd235d43ce879b18020e6c4788b7e8bd31c3c6bf8d3f0f261e6c60088ad107e0e6c31d8b7f0bd2345c8cf8a49080e042c9de8ce28bd31c3c3cd8c010dbe34fc3898c5d1ab6140c379879311560bf43b9879d115a1fd48fc810b024204a418f815515ca17a409f90008f3b1c3c6ad8d3f0f261e6c60088ad107e1e6443984032a12345c3ce8d7f084a35d41cd863b0bea2dfc0fe82e92a221ebe1cb8cb08f3b1b544c5479b8e1e1e4c456883f0f361e723d1c6df1c111e7637097008f37356c0858135283a345a3ccc7350b12161c6718d17233e100c20394491ae91e4e38791611a7d1dc633082770cad1d9e23f93108e87195c1ca846d2c7519f6336942a8c631b9436e83548c3f018c22e977282e303640b845ab89720344246855f031e1f143e088290f2611bc004808e8b5316a48628287210116a6146828520f90eb639781b085b3072c0d4424381b64c62119c0512f25064e34e84d10cad051606997de820f025ca92410588f2004e32f933c801b128c3e9400580263aec0068f0d3052003478680131d7600143c387cb1e22005e0db8f32800b001406480132535003600b800d23ea054a002c00530223ca2002c1931e2e041c0828f2100d208cc0028f150552004c75d83ad00b600340a2922701123c8c26780c705923cb412186032fcd090e0028f15251a15220c9c1070466001478a82a900263aec1d6805b010e489c0a2c0131d760514792923502963c7c0828fc8829700e4bfc4145820a45aa083cf27020a3c8479484b92d19041608380ad0209041e0028f152ffe08cc15480131d760eb43b841058466001478a82a900263aec1d681050c065fec3b841058466001478a80131d763cac3068549117a3ca2002c005058a3c5c1668f2d04660eb479586a32fc61f84789400580ce00340028f2524263c8c08381051e41041e0028f2500ce003495241059e52001479280671e5608cc0098ebb001a031c2668f2d0c120ab4c0888c0800b019c11982d100263aec0068f2b018e04140a28f2110463cb40c984d104923ca4791832d020e600429d814b122a0014410878b2ff104160098ebb1e5608cc1d68017001a0b647908625099e3cb47948f23048a08fc0ac824302090b6611988230d223cb2159c28105b10a9615397f28487071478642339e323cacbf68233001a182c3068f2d1e420b0c9504233848601940338f0d1e2a08cc15288a913250a9612180131d76019c78a9287065a08d478982571e3508d611a803706b508ce78d8243079e004c75d80671e2a01949438f0d002e) (ReplayFast.packedGroup 6 0x43dc1978f6300a210f4220800907d20fb41f597f922123bec25182b324ba445c9fb82810d4218fc865820524a61be48b082ff29a50cbe19781df28f61f7441092390c2a0adc26280d123d6138c88b42b3a1ba097c06e86a505664972197c011065d138e05088390d42138c2208597222941fe1c680b5016e5e5c83f80f92fb53d6615b8f58a33304cc0909520a31b101c9a5518baaf21c7a8b5c5cb2b8618d4acd8898a2a71654a5547fd8ffa0cda8a7c5872389449e3ab9379119d43162e585d12d2942ce1688fd6870304fc1c05081a496458283ec58f295514be27f86f90e3a589445688ab116a20fc424886d1492467c29f84a10b6201040db815d022e036c3d4926487030e7c1818380825b04b4213852ea09b154c4db4fff860647027f4d4370e313f5e9f5871a9f931404a0e856502165a7a7e0d24f2f4d3efe37694bc9f53172c20395c32b3617b27c8c4f30aa616fa205c7610815110e791915b071d08be7f48ef28293032c019806f0f021eac40b808300b6071426194ff0a76478c00a8149045e110a7acc4c50c2a48727aac1bb037253827a4d0bb1e671a54ace4f318d1e4cf432c866122e53cbe279855a9e5b175421096569e57195c3288f2985921a721c4c67107113c9e2c2852a9a9f353c7978f309e4b412c7e581611dd13c8e16582489e4319c44674f1f8b96226278ed25d02fd2cde1cb8b369e370e7c59b4f19896e138278bc03f081a3e440474f158b921b1ca1386528eeb01843ba4f138c6218aa788d1b513413c3e17983de9e1b3044785c397197d3c1e09985292cbd227627f86f927cd1ace25b889c8d5f1acc3578736924f058c4934ebb8a124e326dbc75d2e4535ae38786990e8d353e0458f2f1f820a347eb4d3f86464f8a697c3732f3534ae387874a9a0717ac0399499082133e625f93e499c706b402681aa99a3016c15491e298bb199c9474c3d95062e9c6008beb2c7a2fda617c39707362ce459686cb16550a8632b82a109a251da612cd331b012dfe0ce93b927f206b255cc65f2995287e016827f05925452509c5e30ecd282631d91688eeb5f3c2628774831f00fc06693df031d23c637f95f12e4e4dfc464815d294d235633082770541233e26c86a8918321cc3fa94590bdd22f6be2962326d2510cb4448a98ec2199cae248a18d0e4c022fec5fd23c1226620385ec912310e402989bc85db0bb433392d08d931b2428d488f842a10e2432c66d054521765c68b7d09b22d22414c067059a57522d4c5a91eb23d241418f5490471cb41ec481b89da46323efccad072e2ff23e2cc9b072e2f9a3e1ccc1072e304a3d2c58b1a9d1e8e69785951aa91d0e6ab96d51ad517fe17983d68bd30c3cb5745a58ec60f6a205c2f107b10e2631a85cb11310abe15794e28447413482f4141883e42ca091c66b0bfd043e36f86e10bd20504087812304460e249d686e107365c345f6422382461b7c08793ad0bd2102c1118b6a881717a4370881b021d0e262cf85032e1d088e8e786e10287140cb8941238dc20504091970d17c1048e370810f0de61c744558123073a0e3c13b960e8247043c2f491630de61cfc337839b12362d7a087c141024617a40878c9506060e7c11181350285088e2c386f30dbe14b48fc844f239e459c455866f0ff2477c316410f8282048c2f486f30dbe180c1118389153604fc8b088ad116a1fd43db840b08061094654810f22de32b42b1c6810d11043e0fe86030dbe1bcc2f481230282088c1c48a9b027e458445687f5116a1edc2058427082e22ac3fc85870dc2043c296845d0ac60ca45d8456385fa0e6c19d9503165d102e8fc810b026a05940b38bb101a60bf4a09831f28220ad40ef8037264d043e11181410712048c54d813f22c222d43db810f021604d40908167176200bc035839b047e098c1748b2e87133c2c0a0426d8cc21942111c1230bd21c3c1cf87b1044609b445f859f0f860e5c5f6426d873e500c45f422382820dfc0c585e902460e7c18186f30c06473c45688ab10021fe41cc838911220cda0a0c1230bd21b8436f814104da158c9d6840b0b4a321c1cc8b51072e088c5e945a58ac61b7c2f4826d0dc2048c0a093ad08161b7432e959112d5102e65487b10815158e13681410bd21c4c37085a51aa6167c8e788bf0ac6284a2d2c5e9239e22ac424916304da043c37997590b4a140c2cf94cd23aa14f4337839d086a18b411f874322e6201a3a1c6dd0dc20e44a98865d0ca2066410f97930bf11696a98821d2c05158e68797151aa5102e56e88d5072e2fe2136c1411a6e1b848f097592dc9079e32e827d28861ae20a1c39717c105063799387024617a43798801107e1e8c3a1856306060e7c0f384ff0f62473ca0888bf22ce228c45581430282167c2e687f9066e0adc1cb8a4912d6102c08b87a50fbe1eec136818f0711079e09185e90ac61e8c3a188010dc22d7c41187c5024617a41cf83030de62b148e79411117e459c455813d0276131c2d287f9143e217419b83892456079c157826c904720fc28095090a36101c08593bd19a11f161cb88d517c1158e2f481230f461d0c42a883f0f8a158c5af8c951a561b7437082770ee256841ca4563907e1f142f486e109fe473c2b18b6b2e262cba2b1c83f2b8621542f486e1103613fc64f8c770b3e54242b1840308da5d7a3e2c6df0f8a)))) (q (q (ReplayFast.packedGroup 6 0x24d49bf80f4926b240c034806306e24e2c23349038302240c1b880f5a7165d0c07a4903883e109414c82e900ce018c00d8025120608a4132490385320ba400d80b3013a161c09a81b091ff060448687512696237a475c06700ca56c41ce829905ea0604034976b12051fde14c82f514a228ec52a89d7148d1d460c0829905ea241c1b8806700c618ec132821d11fd0dce1f1840c8303060414c82e9126a0dec033806304ca0dcc10e839b12e10dce14c82e906f6019c0318265003600949c78228830306040328063030d06061b98180830b087417a8751030a28cc3a8c6370c76290a0c2c2f5043a28da0c0c7f700d2018c23285550a9e06042018751030a1c74456883f06f60194031817f2cc2042c2908f83129d1fde14c80bf00ce018c00d80250aaa06043ab837b05ea0ba41329405259608a214cc29900ce018ca50429980ce018c133941306ce0a644cc80f500d2018c033826303fa23ac233890d0fee279c2128025282614744b0c6ef0afe19849ab47f780d2018c2338403282625c4033826303fa044cad387f7108a4e6a475c90d282625c49c589e70226569c3fb88452912280a14cc36700c6019c1319413284e4f3c9c580f50ec6061438e88ab0ff20a644a789d111d6260417e955323810a66a1384ed0036504c011938b026e02cc99d809d053216ec36a81850e3a22b43fa8873284e13b427987630036504c011938b026e07f4059806900ce4cec1ee85bb013a0a541ce86db0dae1bb4317897f132625844b295631499264e1cb95a71362044c952890292ff25fc4c795c713254f3e07a80b30046006c276942b026e4f3ca2cc09d267550ae034806308ce019c13180250dde10942bf942b0a39509ea099426a87f1d849dd437386e64e3aa13d427296e0dec9c597cd0ab550de3bc89a90d5150ae330919b26ae06029c5c54f2715509e033806304cd504e033806306e2099a9edc72f07bd24463b183de9207243448389112b1a240a194d3db0651504609a93910dce47e2843d049211616bc8435401827a071ca0a53ed8b1e3f229f5c16102ba36629c7c06500c64e3a9f3c35f29194e6e8cf8a02936b15e49cd49b1936248fc4da53e5896e10ea9efc55d090d4f6e3738530946718e451953d9880613541c44865813621929e7c06900ce018c234826309da0864ba340a1814201ba3a4c7550e914e3e093817ea71b06ec0eb538b8a8e03d2283c5071fe54e1e1849716a6ff04d48fc86e7064d415e032806320ad4de62ac855301e94d862e596a0a6bb13fca6a534b80ce01949c75347884a1ae29a1cab90dc64eba862c5cf21894c9e2e586350bd93c763738511130b09f41ca496780aa5aaa096c54f0259061637c86fb130904be1bd8f0e825b04bc1b9812d00c601940c2412d92ce1b9c1b99327025907de3288657059207da515d3cb1e3904b6096811d082e28aa993c30b12cd46ee334842b0b0a53ca2abc4250a9a46ec396872f0aad4c762c38532a3431b7436f854d2341440e0158023137a4b3421c4145a236440c261910320c644447fb81451dfd4b5eb3892d717d94c6639583dea4370e5c5945029ab3a0f32809c085243517a62f4838f033d311e37c8c46a007151c7f7c57f0a653eb68ae85309007111cbab43af875e400c25f9008875f130c25e9012837f06fc1d7838710061ef40c84a2ba2ba28aa510c6e90a231444287802e87fb0ff45104f359f6a3eb47f78f351fea06d42d54fbd827206dc7de81c5205148f691e8f2aa6131d542e046c9907e1b22980c77109a24dea091c5d502454bf633085e304ea194a97bd15b0ca54ba613b92b2a5c71444084520f810a483a96cc0d529664d0296bcc010b3e2f82962d6291ae94b0e3779308a54b0edc1c7511f80c6011c9c54f95823606a24a9d11f12a642a27c9c0051f260a147ca52a18bc2121432c529b9b26365431a8d8ca52f2e245c6863517054a4e2418572a51f06a40d8857d2f2d4a3601a80d302c601ba87fc087054e489a102d1192112443487f820521494a1e981803929b54a063ab949e8c671d4c319527d84ee201a43cc40710f22262934c6e10dca18aa091c2190245499623f8012a4bf1364356525388421ae23e7c46d2745081e3b287cf040d492e2688486a47b1a4c99e522b8412085c0174feb9fee3f142f58feaa4471b9418995c885630ad41589096a43b456c12482cd100d4866080981c8a7b140c2cf853ca42f0e7c921521597c60e5c64b520d994a0e5c5fa4c478df61bd46235207ae4a1c1c63751f79a6635b2798c5db1e6117f610e85fc924f06d4493407d86f601f28fac2b52f5147a62619218a3cf1bfcaf851e1810e4b128efc5472e7904b62a7812c98bb1d8462e51d3896e4c0a8e6c5852e2147161bb965c877b0d9c1de50238bb64bda2efc5df204546fea4d94c0a1d300cc874472789921c9a24ec65b09391f7638b87dc8fa319943e8475b8eb655c26b5c7551ad546d62bc935c8d73197435c4f3d81063cf28cec1c923cd43de189977ea1971bfcb964f63877e5af2417c0d526911f7637a93ce8fab0c44b1a47d18eb2578a271c6510cae134c4174441afb2099a1f6c05323990fae25f848b0b5e5474b9088ba865f014c01793e3045210744fe42b381ee5842102c1df28f6480c3c092390fda1f7444388210faa1f449158615056e13140fe822b03ea) (ReplayFast.packedGroup 6 0x292441f898686b30d6431c89bd0872042c46b81352e1234646a0877b14910d667ec863918063f6490a9709048a1c4ca2a83670df23c4c5d98c0907322c2417490c114760c4cbb08359073a03dc8a984d9277a2f1245fc713117d3c4e122871328aa0d9c1cb8cb9117f16543bf88bf0cde0e747895057824200ba827c121148541265d9839916113f661d894810c7251547da8d871aba1bd42c7877f0d4246927dac3b106ce573a482c307137a241407b83589f5b43dcb8e4f958776031a659c5950efd241648284389807300c1cb8cb29f0f0e5c65a4f83a80247c27b0c94f13013d6e1bd89109e93198413b891b2e923d227acc91b1e931a44349894f2ea2031a798c4850ca13c9e04d858903591dde09f859f0eed3c761748f118ec60f720d7c589035d3c1e3488693018d3c063489479099e4cf277bc6ef0b0e4f0277ac65f25853bce28194c286531354be142218a620ca4286850b0442083c0174ef181ae4d22773c70f0d1e1d3a76dc19512fd3b367668edb091a122c7ad4edba1e612447af4ecd9ec2441c24790f49bb70a9c84b4d6b82c206dc8a44ce9855a07445bfc1d323c9295609a89bc94a3072c0d5454b8b0e152c2e0499785e6265a523c3712cc1006e00d8f1c9487006c7d64a2180362882288c01b0a210fb600d83ec9477006c91544e38036138a51bc01b244528ce00d91989453006c7a4432f80360cba501c01b1e0d079e00d81e693fb006ca9049f180363c42450c01b1141041e00d810693db006c9094233803608ca4f3c01b27a1266e00d899a801f006c00749d180365e124d8c01b26d1266600d940a932f006c94e4993803642ea4c7c01b13f9260600d968292ff006cbe5497180365eea08ec01b023922f600d88bc92cb006ca92494f80364c1a49ec01b2ee524d600d97788863006c218490d80365dda483c01b2521241600d970a9207006cb3148ff80365992475c01b2885237e00d921091b7006c9a648d780364b32063c01b018d13a600d84e8805f006c017481f803645721abcf8b06ad1fde0c0937a8f2b172c38191f28ebf0d0c45b47518cda466a394c63b0951191e00d870f1ad642ea2b4c6cd113106be04d975f035e11b42b446338b1224122fec65b0d061d4c91845358036505c1e097cb07bd12a6b009586887f4c6c81183af99da3cc2157c6df261e5e2214cc2772c4e1dc2135c01b033a506c2429664845f14d4b9d422d803614444f8802e830b1ba40c0c01b228904ee2bb85c081eb006cb9840bf8cb618ca05ed3670dbe15dc11640bb86f60f5a059c65f22ee4eba034c6610e6d019e0cc8f9480cb106c793403d807a0a1c0f0808d0f2a09aa031c01b02625dea02cc75f2bb5009e07b815280475df40a9401b80360df401140258c6a27b2011c01b00464de44db402380361d7437580bd017652d401190b91b6e0f7c0128a29079a15f44a18b7f2a750096a1a801a8047006c2a98729003701a400d80f5004e0164219858903020094a6f82990046197c98540238166006c0c080f50046009409b837100ce019403195b111fe156c11140b380d2006c07a802700b256b421940598036060407a8023004a04dc1b8806700c60874132402580d203d414c80270036016412b80252a6210ca012c059004a01a414c85892a1a12a499040599f0e236c012806901ea0a64013801b06e226f49b98f8708661624a8688ff09524c2a012c29905d2009403487330dae1cc405991c90362003402c93c90cad0166059829905d201a439981b1001a1bc40c0806700ca018cad88059017e04ec9f588d68277374470e8333127902fe00d86f105320ba401286ed0452019c03182ae80d303d414c82f5030202fc034806700c6008c00d813b06e20f3c1b38257026e119426a81852cda1624300950d11d64f5c24f932100b208bc19982af9c2a36847178037204108be14c813b079e006c0c080f500460dc409b806300d2119417a81852cda543424f8589017e4f5c99080591c3a376ca7c8da680b301a4033806500c601646ff8ded1b9e37f46cd8df9011212f4069803502c606e48f182b51be106160318069053204ec232801b030203d40118371026e0ba405984ed28b104ee034806700ca018c48189350ea2237c233813b1fda3f2c7fb860d030a191c03480651fda019c7e58ff70c1a018c76680f50302156c2c193b51f6a191432183ab075e034c7ec81bb055d061614c8185148d04ee03480630532240c3a8846509aa17f417a80bf017a019c1178eff1dea3bdc774860d07c604ec4758f5927ce417434e8f008277018c0338ee900d23bdc14c82e9017a009409f8333027604f421f8ef31032207c3de91ef24523bc413f93c90706063476d422f80c61d4403380651e4a1d4448185fd00c601a449a88df08ca13540b087f711d604ec09f8065066608bc14c89030ea21bc417480b3003600941e99057292e418c01c83e30c1a10fc40c882129ee1e2c82790e927923d04a378943289d1fde14c806700ca56c49f3905d073a1fdc0c2906291d70a6417a82d11332263c4cb863b2a5d237e03280631f8a3b9c0b090488ea3240c14c82f503020b440348063121a241c3a888df0df6119426a88d291bf060446f93e719d223aa49ac1fd00ce018c13249038036060407a8023026e3e1c46dc29905d2060446bc8d70736236a07ac1811206)) (q (ReplayFast.packedGroup 6 0xc94132830b0491534ea3a8f2aa51f0eb494783dca9a3134cace4d43996a362c5748c610f62350a3bbc39f06061ddaa66c659059e546a800d3f12001532eae983b11f160d4aa63d403223553062c284aea97b094ca995017929e46ac800d2ef0cad3cee33095729e0b3c14305860d22093c1684f860921553bbe80b900109223cea775cf051dd6182477754b781ae49b2a5ac1930ca552ce164827ea3274b0c8c081930bc2464a961c1810ca50dd61ba875d07bd41d683a8f0902c24072782c60b1e090cce8778ff50666429a0c3c18707b5001601a803300090f661338f2307b135fe6a28d610b3e363269dc7631e1d19a633492c28f4b14ec88247438f4a34ec6bf859f0e851e96b6a87a50e854816062920490f318d42e588789f7f15f47df487b90f61c6aa55c6f90dea2faaa53cc19183a12a460b4569972e12a45ca451f8ad2147a8fec4d9119e5dd441586ad1e060ab40dd91fc835f5074a84810b035d528628095eca93719ac45e54998f121fbc16f447b88f615d2a4bcbd3231a2f0aa48cb17283a2c6aa46c121147552162019394a9030ab45bf42bf857e0922a3dcd210d89481e9e58a4b0355084e10e82128d671be4903453d8dfe14f2218c0d30d65084e2188212a6d71d749b552158eaa485290cc34b2431473628591cc9407148c50142a18542194a681c0371a05334606a8cd09caf03cc72b461f8096187a75dc57b1d7516ae06c9808848706ec12141c1838216aaa37ca4b2f820552a36c1cf09d1504602a8432a7cf02043cc5391a8224f9c9c846d1827e1b448e04377ad76119207ac377126a03d2a34cbd9072e3232a32c39907362eda90dd21b16020e645d5521b8736486a9e3c4e928ad4df62a39742823b1e642c4811c835f100c0d7513fa83a4df495c940ea20710d4aff46998e1e1d5cace941707be1a6417989708f330dec3cc45dd8bba111c20a850f227d364605a9102823b5ebc0bf809d279604bc39781aa81eb047401480f4844f362c31b8d90842704d4a0891f9044e084a14bc297278d4bfebe684592e8514360aa8a4b0a1a549a7a7c8b707b535266a186371a912056ab28ae8830f4bfc0e681868257086c09544118aaa3d3a00cc019102a1042633c1e718c218dc633464789ea191aa2fc2e91eb551662669028a8870bf460f543f982629fc5f38bb70f622e8aa1dc1e7186a18ec618542bab6a4512a13c6fb0dee317aa09c4552c85502e229840096ef5b9c5bb4d398c6e2b1a215c6f708551e8e3d1858f1a714fae1b8937f826a4dfc19393e7884e105c49a522daf1e48b29a6d34d07320e5c57d53d18262086c10593d082630c94195813112694f460318935064d41268dd9048a79f02dc05a80b9079a27c29e0c37b287510ae37c86fb18810d662158358976b2c2c1cc8bb48427084c40f53b586f628aa9d8d73516414e6e1cd8ebca71f517cba04a2b8b0e04a40d88a2b03554da69b48b0ca717358c2c58d46a70f2e9c1cd8b24a6f354245f9534d97260e6c589534b863e17aca5d51bb872e0e6c5984601900e4adc34a84868baf013c02981b087df09a41a0826286b3161c33491bb0c0204842eb41e786b21ae4a98821f043a1974b1185d52abe079c9a5863907de4d329a5d34b06b14d36585841907324d345da534b8d7254c410f821d0cba588c2ea955f2696079c586841907322edc9a6c3b112c90fbe1f7835883cf079c31c835907360e5c2ea865d2abe588c1f78b33117a28dc0cc95d087df19742ea86b90dda1c4c122949107de4d341b390f6a6e7044c18f41e786b21754aaf934b06b20e6c1cb8b35278a574c0cc81e6a6e30ba4488536987322eda9acc21f041a00ba9a6d3712c46087c017431f8e3a22b441f87f52b160c7a3e2c3b906a5175e2eb86ed0bf21b8c36e87c4a6974c3c1ac533b81020db4134530f86ce4c1e17a943f217657a2971d0511e860a1482949b191d626c42fc52cd8d0a51d2952d81f0d75053e1b483bb029e0d4a94ed40322294a463b0839d079e58e48b3522f9df63e640b1905ea457162c6bd522385ea50fa90ac71107961d2a909c417127948462bb8736a3e716548d251ef87625bea8f1c01d01390d668ae8358a333196c362515d86ce4e4a8a2d2c51aa5440e2be8197289943ce32d86810d7542ee1dd83b91a4142e637785090dd135de377881f13a1348627584f7018d2e1e9d888c2944b100c8cf49058ade1ccc37443c5907e570a1e1c3c3078a031a1abc30f06ae0e4245fd22f0a591f7e37a858f23491f161f685308a8b105c0174361886a04e42a243599e260d6431b863b06c235dc6a4945506ce36442ca87c5181628942978d208f8b0d6431b863b06c235246bb94551b220d9cad9839d0736556c5c347c38b2a14ba1b0c35906c218ec1b38713048a5c244828fb50f8a22fc3ef436186b218ec1b094551f6a1f0a82ec39719593f661b385fe86b33c4c1ac4f878aaa5d0a789c3670b4a24441608c038776261e27497cc911f120c2b7435986b235c431c8d6f06c22fe47da839719510d661ac8987137a04d468d94551b16223c65a83b126b24e1c6af488f911e0e645c04b0983364b8a1b0c71306c60c1c8818361048a5c724c3c359180a0d646a189871f0d062604081290a9e06224c3c30f130e59041c88d8b073a56ca4c3c18b033a5afc6af469b8d361a64063477b8b2a) (q (ReplayFast.packedGroup 6 0x2cf4b548a5e988350bc4674c3f98fa32d42548c8c8c8f191cbe44c3399061ca46394abfa71e2ac455f918d15d130c696496a895ef49d434183bf07822bc6690957c95c32daca0e8b5095bf2cfc8c68b4e95833d8c9f844ed89da45ea55ac54d23a12a4608f80c529a52a3e11e8241023d2a366a28a491a39088e1118cf2948f195c328869727e1287e30083f1256d285e8bd86ba93fb09fc8d586970e9d279e21389b4932b120434a86509197232c7c28edf02be3eca46bc55b222d208e450865286c706041b1802e8ffb0604798802e8f6f172c30c477b98c218e462f46d38df64632349ca17071d196632f950a8c4f095c05f45999e0616643bf45dd956a12a45604507af0e031a253c5db27ba45cc3154473af3206aa234c01f057d07eea33932c832719340c9823b03f51006288857087eb330c1cc8b9086eb06742be850f090a15d21b8c5e106c7287c0a84333806e3bc2195c7010e7e1ff446243278e3222d43db8166864b208c195432187ee1114795430d880211142238f2a8617524c69242bf84d20afc132426da2e618b2127c65f262252cc3284227993a0e645b3421d95ea2bc48c48aea842b087494d40f58c6a2bd2031c06306e203d4105c5a5077e0f044c3413198420e64591412f8d2a1d32095c635171103d6031875706e204c40959795025e03d410586e1132a543c0168226841717840168993049e1a54240826c8263018c3ab83710262082c10a93d11e1e0c2c127d367282e264c8d5824e8617291c3ab8f0f07b6089e3a291ab044e25c2127c695044f1204239421d844e18e431d8d86843749546b141278bba1d0a031c12706c6018a093c063025602041b891c5024e047208fc27f2969018e1b880630ec6047c2d283bb07724f1a08fc06306e2244417187630de2047c19993c6823f34ec48882e90ec6169448885832e9a4e940e581ad289e129c2e1406386e24e4c1b88063064e0c340988215137a086c49a979b0416047c8d59205043a4bc4185421da40a1b9422397572a661a4c0a8824b049e0f3480080b507e259a208fc37100c626f4a3783270dc250c4098821b126a08749bf811f0ab60f5c12582592f6e141c5469116823f1b943708447023d0c2e95092c32f2e5a2a08fc62f04960f5a031c135023e018ca5f81310436082c1b8830b03ce11a42ad847a8617018c09a94bf0ab60dc488b415188fa4c42031c371272604c410a820b00c60c94199830b06420dc40a8821b0de20f5c1ba83b30bc21c541fa946b0c4e197c48397d68c4f0f7c396872f0cae3cac1c680b92e3111ce2f08658864b04c410a820b00c60c2c0a8837107ae46ac90292f10bc24bbc329430b8262235c08f93eb02a20c84105821b06e21bc4a1e89fd0ab60c2c199862707ae1b7c1d98325133611cc328872d20e511ce2398f0700fe099a185c1310436082c08f830b08d315f4116430ba7d60dc4a1e86f10262086c1058321023e235c2ad89fd02a2085431383d7240a46ac185899b20020304bcb94cc86171b7c22384690802118403f830a8c4f111c1fa969688f7309488a432588d201fc19280c708921182234c2670c4e119a192c07f1e0e504a111c4071a49054609883210416086c378825905c60bcc125811f11ae088c0c0833302a2031c2228325136e119c23489e7001e1b4a192c131088a12049f58259021608741b8855b0eba50f4a1886df275a100422c847b07b60e7419285dd07562b7c3bd863515c11dee5798ac9142a2af223dc13104b20dc40a24333832a2bda111c13111ae092c12c821d042a0dc4a378333136e445c111929d08f64e942838a91151e18ec545447b8a1e15f40cb847b1b210cce9f583710ab650c436f83332f0e536a199c37102624fac2ad94310de6087408f93f3287a1d74a37824b0216359c6a593a51af617741998c330c6a319461f8c310ef63152619cc4118d2315c3bd8c329af71d0c1998c4318da31648c78c349a970dc409893eb0ab6086c10a820b05c650f417986331a96464a6b3c371026251bc12c83711a66531a6a5cdb70396513a699ceff20c605847fb4af7876a54b2570caed158e285455d4adf95ba18d456f45dd8bba208c31a95b52715208e3d18d670b16352a2eec32b0c6a4512195c7a31af50c963a183ab15962bdc55f8a1515c10c2e23e84fa82630dc49c98371064a1b84098807f29e252f41b8832b064a1b841858439026201e403f9431061a177413093eb10ca1984ab9829d034e456c78084fb045a156c4119116984b34cc61291f70b163542411d10d222a437435387428bbb52f4378837106560c9437086e5061610e4098911f00fe098441185dd1e460f5a2eec6e7088e5d5c2ee8d9110525d72411c371232a52f41309173064a10e4098807906160c3480b82491e460b3441192c2a02f0dc48ca86f106560c9437086e50616447c03f830d088e51e41ef83d70e5e5e5c80b81ad08fa4972a5ec371064a1b84098807f29e24fac1b8832502621bc419586e10dca0c2c21c911f297a465417182e904fe01fca1894b50e5a197c2ad94d50cb2460490283daa9ab3de41f8848109f61182a5ec447297904c61b8813105ea09a2098c37104d20dc421c82e3064a4fac09894d50dc250c422397570ab6119c2348415099a5012a78c9930dc23ccaa71c1812969537e32f94b4a9b70dd49d28db6a9ab) (ReplayFast.packedGroup 6 0xb4c1cd82fd12722e3c49d8b4b14d60b5646784d924be0ab478185b11f0616da169c873179a25e44ba8b111506304c92f88cf2eea0b4c16a828b1e0607443d0954d0cfd2afe17c8c91079a0a3c13586d304d6492445a886d115621246488abf07364abc570882b18ae2c52570ca6716422dc48658b64957f09ac92488b510da22ac42488b30ef23244b6d8abf17822e5453890cb177d2afe46e882b27622fcc8658be6930326044b246d3a49222ac42486d307362dac5318b1d21962d7a369d249115621245ce8a7917da432c5f0426b8b0e0674135813312ce26d2147c28f0f361b4c1cd8397165a2c9c94e8b348da71e6c7b1934d0da62bf4582858f23b11b4e1cc9465253a2eba147d249116a21b445987790f360a3c1cd8397147a16645938b351232497c41588cf2eea03642cd867723c90a3e92488ab22c64d347b18b0311661de4456882d28ca497c14792c923690be664883cd05f21b4c1bd83db07ae1cbca5e9249115a20fc179808106f60f343cc810b024a02740d6819d157e5b6c88d4abf957e0e6c5704abf97c22f4cae18bc28da72afc38b86d30dea191c2ad96db22a12afe0ce857d130d234e5e884a91781191ea4b839b0c8e2d443948b7a85f332441e68abf02b60dec1eb82d105f24a6c37a815b19220be41cd83971d962cbc6b588d2957f1b4c6c88c91079a492445987790bca4d343cd8f5b09aa584c55f91289eb74d347ad879a9f831a748aa4f5ba49222cc3bc85e520ca0e7c6b58abf229536461e687170ab535ae2f28c3f09b230d6593839b17512afe1cf873b0d5230fa4c3c391062e5b0a1e6c3cd28be160c1748f1112221ec4be692ff2e86117cba78e2b1d2636d46b58e068f634984a8b81aa879b0f343d88f1105e60b8c8c78195130d1ec61da83b3130d0f3664885830ec60f3416882e31b225f349d584d52a5e406c2f286d3276230d43d88abe9b2336444c343cd8ec6406c7888f5b0b065d0cbe684f508be463c0e583cd05963f0413154c78a12141a8c9d18f2326067a369c6d3234132461738ef719214f3e33393cf04ee5d22648d4c705e21d848cc97dd09ee19bc45094ab073a0ed48b491a1072e32042548c90a98f196c9c4866f29560e748b494bda5364682a55c2f51341511e2e49300a887197c34a95c09de71d840594b798a0214da4c0c27d13011efe31b863b2db2302a3b5c7571de9108e5bc8b1d16be3bcc5b541158dea1404a07941d2afe44fca84877301e204541f287bf0b9a1daa04cc0990846512a29bd2850a6e511a968c595105545f634097dc8d7f45f423342ff85fe510a27cc2f50d7e4b4439a84f91e2152861db89faa8f311b4a23546f8df24632a35c66f0ca127462ed89d0a84b196ca1253c185d24f02893c8b30ef2449a96ec6370c765b64ab0477b83ce1dea8f8c2ad23e1476e0318c130ac6303a323c39b1681061e1bd8763010215540c343af8e924c6c8118647076e0eba8d7c40723b546865ee84a917991b4e1cd86d2a3172f5c950918a8d172f9c5d191af14fd13e6345876309f225c23cdd7910f3510062be8400932b17844ca41518bc20542032c50b00c9155e8d08556823b0dec08e46d18e0e1b42501c1211405404e03192dc9017036c40541bd837a404a8a9c6ff22a528de1888a36831f06d40c7461f882e187aa18c2f50ec213cc8cc5417835a06c407c9796945315f433082eb23361b5451452758dbe5d7217cd6730e3622cc45a877910da4b349f58399128a25045d891fd17510b9e3ab85fd017e1a0c32d82e705f21aec4f683c124e94b369668bc893f709dc4fd5413876e26929f5caff09522c023a4c68f0e914f46330951111aa0bac04a8edb129e4c04372818103324eca283c583111e141a63bc39718ed4f1e92488ad0a3e0e5c643451f90e6147a8a7c97512f2056c8a794ab03162fac38d96bf116622d45fb877910da31748fe8c128f6331f43d88cd4a74b332c5248cd4986b492445588490dea463455f8c351a12432c67e4edb84ee0a641c997d309a23b6a9c5d24911661de4467916917620e7c5ce537fa50a57743ef5379873a4bae33797d28fc354441688277249222cc3bc86f517fa3f5c3f0867117f54b362548bd8a59311b49b2529b87364a6a46ec8dd11b229fc8fe8a78a5432f1c2038bd6a53b13643ef4b039606485c57e4ef78ec23bda94dcb4b09522d6a28fc4070a3d1b4e5928b4b0da62d6a92ad67528d548462e594a0a3ef120c8da4fb782be3eda29bc66f0a6d478e2ea865d0cae4b3440345f189fe17c28e8c66f22d1091e123835c99e70bd4679440b86ce102a8e2c587026606c28cac5872c99464e8f192eaa31f160ca265189a4ba1e628a2c7572655447e214841912c943761cd8b20a0e7046c0d55063833206aa80bc399175d40062c181ab0ec60edc9408195132e3374be64ff7877e13a27f4c39716593ece5ab950916e13e169bc8bd89ec72bfc1cc8ba88f371e6c5834f31855a03640dd91e49dff2f64a0e8bf29de30edc3ab865d0baa5984a7d83dc9dbf11b476f47fd8122025478387fc9dbf19bc9ce4d878ec648426bdc0b52d6d0a8613a82a09acf1be47f44d4b920e12c2679c66325a13376266874c904f11e406346978082209a34ac6970d2a031a618c707186131a644b9126852f013c14b4c659a22463466e4aa791da47f45534c57967e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ef437d8757177e4d742e59325231504f6416960110564dbc92f88cf2eea25342638f30821f0ba4a2f8f1125020e740878b95175229c47ff8bbe821f58045cb8bab14e63ffc5e7400b9922000438f88b30ef222b43ab800b27d615a496683990df6525c0878ba9076e4a04168942f1fad043eb00925f1756033e1689280801700040058bbd15fe0e645d48bbf2002042c44e400b9922000438f88ad2c022c045ec8b9707322eac940966105a20bcc1bd8bcf2a5e463c8008a73027e13540cc979903425bbc7774001800204f438f88ad10e6002c0678bcd072e043c64040cf801604f4067871f115a21cc08740cf99220f3409e80010016033c147871f116a21b44598779115a20b414082b710565dd492f936f119e0e5c26381bb055a03644e091e4856f32441e6813d0002002c3d780ce851f1c7c4568873072e3304087c66127a209dc17c81fd2e92253ca2385ee819f1c7c45a886d11661de4140897912ea3004609914f10565dd492f88cf1506131c674400b99220f3438f88ad000204f414091a100160e5c6408ccf10e60ba433093d104ee07f4ba485ef1182172408993010bba253c05d400b8e3e22d443688b30ef212a469389eb13de345c61c882b2eea497c46791fd05fa131ca0091f0800304f492488ad051e22ac8b18873066e002c09e8281249222b441688b30ef222d4436810f056e22ac8b186f50cea000414788490ff2062406782fd072e3bb44cf8a9305fe31ec6398cb3027e1654337833b0a8608ac21a862c85ff492445591630dea19d4ab586712b2a56340e38fd709ba0e948f240cf872e305a005c13d05024924456882d11661de445a886d021e0adc45591630dea19d4000828f10e62e5419b8ba9242e2efa000c82b2eea497c9b788cf0b1e166c06c82ad05ae47943f5800100162094067847526c90ade648813d249222b4087828f116a21b4455916310e616640c482b7066e0e5c92488ab10921fe437a82ff183e2a8464d95b3027e16541d383a50676150cb0991a3145e036c7bb42b7992249244568873021e04f414788ab22c60cdc5d192491156458c5db921717cd043e64883cd027a0a3c15b8647021e492445688731156458c19b410fa49222b443986f5021e07f410b820922de100c18c410f8cc2161c37782e91e760a7404a8275103e0c6420184170c3e17b401785c904c6456ca41810f0dd10c6640f85870dde1c5c298812103020c64374810f0e29191e92488ab22c622b4439905d066f19849e882770e520be62c382e927a209dc97493750532085c1048393062e266c0d08a42856f0f34648828f0b0e49244559163115a21cc37a813d05d22ff45e18661056e1f8413b92e903fa085c104916f0bde100c78a8a43073a58da15bcbfd173a492445587f90dea2ec49c5839f0606286c337833717f608ac2ed810f0c550a3e17c82b7249222b4439813d05d20f34147837b07ae0e748b4866f278207f42f785c926f50a3e92488ab22c60a04648864711a60a3c46e839d29c245a49fa858f0cde246c5818cda91bb4924455916311ea237466292eb2509237692488ad27a209dc14c81fd072611b4460819d26be044c555428fa49222ac8b186f50cea22d443688b30ef222b4416960109b20a3c3ef801b13a9234e92488ab22c61bd464888d3073a490c67e918d19a9234e6489249115a20fc4698ccb1562044c9d248d3a49222ac8b188ad2c021b4e13b97d3072619bc0ce92851a11191e92488ab22c622b443986470cc24f4413b86d30e5307f41ce8f150bdd1b4e92488ad10e61bd433093d104ee5f4c0fe9749072655340ca8f0718c9191e66f96011a250be615b813d05d232441e6864706f60f5c1ce82f9249222ac8b19243192217941cb8c33187d19fe45a886d11661de4456882d26de47f2323c28105f2492445a886d11561fe44598779115a20b437a85e50b320e5c61f94a705fa3bb41478c7115260de4619428f8e52497c9b788cf10565dd41478aa685f34f1c63b42b7a49222ac8b188ad10aa21cc37a813d050232441e692cd05f2525c15b93d104ee19840fe974922de55342f792a10b921b3478a891b0a6e0e7478388d3032e0e4a17cc3cd192204f4174837b07be0f5c397839d22d219bc97e94e1259a4924455916327ea462c9f4935119c6100496b42b7a59a1bd4a4b82b7177a0b4e3e18bbe856f492445591630dea19d445a886d11661de4456882d0e52497c46e936f271620acbba894d051f0ab42cd8b7e827b32441e682f9073a0a3c9c396e30df61c6c45688b3115622d43bc87f910da52f49da82d307360bf4b428939171e24ec5a58a6b0672233c26c925f027a3c0c15b8b7f0b6d0a3e17c839d19220f3492494e122d222cc45a84c70ef221b432393b5051e54fc369858f0b364b5c1cd8a6116e22cfc49589290cee497c5bf97748c8f0be41ce94e119220f34323867f003628f41cd86f5157e163c56f4a3da5ae538200dc19d0afa4eb4671801a8cff056c33f839b249222d443688b30ef21bd42f28abf072e28f461f8b27123247f255fcb51231a2d02323c39d29c21bd464886470b1e2afc5818adf0736234a581c19d0afa5d2cb614abf8cfe0e6c1cb8b2709522ca233fd3eb259a3d8c1cc872917550be617c85870cfe04a48c491948cff32441e68abf270e1bec38d88ad116622d43bc886d2dc6) (ReplayFast.packedGroup 6 0xe4447f86e72a2a11f48c084150f2501ee04982f3085d019e088800100ce024c179807b085d019e19a81150222019c15b871f11661de4456883f11560dec00092fb03fe19bc783831905fe0f5c1ce9169270e2dd45c5921116b50bfe337865f05a24604007958908f25f5c2018fb280cf1c7c4598779115a20fc1bd800125f6197c2c4839b2aa20bfc04991b305e601ec0d8806707ae03ac085812526a2135477f97c325850bfe1cd871f115a20fc97d865f03fe19bc78382ff07ae0e744a795e122d21334b9b94852fad0bfe337865f05a246040078fd708f25f5c2018f8482230454000858902220ed40ca8986822300042c481150cbe044405b8093236654340cc96ef1a95044638f88ad107e000408a92fb03fe3c1c08882ff16ea2c445ad969914d50bfe00082b7022a07fc78381110cde0cd438f88ab25f60bfc8b28405a55e108a0ffc65f27ba194413d882682230adc19a839b2aa2000408a92fb0b1212b41cd871f11661de44568855107e21ccb718bf7181e2a0cb9b8c1312f225d49938a4d283a3f240888405051607fc08685910b1a1ab47eb84dd0ce647fa256c65f095a0e744a7916908f251aa256c65f079a16a498886511e5609f426684ad2fae105408345a988fa11e44cb80c704f63d8404b96e100a616a218ccb1105ff2c2c5838b0d122e244c17f8afa83072cbc59a89191626247459c82ff1665045615b83350002197c2c4811503060dec44d83190b921b5c2f185db261659fc791871b115a21cc2f780812e710c6690283ad0631060e000865f056e174c0c191ac8ba7162418c847f0ece4d442b943ad8cbe11fc55c86931e0e3caa08ac001079a045405a809305e602ec1d64183856e0cd42ed967f0e3622b400085890ba61b8c23f8ee52eca066c1d680970301045600083cd056e0cd42c4811506f60f5c0c186e30bb64ebcb3f85dd0e35060e1bd82b700020c6432f858908fe2ae49d787670d2615cca3388df001e12b4beb81a10305045615b83350002185408a86930633162438f88ad107e215418c871f115a215441f85890bda0e6432345ed976217b45dd46938b1211fc0cb85728c2b162437185db275e59fc38e85dd915a174e2e9861516222c3457d8afd14362c2a2e9c855107e0c661cd8318822b00041e683ad0e560adc19a85890ad2174c0d596c3021600a48fd80fb049e0adc379871b116a21b44568855107e22ac00085890d260e6c2ee839729220214597891916522ce459682fd02291a4e42a883f0c2a191e5838b1116024fb4582461590aa20fc1cc922d0f3617b65d593ed175d174e32f85d308f25f5c32884031e0e17b41cd839728ba2cca2f6d45d1769174e38f88ad0316197c063923d08da11fc2e985dd88fe11b442a839b072e2cbc59c93a31659174e42a922d0f364e8c80b8b048ad3197c3939311049e194413c84cd1e0e1a721d6c589075a11d60d680f92dde512c0cf43cd8b124b3c1ee966b07b609741bd8e2b1c863a2c6da81b9006e01b481081631c0e379cbcc833781ee5b0a19ad42900010c661cb8b2d165e2ce49f68b288607517cbd39572856f56b4000413d8cc206c414a86570ca61344bc4410f9562044c66540cf8cc251a4693930104ee1b4c005d749129d000600080cf02e200043ab80cf05d20b54005810f25021c7c456813d0df620fc1cb8c71056e2a4a16ac37b07bd0adeb4c811318ea0c7c0fe8a28821f033c000810f02e319848a2410f9922000400580cf05d24a0438f88ad11661de445587f92c02043c1cd88b510da04f437d82fd1dda0adc1cb8c87134605c215bc5e5072e30fa09ec5e5072e529a087c2e928be3c44940839d072e043c60c8a9505fa470464140cf8002324438f800b073622ac42480cf162a1bec17e813d16820adc9da85d3076e09ac62b42b787362cec1cb8b272d3a2d142e5935d167904f658a82fd0df62d1c38f88ab10921fe409e8b3b276a297c59e91c1027e0e7419d8f110e920b4417982e3168a3f5ca638615167e140c2a0413d872e2c9cb308b3d06f6552452f40cf9922000438f800b073622ac42488b30ef21d5c09e93b5056e033c16a83b704d60c0c6208d2b08450c0e5338b7b16e25aa45b242d585fa1c7c1cd88ab0ff222cc3bc87571d7a0b541ce839714ba470459542d598821e6a067cb21163a033c1cb8b12856f3244000800b021e04f638f88ad2c020e6c45a886d11661de44558b57162e248c49282fd027a2d440b8c82b24be233cbba833723f904f6b00839b072e2ca41db80bd0e922d3c5aa8b4d2985002e000800b228a1984000800b0e3e22ac42493b5027a2e54538810f17863d8c1db826b17825aa45df413d8002002c8a28757027a0edc9b386e10d25033e067925e827b3244000871f1156212445a886d00164ed48a2813d056e20cc3fc88b30ef20c6437d817106063bb419a8b0705aa296219bc4c72802520219ac00119221c7c09e831911661de445587f9109222d4436800b228a20cc9da82b7073205c63ab8bb114de2504415925f119e5dd426382d103a205c41ee8bad073a04fc36897ef06690c6657d839917250ade5868bfd14fe2e8c1cc8bb7076e09ac147cbf32d522f9a09ec0010016043e3ab901a8017000400582e925020004648871f115a22cc3bc88ab0ff2002c08785690df6525c96688b510da0a0409e8ba90606)) (q (ReplayFast.packedGroup 6 0xe7417c410f8e3a22d443688ab10921fe445687f505fa012417c8aa11982326c2cc95b3196616548d8813f21020ae41d385b10a0a150c19d80db269e4f32024c6612656161c174839d07a25a14115826704c201240fe82092b4e207c30f9620819f1c74456883f0c76033c5e48bd92b862f9a067c71d1156458c456883f10e60c342ed80cf021e101caa3410f8e3a22b441f863b1562043c9a540cf8c76033c68943198cc245149c18c0b061b18ec38b85e519ce319ca4988150df60a3e08991ae84f300042f28125022a18ec17482d527820dec04081890e5e1d5c0fe83d704ce4f9cba0839d0456042c38e88ad107e09e45e4976f17b109e638e88ab0ff25a1418f943a824b000431b863b024a0b9c3b0865b05ea4e248cc866f0d0e158c69094ab04d70e741da9167197a0e5c8ed4125824a000431d87bf27065d0438e88ab10920a3c13c8a7f17fa2c345d18c1317ce0e64ad996a9176e0e741358bf284f318ec13c953f27350a3e000863b022a1efc9c18150824b0454000863b276a1efc0928151ae821c74456883f02a22f245ec8b0d080e51947c285b50a41054631d97410e3a22b441f87f510e60e6c1b28b2116ae101ca298150824b0dec34c4115ab5a04541478124858f17acad3428f8136197cab9826d083e5d7c9de847d291909b604d865f2ae61624bd34125a852000408a863b024a5d0438e88ab109209b475d827914fe2ff41478ba284f35d0438e88ab10925b5c1cd8ae084db18ecba0871d1156458c45688550bca4b742ed865f04da2f645fe8b0d18260e645db92fb16f22fca136c63b2e821c74456883f0fea437431d839b02a22d5c0898a66824b162432f8757270246b48a283350e950456092961f08860452092d7050002049431d97410e3a22b441f87f50bca5b3c2c493e7021609b40a88bd914922f9a136d43b1492310a0a8c63b2b4e0e6c2f5852116ad049632f914506f6054208ac589013606b433682e9022a0492127c58901361d5ca879661078245e41ef811b08ee25fa088c5db0221064e0cc907282371624a8681ad02365e5a0c1c65f08f21334beb41518cbe16243ab9661259e0f6c1ef91ad22ee0b041e0833502a20f34014811b049e11e44cc41518cbe1d5c8d691b32886236a033c7d907b500060008067083e019c0008151277a04840c9975f08fa00bc13a831882a3019c00091df0002019c0c984af02a2060c32f962f01762604285841b03f311f418641f7888e0c820c9c1332dc1060e0338001083e060c0008589032606ac0c584af00ce14c44da86df245a07dc33784a683ef459461792d683070004033841f000216240c981ab03165b8425780670dde1c7c455884922c622b442a898b0cbe290c23a8531136a178c06184fd2d9e3cac236818303ee0e6c21183970a6e2cb20fbcc4725ae1a2cab5856b17e1060e0c18c3c83270004033841f00020dc40338133024200bc32f81930bbe06040948a4b095e1bbc2c4871f11661de44c5815103ee1b7c284922d03f2073c0d084b109aa09b425341f98b121bbc4c5865f0bb206b48d988db0ad257ba0fbc00106e2019c0998121005e197c0c985df030204a452584af0dde162438f88b30ef2262c0a8852b1d7648b40fb81cf034212c426a845303f209b633791650d521d0a0fcc26d27b907de32f8589033e241caf788da832700041b880670266048401781810dde1624967898b02a212bc0fb8523245a14940c980c101863f020c9c4af0002019c3778589259e262c090813303020dc401781f70a1248b4373871f115a21cc32f85d9035a46cc2b484ab08f2031c13c92c30cde064c8b281fd0e86553419241f78e2e1c5438f88ab0cbe07dca04847f258648b4337916525ae0e6c202418387360e5c0c1415180ce12bc0008589073a16340fc82c71d760ed42ed8111017246cc83f818b02a20cf43379169270e30f417e9415073657ea163c1f9073a12bc03386ef00021624902889b058e28cc4c583ad245a538496b839b072e4abc59742c78b12294420f847483f3019c25780010b121c5c38a81f90cbe58bc1d982c72dc206ac9a8819929c50b1e377812102660604a6f827d0716081640f818483f31c5c257871500ce1bbc0008589240a197c4c5837125be4bc422593430b2245cc8d5935120160b1c0f781ab035a148c0fc849f04091646377833d0dc61b949b681850242382223ac58908ea06aa2c6c0672d9e0002257c0670ed6000203dc07f00f512b61cb8b3288eb1764a7644438b1210be336875727024d9c8bc809b277a06b407c9567079b4ebcbcb42d585d20b5217fc0f92ddd019e03382ff00020f3432f83c1132e0bcc3ab91ad28850f36033875700020b5432f800100ce0bfc3ab91ad066b0edc1e083350126510c4b843358b1211d4a8642ff80ce00043ab83cc80cf0004033809b0b1206b417f935106330ba4a2242ff8002019c04d85890cda049215bcedb25d10496174957307ae0decbd34115a6a25112088cf0703fd041e09296e080cf0454000865f0b12179403386e50dae46b42f185db088602ec1e8930b020e04442eb82288223020412f41078cbe162436b80bb261646b41e885e304c2552cbd340bb8bc61784083896501760154a8640bb8bc61784372865f0b120e3c083864f095d019e08a833500021624088806701860ed40ca80bb19c6) (q (ReplayFast.packedGroup 6 0x51c2ad82051efa03f407c945511a211ec0f39116840b51541b394bf028e156c095820505d2094ca65911703ce0eba102c367297e051c2ad8f991cf604ac116820507ae52fc1b3855b07760c8403f83b9018e15f41b3855b111e0c8688a940325ae044c67b8d0d1a02345a116c367297e051c2ad8e7b025601e411e911703ce1efc1d88349069e4a5423d8511161206120a3d455025601e41b381470e265c2419085db1aed051e377812b297e0d9c2c38147045a0ba417a82532996081419383530776265c8fb83d2864f0964085806b02723e2c0138505035a030c92e9181083e1ffc22b8357184a500c09387dd064d0d5e853908b223a440485890f8845b0d9c095807f0b0e051c09083570dde081413083d70776009c4d683b9018e08b420b8a3a845b0d5c1b3812b297e161c377820504c207f40a383d72996042c2cc86f3045a0d9c1d781e70e36446c45692d7118241221abc3670256161c0a386ef00f208f440f87bf06920d3c0908184828f1bbc03c8145047a08142d44145903e290c22e852c82575154a5f836702561c4c1228fb52f1a0c8417482f505c6099413f83cd04520d5c00e84af2c3a5c7439a85852a6649a42248ced260904aea5f8367065a04ac0a2855b1df60d5c21483bb004e051a214c35307b63e2c07b872f2d850d5e2ad8efb1f3200d482f922f0f2601b20a2c14502560d9c3778205299610a41ab83bb132e0f4c241975c87a70f4c77a858c86af0d9ca6582f305ea0ba41a986311f16009c06191810266161c0d6809d04ca4fcc9ee412b828a0bd417494bf06ce092c1ab810b088a156c88b908903ce1ca40958203094d11161ab8145047a142cae983b1032a1112285c6ef06ae051411e82e922e604cc090881f0a160d241a781848a1704cc09082f506ce1114061825f23021cb4961444582660c642948121005e0b8c1798367132e009c22297ad140627b42324357828a092c17494bf06ce0d5c2ad91172112079c91794ad14d10d5e11e83670a16574c1d883570dbe06648fc85250a89142e0a2842985d20bcc1b38587035606c42ec86110a6105161b3814504cd081636f850a828b1efc1d894bf06ce0cb494a81450ab63bec0a3cff3028e417a0a2c7bf069e0d2411e86ef040a1efc1b392ef08520ec494a839d297e3afc2c381ab0bb220248fc852d04d2113c0fe821d03ce0512102c133024208123dfc36707ad1ebe84f84c3214d1e4e0db81b51fe63e2c81b474983ce45a2394cd731b0a36345468d451b124a2c41e46d3ab9a2bd20a3c14724a11b462668f2a8d5b1974ba646999a4217b2214c76105ea0ee41dd947a878f1bb438886b92a62175432e84290842083445e8a37144205343748a1f078e27f208fca8f0f8a047a2a1c6ed0d7254c42ea865d0852108410688bd0d32150c389824521ed1a660cc95d28a872a3c548811f0a220ee417192b10a860d4a349c4030d711a2e2ea8ab88c8f165430fc5b1144e560230ac2290a3a586a1d6c713075917b632d88a10d75177ea0392568bb345b42ec45dda99219f4201846d1ef5108e20f94c92ebe1354211413dad9e04f22e9c6e7062222fc18c45b58bc206640c08a3b012a23522cdc635149a19c44eb8a4510e221cc15a9163112e560435486ab0b3626a2095c12b171916a6296845d0a61166629286ef202609822c6c5870dde0ba4179858d0bb25e5c07c85252ccd16462c3813312ce47e22c6c2e905e6513c985456b88f25f5a2b4c525082e2602292c133084e47e220bc481082e5b42116c5250b0e51541dd9523033606041dc91b509061214063802f047a1bbc2c3898b00c63c3c03f872d0459150e7c5857087470e841d189a884bf0eec1ed41f98cbe07e2116d4b5045a097a292c13313cd14862c58bf28a171b8c3738fac8a0b3e2c1bf44f18a064c8a216c065127a10b40998532895f0914389801d00f2109cb8e82650dce586a253cc110c6a30321d7c3af161e0e645dc43af87362cda0a7c081048a5e340a782f3075d11de5c391e688eb0c3c9ba44478e260914500442388da594a20dc72f07b50ebe2ed83ae880b0914af343d19f1e29e44158a70879b014c11443af8e260914783862a845b587411643adabce03dcb8e43719e0e4f721b2c65b10450a8613a80ce827b19842c381292c9e283c46684270dc6207c09e82a0866b02548e2432591422bc2190c029062208f4b8e4319a426263a186c65f08fa1054beb43038cbe106c23e97d685ff162404b956e85f3026c2c493bd05fe06b2147c589012e55b213cc22903de4b9a135c199072908b60f7822882a311f401741258412085c8278a3a822b018c000410f8ec2199420f94ee819f15f4ba5822c809313c48eb4001809250c4024810f000218ec08a945f05d23c442c1866112c20c0c04880cf271e1d8c9c081251e02253ca1f8397191a2a84aa48c9a824b18ec38b85e519ce302ca49828f1029043e0249431022a033c02480010ec6406c31d8150819f00042f280491f0e045431d9743075e151c6a48c0b2926552440a4049800218dc31d812500920b9cbee93cf0cde1a04450826b1349012613c8001024a045431d83192e821c744559163019e01245fe8ba318262f9cad99217073a0be45db40498c765d0438e88ab0ff222b43fa8637021e316482e804905f1043eba08397021e31b46218c1f2b66) (ReplayFast.packedGroup 6 0xaac153909b212e11c441c8837244a209432690a107d2123448a8cf908de14ec815855d1f960e348ce447181ce428c06484df091a2012144c2b301ce428c25c80c900660f4c3c8883909be1234850864d0512425a1e9c06b016a19ca159c0e7214612e406482b321420fa42468470856742ac159909901ca3ba4825806101ce428c05a880907a622e441c8673a46a4c342d3c15b0ffe3c921e9c2b32132412c0dd80e51dd2039c85184b9019202e4339867707a64274411883910be137c2d384890aba51d2411c0b5244a48d48f4930d1f96056c3ffc1630ffd202682590ab0106039c851880b0d4242a2159c08300c2039c85182ad0d4a202c82540ab8d4e42a203fc0e101be099a001d0a7000601fc85080ab1e96038415940aba14e000c03f90a101563ba407282b3a1320ab41538809215502ae05580c920960acc7c68163102b48dc98642b381ce428c25c80c905661e2c41d8814856701ac05a8823261901fe07390a3097202d403f8839106e48d43c782b3213203840728f4b20963ba424694f5261a3e34411c15b004e3c92159c0e721460aac84d82b31e964be484e90e908a23ba2159c0df1dd2412c03a928d02b63c941598f8c80ff039c85180c909be12347a580e110464262001c0e72146429c25c807f1e96037c070909910463ba402d904b01ce428c25c80c9106a000c907815b1e4a209e7c5902a8007016c41c8835246a090c001806e80ff01fc82548239b0642a203fc08301ce428c85384b9104601fc121482381ce428c0648835102b137c248909d089e429203fc05b00fe3ba2406c1731f952026326909681cf039c0748266900b193485047ff804e3e323f0c1bb214d1f766f3873681671d5c059442180c62f52150c66105464b4c04a82a082475694210849902451086210975e8443161c09a82208f4b3cb48f186b88e5b0bc445497dd099a253c07192e885c31f743d28cbb05c21d8439683b50766199c178947a8e5b1f744d282e19b1e1f843ee87ff05c23c446bc87a5197609c4a228cef09b20e4c0ce8d65018a02dc27d838f0dca1b9c031928107ae0f746c9872d0e5e163c14f81a129a614c47d2837b283e348a3ffc7e10f4a32ec3ee87ff0fc21e9465d87dd0eae27ea3ffc66126ea09dc37294b48fd7241c33e47e18f4a32ec1db83b30fba198413b94b50dca16d41ca47a5872e1e923eecb8907361e92356c6ed0d591f66bcf97b48f7f0d9c4e547a580c63032361d11d0f4a3fe2327c2cd22b652d2318c7050dfa31ba2f6c59524f6479a2d2c3e5091e33e4406808e899f14a4b7744a794f62a0c1c48a7e89032ff431a8bf8880b29ec53e863514fd0f1e1a0915a8753129c603427d8dee4d8496a4265a7c200b4c1041ff81a623920a6c6a109c1047e06980d71f71041e635800118c102eebac865d0baa0d9c03180452a6222f410283c7261e0834189814d080a047a03bc00f0b85012e0318204808b0ec41b385a5009651547da91ef00c64f1413d827d0762011432f8205020e02ec4b28651045a0c32022d5d303325514a2a94bf23de012c1b38fb500c64f1413d827d2a520ec41c183db1fb20f5c396872f05a2011403b87dd21e2446c3a192d71fae0e6c2f64077870652fc1d893c52ba654a413e827b23de3ed4a2a8367009655140cc8fd907ae0f6c396872f008a309488d404583ce011411686510c62092c03b404583ce018c0ff86b919ca3b349fb954b008a00841328465304201de612807683ff079c3e981b100aa3094887910b1eca12344d88ce480ef0cb4877911d211641840dc82b90752201491a923929ce429c1298efd006e5cba025c36707620f5cae98199278a09f40ca8997090200bc267827b05e627b432687bf0c9e07fc3ec872f2a6201dc028804b0d8606c203bc063040a01dc23247d98f7e1cbc9e2827d2a52574c0cc899b0bae1f1635c849a8f7f0d9c1d883da8f2702fc861473b8266207a257c761095d1ca69ce8ced2b1d1a1e37687572a011a1633787488c83140c2cf9322874718dcab586710d5228241d196488c230df49c945ed8e762da2123c6e70dbe091a2a2c545244516a6002806e8b333c6c591458da7e61af22a2c6b92a62083402b84c9019e51d21a9c4c306a5150e0308089097a489a29bc2a929cd142e0d881ad01f23df217fc1e7022902fe05f866509de0bfc796849a85b3309408a821b843650ac6a340bf817e126c029804f0a1607bc13d82d88a5b4a9423242d98cb61d840d493c9032a27c469086850d75052627585ec817f1bb42f281ef0d72175420c88eb01da488c92784f709d6113422c845b0a160e0c13d911f0332348498b83c303660b640d680fb2e961cbc29680bf0d6a4e7205fc69f017e509438a95130e2e14dc320913b1ee63c248a890bd203a41d40a44537910622043de818d204e40f48238faf1dba0c9a285c7610a1514b632d864d142d142e0f7827f27e61a1c257c65b0d79126e0f78063045111ee3ab94a0888b4ecc37287708853165427f88f0882f080c0318ba487a712448c281f486af22b4455885522c614da1a9c0d505523fea1a7c4b5091622ea1a4c0dd05b64a24140848924b90c9e3d588170a76130cbd594fe843750ac10d432189365d12116c4cd0d3908160a3836728aa4c1c1b397590a85051e09581470772300a0a3c3670b4a04aea5f83670256)))) (q (q (ReplayFast.packedGroup 6 0x5bc8258ee91f96098484f844f213a429c01e92670f0e1f2c06d85af03b509860f0904b02de3f2c0bc8ee9214623e421842079dd200f496341e1a14601fc01e904b03c23ba422b909f00c63df407b8fcb040e429a00cc0db007a076c0a687cd1e9620ec00c84de840f036c2d783270f8e076a0f0c03d03c24274035904b26263d2c0d0902b036a081a0f0d04b04c23f2c03181e084c3117477480db007a25ea103c03d22923ba203fd0a5040e428c28a803d1c9214a42918527213a153c2a68291091201fc7748457213e42a41ac82b103ea3c1407a82930d5e0982149c515040e428c2918529213a0a44244807f1dd2115c854909f0a9e0ac40fa803d0a9a0d6407a866523a65b1c3a982bb05250ac61f18819244a1f9c41c951920f2096484c80dd0d4e3c6207ac0f5295e2baa07ac63701e901fe01e8e4901ae00e493387830f161f9c41d8373081a104c84f83e107ca42848548f7900fe17ac8559079265e18841f64291852214a484e8207214600f4001854f15522b1424884d91e962b2c026915701390a4610390a3007a153c2a6829115661be438e88ad0fea00f42a6854f156614a484e810b2152018c0f38a710d722a1c1638aac852314a484e8291213e0f8c25b80610a9a153c01e800309223d2c026809d20960684090902b010a06d415e8ee900320ac4854949b01e609647e59079149617ac0f38aea857b06d401e9148852315342a78529213a145401e84571dd242a406b803924ce1e0c3c587e710760a44248848b1e96428467681a106fd0a4601e8ab3082601fc31b863b21562abc3408ab0840f081c852427fa13e1154774420784fe427414890a107ca081c28a803d08be153c2a68ee92152340c83c82bd0d7242a485085fd20463394133848f052e3d2a15ed1b505250a4613f8207007a000c26484fb214a153c229854d273242a484f829122f6541411c82bb8a0a23e47e54291a14a117c774803d0a2a09fc84e8207000613248548453213e0f8c681907909f64e642a785270a460ffc01684850526018c24e82910c290a4e01e9403214d09fe29490a4840f12248258207214908e65648d391599081e28a845f0a523ba484e80d3007200f4229806f213e1e0c3f38372807b00f482541e59dd2078e22f90a483c303dc267418f832242720c6c0d10fca023a0a9c457214900f60ad803d1dd2054c7e5815d214a3e3422b845d008e117c84f909d21460f8c25b806301b642a413f902b01e607847a58491029a4be40df818f031a16bc3cb91cb213220ec11c41e182a63f2c0ad815d1f1a00f47748047214a117484e845f2146115c84f83e300c6036c13f902b01e6021425b81b700ba0064149818d82a63f2c0ad815d1f1a00f47748047214a117484e845f2146115c84f83e300c6036c13f902b01e6021485484b7036e0174168825920f2010ca8c880f102e1eec43787652f9e474c0fa81e303ca07843818539114606341c282ba803342a40018489013a0a04158825927ee006483c9097080e10240f08206856342a484c82610d4e0d2414a8dda803309649fb9079212e010c2f581e100310a4e04290a921320984353834909c20aac15388372136425c3de81ef052a4b848d5427f81f204dc0d085151e9606fe2488f1682a7056c7c5803d1dd2056c0a990a500ab015400e8457213e018422f90a3096e036c8548103005600a422e909d20563e3407881b5214e16bc0a68f4b037e426c45b835108ba47e40d5872f0b061c942ad41bf810a0e748c192012132425c15e829312ca09fa0c8c45d2149054e07b815b00ab018c1028154807b056c03581631e4a3e3485280f7214e00f402a815502a63e2c1d680c320564b947bc909d2142114c2af83eb2145015601e806b214a058c7c68f2502b601541588063039a030c81590a701ee034c267909d00720554196913906aa5e1c38681912b565b042ad8f4b2832206c2d284872141064681587af214e149c0d68515039a426c84f81bb01a6016c0df81910072073406982ef0f0601c2177c7e706e612249fc83d6837f427c01c80d3037d0ac603585a6837f4d14981405580d63c940ad8f8a807b01ac85290a702c63e3479280f701a6056c72486e70dc21b940df8f4b00660bbc196834b061e0c44183909b099e427401e909f0f5e0ac44138033214e06ec06985a500aa4282158c0c1004501560c5909b0066429c02d8055070e064684b82b103210e1e041827f0c9a0a04855808d0572482a01ec0f71c923e2c81585a521420fdc7bc83ed0c5641e4326803d212d0bbe03581631f1a3c940ad8a4a8567018c09b4055a056429c159909d00aa14a409b893507c20fc421d90a11032157c17742b387c65da421d41bf80d6058c7c68f2501a6016c0ad82b3149607248158085039a426c060804d214e06ec196830f062224341f0840107a6425c15883870322324c2af90a107ee427c3d7940c83230e1c042859d070e02140c881bf0f8227e21e9d5af04fd0ace37286e11e4a056c72480228513016c0dd84b921fe48d4937414d89225bf497c40e788ae427a072c927205503269378ee8815718f417f863e80ff12ec0a640038006039c85190a70b5e412a001d0a70006427c03f8f4b2096020c03080e7214612e406481bb0512202c91383d31dd20394055909885130acc07390a309720a2477480e52132) (ReplayFast.packedGroup 6 0x2ff4ae18bc90f8602cc609418da8aa04520b5c50106ad050e2c38143180a54c435c841d04324d64090906326d1050e0b58bc902862ff44b4896d0bca00040f38be70df2458445a886d02de304c2ca8cb32b6655d48d28f0305723d5426d886f0f8e47b40ad812a82f3301478980008287050c5f981792a6214242bf86ef26ae17dca104179980a04543b1854b028d050e0bc8c130d5a30148e78115028651943b187bf1619050e187814317cd05e63568c0502df5154000416b8ed6197c1ac8c051826477c5fe8001008a079c5db92491d7622ac5f991630fbe4a141cc84d50cde2c3418196311e4e4bf49de80f92865054e38f915f03ce2e8a0a6c39914dd045e9dd82590cc6595cb6383fb0a5903ce41f8693233d03c61ce80f108fe08ba078ca6f073e081453640e786f6093c2c4809b035a0dec17482312889039628081ae81b31bdc43d861881a310dc2e78616819300b40108228817f55841d440a1812a0a7a012c0bf2a720df43ae80a116a21844a1a8725004a1b74aaf8d0e817f345405180bf022a343a05fc0a12eb22d42051c0a116a254a4643839700c62f4a012cd111a2e276c4ef8d130ce218d40508b51004a345408a87492ad62774b24827d038e22cc15494368143018cb7b40259a221d74031837d05d22f4c01281fd072e5444643407f8a9e14aa037c55b1d6501863ab953680ab134c2668460807f1bdc318403d82da34fa00cc0b705865552001c003209500560209303103a20848cb878b01425e2a001d0a70006428c2d78015214200f402a909f0032427401f81531dd1015602a909d003300648524055802a42841f490a70006428c2d780db097e00f4245803f09be3ba441c8055244a4f9200cc003214e428c2d780db037600f422e82070f92075a001d0a70376005485080191f1a00f40bc909d0082000c852845f08a63ba484f80d300de48d42a140038006079202ad0a7003202fc29d807f00aa4292001c0a300323e340bc909d0082005485090a7097e00f4037878104c2427c99c83271f96000c03090a92132003c7824061802a42840e4895700c1000e00182ab055a426c95d90aa80a3553c2d587e8802b42940688f4b002a114c0688f4b209600647c6801500a2427402090a5007a0324244845f02de3ba2068c0d1093e428c06c904a81a3412c06890a301b3036c01e90a7037616bc0eb8051213a429401e87c9246a499c77480e70f8e00f4028909d0f9248d49338ee9244a429c82590a50032474c05f807f064e015602a8fca81a3412c8528453019103363d98821260501460288f4b02f20052028c3f1214a00647c6803d094601440c88ee9006a116485180d700de1e0c3d380cd086614542a7811901de03c44138fca819b000c25187d3042208cc06880cd214a11648518191089e427c77480d7040e223425b90a909a2429cba590ab1e0a18b435087a30cf1034600184a30fa60844119974b28ed033685280510006128c3e983f12eb24bd2065c9030729018600c8f8d039203948254015819600647c6801501e240ac0778fcb01023e2a00ad0a5002a3ba485180d100323e3401d808b007a16a406688a6802b1174851909d25f21e443d4803d26263ba400c8f8d0076429400a851701e6045c07392f90f22204c912878d0922020c03080d907c6474c0fa840f0eca1c0c1008635060228d2079c0191f1a03bc0788fcb28fe40aa00ad2f90f221ea4068803b037e005408c40d9896e12440c640cb9dd2428c853904b0b5e032a066c7830f4e0e6c08b40c98192117c77440c9a13e034c06687810f0e205c3e584c9007a000c22c909d01b213ec85497cf21561ad43f080c881b300f42d687e103ad033600c928d1f19032684c80d903a902fe29d807f1f163f2a03fc53b101a429201fd26724fe0d3a00cc03f0b5a00f405f8f4b009a0684825902b010a06d4064909d019a428c06d81d70f9248d49338ee9214a115c03f909f1f9601841f184b701e60062066c0c9213a02fc7a5904b034240ac0da803f0b5a00f40f18ee90072034ca7440c9817e3d2c82581a1205606d401f80c9089a033422d8ee8819b16b401e80d303ae1f243e59235019a49ac83c40cd894a5f8414a9099212e1ebc8f040c9817e3d2c82581a1205606d401f85ad007a428c06d81d70f9248d4064803f08ba16fa05fc03f0b5a02fc774904b0197032c01e930d0f0e429c3e5938c817f063c05f80cd209502fe01f85ad214a05ac7e580bf08be115c851909f096e053205fc5ad007a3ba482580bf03b505ae852803f0b5a00f4853807f1dd2412c0dd8814817f1f2491a930c80ff151c023403f82d600f405f848900fe127c7a581e1213a00fc0f2816fa61a032c92c40bfa15205ac03f84c9000613ec0b78f4b03c2427401e8261213e0f8c852845f1dd24c3445387810502205c9e690ab0d6a4264146828520f202fc84b426188a642920b7c69f02d601fc26481e1213a392402681a7241206849eb828120961cdc35b902b036a42a43589099010a42ac06c82ad25b21dd413f407f83c2427403f8261008e3ba401c90a1007a05bc7a5930d0196123c92c416f84c2429407b816f00fe018cb6042619f96428485281e1213a05ac01e845f08a63ba484f84bd250e05ac229895c83c305ac0bcc459214905ae0bc90a4808f03dc023816b056505e685181e102f2)) (q (ReplayFast.packedGroup 6 0x196c2238bfb0576101c995802480ff2ffc4ad895f17fa09f415e807f00ce0a045fd82c728aa300203fcbff03ce2f8437c871b1156458c5fe8bc3231a009413e87db057a019c600807f17da4b5c28195410e810c065ff81e7249222cc3bc88ad17fa01fc01282ef2c022f0a177c47f24ca0ca433e407f8cc20a0413e806712b6257c377857923363004163807f17f50b1e0f3924911661de41d1407f8cc21bbc2bc919b1802079c92488ad10e6176c38990b90626142437787d50af219841b382e900fe27d42fa87fd2b450af65ff827d0f3501fe28485e5080601fc0a342bba8ba2ffa159c65b0dda17543c9935b0f490a6e175829b0e6a41fca0c42b1ae921cd4baa406780ce0ac4654406780c62ec415982b9195e57cc1be806726d61e6a15cc11505674574094c129297e32ba094c2b3195a0d9c09481e728aa32c437a82b922d20e7485983d68573018c3388cab052604aa094c58706d2233409485d903550ace65680631762009415983670572044c54d945519620aec338814f19550aee0f386f522d20e7485989c285730d9c0f38f9a8567079c0858025113a3252158c0632eb21e6a033d75b1536306c64a813f073a22dc8e087fb06f200947fa82b11962167c3ae8c9f0a125e1c03342b18a9a461a14fc6710c7259220c8c1e7017e063c0c882e0852329a4587811316b1064608980f4831f079ca5140bdaf921d5405e8f11262a1d3416180e9031d02f6be480bd09ea25c205ec29128aa02f43aa80c50172030cbe484e719ba13340c84291853e5f340cb8ff705210a7e3aa85771dc21b6403442918eaa3c4466e897e82e305c414886ef0eae45141db949f12860bcca27819526ce265c36f86dd0ad10a462a68063075d07d60fa8b2284ff5ad4b5440019dee0002109c39b14d100062a3854f0a9a00045718acd04262a8ca9f8ad90522108c13f42918a9e00042a68213154654fc56c854715c62b3436996532cf211b40c5844504ff08e453442138a9e09fa000c54f00023bdc109934715d1084e13e854f00023bdc109829115d1084e2a78ef700022a84109839702990a462a78ef700022a841cb814d14aa045213fc397053d08e61cd829e8003153c0008547268e2b74031814d072e09f454d40018a9a153c000827f05224d1c0318239115a21cc0a68397056205341cd817114c90ac6aa6827d153d08e638f916104710a460fe95310a9e018c0a6829107360e5c53293d1153909fe13f854f268e2bb403182b102990006031829304fe153c0a6800115da0ac61cb827d1549000614982b30562176c2a7868f0e1e000415c862a80031c3c2ed868f0c56091400042b98456053437c871911561fe4773839d2d0a091454542b3856209fc2a781e70c764d1c5458aed00c61a3c3879023029a08ac8b088ab0ff25a141ce874e856309fc2a78acf0e1e0ac455482b30c764d1c56342b3a24e1c7a158d593158e1f6c08a429f80c6053213fd34704fe0a46148811484ff1bd414f87191156458c456885504fe153c5568ac72c8a5ab43378ae700263aec23695b8853f09fc37a854f0c7218ec9a38aad15ce197c75d85db15a61c741ab8503158d09fe37a854f09b24d1c13f863b23e62b1a149c425123d0a462a78a55040909fe38f88b510da20ac2ca88ef0cfd098656e8ac7155a2ba49688aec81e303c4079414d81e6053453d80f181e25294540414d829a2a04a5280f2829b29d49a38a7309fe4584456883f0d261462079c0f305225944079c14d1506098453880f314f603c4540904d04fd03ce32e86ed15065d34079426189120984541875b01e5098654080f104c229ea0a6c14d15060a4c82680f2852705345418a8101e229ec67980f2829b0534148ca8101e24d1c53d414d8aae15340a68a7a81e703cc1488a7b14fe0a4c2448260852303c41488a80852729cc53a87391f1e29e453883d109b221a430f883f14fa570c8cf8a7b0806247a079ca7314f21d840798611150103ce53a80f114f6198c07995de852317945398a790e7229fc53a8f8f0dfe13fca9c94bf14fa101453685cb0ce25ab4b9388c3118a228c43e83310f6d09fe53f8a7909b2179439c8a73080e129ca9c8a7c829b03c44db8a8081e3053408a81e701e229fca2a8a8305e21d8413f866f2aa645a213fc11501e229fcabe90bb081503c608a80f128aa2a0a078c115052218ec38b88d904fe4924330827d14de0a4c53b80f10cfe29c2149d2491156458c45688550b1e4a14ac094e10cde29f41c287cf267903c69a180f123a10a467898a78837b469c92b858b0a06135c26e81bd1acd09fe540814d822a2964022814c84fb011408a4271a38e570a130d25314e1093e45b83dc846708cc25f84c7226108ce89784c1228108c619f8154845f058c7db4229af3a17ea10cc3b507b9084632d858d100d081e782895284031cdc36d838e83eb105c63141e58a4e06b20f1ca4b2d7253b20f0cc0117fa19c45f0813f0eba1bac01284ff2e4e4b5c9ad93ad0cc21e6a0ebcf07123506fea1c9488835f116c2204191a052464c0c7c6df0a0d054e92e850a816702cc0a1818f02a622b441f86931f09063e5f3818f182602cc32e814317b21bb46c387c317f9063e2be80b30cba1bb48cd417984e20ecc1c940b397ce050c5ec817917fa02cc290852e8167050c5ec8be7180a4584456883f02f2) (q (ReplayFast.packedGroup 6 0x8c1708587047a091c239858705c203d403c8509136a2044227845d1da24bcc7678ebf01b612dc304860d1db23b1c128915b1d86232c7648ec50d4e3eec0e88d7c80f30b84176817100f2117422b845f028a0c2c129823b04aa544c7f18ff11fd61a9c6c44247ae364c74b5c8292847b0b8401180f5048e08f498e82939da63fcc12a8292847b161c17082b300f2117422b8145136a08f40b8830b824e40243068fd285db05c40938ed485670d9c75f42478b0e3e2c0d54023aeda400c21385470dbe1b8c40f824703ce08f417082930046030406192150b7e4b9434e845b1dd50a4e7698fd108a2183480342478a8e15fc2868ed30ec6171a0c7c18f0616528c08a86391a3103d607a8aef15ce08e631d82e084432c7c08a8b2284230da40a741bd8e161ca20b7c40708060e5c1cc816f1a0e2fc41108b6e82df0e5c20381bd08060e641cb89b51262142409a8b0b2842153462e8be500fe0b8418186f909b246940b78595181d06f60318bd6822f1d8415940d18026045c3858a9f01a22a840f481bd153907a60f48013022e1c2c54f80d11542172caec8013022e1c34542824706220ca40338aa5152e018c0a682fd0de6479c46188a309fe000454a41e98026045c3858a9f01a2196c550411785da2a7c08b8a9301a22a849df8012822f2a7c0688aa1022e19bc32d80130eb20c440338247154a4afc35d8211152e2a5426a8a9d0b2a0a4a08bc31100ce004c54f80d115421d641238aa503d2135495f8a97152a11dc2018407153a045cb4941e98622019c1238aa50bda2a5a068c31100ce091c55280d10b2a2a5a068c247154a19c437e83290622019c11c88e711c6560446188c5118e232441f884d10fa1de443688cf00022a5454b8a490b6613fc8cf80d109420104b9390c5114618640f483310edd0ca64db8012862341340094247848e019cb8f8012848f004c9cf8a971542004c12386331525091e1768a9f0026091c54a80012951091e26c823922d62a742ea865d0bf2100c8cf888b108611b43bc97c3273908e600982470472155c54e4239802608e4009824700020df49414239954218d411c42edaa72004a149c0130b6217b4434866f107e1f44ae18a92848f0d2c54e8a950026018c0a6824715421d649cf865b2bca2a9454282fd0e022a5c7c8806709fe577c41f88a30bce467a123c34b153a18d40098239aa722a7a0dec1af00272a8c1768aa1002618ec1aa401385da2a841a78aa5052608e43388a9f0bb60c443898013152a06f454c90b9060e051a0dec013152a2a5c1a781bd1549004e1768aa1069e2a9411c8671153e176c3378293153a0d444568855107e2a5cae18a931572004c54c846d0b3e4c7a0dec59f15460d444559163069e2a948ea839d06220cb41768aa1047219c454f85db0cee19bc42488ad10aa2a5c37a8503037a019c0008357048e0ca21abc57f0dde1c4c2e986e88653207c00084270e763fba123d62b06c2091a188caa305260d5a11cc31105262a741768aa115460d3c55286f522de0ca411c431185da2a84551835111661de41498a9d062213541a78aa51156458c54b964b15325914033840323522a4ca37856715290ca655182ed15420d441498a9d069e2a944559163152e592c54c88b30ef2562416881fd05410a4e1a888ab22c622b441f82ed15422a5c1a78aa505262a7cb5686ad00cd0a4e32e8a97052651245128a9485db2a5c1a78aa515460dcc1768cf300ce5914337939d08da0ca454c868b0a890bb611c82ed05e2199c3b08a9d06e60d444559163152e0d3c5528aa300ce4dfc54c8ef318ba2a4ca378a9486e72a8c0f3834b06af045454e4239847229721aac34b15390d461a78aa524922a8a1a7caa30696063454e434b80c605341cd975914b906bea5f86b90baa1d64a5c856305ea0df40d79222867f0e7cb4340d18e06034219ac15f113d0ca637c95ba8627161c21643118c761aa2163c0c3058d08c60808230860702cc60841058d220412180c7570a6907de2f081f6858f0314a2c4211842254c215ec39700cd01fe15d8bff00fe2ff40f0975917f2457408a42bb80fe18445fe407f80fe2feca9c82ba80ff0af45fc807f294a0af45fc807f058e231c18081e080ff2ffc03f811486033004b51936a858f0c0415dcbff00fe045415e8bf880ff2ffc34f81e12a520b1c5fd87db18025d645fc82bb00fd0b1e0f381e10c061bdc16343018c660784180975917f10c065e1887706020c0c5ce83111132594401243118eba172436386cd0d9e172c5fd870b0e4657cc5f08025029a04fcb0087fb10960cec881854086070dac55a943d004a3c7c5fd43018bca1a7c240953917f5039641f885501c90af6bac81e1857a2ffc1be830306022fecaf994bf28a226dca1a814d173a1b7c2a681e086070af43088bfe86030af4a9c8bfe857b0c0c15e86ed0cba1ae43cd87570d0e0edc9ad8a1f2b2e447a15ec2bd06022fe2181c2bd17f10c0660093470d72100c012896b17c10b1e033871b1156458c459877917fa0a044ad895f17f65154600958127ea19c40e383a11fae26a4b2342bd8e2e0af215dc2bb160e01141cc80668577079c92488ab22c622b442a883f0e2e111c2ed830117da0aec19a8be12c9619bca8a92fd1aed0aee072802480ff2ffc0f382bb28aa300492488ad10aa01fa15dcbc30ec2) (ReplayFast.packedGroup 6 0x22ac8b1882d1002022404182ef1322290437d8087136609dc19f839d056e027c04d8a2326ca272219fc73f27ea0cfa043c085010e4d5219fc66f27d21522177c2c91156458c03182ef0cde0d7c49f8979067e08944a2435f802204541648281115a21d44168397044a0aea177c5d5002204541648281115a21d440082ef00c60214043893f12f249f49aa894485df22b4416839726f60aea164c011022a0bbc49788752a621bb44568855010a0224164892b26a624941af89210cd21d5c3b1893b274624b21afc089010a22b442a9353124a20b49b7868d12590b2637688ad105a0b24490936f1b0e24b2164c5d50d161d9c16492fb27e10bbe1cd8063002204544568855105a0214044808312c620cc3768399128a5d340f0936512961a1c97d89792746256213fc95126a6256207dc01104fe03ec15ccf1306c103ee13f8385008a22b413f801103ce215441680850112020c33080fb072e0ae48a28961138a269c03393b726ca26ac75d899e85730e5c0088855105a0214044808313464d4c4d5857d05de0ae49b2835f133d0bbe1cb8089010a21549a989ab2e9e1b649d7851f133d03ee456827f10e603ec00881e710aa021404482ef12a24d4c4ac83a12e9e1b649d784a912950e86044808510aa25449a989590afa20b4041807f26ca252c1afd395013611fc20185c485df1984456887304fe03ec00881e71156458c459877910aa20b40428089010645144b0897912aa01fc9db93652d5a25644a582ef0a9103ee00881e7010a0224041889106be10e44de820f03fa29342f785490b9203ec81981a11ebd03ee38986f101f60ff401743858bca00440428083010e09f448e8397122e22441af8439137a126c7a681a1205909fe05d827e85771bb4091974d133e4dbc033427f80c6258c1cb80451365075624f9396825b26cc1cb8962814f4d4c4f040118022413400880a7075a018c4b9974f0dae0e84054d3010017198413b800a814f0e8c0088f1105d20ea204fd74f0db64dd2008c385057609fc1e9890f07c226fc00883b72d1d00461c282bb04fe295c50282bb070a09fc1f089bf077202240428a1d025a27a49a9885510d2215c426850107a6243c04f80110152029c36586ff237a5b2429e96e9021634bc4b981d50f9248943d6843d114a183c44443e1870a0aec13f839707450ee61c282bb04fe28742c58a04825b0e1415d827f07a6243c096849707720e1415d827f07a6243c0968973143a021404493a3072e26fc42d88c90b1e3bdc5028a530d960e6cac0866f126e246c2a443d385760e1413f8a1d010a0224041808700c625cc24b83d313d2451452b93a30b1e21644188397137e3bdc529936f0736273c49b809b04ee3d4a1dcd14514ad09fe03189b72be60ee41f0827f0a9a23b213fc3e1136e02242a689d3297e09fc4c143e187c2053404494bf12aa09fc49f43e1811202149a988591062215c420957b0806216c280875d0dd6020cb4c94bf12862384474960d26ca2404484965711e61724b7543b993e62564af988f7077227643ae849726550ee63ae86eb0112020c08994891086211c41887b9297e262409f948b1286059424a89c685770e145168a0d00c60aec1cb80672cf628c4a5f898d077227da1e9c11327410ee64db80850b3e57d42ac88fa870b0e141dc43d1872e0e6448b43858eba1bac1c243b980c625cc1dc8375033a0e6c49b827727a24ecc79e804f12050ee603183a112e50eb6031897307530e6c49b43a380c625ca1d0c397137d0e1eb2c93ac870b018c24b935a86e7018c5de42a18afa0a842eb80ce86c30d841b4c11514aa06241024361850204540318361073607841cc804524361f0c5d64361822a01140c68063050248b21abc5890cbe5f5c258809702a10d566f08dd70d4a37a21a8c3b91f290d3e2bd875086970af403f4331a4c60a8a194c02d0cc2178c13a86532496195a188c7572d350c2e6ec873685db5c943598d5085672d9c08a8b608527253c1c84247ad7208c4374423d829a03461cb80d0847706a49e58ec080ab0154794422faf7211aa0fcc41503f107460318be4831f140ca47416980c60c0a0aec39717c5047e031807e8047042c07a8063017e044c0c7802300f2047c2c38d4d0356062c0ae8d7d0bbe35a49dc8f0a82bb161c0d58f8b02b9047e0c7858705c203d431a81ab03163e2c08f8d7302bb400c2a385bf08b63b0208fc2e10c6a351403180f50bbe35844da8147023e318a0a2d63d04fe1584618411f85c218d403180bf0806107c672977509b221a4435882d072e21342498cb72d5211b4a0d8d6080f303d403c80db823e18ec06d8c66823f047c3bd813f1a81047e31b86390ef6036e09f8d4880f3042c07a8063017e044c0c781e7028a161c215802305fe1dec17e807900d63b8c2a3871d282a22ac3fc833b056a036c298823b09fa181cb0240db80d63b8c2278459045e3ee408f84b71ff501e60f3842b01ea05a43dc9422804703d403180bf0226063c8df810b02ba058c011807903ce161c06d91dd048e074206dc1e7028a10ac03180bf01ea036c4da823b0c6e18e43bd8d711a92357c38e96ed2d5108ee4da858703a303d417f877b1ade35046ae97630355036e227845908ba3b3c76884b701b60bfc3bd871d05fa22aca0a87f903720cec30682b51eed05162c3847280f3))))) (q (q (q (ReplayFast.packedGroup 6 0x1f5c7ce90cf1a7e192c84686e9051a46447b581a70ae500f622981752476448474a8f8b0462055481c9067065a0d141a390ad25821f5c7ce90cf0a46596a01dc17508a63a5401680210076207c1188155068e061201dc453050200840168175247644847c581552072419c1968345215a4b043eb8f9d219e04dca9694b2800b12fc261827f000a442487280a509660a0401e804f1ee20a3484981ef20da018c01d8fa301ee05b4197404f8c8a192c07184a509c607248369041009e424c9558fa302da01349cb806301ee04dc9d4806503c64fecc10832d0c0608d485a404f809e1f1201ec281256e435414282831ee2424c027924f0cbe018c13c4005898612fc13f83f7015a0a04326803d02b660840f9907b02da001403692e283e701ac0458262807b193426184bf04fe01ac0f9803d1eae3d1c83d905300763e4c07b8d3f0b0e3e2c0d641f387ee0a04045982104c500f6056907b007a07cc24c847f1ed24d043c08f43043a3cfc07f81c92a2e17a4bcc421d9ea24aac7c9926104de3d9a0f9cf47050233b42ae8f8b1e7e0dfc2268f690d724d0411487811f261eeca39403d814a02b415d8ced089a00f20f2c1cf03f612fc26184c7046608740f290e705920c8c7ba81f320ed0c8eba1832283e7131c88c84c3227a12cc140828500760a3486c8fab212a03dc0f981ef13350c8e25787268593131c88c80ad02b605b483b92a71f55079626184c708a6438c2638453098644140ba906b06ce060c81f8281067e4aac7d092091ede0a3484881e51a7d087617a81cf098e130c1649105227a05d40fd80e9097e08cc10e84b305020f5419094051f16463a164c4c7098607ec25f8233043a12cc22991190d12114c09dc3d5132e0c846bd813b19d908ce8a384530465087675a84531d3d073e0fd84c3098e073c80f84532019073e0fd84bf202207ec26181cf200e37f47f682c91fca003c35a83d5064235ec32185ba839f3de40fd80a50966180c31281cf006a0c8c7e880710f02480c914821c8647114c0fd41cf839e114c7f941cf87ee0a042298e031efe482479c81cf1fce0a1410ec64d1fbd073e00783d5079e095c19081cf0c9a121c2b68643043908a669f832325d908766a793211f8637ca0fdc4bf098612e426380a503f640548079019200a3de410e8039089e3ff210ec6030c4a3f3c1ad822883f7087426184b9226612fc8a183f71d52131c8a6910d015a3de40fd98210c42186c89290b7067a056c0ff906e867b3aa47c5824720860cb43eb864d21ad087626184b9067a087487e912b02ea1d7c7c5912320760d0c19683450c9a42bc3eb90d086873e2c81d8ed71f3e4aac834421d867a12fc25c80a5089e087488390f507ee3de401c98210c06000c0388781240648a432690c8843b12cc25c84bf043a1894310817504620d0cb5c806b0ef90d0e0ba8231096612e425f821d265a1bbc375872b0e66170c2ad433d897e130c25c84c709663abc889913702ea08747c58231067a411430e8a071dae3e9c9559070867b1b7c37196b9068a18aa0f9c3f706464f8c197893103de07cc19e433f898608cc263801d01ee07547d0803b1edd0b26164864d1fb50b26140828505063cdc7e3808b809e075201dc163007500f60458f47050a433449893410f021eec1648f9301ee00f2164c55d28e640bc7c5815b0076414215dc2850066122424c90cd24b24d0213fd12d21c209fc7b682850c9a434a13fc28103aa013c326908f0506434a0fdc343039a48640fd4229a45219347ee421d82ea3de42258ea100564ca40aa403b807606ec036421381fe0724057418382ea5e620a3c063028d05a6384806313c60eba0a0d11b0c1a440203bc0770e9904b60128cc509b2342207dc3b5032a08640d581ad12924fe41c940e5876e1d34007928081a30ecc27440a780c6053406880a715d6018c0a682250425029e0538af900c605341cd839714d211ec00940a780c6053405386610425029e00887390bca029c57a8063029a242c1cd839714d2004c13b93d12e9207f406582e1043a0e7404f859b15c5032e13b8f58814f018c0a6821305e21d84031814d072e004c044c72d07b9021e331819d06ea175411487930195021607285dd10d24d8a000c0010281020e32f847903061942008c01101061c7400886fb0dea0214043806328aa25e2043c063127d021600886f70a921bd437d8397010a2674b4e897c810b0e5c00886f70a923ed400886f528aa2712041c8ad010e0aec0b4808500c6020c3778579092e4e12041c0a701f656fc32d8761105a4d6c36c808301120e5c9d7899e81134ebc4a540838112020c9e140fb84fa0042053c761025a125caeb4085915a215400880850112018c77b80fb23de04540538a1081f72154042808901f60b241cb827e859321544d1839701f505a60088717147209f44dc839702d10aee03182bb05920bbebac8116859325b41128932857722b4bac82bb0dda21540428089059226e44e287610cc633cc03393a326b626aa164c06307a10aee03182bb07a2018c48e839b12890aee335875700c621540428089228a3efc07d8397134609fe9a989aa81f70214044827e810f22b442a882d0022021404480fb022a0b241408875010e018c3ab82ef08f60aec8a28fbf072e09fa177c06312c60e5c23d89b2810f22b41648011022a) (ReplayFast.packedGroup 6 0x5b40b887091a161c3c17086f3004a338410685cb1ae61c240b697592ca9083617e942d0806101c35c8d7282e31b540b841f18eae0b520d3c5cb05fa5bac3ca8845063a29220b6c7090e1e0b8403186d517d22f6c173830302da301c8b58bcb02e316243ab92ce82db1b74aaf80630e123bc41d7412fa6ea1d149bd40c9819208ba03bc1710ab5014e029975900a61a1c03b80530dda08343ab80632a6204bca2a865d0baa291c157925503e227f4300412fa6ce01de03b80530d0e54c432e86dd041a291c56095990c0101de77880538eae014c1e083dd05d2014c06180b500ee264a072c1ad28c206c2029d455022a0394029816c81cb014c9b380778de61c74455884901ca1b8403b9455022a0834031904922fe062c5bb811516da1c5c09796bf07360aca072c06328aa04541bd96612091014e106875700c6014c33080e526560efc1db81a70daa1b743a291750ca245ec4f684c912fe00ac048928f05aa56aa0d3c75708860b54a2a87570cc24cac031805301ca0edc16383bf09aa04541068301018e0bac21f8627284e1c7407588b30ef256741cb866f2ac21aa405941a380ce3ffc69b412f973e2fbc5f196a90299014e02980e58eae0f74097897e80a71d5c0728053017201a434a959e80a7014c04a809b01ca02e4a2a820d0eae1cd40d281a70d2a068c16a81572f661d1a0d1c329047503ae60e8bb31942322454e86fb2499014e07283b7041a505c07581a903460ba439a82a30662014c11dc995005d068e07280b9041a0edca0b85870b121cd43ab92a9139655cc12d84650d2a33b491840eb841a0edca0b807728aa045438b81a305d2161c39a8063076e1d5c1ef82a305aa096c2ad823b2fa10396106875712fe25c41ef809101d6096c14d4077af9a515403b829f041a1d5c0729753056a1d2c1638992856b01dc150c7570b061b54034429f87823c7203bc58328aa04543ab806300ee03ec8244077a8aa04540318077076e412203bc5830eae01dc7884285822a4122106c063070e515408a809f041a0a148248287816a19844bf809106620a82142c20d0eae25c44c9874d0dbe5e1c34a420d890649d4799416d80c64122067c3110d29027ea98821f041a033a039d60507ce473c45a886d11561fe437a803900e61e043c1816d0fce535c2e8840f2d0a2b9c1cb839b09120e742b18a9d14ca027c130427f8f261e920e8c7030be1073e0318be503a2073c137c37d13c907461cd8b62839f07440e78d4107362d8c1cb82251931073e17081d1022a0e5c137413b81ba12e409d40d98ce218d42e5832d049e0364ab5829f247e1d24459853710fe1de491c94e52c8e12dc06e81ce84df011464c424f83ce1c7a123c0632df1090e031972880a3060ca8340118022014211ac011069108ce008859a84630044668421d80221dd2105c011048507ee008880a83e700448ff41e5802249da0e7c01127f906360089288830700443b4416d80221d92058c01101610556008886e827700443d04103802247aa080c01105b503fe00891e481d34f54170406b99ea335c6668a1519c10196027806500d603a4a528d6881d30b9c02740af80c62dca035c2e700d502965f78397194101aea2a81151abe018c5f9839b2eb22dc2032c04f00d60294032847b2eb20e5c65083bd02290296035804f00ca529423d8f888117161c521406b809e0194a52804f00d63bc4036c39b1fd101ae027806316da515408a960680cb52940318bf500ca06345f74065a8aa018c5fa868700d6018c5cd86fb0e3622cc3bc953117820194168825724be082c03f406580c6019458280632502405a032c063077a5d64032406b80c618ec31c806b17de2fc4ac9870f0e5101ae03186390d1e2fc2032c11517dd013e0278d6d136e00440318bf700ca314c17e804f1ada154c2ac854d1a6a356c56d8d0d29121c1c09f84ff0226522c1bc88450b2e164c3da87fb10965bac0b28167067647042a080d3056a184c3b6406580c601945fb404f809e57f403597591ac501ae08a8065872e0114653404f80c62fda01ec03d098e12e489b403da26a12ec8a0403b80760a1c1468e58807738c41428e32800b12fc26184b3050207ec0e781e5000a00ec032804f01d20a04161845313da4aec0e49059083640c4955803d1f2d019607482c3221227b495d81c90836417c81b92ab1f3200f690481ac80771ad41ea825704a20d9c1bd837d007a00ec3998ea31c7e170432687271cbe0a1c6e5403b81d21ad4161825106ce0dec1be803d00ca264c01d91810c36091a032d79907aa01ac36f806502760c84a028ee10d7d0196bcc906d20824aac5258fa2807b5e641ea80e90d6a0b0c229803b0dbe1b540aa8a4b005600f4190808b0b72501201dc9932661001626184b3097e001401d845300ca03fc1a281750c9a1924052806d247602bc06080b513260f74358933081ff130c25f803b08a601940ba864d0c9202940368154815b1cac1ee406d85020074080810303aa01b437440a582ea1b7c390834703060554525802b01161cbc127408b88b215c429884ed0ab501b66e38e5b050a399a032c64d21b60a048638f5d0506022c842403b8076013e22990fa8077114c01d80ff01ee00f681c8f9d2556419a01dc45321be3a540ba923b224200ec01e8f8b0462055481c9067065a0d141a390ad2582)) (q (ReplayFast.packedGroup 6 0x9c00786ed0dde114c6d88e6d1d1e03549a087890fde01bc6f1824d0452394414082a905ad01be0078e6d26821e0c3d3803900b61bb437586f10046180c0378e0302be03bc053814d0232014c0f382ff0a2e2a2c0398aec80df003c7368733049a481c728832d00dd06d61bd802682af08bc013800f0e661cac3988db508ce39c47498e9d00720f8c0da87dd02ae381c0ba824d03921e0c99f41c9801e39c406a8e9d0e661b5c36a86ef0de218bc72a90ed1d720724730929929ee0cb40768242839313343758f2900a638ac0b180a6836b003c73880d50dda1bbc126817b0452395469f8281267e03b43c194f70f1e398404682951b99055e74e815f001e39c406a93d30f020c9c75b40db8dae1b54b5240c58dda1bbc1f88499086501be1548237267d009e0079318803300e401b8e36801f003c00c825d004e031412887330e561bac377815700de3e2c06d406f803209741288157001e009c06287330e561bac37791c900de036e6cd8db10ab6170c6d086ed0dae1b54375845309e6036c6d54157801e006412e8027018a095c12886ed0dae1b5437586ef02ae384c70a81b500de37b4713855b0392035c712845309e6388406dc62f0c1a036c17041c983be4b6c3c0920323ea0f3c70e41b58e6637440d5815f1f1637b20abc00f0032009c399816102c6055c0d58f8b1b9d055e0078019004e0584069825d018a095c37586ef0de256ac0378e031bde156c01b92db0b5a1e0c3c3878f0f96055c07c81a1099e04dc6dc8dfb003e02342f592f921d60a047e18e011bfe37cc276801b2f41055e06981d91bd501be39986ef0de201ba062c7330e561bbc39886f11c5636d406281631c0e1f74037cf8b066d009e12e8027041a38ac6da806f0b5a00dca7594d91c0e06d47c58e10804f1bac05386f1029a1bb417f82e92c1500660078e1b003206cc0138da501a623946d28e1b0e661cac37787310de208ec0b181c9066e0c2a013c6eb1cfe1bb436b86d50dde094c12c80031c6a009c73b860d0c5e0b840e7815700a62b9c55e8af30bd625aa0abc7330dda1bac17081cf03ce39ec903845d1bee39d409f85eb18bd009e22b8e7a80331bac0078e7f00320a7c01382530006055c170824b132d055e0078e7f00320a7c01386ed0dae1cac39881e702ae5e8c6fb92a3024e036a14fc00f0dda1cac37580f505ca0bdc34c40198dd6003c70d8e7f0032369401380d3014e49b40f3878702ae1f2c00b8df68033006436b86d504a65c1c95140279c361ccc39587311b4a08ec0b180270615092e306860b1cee134c740406f8dd61bbc037414984161e02093c0c301720522007c0810e560dec007899707b60eec0c3829e801f0b8c39980c3001e13a4208400f86f639fc17482f50102056c36b86eb0e62003ca2a814f008a079c15782e11cee18345478002801f030c73f82f305d20b8c17a87330dda1b5439586d904960abc150800f13da1d1c09342af8e661bb436a86d91ef25344093c56f024e39f2150cda51cf252dc3c080c31cee1194150802902b237dc1938e7c85431bb4378851d057d092e06187330dae1b5436c8603089218bcafc824b001e1a6c414856f053636cc74d8e411d560ccc752429f86f60bcc0ad87330daa1cac36c8997132606cc1ed81cb0ae20a6c71481ff1b650a6e37686eb05b108ee11d8df6818b058412e8db480331b5c36a80c50031090ebcc96c2847736940b08e1a845f114c759420d9c86095c73f41d1873a062c92340858b1e021204ac091012a11d418783c327664c040cc8180834f587c0a34171850209dc9e886612e9207f4065823305c105b600585db260105a610f9530825f0c544c240bd805622f202cc05302d201640b6870f0e12018c17080bd025e0b9c05f412f80c62f2c5f48fa9180d02f6356812e80b3014c09780590cba1b5495e4059817a196c3418059025d02f609780bd0e7201940d387091a161c3c170816d0e221bcc36a81710226522441e865903a2318c63588791855074642487f905fa533c09f833b0c2615020d3c709025e02f4685870f05c205b438886f30daa31146a282fd0b961dcc43881a71132196466b41a79a8a18d427c8d4c82e3061c053416d82da1c24029824282db0a840974169825e1b5432c412f80a605c409786d5069e05a2097c17102da1c2438886dd025e30dc61581a7045e318a0d3c7090e22311438782e10bca172c20395c322d6210c41e8c6b10ee07442f98c21282607d2097c171025e1d4c36a81690cce4d6a097c20d02da05c4384870f05c2018c11d829b02d204bc27f83971e1a069c65b429b82e205a4384829b02d904be36e86e1025d0a6e1cb847b191d08ee0b886dd045f557c0b4420d82da05c438489e32aad05c60b687090e1e0b8438886f31a1605c41068cff188a0bf4117942d0b963514bac96f4845f335c20184070d723512106c1710e12342c388820d186e316c6288c2b0b1608bc28c883d107e214c4349159105611b42fe8c6a845f100c20386b918c5083639c80650dc21c24031870f05c205b4685820d045e172c17e8c31014e5b7c42b9257031645fc0f883ae845f1c240b686dd045e3474aaf9616845f1ce4032816d0e1208bc1cb839b196e11ec5c1422f8e1205b4106858b05fa342c38782e10e221bcc32e86b92c46100c90e942d2372184c30290be841b) (q (ReplayFast.packedGroup 6 0x180c37686f11d3a57e4232851d1c8600dc99f8781102e3f54753864d0231015e0048db480ab0a8c72194c5006e4cfc753929f243d006e004800f1ce1002600d800f00120934731401b8036003c0048da3003239ac3018e332ffa1e24122886100ad006e00780091b46006473580d70c061a8473986251cce119400d824d1c665ff401b878326921e3c73494c51b86193401d808c8037003c73180098c06006400d80090d461a9c757862500323a5c232800f2ab2010c01b92db26921e0c750878f298a4ab46e440098036180c00c824500aa0ab4037824d00ae003caac86031102221c40b878b00e24b6c00480431c8a224c3128e3880df01541568603003600641228e7900de3a0444088870c4a205c3c58e772ff2002444940558c06006c00c824500a901be301805680ab003caac805500af18fc08a863c80ab221493c40439c7a093473c401b848a1bac37880191b5e1a9c18180dd0c0608ac376801b00a65d0408a863d18c2221438e87ed11561fe44589684803736c400c8daf0d4e003c37686eb0e621bc431f8d891102205c6d2824d1b3e0394b95844f054636aca628fd51b59006600d8db10036003c00c8e6c80431b5c398805303ce193c97b401f8c6a08e200cc057003e006406a804300e21e2443087ef003638fc74785eb00de3a8c02a8073018a1a8c75a864d0041031637686eb1b120a940f3915b1cbd01ce30189cd0c7a1a8c75a406f80ae006c71f8043003e3a3c2f5801901aa01c43c187e708ce132c87583e51b96103c0718489296213ea010c7e31cbd007e00d8021003e3a8a010d4c50932008200fc01b1b62003c73680571c7e00dc99f8781102e113474c805500860fa441793cd0c06007c75a40218e661bb437783f1282206c200dc04300ae003c36b86d50db61cac39886d908a6116400c80550036007c3018021053a4c6c326890500de01cc2aa83dd001e1cc402b829d00aa09dc32682a301c619bc37892bb047a03141a0823a818b0e74007873100ae0a7413b80430dda1bac37786f1018a35fc8b380eb072e3022062c01901ca031470f85eb1c2503966cf85eb1b51031681080d31bfa4d246ff402188a6015400d801f0c06015c22c80190dae1b5436d86d90042521c98d890500de0314122829a818b0154010917300360b34007872b043213a2039c6eb0536079c612406f801e36cc74d8e6f105e3a92010c0550036007c16684cd0cde015c399873100de4c14039803b01c61c9c0ea80c70042338c0cb84ec80e7010c39986ed0e561cc403981e701ca459c062839d040103965c2863b171d031637686eb22ce0454110839f166101ce375822b0db61bc45c88b0f048a2c8c17e832b073a0e3c2cc406f8036114c02a931b003d00ee007803b1b8636f41418dc0803f0b340218057001e1bb436b86d50e561bac398822d04d2014c3a5834122b6092414e8657003e4a5c0ea803b1b8601cc6de401b88a601540218057001e1bb436b86d50e561bac37787310de218a43a3821504d201bc00d82a3053a456c99d83ef03220d14ab481a128da156a00dc0570086114c02a86d50dae18a400786eb0dda1cac3a382150dde1cc437886530ca2456c8b9933b07de0644ab495ab0ab6006c276406f8dae1cc4162865280ab015c03740439d6636d402b84590032003c738933f0f02205c02184531d3a116474983e30dd61bbc75b84c3087a10ec29d8e07039a015416784e90ab605d473f4055839a180c36a86db0e56036c3a382cb069a4f2c8ad951a808736d475980430c06003c02a845308b23a747498e7107c6035496d8781102e10f42618eb680ab015c721404380ae36d472180371d16015471584530085015602b872b0daa1d2c75b8e8b038e36d47218037001e39c415580d501ca3a7422680c500aa04663f18e6081cb130c0f240c5801e36d47388e431d163adc75c80d5006e0aac0e384c703c901ce6cb87e31b8101be0078262808706e40078e710556035474e807103ca1e2426284bd0fde3ae4753952b0c9a398200cc0191b52010c6cf4057804e01bc12686d50dae015c226862f00e61bac17080db0de21bb4062873104f2195c2668f2b04ee0a5402b80c50e661b5c36a86db0db2116408c9309120a03940e58f271af5039639980e482331b54395874a81b73934be34073804e01bc12686d50dae015c226862f018a014c36b87310da21942037c1b5004e1b5c36a806f2d4a009c0ab806f01b61bac377824d0232079c17081d91a7e03dc0394119804e1bac0ab86ed049a1bc405f815f00de036c0fe800f0e661b6c37781c905c239340ec84cd1a7e08a407b80f905025d546cd8df51bf60a4c08c415f804e055c03780db03fa1b5c36a86eb0272057c6d58d99049a18bc1178da081b71bb437580db0045057e09c86ed0dae1b54375815f046e3774b528022846f3a340fe86d70daa1bac126862f1c9608be03981c9041b1834170415f83fa1ccc37686eb0dde1bc41b380db049a008c05f81c905c2076469f822901f20a04baa815e83b3377c3068dd4839346fc37886ed0dd602fc01180532cfe0c7a0afc00f0db61bac1708e4d099a0a4c08c8e670c1a391a08cc6ed0dd603549a087890fde0b7c31a951e80e7079c39986ed0dae1b5436d86eb0dde093469f82290c5e0d7407c975505c2393426692f1059e0f2c063406f82ae) (ReplayFast.packedGroup 6 0x1a7c007872b0dd61bbc39884f7000a114c22c86bd002239bc7488e9b01aa00e41f193410f021e0c3c492350f561fbc34080151c0a3cbc0bd8de51c5203bc19a81b72a9e4cdc0c1832d1d121c1c29c81dd060a0b3c1248d211ca6072c15481eb1c1e150c9918926802b003c73792bb11623a22008c6eb0dde3cbc00787310e561af422c84530d3e056c0ba817b002a035400880750f0e1e243f78681003237f4710954f1d060b3c69081cb1cae382a00cc0750f121fbc91a878101aa016c2618353064e37c46f681bb2a9e43fc6fc83c71be50046399872b0e623a747498e0700221f7200ac00f1cca399c6fa8dd70023130c29d8014800b00640028007002e016c34f800f1d6239b47438e99098600447134019800a002400384f7002e003c39587310d7a4aec7018eb11c4e3a640b09271064e1e02002c0170012001c226800500323a3c00787310e561af41678d210366072c73684ef0e661b642b88ced0072003c398872b0d7a4d043c087ab1c063ac47138ea31c1a058425f922104620cb41328e5080333a1c004844d1d1e3acc0078e6d002e00e400380091d62071c39586d50e961b6400787310d7a13bc279869f0e661bb437786f101aa0aac96c81e5050212fc34080c91ef238ec2b785eb04350016003800f0e621cac00486bd089a13dc00b869f257600147378e911d120354155878526810016003869f0012005c27b800f0e621cac35e80191c3a001c34f8009002e003c09c81c7003600e473680d50556154400281e4803711347474019889a3a3c0078e6d26824aec3c48fcd1d0d005e6d88db3002e366c0e28009000e1bac3778f2f02b6114c22c8dab1b5214ec2619303103a465cbc597b11b31005e00480070dd61bbc00b8f2f1b61005e6d281751b610026003800f2b51001e003837b0065001e003800f00320084aac801b0012005c01a80710f121fbc37880310d4e38ac72a8163055254f40a640318dda1bac7128ead02c61a8c053805303ce0454999916715d9005e0198007001e0064010955900361bbc3788017006238946f093e301ee38040db816103fd00c639986ed0e561bbc39886f10d4e38ac3ee93e304525e9c07b82951c0e39840b082891d6d005e0198007001e006401095590036002437786f1002e38540188e2f1baa01c43c1878f255a36fcb6080f7204237c200bc2a9006e1a9400795590e56005c1ee8e1300b61ccc3d88def1c82052493840178552016c007873325b6496c3c087870f121f2c3f780ad0f620b5c141803b002e38b46dd8e170c9a388c71493ff1ba206847de403b9bda082c7024037801e1ccc7128e3d006e02b43d890211c0100ce007800904cd001e01386eb0de20c0c00780190042556400d80090dda1cac377803305520d9c1bd83dd05ba041c1ce87ed05fa48d491c92db00e2001c01a803929ba569c38287f30ff20ce49388e131ba2387cad5822905f25ee2019c00f2ab2393c70a837b006201c43c5883b1172394a018c6ed0dde1bc40188035007200cc01b8dd51c9636fc7178137034208a479392a88043008400d80091b420aa402f80191b5e36740fd8db28053077c02f86ed0dd61bbc378831d177a2f140a6955d178e0434029805103e62f341d3958c8043006c00c8daf0d4e36d200dc019001e39ac6d195590012008400d810b1cc600a413186ef0dd6029c02986f1029a003c37681fd1ce20bfc0f38abb188e0c7a014c00f02f639b200dc00f003239ac6d195590036003c1bd8e6280370084007801b0f0e1f2c0148df5001e39b437786eb0ab616b40ed8e188053003c73191c9042639b2010c01b0f061e3c00780211bae058c70c402182b6003c37686ef0de256ac0108dc300664be40478e6509125042010c15b0dde1bc400796c101ee023200dc00f0dda1bbc378814b1cca4b6c874807124da38cc6e1803502b6375c73182292b56026ca0840098012006400780211cd600ec021801b050600a472e401b801e006400d955900120084756803b00864b6c3c487ef049a39ac3988073053a456c1f78e85256a389201dc0191cf2008600d800900aa01bc02b802100530d9c8ad40218076035c010837b0dda1bac37786f101ea008c6e9804d026e384c07b81611bdd008601086f10dda1bac05f82031b121a9c014836d068a031407a4029801e008437586ed0de202fc1018d890d4e1a8473982cd049200a41bd800f0dda1bac37786f100465b046eb40d7801e39c472182831cc1015e0378055001e006400d955900121cc41b3915b053a01cc7388e4300ae3982062c00f011b37d40b08e1880e71bb43758021252d01be02a800f04d1015e96d82a70f121fbca9a40558036002400c800f049a0154731824d1cfe008412081ed001e55643538057077a0a0436b8731296a0a546e2949921d1015e37586ed1b121ccc37787310de21474aa58e750962088a02ac24d03da0024007872b07b1006e00d824d1b49006e0048db500421bac376800f1b4600646d786a71b12293c37880bf01ba1cc41348d9f01ca5cac10182a3053a53148ad8dad07de0d1425a8da71b360aac0e18100801300246da800f0032015c00d80090c061cc475680731d72189474e84651cfe093402a40578036002400c805700de18947568eb900e701cc721824d1cfd01ce01b86a5055a0a2c2a8406f8032015c11f801b0012)))) (q (q (ReplayFast.packedGroup 6 0x11e20f81210266011c189873b005e11f4186818128150136099812102a25302023c133083e197c024802d0037006c4a789808087330c1cb8c148083018c20f964f040900f60b5800e8077044c364831e8073607420d403599a62abc09f8c28802f473c919400790565dd400381bb01fd005647e8aad0cfe2b72007c065002a003c2ab94bf24a626dcaf98553002e018c5ef8015001e01942ab94bf24a657cc4db8553002e0e6cbac8b5c802f005401a81af002e00e4214812d0bd900e6031807f057a0e6c1128b6a802f00540d7866f002e355c33881bd1aa9005e37f8015035e165400b884b109e213441f88c910d61d042d8839d025a36dca448bf310562f0200bc595002a06bc2f28039007619c400b8d091a6246c201dcc4d2386341a01cc66f037a005201ac015035e2b445618ad71556136432385ed15aa19bc0de400f802a41340318005006a019439c8015007226dc3ae95f30a9a003c5ef92d701e22f445cc8b9b027e13fc29f894310960f145e0400f800a00544db854d2be61d7401c8065001e312461d8a89185a1654a448113073620fc50a8b1b10d20e744a185b1134a308c26c8c4e801f00544db854d2be600e401a8065001e0e6c1378b5c801f1c0417e800f2da6168c2d08cf7027e522408984ff06f220f43da87fb0ee605940b391c1067617342e580d3074a040a007c701001e0094568813f037d003e00a875d001e5a0401d839703d100ee002968112862aac203803308ee0e741cd866f2fa62982007c0150eba2adc09f800e807352fc00a403580ca005469689b72be6154c2a68ad31aa634140318bef2d0252fc6254033a48627fcae14031812a2352011c39d0d0900560318031006602940198023022a0d9c00a876326e2244469d825f132e464c27397cc802b008c019803100c600d40368014806b008c08a824f116a21b41b3806300a6013c174803500fe00e40fe886517824e4cb37882b17e500e60198063175e008c08a824f115a21cc1b381e70062014c02786f5006e2f048b885cb0bea05bc0a78146806f0ba403181a704da026c08d89c2806b008c08a824f115a21cc0f38033006a07f41048217072e23040858037277a31d201bc4a90bea3214201808a806b0ba40118115049e22d443683670066014c0278865072e019c63a939319264b446514033800a00cc01b82e90062018c0118053009e09f4022974f04ee4f446258bef1aba354ca2281fd19b200e492488ad11661fd43bc95a7006a3c846af403580c600d45f7403984fa357431c8d5f0ec2022201bc03100c6008c13e8b6c806b5c143f88ad302263412019cf4900463ed408a803100c62db2018c0630062008c02986ad00fe013c9a38bd10f862f7a018c0232eb2014c027839b268e1ae45a7840312d62d72014c1fd27a1008e00280af00465d3c6ac402380c62fd41cb8ca5000a019405780231ac228640b88d6905e21d844bb92e9034a22a40bc82191a41009eae189ff242d008e03180af044a4832010c5d504fd006e272856a803319bc33880e8802f312c0d78c4e802b2c141b08bee802301649b3400f86fa3d3c7fa400980c63022003c0dd03a616da002c007001e1cac39886bd0012001c00286ed0dae1b5437586ef00223acc04080471cf6378c12a862b00450046002801504b6004200ac007000a115cafc81730e661bb439586eb0dde1cc473f8023008e0c2a008c00508ae1174003801500223ae200ac007000a115cafc845d08be05cc00786ed0dd61bbc0118255008e036c1aa8dd30f3e3772008c0051d3a3a4c721825521623952004c0050012117c00280091c063ac422a8eb3000e3ad474c95f9002100260048015000e003c002845d08ae3a3474e8e671d3e37f474d8e97007a1a8c156805d038a03740c68491046a371a00ac009000e003c39587310d821b543a387330dae1b6c36c8eb51cda380c2de8eb11d523a6415684c700ba071409d86a510c61d0c4828f790c0619ea004c007086a57e40048eb51c063ac475980118a7618240e74009800a1bac377845d0022156c0be8007001e3a046fb8e7d1cf239fc73a8e63055a071406e821c800f0014013825b000a0054007872b0e62117c362845d08ae009c0be8009000e1ccc37686d70daa1bac37786f106ee008c7388e43002e0a4406b864d051a12ac92e8dcc802f001400a800f0e561cc422f86c500121bb4375802702fa1b5c22e86d508ae0ddc0118e7104aa39541548e9d1d260f8c020800728823ab425b80dd1c860a74a64864d0052122c75340159d66001c0138005002e095400a4017800e001422a8451001e1cac39886c50dda1bac73680171c7d00260038027000a003c376872b0dd61cc412a80091cda38fc759801508aa114436280179d523a3c35385eb1b1100567288eb30dae1b543758e990c5e0832004c02700121bbc375855b000a117c008c72b28ad0026002817d0029001e01380050dd61bbc003800900221bbc02980050e661bc436c81b50a16378c0d085711d663ac40f3829a802b05dc6f14009800e1bbc01380050dd60024008c17d0ab50026399810b0356001c004800508aa116c75981e72796380c74c8e271d623a3c29d933709860332004c00f0dda1cac3988e6d1d52518c3628eb30d4e079c08a8d70800f0014399872b0b86117c2e04005804e005c02d8009000e) (q (ReplayFast.packedGroup 6 0x54bac8001188e005c02d87f11a861c7445588b522c61fe44368261003a00ec01c8069242e16544158c268077008c64b8cb90b2a013201cc0630046057200ec023293a068c62a40178312004a00ac04b28be5d64174805300c6008c1a58017072e2f8c00a8008802f012cbac82e900a6008c64b8cb9002b56cc1ce89c28027004cbac801d0026018c1368023003a00e401d801703ce093c01e801515d100f600b8039007600f400982812a52093c45a886d11661de40f38023025231e44d780071969005e01d8023003a014c00b88ad00aa01d457480711a3501d602a802300a6007401c8017116a21b4456803b00ea01c413040758046014c01c8017116a21b468f8025198e20ac2ca8cfa80e320fc03b81132c12507427e93ad001d015601c802300a6007401e807700c60d2c60e8c89153a32e4b408c96807b0e5c03b403b8046007400982e900ee018c333876100aa4e4c454836728e213ac01d839701d500ee3b0894f07b900e602d8012803b004cbac8077072e004c174837b07ae0e749ed805328be008c9e08217003a32e403395b3192d00760c981810151004e0298013003a2d6c0438025007200eca98821f03fa01dc03191cf115a486c3fa86b92b4e10640858903277201d4007401d873601da009c03b0df601dc38e8039065a54c40fe831f02164dcc1cb839b010e1c5c32e85d500e200740098a63277200f2038c03b065a01dc029801d2cf900ee01c807700a600ec0f386b908060e6c58b8b2512d62c6201dc039017601dcb0a80392a6207f4029807707362c940389249115a00ec18f8a5b02160072043c6ad007301dc011803916a502060318023209100e603b80870072014c38b802300ee0e6c00b88ad107e2924159403980ee008c085811301120e6c532801d81020dec0bf811d0f32007401c408980ee021e0118045237501de0318053010e2f7403b806301762e9c37d871d115a20fc04f800f0d265422043c0772eb2018c043921b00ee018c043808902d201fc0468981073a56cc5e7408d8cba02f2044c6ad00ed021e03b86ad00ee018c04380b300fe022404f800e81131bd48e788ab22c619d445a886d115a215441f80230b1e5074abf950910561a5a03bc05300c6008c210800900ee01fc3e18be280ef01dc031802300b6412203bc05300c6008c21080091e262e7c0c38be301e6458427f88ad115620fc424851b2196042c03b408780a60bbc17a93930046002432d9291134101d64559163115e586476f928480db197c147830d13010136011882b18f100de2ed8089011900c62ed80b7018209cc1b8402386d20454011915d006e00c413e81e7049e22b443980532c0231f464080d918f601340fe85ef0d9a1bd441f851b021626f45d49373042207a2026c08705d24302018c02303ce12a4011803100c60e0c01b8087072e016c169834a8063014c0118037010e093c456883f10e6079c1cb8bcd060e10e44de889103fa083c0858a4d00da50740268cf0804700c401b915d1996008c638839706e5008e0298ccf01b2332404384750046246a018c08f061e021c12788ad10aa21cc0f393b3006201cc0c5807503fa003c23695430bdd023e12788b30ef2079c8ae806328d2021c02d80a3119e497c156866f09b2023c456882d0502198499e846d26ca56f4249408f80c6322c8ae806300a651a406c9770809b003c389804c811b0264026408984ea284a01bc115049e22b443981e7010e1794174809b10ca07f42fa827d0806512c01b4087822a4574043808900c609f4765408b8ade003a044c08b022a0d9c031808703ce1c5c789827d011e02341cb8067166613640448c34811f014c043811501b20e5c59c408d822a093c459877903ce1aa4337808704fa022c2568a0b0229022e08a806300a6021c12788b30ef2079c38b8b1101b22c2c04586a90cde282a045c0631e2607841b384d915fe0226000814f11ad021e15c811480e31bd437d8b2480db17242f74021810e0082032c06d00e2018c6038d45008a318c17e808900b6003c330827700ca363437f8d73011619bc32a846d26f61724320408b8a06479c36588c303162154a3c844480cb01c43ab94a100c60194603408980e2018c60380732a3d01be3b0806e80db01b465b4077a772003a03ac5b50ee101b61cb806c80e706742be827707260ac4949894e80e32e0c03196fe80df199c02a406d80c6301a034c397001101961cb8053196d010633685810081001e41588cf24be131c1568006800b00144e8405f800a01a202ec0051315016e002974e80af00140c24055800a4d6a028c00525bd013e002974c809b00145104049800a4c2a023c00522e901060029356805b00148cd401b800a1cda000d65123be0d6400080530002161420f802d0a66593c03b40018b0a107c016853109fa0004020964f03c6006c75d800f05b2043c0d880970136290c023939103de012402683f50262089c09f83812c7a5c9c922948f1f023f844dd8cbf09761374bc0404d80ce316c69e87771b01012608a8017115a2154b4f8564808f006c2c2802d008206c404d8046805b0d640248135083e006c020865f005a0a1420f80490cbe00b409a801b075d00b6016858501360494ab94049883e012432f804c809304cc090801b01360d8a023c285075d006e023841f0cbe01248e696e10035) (ReplayFast.packedGroup 6 0x6401c800b0042001c00a818b0192163ca1480bd2d95005600580190042001c0318039011e007c2809429017a574c2b1809501821c042e580152b0650b200ac039011e01fc3ec8094801b574c005812f003e003405c81ab19c6513400a839100a2041400c80b70e2a009409081930ab64452012c181005e015c1f98082802b0064013400d8032574c005801f035a06ac671810b007e11b4393800d016a024c06f93df005600541c88051016e05648e583ab014e28acbca810e802b002c00c81ad19c600fc393800d01be007c04993df01c211b40d5810b2ba60104028839d016e48648e583ab014e28ac0358055002a009405784d922a5010618482fb035a1c9c1f883f708c600ac005846d2ba60e4c1eb864d26ee5b0c05b8803268e030400385cb0186012402080ff112a1364052400d825e003404e8293062e0d5a01fc1ab19c606b4097801f0086038c07080df00ba014401f873b01fa03ac1f983f908c900fe00c803f20aa0e2c67181ab003e018407b8193014e02dc1d5406180ae060479586510c46099a02ec019035a06ac6718043025e54b41c889810dca0c5c02e96c3063207dc501405d872206ac05a81ad01c20f5c99a937700f9010e0058019013a0a4c013c6e7004e240a01fc27b072a0e4c37295ea80330064014c0c9003f02cc097800f19c600a2007c0c70196003a00cd14500b20edc03080190792033a00cc00b25020b448a2805900c219bc01f80192d3a011417d8ef10182001c2e5801f0d56225c43988a32a9a1c14062403f85ce040200cc501003100a6009802e8033035c046400b88f6016c00c80c904ee11141c980e50015006600c827727660e4c37280a8803300a40c58043007e01e4330827700321b2c052403f808a00a42c781950316198413b805d05325f4c236866f2746216c464873d007e0304ba481d680bb16d40544049816e01c406684f080530124014827702da0e4a024c029032a09dc2ed81d7260202444bf92b28053010c1128007009201d4060806900ee044c10a805d112e21cc014954c80bb09dc02e86610d52497c33782d101421fda024c2770cc2026c2c4944500920ada08cd4490181044e03b84d900d1040e081910680df001c00f806e81f73c3c04e40d182263c44be685830ec6046407d80d08233413402d8106822b0e5c0514113809e413403182e9017e1cd417187632f9a03ec274410f811e04361cd808c820f018c05f4103a21e157c81a410180c603fe077830281eb021404540f387360202078c39b010d03be1cd8088816f02dc034858b00e1030e0618098806f1d8401b8127052503ae2ae851281d315740cf400f8aea003a072c483001d032e242800e8193067400740c78a1e003a059c57d001d02162bc800e80831bfc32040378ec251c2018c0d90191009e2f081f8800b032cbac800700720014007805b00fe163c013809909b222540608661006211b499e866f004e03a404c4031813201fc26c807f001e594c0514027800a003c01c804100fe0004042808e800b001404c802708fe00c43ce80370dce5d943f54027800a026401c9759000e030423f975f27b219f2002d759000e00e424480e50166025c2be805b00fe03a433793e925fa1984139933d090a120c07580c70146065c67181ab0a2200bc00280950242009c04740eb89060a1a074c05b00fe136401c85ed0145039604c9759000e00e4060805b00fe136444a85950145037626c8098816702cc065c043060502ce3308277050202cc112800700b65d2423d93d100fe032c01c81fd0466030206dd1e70145036602180be81870e6c04f406f872e013202ec31704d5010e03180d900ba09cc1928af7018609dc8be80c105e21d8402d806f07ba003c1ce8351008501768be80c105e21d8402e806300b601bc1ee800f15ee1efc10c839d008722a401f84d5069641f4021405d81b2017433388a106ca55f432a85e100de1624275848681b30bc43b0866728b501960cd800e800f001c0324043800e010a00cc0070031035e003824681ab001cbc1406b800e01aa053c007014d033600382ec8193001c78640c5800e07d2060c00705c102fe00383ae817b001caae40bb800e217205bc0072c6502ce003896e815f001c67f40ad800e3272052c0071a79028e0038be8813f001c5a44099800e2f2a04bc007177102560038ba4811f001c5ed408d800e2d62044c0071719021e0038b7c8103001c5c84079800e35f203bc0071b2901d60038cf480e7001c6614071800e3542034c0071b0101560038d2880a7001c63f404d800e32fa01ec007184100ee0038c8e8073001c60a4023800e2c8a00ec00716cd005e0038b0e802b001c6924013ae96003a004c509001d001e00b80131dee0054031800905d2016c00383b1138604aa003c0130012016c14080530046000462381890e3a22cc45a877910da098401c801d147e35d467580071b1500e602980230026002462381890e3a22b43fa82e9002a018c38b866104ee5444ba481fd019602fc3bd80792b4d0076004805b002a014c38b807305b21dfc9bc94e08013004c9be8013002a0114029953f002600040118063001e007401c8b9f028600245e286fb0b1e13648d240398026000400e800f00c6008cb6e839b17024a745a1401d8046018c5bb4015802a005e9a38012802b020402980130046))) (q (ReplayFast.packedGroup 6 0x3b4004910f21fa4444306801e8013000400194350032578410381cf003e1b0c88d86a10011006600094351d9a3cd401a8141003216bc9628203168100667a090250382416a009c9e500010046000875d07be0ba4000875d07b6004c1c68007002250f41ef82c1002a006c39a801880370004a5a86dd28a100660008013033203240038011297e57cc7c5943d209a003c0318153002e3afc00593e3057d005e0028efd20c23fd4069897a802700043ae83db07be0b04000836f286a4902006c00100c6001c007904d2be601fc0a68013002e2ef40068bcd08520064a1e8bc70ce218445e440198002018c00b800f2be60534826807f000e2ef4009800d179a10a42ca84ff128e0dac5ca813f0702523c8d89273175212ec4258851109a0e941d3883f10aa1ee443597e902aa02c441a87c109c244fc0598a490b664ae435080c9240e3ec200bc001294a00040098063209a01fc0038015002e2f745ec84d90c8e54e45eb4017800241340318015002657cc0a6807f0eba005c00c86b90cba100c00d919f0b1620f4b58884909b25aa45d140198002005c00984ff209a018c00a95f3029a01fc00c84d9004254e400e40218002018c826807f09b2004c323916b181100765d08c0f0b2a523a00cc001002613fc03195f3029a413403f8c13180a2e8c2ca91b6802f52fc00040158c220002009c0010c22018c0038bcf001e2efc0098403080e1ae45f140138002018c5f39539039e0004031904d00fe003c5df84d90eba0df4a1a8beb0712187c5f1858f0cba006a007c63300010036a5280008017018c00396cc8013182ca3e96b30155001eb288000800b0014bb38ae4800b167c2c78ac48003002c0318001002a1d5c2c28012800303440068063017e008c0318009016e00340038005001600040318017072e04f403380ad007a00940c780a68013003403180bf00160064065800d00c6008c0008009119a001c0028085240e14941cb801700ce02b403980250bda19bc97e802f290601940908108800f001c108804a800f0344011801d00164d1c0038001002a03040318017001e00141cb800d004a035444a401d8016000400a806300720e5c0068072802710bc0094019801203d2009d2cb001d002e031800b001a02fa005c00b003a110c00a400b80160054343831b0eae011c007400b8042006402d800b072e019c039803b0052048c3358025004e004ca4d40298032002c1cb803b00e6016c03382e9000e00a4029802b014e0dec1eb839d006602b2015c0070032002c1cb803b0052014c203802100b601cc03394bb107e21a406a882a80530064005831b04da0ba443282170cda026c198858906f6039c9de8f2713ea03e451d80e902a2031c04540198636006405f402580ce136402940218042008e031800d01b10086031801786060064018401580420e0c03180bf00420e5c3ab82d5014e009401180170b5a0ef41738063002a023c04a84ff291e162c330801a804b018c08a80208047161c3ab80210706018c02f80be802f018c00b802300b601fa00dc0b30035008e1cb8020802f005c010c00d020e11ec02d86610042014c8a2803b00b21d5c031809705ce013403381f1014e5a6441f8c69264a5d6403740218cc202cc016401f839e167c915401d80c60012007c00f017d005e1c18106801b003c32e800c802b008c03f400d809e005400f800c802b4d1c007c00d0736034408f8017003a0054007800b008a3bdc01085030b16018c04a948f004703741814021a76a029a00ac01d01a2001c03180a3017a023c04c919f107e21a4010865b0029008603f830322d61364060969d2c7e00e200ec0d10002007200fc39b0029007632f801e80330e6c006401780c6028a006c0d1004a13540068761002e43cc060401780160034a14809f002e023400e80190042001c20380450046020438080290a02172c015818b285a0bec01b402b80160034a14809f002e023400e80190042001c2038087005202042c796ca801b009426a800b003a00640408029002e02340228023010e02ec2c4806d03a20032012c00b010e00a400e80190102163c00b808d004a027c2c49429001a062c9d393ee804b002c00e8019010200a400b808d010e009400381170112009e2c796b10c3e100c08c40258016021c014801d003202042c78017011a101cb58401d8052005c005865f0cb6197404f80bb000e0234043801d0b1609c200bc017268e001a00bc00b0002003c02293b5014e009400b80c0801f03240048591001d005e2e5800b008a008c031801705fa021c0a2801c804b002c0228001276a029c0438ef70176008cb4e8081004a003c2c7818f0039003e2c380c9001e04bc82b81aa804b009406480090b210096005969d0102011400093b5014e021c77b80bb0046163c012859109fa523c00e4025810e008c053818b2c7a007200fc589003e50a4006401f802a002c078801500160064079942900160054077800b002a0434014858f001601140ca818b281e215c42d884111920e6cb4c95810046029c060924706f604441ce85fe802b018c01480190072023c03f8015003e163c1818589001a062c0ca940f10b62324ac080c100f6044200fc063011e140403f80190072163c00a83030132136430f882b2d220304433846d0bb6458c328866f01b50056031807f011e) (q (ReplayFast.packedGroup 3 0xf7ca1e801306de000c92e829708d203ea001c001002206a482694350026003c3ae8f0f289a02cca2795f306de3d3c1ef83db002a001c0018017000a58b2001c0010eba0dbc160943d2be6002c1248003209a50d4a2886dd00c626dc004800d003e006415f8d33079a18342fc844f2929006626a845d04b23d1484390831f8a1244b62400dac5a0eaa004c001286a00240068207003e0eac22f910e801b115c2298ef8801308b4af08102800f00043ae836f07b60f7c160943d2be600440d4800b0492000c82694350026003c787944d0166513ca2886dd1e9e00540068063000e26dc0fe82bf0bf6115c22f845d1efa) (ReplayFast.packedGroup 0 0x20df4000800f0eba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36623 : (runProg 6 (evenMask 217) (s36623,get4 s36623 0) p36623).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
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
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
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
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h64 h69 h78 h80 h84 h96 h100 h107 h111 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36623 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,(R Z7270 u116 116),(R u1 Z3 1)⟩,⟨Z873,(R Z4610 u107 107),Z873,Z873⟩,⟨Z1706,Z5402,Z1706,Z1706⟩,⟨(R Z2612 u116 116),Z6214,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3793,(R Z7520 u116 116),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1076,Z4797,Z1076,Z1076⟩,⟨(R u117 Z1909 117),Z5541,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2852 117),(R Z6566 u28 28),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4027,(R (R Z7751 u28 28) u111 111),(R u65 Z427 65)⟩,⟨(R u57 Z1244 57),Z5198,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2089 57),(R Z5760 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3031 57),(R Z6847 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z594 u80 80),Z4330,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u84 Z1440 84),Z5300,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u126 Z2388 126),Z5852,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3351,(R Z7050 u111 111),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3651,(R (R Z7290 u111 111) u116 116),(R u65 Z23 65)⟩,⟨Z907,Z4650,Z907,Z907⟩,⟨(R u100 Z1750 100),Z5429,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2656,(R Z6322 u80 80),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z304 7),Z3833,(R Z7591 u28 28),(R u7 Z304 7)⟩,⟨(R Z1127 u94 94),Z4823,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1956,Z5560,Z1956,Z1956⟩,⟨Z2884,Z6654,Z2884,Z2884⟩⟩,⟨⟨(R u78 Z473 78),Z4211,Z7776,(R u78 Z473 78)⟩,⟨Z1322,Z5219,Z1322,Z1322⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5780,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3107,Z6894,Z3107,Z3107⟩⟩,⟨⟨(R u78 Z683 78),Z4382,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1568,Z5322,Z1568,Z1568⟩,⟨Z2418,Z5978,Z2418,Z2418⟩,⟨Z3388,Z7157,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,(R Z7384 u44 44),(R u1 Z44 1)⟩,⟨(R u84 Z948 84),Z4691,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1790 u36 36),(R Z5476 u107 107),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z6390 u111 111),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z330 71),Z3881,(R Z7631 u111 111),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),Z4867,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1993 7),Z5585,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2928,(R Z6744 u44 44),Z2928,Z2928⟩⟩,⟨⟨Z509,Z4257,(R Z7831 u111 111),Z509⟩,⟨Z1372,Z5261,Z1372,Z1372⟩,⟨(R Z2213 u44 44),(R Z5802 u107 107),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6936 u28 28) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4417,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u96 Z1589 96),Z5365,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R (R Z2503 u80 80) u111 111),Z6054,(R (R Z2503 u80 80) u111 111),(R (R Z2503 u80 80) u111 111)⟩,⟨Z3446,Z7203,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3754,(R (R (R Z7450 u28 28) u80 80) u111 111),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4776,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R u100 Z1865 100) u116 116),Z5496,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z6486 u116 116),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z3991,(R Z7714 u44 44),(R u71 Z363 71)⟩,⟨(R u96 Z1210 96),Z4886,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2053 u36 36),Z5736,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2957 121),(R (R Z6783 u28 28) u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z551,Z4290,Z551,Z551⟩,⟨(R u84 Z1422 84),(R Z5279 u107 107),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2313,Z5826,Z2313,Z2313⟩,⟨(R u126 (R u96 Z3305 96) 126),(R Z6996 u28 28),(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩,⟨⟨(R u1 Z817 1),Z4567,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1659,(R Z5383 u107 107),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6150,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3519,(R Z7235 u111 111),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3611,(R Z7275 u111 111),(R u1 Z7 1)⟩,⟨(R u84 Z891 84),(R Z4619 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1730,Z5407,Z1730,Z1730⟩,⟨Z2619,Z6246,Z2619,Z2619⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3800,(R (R Z7527 u28 28) u44 44),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u30 Z1084 30),Z4805,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z1924,Z5545,Z1924,Z1924⟩,⟨Z2856,(R Z6590 u111 111),Z2856,Z2856⟩⟩,⟨⟨Z436,Z4039,(R (R Z7755 u28 28) u44 44),Z436⟩,⟨(R u121 Z1268 121),Z5202,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2115 121),Z5765,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3045 121),(R (R Z6879 u44 44) u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z598 u80 80),Z4339,(R Z598 u80 80),(R Z598 u80 80)⟩,⟨(R Z1473 u61 61),Z5305,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z5860,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3357,(R (R Z7078 u44 44) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3670,(R (R Z7304 u80 80) u111 111),(R u65 Z31 65)⟩,⟨Z915,Z4662,Z915,Z915⟩,⟨(R u100 Z1754 100),Z5459,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2660 u116 116),(R (R Z6338 u80 80) u111 111),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z310 7),Z3854,(R (R Z7595 u28 28) u116 116),(R u7 Z310 7)⟩,⟨(R u7 Z1135 7),(R Z4850 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1969,Z5566,Z1969,Z1969⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6674 u44 44),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u78 Z479 78),Z4221,(R (R Z7792 u44 44) u116 116),(R u78 Z479 78)⟩,⟨(R Z1339 u94 94),Z5225,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2177,Z5788,Z2177,Z2177⟩,⟨(R Z3123 u116 116),(R Z6898 u111 111),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),Z4390,(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R Z1574 u32 32),Z5329,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2426,Z5998,Z2426,Z2426⟩,⟨Z3415,(R (R Z7167 u44 44) u111 111),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,(R (R Z7401 u28 28) u80 80),(R u65 Z64 65)⟩,⟨Z969,Z4703,Z969,Z969⟩,⟨(R u100 Z1797 100),Z5481,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u117 Z2757 117),(R Z6410 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z334,Z3885,(R Z7647 u28 28),Z334⟩,⟨(R u71 Z1171 71),(R Z4871 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2007 71),Z5712,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2940 57),Z6752,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z518,Z4270,(R Z7839 u44 44),Z518⟩,⟨Z1378,Z5266,Z1378,Z1378⟩,⟨Z2280,(R Z5808 u107 107),Z2280,Z2280⟩,⟨(R Z3259 u125 125),(R Z6957 u116 116),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u71 Z742 71),Z4531,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1595,Z5370,Z1595,Z1595⟩,⟨Z2507,Z6082,Z2507,Z2507⟩,⟨Z3471,(R Z7213 u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3759,(R Z7469 u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4782,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R u100 Z1869 100) u116 116),Z5502,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R u126 Z2815 126),Z6510,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4007,(R Z7734 u28 28),(R u71 Z370 71)⟩,⟨(R u96 (R u84 Z1219 84) 96),Z4891,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨(R u100 Z2061 100),Z5741,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6808 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4301,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u96 Z1426 96),(R Z5284 u107 107),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5835,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3319,(R Z7012 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z825 1),Z4583,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1672 1),(R Z5388 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2570,Z6166,Z2570,Z2570⟩,⟨Z3545,(R Z7248 u28 28),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3633,(R Z7279 u44 44),(R u1 Z14 1)⟩,⟨Z897,Z4627,Z897,Z897⟩,⟨(R Z1736 u36 36),Z5415,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2626,(R Z6286 u116 116),Z2626,Z2626⟩⟩,⟨⟨(R u78 Z287 78),Z3824,Z7551,(R u78 Z287 78)⟩,⟨Z1103,Z4811,Z1103,Z1103⟩,⟨Z1937,Z5550,Z1937,Z1937⟩,⟨(R u117 Z2863 117),(R Z6618 u111 111),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z455,Z4046,(R (R Z7761 u28 28) u116 116),Z455⟩,⟨(R u121 Z1276 121),Z5207,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2128 121),Z5769,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3057 121),(R Z6886 u80 80),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z623 u14 14),Z4347,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5312,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2405,Z5867,Z2405,Z2405⟩,⟨Z3375,(R Z7104 u111 111),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3675,(R Z7355 u28 28),Z35⟩,⟨(R Z938 u20 20),Z4671,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1758,Z5467,Z1758,Z1758⟩,⟨(R Z2664 u116 116),Z6354,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3861,(R Z7614 u44 44),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),Z4856,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1976,Z5571,Z1976,Z1976⟩,⟨Z2912,(R (R Z6690 u44 44) u111 111),Z2912,Z2912⟩⟩,⟨⟨(R u78 Z483 78),Z4235,Z7822,(R u78 Z483 78)⟩,⟨Z1355,Z5229,Z1355,Z1355⟩,⟨Z2187,(R Z5793 u107 107),Z2187,Z2187⟩,⟨(R u126 Z3204 126),Z6905,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),Z4398,(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨(R u96 Z1580 96),Z5333,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6014 u44 44),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3428,(R Z7186 u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3724,(R (R Z7430 u44 44) u80 80),(R u65 Z68 65)⟩,⟨(R u84 Z1001 84),Z4722,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u100 Z1848 100),Z5486,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6434 u44 44),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),Z3943,Z7668,(R u7 Z338 7)⟩,⟨Z1182,Z4876,Z1182,Z1182⟩,⟨(R u71 Z2019 71),(R Z5718 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2947 57),Z6759,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z540,Z4275,(R (R (R Z7849 u44 44) u111 111) u116 116),Z540⟩,⟨Z1386,Z5270,Z1386,Z1386⟩,⟨Z2284,(R Z5816 u107 107),Z2284,Z2284⟩,⟨(R u126 Z3291 126),(R Z6978 u44 44),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z765,(R Z4554 u107 107),Z765,Z765⟩,⟨(R u96 Z1639 96),Z5374,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u57 Z2522 57),(R Z6110 u80 80),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3489,(R Z7223 u44 44),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3775,(R Z7482 u80 80),(R (R Z164 u20 20) u36 36)⟩,⟨Z1051,Z4788,Z1051,Z1051⟩,⟨(R Z1894 u53 53),Z5532,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2830,(R Z6526 u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u1 Z392 1),(R Z4014 u107 107),(R (R Z7739 u28 28) u116 116),(R u1 Z392 1)⟩,⟨(R u96 Z1223 96),Z4896,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u100 Z2069 100),Z5746,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6819 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z580,Z4306,Z580,Z580⟩,⟨(R u96 (R u84 Z1431 84) 96),Z5289,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R (R Z2344 u111 111) u125 125),Z5840,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3326,(R Z7023 u44 44),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z845 65),(R Z4590 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),Z5392,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2584 u58 58),Z6182,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3551,(R Z7252 u28 28),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,Z7286,(R u1 Z18 1)⟩,⟨(R u84 Z903 84),Z4641,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 Z1741 100),Z5421,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2635,(R Z6306 u80 80),Z2635,Z2635⟩⟩,⟨⟨Z292,Z3828,(R Z7578 u28 28),Z292⟩,⟨Z1121,Z4818,Z1121,Z1121⟩,⟨Z1951,(R Z5554 u107 107),Z1951,Z1951⟩,⟨Z2868,(R Z6638 u44 44),Z2868,Z2868⟩⟩,⟨⟨(R Z462 u14 14),Z4197,(R (R Z7765 u28 28) u44 44),(R Z462 u14 14)⟩,⟨Z1282,(R Z5213 u107 107),Z1282,Z1282⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5774,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6890,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z631 78),Z4362,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5318 u107 107),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2409,Z5958,Z2409,Z2409⟩,⟨Z3382,(R (R Z7133 u28 28) u44 44),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,Z7377,(R u1 Z39 1)⟩,⟨Z943,Z4683,Z943,Z943⟩,⟨Z1782,Z5472,Z1782,Z1782⟩,⟨Z2671,Z6374,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z322 71),Z3866,(R Z7624 u111 111),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),Z4861,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1986 7),Z5576,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2924,(R Z6710 u116 116),Z2924,Z2924⟩⟩,⟨⟨Z493,Z4249,(R (R Z7827 u44 44) u111 111),Z493⟩,⟨(R Z1364 u28 28),Z5234,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2204,(R Z5797 u107 107),Z2204,Z2204⟩,⟨Z3211,(R Z6913 u44 44),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z713 7),Z4411,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u96 Z1584 96),Z5338,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2491,Z6034,Z2491,Z2491⟩,⟨Z3439,(R Z7197 u80 80),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z88,Z3738,(R (R Z7446 u28 28) u80 80),Z88⟩,⟨(R u84 Z1008 84),Z4768,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u100 Z1855 100),Z5491,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6450,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),Z3985,(R Z7684 u44 44),(R u7 Z342 7)⟩,⟨(R Z1205 u20 20),Z4881,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2044,Z5726,Z2044,Z2044⟩,⟨(R u121 Z2952 121),Z6763,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z545 u107 107),Z4283,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1391,Z5275,Z1391,Z1391⟩,⟨(R u100 Z2288 100),Z5821,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u126 Z3301 126),(R Z6990 u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),Z4559,(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u96 (R Z1654 u94 94) 96),Z5379,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R u121 Z2542 121),(R Z6130 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3503,(R Z7228 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3782,(R Z7491 u28 28),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u117 Z1062 117),Z4792,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1900 117),Z5536,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2846 u53 53),(R Z6550 u28 28),(R Z2846 u53 53),(R Z2846 u53 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4022,(R (R Z7745 u28 28) u111 111),(R u65 Z418 65)⟩,⟨(R u96 Z1228 96),Z4903,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2076,(R Z5754 u107 107),Z2076,Z2076⟩,⟨(R u57 Z3021 57),(R Z6843 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z587,Z4311,Z587,Z587⟩,⟨(R u84 Z1435 84),Z5293,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2380 126),Z5845,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3335,Z7042,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z856 65),(R Z4598 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1700 65),Z5397,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2607 u116 116),Z6198,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3572,(R Z7256 u28 28),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3608,Z7272,(R u1 Z4 1)⟩,⟨Z882,(R Z4614 u107 107),Z882,Z882⟩,⟨Z1712,Z5403,Z1712,Z1712⟩,⟨Z2613,(R Z6218 u44 44),Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3794,(R Z7523 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,Z4798,Z1077,Z1077⟩,⟨(R u117 Z1911 117),(R Z5542 u107 107),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2853 117),Z6574,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4030,(R (R Z7752 u28 28) u116 116),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),(R Z5199 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),Z5761,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3032 57),(R Z6866 u111 111),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z595 u80 80),Z4331,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1447,Z5301,Z1447,Z1447⟩,⟨(R u126 (R u78 Z2390 78) 126),Z5854,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3352,(R Z7051 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3661,(R Z7292 u116 116),(R u65 Z25 65)⟩,⟨Z908,Z4651,Z908,Z908⟩,⟨(R u100 Z1751 100),Z5456,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2657,(R Z6326 u80 80),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z305 7),Z3835,(R Z7592 u28 28),(R u7 Z305 7)⟩,⟨(R Z1128 u94 94),Z4824,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1957,Z5563,Z1957,Z1957⟩,⟨Z2885,(R Z6658 u44 44),Z2885,Z2885⟩⟩,⟨⟨Z476,Z4213,Z7777,Z476⟩,⟨Z1328,Z5220,Z1328,Z1328⟩,⟨Z2166,Z5781,Z2166,Z2166⟩,⟨(R Z3118 u116 116),Z6895,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u78 Z685 78),Z4383,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1569,Z5324,Z1569,Z1569⟩,⟨Z2420,Z5986,Z2420,Z2420⟩,⟨Z3390,(R Z7159 u44 44),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3712,(R Z7388 u44 44),(R u1 Z45 1)⟩,⟨(R u84 Z950 84),Z4698,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1791,(R Z5478 u107 107),Z1791,Z1791⟩,⟨(R u117 Z2748 117),(R Z6394 u116 116),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z331 71),Z3882,(R Z7639 u44 44),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R Z4868 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1995 7),Z5586,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2929 u116 116),(R Z6745 u111 111),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z512,Z4258,(R Z7833 u44 44),Z512⟩,⟨Z1373,Z5262,Z1373,Z1373⟩,⟨(R Z2214 u44 44),(R Z5804 u107 107),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3246,(R (R Z6942 u44 44) u80 80),Z3246,Z3246⟩⟩,⟨⟨(R u7 Z722 7),Z4418,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1590,Z5366,Z1590,Z1590⟩,⟨(R (R Z2504 u80 80) u111 111),Z6058,(R (R Z2504 u80 80) u111 111),(R (R Z2504 u80 80) u111 111)⟩,⟨Z3447,Z7204,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3756,(R (R (R Z7451 u28 28) u80 80) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4777,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u100 Z1866 100),Z5497,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u126 Z2809 126),(R Z6494 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z364 71),Z3993,Z7717,(R u71 Z364 71)⟩,⟨(R u96 (R u84 Z1213 84) 96),Z4887,(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨(R Z2055 u36 36),Z5737,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2961 121),(R (R Z6789 u44 44) u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z557,Z4291,Z557,Z557⟩,⟨Z1423,(R Z5280 u107 107),Z1423,Z1423⟩,⟨(R (R Z2316 u46 46) u61 61),Z5827,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u126 (R u96 Z3306 96) 126),(R (R Z6997 u28 28) u44 44),(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨(R u1 Z819 1),Z4570,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u1 Z1663 1),(R Z5384 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6154 u44 44),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3521,(R Z7238 u28 28),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3613,(R Z7276 u116 116),(R u1 Z11 1)⟩,⟨(R u84 Z892 84),Z4622,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1732,Z5409,Z1732,Z1732⟩,⟨Z2620,Z6266,Z2620,Z2620⟩⟩,⟨⟨Z247,Z3818,(R (R Z7528 u28 28) u111 111),Z247⟩,⟨(R u30 Z1087 30),Z4807,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1925,Z5546,Z1925,Z1925⟩,⟨Z2859,(R Z6594 u116 116),Z2859,Z2859⟩⟩,⟨⟨Z440,Z4041,(R (R Z7756 u28 28) u111 111),Z440⟩,⟨(R u121 Z1270 121),Z5203,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2117 121),Z5766,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3046 121),(R Z6882 u111 111),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z599,Z4342,Z599,Z599⟩,⟨Z1484,Z5306,Z1484,Z1484⟩,⟨Z2402,Z5861,Z2402,Z2402⟩,⟨Z3359,(R (R Z7079 u80 80) u111 111),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3671,(R Z7322 u28 28),(R u65 Z32 65)⟩,⟨Z917,Z4666,Z917,Z917⟩,⟨Z1755,Z5462,Z1755,Z1755⟩,⟨(R Z2661 u116 116),(R (R Z6342 u80 80) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z314 7),Z3858,(R Z7596 u28 28),(R u7 Z314 7)⟩,⟨(R u7 Z1137 7),Z4851,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1971,Z5567,Z1971,Z1971⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6678 u111 111),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z480,Z4223,Z7818,Z480⟩,⟨(R Z1340 u94 94),(R Z5226 u107 107),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2183,(R Z5789 u107 107),Z2183,Z2183⟩,⟨(R u126 Z3200 126),(R Z6899 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),Z4391,(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨(R Z1577 u32 32),Z5330,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2427,Z6002,Z2427,Z2427⟩,⟨Z3422,(R Z7169 u44 44),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3718,(R (R Z7413 u28 28) u80 80),(R u65 Z65 65)⟩,⟨(R u84 Z997 84),Z4706,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1817 u107 107),Z5482,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2758 117),Z6418,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z335 7),Z3911,(R (R Z7648 u28 28) u44 44),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R Z4873 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2010 71),Z5714,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2941 57),Z6753,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z519,Z4271,(R (R Z7843 u44 44) u111 111),Z519⟩,⟨Z1379,Z5267,Z1379,Z1379⟩,⟨Z2281,(R Z5810 u107 107),Z2281,Z2281⟩,⟨(R (R Z3260 u111 111) u125 125),(R Z6961 u28 28),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨(R u71 Z745 71),Z4535,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1598,Z5371,Z1598,Z1598⟩,⟨(R u57 Z2509 57),(R Z6086 u44 44),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3472,(R Z7217 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z141,Z3760,(R Z7473 u80 80),Z141⟩,⟨Z1044,Z4783,Z1044,Z1044⟩,⟨(R (R u100 Z1870 100) u116 116),Z5506,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R u126 Z2816 126),Z6514,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z386 u80 80),Z4010,(R Z7736 u28 28),(R Z386 u80 80)⟩,⟨(R u84 Z1220 84),Z4892,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u100 Z2062 100),Z5742,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6811,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z574,Z4302,Z574,Z574⟩,⟨(R u96 Z1427 96),Z5285,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2321 u61 61),Z5836,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3321,Z7016,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z827 1),Z4585,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1674 1),(R Z5389 u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2576,Z6170,Z2576,Z2576⟩,⟨Z3546,(R Z7249 u28 28),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3635,(R Z7280 u111 111),(R u1 Z15 1)⟩,⟨Z899,Z4630,Z899,Z899⟩,⟨(R Z1738 u36 36),Z5416,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2629,(R Z6294 u80 80),Z2629,Z2629⟩⟩,⟨⟨(R u78 Z288 78),Z3825,(R Z7553 u44 44),(R u78 Z288 78)⟩,⟨Z1105,Z4815,Z1105,Z1105⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5551 u107 107),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u117 Z2864 117),(R Z6622 u116 116),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z456,Z4189,(R Z7762 u28 28),Z456⟩,⟨(R u121 Z1277 121),Z5208,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2131 u107 107),Z5771,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z3059 121),Z6887,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z625,Z4350,Z625,Z625⟩,⟨(R (R Z1497 u94 94) u125 125),Z5313,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2406,Z5868,Z2406,Z2406⟩,⟨Z3376,(R Z7114 u44 44),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3677,(R Z7356 u28 28),(R u1 Z36 1)⟩,⟨(R Z940 u20 20),Z4674,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1763,Z5468,Z1763,Z1763⟩,⟨Z2665,Z6358,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z319 71),Z3862,(R Z7615 u111 111),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),Z4857,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1977,Z5572,Z1977,Z1977⟩,⟨Z2913,(R (R Z6694 u44 44) u116 116),Z2913,Z2913⟩⟩,⟨⟨(R u78 Z484 78),Z4243,(R Z7823 u44 44),(R u78 Z484 78)⟩,⟨Z1358,Z5230,Z1358,Z1358⟩,⟨Z2188,(R Z5794 u107 107),Z2188,Z2188⟩,⟨(R u126 Z3205 126),Z6906,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z705,Z4399,Z705,Z705⟩,⟨(R u96 Z1581 96),Z5334,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6018 u111 111),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3430,(R Z7191 u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3733,(R (R Z7440 u44 44) u80 80),(R u65 Z69 65)⟩,⟨(R u84 Z1002 84),Z4723,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u100 Z1849 100),Z5487,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6438 u111 111),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),Z3947,(R Z7669 u44 44),(R u7 Z339 7)⟩,⟨Z1186,Z4877,Z1186,Z1186⟩,⟨(R u71 Z2022 71),(R Z5720 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6760 u44 44),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4278 u107 107),(R (R Z7850 u44 44) u111 111),(R Z541 u107 107)⟩,⟨Z1388,Z5271,Z1388,Z1388⟩,⟨(R u100 Z2285 100),Z5817,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u126 Z3292 126),(R Z6979 u111 111),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z776,(R Z4555 u107 107),Z776,Z776⟩,⟨(R u96 Z1641 96),Z5375,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u121 Z2535 121),Z6114,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3498,(R Z7224 u111 111),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3776,(R (R (R Z7483 u44 44) u80 80) u111 111),(R (R Z165 u20 20) u36 36)⟩,⟨(R u117 Z1053 117),Z4789,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1895 u53 53),(R Z5533 u107 107),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2832,Z6530,Z2832,Z2832⟩⟩,⟨⟨(R u1 Z398 1),(R Z4015 u107 107),(R Z7742 u28 28),(R u1 Z398 1)⟩,⟨(R u96 (R u84 Z1225 84) 96),Z4897,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨(R u100 Z2073 100),Z5750,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z3018,(R Z6839 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z581,Z4307,Z581,Z581⟩,⟨(R u96 Z1432 96),Z5290,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R Z2345 u111 111) u125 125),Z5841,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3327,(R (R Z7032 u44 44) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z847 65),(R Z4591 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1694 65),Z5394,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6186,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3563,(R (R Z7253 u28 28) u44 44),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,(R (R Z7287 u44 44) u111 111),(R u65 Z19 65)⟩,⟨(R u84 Z904 84),Z4642,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1743,Z5424,Z1743,Z1743⟩,⟨Z2651,(R (R Z6310 u28 28) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u78 Z293 78),Z3829,(R Z7588 u28 28),(R u78 Z293 78)⟩,⟨(R Z1123 u94 94),Z4819,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1952,(R Z5556 u107 107),Z1952,Z1952⟩,⟨Z2869,(R Z6642 u111 111),Z2869,Z2869⟩⟩,⟨⟨(R u78 Z467 78),Z4198,(R (R (R Z7766 u28 28) u111 111) u116 116),(R u78 Z467 78)⟩,⟨Z1288,Z5214,Z1288,Z1288⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5776,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6891 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z632 78),Z4366,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5319,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2411,Z5962,Z2411,Z2411⟩,⟨Z3384,(R (R Z7135 u28 28) u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3696,Z7378,(R u1 Z40 1)⟩,⟨(R u84 Z944 84),Z4686,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1787 u36 36),(R Z5473 u107 107),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2677,Z6378,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z327 71),Z3868,(R (R Z7627 u44 44) u111 111),(R u71 Z327 71)⟩,⟨Z1151,Z4862,Z1151,Z1151⟩,⟨(R u7 Z1987 7),Z5579,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2925 u116 116),Z6713,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z496,Z4251,(R (R Z7828 u44 44) u116 116),Z496⟩,⟨(R Z1365 u28 28),Z5258,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2207,(R Z5799 u107 107),Z2207,Z2207⟩,⟨Z3231,(R Z6915 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z714 7),Z4413,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u96 Z1585 96),Z5339,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2497,(R Z6042 u80 80),Z2497,Z2497⟩,⟨Z3441,(R (R Z7198 u44 44) u80 80),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3739,(R (R Z7447 u28 28) u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1010 84),Z4769,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u100 Z1857 100),Z5492,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6466,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u7 Z343 7),Z3986,(R Z7690 u28 28),(R u7 Z343 7)⟩,⟨(R Z1206 u32 32),Z4882,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2045,Z5727,Z2045,Z2045⟩,⟨(R u121 Z2953 121),(R Z6769 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z546,Z4285,Z546,Z546⟩,⟨Z1392,Z5276,Z1392,Z1392⟩,⟨(R Z2291 u107 107),Z5822,(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨(R u126 Z3302 126),(R Z6993 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z783 u32 32),Z4561,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u96 (R (R Z1655 u80 80) u94 94) 96),Z5380,(R u96 (R (R Z1655 u80 80) u94 94) 96),(R u96 (R (R Z1655 u80 80) u94 94) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6134,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3505,Z7231,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3784,(R Z7508 u44 44),(R u84 Z184 84)⟩,⟨(R u117 Z1064 117),Z4793,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1902,Z5537,Z1902,Z1902⟩,⟨(R Z2848 u53 53),(R (R Z6554 u28 28) u44 44),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4023,(R Z7748 u28 28),(R u65 Z421 65)⟩,⟨Z1235,Z5193,Z1235,Z1235⟩,⟨Z2080,(R Z5755 u107 107),Z2080,Z2080⟩,⟨(R u57 Z3022 57),(R (R Z6844 u28 28) u44 44),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z588,Z4314,Z588,Z588⟩,⟨(R u96 (R u84 Z1437 84) 96),Z5295,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R u126 Z2382 126),Z5846,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3337,(R Z7043 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z859,(R Z4599 u107 107),Z859,Z859⟩,⟨(R u65 Z1701 65),Z5398,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2608 u116 116),Z6202,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3574,(R Z7263 u116 116),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3609,Z7273,(R u1 Z5 1)⟩,⟨(R Z885 u20 20),(R Z4615 u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1720,Z5405,Z1720,Z1720⟩,⟨Z2616,(R Z6222 u111 111),Z2616,Z2616⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3795,(R Z7524 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,Z4799,Z1079,Z1079⟩,⟨(R u117 Z1914 117),Z5543,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2854 117),Z6582,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4031,(R Z7753 u28 28),(R u65 Z430 65)⟩,⟨(R u57 Z1250 57),Z5200,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2097 57),Z5762,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3033 57),Z6868,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z596,(R Z4334 u107 107),Z596,Z596⟩,⟨(R u30 Z1450 30),Z5302,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u126 Z2391 126),Z5855,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3353,(R Z7071 u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3663,(R (R Z7297 u28 28) u80 80),(R u65 Z26 65)⟩,⟨Z909,Z4654,Z909,Z909⟩,⟨(R u100 Z1752 100),Z5457,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2658,(R Z6330 u80 80),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z306 7),Z3837,(R (R Z7593 u28 28) u44 44),(R u7 Z306 7)⟩,⟨Z1129,Z4825,Z1129,Z1129⟩,⟨Z1963,Z5564,Z1963,Z1963⟩,⟨Z2888,(R Z6662 u111 111),Z2888,Z2888⟩⟩,⟨⟨(R u78 Z477 78),Z4215,(R Z7787 u44 44),(R u78 Z477 78)⟩,⟨(R Z1336 u94 94),Z5221,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2171,Z5786,Z2171,Z2171⟩,⟨(R Z3119 u116 116),Z6896,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4386 u107 107),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1571,Z5325,Z1571,Z1571⟩,⟨Z2423,(R Z5990 u28 28),Z2423,Z2423⟩,⟨Z3412,(R Z7164 u111 111),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3713,Z7391,(R u65 Z62 65)⟩,⟨(R u84 Z952 84),Z4699,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u100 Z1792 100),(R Z5479 u107 107),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u117 Z2749 117),Z6398,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u71 Z332 71),Z3883,(R Z7641 u116 116),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R Z4869 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1996 7),Z5709,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2930 u116 116),Z6750,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z514,Z4259,(R Z7834 u111 111),Z514⟩,⟨Z1375,Z5263,Z1375,Z1375⟩,⟨Z2215,(R Z5805 u107 107),Z2215,Z2215⟩,⟨Z3255,(R Z6949 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u7 Z723 7),Z4419,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1591,Z5367,Z1591,Z1591⟩,⟨(R (R Z2505 u80 80) u111 111),(R Z6062 u28 28),(R (R Z2505 u80 80) u111 111),(R (R Z2505 u80 80) u111 111)⟩,⟨Z3449,(R Z7205 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3757,(R (R Z7457 u44 44) u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4778,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R u100 Z1867 100) u116 116),Z5498,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u126 Z2812 126),Z6502,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z366 71),Z3994,(R Z7719 u44 44),(R u71 Z366 71)⟩,⟨(R u84 Z1215 84),Z4888,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u100 Z2057 100),Z5738,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 Z2962 121),(R (R Z6790 u80 80) u111 111),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4294,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1424,(R Z5282 u107 107),Z1424,Z1424⟩,⟨(R (R Z2318 u46 46) u61 61),Z5830,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3317,(R (R Z6998 u28 28) u111 111),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z821 1),Z4571,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u1 Z1666 1),(R Z5385 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,(R Z6158 u111 111),Z2560,Z2560⟩,⟨Z3524,Z7241,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,Z7277,(R u1 Z12 1)⟩,⟨(R u84 Z894 84),Z4623,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1734 u36 36),Z5410,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2623,(R Z6278 u44 44),Z2623,Z2623⟩⟩,⟨⟨(R Z268 u14 14),Z3821,Z7546,(R Z268 u14 14)⟩,⟨Z1088,Z4808,Z1088,Z1088⟩,⟨Z1928,Z5548,Z1928,Z1928⟩,⟨Z2860,Z6602,Z2860,Z2860⟩⟩,⟨⟨Z444,Z4042,(R (R Z7759 u28 28) u44 44),Z444⟩,⟨(R u121 Z1271 121),Z5205,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2119 121),Z5767,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3048 121),Z6884,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4343,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1487,Z5310,Z1487,Z1487⟩,⟨Z2403,Z5862,Z2403,Z2403⟩,⟨Z3372,(R Z7097 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3672,(R Z7333 u28 28),(R u65 Z33 65)⟩,⟨Z932,Z4667,Z932,Z932⟩,⟨Z1756,Z5465,Z1756,Z1756⟩,⟨(R Z2662 u116 116),(R Z6346 u80 80),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3859,Z7612,(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),Z4853,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1974,Z5569,Z1974,Z1974⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6682 u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z481,Z4227,(R Z7819 u44 44),Z481⟩,⟨Z1341,Z5227,Z1341,Z1341⟩,⟨Z2185,(R Z5790 u107 107),Z2185,Z2185⟩,⟨(R u126 Z3201 126),Z6900,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),Z4394,(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨(R Z1578 u32 32),(R Z5331 u107 107),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2454,Z6006,Z2454,Z2454⟩,⟨Z3425,(R Z7178 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,(R Z7416 u80 80),(R u65 Z66 65)⟩,⟨(R u84 Z998 84),Z4707,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u100 Z1845 100),Z5483,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u117 Z2761 117),Z6422,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z336 7),Z3919,(R Z7663 u44 44),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R Z4874 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2013 71),Z5715,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2945 57),(R Z6754 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z522,Z4273,(R Z7845 u44 44),Z522⟩,⟨Z1384,(R Z5268 u107 107),Z1384,Z1384⟩,⟨(R u100 Z2282 100),(R Z5814 u107 107),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R (R Z3261 u111 111) u125 125),(R Z6972 u28 28),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨(R u71 Z748 71),Z4546,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1605,Z5372,Z1605,Z1605⟩,⟨(R u57 Z2516 57),(R Z6094 u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3475,Z7220,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3762,(R (R Z7475 u44 44) u80 80),(R Z162 u20 20)⟩,⟨(R Z1046 u53 53),Z4784,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1871,Z5507,Z1871,Z1871⟩,⟨(R u126 Z2818 126),(R Z6518 u44 44),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z387,Z4011,(R (R Z7737 u28 28) u44 44),Z387⟩,⟨(R u84 Z1221 84),Z4893,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u100 Z2067 100),Z5744,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6815 u111 111),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z575,Z4303,Z575,Z575⟩,⟨(R u84 Z1428 84),Z5286,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2330,Z5837,Z2330,Z2330⟩,⟨Z3322,(R Z7018 u44 44),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z840 65),Z4586,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1675 1),Z5390,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6174 u80 80),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3547,(R Z7250 u28 28),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3641,(R Z7283 u44 44),(R u1 Z16 1)⟩,⟨(R u84 Z901 84),Z4631,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z1739 100),Z5417,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2632,(R Z6298 u80 80),Z2632,Z2632⟩⟩,⟨⟨(R u78 Z290 78),Z3826,(R Z7563 u44 44),(R u78 Z290 78)⟩,⟨Z1108,Z4816,Z1108,Z1108⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5552 u107 107),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u117 Z2865 117),Z6630,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z460,Z4190,(R (R (R Z7763 u28 28) u44 44) u111 111),Z460⟩,⟨(R u121 Z1279 121),Z5211,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2136,Z5772,Z2136,Z2136⟩,⟨(R Z3069 u107 107),Z6888,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u78 Z628 78),Z4351,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5316,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2407,Z5872,Z2407,Z2407⟩,⟨Z3378,(R Z7124 u44 44),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3689,(R Z7357 u28 28),(R u1 Z37 1)⟩,⟨(R Z941 u20 20),Z4675,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1765,Z5470,Z1765,Z1765⟩,⟨Z2667,(R Z6362 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u71 Z320 71),Z3863,(R Z7619 u44 44),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),Z4858,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1981 7),Z5574,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2914,(R Z6698 u44 44),Z2914,Z2914⟩⟩,⟨⟨(R u78 Z485 78),Z4246,(R Z7824 u111 111),(R u78 Z485 78)⟩,⟨(R Z1362 u28 28),Z5232,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2200,(R Z5795 u107 107),Z2200,Z2200⟩,⟨(R u126 Z3207 126),(R Z6907 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4402,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u96 Z1582 96),Z5335,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6022 u116 116),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3433,(R (R Z7192 u28 28) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3735,(R (R Z7444 u28 28) u80 80),(R u65 Z70 65)⟩,⟨(R u84 Z1004 84),Z4730,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u100 Z1851 100),Z5488,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6442 u116 116),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),Z3955,(R Z7674 u44 44),(R u7 Z340 7)⟩,⟨Z1198,Z4878,Z1198,Z1198⟩,⟨Z2030,(R Z5722 u107 107),Z2030,Z2030⟩,⟨(R u121 Z2949 121),(R Z6761 u111 111),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z543 u107 107),(R Z4279 u107 107),(R (R Z7851 u44 44) u116 116),(R Z543 u107 107)⟩,⟨Z1389,Z5272,Z1389,Z1389⟩,⟨(R u100 Z2286 100),Z5818,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u126 Z3293 126),(R Z6980 u116 116),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),Z4557,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u96 Z1650 96),Z5376,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6118,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3500,(R Z7225 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3778,(R (R (R Z7484 u44 44) u80 80) u116 116),(R (R Z166 u20 20) u36 36)⟩,⟨(R u117 Z1056 117),(R Z4790 u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1897 u53 53),Z5534,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2833,(R Z6538 u28 28),Z2833,Z2833⟩⟩,⟨⟨(R u1 Z402 1),Z4018,(R Z7743 u28 28),(R u1 Z402 1)⟩,⟨(R u96 (R u84 Z1226 84) 96),Z4901,(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨(R u100 Z2074 100),Z5752,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u57 Z3019 57),(R Z6840 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z582,Z4309,Z582,Z582⟩,⟨(R u96 Z1433 96),Z5291,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2346 u125 125),Z5842,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3328,(R Z7033 u44 44),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z849 65),(R Z4594 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1695 65),Z5395,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6190,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3564,(R (R Z7254 u28 28) u111 111),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R (R Z7288 u44 44) u116 116),(R u65 Z21 65)⟩,⟨(R u84 Z905 84),Z4643,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1746,Z5425,Z1746,Z1746⟩,⟨Z2652,(R Z6314 u80 80),Z2652,Z2652⟩⟩,⟨⟨(R Z296 u69 69),Z3830,(R Z7589 u28 28),(R Z296 u69 69)⟩,⟨(R Z1124 u94 94),Z4820,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1953,(R Z5557 u107 107),Z1953,Z1953⟩,⟨Z2876,(R Z6646 u116 116),Z2876,Z2876⟩⟩,⟨⟨Z469,Z4199,(R (R Z7767 u28 28) u111 111),Z469⟩,⟨(R u30 Z1305 30),Z5215,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2160 u44 44) u58 58),Z5777,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6892,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z635 78),Z4367,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1553,Z5320,Z1553,Z1553⟩,⟨Z2412,(R Z5970 u80 80),Z2412,Z2412⟩,⟨Z3385,Z7152,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3707,(R Z7379 u44 44),(R u1 Z41 1)⟩,⟨(R u84 Z945 84),Z4687,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1788 u36 36),(R Z5474 u107 107),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6382,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z328 71),Z3875,(R (R Z7628 u44 44) u116 116),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),Z4863,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1990 7),Z5580,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2926 u116 116),Z6737,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z499,Z4254,(R Z7829 u44 44),Z499⟩,⟨(R Z1366 u28 28),(R Z5259 u107 107),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2210 u44 44),(R Z5800 u107 107),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6920,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4414,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u96 Z1586 96),Z5363,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R Z2501 u111 111),Z6046,(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨Z3443,(R (R Z7199 u80 80) u111 111),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3752,(R (R Z7448 u28 28) u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1013 84),Z4770,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u100 Z1859 100),Z5493,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6474,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z3987,(R (R Z7693 u28 28) u44 44),(R u7 Z344 7)⟩,⟨(R (R Z1207 u20 20) u32 32),Z4883,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2050,Z5733,Z2050,Z2050⟩,⟨(R u121 Z2955 121),(R Z6775 u44 44),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z547,Z4286,Z547,Z547⟩,⟨Z1393,(R Z5277 u107 107),Z1393,Z1393⟩,⟨Z2295,Z5823,Z2295,Z2295⟩,⟨(R u126 (R u96 Z3303 96) 126),(R Z6994 u28 28),(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨Z811,Z4562,Z811,Z811⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),Z5381,(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u96 (R (R Z1656 u80 80) u94 94) 96)⟩,⟨(R u121 Z2547 121),Z6138,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3506,Z7233,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3787,(R Z7510 u116 116),(R u100 Z185 100)⟩,⟨(R u117 Z1067 117),Z4794,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1903 117),Z5539,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2850,(R (R Z6558 u28 28) u111 111),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z422 65),Z4025,(R Z7749 u28 28),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),Z5194,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,(R Z5758 u107 107),Z2083,Z2083⟩,⟨(R u57 Z3029 57),(R (R Z6845 u28 28) u111 111),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z592,Z4315,Z592,Z592⟩,⟨(R u96 (R u84 Z1438 84) 96),Z5296,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z5850,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3339,Z7046,Z3339,Z3339⟩⟩,⟨⟨Z864,(R Z4602 u107 107),Z864,Z864⟩,⟨(R u65 Z1703 65),Z5400,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2610 u116 116),Z6206,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3575,Z7267,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3610,(R Z7274 u44 44),(R u1 Z6 1)⟩,⟨(R Z887 u20 20),(R Z4618 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1729,Z5406,Z1729,Z1729⟩,⟨Z2617,(R Z6226 u116 116),Z2617,Z2617⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3799,(R Z7526 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,Z4802,Z1082,Z1082⟩,⟨(R Z1919 u69 69),Z5544,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u117 Z2855 117),(R Z6586 u44 44),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4038,(R Z7754 u28 28),(R u65 Z431 65)⟩,⟨(R u121 Z1265 121),Z5201,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2099 57),Z5763,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3034 57),(R (R Z6878 u44 44) u111 111),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z597 u80 80),Z4338,(R Z597 u80 80),(R Z597 u80 80)⟩,⟨Z1461,Z5304,Z1461,Z1461⟩,⟨(R u126 (R u78 Z2393 78) 126),Z5856,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3355,(R (R Z7072 u28 28) u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3665,(R (R Z7303 u44 44) u80 80),(R u65 Z27 65)⟩,⟨Z910,Z4655,Z910,Z910⟩,⟨(R u100 Z1753 100),Z5458,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2659,(R (R Z6334 u44 44) u80 80),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z308 7),Z3840,(R (R Z7594 u28 28) u111 111),(R u7 Z308 7)⟩,⟨(R u7 Z1132 7),Z4849,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1966,Z5565,Z1966,Z1966⟩,⟨Z2897,(R Z6666 u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u78 Z478 78),(R Z4218 u107 107),(R (R Z7791 u44 44) u111 111),(R u78 Z478 78)⟩,⟨(R Z1337 u94 94),Z5224,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2175,Z5787,Z2175,Z2175⟩,⟨Z3120,(R Z6897 u44 44),Z3120,Z3120⟩⟩,⟨⟨(R u78 Z696 78),(R Z4387 u107 107),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1572,Z5326,Z1572,Z1572⟩,⟨Z2425,Z5994,Z2425,Z2425⟩,⟨Z3413,Z7166,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3715,(R (R Z7392 u44 44) u111 111),(R u65 Z63 65)⟩,⟨Z958,Z4702,Z958,Z958⟩,⟨(R u100 Z1794 100),(R Z5480 u107 107),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u117 Z2755 117),Z6406,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3884,(R Z7645 u28 28),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1169 71),(R Z4870 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1997 7),Z5711,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2939 57),Z6751,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z515,Z4269,(R (R Z7837 u44 44) u111 111),Z515⟩,⟨Z1377,Z5265,Z1377,Z1377⟩,⟨(R u100 Z2279 100),(R Z5806 u107 107),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R (R Z3258 u111 111) u125 125),(R Z6955 u44 44),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨(R u7 Z725 7),Z4523,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1592,Z5368,Z1592,Z1592⟩,⟨(R Z2506 u80 80),Z6074,(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3469,Z7208,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3758,(R Z7468 u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4781,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5500,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u126 Z2813 126),Z6506,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z367 71),Z3995,(R Z7729 u44 44),(R u71 Z367 71)⟩,⟨(R u96 Z1217 96),Z4889,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2058,Z5740,Z2058,Z2058⟩,⟨(R u121 Z2963 121),(R Z6796 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4295,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z5283 u107 107),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5831,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3318,(R Z7005 u44 44),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z823 1),Z4582,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1669 1),(R Z5387 u107 107),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2563,(R Z6162 u116 116),Z2563,Z2563⟩,⟨Z3538,(R Z7244 u44 44),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3632,Z7278,(R u1 Z13 1)⟩,⟨Z895,Z4626,Z895,Z895⟩,⟨(R Z1735 u36 36),Z5411,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2625,(R Z6282 u111 111),Z2625,Z2625⟩⟩,⟨⟨(R Z269 u14 14),Z3823,(R Z7548 u44 44),(R Z269 u14 14)⟩,⟨(R u30 Z1090 30),Z4810,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1931,Z5549,Z1931,Z1931⟩,⟨(R u117 Z2862 117),(R Z6614 u44 44),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z450,Z4043,(R (R Z7760 u28 28) u111 111),Z450⟩,⟨(R u121 Z1274 121),Z5206,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2126 121),Z5768,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3055 121),Z6885,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z621 u14 14),Z4346,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5311,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2404,Z5866,Z2404,Z2404⟩,⟨Z3373,Z7100,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3674,(R Z7339 u44 44),(R (R u65 Z34 65) u69 69)⟩,⟨Z935,Z4670,Z935,Z935⟩,⟨Z1757,Z5466,Z1757,Z1757⟩,⟨(R Z2663 u116 116),Z6350,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3860,Z7613,(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),Z4854,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1975,Z5570,Z1975,Z1975⟩,⟨Z2908,Z6686,Z2908,Z2908⟩⟩,⟨⟨Z482,Z4231,(R Z7820 u111 111),Z482⟩,⟨Z1352,Z5228,Z1352,Z1352⟩,⟨Z2186,(R Z5791 u107 107),Z2186,Z2186⟩,⟨(R u126 Z3202 126),Z6903,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4397,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1579,Z5332,Z1579,Z1579⟩,⟨Z2463,Z6010,Z2463,Z2463⟩,⟨Z3427,(R Z7184 u44 44),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3722,(R (R Z7424 u28 28) u80 80),(R u65 Z67 65)⟩,⟨(R u84 Z999 84),Z4721,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u100 Z1846 100),Z5485,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u117 Z2764 117),Z6430,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z337 7),(R Z3939 u107 107),Z7667,(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R Z4875 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2016 71),Z5716,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2946 57),Z6757,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z525,Z4274,(R (R Z7846 u111 111) u116 116),Z525⟩,⟨Z1385,Z5269,Z1385,Z1385⟩,⟨(R u100 Z2283 100),(R Z5815 u107 107),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R (R Z3263 u111 111) u125 125),Z6976,(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),Z4547,(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R u96 Z1637 96),(R Z5373 u107 107),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u57 Z2521 57),Z6102,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3488,Z7222,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3763,(R (R Z7479 u44 44) u80 80),(R Z163 u36 36)⟩,⟨(R Z1049 u53 53),Z4785,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1893,Z5508,Z1893,Z1893⟩,⟨Z2825,(R Z6522 u111 111),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z389 1),(R Z4013 u107 107),(R (R Z7738 u28 28) u111 111),(R u1 Z389 1)⟩,⟨(R u96 Z1222 96),Z4895,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u100 Z2068 100),Z5745,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6817,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z576,Z4305,Z576,Z576⟩,⟨(R u84 Z1429 84),Z5287,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2342 u111 111) u125 125),Z5838,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3323,Z7021,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z843 65),Z4587,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),Z5391,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6178,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3550,(R Z7251 u28 28),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3642,(R Z7285 u116 116),(R u1 Z17 1)⟩,⟨(R u84 Z902 84),Z4638,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1740 100),Z5420,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2634,(R Z6302 u80 80),Z2634,Z2634⟩⟩,⟨⟨(R u78 Z291 78),Z3827,(R Z7568 u28 28),(R u78 Z291 78)⟩,⟨Z1114,(R Z4817 u107 107),Z1114,Z1114⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5553 u107 107),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u117 Z2866 117),Z6634,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R Z461 u14 14),Z4191,(R (R (R Z7764 u28 28) u44 44) u116 116),(R Z461 u14 14)⟩,⟨(R u121 Z1280 121),Z5212,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2145,Z5773,Z2145,Z2145⟩,⟨Z3071,Z6889,Z3071,Z3071⟩⟩,⟨⟨(R u78 Z629 78),Z4358,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5317,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2408,Z5954,Z2408,Z2408⟩,⟨Z3380,(R Z7130 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3690,(R (R Z7358 u28 28) u44 44),(R u1 Z38 1)⟩,⟨(R Z942 u20 20),Z4682,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1779,Z5471,Z1779,Z1779⟩,⟨Z2668,Z6370,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z321 71),Z3864,(R Z7623 u44 44),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),Z4860,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1984 7),Z5575,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2920,(R (R Z6702 u111 111) u116 116),Z2920,Z2920⟩⟩,⟨⟨Z490,Z4247,Z7826,Z490⟩,⟨(R Z1363 u28 28),Z5233,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2202,(R Z5796 u107 107),Z2202,Z2202⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),Z6910,(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4403,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u96 Z1583 96),Z5337,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6030,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3437,(R Z7195 u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3737,(R (R Z7445 u28 28) u80 80),(R u65 Z71 65)⟩,⟨(R u84 Z1007 84),Z4731,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u100 Z1853 100),Z5489,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6446,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),Z3982,(R Z7678 u44 44),(R u7 Z341 7)⟩,⟨(R (R Z1203 u20 20) u32 32),Z4880,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2038,(R Z5723 u107 107),Z2038,Z2038⟩,⟨(R u121 Z2951 121),(R Z6762 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z544 u107 107),Z4282,(R (R Z7852 u111 111) u116 116),(R Z544 u107 107)⟩,⟨Z1390,Z5274,Z1390,Z1390⟩,⟨Z2287,Z5820,Z2287,Z2287⟩,⟨(R u126 (R u96 Z3294 96) 126),(R Z6988 u44 44),(R u126 (R u96 Z3294 96) 126),(R u126 (R u96 Z3294 96) 126)⟩⟩,⟨⟨(R Z780 u14 14),Z4558,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),Z5377,(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨(R u121 Z2541 121),Z6126,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3501,Z7227,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3780,(R (R Z7485 u44 44) u80 80),(R u84 Z181 84)⟩,⟨(R u117 Z1058 117),Z4791,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1899,Z5535,Z1899,Z1899⟩,⟨Z2834,(R Z6542 u28 28),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z415 65),Z4019,(R (R Z7744 u28 28) u44 44),(R u65 Z415 65)⟩,⟨(R u84 Z1227 84),Z4902,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u100 Z2075 100),(R Z5753 u107 107),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u57 Z3020 57),(R Z6841 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z586,Z4310,Z586,Z586⟩,⟨(R u84 Z1434 84),Z5292,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 Z2377 126),Z5844,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3333,Z7040,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z854 65),(R Z4595 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),Z5396,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2605,(R Z6194 u28 28),Z2605,Z2605⟩,⟨Z3569,(R (R Z7255 u28 28) u116 116),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,(R Z7289 u44 44),(R u65 Z22 65)⟩,⟨(R u84 Z906 84),Z4646,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u100 Z1749 100),Z5428,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2655,(R Z6318 u80 80),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z302 7),Z3831,(R Z7590 u28 28),(R u7 Z302 7)⟩,⟨(R Z1126 u94 94),Z4821,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1954,Z5559,Z1954,Z1954⟩,⟨Z2878,Z6650,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z472 78),Z4210,(R (R Z7768 u28 28) u116 116),(R u78 Z472 78)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5216,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5778,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6893,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z651 u69 69),Z4379,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1566,Z5321,Z1566,Z1566⟩,⟨Z2413,Z5974,Z2413,Z2413⟩,⟨Z3386,Z7153,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,Z7382,(R u1 Z42 1)⟩,⟨(R u84 Z947 84),Z4689,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1789 u36 36),(R Z5475 u107 107),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z6386 u44 44),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z329 71),Z3880,(R (R Z7630 u111 111) u116 116),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),Z4865,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1992 7),Z5584,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2927 u116 116),(R Z6738 u28 28),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨Z503,Z4255,(R (R Z7830 u111 111) u116 116),Z503⟩,⟨Z1370,Z5260,Z1370,Z1370⟩,⟨(R Z2212 u44 44),(R Z5801 u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6928 u44 44),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),Z4415,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u96 Z1588 96),(R Z5364 u107 107),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R Z2502 u80 80) u111 111),Z6050,(R (R Z2502 u80 80) u111 111),(R (R Z2502 u80 80) u111 111)⟩,⟨Z3445,(R (R Z7200 u80 80) u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3753,(R (R (R Z7449 u28 28) u44 44) u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1017 84),Z4773,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u100 Z1862 100),Z5494,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6478 u44 44),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z3990,Z7712,(R u71 Z361 71)⟩,⟨(R (R Z1208 u20 20) u32 32),Z4884,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R Z2052 u36 36),Z5735,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2956 121),(R Z6782 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z548,Z4287,Z548,Z548⟩,⟨(R u96 Z1421 96),(R Z5278 u107 107),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2310,Z5825,Z2310,Z2310⟩,⟨(R u126 Z3304 126),(R Z6995 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u1 Z814 1),Z4563,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 (R (R Z1658 u80 80) u94 94) 96),(R Z5382 u107 107),(R u96 (R (R Z1658 u80 80) u94 94) 96),(R u96 (R (R Z1658 u80 80) u94 94) 96)⟩,⟨(R u121 Z2548 121),Z6142,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3517,(R Z7234 u44 44),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3789,(R Z7518 u44 44),(R u100 (R u84 Z186 84) 100)⟩,⟨(R Z1070 u69 69),Z4796,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u117 Z1905 117),Z5540,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2851 u53 53),(R (R Z6562 u28 28) u116 116),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4026,(R (R Z7750 u28 28) u44 44),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),Z5197,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2086 57),(R Z5759 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3030 57),(R (R Z6846 u28 28) u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z593 u80 80),Z4326,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u96 Z1439 96),Z5297,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u126 Z2386 126),Z5851,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3341,(R Z7049 u44 44),Z3341,Z3341⟩⟩,⟨⟨Z871,(R Z4603 u107 107),Z871,Z871⟩,⟨(R u65 Z1704 65),Z5401,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2611,Z6210,Z2611,Z2611⟩,⟨Z3579,(R Z7269 u111 111),Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36623 ok36623)
